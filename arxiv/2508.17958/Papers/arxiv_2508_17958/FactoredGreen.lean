module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17958.Defs
public import Papers.arxiv_2508_17958.WhiteNoise

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Factored Helmholtz Green's Function and Stochastic Differential Kernels

Formalization of the 1D and 3D factored Helmholtz Green's function integrability, normalization,
`L²` membership, weak fundamental-solution identities, and spatial and space-time factored
stochastic differential kernels for *Stochastic Backscatter Model for Unstructured Solvers*
(`arXiv:2508.17958v1`), under standard Lean axioms.

## Main declarations

- `integrable_factoredGreen`, `integral_factoredGreen`, `memLp_two_factoredGreen`:
  integrability, normalization `∫ G_fact = 1`, and `L²(ℝ³)` membership for `factoredGreen b`.
- `factoredGreen1D_fundamental_solution_weak`, `factoredGreen_fundamental_solution_weak`:
  1D and 3D weak fundamental-solution identities `(1 - b² ∂_k²) G₁ = δ` and
  `∏_k (1 - b² ∂_k²) G_fact = δ`.
- `memLp_two_scaledFactoredGreenShift`, `factoredSpatialKernel`, `factoredDifferentialSpatial`,
  `memLp_two_spaceTimeProdFun`, `memLp_two_factoredTimeKernelFun`, `factoredTimeTestKernel`,
  `factoredDifferential`, `spaceTimeTestKernel`: spatial and space-time factored smoothing kernels
  and stochastic differential fields.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Eq. (1) (`eq:smoothing1`, line 30): `factoredGreen_fundamental_solution_weak`,
  `factoredSpatialKernel`, `factoredDifferentialSpatial`, `factoredTimeTestKernel`,
  `factoredDifferential`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Integrability and Weak Fundamental Solution of `factoredGreen` -/

section FactoredGreen

private lemma factoredGreen1D_neg (b x : ℝ) : factoredGreen1D b (-x) = factoredGreen1D b x := by
  simp [factoredGreen1D_def]

private lemma factoredGreen_neg (b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    factoredGreen b (-x) = factoredGreen b x := by
  simp [factoredGreen_def, factoredGreen1D_neg]

private lemma factoredGreen1D_nonneg {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 ≤ factoredGreen1D b x := by
  rw [factoredGreen1D_def]; positivity

private lemma factoredGreen1D_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    factoredGreen1D b x ≤ (2 * b)⁻¹ := by
  rw [factoredGreen1D_def]
  have hexp : Real.exp (-|x| / b) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg x)) hb.le)
  calc (2 * b)⁻¹ * Real.exp (-|x| / b) ≤ (2 * b)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 * b)⁻¹ := mul_one _

private lemma factoredGreen_nonneg {b : ℝ} (hb : 0 < b) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ factoredGreen b x := by
  rw [factoredGreen_def]
  exact Finset.prod_nonneg fun k _ ↦ factoredGreen1D_nonneg hb (x k)

private lemma continuous_factoredGreen1D (b : ℝ) : Continuous (factoredGreen1D b) := by
  have hfn : factoredGreen1D b = fun x ↦ (2 * b)⁻¹ * Real.exp (-|x| / b) :=
    funext (factoredGreen1D_def b)
  rw [hfn]; fun_prop

private lemma continuous_factoredGreen (b : ℝ) : Continuous (factoredGreen b) := by
  have hfn : factoredGreen b = fun x : EuclideanSpace ℝ (Fin 3) ↦
      factoredGreen1D b (x 0) * factoredGreen1D b (x 1) * factoredGreen1D b (x 2) := by
    ext x; rw [factoredGreen_def, Fin.prod_univ_three]
  rw [hfn]
  exact (((continuous_factoredGreen1D b).comp (PiLp.continuous_apply 2 _ 0)).mul
    ((continuous_factoredGreen1D b).comp (PiLp.continuous_apply 2 _ 1))).mul
    ((continuous_factoredGreen1D b).comp (PiLp.continuous_apply 2 _ 2))

private lemma integral_factoredGreen1D {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, factoredGreen1D b x = 1 := by
  have hint := integrable_factoredGreen1D hb
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hIic : (∫ x in Set.Iic (0 : ℝ), factoredGreen1D b x) = 1 / 2 := by
    have hcongr : Set.EqOn (factoredGreen1D b)
        (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (b⁻¹ * x)) (Set.Iic 0) := fun x hx ↦ by
      rw [factoredGreen1D_def, abs_of_nonpos hx]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_exp_mul_Iic (inv_pos.mpr hb) 0, mul_zero, Real.exp_zero]
    field_simp [hb.ne']
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), factoredGreen1D b x) = 1 / 2 := by
    have hcongr : Set.EqOn (factoredGreen1D b)
        (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (-b⁻¹ * x)) (Set.Ioi 0) := fun x (hx : 0 < x) ↦ by
      rw [factoredGreen1D_def, abs_of_pos hx]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) 0, mul_zero, Real.exp_zero]
    field_simp [hb.ne']
  rw [hIic, hIoi]; norm_num

/-- For `b > 0`, the 3D factored Green's kernel `factoredGreen b` is integrable on `ℝ³`. -/
theorem integrable_factoredGreen {b : ℝ} (hb : 0 < b) :
    Integrable (factoredGreen b) volume := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hcomp : factoredGreen b ∘ e = fun y : Fin 3 → ℝ ↦ ∏ k : Fin 3, factoredGreen1D b (y k) := by
    ext y; simp [e, factoredGreen_def]
  rw [hcomp]
  exact Integrable.fintype_prod fun _ ↦ integrable_factoredGreen1D hb

/-- For `b > 0`, the 3D factored Green's kernel normalizes to `∫ G_fact = 1`. -/
theorem integral_factoredGreen {b : ℝ} (hb : 0 < b) :
    ∫ x : EuclideanSpace ℝ (Fin 3), factoredGreen b x = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have heq : (∫ x : EuclideanSpace ℝ (Fin 3), factoredGreen b x) =
      ∫ y : Fin 3 → ℝ, ∏ k : Fin 3, factoredGreen1D b (y k) := by
    rw [← hmp.integral_comp']
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [factoredGreen_def])
  rw [heq, integral_fintype_prod_volume_eq_prod (fun _ t ↦ factoredGreen1D b t)]
  simp [integral_factoredGreen1D hb]

/-- For `b > 0`, `factoredGreen b` belongs to `L²(ℝ³)`. -/
theorem memLp_two_factoredGreen {b : ℝ} (hb : 0 < b) :
    MemLp (factoredGreen b) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_factoredGreen b).aestronglyMeasurable]
  refine ((integrable_factoredGreen hb).const_mul (((2 * b)⁻¹) ^ 3)).mono'
    ((continuous_factoredGreen b).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ factoredGreen b x := factoredGreen_nonneg hb x
  have hle : factoredGreen b x ≤ ((2 * b)⁻¹) ^ 3 := by
    rw [factoredGreen_def, Fin.prod_univ_three]
    have h0' := factoredGreen1D_le hb (x 0)
    have h1' := factoredGreen1D_le hb (x 1)
    have h2' := factoredGreen1D_le hb (x 2)
    have hn0 := factoredGreen1D_nonneg hb (x 0)
    have hn1 := factoredGreen1D_nonneg hb (x 1)
    have hn2 := factoredGreen1D_nonneg hb (x 2)
    calc factoredGreen1D b (x 0) * factoredGreen1D b (x 1) * factoredGreen1D b (x 2)
        ≤ (2 * b)⁻¹ * (2 * b)⁻¹ * (2 * b)⁻¹ := by gcongr
      _ = ((2 * b)⁻¹) ^ 3 := by ring
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hle h0

private lemma halfline_ibp_identity {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
    {u u' u'' : ℝ → ℝ} (hu : ∀ z : ℝ, HasDerivAt u (u' z) z)
    (hu' : ∀ z : ℝ, HasDerivAt u' (u'' z) z) (hu''_cont : Continuous u'')
    (hu_R : u R = 0) (hu'_R : u' R = 0) :
    (∫ z in (0 : ℝ)..R, (2 * b)⁻¹ * Real.exp (-|z| / b) * (u z - b ^ 2 * u'' z)) =
      (1 / 2) * u 0 + (b / 2) * u' 0 := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun z ↦ (hu z).continuousAt
  have hu'_cont : Continuous u' := continuous_iff_continuousAt.mpr fun z ↦ (hu' z).continuousAt
  have hU : ∀ z ∈ Set.uIcc 0 R, HasDerivAt (fun t : ℝ ↦ Real.exp (-b⁻¹ * t))
      (-b⁻¹ * Real.exp (-b⁻¹ * z)) z := fun z _ ↦
    (((hasDerivAt_id z).const_mul (-b⁻¹)).exp).congr_deriv (by dsimp; ring)
  have hU'_int : IntervalIntegrable (fun z : ℝ ↦ -b⁻¹ * Real.exp (-b⁻¹ * z)) volume 0 R :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 R
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU (fun z _ ↦ hu' z) hU'_int
    (hu''_cont.intervalIntegrable 0 R)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU (fun z _ ↦ hu z) hU'_int
    (hu'_cont.intervalIntegrable 0 R)
  have hcongr : Set.EqOn
      (fun z : ℝ ↦ (2 * b)⁻¹ * Real.exp (-|z| / b) * (u z - b ^ 2 * u'' z))
      (fun z : ℝ ↦ (2 * b)⁻¹ * (Real.exp (-b⁻¹ * z) * u z) +
        (-(b / 2)) * (Real.exp (-b⁻¹ * z) * u'' z)) (Set.uIcc 0 R) := by
    intro z hz
    dsimp only
    rw [Set.uIcc_of_le hR.le] at hz
    rw [abs_of_nonneg hz.1, show -z / b = -b⁻¹ * z by ring]
    field_simp [hb.ne']; ring
  have h1_int : IntervalIntegrable
      (fun z : ℝ ↦ (2 * b)⁻¹ * (Real.exp (-b⁻¹ * z) * u z)) volume 0 R := by
    have hc : Continuous (fun z : ℝ ↦ (2 * b)⁻¹ * (Real.exp (-b⁻¹ * z) * u z)) :=
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu_cont)
    exact hc.intervalIntegrable 0 R
  have h2_int : IntervalIntegrable
      (fun z : ℝ ↦ -(b / 2) * (Real.exp (-b⁻¹ * z) * u'' z)) volume 0 R := by
    have hc : Continuous (fun z : ℝ ↦ -(b / 2) * (Real.exp (-b⁻¹ * z) * u'' z)) :=
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu''_cont)
    exact hc.intervalIntegrable 0 R
  have hlin1 : (∫ z in (0 : ℝ)..R, (-b⁻¹ * Real.exp (-b⁻¹ * z)) * u' z) =
      -b⁻¹ * ∫ z in (0 : ℝ)..R, Real.exp (-b⁻¹ * z) * u' z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have hlin2 : (∫ z in (0 : ℝ)..R, (-b⁻¹ * Real.exp (-b⁻¹ * z)) * u z) =
      -b⁻¹ * ∫ z in (0 : ℝ)..R, Real.exp (-b⁻¹ * z) * u z := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add h1_int h2_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hibp1, hlin1, hibp2, hlin2, hu_R, hu'_R]
  simp only [mul_zero, Real.exp_zero, one_mul, zero_sub]
  field_simp [hb.ne']; ring

/-- 1D weak fundamental solution identity: for `g ∈ C_c²(ℝ)` and `x ∈ ℝ`,
`∫ y, factoredGreen1D b (x - y) * (g y - b² g''(y)) dy = g(x)`. -/
theorem factoredGreen1D_fundamental_solution_weak {b : ℝ} (hb : 0 < b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (x : ℝ) :
    ∫ y : ℝ, factoredGreen1D b (x - y) * (g y - b ^ 2 * deriv (deriv g) y) = g x := by
  let h : ℝ → ℝ := fun z ↦ g (x - z)
  let h' : ℝ → ℝ := fun z ↦ -deriv g (x - z)
  let h'' : ℝ → ℝ := fun z ↦ deriv (deriv g) (x - z)
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hh_deriv : ∀ z : ℝ, HasDerivAt h (h' z) z := fun z ↦
    (((hg.differentiable (by norm_num) (x - z)).hasDerivAt).comp z
      ((hasDerivAt_id z).const_sub x)).congr_deriv (by dsimp only [h']; ring)
  have hh'_deriv : ∀ z : ℝ, HasDerivAt h' (h'' z) z := fun z ↦
    ((((hg1.differentiable one_ne_zero (x - z)).hasDerivAt).comp z
      ((hasDerivAt_id z).const_sub x)).neg).congr_deriv (by dsimp only [h'']; ring)
  have hh''_cont : Continuous h'' :=
    (contDiff_one_iff_deriv.mp hg1).2.comp (continuous_const.sub continuous_id)
  obtain ⟨R₀, hR₀⟩ := hgc.isBounded.subset_closedBall x
  let R : ℝ := max (R₀ + 1) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right (R₀ + 1) 1)
  have hvan : ∀ z : ℝ, R ≤ |z| → h z = 0 ∧ h' z = 0 ∧ h'' z = 0 := by
    intro z hz
    have hopen : IsOpen ({t : ℝ | R₀ < |t|}) :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_id)
    have hz_mem : z ∈ {t : ℝ | R₀ < |t|} :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one R₀) (le_max_left (R₀ + 1) 1)) hz
    have hloc_of : ∀ w ∈ {t : ℝ | R₀ < |t|}, h =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      intro w hw
      filter_upwards [hopen.mem_nhds hw] with t (ht : R₀ < |t|)
      have hnot : x - t ∉ Metric.closedBall x R₀ := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, not_le]; exact ht
      exact image_eq_zero_of_notMem_tsupport (f := g) fun hm ↦ hnot (hR₀ hm)
    have hloc' : h' =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz_mem] with t ht
      have hd0 : deriv h t = 0 := by rw [(hloc_of t ht).deriv_eq, deriv_const]
      linarith [(hh_deriv t).deriv]
    refine ⟨(hloc_of z hz_mem).eq_of_nhds, ?_, ?_⟩
    · have hd0 : deriv h z = 0 := by rw [(hloc_of z hz_mem).deriv_eq, deriv_const]
      linarith [(hh_deriv z).deriv]
    · have hd0 : deriv h' z = 0 := by rw [hloc'.deriv_eq, deriv_const]
      linarith [(hh'_deriv z).deriv]
  let F : ℝ → ℝ := fun z ↦ factoredGreen1D b z * (h z - b ^ 2 * h'' z)
  have hshift : (∫ y : ℝ, factoredGreen1D b (x - y) * (g y - b ^ 2 * deriv (deriv g) y)) =
      ∫ z : ℝ, F z := by
    rw [← integral_sub_left_eq_self
      (fun y ↦ factoredGreen1D b (x - y) * (g y - b ^ 2 * deriv (deriv g) y)) volume x]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [F, h, h''])
  have hF_cont : Continuous F :=
    (continuous_factoredGreen1D b).mul
      ((hg.continuous.comp (continuous_const.sub continuous_id)).sub
        (continuous_const.mul hh''_cont))
  have hind : (Set.Ioc (-R) R).indicator F = F := by
    ext z
    by_cases hz : z ∈ Set.Ioc (-R) R
    · simp [hz]
    · have hRz : R ≤ |z| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hz
        rcases hz with h1 | h2
        · exact (le_neg.mp h1).trans (neg_le_abs z)
        · exact h2.le.trans (le_abs_self z)
      obtain ⟨h0, _, h2⟩ := hvan z hRz
      simp [hz, F, h0, h2]
  have hF_int : Integrable F volume := by
    have h1 : IntegrableOn F (Set.Ioc (-R) R) volume :=
      hF_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rwa [← integrable_indicator_iff measurableSet_Ioc, hind] at h1
  have hsplit : ∫ z : ℝ, F z = (∫ z in (-R)..0, F z) + (∫ z in (0 : ℝ)..R, F z) := by
    rw [intervalIntegral.integral_of_le (neg_nonpos.mpr hR_pos.le),
      intervalIntegral.integral_of_le hR_pos.le,
      ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hF_int.integrableOn hF_int.integrableOn,
      Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR_pos.le) hR_pos.le,
      ← integral_indicator measurableSet_Ioc, hind]
  have hR_pos_van := hvan R (by rw [abs_of_pos hR_pos])
  have hR_neg_van := hvan (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have hpos_part : (∫ z in (0 : ℝ)..R, F z) = (1 / 2) * h 0 + (b / 2) * h' 0 := by
    have heq : (∫ z in (0 : ℝ)..R, F z) =
        ∫ z in (0 : ℝ)..R, (2 * b)⁻¹ * Real.exp (-|z| / b) * (h z - b ^ 2 * h'' z) :=
      intervalIntegral.integral_congr fun z _ ↦ by simp [F, factoredGreen1D_def]
    rw [heq]
    exact halfline_ibp_identity hb hR_pos hh_deriv hh'_deriv hh''_cont
      hR_pos_van.1 hR_pos_van.2.1
  have hneg_part : (∫ z in (-R)..0, F z) = (1 / 2) * h 0 - (b / 2) * h' 0 := by
    have hrefl : (∫ z in (-R)..0, F z) = ∫ z in (0 : ℝ)..R, F (-z) := by
      simp
    have heq : (∫ z in (0 : ℝ)..R, F (-z)) =
        ∫ z in (0 : ℝ)..R, (2 * b)⁻¹ * Real.exp (-|z| / b) * (h (-z) - b ^ 2 * h'' (-z)) :=
      intervalIntegral.integral_congr fun z _ ↦ by simp [F, factoredGreen1D_def]
    rw [hrefl, heq]
    have h1 := halfline_ibp_identity hb hR_pos
      (u := fun z ↦ h (-z)) (u' := fun z ↦ -h' (-z)) (u'' := fun z ↦ h'' (-z))
      (fun z ↦ ((hh_deriv (-z)).comp z (hasDerivAt_neg z)).congr_deriv (by ring))
      (fun z ↦ (((hh'_deriv (-z)).comp z (hasDerivAt_neg z)).neg).congr_deriv (by ring))
      (hh''_cont.comp continuous_neg)
      (by simpa using hR_neg_van.1) (by simpa using hR_neg_van.2.1)
    simpa [sub_eq_add_neg] using h1
  rw [hshift, hsplit, hneg_part, hpos_part]
  dsimp only [h]; simp only [sub_zero]; ring

private def sliceAt (y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp y) k t)

private lemma sliceAt_eq_add (y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) (t : ℝ) :
    sliceAt y k t = sliceAt y k 0 + t • EuclideanSpace.basisFun (Fin 3) ℝ k := by
  ext i
  simp only [sliceAt, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply,
    Function.update_apply, EuclideanSpace.basisFun_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp [h]

private lemma sliceAt_weak_step {b : ℝ} (hb : 0 < b) (k : Fin 3)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    ∫ t : ℝ, factoredGreen1D b (s - t) * oneMinusSqDirDerivOp k b u (sliceAt y k t) =
      u (sliceAt y k s) := by
  let g : ℝ → ℝ := fun t ↦ u (sliceAt y k t)
  have hsl_fn : sliceAt y k = fun t ↦ sliceAt y k 0 + t • EuclideanSpace.basisFun (Fin 3) ℝ k :=
    funext (sliceAt_eq_add y k)
  have hsl_cd : ContDiff ℝ 2 (sliceAt y k) := by
    rw [hsl_fn]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  obtain ⟨R, hR⟩ := huc.isBounded.subset_closedBall 0
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (max R 0)) ?_
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
    have hnorm : R < ‖sliceAt y k t‖ := by
      have hk : sliceAt y k t k = t := by simp [sliceAt]
      calc R ≤ max R 0 := le_max_left R 0
        _ < |t| := hnot
        _ = ‖sliceAt y k t k‖ := by rw [hk, Real.norm_eq_abs]
        _ ≤ ‖sliceAt y k t‖ := PiLp.norm_apply_le _ k
    exact ht (image_eq_zero_of_notMem_tsupport (f := u) fun hm ↦
      (by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hnorm :
        sliceAt y k t ∉ Metric.closedBall 0 R) (hR hm))
  have hsl_deriv : ∀ t : ℝ, HasDerivAt (sliceAt y k) (EuclideanSpace.basisFun (Fin 3) ℝ k) t :=
    fun t ↦ by
      rw [hsl_fn]
      have hd := (hasDerivAt_const t (sliceAt y k 0)).add
        ((hasDerivAt_id t).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ k))
      rw [zero_add, one_smul] at hd
      exact hd
  have hg_deriv : ∀ t : ℝ,
      deriv g t = fderiv ℝ u (sliceAt y k t) (EuclideanSpace.basisFun (Fin 3) ℝ k) := fun t ↦
    (((hu.differentiable (by norm_num) (sliceAt y k t)).hasFDerivAt).comp_hasDerivAt
      t (hsl_deriv t)).deriv
  have hg_d2 : ∀ t : ℝ, deriv (deriv g) t = dirSecondDeriv k u (sliceAt y k t) := fun t ↦ by
    have hfn : deriv g =
        (fun z ↦ fderiv ℝ u z (EuclideanSpace.basisFun (Fin 3) ℝ k)) ∘ sliceAt y k :=
      funext hg_deriv
    have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ u z (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
        (contDiff_succ_iff_fderiv.mp hu).2.2
    rw [hfn, (((h1.differentiable one_ne_zero (sliceAt y k t)).hasFDerivAt).comp_hasDerivAt
      t (hsl_deriv t)).deriv, dirSecondDeriv_def]
  have hcongr : (fun t : ℝ ↦ factoredGreen1D b (s - t) * (g t - b ^ 2 * deriv (deriv g) t)) =
      fun t ↦ factoredGreen1D b (s - t) * oneMinusSqDirDerivOp k b u (sliceAt y k t) := by
    ext t; rw [hg_d2 t, oneMinusSqDirDerivOp_def]
  rw [← hcongr]
  exact factoredGreen1D_fundamental_solution_weak hb (hu.comp hsl_cd) hgc s

private def finThreeProdEquiv : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)).symm

private lemma measurePreserving_finThreeProdEquiv :
    MeasurePreserving finThreeProdEquiv volume volume := by
  have he : MeasurePreserving
      (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))))
      volume volume :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))
  exact he.symm

private lemma contDiff_oneMinusSqDirDerivOp_local {k : Fin 3} {n : ℕ} (b : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ (n + 2) u) :
    ContDiff ℝ n (oneMinusSqDirDerivOp k b u) := by
  have hfn : oneMinusSqDirDerivOp k b u = fun y ↦ u y - b ^ 2 * dirSecondDeriv k u y :=
    funext (oneMinusSqDirDerivOp_def k b u)
  rw [hfn]
  have hd1 : ContDiff ℝ (n + 1) (fun y ↦ fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hu).2.2
  have hd2 : ContDiff ℝ n (dirSecondDeriv k u) := by
    rw [funext (dirSecondDeriv_def k u)]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k)).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hd1).2.2
  exact (hu.of_le (by exact_mod_cast Nat.le_add_right n 2)).sub (contDiff_const.mul hd2)

private lemma hasCompactSupport_oneMinusSqDirDerivOp {k : Fin 3} (b : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (huc : HasCompactSupport u) :
    HasCompactSupport (oneMinusSqDirDerivOp k b u) := by
  obtain ⟨R, hR⟩ := huc.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max R 1)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin 3) | R < ‖z‖}) :=
    isOpen_lt continuous_const continuous_norm
  have hy_mem : y ∈ {z : EuclideanSpace ℝ (Fin 3) | R < ‖z‖} :=
    lt_of_le_of_lt (le_max_left R 1) hnot
  have hloc_of : ∀ w ∈ {z : EuclideanSpace ℝ (Fin 3) | R < ‖z‖}, u =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
    intro w hw
    filter_upwards [hopen.mem_nhds hw] with z (hz : R < ‖z‖)
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      (by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hz :
        z ∉ Metric.closedBall 0 R) (hR hm)
  have hloc1 : (fun z ↦ fderiv ℝ u z (EuclideanSpace.basisFun (Fin 3) ℝ k)) =ᶠ[𝓝 y]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy_mem] with z hz
    rw [(hloc_of z hz).fderiv_eq]
    simp
  have h2 : dirSecondDeriv k u y = 0 := by
    rw [dirSecondDeriv_def, hloc1.fderiv_eq]
    simp
  exact hy (by simp [oneMinusSqDirDerivOp_def, (hloc_of y hy_mem).eq_of_nhds, h2])

/-- 3D weak fundamental solution identity: for `φ ∈ C_c⁶(ℝ³)` and `x ∈ ℝ³`,
`∫ y, factoredGreen b (x - y) * factoredHelmholtzOp b φ y dy = φ(x)`. -/
theorem factoredGreen_fundamental_solution_weak {b : ℝ} (hb : 0 < b)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContDiff ℝ 6 φ) (hφc : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ y : EuclideanSpace ℝ (Fin 3), factoredGreen b (x - y) * factoredHelmholtzOp b φ y =
      φ x := by
  let φ₀ := oneMinusSqDirDerivOp 0 b φ
  let φ₁ := oneMinusSqDirDerivOp 1 b φ₀
  let φ₂ := factoredHelmholtzOp b φ
  have hφ₀_cd : ContDiff ℝ 4 φ₀ := contDiff_oneMinusSqDirDerivOp_local (n := 4) b hφ
  have hφ₀_supp : HasCompactSupport φ₀ :=
    hasCompactSupport_oneMinusSqDirDerivOp b hφc
  have hφ₁_cd : ContDiff ℝ 2 φ₁ := contDiff_oneMinusSqDirDerivOp_local (n := 2) b hφ₀_cd
  have hφ₁_supp : HasCompactSupport φ₁ :=
    hasCompactSupport_oneMinusSqDirDerivOp b hφ₀_supp
  have hφ₂_eq : φ₂ = oneMinusSqDirDerivOp 2 b φ₁ := factoredHelmholtzOp_def b φ
  have hφ₂_cd : ContDiff ℝ 0 φ₂ := hφ₂_eq ▸ contDiff_oneMinusSqDirDerivOp_local (n := 0) b hφ₁_cd
  have hφ₂_supp : HasCompactSupport φ₂ :=
    hφ₂_eq ▸ hasCompactSupport_oneMinusSqDirDerivOp b hφ₁_supp
  obtain ⟨M, hM⟩ := hφ₂_cd.continuous.bounded_above_of_compact_support hφ₂_supp
  have hφ₂_bdd : ∀ y, |φ₂ y| ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  let H : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    factoredGreen1D b (x 0 - p.1) *
      (factoredGreen1D b (x 1 - p.2.1) *
        (factoredGreen1D b (x 2 - p.2.2) * φ₂ (WithLp.toLp 2 ![p.1, p.2.1, p.2.2])))
  have hG_shift_int : ∀ k : Fin 3, Integrable (fun t : ℝ ↦ factoredGreen1D b (x k - t)) volume :=
    fun k ↦ (integrable_factoredGreen1D hb).comp_sub_left (x k)
  have hH_meas : AEStronglyMeasurable H (volume.prod (volume.prod volume)) := by
    have hsph : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
        (WithLp.toLp 2 ![p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    exact (((continuous_factoredGreen1D b).comp (continuous_const.sub continuous_fst)).mul
      (((continuous_factoredGreen1D b).comp
        (continuous_const.sub (continuous_fst.comp continuous_snd))).mul
        (((continuous_factoredGreen1D b).comp
          (continuous_const.sub (continuous_snd.comp continuous_snd))).mul
          (hφ₂_cd.continuous.comp hsph)))).aestronglyMeasurable
  have hH_int : Integrable H (volume.prod (volume.prod volume)) := by
    refine
      (((hG_shift_int 0).mul_prod ((hG_shift_int 1).mul_prod (hG_shift_int 2))).const_mul M).mono'
        hH_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [H]
    have hn0 := factoredGreen1D_nonneg hb (x 0 - p.1)
    have hn1 := factoredGreen1D_nonneg hb (x 1 - p.2.1)
    have hn2 := factoredGreen1D_nonneg hb (x 2 - p.2.2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hn0, abs_of_nonneg hn1, abs_of_nonneg hn2]
    calc factoredGreen1D b (x 0 - p.1) *
          (factoredGreen1D b (x 1 - p.2.1) *
            (factoredGreen1D b (x 2 - p.2.2) * |φ₂ (WithLp.toLp 2 ![p.1, p.2.1, p.2.2])|))
        ≤ factoredGreen1D b (x 0 - p.1) *
            (factoredGreen1D b (x 1 - p.2.1) * (factoredGreen1D b (x 2 - p.2.2) * M)) := by
          gcongr; exact hφ₂_bdd _
      _ = M * (factoredGreen1D b (x 0 - p.1) *
            (factoredGreen1D b (x 1 - p.2.1) * factoredGreen1D b (x 2 - p.2.2))) := by ring
  have h3d_eq : (∫ y : EuclideanSpace ℝ (Fin 3), factoredGreen b (x - y) * φ₂ y) =
      ∫ y₀ : ℝ, ∫ y₁ : ℝ, ∫ y₂ : ℝ, H (y₀, (y₁, y₂)) := by
    rw [← measurePreserving_finThreeProdEquiv.integral_comp']
    have hcongr : (fun p : ℝ × (ℝ × ℝ) ↦
          factoredGreen b (x - finThreeProdEquiv p) * φ₂ (finThreeProdEquiv p)) = H := by
      ext ⟨y₀, y₁, y₂⟩
      have hev : finThreeProdEquiv (y₀, (y₁, y₂)) = WithLp.toLp 2 ![y₀, y₁, y₂] := by
        ext i; fin_cases i <;> rfl
      rw [hev, factoredGreen_def, Fin.prod_univ_three]
      dsimp only [H]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hH_int' : Integrable H (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    rw [hcongr, Measure.volume_eq_prod, integral_prod H hH_int']
    refine integral_congr_ae ?_
    filter_upwards [((integrable_prod_iff hH_meas).mp hH_int).1] with y₀ hy₀
    rw [Measure.volume_eq_prod]
    exact integral_prod (fun q : ℝ × ℝ ↦ H (y₀, q)) hy₀
  have hstep2 : ∀ y₀ y₁ : ℝ, (∫ y₂ : ℝ, H (y₀, (y₁, y₂))) =
      factoredGreen1D b (x 0 - y₀) *
        (factoredGreen1D b (x 1 - y₁) * φ₁ (WithLp.toLp 2 ![y₀, y₁, x 2])) := by
    intro y₀ y₁
    have hfn : (fun y₂ : ℝ ↦ H (y₀, (y₁, y₂))) = fun y₂ ↦
        (factoredGreen1D b (x 0 - y₀) * factoredGreen1D b (x 1 - y₁)) *
          (factoredGreen1D b (x 2 - y₂) *
            oneMinusSqDirDerivOp 2 b φ₁ (sliceAt (WithLp.toLp 2 ![y₀, y₁, 0]) 2 y₂)) := by
      ext y₂; dsimp only [H, φ₂]
      have hsl : sliceAt (WithLp.toLp 2 ![y₀, y₁, 0]) 2 y₂ = WithLp.toLp 2 ![y₀, y₁, y₂] := by
        ext i; fin_cases i <;> simp [sliceAt]
      rw [hsl, factoredHelmholtzOp_def]; ring
    rw [hfn, integral_const_mul, sliceAt_weak_step hb 2 hφ₁_cd hφ₁_supp _ (x 2)]
    have hsl : sliceAt (WithLp.toLp 2 ![y₀, y₁, 0]) 2 (x 2) = WithLp.toLp 2 ![y₀, y₁, x 2] := by
      ext i; fin_cases i <;> simp [sliceAt]
    rw [hsl]; ring
  have hstep1 : ∀ y₀ : ℝ,
      (∫ y₁ : ℝ, factoredGreen1D b (x 0 - y₀) *
        (factoredGreen1D b (x 1 - y₁) * φ₁ (WithLp.toLp 2 ![y₀, y₁, x 2]))) =
      factoredGreen1D b (x 0 - y₀) * φ₀ (WithLp.toLp 2 ![y₀, x 1, x 2]) := by
    intro y₀
    have hfn : (fun y₁ : ℝ ↦ factoredGreen1D b (x 0 - y₀) *
          (factoredGreen1D b (x 1 - y₁) * φ₁ (WithLp.toLp 2 ![y₀, y₁, x 2]))) =
        fun y₁ ↦ factoredGreen1D b (x 0 - y₀) *
          (factoredGreen1D b (x 1 - y₁) *
            oneMinusSqDirDerivOp 1 b φ₀ (sliceAt (WithLp.toLp 2 ![y₀, 0, x 2]) 1 y₁)) := by
      ext y₁
      have hsl : sliceAt (WithLp.toLp 2 ![y₀, 0, x 2]) 1 y₁ = WithLp.toLp 2 ![y₀, y₁, x 2] := by
        ext i; fin_cases i <;> simp [sliceAt]
      rw [hsl]
    rw [hfn, integral_const_mul,
      sliceAt_weak_step hb 1 (hφ₀_cd.of_le (by norm_num)) hφ₀_supp _ (x 1)]
    have hsl : sliceAt (WithLp.toLp 2 ![y₀, 0, x 2]) 1 (x 1) = WithLp.toLp 2 ![y₀, x 1, x 2] := by
      ext i; fin_cases i <;> simp [sliceAt]
    rw [hsl]
  have hstep0 :
      (∫ y₀ : ℝ, factoredGreen1D b (x 0 - y₀) * φ₀ (WithLp.toLp 2 ![y₀, x 1, x 2])) = φ x := by
    have hfn : (fun y₀ : ℝ ↦ factoredGreen1D b (x 0 - y₀) * φ₀ (WithLp.toLp 2 ![y₀, x 1, x 2])) =
        fun y₀ ↦ factoredGreen1D b (x 0 - y₀) *
          oneMinusSqDirDerivOp 0 b φ (sliceAt (WithLp.toLp 2 ![0, x 1, x 2]) 0 y₀) := by
      ext y₀
      have hsl : sliceAt (WithLp.toLp 2 ![0, x 1, x 2]) 0 y₀ = WithLp.toLp 2 ![y₀, x 1, x 2] := by
        ext i; fin_cases i <;> simp [sliceAt]
      rw [hsl]
    rw [hfn, sliceAt_weak_step hb 0 (hφ.of_le (by norm_num)) hφc _ (x 0)]
    have hsl : sliceAt (WithLp.toLp 2 ![0, x 1, x 2]) 0 (x 0) = x := by
      ext i; fin_cases i <;> simp [sliceAt]
    rw [hsl]
  rw [h3d_eq]; simp_rw [hstep2, hstep1]; exact hstep0

end FactoredGreen

/-! ### 2. Factored Stochastic Differentials and Kernel Definitions -/

section WeakSPDE

/-- Square-integrability of `x' ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - x')`. -/
theorem memLp_two_scaledFactoredGreenShift {b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 3)) :
    MemLp (fun x' : EuclideanSpace ℝ (Fin 3) ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - x'))
      2 volume := by
  have hsub : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ factoredGreen b (x - x')) =
      fun x' ↦ factoredGreen b (x' - x) := by
    ext x'; rw [← factoredGreen_neg, neg_sub]
  have hm : MemLp (fun x' : EuclideanSpace ℝ (Fin 3) ↦ factoredGreen b (x - x')) 2 volume := by
    rw [hsub]
    exact (memLp_two_factoredGreen hb).comp_measurePreserving
      (measurePreserving_sub_right volume x)
  exact hm.const_mul (8 * b ^ (3 / 2 : ℝ))

/-- Spatial factored smoothing kernel `8 b^{3/2} G_fact(x - ·) e_i` in `SpatialNoiseH`. -/
def factoredSpatialKernel (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : SpatialNoiseH :=
  WithLp.toLp 2 (Pi.single i ((memLp_two_scaledFactoredGreenShift hb x).toLp
    (fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - x'))))

/-- Definitional expansion of `factoredSpatialKernel`. -/
theorem factoredSpatialKernel_def (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    factoredSpatialKernel b hb i x =
      (WithLp.toLp 2 (Pi.single i ((memLp_two_scaledFactoredGreenShift hb x).toLp
        (fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - x')))) : SpatialNoiseH) := by
  rw [factoredSpatialKernel]

/-- Coordinate evaluation of `factoredSpatialKernel`. -/
@[simp]
theorem factoredSpatialKernel_apply (b : ℝ) (hb : 0 < b) (i k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    factoredSpatialKernel b hb i x k =
      if k = i then ((memLp_two_scaledFactoredGreenShift hb x).toLp
        (fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - x')) :
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) else 0 := by
  rw [factoredSpatialKernel_def]
  by_cases hki : k = i
  · subst hki; rw [PiLp.toLp_apply, Pi.single_eq_same]; simp only [↓reduceIte]
  · rw [PiLp.toLp_apply, Pi.single_eq_of_ne hki, ite_eq_right_iff.mpr fun h ↦ (hki h).elim]

/-- Almost-everywhere representative of the `i`-th coordinate of `factoredSpatialKernel`. -/
theorem coeFn_factoredSpatialKernel_self (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⇑(factoredSpatialKernel b hb i x i) =ᵐ[volume]
      fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - x') := by
  rw [factoredSpatialKernel_apply]; simp only [↓reduceIte]
  exact (memLp_two_scaledFactoredGreenShift hb x).coeFn_toLp

/-- Spatial factored smoothed differential field `dW_i^{fact}(x)`. -/
def factoredDifferentialSpatial {Ω : Type*}
    (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : Ω → ℝ :=
  V (factoredSpatialKernel b hb i x)

/-- Definitional expansion of `factoredDifferentialSpatial`. -/
theorem factoredDifferentialSpatial_def {Ω : Type*}
    (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    factoredDifferentialSpatial V b hb i x = V (factoredSpatialKernel b hb i x) := by
  rw [factoredDifferentialSpatial]

/-- Pointwise evaluation of `factoredDifferentialSpatial`. -/
@[simp]
theorem factoredDifferentialSpatial_apply {Ω : Type*}
    (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    factoredDifferentialSpatial V b hb i x ω = V (factoredSpatialKernel b hb i x) ω := by
  rw [factoredDifferentialSpatial]

/-- Square-integrability of the space-time product `(x', t) ↦ K x' * ψ t` for `K ∈ L²(ℝ³)` and
`ψ ∈ L²(ℝ)`. -/
theorem memLp_two_spaceTimeProdFun {K : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : MemLp K 2 volume) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ K p.1 * ψ p.2) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ K p.1 * ψ p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact (hK.aestronglyMeasurable.comp_fst).mul (Lp.aestronglyMeasurable ψ).comp_snd
  rw [memLp_two_iff_integrable_sq hmeas, Measure.volume_eq_prod]
  exact (hK.integrable_sq.mul_prod (Lp.memLp ψ).integrable_sq).congr
    (Filter.Eventually.of_forall fun p ↦ by ring)

/-- Square-integrability of the space-time factored kernel
`(x', t) ↦ 8 b^{3/2} G_fact(x - x') ψ(t)`. -/
theorem memLp_two_factoredTimeKernelFun {b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - p.1) * ψ p.2) 2 volume :=
  memLp_two_spaceTimeProdFun (memLp_two_scaledFactoredGreenShift hb x) ψ

/-- Space-time factored smoothing kernel `8 b^{3/2} G_fact(x - x') ψ(t) e_i` in
`SpaceTimeNoiseH`. -/
def factoredTimeTestKernel (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) : SpaceTimeNoiseH :=
  WithLp.toLp 2 (Pi.single i ((memLp_two_factoredTimeKernelFun hb x ψ).toLp
    (fun p ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - p.1) * ψ p.2)))

/-- Definitional expansion of `factoredTimeTestKernel`. -/
theorem factoredTimeTestKernel_def (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    factoredTimeTestKernel b hb i x ψ =
      (WithLp.toLp 2 (Pi.single i ((memLp_two_factoredTimeKernelFun hb x ψ).toLp
        (fun p ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - p.1) * ψ p.2))) :
        SpaceTimeNoiseH) := by
  rw [factoredTimeTestKernel]

/-- Coordinate evaluation of `factoredTimeTestKernel`. -/
@[simp]
theorem factoredTimeTestKernel_apply (b : ℝ) (hb : 0 < b) (i k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    factoredTimeTestKernel b hb i x ψ k =
      if k = i then ((memLp_two_factoredTimeKernelFun hb x ψ).toLp
        (fun p ↦ 8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - p.1) * ψ p.2) :
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ))) else 0 := by
  rw [factoredTimeTestKernel_def]
  by_cases hki : k = i
  · subst hki; rw [PiLp.toLp_apply, Pi.single_eq_same]; simp only [↓reduceIte]
  · rw [PiLp.toLp_apply, Pi.single_eq_of_ne hki, ite_eq_right_iff.mpr fun h ↦ (hki h).elim]

/-- Almost-everywhere representative of the `i`-th coordinate of `factoredTimeTestKernel`. -/
theorem coeFn_factoredTimeTestKernel_self (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(factoredTimeTestKernel b hb i x ψ i) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        8 * b ^ (3 / 2 : ℝ) * factoredGreen b (x - p.1) * ψ p.2 := by
  rw [factoredTimeTestKernel_apply]; simp only [↓reduceIte]
  exact (memLp_two_factoredTimeKernelFun hb x ψ).coeFn_toLp

/-- Space-time factored smoothed differential `dW_i^{fact}(x, ψ)`. -/
def factoredDifferential {Ω : Type*}
    (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) : Ω → ℝ :=
  V (factoredTimeTestKernel b hb i x ψ)

/-- Definitional expansion of `factoredDifferential`. -/
theorem factoredDifferential_def {Ω : Type*}
    (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    factoredDifferential V b hb i x ψ = V (factoredTimeTestKernel b hb i x ψ) := by
  rw [factoredDifferential]

/-- Pointwise evaluation of `factoredDifferential`. -/
@[simp]
theorem factoredDifferential_apply {Ω : Type*}
    (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) (ω : Ω) :
    factoredDifferential V b hb i x ψ ω = V (factoredTimeTestKernel b hb i x ψ) ω := by
  rw [factoredDifferential]

/-- Space-time white-noise test element `(x', t) ↦ φ(x') ψ(t) e_i` in `SpaceTimeNoiseH`. -/
def spaceTimeTestKernel (i : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) (ψ : Lp ℝ 2 (volume : Measure ℝ)) : SpaceTimeNoiseH :=
  WithLp.toLp 2 (Pi.single i ((memLp_two_spaceTimeProdFun hφ ψ).toLp
    (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ φ p.1 * ψ p.2)))

/-- Definitional expansion of `spaceTimeTestKernel`. -/
theorem spaceTimeTestKernel_def (i : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    spaceTimeTestKernel i φ hφ ψ =
      (WithLp.toLp 2 (Pi.single i ((memLp_two_spaceTimeProdFun hφ ψ).toLp
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ φ p.1 * ψ p.2))) : SpaceTimeNoiseH) := by
  rw [spaceTimeTestKernel]

/-- Coordinate evaluation of `spaceTimeTestKernel`. -/
@[simp]
theorem spaceTimeTestKernel_apply (i k : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    spaceTimeTestKernel i φ hφ ψ k =
      if k = i then ((memLp_two_spaceTimeProdFun hφ ψ).toLp
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ φ p.1 * ψ p.2) :
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ))) else 0 := by
  rw [spaceTimeTestKernel_def]
  by_cases hki : k = i
  · subst hki; rw [PiLp.toLp_apply, Pi.single_eq_same]; simp only [↓reduceIte]
  · rw [PiLp.toLp_apply, Pi.single_eq_of_ne hki, ite_eq_right_iff.mpr fun h ↦ (hki h).elim]

/-- Almost-everywhere representative of the `i`-th coordinate of `spaceTimeTestKernel`. -/
theorem coeFn_spaceTimeTestKernel_self (i : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ : MemLp φ 2 volume) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(spaceTimeTestKernel i φ hφ ψ i) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ φ p.1 * ψ p.2 := by
  rw [spaceTimeTestKernel_apply]; simp only [↓reduceIte]
  exact (memLp_two_spaceTimeProdFun hφ ψ).coeFn_toLp

end WeakSPDE

end Papers.arxiv_2508_17958

end
