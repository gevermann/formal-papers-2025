module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuji Watanabe, "The BCS-Bogoliubov gap
   equation with external magnetic field and the first-order phase transition",
   arXiv:2501.12609, https://arxiv.org/abs/2501.12609, DOI:
   https://doi.org/10.1088/1751-8121/ada743. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_12609.Defs
public import Papers.arxiv_2501_12609.EvenHyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Smoothness, Partial Derivatives, Monotonicity, and Critical Temperature of the BCS Gap Function

Smooth analytic formulation and qualitative analysis of the BCS-Bogoliubov gap equation function
$F(T, H, Y)$ in a constant external magnetic field $H \ge 0$, together with existence and
uniqueness of the zero-field critical temperature $\tau_1$ and concrete sign evaluations on
`sampleGapParams`.

## Main declarations

* **Gap kernel, gap function, and domains**: `gapKernel`,
  `gapKernel_eq_of_pos`, `gapKernel_at_zero`,
  `gapKernel_pos`, `gapKernel_nonneg`, `gapFun`,
  `gapDomainOpen`, `isOpen_gapDomainOpen`, `gapBox`.
* **Smoothness and uniform continuity**: `contDiffOn_gapKernel`,
  `contDiffOn_gapFun`, `contDiffOn_gapFun_box`,
  `uniformContinuousOn_gapFun_box`.
* **Exact partial derivatives, Fréchet derivative, signs, monotonicity, and $H$-factorization**:
  `partialTGapKernel`, `partialTGapFun`,
  `partialHGapFun`, `partialYGapFun`,
  `hasDerivAt_gapFun_T`, `hasDerivAt_gapFun_H`,
  `hasDerivAt_gapFun_Y`, `fderiv_gapFun_eq`,
  `partialTGapFun_neg`, `partialYGapFun_neg`,
  `partialHGapFun_at_zero`, `partialHGapFun_neg_of_pos`,
  `strictAntiOn_gapFun_H`, `strictAntiOn_gapFun_T_zero`,
  `strictAntiOn_gapFun_T`, `strictAntiOn_gapFun_Y`,
  `tendsto_gapFun_Y_atTop`, `partialHOverH`,
  `continuousOn_partialHOverH`,
  `partialHGapFun_eq_mul_partialHOverH`,
  `partialHOverH_at_zero_neg`.
* **Zero-field critical temperature $\tau_1$ and `sampleGapParams` bounds**:
  `tendsto_gapFun_zero_atTop`, `tendsto_gapFun_zero_atZero`,
  `existsUnique_criticalTemp`, `criticalTemp`,
  `criticalTemp_pos`, `criticalTemp_spec`,
  `criticalTemp_unique`, `gapFun_zero_zero_pos_of_lt`,
  `gapFun_zero_zero_neg_of_gt`, `sampleGapParams_half_zero_pos`,
  `sampleGapParams_half_lt_criticalTemp`,
  `sampleGapParams_half_maxH_neg`,
  `sampleGapParams_one_twentieth_lt_criticalTemp`,
  `sampleGapParams_one_twentieth_maxH_pos`.

## Source correspondence

Corresponds to `shuji-watanabe.TEX` (`arXiv:2501.12609`):
* Eqs. `\label{eqn:function-F}`, `\label{eqn:tau-one}`: `gapKernel`,
  `gapFun`, `gapDomainOpen`, `gapBox`, `criticalTemp`.
* Remark `\label{rmk:domaind}`, Lemma `\label{lm:properties of F}`(1)–(3), and
  Proposition `\label{prp:f}`(1)&(3): smoothness, partial derivatives, signs, monotonicity,
  $Y \to \infty$ limit, $H$-factorization `partialHOverH`, and $\tau_1$ existence/uniqueness.

## Formalization Notes

* Remark `\label{rmk:domaind}` and Lemma `\label{lm:properties of F}`(2) write
  $\partial F / \partial H < 0$ on the closed box $D$, whereas
  $\partial F / \partial H(T, 0, Y) = 0$ at $H = 0$ (`partialHGapFun_at_zero`) and
  $\partial F / \partial H < 0$ for $0 < H$ (`partialHGapFun_neg_of_pos`), which still yields
  `strictAntiOn_gapFun_H` on the closed interval.
* Lemma `\label{lm:hct}` requires $T_0 \in (0, \tau_1)$ close enough to $\tau_1$ that
  $F(T_0, 1.24\,T_0 / \mu_B, 0) \le 0$: for `sampleGapParams`, $T_0 = 1/20 < \tau_1$ gives
  $F(1/20, H, 0) > 0$ on $[0, 1.24\,T_0 / \mu_B]$ (`sampleGapParams_one_twentieth_maxH_pos`),
  whereas $T_0 = 1/2 < \tau_1$ gives $F(1/2, 1.24\,(1/2)/\mu_B, 0) < 0$
  (`sampleGapParams_half_maxH_neg`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2501_12609

/-! ### 1. Smooth gap kernel, gap function, and parameter domains -/

/-- Smooth kernel $J(T, H, Y, \xi)$ of the BCS-Bogoliubov gap equation in an external magnetic
field, defined via `sinhDivSqrt` and `coshSqrt` so it extends smoothly across $-T^2 / 2 < Y$. -/
def gapKernel (p : GapParams) (T H Y ξ : ℝ) : ℝ :=
  (1 / T) * sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
    (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T))

/-- Definitional unfolding of `gapKernel`. -/
theorem gapKernel_def (p : GapParams) (T H Y ξ : ℝ) :
    gapKernel p T H Y ξ =
      (1 / T) * sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
        (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T)) := (rfl)

/-- Whenever `0 < T`, `0 ≤ Y`, and `shiftXi p H ξ ≠ 0 ∨ 0 < Y`, `gapKernel` coincides with
$\frac{1}{E_\xi} \frac{\sinh(E_\xi / T)}{\cosh(E_\xi / T) + \cosh(\mu_B H / T)}$ where
$E_\xi = \sqrt{(\xi + a H + b H^2)^2 + Y} > 0$. -/
theorem gapKernel_eq_of_pos {p : GapParams} {T H Y ξ : ℝ} (hT : 0 < T) (hY : 0 ≤ Y)
    (hE : shiftXi p H ξ ≠ 0 ∨ 0 < Y) :
    gapKernel p T H Y ξ =
      (1 / √((shiftXi p H ξ) ^ 2 + Y)) * Real.sinh (√((shiftXi p H ξ) ^ 2 + Y) / T) /
        (Real.cosh (√((shiftXi p H ξ) ^ 2 + Y) / T) + Real.cosh (p.muB * H / T)) := by
  have hrad_pos : 0 < (shiftXi p H ξ) ^ 2 + Y :=
    hE.elim (fun hs ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) hY)
      (fun hYp ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) hYp)
  set E := √((shiftXi p H ξ) ^ 2 + Y)
  have hE_pos : 0 < E := Real.sqrt_pos.mpr hrad_pos
  have hu_pos : 0 < E / T := div_pos hE_pos hT
  have hw_eq : ((shiftXi p H ξ) ^ 2 + Y) / T ^ 2 = (E / T) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hrad_pos.le]
  rw [gapKernel_def, hw_eq, coshSqrt_sq, ← sinh_div_eq_sinhDivSqrt_sq hu_pos.ne']
  congr 1; field_simp [hT.ne', hE_pos.ne']

/-- At $H = 0$ and $Y = 0$, for $0 < T$ and $\xi \ne 0$, `gapKernel p T 0 0 ξ` reduces to
$\tanh(\xi / (2T)) / \xi$. -/
theorem gapKernel_at_zero {p : GapParams} {T ξ : ℝ} (hT : 0 < T) (hξ : ξ ≠ 0) :
    gapKernel p T 0 0 ξ = Real.tanh (ξ / (2 * T)) / ξ := by
  have hx : ξ / T ≠ 0 := div_ne_zero hξ hT.ne'
  have hshift : shiftXi p 0 ξ = ξ := by rw [shiftXi_def]; ring
  have hw : (ξ ^ 2 + 0) / T ^ 2 = (ξ / T) ^ 2 := by rw [add_zero, div_pow]
  have hz : p.muB * 0 / T = 0 := by ring
  rw [gapKernel_def, hshift, hw, hz, Real.cosh_zero, mul_div_assoc,
    ← tanh_half_div_eq_sinhDivSqrt hx, div_div, mul_comm T 2]
  field_simp [hT.ne', hξ]

/-- Strict positivity of `gapKernel p T H Y ξ` for `0 < T` and `0 ≤ Y`. -/
theorem gapKernel_pos {p : GapParams} {T H Y ξ : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    0 < gapKernel p T H Y ξ := by
  rw [gapKernel_def]
  have hw : 0 ≤ ((shiftXi p H ξ) ^ 2 + Y) / T ^ 2 :=
    div_nonneg (add_nonneg (sq_nonneg _) hY) (sq_pos_of_pos hT).le
  exact div_pos (mul_pos (one_div_pos.mpr hT) (sinhDivSqrt_pos_of_nonneg hw))
    (coshSqrt_add_pos (by linarith) (Real.cosh_pos _).le)

/-- Nonnegativity of `gapKernel p T H Y ξ` for `0 < T` and `0 ≤ Y`. -/
theorem gapKernel_nonneg {p : GapParams} {T H Y ξ : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    0 ≤ gapKernel p T H Y ξ := (gapKernel_pos hT hY).le

/-- The BCS-Bogoliubov gap equation function
$F(T, H, Y) = \int_{-\hbar\omega_D}^{\hbar\omega_D} J(T, H, Y, \xi)\,d\xi - \frac{1}{U_1}$. -/
def gapFun (p : GapParams) (T H Y : ℝ) : ℝ :=
  (∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD), gapKernel p T H Y ξ) - 1 / p.u1

/-- Definitional unfolding of `gapFun`. -/
theorem gapFun_def (p : GapParams) (T H Y : ℝ) :
    gapFun p T H Y =
      (∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD), gapKernel p T H Y ξ) - 1 / p.u1 := (rfl)

/-- Open parameter domain $\{(T, H, Y) \in \mathbb{R}^3 : 0 < T \text{ and } -T^2 / 2 < Y\}$. -/
def gapDomainOpen : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ -(q.1 ^ 2) / 2 < q.2.2}

/-- Definitional unfolding of `gapDomainOpen`. -/
theorem gapDomainOpen_def :
    gapDomainOpen = {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ -(q.1 ^ 2) / 2 < q.2.2} := (rfl)

/-- Membership characterization for `gapDomainOpen`. -/
@[simp]
theorem mem_gapDomainOpen {q : ℝ × ℝ × ℝ} :
    q ∈ gapDomainOpen ↔ 0 < q.1 ∧ -(q.1 ^ 2) / 2 < q.2.2 := by rw [gapDomainOpen_def]; rfl

/-- `gapDomainOpen` is an open subset of `ℝ × ℝ × ℝ`. -/
theorem isOpen_gapDomainOpen : IsOpen gapDomainOpen := by
  rw [gapDomainOpen_def]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (by fun_prop) (continuous_snd.comp continuous_snd))

/-- Compact parameter box $D = [T_0, \tau] \times [0, 1.24\,T_0 / \mu_B] \times [0, Y_0]$. -/
def gapBox (p : GapParams) (T₀ τ Y₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc T₀ τ ×ˢ Set.Icc 0 (1.24 * T₀ / p.muB) ×ˢ Set.Icc 0 Y₀

/-- Definitional unfolding of `gapBox`. -/
theorem gapBox_def (p : GapParams) (T₀ τ Y₀ : ℝ) :
    gapBox p T₀ τ Y₀ = Set.Icc T₀ τ ×ˢ Set.Icc 0 (1.24 * T₀ / p.muB) ×ˢ Set.Icc 0 Y₀ := (rfl)

/-- Membership characterization for `gapBox`. -/
@[simp]
theorem mem_gapBox {p : GapParams} {T₀ τ Y₀ : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ gapBox p T₀ τ Y₀ ↔
      q.1 ∈ Set.Icc T₀ τ ∧ q.2.1 ∈ Set.Icc 0 (1.24 * T₀ / p.muB) ∧ q.2.2 ∈ Set.Icc 0 Y₀ := by
  rw [gapBox_def]; rfl

private lemma isCompact_gapBox (p : GapParams) (T₀ τ Y₀ : ℝ) : IsCompact (gapBox p T₀ τ Y₀) := by
  rw [gapBox_def]; exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma gapBox_subset_gapDomainOpen (p : GapParams) {T₀ τ Y₀ : ℝ} (hT₀ : 0 < T₀) :
    gapBox p T₀ τ Y₀ ⊆ gapDomainOpen := fun q hq ↦ by
  rw [mem_gapBox] at hq
  have hT : 0 < q.1 := lt_of_lt_of_le hT₀ hq.1.1
  have hsq : 0 < q.1 ^ 2 := sq_pos_of_pos hT
  exact mem_gapDomainOpen.mpr ⟨hT, lt_of_lt_of_le (by linarith) hq.2.2.1⟩

private lemma mem_gapDomainOpen_of_nonneg {T H Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    (T, H, Y) ∈ gapDomainOpen :=
  mem_gapDomainOpen.mpr ⟨hT, by linarith [sq_pos_of_pos hT]⟩

/-! ### 2. Smoothness and uniform continuity -/

private lemma arg_gt_neg_half_of_mem_gapDomainOpen (p : GapParams) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ gapDomainOpen) (ξ : ℝ) :
    -(1 / 2 : ℝ) < ((shiftXi p q.2.1 ξ) ^ 2 + q.2.2) / q.1 ^ 2 := by
  rw [mem_gapDomainOpen] at hq
  have hdiv := div_lt_div_of_pos_right
    (lt_of_lt_of_le hq.2 (le_add_of_nonneg_left (sq_nonneg (shiftXi p q.2.1 ξ))))
    (sq_pos_of_pos hq.1)
  have hlhs : -(q.1 ^ 2) / 2 / q.1 ^ 2 = -(1 / 2 : ℝ) := by field_simp [hq.1.ne']
  rwa [hlhs] at hdiv

private lemma gapKernel_denom_pos (p : GapParams) {q : ℝ × ℝ × ℝ} (hq : q ∈ gapDomainOpen)
    (ξ : ℝ) :
    0 < coshSqrt (((shiftXi p q.2.1 ξ) ^ 2 + q.2.2) / q.1 ^ 2) +
      Real.cosh (p.muB * q.2.1 / q.1) :=
  coshSqrt_add_pos (by linarith [arg_gt_neg_half_of_mem_gapDomainOpen p hq ξ]) (Real.cosh_pos _).le

private lemma continuous_shiftXi (p : GapParams) (H : ℝ) :
    Continuous (fun ξ ↦ shiftXi p H ξ) := by
  have h : (fun ξ ↦ shiftXi p H ξ) = fun ξ ↦ ξ + p.a * H + p.b * H ^ 2 := by
    ext ξ; rw [shiftXi_def]
  rw [h]; fun_prop

private lemma continuous_gapKernel_slice (p : GapParams) {T H Y : ℝ}
    (hq : (T, H, Y) ∈ gapDomainOpen) :
    Continuous (fun ξ ↦ gapKernel p T H Y ξ) := by
  have hsh := continuous_shiftXi p H
  have h : (fun ξ ↦ gapKernel p T H Y ξ) = fun ξ ↦
      (1 / T) * sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
        (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T)) := by
    ext ξ; rw [gapKernel_def]
  rw [h]
  exact Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦ (gapKernel_denom_pos p hq ξ).ne'

/-- `gapKernel` is $C^\infty$ jointly in $((T, H, Y), \xi)$ on `gapDomainOpen ×ˢ Set.univ`. -/
theorem contDiffOn_gapKernel (p : GapParams) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ gapKernel p q.1.1 q.1.2.1 q.1.2.2 q.2)
      (gapDomainOpen ×ˢ Set.univ) := by
  have hshift : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ shiftXi p q.1.2.1 q.2) := by
    have h : (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ shiftXi p q.1.2.1 q.2) =
        fun q ↦ q.2 + p.a * q.1.2.1 + p.b * q.1.2.1 ^ 2 := by ext q; rw [shiftXi_def]
    rw [h]; fun_prop
  have hw : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ ((shiftXi p q.1.2.1 q.2) ^ 2 + q.1.2.2) / q.1.1 ^ 2)
      (gapDomainOpen ×ˢ Set.univ) :=
    ContDiffOn.div ((hshift.pow 2 |>.add (by fun_prop)).contDiffOn) (by fun_prop) fun q hq ↦
      (sq_pos_of_pos (mem_gapDomainOpen.mp hq.1).1).ne'
  have hz : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ p.muB * q.1.2.1 / q.1.1)
      (gapDomainOpen ×ˢ Set.univ) :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun q hq ↦ (mem_gapDomainOpen.mp hq.1).1.ne'
  have hinvT : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ 1 / q.1.1)
      (gapDomainOpen ×ˢ Set.univ) :=
    ContDiffOn.div contDiffOn_const (by fun_prop) fun q hq ↦ (mem_gapDomainOpen.mp hq.1).1.ne'
  have hnum := hinvT.mul (contDiff_sinhDivSqrt.comp_contDiffOn hw)
  have hden := (contDiff_coshSqrt.comp_contDiffOn hw).add (Real.contDiff_cosh.comp_contDiffOn hz)
  refine (hnum.div hden fun q hq ↦ (gapKernel_denom_pos p hq.1 q.2).ne').congr fun q _ ↦ ?_
  rw [gapKernel_def]; rfl

private lemma intervalIntegral_unit_eq_subtype (ψ : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, ψ t) =
      ∫ y : Set.Icc (0 : ℝ) 1, (1 : ℝ) • ψ y.1 ∂(Measure.comap Subtype.val volume) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)
      (Measure.comap Subtype.val volume) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [hemb.map_comap, Subtype.range_coe]
  rw [← hmap, hemb.integral_map]; simp

private lemma integrable_one_comap_Icc :
    Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (Measure.comap Subtype.val volume) := by
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hfin : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
    refine ⟨?_⟩; rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top
  exact integrable_const (1 : ℝ)

/-- `gapFun p` is $C^\infty$ on the open domain `gapDomainOpen`. -/
theorem contDiffOn_gapFun (p : GapParams) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ gapFun p q.1 q.2.1 q.2.2) gapDomainOpen := by
  set a := -p.hbar * p.omegaD
  set b := p.hbar * p.omegaD
  suffices hint : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ ↦ ∫ ξ in a..b, gapKernel p q.1 q.2.1 q.2.2 ξ) gapDomainOpen by
    refine (hint.sub (contDiffOn_const (c := 1 / p.u1))).congr fun _ _ ↦ ?_
    rw [gapFun_def]
  by_cases hab : b - a = 0
  · simp [show a = b by linarith, contDiffOn_const]
  · let ι : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ (b - a) * y.1 + a
    have hunit : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ × ℝ ↦ ∫ y : Set.Icc (0 : ℝ) 1, (1 : ℝ) • gapKernel p q.1 q.2.1 q.2.2 (ι y)
          ∂(Measure.comap Subtype.val volume)) gapDomainOpen :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
        (F := fun z : (ℝ × ℝ × ℝ) × ℝ ↦ gapKernel p z.1.1 z.1.2.1 z.1.2.2 z.2)
        integrable_one_comap_Icc (by fun_prop) (isOpen_gapDomainOpen.prod isOpen_univ)
        (contDiffOn_gapKernel p) (fun _ hq _ ↦ ⟨hq, trivial⟩)
    refine (hunit.const_smul (b - a)).congr fun q _ ↦ ?_
    change ∫ ξ in a..b, gapKernel p q.1 q.2.1 q.2.2 ξ = (b - a) • _
    rw [← intervalIntegral_unit_eq_subtype (fun t ↦ gapKernel p q.1 q.2.1 q.2.2 ((b - a) * t + a)),
      intervalIntegral.integral_comp_mul_add (fun ξ ↦ gapKernel p q.1 q.2.1 q.2.2 ξ) hab]
    simp [smul_eq_mul, mul_inv_cancel_left₀ hab]

/-- On the compact box `gapBox p T₀ τ Y₀` with `0 < T₀`, `gapFun p` is $C^1$. -/
theorem contDiffOn_gapFun_box {p : GapParams} {T₀ τ Y₀ : ℝ} (hT₀ : 0 < T₀) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ gapFun p q.1 q.2.1 q.2.2) (gapBox p T₀ τ Y₀) :=
  ((contDiffOn_gapFun p).of_le (by simp)).mono (gapBox_subset_gapDomainOpen p hT₀)

/-- On the compact box `gapBox p T₀ τ Y₀` with `0 < T₀`, `gapFun p` is uniformly continuous. -/
theorem uniformContinuousOn_gapFun_box {p : GapParams} {T₀ τ Y₀ : ℝ} (hT₀ : 0 < T₀) :
    UniformContinuousOn (fun q : ℝ × ℝ × ℝ ↦ gapFun p q.1 q.2.1 q.2.2) (gapBox p T₀ τ Y₀) :=
  (isCompact_gapBox p T₀ τ Y₀).uniformContinuousOn_of_continuous
    (contDiffOn_gapFun_box hT₀).continuousOn

/-! ### 3. Exact partial derivatives, Fréchet derivative, signs, and monotonicity -/

/-- Exact temperature partial derivative $\partial_T J(T, H, Y, \xi)$ of `gapKernel`. -/
def partialTGapKernel (p : GapParams) (T H Y ξ : ℝ) : ℝ :=
  let s := shiftXi p H ξ; let w := (s ^ 2 + Y) / T ^ 2; let z₁ := p.muB * H / T;
  -(1 / T ^ 2) * (1 + coshSqrt w * Real.cosh z₁ - z₁ * Real.sinh z₁ * sinhDivSqrt w) /
    (coshSqrt w + Real.cosh z₁) ^ 2

/-- Definitional unfolding of `partialTGapKernel`. -/
theorem partialTGapKernel_def (p : GapParams) (T H Y ξ : ℝ) :
    partialTGapKernel p T H Y ξ =
      let s := shiftXi p H ξ; let w := (s ^ 2 + Y) / T ^ 2; let z₁ := p.muB * H / T;
      -(1 / T ^ 2) * (1 + coshSqrt w * Real.cosh z₁ - z₁ * Real.sinh z₁ * sinhDivSqrt w) /
        (coshSqrt w + Real.cosh z₁) ^ 2 := (rfl)

/-- Exact temperature partial derivative $\partial_T F(T, H, Y)$ of `gapFun`. -/
def partialTGapFun (p : GapParams) (T H Y : ℝ) : ℝ :=
  ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD), partialTGapKernel p T H Y ξ

/-- Definitional unfolding of `partialTGapFun`. -/
theorem partialTGapFun_def (p : GapParams) (T H Y : ℝ) :
    partialTGapFun p T H Y =
      ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD), partialTGapKernel p T H Y ξ := (rfl)

/-- Exact magnetic-field partial derivative $\partial_H F(T, H, Y)$ of `gapFun`. -/
def partialHGapFun (p : GapParams) (T H Y : ℝ) : ℝ :=
  let s₀ := p.a * H + p.b * H ^ 2; let c := Real.cosh (p.muB * H / T);
  let g := fun s : ℝ ↦ sinhDivSqrt ((s ^ 2 + Y) / T ^ 2) / (coshSqrt ((s ^ 2 + Y) / T ^ 2) + c);
  ((p.a + 2 * p.b * H) / T) * (g (p.hbar * p.omegaD + s₀) - g (-p.hbar * p.omegaD + s₀)) -
    (p.muB / T ^ 2) * Real.sinh (p.muB * H / T) *
      ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
        sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
          (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + c) ^ 2

/-- Definitional unfolding of `partialHGapFun`. -/
theorem partialHGapFun_def (p : GapParams) (T H Y : ℝ) :
    partialHGapFun p T H Y =
      let s₀ := p.a * H + p.b * H ^ 2; let c := Real.cosh (p.muB * H / T);
      let g := fun s : ℝ ↦
        sinhDivSqrt ((s ^ 2 + Y) / T ^ 2) / (coshSqrt ((s ^ 2 + Y) / T ^ 2) + c);
      ((p.a + 2 * p.b * H) / T) * (g (p.hbar * p.omegaD + s₀) - g (-p.hbar * p.omegaD + s₀)) -
        (p.muB / T ^ 2) * Real.sinh (p.muB * H / T) *
          ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
            sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
              (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + c) ^ 2 := (rfl)

/-- Exact gap-squared partial derivative $\partial_Y F(T, H, Y)$ of `gapFun`. -/
def partialYGapFun (p : GapParams) (T H Y : ℝ) : ℝ :=
  ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
    (1 / T ^ 3) *
      (((coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T)) *
          sinhDivSqrtDeriv (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) -
        sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) ^ 2 / 2) /
        (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T)) ^ 2)

/-- Definitional unfolding of `partialYGapFun`. -/
theorem partialYGapFun_def (p : GapParams) (T H Y : ℝ) :
    partialYGapFun p T H Y =
      ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
        (1 / T ^ 3) *
          (((coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T)) *
              sinhDivSqrtDeriv (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) -
            sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) ^ 2 / 2) /
            (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T)) ^ 2) := (rfl)

private def ratioDeriv (w c : ℝ) : ℝ :=
  ((coshSqrt w + c) * sinhDivSqrtDeriv w - sinhDivSqrt w ^ 2 / 2) / (coshSqrt w + c) ^ 2

private lemma continuousOn_ratioDeriv_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    {w c : X → ℝ} (hw : ContinuousOn w s) (hc : ContinuousOn c s)
    (hgt : ∀ x ∈ s, -1 < w x) (hnn : ∀ x ∈ s, 0 ≤ c x) :
    ContinuousOn (fun x ↦ ratioDeriv (w x) (c x)) s :=
  ContinuousOn.div
    (((continuous_coshSqrt.comp_continuousOn hw |>.add hc).mul
      (continuous_sinhDivSqrtDeriv.comp_continuousOn hw)).sub
      (((continuous_sinhDivSqrt.comp_continuousOn hw).pow 2).div_const 2))
    ((continuous_coshSqrt.comp_continuousOn hw |>.add hc).pow 2)
    fun x hx ↦ pow_ne_zero 2 (coshSqrt_add_pos (hgt x hx) (hnn x hx)).ne'

private lemma continuous_ratioDeriv_comp {X : Type*} [TopologicalSpace X]
    {w c : X → ℝ} (hw : Continuous w) (hc : Continuous c)
    (hgt : ∀ x, -1 < w x) (hnn : ∀ x, 0 ≤ c x) :
    Continuous (fun x ↦ ratioDeriv (w x) (c x)) :=
  continuousOn_univ.mp (continuousOn_ratioDeriv_comp hw.continuousOn hc.continuousOn
    (fun x _ ↦ hgt x) (fun x _ ↦ hnn x))

private lemma hasDerivAt_of_eq {f₁ f₂ : ℝ → ℝ} {d₁ d₂ x : ℝ} (h : HasDerivAt f₁ d₁ x)
    (hf : ∀ t, f₂ t = f₁ t) (hd : d₂ = d₁) : HasDerivAt f₂ d₂ x := by
  have hfeq : f₂ = f₁ := funext hf; rwa [hfeq, hd]

private lemma hasDerivAt_sinhDivSqrt_div_coshSqrt_add_fun {w c : ℝ → ℝ} {w' c' x : ℝ}
    (hw : HasDerivAt w w' x) (hc : HasDerivAt c c' x)
    (hw_gt : -1 < w x) (hc_nn : 0 ≤ c x) :
    HasDerivAt (fun t ↦ sinhDivSqrt (w t) / (coshSqrt (w t) + c t))
      (w' * ratioDeriv (w x) (c x) - c' * sinhDivSqrt (w x) / (coshSqrt (w x) + c x) ^ 2) x := by
  have hS : HasDerivAt (fun t ↦ sinhDivSqrt (w t)) (sinhDivSqrtDeriv (w x) * w') x :=
    hasDerivAt_of_eq ((hasDerivAt_sinhDivSqrt (w x)).comp x hw) (fun _ ↦ rfl) rfl
  have hC : HasDerivAt (fun t ↦ coshSqrt (w t) + c t) (sinhDivSqrt (w x) / 2 * w' + c') x :=
    hasDerivAt_of_eq (((hasDerivAt_coshSqrt (w x)).comp x hw).add hc) (fun _ ↦ rfl) rfl
  refine hasDerivAt_of_eq (hS.div hC (coshSqrt_add_pos hw_gt hc_nn).ne') (fun _ ↦ rfl) ?_
  dsimp [ratioDeriv]; ring

private lemma hasDerivAt_gapKernel_T (p : GapParams) {T H Y : ℝ}
    (hq : (T, H, Y) ∈ gapDomainOpen) (ξ : ℝ) :
    HasDerivAt (fun t ↦ gapKernel p t H Y ξ) (partialTGapKernel p T H Y ξ) T := by
  have hT : T ≠ 0 := (mem_gapDomainOpen.mp hq).1.ne'
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT
  set A := (shiftXi p H ξ) ^ 2 + Y; set w := A / T ^ 2; set z₁ := p.muB * H / T
  have hw_deriv : HasDerivAt (fun t : ℝ ↦ A / t ^ 2) (-2 * w / T) T :=
    hasDerivAt_of_eq ((hasDerivAt_const T A).div (hasDerivAt_pow 2 T) hT2) (fun _ ↦ rfl)
      (by simp only [w]; field_simp [hT]; ring)
  have hz_deriv : HasDerivAt (fun t : ℝ ↦ p.muB * H / t) (-z₁ / T) T :=
    hasDerivAt_of_eq ((hasDerivAt_const T (p.muB * H)).div (hasDerivAt_id' T) hT) (fun _ ↦ rfl)
      (by simp only [z₁]; field_simp [hT]; ring)
  have hinv_deriv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / T ^ 2)) T :=
    hasDerivAt_of_eq (hasDerivAt_inv hT) (fun _ ↦ by simp [one_div]) (by simp [one_div])
  have hN_deriv : HasDerivAt (fun t : ℝ ↦ (1 / t) * sinhDivSqrt (A / t ^ 2))
      (-(1 / T ^ 2) * coshSqrt w) T :=
    hasDerivAt_of_eq (hinv_deriv.mul ((hasDerivAt_sinhDivSqrt w).comp T hw_deriv)) (fun _ ↦ rfl)
      (by dsimp only [Function.comp_apply, w]; rw [← two_mul_mul_sinhDivSqrtDeriv_add w]; ring)
  have hD_deriv : HasDerivAt (fun t : ℝ ↦ coshSqrt (A / t ^ 2) + Real.cosh (p.muB * H / t))
      (-(1 / T) * (w * sinhDivSqrt w + z₁ * Real.sinh z₁)) T :=
    hasDerivAt_of_eq (((hasDerivAt_coshSqrt w).comp T hw_deriv).add
      ((Real.hasDerivAt_cosh z₁).comp T hz_deriv)) (fun _ ↦ rfl) (by ring)
  refine hasDerivAt_of_eq (hN_deriv.div hD_deriv (gapKernel_denom_pos p hq ξ).ne')
    (fun t ↦ gapKernel_def p t H Y ξ) ?_
  rw [partialTGapKernel_def]
  change -(1 / T ^ 2) * (1 + coshSqrt w * Real.cosh z₁ - z₁ * Real.sinh z₁ * sinhDivSqrt w) /
      (coshSqrt w + Real.cosh z₁) ^ 2 =
    (-(1 / T ^ 2) * coshSqrt w * (coshSqrt w + Real.cosh z₁) -
        1 / T * sinhDivSqrt w * (-(1 / T) * (w * sinhDivSqrt w + z₁ * Real.sinh z₁))) /
      (coshSqrt w + Real.cosh z₁) ^ 2
  congr 1; linear_combination (1 / T ^ 2) * coshSqrt_sq_sub_mul_sinhDivSqrt_sq w

private lemma hasDerivAt_slice_integral {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) {x₀ a b : ℝ}
    (hx₀ : ∀ t, (x₀, t) ∈ U) {g' : ℝ → ℝ}
    (hg' : ∀ t, HasDerivAt (fun x ↦ G (x, t)) (g' t) x₀) :
    HasDerivAt (fun x ↦ ∫ t in a..b, G (x, t)) (∫ t in a..b, g' t) x₀ := by
  have hsub : {x₀} ×ˢ Set.uIcc a b ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, _⟩; obtain rfl : x = x₀ := Set.mem_singleton_iff.mp hx; exact hx₀ t
  have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub).2
  have heq : (fun t ↦ fderiv ℝ G (x₀, t) (1, 0)) = g' := by
    ext t; have hz : (x₀, t) ∈ U := hx₀ t
    have hfd := ((hG.differentiableOn one_ne_zero (x₀, t) hz).differentiableAt
      (hU.mem_nhds hz)).hasFDerivAt
    exact (hfd.comp_hasDerivAt x₀ ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ t))).unique
      (hg' t)
  rwa [heq] at hparam

/-- Temperature derivative of `gapFun` on `gapDomainOpen`. -/
theorem hasDerivAt_gapFun_T (p : GapParams) {T H Y : ℝ} (hq : (T, H, Y) ∈ gapDomainOpen) :
    HasDerivAt (fun t ↦ gapFun p t H Y) (partialTGapFun p T H Y) T := by
  let U : Set (ℝ × ℝ) := {x | (x.1, H, Y) ∈ gapDomainOpen}
  have hG : ContDiffOn ℝ 1 (fun x : ℝ × ℝ ↦ gapKernel p x.1 H Y x.2) U :=
    ((contDiffOn_gapKernel p).of_le (by simp)).comp
      (by fun_prop : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ ((x.1, H, Y), x.2))).contDiffOn
      fun _ hx ↦ ⟨hx, trivial⟩
  have hint := hasDerivAt_slice_integral (isOpen_gapDomainOpen.preimage (by fun_prop)) hG
    (a := -p.hbar * p.omegaD) (b := p.hbar * p.omegaD) (fun _ ↦ hq) (hasDerivAt_gapKernel_T p hq)
  rw [partialTGapFun_def]
  exact hasDerivAt_of_eq (hint.sub_const (1 / p.u1)) (fun t ↦ gapFun_def p t H Y) rfl

/-- Gap-squared derivative of `gapFun` on `gapDomainOpen`. -/
theorem hasDerivAt_gapFun_Y (p : GapParams) {T H Y : ℝ} (hq : (T, H, Y) ∈ gapDomainOpen) :
    HasDerivAt (fun y ↦ gapFun p T H y) (partialYGapFun p T H Y) Y := by
  let U : Set (ℝ × ℝ) := {x | (T, H, x.1) ∈ gapDomainOpen}
  have hG : ContDiffOn ℝ 1 (fun x : ℝ × ℝ ↦ gapKernel p T H x.1 x.2) U :=
    ((contDiffOn_gapKernel p).of_le (by simp)).comp
      (by fun_prop : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ ((T, H, x.1), x.2))).contDiffOn
      fun _ hx ↦ ⟨hx, trivial⟩
  have hg' : ∀ ξ, HasDerivAt (fun y ↦ gapKernel p T H y ξ)
      ((1 / T ^ 3) * ratioDeriv (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) (Real.cosh (p.muB * H / T)))
      Y := fun ξ ↦ by
    have hw := hasDerivAt_of_eq
      (((hasDerivAt_id' Y).const_add ((shiftXi p H ξ) ^ 2)).div_const (T ^ 2))
      (fun _ ↦ rfl) (by ring : (1 : ℝ) / T ^ 2 = _)
    have hcore := hasDerivAt_sinhDivSqrt_div_coshSqrt_add_fun hw
      (hasDerivAt_const Y (Real.cosh (p.muB * H / T)))
      (by linarith [arg_gt_neg_half_of_mem_gapDomainOpen p hq ξ]) (Real.cosh_pos _).le
    exact hasDerivAt_of_eq (hcore.const_mul (1 / T))
      (fun y ↦ by rw [gapKernel_def, mul_div_assoc]) (by ring)
  have hint := hasDerivAt_slice_integral (isOpen_gapDomainOpen.preimage (by fun_prop)) hG
    (a := -p.hbar * p.omegaD) (b := p.hbar * p.omegaD) (fun _ ↦ hq) hg'
  rw [partialYGapFun_def]; dsimp only [ratioDeriv] at hint
  exact hasDerivAt_of_eq (hint.sub_const (1 / p.u1)) (fun y ↦ gapFun_def p T H y) rfl

/-- Magnetic-field derivative of `gapFun` on `gapDomainOpen`. -/
theorem hasDerivAt_gapFun_H (p : GapParams) {T H Y : ℝ} (hq : (T, H, Y) ∈ gapDomainOpen) :
    HasDerivAt (fun h ↦ gapFun p T h Y) (partialHGapFun p T H Y) H := by
  have hT : T ≠ 0 := (mem_gapDomainOpen.mp hq).1.ne'
  let U : Set (ℝ × ℝ) := {x | (T, x.1, Y) ∈ gapDomainOpen}
  have hG : ContDiffOn ℝ 1 (fun x : ℝ × ℝ ↦ gapKernel p T x.1 Y x.2) U :=
    ((contDiffOn_gapKernel p).of_le (by simp)).comp
      (by fun_prop : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ ((T, x.1, Y), x.2))).contDiffOn
      fun _ hx ↦ ⟨hx, trivial⟩
  set s₀ := p.a * H + p.b * H ^ 2; set c := Real.cosh (p.muB * H / T)
  let g : ℝ → ℝ := fun s ↦ sinhDivSqrt ((s ^ 2 + Y) / T ^ 2) / (coshSqrt ((s ^ 2 + Y) / T ^ 2) + c)
  let g' : ℝ → ℝ := fun s ↦ (2 * s / T ^ 2) * ratioDeriv ((s ^ 2 + Y) / T ^ 2) c
  have hg_arg_gt : ∀ s : ℝ, -(1 / 2 : ℝ) < (s ^ 2 + Y) / T ^ 2 := fun s ↦ by
    have hq' := mem_gapDomainOpen.mp hq
    have hdiv := div_lt_div_of_pos_right
      (lt_of_lt_of_le hq'.2 (le_add_of_nonneg_left (sq_nonneg s))) (sq_pos_of_pos hq'.1)
    have hlhs : -(T ^ 2) / 2 / T ^ 2 = -(1 / 2 : ℝ) := by field_simp [hT]
    rwa [hlhs] at hdiv
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hw_s : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + Y) / T ^ 2) (2 * s / T ^ 2) s :=
      hasDerivAt_of_eq (((hasDerivAt_pow 2 s).add_const Y).div_const (T ^ 2)) (fun _ ↦ rfl)
        (by ring)
    exact hasDerivAt_of_eq (hasDerivAt_sinhDivSqrt_div_coshSqrt_add_fun hw_s
      (hasDerivAt_const s c) (by linarith [hg_arg_gt s]) (Real.cosh_pos _).le)
      (fun _ ↦ rfl) (by dsimp [g']; ring)
  let k' : ℝ → ℝ := fun ξ ↦ ((p.a + 2 * p.b * H) / T) * g' (ξ + s₀) -
    (p.muB / T ^ 2) * Real.sinh (p.muB * H / T) *
      (sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
        (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + c) ^ 2)
  have hk_deriv : ∀ ξ : ℝ, HasDerivAt (fun h ↦ gapKernel p T h Y ξ) (k' ξ) H := fun ξ ↦ by
    have hs_eq : shiftXi p H ξ = ξ + s₀ := by rw [shiftXi_def]; ring
    have hs_deriv : HasDerivAt (fun h ↦ shiftXi p h ξ) (p.a + 2 * p.b * H) H :=
      hasDerivAt_of_eq (((hasDerivAt_const H ξ).add ((hasDerivAt_id' H).const_mul p.a)).add
        ((hasDerivAt_pow 2 H).const_mul p.b)) (fun h ↦ shiftXi_def p h ξ) (by ring)
    have hw_h : HasDerivAt (fun h ↦ ((shiftXi p h ξ) ^ 2 + Y) / T ^ 2)
        (2 * (ξ + s₀) * (p.a + 2 * p.b * H) / T ^ 2) H :=
      hasDerivAt_of_eq (((hs_deriv.pow 2).add_const Y).div_const (T ^ 2)) (fun _ ↦ rfl)
        (by rw [hs_eq]; ring)
    have hc_h : HasDerivAt (fun h ↦ Real.cosh (p.muB * h / T))
        ((p.muB / T) * Real.sinh (p.muB * H / T)) H :=
      hasDerivAt_of_eq ((Real.hasDerivAt_cosh (p.muB * H / T)).comp H
        (((hasDerivAt_id' H).const_mul p.muB).div_const T)) (fun _ ↦ rfl) (by ring)
    have hcore := hasDerivAt_sinhDivSqrt_div_coshSqrt_add_fun hw_h hc_h
      (by linarith [arg_gt_neg_half_of_mem_gapDomainOpen p hq ξ]) (Real.cosh_pos _).le
    refine hasDerivAt_of_eq (hcore.const_mul (1 / T))
      (fun h ↦ by rw [gapKernel_def, mul_div_assoc]) ?_
    dsimp only [k', g']; rw [hs_eq]; ring
  have hint := hasDerivAt_slice_integral (isOpen_gapDomainOpen.preimage (by fun_prop)) hG
    (a := -p.hbar * p.omegaD) (b := p.hbar * p.omegaD) (fun _ ↦ hq) hk_deriv
  have hg'_cont : Continuous (fun ξ ↦ g' (ξ + s₀)) :=
    (by fun_prop : Continuous fun ξ ↦ 2 * (ξ + s₀) / T ^ 2).mul
      (continuous_ratioDeriv_comp (by fun_prop) continuous_const
        (fun ξ ↦ by linarith [hg_arg_gt (ξ + s₀)]) (fun _ ↦ (Real.cosh_pos _).le))
  have h2_cont : Continuous (fun ξ ↦
      sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
        (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + c) ^ 2) := by
    have hsh := continuous_shiftXi p H
    exact Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦
      pow_ne_zero 2 (gapKernel_denom_pos p hq ξ).ne'
  set a := -p.hbar * p.omegaD; set b := p.hbar * p.omegaD
  have hftc : (∫ ξ in a..b, g' (ξ + s₀)) = g (b + s₀) - g (a + s₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ξ ↦ g (ξ + s₀))
      (f' := fun ξ ↦ g' (ξ + s₀))
      (fun ξ _ ↦ hasDerivAt_of_eq ((hg_deriv (ξ + s₀)).comp ξ ((hasDerivAt_id' ξ).add_const s₀))
        (fun _ ↦ rfl) (by ring)) (hg'_cont.intervalIntegrable a b)
  have hint_eq : (∫ ξ in a..b, k' ξ) = partialHGapFun p T H Y := by
    dsimp [k']; rw [intervalIntegral.integral_sub
      ((hg'_cont.const_mul _).intervalIntegrable a b)
      ((h2_cont.const_mul _).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hftc, partialHGapFun_def]
  rw [← hint_eq]
  exact hasDerivAt_of_eq (hint.sub_const (1 / p.u1)) (fun h ↦ gapFun_def p T h Y) rfl

/-- Explicit formula for the Fréchet derivative of `gapFun p` on `gapDomainOpen`. -/
theorem fderiv_gapFun_eq (p : GapParams) {T H Y : ℝ} (hq : (T, H, Y) ∈ gapDomainOpen)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ gapFun p q.1 q.2.1 q.2.2) (T, H, Y) v =
      v.1 * partialTGapFun p T H Y + v.2.1 * partialHGapFun p T H Y +
        v.2.2 * partialYGapFun p T H Y := by
  set F : ℝ × ℝ × ℝ → ℝ := fun q ↦ gapFun p q.1 q.2.1 q.2.2
  have hfd : HasFDerivAt F (fderiv ℝ F (T, H, Y)) (T, H, Y) :=
    (((contDiffOn_gapFun p).of_le (by simp)).differentiableOn one_ne_zero (T, H, Y) hq)
      |>.differentiableAt (isOpen_gapDomainOpen.mem_nhds hq) |>.hasFDerivAt
  set L := fderiv ℝ F (T, H, Y)
  have hL_T : L (1, 0, 0) = partialTGapFun p T H Y := by
    have hd : HasDerivAt (fun t ↦ gapFun p t H Y) (L (1, 0, 0)) T :=
      hasDerivAt_of_eq
        (hfd.comp_hasDerivAt T ((hasDerivAt_id' T).prodMk (hasDerivAt_const T (H, Y))))
        (fun _ ↦ rfl) rfl
    exact hd.unique (hasDerivAt_gapFun_T p hq)
  have hL_H : L (0, 1, 0) = partialHGapFun p T H Y := by
    have hd : HasDerivAt (fun h ↦ gapFun p T h Y) (L (0, 1, 0)) H :=
      hasDerivAt_of_eq (hfd.comp_hasDerivAt H
        ((hasDerivAt_const H T).prodMk ((hasDerivAt_id' H).prodMk (hasDerivAt_const H Y))))
        (fun _ ↦ rfl) rfl
    exact hd.unique (hasDerivAt_gapFun_H p hq)
  have hL_Y : L (0, 0, 1) = partialYGapFun p T H Y := by
    have hd : HasDerivAt (fun y ↦ gapFun p T H y) (L (0, 0, 1)) Y :=
      hasDerivAt_of_eq (hfd.comp_hasDerivAt Y
        ((hasDerivAt_const Y T).prodMk ((hasDerivAt_const Y H).prodMk (hasDerivAt_id' Y))))
        (fun _ ↦ rfl) rfl
    exact hd.unique (hasDerivAt_gapFun_Y p hq)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hL_T, hL_H, hL_Y]; simp [smul_eq_mul]

private lemma intervalIntegral_neg_of_forall_neg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_neg : ∀ x, f x < 0) :
    (∫ x in a..b, f x) < 0 := by
  have hpos : 0 < ∫ x in a..b, -f x :=
    intervalIntegral.integral_pos hab hf_cont.neg.continuousOn
      (fun x _ ↦ (neg_pos.mpr (hf_neg x)).le)
      ⟨a, Set.left_mem_Icc.mpr hab.le, neg_pos.mpr (hf_neg a)⟩
  rw [intervalIntegral.integral_neg] at hpos; linarith

/-- Strict negativity of $\partial_T F(T, H, Y)$ when `p.IsPositive`, `0 < T`, `0 ≤ H`,
`p.muB * H / T ≤ 1.245`, and `0 ≤ Y`. -/
theorem partialTGapFun_neg {p : GapParams} (hp : p.IsPositive) {T H Y : ℝ} (hT : 0 < T)
    (hH0 : 0 ≤ H) (hHT : p.muB * H / T ≤ 1.245) (hY : 0 ≤ Y) :
    partialTGapFun p T H Y < 0 := by
  rw [partialTGapFun_def]
  have hab : -p.hbar * p.omegaD < p.hbar * p.omegaD := by linarith [hp.debye_pos]
  have hq : (T, H, Y) ∈ gapDomainOpen := mem_gapDomainOpen_of_nonneg hT hY
  have hsh := continuous_shiftXi p H
  have hcont : Continuous (fun ξ ↦ partialTGapKernel p T H Y ξ) := by
    have h : (fun ξ ↦ partialTGapKernel p T H Y ξ) = fun ξ ↦
        -(1 / T ^ 2) *
          (1 + coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) * Real.cosh (p.muB * H / T) -
            (p.muB * H / T) * Real.sinh (p.muB * H / T) *
              sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2)) /
          (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + Real.cosh (p.muB * H / T)) ^ 2 := by
      ext ξ; rw [partialTGapKernel_def]
    rw [h]
    exact Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦
      pow_ne_zero 2 (gapKernel_denom_pos p hq ξ).ne'
  refine intervalIntegral_neg_of_forall_neg hab hcont fun ξ ↦ ?_
  rw [partialTGapKernel_def]
  have hw : 0 ≤ ((shiftXi p H ξ) ^ 2 + Y) / T ^ 2 :=
    div_nonneg (add_nonneg (sq_nonneg _) hY) (sq_pos_of_pos hT).le
  have hz₁0 : 0 ≤ p.muB * H / T := div_nonneg (mul_nonneg hp.muB_pos.le hH0) hT.le
  have htf := tempFactor_pos hw hz₁0 hHT
  have hinv : 0 < 1 / T ^ 2 := one_div_pos.mpr (sq_pos_of_pos hT)
  exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos (gapKernel_denom_pos p hq ξ))

/-- Strict negativity of $\partial_Y F(T, H, Y)$ when `p.IsPositive`, `0 < T`, `0 ≤ H`,
`p.muB * H / T ≤ 1.245`, and `0 ≤ Y`. -/
theorem partialYGapFun_neg {p : GapParams} (hp : p.IsPositive) {T H Y : ℝ} (hT : 0 < T)
    (hH0 : 0 ≤ H) (hHT : p.muB * H / T ≤ 1.245) (hY : 0 ≤ Y) :
    partialYGapFun p T H Y < 0 := by
  rw [partialYGapFun_def]
  have hab : -p.hbar * p.omegaD < p.hbar * p.omegaD := by linarith [hp.debye_pos]
  have hq : (T, H, Y) ∈ gapDomainOpen := mem_gapDomainOpen_of_nonneg hT hY
  have hsh := continuous_shiftXi p H
  have hcont : Continuous (fun ξ ↦
      (1 / T ^ 3) * ratioDeriv (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) (Real.cosh (p.muB * H / T))) :=
    continuous_const.mul (continuous_ratioDeriv_comp (by fun_prop) continuous_const
      (fun ξ ↦ by linarith [arg_gt_neg_half_of_mem_gapDomainOpen p hq ξ])
      (fun _ ↦ (Real.cosh_pos _).le))
  refine intervalIntegral_neg_of_forall_neg hab hcont fun ξ ↦ ?_
  set w := ((shiftXi p H ξ) ^ 2 + Y) / T ^ 2; set c := Real.cosh (p.muB * H / T)
  have hw : 0 ≤ w := div_nonneg (add_nonneg (sq_nonneg _) hY) (sq_pos_of_pos hT).le
  have hz₁0 : 0 ≤ p.muB * H / T := div_nonneg (mul_nonneg hp.muB_pos.le hH0) hT.le
  have hc2 : c < 2 := cosh_lt_two_of_abs_le_1245 (by rwa [abs_of_nonneg hz₁0])
  have hc0 : 0 ≤ c := (Real.cosh_pos _).le
  have hderiv_neg := deriv_sinhDivSqrt_div_coshSqrt_add_neg hw hc0 hc2
  rw [(hasDerivAt_sinhDivSqrt_div_coshSqrt_add w c (by linarith) hc0).deriv,
    show sinhDivSqrt w * (sinhDivSqrt w / 2) = sinhDivSqrt w ^ 2 / 2 by ring] at hderiv_neg
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr (pow_pos hT 3)) hderiv_neg

/-- At zero external magnetic field $H = 0$, `partialHGapFun p T 0 Y = 0`. -/
theorem partialHGapFun_at_zero (p : GapParams) (T Y : ℝ) :
    partialHGapFun p T 0 Y = 0 := by
  rw [partialHGapFun_def]; dsimp only
  rw [show (-p.hbar * p.omegaD + (p.a * 0 + p.b * 0 ^ 2)) ^ 2 =
      (p.hbar * p.omegaD + (p.a * 0 + p.b * 0 ^ 2)) ^ 2 by ring,
    show p.muB * 0 / T = 0 by ring, Real.sinh_zero]
  ring

/-- For `0 < H` with `p.muB * H / T ≤ 1.245`, `0 < T`, `0 ≤ Y`, and `p.IsPositive`,
`partialHGapFun p T H Y < 0`. -/
theorem partialHGapFun_neg_of_pos {p : GapParams} (hp : p.IsPositive) {T H Y : ℝ}
    (hT : 0 < T) (hH : 0 < H) (hHT : p.muB * H / T ≤ 1.245) (hY : 0 ≤ Y) :
    partialHGapFun p T H Y < 0 := by
  rw [partialHGapFun_def]; dsimp only
  set s₀ := p.a * H + p.b * H ^ 2; set c := Real.cosh (p.muB * H / T); set hw := p.hbar * p.omegaD
  have hhw : 0 < hw := hp.debye_pos
  have hs₀ : 0 < s₀ := add_pos (mul_pos hp.a_pos hH) (mul_pos hp.b_pos (sq_pos_of_pos hH))
  have hz₁_pos : 0 < p.muB * H / T := div_pos (mul_pos hp.muB_pos hH) hT
  have hc2 : c < 2 := cosh_lt_two_of_abs_le_1245 (by rwa [abs_of_pos hz₁_pos])
  have hw_left : 0 ≤ ((-hw + s₀) ^ 2 + Y) / T ^ 2 :=
    div_nonneg (add_nonneg (sq_nonneg _) hY) (sq_pos_of_pos hT).le
  have hdiff : (hw + s₀) ^ 2 - (-hw + s₀) ^ 2 = 4 * hw * s₀ := by ring
  have hw_lt : ((-hw + s₀) ^ 2 + Y) / T ^ 2 < ((hw + s₀) ^ 2 + Y) / T ^ 2 :=
    div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hT)
  have hg_lt := strictAntiOn_sinhDivSqrt_div_coshSqrt_add (Real.cosh_pos _).le hc2 hw_left
    (hw_left.trans hw_lt.le) hw_lt
  have hcoeff_pos : 0 < (p.a + 2 * p.b * H) / T :=
    div_pos (add_pos hp.a_pos (mul_pos (mul_pos two_pos hp.b_pos) hH)) hT
  have hterm1 := mul_neg_of_pos_of_neg hcoeff_pos (sub_neg.mpr hg_lt)
  have hint_nonneg : 0 ≤ ∫ ξ in (-hw)..hw,
      sinhDivSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) /
        (coshSqrt (((shiftXi p H ξ) ^ 2 + Y) / T ^ 2) + c) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun ξ _ ↦
      div_nonneg (sinhDivSqrt_pos_of_nonneg
        (div_nonneg (add_nonneg (sq_nonneg _) hY) (sq_pos_of_pos hT).le)).le (sq_nonneg _)
  have hterm2 := mul_nonneg (mul_pos (div_pos hp.muB_pos (sq_pos_of_pos hT))
    (Real.sinh_pos_iff.mpr hz₁_pos)).le hint_nonneg
  rw [show -p.hbar * p.omegaD = -hw by ring]; linarith

/-- Strict decreasingness of $H \mapsto F(T, H, Y)$ on $[0, 1.245\,T / \mu_B]$ when
`p.IsPositive`, `0 < T`, and `0 ≤ Y`. -/
theorem strictAntiOn_gapFun_H {p : GapParams} (hp : p.IsPositive) {T Y : ℝ}
    (hT : 0 < T) (hY : 0 ≤ Y) :
    StrictAntiOn (fun H ↦ gapFun p T H Y) (Set.Icc 0 (1.245 * T / p.muB)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun H _ ↦ (hasDerivAt_gapFun_H p
      (mem_gapDomainOpen_of_nonneg hT hY)).continuousAt.continuousWithinAt) fun H hH ↦ ?_
  rw [interior_Icc] at hH; rw [(hasDerivAt_gapFun_H p (mem_gapDomainOpen_of_nonneg hT hY)).deriv]
  have h1 := (lt_div_iff₀ hp.muB_pos).mp hH.2
  exact partialHGapFun_neg_of_pos hp hT hH.1 ((div_le_iff₀ hT).mpr (by linarith)) hY

/-- Strict decreasingness of $T \mapsto F(T, 0, Y)$ on $(0, \infty)$ when `p.IsPositive` and
`0 ≤ Y`. -/
theorem strictAntiOn_gapFun_T_zero {p : GapParams} (hp : p.IsPositive) {Y : ℝ} (hY : 0 ≤ Y) :
    StrictAntiOn (fun T ↦ gapFun p T 0 Y) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun T hT ↦ (hasDerivAt_gapFun_T p
      (mem_gapDomainOpen_of_nonneg hT hY)).continuousAt.continuousWithinAt) fun T hT ↦ ?_
  rw [interior_Ioi] at hT; rw [(hasDerivAt_gapFun_T p (mem_gapDomainOpen_of_nonneg hT hY)).deriv]
  exact partialTGapFun_neg hp hT le_rfl (by simp; norm_num) hY

/-- Strict decreasingness of $T \mapsto F(T, H, Y)$ on $[T_0, \infty)$ when `p.IsPositive`,
`0 < T₀`, `0 ≤ H`, `p.muB * H / T₀ ≤ 1.245`, and `0 ≤ Y`. -/
theorem strictAntiOn_gapFun_T {p : GapParams} (hp : p.IsPositive) {T₀ H Y : ℝ}
    (hT₀ : 0 < T₀) (hH0 : 0 ≤ H) (hHT₀ : p.muB * H / T₀ ≤ 1.245) (hY : 0 ≤ Y) :
    StrictAntiOn (fun T ↦ gapFun p T H Y) (Set.Ici T₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici T₀)
    (fun T hT ↦ (hasDerivAt_gapFun_T p
      (mem_gapDomainOpen_of_nonneg (lt_of_lt_of_le hT₀ hT) hY)).continuousAt.continuousWithinAt)
    fun T hT ↦ ?_
  rw [interior_Ici] at hT; have hTpos : 0 < T := lt_trans hT₀ hT
  rw [(hasDerivAt_gapFun_T p (mem_gapDomainOpen_of_nonneg hTpos hY)).deriv]
  exact partialTGapFun_neg hp hTpos hH0
    ((div_le_div_of_nonneg_left (mul_nonneg hp.muB_pos.le hH0) hT₀ hT.le).trans hHT₀) hY

/-- Strict decreasingness of $Y \mapsto F(T, H, Y)$ on $[0, \infty)$ when `p.IsPositive`,
`0 < T`, `0 ≤ H`, and `p.muB * H / T ≤ 1.245`. -/
theorem strictAntiOn_gapFun_Y {p : GapParams} (hp : p.IsPositive) {T H : ℝ}
    (hT : 0 < T) (hH0 : 0 ≤ H) (hHT : p.muB * H / T ≤ 1.245) :
    StrictAntiOn (fun Y ↦ gapFun p T H Y) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun Y hY ↦ (hasDerivAt_gapFun_Y p
      (mem_gapDomainOpen_of_nonneg hT hY)).continuousAt.continuousWithinAt) fun Y hY ↦ ?_
  rw [interior_Ici] at hY; have hY0 : 0 ≤ Y := (Set.mem_Ioi.mp hY).le
  rw [(hasDerivAt_gapFun_Y p (mem_gapDomainOpen_of_nonneg hT hY0)).deriv]
  exact partialYGapFun_neg hp hT hH0 hHT hY0

private lemma tendsto_intervalIntegral_zero_of_bound (a b : ℝ) {K : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hB_lim : Filter.Tendsto B Filter.atTop (nhds 0))
    (hbound : ∀ᶠ x in Filter.atTop, ∀ ξ, 0 ≤ K x ξ ∧ K x ξ ≤ B x) :
    Filter.Tendsto (fun x ↦ ∫ ξ in a..b, K x ξ) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hB_lim ⊢; intro ε hε
  set L := |b - a| + 1; have hL : 0 < L := by positivity
  obtain ⟨M₁, hM₁⟩ := hB_lim (ε / L) (div_pos hε hL)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨max M₁ M₂, fun x hx ↦ ?_⟩
  have hBx := hM₁ x ((le_max_left _ _).trans hx)
  have hKx := hM₂ x ((le_max_right _ _).trans hx)
  have hB_nn : 0 ≤ B x := (hKx 0).1.trans (hKx 0).2
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hB_nn] at hBx
  rw [dist_zero_right]
  calc
    ‖∫ ξ in a..b, K x ξ‖ ≤ B x * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun ξ _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hKx ξ).1]; exact (hKx ξ).2
    _ ≤ B x * L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) hB_nn
    _ < (ε / L) * L := mul_lt_mul_of_pos_right hBx hL
    _ = ε := div_mul_cancel₀ ε hL.ne'

private lemma gapKernel_le_inv_sqrt_Y {p : GapParams} {T H Y : ℝ} (hT : 0 < T) (hY : 0 < Y)
    (ξ : ℝ) : gapKernel p T H Y ξ ≤ 1 / √Y := by
  rw [gapKernel_eq_of_pos hT hY.le (Or.inr hY)]
  set E := √((shiftXi p H ξ) ^ 2 + Y)
  have hY_le_E : √Y ≤ E := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hsqrtY_pos : 0 < √Y := Real.sqrt_pos.mpr hY
  have hE_pos : 0 < E := lt_of_lt_of_le hsqrtY_pos hY_le_E
  have hsinh_le_cosh : Real.sinh (E / T) ≤ Real.cosh (E / T) := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(E / T))]
  have hden_pos := add_pos (Real.cosh_pos (E / T)) (Real.cosh_pos (p.muB * H / T))
  have hratio_le : Real.sinh (E / T) / (Real.cosh (E / T) + Real.cosh (p.muB * H / T)) ≤ 1 :=
    div_le_one_of_le₀
      (hsinh_le_cosh.trans (le_add_of_nonneg_right (Real.cosh_pos _).le)) hden_pos.le
  calc
    (1 / E) * Real.sinh (E / T) / (Real.cosh (E / T) + Real.cosh (p.muB * H / T))
        = (1 / E) * (Real.sinh (E / T) / (Real.cosh (E / T) + Real.cosh (p.muB * H / T))) :=
          mul_div_assoc _ _ _
    _ ≤ (1 / E) * 1 := mul_le_mul_of_nonneg_left hratio_le (one_div_pos.mpr hE_pos).le
    _ = 1 / E := mul_one _
    _ ≤ 1 / √Y := one_div_le_one_div_of_le hsqrtY_pos hY_le_E

/-- As $Y \to +\infty$, `gapFun p T H Y` tends to `-(1 / p.u1)` for every `0 < T` and `H : ℝ`. -/
theorem tendsto_gapFun_Y_atTop {p : GapParams} {T H : ℝ} (hT : 0 < T) :
    Filter.Tendsto (fun Y ↦ gapFun p T H Y) Filter.atTop (nhds (-(1 / p.u1))) := by
  have hB : Filter.Tendsto (fun Y : ℝ ↦ 1 / √Y) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hint := tendsto_intervalIntegral_zero_of_bound (-p.hbar * p.omegaD) (p.hbar * p.omegaD)
    (K := fun Y ξ ↦ gapKernel p T H Y ξ) hB ?_
  · simpa [gapFun_def] using hint.sub_const (1 / p.u1)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY ξ
    exact ⟨gapKernel_nonneg hT hY.le, gapKernel_le_inv_sqrt_Y hT hY ξ⟩

/-- Smooth quotient factor $Q(T, H)$ satisfying
`partialHGapFun p T H 0 = H * partialHOverH p T H` for all $0 < T$ and $H \in \mathbb{R}$. -/
def partialHOverH (p : GapParams) (T H : ℝ) : ℝ :=
  let s₀ := p.a * H + p.b * H ^ 2; let c := Real.cosh (p.muB * H / T);
  let w₀ := (-p.hbar * p.omegaD + s₀) ^ 2 / T ^ 2; let w₁ := (p.hbar * p.omegaD + s₀) ^ 2 / T ^ 2;
  (4 * p.hbar * p.omegaD * (p.a + p.b * H) * (p.a + 2 * p.b * H) / T ^ 3) *
      (∫ t in (0 : ℝ)..1,
        (((coshSqrt (w₀ + t * (w₁ - w₀)) + c) * sinhDivSqrtDeriv (w₀ + t * (w₁ - w₀)) -
            sinhDivSqrt (w₀ + t * (w₁ - w₀)) ^ 2 / 2) /
          (coshSqrt (w₀ + t * (w₁ - w₀)) + c) ^ 2)) -
    (p.muB ^ 2 / T ^ 3) * sinhDivSqrt ((p.muB * H / T) ^ 2) *
      ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
        sinhDivSqrt ((shiftXi p H ξ) ^ 2 / T ^ 2) /
          (coshSqrt ((shiftXi p H ξ) ^ 2 / T ^ 2) + c) ^ 2

/-- Definitional unfolding of `partialHOverH`. -/
theorem partialHOverH_def (p : GapParams) (T H : ℝ) :
    partialHOverH p T H =
      let s₀ := p.a * H + p.b * H ^ 2; let c := Real.cosh (p.muB * H / T);
      let w₀ := (-p.hbar * p.omegaD + s₀) ^ 2 / T ^ 2;
      let w₁ := (p.hbar * p.omegaD + s₀) ^ 2 / T ^ 2;
      (4 * p.hbar * p.omegaD * (p.a + p.b * H) * (p.a + 2 * p.b * H) / T ^ 3) *
          (∫ t in (0 : ℝ)..1,
            (((coshSqrt (w₀ + t * (w₁ - w₀)) + c) * sinhDivSqrtDeriv (w₀ + t * (w₁ - w₀)) -
                sinhDivSqrt (w₀ + t * (w₁ - w₀)) ^ 2 / 2) /
              (coshSqrt (w₀ + t * (w₁ - w₀)) + c) ^ 2)) -
        (p.muB ^ 2 / T ^ 3) * sinhDivSqrt ((p.muB * H / T) ^ 2) *
          ∫ ξ in (-p.hbar * p.omegaD)..(p.hbar * p.omegaD),
            sinhDivSqrt ((shiftXi p H ξ) ^ 2 / T ^ 2) /
              (coshSqrt ((shiftXi p H ξ) ^ 2 / T ^ 2) + c) ^ 2 := (rfl)

private lemma continuousOn_intervalIntegral_of_open {U : Set (ℝ × ℝ)}
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : IsOpen W) {F : (ℝ × ℝ) × ℝ → ℝ} (hF : ContinuousOn F W)
    (a b : ℝ) (hmem : ∀ q ∈ U, ∀ y : Set.Icc (0 : ℝ) 1, (q, (b - a) * y.1 + a) ∈ W) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ ξ in a..b, F (q, ξ)) U := by
  by_cases hab : b - a = 0
  · simp [show a = b by linarith, continuousOn_const]
  · let ι : Set.Icc (0 : ℝ) 1 → ℝ := fun y ↦ (b - a) * y.1 + a
    have hunit : ContinuousOn
        (fun q : ℝ × ℝ ↦ ∫ y : Set.Icc (0 : ℝ) 1, (1 : ℝ) • F (q, ι y)
          ∂(Measure.comap Subtype.val volume)) U := fun q hq ↦
      (TauCeti.continuousAt_integral_smul_of_continuousOn
        integrable_one_comap_Icc (by fun_prop) hW hF (hmem q hq)).continuousWithinAt
    refine (hunit.const_smul (b - a)).congr fun q _ ↦ ?_
    change ∫ ξ in a..b, F (q, ξ) =
      (b - a) • ∫ y : Set.Icc (0 : ℝ) 1, (1 : ℝ) • F (q, (b - a) * y.1 + a)
        ∂(Measure.comap Subtype.val volume)
    rw [← intervalIntegral_unit_eq_subtype (fun t ↦ F (q, (b - a) * t + a)),
      intervalIntegral.integral_comp_mul_add (fun ξ ↦ F (q, ξ)) hab]
    simp [smul_eq_mul, mul_inv_cancel_left₀ hab]

/-- `partialHOverH p` is continuous on the open half-plane $\{(T, H) \in \mathbb{R}^2 : 0 < T\}$.
-/
theorem continuousOn_partialHOverH (p : GapParams) :
    ContinuousOn (fun q : ℝ × ℝ ↦ partialHOverH p q.1 q.2) {q | 0 < q.1} := by
  let U : Set (ℝ × ℝ) := {q | 0 < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  set hw := p.hbar * p.omegaD
  let numW : (ℝ × ℝ) × ℝ → ℝ := fun z ↦
    (-hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2 +
      z.2 * ((hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2 -
        (-hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2)
  have hnumW_cont : Continuous numW := by
    change Continuous fun z : (ℝ × ℝ) × ℝ ↦
      (-hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2 +
        z.2 * ((hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2 -
          (-hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2)
    fun_prop
  let W₁ : Set ((ℝ × ℝ) × ℝ) := {z | 0 < z.1.1 ∧ -(z.1.1 ^ 2) / 2 < numW z}
  have hW₁_open : IsOpen W₁ :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt (by fun_prop) hnumW_cont)
  let wFun : (ℝ × ℝ) × ℝ → ℝ := fun z ↦
    (-hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2 / z.1.1 ^ 2 +
      z.2 * ((hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2 / z.1.1 ^ 2 -
        (-hw + (p.a * z.1.2 + p.b * z.1.2 ^ 2)) ^ 2 / z.1.1 ^ 2)
  have hw_cont : ContinuousOn wFun W₁ :=
    ContinuousOn.add
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz ↦ (sq_pos_of_pos hz.1).ne')
      (continuousOn_snd.mul (ContinuousOn.sub
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz ↦ (sq_pos_of_pos hz.1).ne')
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz ↦ (sq_pos_of_pos hz.1).ne')))
  have hc_cont : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ Real.cosh (p.muB * z.1.2 / z.1.1)) W₁ :=
    Real.continuous_cosh.comp_continuousOn
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz ↦ hz.1.ne')
  have hF₁_cont : ContinuousOn (fun z ↦ ratioDeriv (wFun z) (Real.cosh (p.muB * z.1.2 / z.1.1)))
      W₁ := continuousOn_ratioDeriv_comp hw_cont hc_cont
    (fun z hz ↦ by
      have hdiv := div_lt_div_of_pos_right hz.2 (sq_pos_of_pos hz.1)
      have hlhs : -(z.1.1 ^ 2) / 2 / z.1.1 ^ 2 = -(1 / 2 : ℝ) := by field_simp [hz.1.ne']
      have hw_eq : wFun z = numW z / z.1.1 ^ 2 := by dsimp [wFun, numW]; field_simp [hz.1.ne']
      linarith)
    (fun _ _ ↦ (Real.cosh_pos _).le)
  have hint₁_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, ratioDeriv (wFun (q, t)) (Real.cosh (p.muB * q.2 / q.1)))
      U := continuousOn_intervalIntegral_of_open hW₁_open hF₁_cont 0 1 fun q hq y ↦ by
    have hy0 : 0 ≤ y.1 := y.2.1; have hy1 : 0 ≤ 1 - y.1 := sub_nonneg.mpr y.2.2
    have hcomb : numW (q, (1 - 0) * y.1 + 0) =
        (1 - y.1) * (-hw + (p.a * q.2 + p.b * q.2 ^ 2)) ^ 2 +
          y.1 * (hw + (p.a * q.2 + p.b * q.2 ^ 2)) ^ 2 := by dsimp [numW]; ring
    have hnn : 0 ≤ numW (q, (1 - 0) * y.1 + 0) := by rw [hcomb]; positivity
    exact ⟨hq, by linarith [sq_pos_of_pos (show 0 < q.1 from hq)]⟩
  let F₂ : (ℝ × ℝ) × ℝ → ℝ := fun z ↦
    sinhDivSqrt ((shiftXi p z.1.2 z.2) ^ 2 / z.1.1 ^ 2) /
      (coshSqrt ((shiftXi p z.1.2 z.2) ^ 2 / z.1.1 ^ 2) + Real.cosh (p.muB * z.1.2 / z.1.1)) ^ 2
  have hF₂_cont : ContinuousOn F₂ (U ×ˢ Set.univ) := by
    have hsh : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ shiftXi p z.1.2 z.2) := by
      have h : (fun z : (ℝ × ℝ) × ℝ ↦ shiftXi p z.1.2 z.2) =
          fun z ↦ z.2 + p.a * z.1.2 + p.b * z.1.2 ^ 2 := by ext z; rw [shiftXi_def]
      rw [h]; fun_prop
    have hw₂ : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ (shiftXi p z.1.2 z.2) ^ 2 / z.1.1 ^ 2)
        (U ×ˢ Set.univ) :=
      ContinuousOn.div (hsh.pow 2).continuousOn (by fun_prop) fun _ hz ↦ (sq_pos_of_pos hz.1).ne'
    have hc₂ : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ Real.cosh (p.muB * z.1.2 / z.1.1))
        (U ×ˢ Set.univ) :=
      Real.continuous_cosh.comp_continuousOn
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz ↦ ne_of_gt hz.1)
    exact ContinuousOn.div (continuous_sinhDivSqrt.comp_continuousOn hw₂)
      ((continuous_coshSqrt.comp_continuousOn hw₂ |>.add hc₂).pow 2) fun z hz ↦
      pow_ne_zero 2 (coshSqrt_add_pos
        (by linarith [div_nonneg (sq_nonneg (shiftXi p z.1.2 z.2)) (sq_pos_of_pos hz.1).le])
        (Real.cosh_pos _).le).ne'
  have hint₂_cont := continuousOn_intervalIntegral_of_open (hU.prod isOpen_univ) hF₂_cont
    (-p.hbar * p.omegaD) (p.hbar * p.omegaD) fun _ hq _ ↦ ⟨hq, trivial⟩
  have hcoeff₁ : ContinuousOn
      (fun q : ℝ × ℝ ↦
        4 * p.hbar * p.omegaD * (p.a + p.b * q.2) * (p.a + 2 * p.b * q.2) / q.1 ^ 3) U :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hq ↦ (pow_pos hq 3).ne'
  have hcoeff₂ : ContinuousOn
      (fun q : ℝ × ℝ ↦ (p.muB ^ 2 / q.1 ^ 3) * sinhDivSqrt ((p.muB * q.2 / q.1) ^ 2)) U :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun _ hq ↦ (pow_pos hq 3).ne').mul
      (continuous_sinhDivSqrt.comp_continuousOn
        ((ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hq ↦ ne_of_gt hq).pow 2))
  refine ((hcoeff₁.mul hint₁_cont).sub (hcoeff₂.mul hint₂_cont)).congr fun q _ ↦ ?_
  rw [partialHOverH_def]; dsimp [wFun, ratioDeriv, F₂, hw]
  rw [show -p.hbar * p.omegaD = -(p.hbar * p.omegaD) by ring]

/-- Exact factorization `partialHGapFun p T H 0 = H * partialHOverH p T H` for `0 < T`. -/
theorem partialHGapFun_eq_mul_partialHOverH (p : GapParams) (T H : ℝ) (hT : 0 < T) :
    partialHGapFun p T H 0 = H * partialHOverH p T H := by
  have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT
  rw [partialHGapFun_def, partialHOverH_def]; dsimp only
  set s₀ := p.a * H + p.b * H ^ 2; set c := Real.cosh (p.muB * H / T); set hw := p.hbar * p.omegaD
  rw [show -p.hbar * p.omegaD = -hw by ring]
  set w₀ := (-hw + s₀) ^ 2 / T ^ 2; set w₁ := (hw + s₀) ^ 2 / T ^ 2
  let φ : ℝ → ℝ := fun w ↦ sinhDivSqrt w / (coshSqrt w + c)
  let φ' : ℝ → ℝ := fun w ↦ ratioDeriv w c
  have hw₀_nn : 0 ≤ w₀ := div_nonneg (sq_nonneg _) hT2_pos.le
  have hw₁_nn : 0 ≤ w₁ := div_nonneg (sq_nonneg _) hT2_pos.le
  have hseg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w₀ + t * (w₁ - w₀) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; have ht0 : 0 ≤ t := ht.1
    rw [show w₀ + t * (w₁ - w₀) = (1 - t) * w₀ + t * w₁ by ring]; positivity
  have hcont_seg : ContinuousOn (fun t : ℝ ↦ φ' (w₀ + t • (w₁ - w₀))) (Set.Icc 0 1) :=
    continuousOn_ratioDeriv_comp (by fun_prop) continuousOn_const
      (fun t ht ↦ by rw [smul_eq_mul]; linarith [hseg_nn t ht]) (fun _ _ ↦ (Real.cosh_pos _).le)
  have hderiv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (φ' (w₀ + t • (w₁ - w₀))) (w₀ + t • (w₁ - w₀)) := fun t ht ↦
    hasDerivAt_of_eq (hasDerivAt_sinhDivSqrt_div_coshSqrt_add (w₀ + t • (w₁ - w₀)) c
      (by rw [smul_eq_mul]; linarith [hseg_nn t ht]) (Real.cosh_pos _).le) (fun _ ↦ rfl)
      (by dsimp [φ', ratioDeriv]; ring)
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcont_seg hderiv_seg
  simp only [smul_eq_mul, add_sub_cancel] at hftc
  have hw_diff : w₁ - w₀ = H * (4 * p.hbar * p.omegaD * (p.a + p.b * H) / T ^ 2) := by
    dsimp [w₀, w₁, s₀, hw]; field_simp [hT2_pos.ne']; ring
  have hsinh_eq : Real.sinh (p.muB * H / T) =
      H * ((p.muB / T) * sinhDivSqrt ((p.muB * H / T) ^ 2)) := by
    rw [← mul_sinhDivSqrt_sq (p.muB * H / T)]; ring
  simp_rw [show ∀ u : ℝ, (u ^ 2 + 0) / T ^ 2 = u ^ 2 / T ^ 2 from fun u ↦ by rw [add_zero]]
  set I₁ := ∫ t in (0 : ℝ)..1, ratioDeriv (w₀ + t * (w₁ - w₀)) c
  set I₂ := ∫ ξ in (-hw)..hw,
    sinhDivSqrt ((shiftXi p H ξ) ^ 2 / T ^ 2) / (coshSqrt ((shiftXi p H ξ) ^ 2 / T ^ 2) + c) ^ 2
  change ((p.a + 2 * p.b * H) / T) * (φ w₁ - φ w₀) -
      (p.muB / T ^ 2) * Real.sinh (p.muB * H / T) * I₂ =
    H * ((4 * p.hbar * p.omegaD * (p.a + p.b * H) * (p.a + 2 * p.b * H) / T ^ 3) * I₁ -
      (p.muB ^ 2 / T ^ 3) * sinhDivSqrt ((p.muB * H / T) ^ 2) * I₂)
  rw [← hftc, hw_diff, hsinh_eq]; ring

/-- Strict negativity of `partialHOverH p T 0` for `p.IsPositive` and `0 < T`. -/
theorem partialHOverH_at_zero_neg {p : GapParams} (hp : p.IsPositive) {T : ℝ} (hT : 0 < T) :
    partialHOverH p T 0 < 0 := by
  rw [partialHOverH_def]; dsimp only
  rw [show p.a * 0 + p.b * 0 ^ 2 = 0 by ring, show p.muB * 0 / T = 0 by ring, Real.cosh_zero]
  set hw := p.hbar * p.omegaD; have hhw : 0 < hw := hp.debye_pos
  rw [show (-p.hbar * p.omegaD + 0) ^ 2 / T ^ 2 = hw ^ 2 / T ^ 2 by dsimp [hw]; ring,
    show (hw + 0) ^ 2 / T ^ 2 = hw ^ 2 / T ^ 2 by ring, sub_self]
  simp only [mul_zero, add_zero, zero_pow two_ne_zero, sinhDivSqrt_zero]
  set w₀ := hw ^ 2 / T ^ 2
  have hw₀_nn : 0 ≤ w₀ := div_nonneg (sq_nonneg _) (sq_pos_of_pos hT).le
  have hd_neg := deriv_sinhDivSqrt_div_coshSqrt_add_neg hw₀_nn zero_le_one one_lt_two
  rw [(hasDerivAt_sinhDivSqrt_div_coshSqrt_add w₀ 1 (by linarith) zero_le_one).deriv,
    show sinhDivSqrt w₀ * (sinhDivSqrt w₀ / 2) = sinhDivSqrt w₀ ^ 2 / 2 by ring] at hd_neg
  rw [intervalIntegral.integral_const]; simp only [sub_zero, one_smul]
  have hc1_pos : 0 < 4 * p.hbar * p.omegaD * p.a * p.a / T ^ 3 := by
    rw [show 4 * p.hbar * p.omegaD = 4 * hw by dsimp [hw]; ring]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hhw) hp.a_pos) hp.a_pos) (pow_pos hT 3)
  have hterm1 := mul_neg_of_pos_of_neg hc1_pos hd_neg
  have hint_nonneg : 0 ≤ ∫ ξ in (-p.hbar * p.omegaD)..hw,
      sinhDivSqrt ((shiftXi p 0 ξ) ^ 2 / T ^ 2) /
        (coshSqrt ((shiftXi p 0 ξ) ^ 2 / T ^ 2) + 1) ^ 2 :=
    intervalIntegral.integral_nonneg (by dsimp [hw]; linarith) fun ξ _ ↦
      div_nonneg (sinhDivSqrt_pos_of_nonneg (div_nonneg (sq_nonneg _) (sq_pos_of_pos hT).le)).le
        (sq_nonneg _)
  have hterm2 := mul_nonneg (mul_pos (div_pos (sq_pos_of_pos hp.muB_pos) (pow_pos hT 3))
    one_pos).le hint_nonneg
  linarith

/-! ### 4. Zero-field critical temperature $\tau_1$ -/

/-- As $T \to +\infty$, `gapFun p T 0 0` tends to `-(1 / p.u1)`. -/
theorem tendsto_gapFun_zero_atTop (p : GapParams) :
    Filter.Tendsto (fun T ↦ gapFun p T 0 0) Filter.atTop (nhds (-(1 / p.u1))) := by
  have hB : Filter.Tendsto (fun T : ℝ ↦ 1 / (2 * T)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, one_div] using
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id)
  have hint := tendsto_intervalIntegral_zero_of_bound (-p.hbar * p.omegaD) (p.hbar * p.omegaD)
    (K := fun T ξ ↦ gapKernel p T 0 0 ξ) hB ?_
  · simpa [gapFun_def] using hint.sub_const (1 / p.u1)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT ξ
    refine ⟨gapKernel_nonneg hT le_rfl, ?_⟩
    rw [gapKernel_def, show p.muB * 0 / T = 0 by ring, Real.cosh_zero, mul_div_assoc]
    set w := ((shiftXi p 0 ξ) ^ 2 + 0) / T ^ 2
    have hw : 0 ≤ w := div_nonneg (by positivity) (sq_pos_of_pos hT).le
    have hle : sinhDivSqrt w / (coshSqrt w + 1) ≤ sinhDivSqrt 0 / (coshSqrt 0 + 1) := by
      rcases hw.eq_or_lt with h0 | hw_pos
      · rw [← h0]
      · exact (strictAntiOn_sinhDivSqrt_div_coshSqrt_add zero_le_one one_lt_two
          (Set.mem_Ici.mpr le_rfl) hw hw_pos).le
    simp only [sinhDivSqrt_zero, coshSqrt_zero] at hle
    calc
      (1 / T) * (sinhDivSqrt w / (coshSqrt w + 1))
          ≤ (1 / T) * (1 / (1 + 1)) := mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hT).le
      _ = 1 / (2 * T) := by ring

private lemma one_third_le_tanh_of_half_le {u : ℝ} (hu : 1 / 2 ≤ u) :
    1 / 3 ≤ Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hden_pos : 0 < (Real.exp u + Real.exp (-u)) / 2 := by
    linarith [Real.exp_pos u, Real.exp_pos (-u)]
  have he2 : 2 ≤ Real.exp (2 * u) :=
    (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add, two_mul]
  rw [le_div_iff₀ hden_pos]; nlinarith [Real.exp_pos u]

/-- As $T \to 0^+$, `gapFun p T 0 0` diverges to $+\infty$ whenever `p.IsPositive`. -/
theorem tendsto_gapFun_zero_atZero {p : GapParams} (hp : p.IsPositive) :
    Filter.Tendsto (fun T ↦ gapFun p T 0 0) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  set hw := p.hbar * p.omegaD; have hhw : 0 < hw := hp.debye_pos
  set B := max 0 (3 * (M + 1 / p.u1)) + 1
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hhw) (mul_pos hhw (Real.exp_pos (-B))))]
    with T hT_mem
  have hT : 0 < T := hT_mem.1
  have hT_lt_hw : T < hw := lt_of_lt_of_le hT_mem.2 ((min_le_left _ _).trans (by linarith))
  have hT_lt_exp : T < hw * Real.exp (-B) := lt_of_lt_of_le hT_mem.2 (min_le_right _ _)
  have hcont_K := continuous_gapKernel_slice p (mem_gapDomainOpen_of_nonneg (H := 0) hT le_rfl)
  have hsplit : (∫ ξ in (-hw)..hw, gapKernel p T 0 0 ξ) =
      (∫ ξ in (-hw)..T, gapKernel p T 0 0 ξ) + (∫ ξ in T..hw, gapKernel p T 0 0 ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_K.intervalIntegrable _ _) (hcont_K.intervalIntegrable _ _)).symm
  have hleft_nn : 0 ≤ ∫ ξ in (-hw)..T, gapKernel p T 0 0 ξ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ gapKernel_nonneg hT le_rfl
  have hinv_cont : ContinuousOn (fun ξ : ℝ ↦ ξ⁻¹) (Set.Icc T hw) :=
    continuousOn_inv₀.mono fun _ hξ ↦ (lt_of_lt_of_le hT hξ.1).ne'
  have hright_ge : (∫ ξ in T..hw, (1 / 3 : ℝ) * ξ⁻¹) ≤ ∫ ξ in T..hw, gapKernel p T 0 0 ξ := by
    refine intervalIntegral.integral_mono_on hT_lt_hw.le
      ((continuousOn_const.mul hinv_cont).intervalIntegrable_of_Icc hT_lt_hw.le)
      (hcont_K.intervalIntegrable T hw) fun ξ hξ ↦ ?_
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hT hξ.1
    rw [gapKernel_at_zero hT hξ_pos.ne', div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (one_third_le_tanh_of_half_le ?_) (inv_pos.mpr hξ_pos).le
    rw [le_div_iff₀ (mul_pos two_pos hT)]; linarith [hξ.1]
  have hlog_int : (∫ ξ in T..hw, (1 / 3 : ℝ) * ξ⁻¹) = (1 / 3) * (Real.log hw - Real.log T) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun ξ ↦ ξ⁻¹)
      (fun ξ hξ ↦ ?_) (hinv_cont.intervalIntegrable_of_Icc hT_lt_hw.le)
    rw [Set.uIcc_of_le hT_lt_hw.le] at hξ
    exact Real.hasDerivAt_log (lt_of_lt_of_le hT hξ.1).ne'
  have hlt := Real.log_lt_log hT hT_lt_exp
  rw [Real.log_mul hhw.ne' (Real.exp_pos _).ne', Real.log_exp] at hlt
  have hB_ge : 3 * (M + 1 / p.u1) < B := by
    dsimp [B]; linarith [le_max_right (0 : ℝ) (3 * (M + 1 / p.u1))]
  rw [gapFun_def, show -p.hbar * p.omegaD = -hw by dsimp [hw]; ring, hsplit]; linarith

/-- Existence and uniqueness of $\tau_1 > 0$ satisfying `gapFun p τ₁ 0 0 = 0` when `p.IsPositive`.
-/
theorem existsUnique_criticalTemp {p : GapParams} (hp : p.IsPositive) :
    ∃! τ : ℝ, 0 < τ ∧ gapFun p τ 0 0 = 0 := by
  have hpos_ev := (tendsto_gapFun_zero_atZero hp).eventually (eventually_gt_atTop 0)
  rw [eventually_nhdsWithin_iff] at hpos_ev
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hpos_ev
  set T₁ := δ / 2; have hT₁_pos : 0 < T₁ := half_pos hδ
  have hFT₁_pos : 0 < gapFun p T₁ 0 0 :=
    hδ_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hT₁_pos]; dsimp [T₁]; linarith) hT₁_pos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_gapFun_zero_atTop p).eventually
    (gt_mem_nhds (neg_neg_of_pos (one_div_pos.mpr hp.u1_pos))))
  set T₂ := max M (T₁ + 1)
  have hT₁_lt_T₂ : T₁ < T₂ := lt_of_lt_of_le (by linarith) (le_max_right M (T₁ + 1))
  have hcont : ContinuousOn (fun T ↦ gapFun p T 0 0) (Set.Icc T₁ T₂) := fun T hT ↦
    (hasDerivAt_gapFun_T p (mem_gapDomainOpen_of_nonneg (lt_of_lt_of_le hT₁_pos hT.1) le_rfl))
      |>.continuousAt.continuousWithinAt
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc' hT₁_lt_T₂.le hcont
    ⟨(hM T₂ (le_max_left M (T₁ + 1))).le, hFT₁_pos.le⟩
  refine ⟨τ, ⟨lt_of_lt_of_le hT₁_pos hτ_mem.1, hτ_eq⟩, fun τ' hτ' ↦ ?_⟩
  exact (strictAntiOn_gapFun_T_zero hp le_rfl).injOn hτ'.1
    (lt_of_lt_of_le hT₁_pos hτ_mem.1) (hτ'.2.trans hτ_eq.symm)

/-- The zero-field critical temperature $\tau_1$, defined as the unique positive root of
`gapFun p τ 0 0 = 0` when `p.IsPositive`. -/
def criticalTemp (p : GapParams) : ℝ :=
  Classical.epsilon fun τ : ℝ ↦ 0 < τ ∧ gapFun p τ 0 0 = 0

/-- Definitional unfolding of `criticalTemp`. -/
theorem criticalTemp_def (p : GapParams) :
    criticalTemp p = Classical.epsilon fun τ : ℝ ↦ 0 < τ ∧ gapFun p τ 0 0 = 0 := (rfl)

private lemma criticalTemp_pos_and_spec {p : GapParams} (hp : p.IsPositive) :
    0 < criticalTemp p ∧ gapFun p (criticalTemp p) 0 0 = 0 := by
  rw [criticalTemp_def]; exact Classical.epsilon_spec (existsUnique_criticalTemp hp).exists

/-- Strict positivity of `criticalTemp p` when `p.IsPositive`. -/
theorem criticalTemp_pos {p : GapParams} (hp : p.IsPositive) : 0 < criticalTemp p :=
  (criticalTemp_pos_and_spec hp).1

/-- Defining gap equation `gapFun p (criticalTemp p) 0 0 = 0` for `p.IsPositive`. -/
theorem criticalTemp_spec {p : GapParams} (hp : p.IsPositive) :
    gapFun p (criticalTemp p) 0 0 = 0 := (criticalTemp_pos_and_spec hp).2

/-- Uniqueness of `criticalTemp p`: any `0 < τ` with `gapFun p τ 0 0 = 0` equals `criticalTemp p`.
-/
theorem criticalTemp_unique {p : GapParams} (hp : p.IsPositive) {τ : ℝ}
    (hτ : 0 < τ) (hF : gapFun p τ 0 0 = 0) : τ = criticalTemp p :=
  (existsUnique_criticalTemp hp).unique ⟨hτ, hF⟩ (criticalTemp_pos_and_spec hp)

/-- For `0 < T < criticalTemp p`, `0 < gapFun p T 0 0`. -/
theorem gapFun_zero_zero_pos_of_lt {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT0 : 0 < T) (hT1 : T < criticalTemp p) : 0 < gapFun p T 0 0 := by
  have hlt : gapFun p (criticalTemp p) 0 0 < gapFun p T 0 0 :=
    strictAntiOn_gapFun_T_zero hp le_rfl hT0 (criticalTemp_pos hp) hT1
  linarith [criticalTemp_spec hp]

/-- For `criticalTemp p < T`, `gapFun p T 0 0 < 0`. -/
theorem gapFun_zero_zero_neg_of_gt {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT1 : criticalTemp p < T) : gapFun p T 0 0 < 0 := by
  have hT0 : 0 < T := lt_trans (criticalTemp_pos hp) hT1
  have hlt : gapFun p T 0 0 < gapFun p (criticalTemp p) 0 0 :=
    strictAntiOn_gapFun_T_zero hp le_rfl (criticalTemp_pos hp) hT0 hT1
  linarith [criticalTemp_spec hp]

private lemma lt_criticalTemp_of_gapFun_pos {p : GapParams} (hp : p.IsPositive) {T : ℝ}
    (hT0 : 0 < T) (hF : 0 < gapFun p T 0 0) : T < criticalTemp p := by
  by_contra! hge; rcases hge.eq_or_lt with rfl | hgt
  · exact hF.ne' (criticalTemp_spec hp)
  · exact (lt_trans hF (gapFun_zero_zero_neg_of_gt hp hgt)).false

/-! ### 5. Concrete bounds on `sampleGapParams` -/

/-- Concrete positive sign `0 < gapFun sampleGapParams (1 / 2) 0 0`. -/
theorem sampleGapParams_half_zero_pos : 0 < gapFun sampleGapParams (1 / 2) 0 0 := by
  rw [gapFun_def]
  simp only [sampleGapParams_hbar, sampleGapParams_omegaD, sampleGapParams_u1, mul_one]
  have hcont := continuous_gapKernel_slice sampleGapParams
    (mem_gapDomainOpen_of_nonneg (T := 1 / 2) (H := 0) (by norm_num) le_rfl)
  have heven : ∀ ξ : ℝ, gapKernel sampleGapParams (1 / 2) 0 0 (-ξ) =
      gapKernel sampleGapParams (1 / 2) 0 0 ξ := fun ξ ↦ by
    rw [gapKernel_def, gapKernel_def, shiftXi_def, shiftXi_def]; ring_nf
  have hsymm : (∫ ξ in (-1 : ℝ)..1, gapKernel sampleGapParams (1 / 2) 0 0 ξ) =
      2 * ∫ ξ in (0 : ℝ)..1, gapKernel sampleGapParams (1 / 2) 0 0 ξ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := 0) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg_int := intervalIntegral.integral_comp_neg
      (fun ξ ↦ gapKernel sampleGapParams (1 / 2) 0 0 ξ) (a := (-1 : ℝ)) (b := 0)
    simp_rw [heven, neg_zero, neg_neg] at hneg_int; rw [hneg_int]; ring
  have hsplit : (∫ ξ in (0 : ℝ)..1, gapKernel sampleGapParams (1 / 2) 0 0 ξ) =
      (∫ ξ in (0 : ℝ)..(1 / 2), gapKernel sampleGapParams (1 / 2) 0 0 ξ) +
        (∫ ξ in (1 / 2 : ℝ)..1, gapKernel sampleGapParams (1 / 2) 0 0 ξ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hanti : ∀ {ξ₁ ξ₂ : ℝ}, 0 ≤ ξ₁ → ξ₁ ≤ ξ₂ →
      gapKernel sampleGapParams (1 / 2) 0 0 ξ₂ ≤ gapKernel sampleGapParams (1 / 2) 0 0 ξ₁ := by
    intro ξ₁ ξ₂ h1 h12; rw [gapKernel_def, gapKernel_def, shiftXi_def, shiftXi_def]
    simp only [sampleGapParams_muB, mul_zero, zero_pow two_ne_zero, add_zero, zero_div,
      Real.cosh_zero, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rcases h12.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_sinhDivSqrt_div_coshSqrt_add zero_le_one one_lt_two
        (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
        (div_lt_div_of_pos_right (by nlinarith) (by norm_num))).le
  have hint1 : (1 / 2) * gapKernel sampleGapParams (1 / 2) 0 0 (1 / 2) ≤
      ∫ ξ in (0 : ℝ)..(1 / 2), gapKernel sampleGapParams (1 / 2) 0 0 ξ := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable _ _) fun _ hξ ↦
      hanti hξ.1 hξ.2
  have hint2 : (1 / 2) * gapKernel sampleGapParams (1 / 2) 0 0 1 ≤
      ∫ ξ in (1 / 2 : ℝ)..1, gapKernel sampleGapParams (1 / 2) 0 0 ξ := by
    have hc := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable _ _) fun _ hξ ↦
      hanti (by linarith [hξ.1]) hξ.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hc; linarith
  have hexp1 : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hK_half : 0.924 < gapKernel sampleGapParams (1 / 2) 0 0 (1 / 2) := by
    rw [gapKernel_at_zero (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) / (2 * (1 / 2)) = 1 / 2 by norm_num, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_eq, Real.cosh_eq]
    have hprod : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hd1 : Real.exp (1 / 2) + Real.exp (-(1 / 2 : ℝ)) ≠ 0 := by
      linarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-(1 / 2 : ℝ))]
    have hd2 : Real.exp 1 + 1 ≠ 0 := by linarith
    rw [show ((Real.exp (1 / 2) - Real.exp (-(1 / 2 : ℝ))) / 2) /
        ((Real.exp (1 / 2) + Real.exp (-(1 / 2 : ℝ))) / 2) / (1 / 2) =
        2 * (Real.exp 1 - 1) / (Real.exp 1 + 1) by
          field_simp [hd1, hd2]; nlinarith [Real.exp_pos (1 / 2 : ℝ)],
      lt_div_iff₀ (by linarith)]; linarith
  have hK_one : 0.761 < gapKernel sampleGapParams (1 / 2) 0 0 1 := by
    rw [gapKernel_at_zero (by norm_num) (by norm_num),
      show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num, div_one, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_eq, Real.cosh_eq]
    have hprod : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    have hd1 : Real.exp 1 + Real.exp (-1 : ℝ) ≠ 0 := by linarith [Real.exp_pos (-1 : ℝ)]
    have hd2 : Real.exp 1 ^ 2 + 1 ≠ 0 := by positivity
    rw [show ((Real.exp 1 - Real.exp (-1 : ℝ)) / 2) / ((Real.exp 1 + Real.exp (-1 : ℝ)) / 2) =
        (Real.exp 1 ^ 2 - 1) / (Real.exp 1 ^ 2 + 1) by field_simp [hd1, hd2]; nlinarith,
      lt_div_iff₀ (by positivity)]; nlinarith
  rw [hsymm, hsplit]; linarith

/-- For `sampleGapParams`, `(1 / 2 : ℝ) < criticalTemp sampleGapParams`. -/
theorem sampleGapParams_half_lt_criticalTemp : (1 / 2 : ℝ) < criticalTemp sampleGapParams :=
  lt_criticalTemp_of_gapFun_pos sampleGapParams_isPositive (by norm_num)
    sampleGapParams_half_zero_pos

/-- At $T_0 = 1/2$ and maximum box magnetic field $H = 1.24\,T_0 / \mu_B$, `gapFun` on
`sampleGapParams` is strictly negative. -/
theorem sampleGapParams_half_maxH_neg :
    gapFun sampleGapParams (1 / 2) (1.24 * (1 / 2) / sampleGapParams.muB) 0 < 0 := by
  rw [gapFun_def]
  simp only [sampleGapParams_hbar, sampleGapParams_omegaD, sampleGapParams_u1,
    sampleGapParams_muB, mul_one]
  set H := (1.24 : ℝ) * (1 / 2) / 1
  have hcont := continuous_gapKernel_slice sampleGapParams
    (mem_gapDomainOpen_of_nonneg (T := 1 / 2) (H := H) (by norm_num) le_rfl)
  have hz : (1 : ℝ) * H / (1 / 2) = 1.24 := by dsimp [H]; norm_num
  have hc_gt : 3 / 2 < Real.cosh 1.24 := by
    rw [← coshSqrt_sq 1.24, coshSqrt_def]
    have hsum := (summable_coshSqrt (1.24 ^ 2)).sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
    have h2 : ∑ i ∈ Finset.range 2, ((1.24 : ℝ) ^ 2) ^ i / ((2 * i).factorial : ℝ) =
        1 + 1.24 ^ 2 / 2 := by norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    linarith
  have hc_lt2 : Real.cosh 1.24 < 2 := cosh_lt_two_of_abs_le_1245 (by norm_num)
  have hbound : ∀ ξ : ℝ, gapKernel sampleGapParams (1 / 2) H 0 ξ ≤ 2 / (1 + Real.cosh 1.24) := by
    intro ξ; rw [gapKernel_def, sampleGapParams_muB, hz, mul_div_assoc]
    set w := ((shiftXi sampleGapParams H ξ) ^ 2 + 0) / (1 / 2) ^ 2
    have hw : 0 ≤ w := by positivity
    have hle : sinhDivSqrt w / (coshSqrt w + Real.cosh 1.24) ≤
        sinhDivSqrt 0 / (coshSqrt 0 + Real.cosh 1.24) := by
      rcases hw.eq_or_lt with h0 | hw_pos
      · rw [← h0]
      · exact (strictAntiOn_sinhDivSqrt_div_coshSqrt_add (Real.cosh_pos _).le hc_lt2
          (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw_pos).le
    simp only [sinhDivSqrt_zero, coshSqrt_zero] at hle
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left hle two_pos.le).trans_eq (by ring)
  have hc := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) fun ξ _ ↦ hbound ξ
  rw [intervalIntegral.integral_const, smul_eq_mul] at hc
  have hval_lt : (1 - -1) * (2 / (1 + Real.cosh 1.24)) < 1 / (5 / 8 : ℝ) := by
    rw [show (1 - -1) * (2 / (1 + Real.cosh 1.24)) = 4 / (1 + Real.cosh 1.24) by ring,
      div_lt_iff₀ (by linarith)]; linarith
  linarith

/-- For `sampleGapParams`, `(1 / 20 : ℝ) < criticalTemp sampleGapParams`. -/
theorem sampleGapParams_one_twentieth_lt_criticalTemp :
    (1 / 20 : ℝ) < criticalTemp sampleGapParams :=
  lt_trans (by norm_num) sampleGapParams_half_lt_criticalTemp

/-- At $T_0 = 1 / 20 < \tau_1$, `gapFun sampleGapParams (1 / 20) H 0` stays strictly positive for
every $H \in [0, 1.24\,T_0 / \mu_B]$. -/
theorem sampleGapParams_one_twentieth_maxH_pos :
    ∀ H ∈ Set.Icc (0 : ℝ) (1.24 * (1 / 20) / sampleGapParams.muB),
      0 < gapFun sampleGapParams (1 / 20) H 0 := by
  set Hmax := (1.24 : ℝ) * (1 / 20) / sampleGapParams.muB
  suffices hmax_pos : 0 < gapFun sampleGapParams (1 / 20) Hmax 0 by
    intro H hH; rcases hH.2.eq_or_lt with rfl | hlt
    · exact hmax_pos
    · have hanti := strictAntiOn_gapFun_H sampleGapParams_isPositive
        (by norm_num : (0 : ℝ) < 1 / 20) (le_rfl : (0 : ℝ) ≤ 0)
      have hsub : Hmax ≤ 1.245 * (1 / 20) / sampleGapParams.muB := by
        dsimp [Hmax]; simp only [sampleGapParams_muB]; norm_num
      exact lt_trans hmax_pos
        (hanti ⟨hH.1, hH.2.trans hsub⟩ ⟨by dsimp [Hmax]; simp; norm_num, hsub⟩ hlt)
  rw [gapFun_def]
  simp only [sampleGapParams_hbar, sampleGapParams_omegaD, sampleGapParams_u1, mul_one]
  have hcont := continuous_gapKernel_slice sampleGapParams
    (mem_gapDomainOpen_of_nonneg (T := 1 / 20) (H := Hmax) (by norm_num) le_rfl)
  set s₀ := sampleGapParams.a * Hmax + sampleGapParams.b * Hmax ^ 2
  have hs₀_val : s₀ = 0.1 * 0.062 + 0.1 * 0.062 ^ 2 := by
    dsimp [s₀, Hmax]; simp only [sampleGapParams_a, sampleGapParams_b, sampleGapParams_muB]
    norm_num
  set L := -s₀ - 1 / 5; set R := -s₀ + 1 / 5
  have hL_ge : -1 ≤ L := by dsimp [L]; linarith [hs₀_val]
  have hL_le_R : L ≤ R := by dsimp [L, R]; linarith
  have hR_le : R ≤ 1 := by dsimp [R]; linarith [hs₀_val]
  have hsplit : (∫ ξ in (-1 : ℝ)..1, gapKernel sampleGapParams (1 / 20) Hmax 0 ξ) =
      (∫ ξ in (-1 : ℝ)..L, gapKernel sampleGapParams (1 / 20) Hmax 0 ξ) +
        (∫ ξ in L..R, gapKernel sampleGapParams (1 / 20) Hmax 0 ξ) +
        (∫ ξ in R..1, gapKernel sampleGapParams (1 / 20) Hmax 0 ξ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hnn1 : 0 ≤ ∫ ξ in (-1 : ℝ)..L, gapKernel sampleGapParams (1 / 20) Hmax 0 ξ :=
    intervalIntegral.integral_nonneg hL_ge fun _ _ ↦ gapKernel_nonneg (by norm_num) le_rfl
  have hnn3 : 0 ≤ ∫ ξ in R..1, gapKernel sampleGapParams (1 / 20) Hmax 0 ξ :=
    intervalIntegral.integral_nonneg hR_le fun _ _ ↦ gapKernel_nonneg (by norm_num) le_rfl
  have hz : sampleGapParams.muB * Hmax / (1 / 20) = 1.24 := by
    dsimp [Hmax]; simp only [sampleGapParams_muB]; norm_num
  have hc_lt2 : Real.cosh 1.24 < 2 := cosh_lt_two_of_abs_le_1245 (by norm_num)
  have hlow_on : ∀ ξ ∈ Set.Icc L R,
      5 * Real.sinh 4 / (Real.cosh 4 + 2) ≤ gapKernel sampleGapParams (1 / 20) Hmax 0 ξ := by
    intro ξ hξ; rw [gapKernel_def, shiftXi_def, hz,
      show ξ + sampleGapParams.a * Hmax + sampleGapParams.b * Hmax ^ 2 = ξ + s₀ by dsimp [s₀]; ring,
      add_zero]
    set w := (ξ + s₀) ^ 2 / (1 / 20 : ℝ) ^ 2
    have hw_le : w ≤ (4 : ℝ) ^ 2 := by
      have h1 : -(1 / 5 : ℝ) ≤ ξ + s₀ := by dsimp [L] at hξ; linarith [hξ.1]
      have h2 : ξ + s₀ ≤ 1 / 5 := by dsimp [R] at hξ; linarith [hξ.2]
      exact (div_le_div_of_nonneg_right (by nlinarith : (ξ + s₀) ^ 2 ≤ (1 / 5) ^ 2)
        (by norm_num)).trans_eq (by norm_num)
    have hge1 : sinhDivSqrt ((4 : ℝ) ^ 2) / (coshSqrt ((4 : ℝ) ^ 2) + Real.cosh 1.24) ≤
        sinhDivSqrt w / (coshSqrt w + Real.cosh 1.24) := by
      rcases hw_le.eq_or_lt with h_eq | hw_lt
      · rw [h_eq]
      · exact (strictAntiOn_sinhDivSqrt_div_coshSqrt_add (Real.cosh_pos _).le hc_lt2
          (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by norm_num)) hw_lt).le
    rw [← sinh_div_eq_sinhDivSqrt_sq (by norm_num : (4 : ℝ) ≠ 0), coshSqrt_sq] at hge1
    have hge2 := div_le_div_of_nonneg_left
      (div_nonneg (Real.sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 4))
        (by norm_num : (0 : ℝ) ≤ 4))
      (add_pos (Real.cosh_pos 4) (Real.cosh_pos 1.24)) (by linarith : _ ≤ Real.cosh 4 + 2)
    rw [show (1 : ℝ) / (1 / 20) = 20 by norm_num]
    calc
      5 * Real.sinh 4 / (Real.cosh 4 + 2)
          = 20 * ((Real.sinh 4 / 4) / (Real.cosh 4 + 2)) := by ring
      _ ≤ 20 * (sinhDivSqrt w / (coshSqrt w + Real.cosh 1.24)) :=
          mul_le_mul_of_nonneg_left (hge2.trans hge1) (by norm_num)
      _ = 20 * sinhDivSqrt w / (coshSqrt w + Real.cosh 1.24) := (mul_div_assoc _ _ _).symm
  have hc := intervalIntegral.integral_mono_on hL_le_R (intervalIntegrable_const (μ := volume))
    (hcont.intervalIntegrable _ _) hlow_on
  rw [intervalIntegral.integral_const, show R - L = 2 / 5 by dsimp [L, R]; ring, smul_eq_mul] at hc
  have hexp4 : 25 < Real.exp 4 := by
    rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    exact lt_trans (by norm_num : (25 : ℝ) < 2.7 ^ 4)
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
  have hexp_neg4 : Real.exp (-4 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hmid_gt : 1 / (5 / 8 : ℝ) < (2 / 5 : ℝ) * (5 * Real.sinh 4 / (Real.cosh 4 + 2)) := by
    rw [show (2 / 5 : ℝ) * (5 * Real.sinh 4 / (Real.cosh 4 + 2)) =
        2 * Real.sinh 4 / (Real.cosh 4 + 2) by ring,
      lt_div_iff₀ (by linarith [Real.cosh_pos 4]), Real.sinh_eq, Real.cosh_eq]; linarith
  rw [hsplit]; linarith

end Papers.arxiv_2501_12609

end

end
