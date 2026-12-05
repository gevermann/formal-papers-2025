module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2501_18428.EntropyDensity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Zygmund `L log L` Orlicz Space and Entropy Comparison Estimates

This module formalizes the Zygmund Young function `zygmundYoung` (`t ↦ t * log (e + t)`), the
Zygmund Orlicz space predicate `MemLlogL` and Luxemburg seminorm `llogLNorm` on arbitrary measure
spaces, and the two-sided comparison estimates between `∫ entropyF (w x) ∂μ` and `llogLNorm w μ`
from Appendix A (`\label{Llog L estimate}`).

## Main declarations

* `zygmundYoung`, `llogLNorm`, `MemLlogL`: Zygmund Young function (`\label{defLlogL}`), proved
  to be a `Δ₂` Young function (`isYoungFunction_zygmundYoung`, `satisfiesDelta2_zygmundYoung`),
  with Luxemburg seminorm, triangle inequality, scaling, and `L¹` embedding API.
* `integrable_entropyF_iff_memLlogL`, `integral_entropyF_le_llogLNorm`,
  `llogLNorm_le_integral_entropyF`: two-sided `L log L` entropy comparison bounds
  (`\label{Llog L estimate}`, `\label{f in llogl}`, `\label{w in llogl}`).
* `llogLNorm_const_one_Ico_le`: explicit `L log L` norm bound for the constant function `1` on
  `[-P, P)` (`\label{estimL.LlogL}`).

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{defLlogL}`: `zygmundYoung`, `llogLNorm`, `MemLlogL`, `isYoungFunction_zygmundYoung`,
  `satisfiesDelta2_zygmundYoung`.
* `\label{Llog L estimate}`, `\label{f in llogl}`, `\label{w in llogl}`:
  `integrable_entropyF_iff_memLlogL`, `integral_entropyF_le_llogLNorm`,
  `llogLNorm_le_integral_entropyF`.
* `\label{estimL.LlogL}`: `llogLNorm_const_one_Ico_le`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_18428

/-! ### Zygmund Young function and `L log L` Orlicz space -/

/-- The Zygmund Young function `Φ(t) = t * log (e + t)` for `t : ℝ≥0`. -/
noncomputable def zygmundYoung (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((t : ℝ) * Real.log (Real.exp 1 + (t : ℝ)))

/-- Definitional unfolding of `zygmundYoung`. -/
theorem zygmundYoung_def :
    zygmundYoung = fun t : ℝ≥0 ↦ ENNReal.ofReal ((t : ℝ) * Real.log (Real.exp 1 + (t : ℝ))) := by
  rfl

@[simp, grind =]
theorem zygmundYoung_apply (t : ℝ≥0) :
    zygmundYoung t = ENNReal.ofReal ((t : ℝ) * Real.log (Real.exp 1 + (t : ℝ))) := by
  rfl

@[grind =]
theorem zygmundYoung_zero : zygmundYoung 0 = 0 := by
  simp [zygmundYoung_apply]

/-- Luxemburg seminorm on the Zygmund space `L log L(μ)`. -/
noncomputable def llogLNorm {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) : ℝ :=
  (eLuxemburgNorm zygmundYoung f μ).toReal

/-- Definitional unfolding of `llogLNorm`. -/
theorem llogLNorm_def {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    llogLNorm f μ = (eLuxemburgNorm zygmundYoung f μ).toReal := by
  rfl

/-- Membership in the Zygmund space `L log L(μ)`. -/
def MemLlogL {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) : Prop :=
  MemOrlicz zygmundYoung f μ

@[simp, grind =]
theorem memLlogL_iff {α : Type*} [MeasurableSpace α] {f : α → ℝ} {μ : Measure α} :
    MemLlogL f μ ↔ MemOrlicz zygmundYoung f μ := Iff.rfl

private lemma one_le_log_exp_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) := by
  have h : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + x) :=
    Real.log_le_log (Real.exp_pos 1) (by linarith)
  rwa [Real.log_exp] at h

private lemma zygmundReal_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * Real.log (Real.exp 1 + x) :=
  mul_nonneg hx (zero_le_one.trans (one_le_log_exp_add hx))

private lemma continuous_log_exp_add_abs :
    Continuous (fun y : ℝ ↦ Real.log (Real.exp 1 + |y|)) := by
  refine Real.continuousOn_log.comp_continuous (continuous_const.add continuous_abs) fun y ↦ ?_
  exact (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg y)).ne'

private lemma convexOn_zygmundReal :
    ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x * Real.log (Real.exp 1 + x)) := by
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun t : ℝ ↦ t * Real.log (Real.exp 1 + t))
        (Real.log (Real.exp 1 + x) + x * (Real.exp 1 + x)⁻¹) x := fun x hx ↦ by
    have hpos : Real.exp 1 + x ≠ 0 := (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hx).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp 1 + t) 1 x :=
      (hasDerivAt_id' x).const_add (Real.exp 1)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp 1 + t))
        (1 / (Real.exp 1 + x)) x :=
      h1.log hpos
    have hm : HasDerivAt (fun t : ℝ ↦ t * Real.log (Real.exp 1 + t))
        (1 * Real.log (Real.exp 1 + x) + x * (1 / (Real.exp 1 + x))) x :=
      (hasDerivAt_id' x).mul hlog
    simpa only [one_mul, one_div] using hm
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) ?_ ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hderiv x hx.le).differentiableAt.differentiableWithinAt
  · intro a ha b hb hab
    rw [interior_Ici] at ha hb
    rw [(hderiv a ha.le).deriv, (hderiv b hb.le).deriv]
    have hpa : 0 < Real.exp 1 + a := add_pos_of_pos_of_nonneg (Real.exp_pos 1) ha.le
    have hpb : 0 < Real.exp 1 + b := add_pos_of_pos_of_nonneg (Real.exp_pos 1) hb.le
    have hlog : Real.log (Real.exp 1 + a) ≤ Real.log (Real.exp 1 + b) :=
      Real.log_le_log hpa (by linarith)
    have hrat : a * (Real.exp 1 + a)⁻¹ ≤ b * (Real.exp 1 + b)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpa hpb]
      have : 0 ≤ Real.exp 1 * (b - a) := mul_nonneg (Real.exp_pos 1).le (by linarith)
      linarith
    linarith

/-- `zygmundYoung` is a Young function in the sense of `MeasureTheory.IsYoungFunction`. -/
theorem isYoungFunction_zygmundYoung : IsYoungFunction zygmundYoung := by
  rw [isYoungFunction_iff]
  refine ⟨zygmundYoung_zero, ?_, ?_, ?_, ?_⟩
  · intro a b t₁ t₂ ht
    have ht_real : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
    have hconv := convexOn_zygmundReal.2 (NNReal.coe_nonneg a) (NNReal.coe_nonneg b)
      (NNReal.coe_nonneg t₁) (NNReal.coe_nonneg t₂) ht_real
    simp only [smul_eq_mul] at hconv
    simp only [zygmundYoung_apply]
    have hcoe : ((t₁ * a + t₂ * b : ℝ≥0) : ℝ) = (t₁ : ℝ) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ) := by
      push_cast; rfl
    rw [hcoe]
    calc ENNReal.ofReal (((t₁ : ℝ) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ)) *
            Real.log (Real.exp 1 + ((t₁ : ℝ) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ))))
        ≤ ENNReal.ofReal ((t₁ : ℝ) * ((a : ℝ) * Real.log (Real.exp 1 + (a : ℝ))) +
            (t₂ : ℝ) * ((b : ℝ) * Real.log (Real.exp 1 + (b : ℝ)))) :=
          ENNReal.ofReal_le_ofReal hconv
      _ = ENNReal.ofReal ((t₁ : ℝ) * ((a : ℝ) * Real.log (Real.exp 1 + (a : ℝ)))) +
            ENNReal.ofReal ((t₂ : ℝ) * ((b : ℝ) * Real.log (Real.exp 1 + (b : ℝ)))) :=
          ENNReal.ofReal_add (mul_nonneg t₁.2 (zygmundReal_nonneg a.2))
            (mul_nonneg t₂.2 (zygmundReal_nonneg b.2))
      _ = (t₁ : ℝ≥0∞) * ENNReal.ofReal ((a : ℝ) * Real.log (Real.exp 1 + (a : ℝ))) +
            (t₂ : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) * Real.log (Real.exp 1 + (b : ℝ))) := by
          have ht1 : ENNReal.ofReal ((t₁ : ℝ) * ((a : ℝ) * Real.log (Real.exp 1 + (a : ℝ)))) =
              (t₁ : ℝ≥0∞) * ENNReal.ofReal ((a : ℝ) * Real.log (Real.exp 1 + (a : ℝ))) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg t₁), ENNReal.ofReal_coe_nnreal]
          have ht2 : ENNReal.ofReal ((t₂ : ℝ) * ((b : ℝ) * Real.log (Real.exp 1 + (b : ℝ)))) =
              (t₂ : ℝ≥0∞) * ENNReal.ofReal ((b : ℝ) * Real.log (Real.exp 1 + (b : ℝ))) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg t₂), ENNReal.ofReal_coe_nnreal]
          rw [ht1, ht2]
  · intro x
    have hcont : Continuous zygmundYoung := by
      refine ENNReal.continuous_ofReal.comp ?_
      refine NNReal.continuous_coe.mul ?_
      refine Real.continuousOn_log.comp_continuous
        (continuous_const.add NNReal.continuous_coe) fun t ↦ ?_
      exact (add_pos_of_pos_of_nonneg (Real.exp_pos 1) t.2).ne'
    exact hcont.continuousAt.continuousWithinAt
  · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
  · refine ⟨1, ?_⟩
    rw [zygmundYoung_apply, ENNReal.ofReal_pos]
    exact mul_pos zero_lt_one (zero_lt_one.trans_le (one_le_log_exp_add zero_le_one))

/-- `zygmundYoung` satisfies the global `Δ₂` condition (with constant `4`). -/
theorem satisfiesDelta2_zygmundYoung : SatisfiesDelta2 zygmundYoung := by
  rw [satisfiesDelta2_iff]
  refine ⟨4, fun t ↦ ?_⟩
  simp only [zygmundYoung_apply]
  have hlog : Real.log (Real.exp 1 + 2 * (t : ℝ)) ≤ 2 * Real.log (Real.exp 1 + (t : ℝ)) := by
    have h1 : Real.exp 1 + 2 * (t : ℝ) ≤ (Real.exp 1 + (t : ℝ)) ^ 2 := by
      have he : 2 ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      nlinarith [t.2]
    have hpos : 0 < Real.exp 1 + 2 * (t : ℝ) :=
      add_pos_of_pos_of_nonneg (Real.exp_pos 1) (by positivity)
    calc Real.log (Real.exp 1 + 2 * (t : ℝ))
        ≤ Real.log ((Real.exp 1 + (t : ℝ)) ^ 2) := Real.log_le_log hpos h1
      _ = 2 * Real.log (Real.exp 1 + (t : ℝ)) := by rw [Real.log_pow]; norm_num
  have hmul : (2 * (t : ℝ)) * Real.log (Real.exp 1 + 2 * (t : ℝ)) ≤
      4 * ((t : ℝ) * Real.log (Real.exp 1 + (t : ℝ))) := by
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ))
    linarith
  have hcoe : ((2 * t : ℝ≥0) : ℝ) = 2 * (t : ℝ) := by push_cast; rfl
  rw [hcoe]
  calc ENNReal.ofReal (2 * (t : ℝ) * Real.log (Real.exp 1 + 2 * (t : ℝ)))
      ≤ ENNReal.ofReal (4 * ((t : ℝ) * Real.log (Real.exp 1 + (t : ℝ)))) :=
        ENNReal.ofReal_le_ofReal hmul
    _ = ((4 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((t : ℝ) * Real.log (Real.exp 1 + (t : ℝ))) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num

section LlogLAPI

variable {α : Type*} [MeasurableSpace α]

/-- Every function in `MemLlogL` is `μ`-almost everywhere strongly measurable. -/
theorem MemLlogL.aestronglyMeasurable {f : α → ℝ} {μ : Measure α} (hf : MemLlogL f μ) :
    AEStronglyMeasurable f μ := MemOrlicz.aestronglyMeasurable hf

/-- Every function in `MemLlogL` has finite extended Zygmund Luxemburg norm. -/
theorem MemLlogL.eLuxemburgNorm_lt_top {f : α → ℝ} {μ : Measure α} (hf : MemLlogL f μ) :
    eLuxemburgNorm zygmundYoung f μ < ∞ := MemOrlicz.eLuxemburgNorm_lt_top hf

/-- The zero function belongs to `MemLlogL`. -/
theorem MemLlogL.zero (μ : Measure α) : MemLlogL (fun _ : α ↦ (0 : ℝ)) μ :=
  MemOrlicz.zero isYoungFunction_zygmundYoung μ

@[simp, grind =]
theorem llogLNorm_zero (μ : Measure α) : llogLNorm (fun _ : α ↦ (0 : ℝ)) μ = 0 := by
  rw [llogLNorm_def,
    show (fun _ : α ↦ (0 : ℝ)) = (0 : α → ℝ) from rfl,
    eLuxemburgNorm_zero_of_map_zero zygmundYoung_zero, ENNReal.toReal_zero]

/-- Nonnegativity of `llogLNorm`. -/
theorem llogLNorm_nonneg (f : α → ℝ) (μ : Measure α) : 0 ≤ llogLNorm f μ :=
  ENNReal.toReal_nonneg

/-- Triangle inequality for `llogLNorm` on `MemLlogL`. -/
theorem llogLNorm_add_le {f g : α → ℝ} {μ : Measure α}
    (hf : MemLlogL f μ) (hg : MemLlogL g μ) :
    llogLNorm (f + g) μ ≤ llogLNorm f μ + llogLNorm g μ := by
  simp only [llogLNorm_def]
  rw [← ENNReal.toReal_add hf.eLuxemburgNorm_lt_top.ne hg.eLuxemburgNorm_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hf.eLuxemburgNorm_lt_top.ne, hg.eLuxemburgNorm_lt_top.ne⟩)
    (eLuxemburgNorm_add_le isYoungFunction_zygmundYoung
      hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- Positive homogeneity of `llogLNorm`. -/
theorem llogLNorm_const_smul (c : ℝ) (f : α → ℝ) (μ : Measure α) :
    llogLNorm (c • f) μ = |c| * llogLNorm f μ := by
  simp only [llogLNorm_def, eLuxemburgNorm_const_smul isYoungFunction_zygmundYoung,
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- Almost-everywhere monotonicity of `llogLNorm`. -/
theorem llogLNorm_mono_ae {f g : α → ℝ} {μ : Measure α} (hg : MemLlogL g μ)
    (hfg : ∀ᵐ x ∂μ, |f x| ≤ |g x|) : llogLNorm f μ ≤ llogLNorm g μ := by
  simp only [llogLNorm_def]
  refine ENNReal.toReal_mono hg.eLuxemburgNorm_lt_top.ne
    (eLuxemburgNorm_mono_ae isYoungFunction_zygmundYoung.monotone ?_)
  filter_upwards [hfg] with x hx
  exact_mod_cast hx

/-- Almost-everywhere congruence of `llogLNorm`. -/
theorem llogLNorm_congr_ae {f g : α → ℝ} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    llogLNorm f μ = llogLNorm g μ := by
  simp only [llogLNorm_def, eLuxemburgNorm_congr_ae hfg]

/-- Characterization of `MemLlogL` via Bochner integrability of `|f| * log (e + |f|)`. -/
theorem memLlogL_iff_integrable_zygmund {f : α → ℝ} {μ : Measure α} :
    MemLlogL f μ ↔
      AEStronglyMeasurable f μ ∧
        Integrable (fun x ↦ |f x| * Real.log (Real.exp 1 + |f x|)) μ := by
  rw [memLlogL_iff,
    memOrlicz_iff_orliczModular_lt_top isYoungFunction_zygmundYoung satisfiesDelta2_zygmundYoung]
  refine and_congr_right fun hf ↦ ?_
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| * Real.log (Real.exp 1 + |f x|)) μ :=
    (continuous_abs.mul continuous_log_exp_add_abs).comp_aestronglyMeasurable hf
  have hnn : ∀ᵐ x ∂μ, 0 ≤ |f x| * Real.log (Real.exp 1 + |f x|) :=
    Eventually.of_forall fun x ↦ zygmundReal_nonneg (abs_nonneg (f x))
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas hnn, lt_top_iff_ne_top, orliczModular_def]
  simp only [zygmundYoung_apply, coe_nnNorm, Real.norm_eq_abs]

/-- Every function in `L log L(μ)` is integrable (`L¹(μ)`), since `|t| ≤ |t| log (e + |t|)`. -/
theorem MemLlogL.integrable {f : α → ℝ} {μ : Measure α} (hf : MemLlogL f μ) :
    Integrable f μ := by
  obtain ⟨hmeas, hint⟩ := memLlogL_iff_integrable_zygmund.1 hf
  refine hint.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg (f x)) (one_le_log_exp_add (abs_nonneg (f x)))

/-- Modular bound `∫⁻ x, zygmundYoung (‖f x‖₊ / c) ∂μ ≤ 1` for any `c ≥ llogLNorm f μ`
with `0 < c` and `MemLlogL f μ`. -/
theorem lintegral_zygmund_div_le_one {f : α → ℝ} {μ : Measure α} (hf : MemLlogL f μ)
    {c : ℝ} (hc0 : 0 < c) (hc : llogLNorm f μ ≤ c) :
    ∫⁻ x, zygmundYoung (‖f x‖₊ / ⟨c, hc0.le⟩) ∂μ ≤ 1 := by
  set cNN : ℝ≥0 := ⟨c, hc0.le⟩
  have hle : eLuxemburgNorm zygmundYoung f μ ≤ (cNN : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hf.eLuxemburgNorm_lt_top.ne]
    have hCeq : ENNReal.ofReal c = (cNN : ℝ≥0∞) := by
      rw [show c = (cNN : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
    rw [← hCeq, ← llogLNorm_def]
    exact ENNReal.ofReal_le_ofReal hc
  exact (eLuxemburgNorm_le_coe_iff isYoungFunction_zygmundYoung hf.aestronglyMeasurable
    (show (0 : ℝ≥0) < cNN from hc0)).1 hle

end LlogLAPI

/-! ### Lemma 8: `L log L` entropy comparison estimates -/

private lemma entropyF_le_zygmund_scaled {x μ₀ : ℝ} (hx : 0 ≤ x) (hμ₀ : 1 ≤ μ₀) :
    entropyF x ≤ μ₀ * ((x / μ₀) * Real.log (Real.exp 1 + x / μ₀)) + x * Real.log μ₀ := by
  have hμ0 : 0 < μ₀ := zero_lt_one.trans_le hμ₀
  have hlogμ : 0 ≤ Real.log μ₀ := Real.log_nonneg hμ₀
  by_cases hxe : (Real.exp 1)⁻¹ ≤ x
  · have hxpos : 0 < x := (inv_pos.2 (Real.exp_pos 1)).trans_le hxe
    rw [entropyF_of_ge hxe]
    set u : ℝ := x / μ₀
    have hu_pos : 0 < u := div_pos hxpos hμ0
    have hx_eq : x = μ₀ * u := by simp only [u]; field_simp [hμ0.ne']
    have hrhs : μ₀ * (u * Real.log (Real.exp 1 + u)) + x * Real.log μ₀ =
        x * Real.log (Real.exp 1 + u) + x * Real.log μ₀ := by
      rw [← mul_assoc, ← hx_eq]
    rw [hrhs]
    have hlog_eq : Real.log (Real.exp 1 + u) + Real.log μ₀ - Real.log x =
        Real.log (1 + Real.exp 1 / u) := by
      have h1 : 0 < Real.exp 1 + u := add_pos (Real.exp_pos 1) hu_pos
      rw [← Real.log_mul h1.ne' hμ0.ne', ← Real.log_div (mul_pos h1 hμ0).ne' hxpos.ne']
      congr 1
      simp only [u]
      field_simp [hμ0.ne', hxpos.ne']
      ring
    suffices hcore : (Real.exp 1)⁻¹ ≤ x * Real.log (1 + Real.exp 1 / u) by
      linarith [show x * Real.log (1 + Real.exp 1 / u) =
        x * Real.log (Real.exp 1 + u) + x * Real.log μ₀ - x * Real.log x by
          rw [← hlog_eq]; ring]
    by_cases hue : (Real.exp 1)⁻¹ ≤ u
    · have hderiv : ∀ v : ℝ, 0 < v →
          HasDerivAt (fun t : ℝ ↦ t * Real.log (1 + Real.exp 1 / t))
            (Real.log (1 + Real.exp 1 / v) - (Real.exp 1 / v) / (1 + Real.exp 1 / v)) v :=
        fun v hv0 ↦ by
        have harg : 0 < 1 + Real.exp 1 / v := add_pos zero_lt_one (div_pos (Real.exp_pos 1) hv0)
        have hdiv : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp 1 / t) (-(Real.exp 1) / v ^ 2) v := by
          have h1 := (hasDerivAt_inv hv0.ne').const_mul (Real.exp 1)
          have h2 := h1.const_add 1
          convert h2 using 1
          · ext t; simp [div_eq_mul_inv]
          · ring
        have hlogd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp 1 / t))
            ((-(Real.exp 1) / v ^ 2) / (1 + Real.exp 1 / v)) v :=
          hdiv.log harg.ne'
        have hm : HasDerivAt (fun t : ℝ ↦ t * Real.log (1 + Real.exp 1 / t))
            (1 * Real.log (1 + Real.exp 1 / v) +
              v * ((-(Real.exp 1) / v ^ 2) / (1 + Real.exp 1 / v))) v :=
          (hasDerivAt_id' v).mul hlogd
        have h_simp : 1 * Real.log (1 + Real.exp 1 / v) +
            v * ((-(Real.exp 1) / v ^ 2) / (1 + Real.exp 1 / v)) =
            Real.log (1 + Real.exp 1 / v) - (Real.exp 1 / v) / (1 + Real.exp 1 / v) := by
          field_simp [hv0.ne', harg.ne']
          ring
        rwa [h_simp] at hm
      have hmono : MonotoneOn (fun v : ℝ ↦ v * Real.log (1 + Real.exp 1 / v)) (Ioi 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
        · intro v hv
          exact (hderiv v hv).continuousAt.continuousWithinAt
        · intro v hv
          rw [interior_Ioi] at hv
          exact (hderiv v hv).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [interior_Ioi] at hv
          rw [(hderiv v hv).deriv, sub_nonneg]
          set y : ℝ := Real.exp 1 / v
          have hy : 0 < y := div_pos (Real.exp_pos 1) hv
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 (add_pos zero_lt_one hy))
          rw [Real.log_inv] at h1
          have h2 : 1 - (1 + y)⁻¹ = y / (1 + y) := by
            field_simp [(add_pos zero_lt_one hy).ne']; ring
          linarith
      have hge := hmono (inv_pos.2 (Real.exp_pos 1)) hu_pos hue
      have hval : (Real.exp 1)⁻¹ ≤
          (Real.exp 1)⁻¹ * Real.log (1 + Real.exp 1 / (Real.exp 1)⁻¹) := by
        have h1 : Real.exp 1 ≤ 1 + Real.exp 1 / (Real.exp 1)⁻¹ := by
          have : Real.exp 1 / (Real.exp 1)⁻¹ = Real.exp 1 * Real.exp 1 := div_inv_eq_mul _ _
          have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          nlinarith [Real.exp_pos 1]
        have hlog1 : 1 ≤ Real.log (1 + Real.exp 1 / (Real.exp 1)⁻¹) := by
          have h := Real.log_le_log (Real.exp_pos 1) h1
          rwa [Real.log_exp] at h
        exact le_mul_of_one_le_right (inv_nonneg.2 (Real.exp_pos 1).le) hlog1
      have hstep : (Real.exp 1)⁻¹ ≤ u * Real.log (1 + Real.exp 1 / u) := hval.trans hge
      rw [hx_eq, mul_assoc]
      exact hstep.trans (le_mul_of_one_le_left ((inv_nonneg.2 (Real.exp_pos 1).le).trans hstep) hμ₀)
    · have hu_lt : u < (Real.exp 1)⁻¹ := not_le.1 hue
      have hdiv_ge : Real.exp 1 ≤ 1 + Real.exp 1 / u := by
        have h1 : Real.exp 1 * Real.exp 1 ≤ Real.exp 1 / u := by
          rw [le_div_iff₀ hu_pos]
          have h2 := mul_le_mul_of_nonneg_left hu_lt.le
            (mul_pos (Real.exp_pos 1) (Real.exp_pos 1)).le
          have h3 : Real.exp 1 * Real.exp 1 * (Real.exp 1)⁻¹ = Real.exp 1 := by
            field_simp [Real.exp_ne_zero 1]
          linarith
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith [Real.exp_pos 1]
      have hlog1 : 1 ≤ Real.log (1 + Real.exp 1 / u) := by
        have h := Real.log_le_log (Real.exp_pos 1) hdiv_ge
        rwa [Real.log_exp] at h
      exact hxe.trans (le_mul_of_one_le_right hxpos.le hlog1)
  · rw [entropyF_of_le (not_le.1 hxe).le]
    exact add_nonneg
      (mul_nonneg hμ0.le (zygmundReal_nonneg (div_nonneg hx hμ0.le)))
      (mul_nonneg hx hlogμ)

private lemma zygmund_le_mul_add_entropyF {x : ℝ} (hx : 0 ≤ x) :
    x * Real.log (Real.exp 1 + x) ≤ x * Real.log (1 + Real.exp 2) + entropyF x := by
  by_cases hxe : (Real.exp 1)⁻¹ ≤ x
  · have hxpos : 0 < x := (inv_pos.2 (Real.exp_pos 1)).trans_le hxe
    rw [entropyF_of_ge hxe]
    have hle : Real.exp 1 + x ≤ x * (1 + Real.exp 2) := by
      have h1 : Real.exp 1 ≤ x * Real.exp 2 := by
        have h2 := mul_le_mul_of_nonneg_right hxe (Real.exp_pos 2).le
        have h3 : (Real.exp 1)⁻¹ * Real.exp 2 = Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          field_simp [Real.exp_ne_zero 1]
        linarith
      linarith
    have hlog : Real.log (Real.exp 1 + x) ≤ Real.log x + Real.log (1 + Real.exp 2) := by
      rw [← Real.log_mul hxpos.ne' (add_pos zero_lt_one (Real.exp_pos 2)).ne']
      exact Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hx) hle
    have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
    have heinv : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
    linarith
  · rw [entropyF_of_le (not_le.1 hxe).le, add_zero]
    have hle : Real.exp 1 + x ≤ 1 + Real.exp 2 := by
      have hxlt : x < (Real.exp 1)⁻¹ := not_le.1 hxe
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h1 : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ he1
      have h2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
      linarith
    have hlog : Real.log (Real.exp 1 + x) ≤ Real.log (1 + Real.exp 2) :=
      Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hx) hle
    exact mul_le_mul_of_nonneg_left hlog hx

section LlogLEstimates

variable {α : Type*} [MeasurableSpace α]

/-- Equivalence between `entropyF (w ·) ∈ L¹(μ)` and `w ∈ L log L(μ)` for nonnegative
`w ∈ L¹(μ)`. -/
theorem integrable_entropyF_iff_memLlogL {w : α → ℝ} {μ : Measure α}
    (hw_int : Integrable w μ) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) :
    Integrable (fun x ↦ entropyF (w x)) μ ↔ MemLlogL w μ := by
  rw [memLlogL_iff_integrable_zygmund]
  have hmeas_w : AEStronglyMeasurable w μ := hw_int.aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable (fun x ↦ entropyF (w x)) μ :=
    continuous_entropyF.comp_aestronglyMeasurable hmeas_w
  have hmeas_z : AEStronglyMeasurable (fun x ↦ |w x| * Real.log (Real.exp 1 + |w x|)) μ :=
    (continuous_abs.mul continuous_log_exp_add_abs).comp_aestronglyMeasurable hmeas_w
  constructor
  · intro hf_int
    refine ⟨hmeas_w, ?_⟩
    have hdom : Integrable (fun x ↦ w x * Real.log (1 + Real.exp 2) + entropyF (w x)) μ :=
      (hw_int.mul_const _).add hf_int
    refine hdom.mono' hmeas_z ?_
    filter_upwards [hw_nn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (zygmundReal_nonneg (abs_nonneg _)), abs_of_nonneg hx]
    exact zygmund_le_mul_add_entropyF hx
  · rintro ⟨_, hz_int⟩
    refine hz_int.mono' hmeas_f ?_
    filter_upwards [hw_nn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (entropyF_nonneg _), abs_of_nonneg hx]
    simpa [Real.log_one] using entropyF_le_zygmund_scaled hx le_rfl

/-- Entropy upper bound in terms of the `L log L` norm:
`∫ f(w) ≤ 1 + ‖w‖_{L log L} + (∫ w) * log (1 + ‖w‖_{L log L})` for nonnegative `w ∈ L log L(μ)`. -/
theorem integral_entropyF_le_llogLNorm {w : α → ℝ} {μ : Measure α}
    (hw_mem : MemLlogL w μ) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) :
    ∫ x, entropyF (w x) ∂μ ≤
      1 + llogLNorm w μ + (∫ x, w x ∂μ) * Real.log (1 + llogLNorm w μ) := by
  have hw_int : Integrable w μ := hw_mem.integrable
  have hf_int : Integrable (fun x ↦ entropyF (w x)) μ :=
    (integrable_entropyF_iff_memLlogL hw_int hw_nn).2 hw_mem
  set μ₀ : ℝ := 1 + llogLNorm w μ
  have hμ₀_ge : 1 ≤ μ₀ := by linarith [llogLNorm_nonneg w μ]
  have hμ₀_pos : 0 < μ₀ := zero_lt_one.trans_le hμ₀_ge
  set μ₀NN : ℝ≥0 := ⟨μ₀, hμ₀_pos.le⟩
  have hlint_le : ∫⁻ x, zygmundYoung (‖w x‖₊ / μ₀NN) ∂μ ≤ 1 :=
    lintegral_zygmund_div_le_one hw_mem hμ₀_pos (by linarith)
  have hmeas_g : AEStronglyMeasurable
      (fun x ↦ (|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀)) μ := by
    have hcont : Continuous (fun y : ℝ ↦ (|y| / μ₀) * Real.log (Real.exp 1 + |y| / μ₀)) := by
      refine (continuous_abs.div_const μ₀).mul ?_
      have h1 : (fun y : ℝ ↦ Real.log (Real.exp 1 + |y| / μ₀)) =
          (fun z : ℝ ↦ Real.log (Real.exp 1 + |z|)) ∘ (fun y : ℝ ↦ y / μ₀) := by
        ext y; simp [abs_div, abs_of_pos hμ₀_pos]
      rw [h1]
      exact continuous_log_exp_add_abs.comp (continuous_id.div_const μ₀)
    exact hcont.comp_aestronglyMeasurable hw_mem.aestronglyMeasurable
  have hnn_g : ∀ᵐ x ∂μ, 0 ≤ (|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀) :=
    Eventually.of_forall fun x ↦ zygmundReal_nonneg (div_nonneg (abs_nonneg _) hμ₀_pos.le)
  have hlint_eq : ∫⁻ x, ENNReal.ofReal ((|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀)) ∂μ =
      ∫⁻ x, zygmundYoung (‖w x‖₊ / μ₀NN) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [zygmundYoung_apply]
    have hcoe : ((‖w x‖₊ / μ₀NN : ℝ≥0) : ℝ) = |w x| / μ₀ := by
      rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]; rfl
    rw [hcoe]
  have hg_int : Integrable (fun x ↦ (|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_g hnn_g).1
      (hlint_eq ▸ (hlint_le.trans_lt ENNReal.one_lt_top).ne)
  have hg_le_one : ∫ x, (|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀) ∂μ ≤ 1 := by
    have hofReal := ofReal_integral_eq_lintegral_ofReal hg_int hnn_g
    have hle : ENNReal.ofReal (∫ x, (|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀) ∂μ) ≤
        ENNReal.ofReal 1 := by
      rw [hofReal, hlint_eq, ENNReal.ofReal_one]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hle
  have hdom_int : Integrable
      (fun x ↦ μ₀ * ((|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀)) +
        w x * Real.log μ₀) μ :=
    (hg_int.const_mul μ₀).add (hw_int.mul_const _)
  have hpt : ∀ᵐ x ∂μ, entropyF (w x) ≤
      μ₀ * ((|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀)) + w x * Real.log μ₀ := by
    filter_upwards [hw_nn] with x hx
    rw [abs_of_nonneg hx]
    exact entropyF_le_zygmund_scaled hx hμ₀_ge
  calc ∫ x, entropyF (w x) ∂μ
      ≤ ∫ x, (μ₀ * ((|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀)) +
          w x * Real.log μ₀) ∂μ := integral_mono_ae hf_int hdom_int hpt
    _ = μ₀ * (∫ x, (|w x| / μ₀) * Real.log (Real.exp 1 + |w x| / μ₀) ∂μ) +
          (∫ x, w x ∂μ) * Real.log μ₀ := by
        rw [integral_add (hg_int.const_mul μ₀) (hw_int.mul_const _),
          integral_const_mul, integral_mul_const]
    _ ≤ μ₀ * 1 + (∫ x, w x ∂μ) * Real.log μ₀ := by
        gcongr
    _ = 1 + llogLNorm w μ + (∫ x, w x ∂μ) * Real.log (1 + llogLNorm w μ) := by
        simp only [μ₀, mul_one]

/-- `L log L` norm upper bound in terms of the entropy integral:
`‖w‖_{L log L} ≤ 1 + (∫ w) * log (1 + e²) + ∫ f(w)` for nonnegative `w ∈ L¹(μ)` with
integrable `entropyF ∘ w`. -/
theorem llogLNorm_le_integral_entropyF {w : α → ℝ} {μ : Measure α}
    (hw_int : Integrable w μ) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hf_int : Integrable (fun x ↦ entropyF (w x)) μ) :
    llogLNorm w μ ≤
      1 + (∫ x, w x ∂μ) * Real.log (1 + Real.exp 2) + ∫ x, entropyF (w x) ∂μ := by
  have hw_mem : MemLlogL w μ := (integrable_entropyF_iff_memLlogL hw_int hw_nn).1 hf_int
  have hz_int : Integrable (fun x ↦ |w x| * Real.log (Real.exp 1 + |w x|)) μ :=
    (memLlogL_iff_integrable_zygmund.1 hw_mem).2
  set C : ℝ := 1 + (∫ x, w x ∂μ) * Real.log (1 + Real.exp 2) + ∫ x, entropyF (w x) ∂μ
  have hw_int_nn : 0 ≤ ∫ x, w x ∂μ := integral_nonneg_of_ae hw_nn
  have hf_int_nn : 0 ≤ ∫ x, entropyF (w x) ∂μ :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ entropyF_nonneg _)
  have hlog_nn : 0 ≤ Real.log (1 + Real.exp 2) :=
    Real.log_nonneg (by linarith [Real.exp_pos 2])
  have hC_ge1 : 1 ≤ C := by
    dsimp only [C]
    linarith [mul_nonneg hw_int_nn hlog_nn]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hz_le : ∫ x, |w x| * Real.log (Real.exp 1 + |w x|) ∂μ ≤ C := by
    have hdom := (hw_int.mul_const (Real.log (1 + Real.exp 2))).add hf_int
    have hpt : ∀ᵐ x ∂μ, |w x| * Real.log (Real.exp 1 + |w x|) ≤
        w x * Real.log (1 + Real.exp 2) + entropyF (w x) := by
      filter_upwards [hw_nn] with x hx
      rw [abs_of_nonneg hx]
      exact zygmund_le_mul_add_entropyF hx
    calc ∫ x, |w x| * Real.log (Real.exp 1 + |w x|) ∂μ
        ≤ ∫ x, (w x * Real.log (1 + Real.exp 2) + entropyF (w x)) ∂μ :=
          integral_mono_ae hz_int hdom hpt
      _ = (∫ x, w x ∂μ) * Real.log (1 + Real.exp 2) + ∫ x, entropyF (w x) ∂μ := by
          rw [integral_add (hw_int.mul_const _) hf_int, integral_mul_const]
      _ ≤ C := by dsimp only [C]; linarith
  have hmod_le : orliczModular zygmundYoung w μ ≤ ENNReal.ofReal C := by
    rw [orliczModular_def]
    have hnn : ∀ᵐ x ∂μ, 0 ≤ |w x| * Real.log (Real.exp 1 + |w x|) :=
      Eventually.of_forall fun x ↦ zygmundReal_nonneg (abs_nonneg _)
    have hEq : ∫⁻ x, zygmundYoung ‖w x‖₊ ∂μ =
        ENNReal.ofReal (∫ x, |w x| * Real.log (Real.exp 1 + |w x|) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hz_int hnn]
      refine lintegral_congr fun x ↦ ?_
      simp [zygmundYoung_apply, Real.norm_eq_abs]
    rw [hEq]
    exact ENNReal.ofReal_le_ofReal hz_le
  set cNN : ℝ≥0 := ⟨C, hC_pos.le⟩
  have hc1 : (1 : ℝ≥0) ≤ cNN := hC_ge1
  have hc0 : (0 : ℝ≥0) < cNN := hC_pos
  have hdiv_le : ∫⁻ x, zygmundYoung (‖w x‖₊ / cNN) ∂μ ≤ 1 := by
    have hpt : ∀ x, zygmundYoung (‖w x‖₊ / cNN) ≤ (cNN⁻¹ : ℝ≥0) * zygmundYoung ‖w x‖₊ := fun x ↦ by
      have hdiv : ‖w x‖₊ / cNN = cNN⁻¹ * ‖w x‖₊ := by rw [div_eq_inv_mul]
      exact hdiv ▸ isYoungFunction_zygmundYoung.map_mul_le (inv_le_one_of_one_le₀ hc1) ‖w x‖₊
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def]
    calc ((cNN⁻¹ : ℝ≥0) : ℝ≥0∞) * orliczModular zygmundYoung w μ
        ≤ ((cNN⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal C :=
          mul_le_mul_of_nonneg_left hmod_le zero_le
      _ = 1 := by
          have hCeq : ENNReal.ofReal C = (cNN : ℝ≥0∞) := by
            rw [show C = (cNN : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
          rw [hCeq, ← ENNReal.coe_mul, inv_mul_cancel₀ hc0.ne', ENNReal.coe_one]
  have helux : eLuxemburgNorm zygmundYoung w μ ≤ (cNN : ℝ≥0∞) :=
    (eLuxemburgNorm_le_coe_iff isYoungFunction_zygmundYoung hw_int.aestronglyMeasurable hc0).2
      hdiv_le
  have htoReal := ENNReal.toReal_mono ENNReal.coe_ne_top helux
  rwa [ENNReal.coe_toReal] at htoReal

/-- Constant-1 `L log L` norm bound on `[-P, P)`:
`‖1‖_{L log L([-P, P))} ≤ 1 + 2 P log(1 + e²) + 2 P e⁻¹` for `P ≥ 0`. -/
theorem llogLNorm_const_one_Ico_le {P : ℝ} (hP : 0 ≤ P) :
    llogLNorm (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ico (-P) P)) ≤
      1 + 2 * P * Real.log (1 + Real.exp 2) + 2 * P * (Real.exp 1)⁻¹ := by
  have hfin : IsFiniteMeasure (volume.restrict (Ico (-P) P)) := ⟨by simp⟩
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ico (-P) P)) :=
    integrable_const 1
  have hf_int : Integrable (fun _ : ℝ ↦ entropyF 1) (volume.restrict (Ico (-P) P)) :=
    integrable_const _
  have hle := llogLNorm_le_integral_entropyF h1_int
    (Eventually.of_forall fun _ ↦ zero_le_one) hf_int
  have hvol : (volume.restrict (Ico (-P) P)).real univ = 2 * P := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  simp only [integral_const, smul_eq_mul, hvol, entropyF_one] at hle
  linarith

end LlogLEstimates


/-- Monotonicity of `MemLlogL` and `llogLNorm` with respect to the underlying measure `μ ≤ ν`. -/
theorem memLlogL_mono_measure {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    {μ ν : Measure α} (hμν : μ ≤ ν) (hf : MemLlogL f ν) :
    MemLlogL f μ ∧ llogLNorm f μ ≤ llogLNorm f ν := by
  have hmeas : AEStronglyMeasurable f μ := hf.aestronglyMeasurable.mono_measure hμν
  have hle : eLuxemburgNorm zygmundYoung f μ ≤ eLuxemburgNorm zygmundYoung f ν := by
    simp only [eLuxemburgNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hg ↦
      iInf₂_le_of_le c hc (iInf_le _ ((lintegral_mono' hμν le_rfl).trans hg))
  have hfμ : MemLlogL f μ :=
    memLlogL_iff.2 (memOrlicz_iff.2 ⟨hmeas, hle.trans_lt hf.eLuxemburgNorm_lt_top⟩)
  exact ⟨hfμ, ENNReal.toReal_mono hf.eLuxemburgNorm_lt_top.ne hle⟩

end Papers.arxiv_2501_18428
