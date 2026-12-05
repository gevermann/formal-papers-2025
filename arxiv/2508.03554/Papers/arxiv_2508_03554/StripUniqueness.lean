module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2508_03554.ConformalStrip

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import TauCeti.Analysis.Complex.Conformal.Removability.Basic

/-!
# Strip Reflection Principle and Slit-Strip Uniqueness

Boundary-value uniqueness theory for antiholomorphic velocity fields on infinite vertical strips
and finite slit strips under standard Lean axioms.

## Source correspondence (`Prandtl_conformal_508.tex`, v1)
* Sec. 1, necessity of `\eqref{im_Pr}` (line 211): `im_pressure_eq_of_singleStrip_bvp`.
* Sec. 3, Prop. 3.1: `eqOn_zero_verticalStrip_of_rightEdge`,
  `eqOn_zero_verticalStrip`, `eqOn_zero_verticalClosedStrip`.
* Sec. 3, Prop. 3.2 (`\label{tresc}`, `\eqref{eq-p1}`, `\eqref{eq-p2}`, `\eqref{eq-50}`,
  `\eqref{formula-2}`, `\eqref{obietnica}`): `stripReflectPlus`, `stripReflectMinus`,
  `iterate_two_mul_stripReflectMinus`, `stripAuxG`, `stripAuxH`, `differentiableOn_stripAuxG`,
  `stripAuxH_imag_axis`, `stripAuxH_eq_exp_on_verticalClosedStrip`,
  `im_eq_add_sum_two_mul_stripReflectMinus`, `hasSum_im_stripAuxH`,
  `singleStrip_antiholomorphic_unique`, `singleStrip_antiholomorphic_unique_closed`.
* Sec. 3, Cor. 3.3: `singleStrip_antiholomorphic_eq_zero`,
  `singleStrip_antiholomorphic_eq_zero_closed`.
* Sec. 4, Rem. 4.2 (repaired with counterexample; see `README.md#formalization-notes` #5):
  `pi_div_spiralStripWidth`, `widder_sharp_growth_exponent_lt_iff`,
  `widderCounterexample`, `widder_remark4_2_counterexample`.
* Sec. 6, Prop. 6.1 (`\eqref{eq-bound}`, `\eqref{jump}`, `\eqref{eq-36dd}`, `\eqref{eq-39dd}`):
  `closure_multiSubStrip`, `iUnion_closure_multiSubStrip`,
  `multiStrip_antiholomorphic_unique`, `multiStrip_antiholomorphic_unique_closure`.

## Formalization Notes
* Sec. 4, Rem. 4.2 (`Prandtl_conformal_508.tex:610-612`): on a strip of width `W = 2πa/(1+a^2)`,
  Widder's critical harmonic growth exponent is `π/W = (a + a⁻¹)/2` (giving `a < 1 / √3`), not
  `a + a⁻¹` (`a ≤ 1`); `widder_remark4_2_counterexample` constructs a non-trivial harmonic function
  vanishing on both edges with `o(exp((a + a⁻¹)|y|))` growth for every `a > 0`.
-/

@[expose] public section

open Complex.HadamardThreeLines Filter Set TauCeti.Complex.HadamardThreeLines Topology

namespace Papers.arxiv_2508_03554

noncomputable section

private lemma ofReal_mul_I_re (t : ℝ) : ((t : ℂ) * Complex.I).re = 0 := by simp
private lemma ofReal_mul_I_im (t : ℝ) : ((t : ℂ) * Complex.I).im = t := by simp

/-! ### Schwarz reflection boundary uniqueness on vertical strips -/

/-- A function holomorphic on `verticalStrip x₀ x₁` (`x₀ < x₁`), continuous on
`{z : ℂ | x₀ < z.re ∧ z.re ≤ x₁}`, and vanishing on `x₁ + i t` vanishes on the open strip. -/
theorem eqOn_zero_verticalStrip_of_rightEdge {x₀ x₁ : ℝ} (hx : x₀ < x₁) {h : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ h (verticalStrip x₀ x₁))
    (hcont : ContinuousOn h {z : ℂ | x₀ < z.re ∧ z.re ≤ x₁})
    (hzero : ∀ t : ℝ, h ((x₁ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    Set.EqOn h 0 (verticalStrip x₀ x₁) := by
  let c : ℝ := x₁ - x₀
  let Ω : Set ℂ := Complex.im ⁻¹' Ioo (-c) c
  let φ : ℂ → ℂ := fun ζ ↦ (x₁ : ℂ) + Complex.I * ζ
  have hφ_re : ∀ ζ : ℂ, (φ ζ).re = x₁ - ζ.im := fun ζ ↦ by simp [φ, Complex.mul_re]; ring
  have hΩconn : IsPreconnected Ω :=
    ((convex_Ioo (-c) c).is_linear_preimage Complex.imCLM.toLinearMap.isLinear).isPreconnected
  have hΩsym : Set.MapsTo (starRingEnd ℂ) Ω Ω := fun ζ hζ ↦ by
    simp only [Ω, mem_preimage, mem_Ioo, Complex.conj_im] at hζ ⊢
    exact ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  have hφ_diff : Differentiable ℂ φ := (differentiable_id.const_mul Complex.I).const_add _
  have hcomp_cont : ContinuousOn (h ∘ φ) (Ω ∩ {ζ : ℂ | 0 ≤ ζ.im}) :=
    hcont.comp hφ_diff.continuous.continuousOn fun ζ hζ ↦ by
      simp only [Ω, mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq] at hζ
      rw [mem_ofPred_eq, hφ_re]; exact ⟨by linarith [hζ.1.2], by linarith [hζ.2]⟩
  have hcomp_holo : DifferentiableOn ℂ (h ∘ φ) (Ω ∩ {ζ : ℂ | 0 < ζ.im}) :=
    hholo.comp hφ_diff.differentiableOn fun ζ hζ ↦ by
      simp only [Ω, mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq] at hζ
      rw [mem_verticalStrip_iff, hφ_re]; exact ⟨by linarith [hζ.1.2], by linarith [hζ.2]⟩
  have hcomp_zero : ∀ ζ ∈ Ω, ζ.im = 0 → (h ∘ φ) ζ = 0 := fun ζ _ hζ0 ↦ by
    have hζ_eq : φ ζ = (x₁ : ℂ) + (ζ.re : ℂ) * Complex.I := by
      conv_lhs => rw [show ζ = (ζ.re : ℂ) by apply Complex.ext <;> simp [hζ0]]
      dsimp [φ]; ring
    simpa [Function.comp_apply, hζ_eq] using hzero ζ.re
  have hvan := TauCeti.eqOn_zero_of_zero_on_real_axis (isOpen_Ioo.preimage Complex.continuous_im)
    hΩconn hΩsym (x := 0) (by simp [c, hx]) hcomp_cont hcomp_holo hcomp_zero
  intro z hz; rw [mem_verticalStrip_iff, Set.mem_Ioo] at hz
  let ζ : ℂ := (z.im : ℂ) + ((x₁ - z.re : ℝ) : ℂ) * Complex.I
  have him : ζ.im = x₁ - z.re := by simp [ζ]
  have hζ_mem : ζ ∈ Ω ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨by simp only [Ω, c, mem_preimage, mem_Ioo, him]; exact ⟨by linarith, by linarith⟩,
      by rw [mem_ofPred_eq, him]; linarith [hz.2]⟩
  have hφζ : φ ζ = z := by apply Complex.ext <;> simp [φ, ζ, Complex.mul_re, Complex.mul_im]
  simpa [Function.comp_apply, hφζ] using hvan hζ_mem

/-- A function holomorphic on `verticalStrip x₀ x₁` (`x₀ < x₁`), continuous on
`verticalClosedStrip x₀ x₁`, and vanishing on `x₁ + i t` vanishes on `verticalStrip x₀ x₁`. -/
theorem eqOn_zero_verticalStrip {x₀ x₁ : ℝ} (hx : x₀ < x₁) {h : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ h (verticalStrip x₀ x₁))
    (hcont : ContinuousOn h (verticalClosedStrip x₀ x₁))
    (hzero : ∀ t : ℝ, h ((x₁ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    Set.EqOn h 0 (verticalStrip x₀ x₁) :=
  eqOn_zero_verticalStrip_of_rightEdge hx hholo (hcont.mono fun _ hz ↦ ⟨hz.1.le, hz.2⟩) hzero

/-- Closed-strip version of `eqOn_zero_verticalStrip`. -/
theorem eqOn_zero_verticalClosedStrip {x₀ x₁ : ℝ} (hx : x₀ < x₁) {h : ℂ → ℂ}
    (hholo : DifferentiableOn ℂ h (verticalStrip x₀ x₁))
    (hcont : ContinuousOn h (verticalClosedStrip x₀ x₁))
    (hzero : ∀ t : ℝ, h ((x₁ : ℂ) + (t : ℂ) * Complex.I) = 0) :
    Set.EqOn h 0 (verticalClosedStrip x₀ x₁) :=
  (eqOn_zero_verticalStrip hx hholo hcont hzero).of_subset_closure hcont continuousOn_const
    (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩) (by rw [closure_verticalStrip hx])

/-! ### Strip reflections and auxiliary holomorphic combinations -/

/-- Upward-shifted horizontal reflection `z ↦ -conj z - spiralStripWidth a + 2πi/(1+a^2)`. -/
def stripReflectPlus (a : ℝ) (z : ℂ) : ℂ :=
  -starRingEnd ℂ z - (spiralStripWidth a : ℂ) + ((2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I
theorem stripReflectPlus_def (a : ℝ) (z : ℂ) :
    stripReflectPlus a z = -starRingEnd ℂ z - (spiralStripWidth a : ℂ) +
      ((2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := rfl
@[simp] theorem stripReflectPlus_re (a : ℝ) (z : ℂ) :
    (stripReflectPlus a z).re = -z.re - spiralStripWidth a := by
  rw [stripReflectPlus_def, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.conj_re,
    Complex.ofReal_re, ofReal_mul_I_re, add_zero]
@[simp] theorem stripReflectPlus_im (a : ℝ) (z : ℂ) :
    (stripReflectPlus a z).im = z.im + 2 * Real.pi / (1 + a ^ 2) := by
  rw [stripReflectPlus_def, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.conj_im,
    neg_neg, Complex.ofReal_im, sub_zero, ofReal_mul_I_im]

/-- Continuity of `stripReflectPlus a`. -/
theorem continuous_stripReflectPlus (a : ℝ) : Continuous (stripReflectPlus a) :=
  (Complex.continuous_conj.neg.sub continuous_const).add continuous_const

/-- Downward-shifted horizontal reflection `z ↦ -conj z - spiralStripWidth a - 2πi/(1+a^2)`. -/
def stripReflectMinus (a : ℝ) (z : ℂ) : ℂ :=
  -starRingEnd ℂ z - (spiralStripWidth a : ℂ) - ((2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I
theorem stripReflectMinus_def (a : ℝ) (z : ℂ) :
    stripReflectMinus a z = -starRingEnd ℂ z - (spiralStripWidth a : ℂ) -
      ((2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := rfl
@[simp] theorem stripReflectMinus_re (a : ℝ) (z : ℂ) :
    (stripReflectMinus a z).re = -z.re - spiralStripWidth a := by
  rw [stripReflectMinus_def, Complex.sub_re, Complex.sub_re, Complex.neg_re, Complex.conj_re,
    Complex.ofReal_re, ofReal_mul_I_re, sub_zero]
@[simp] theorem stripReflectMinus_im (a : ℝ) (z : ℂ) :
    (stripReflectMinus a z).im = z.im - 2 * Real.pi / (1 + a ^ 2) := by
  rw [stripReflectMinus_def, Complex.sub_im, Complex.sub_im, Complex.neg_im, Complex.conj_im,
    neg_neg, Complex.ofReal_im, sub_zero, ofReal_mul_I_im]

/-- Continuity of `stripReflectMinus a`. -/
theorem continuous_stripReflectMinus (a : ℝ) : Continuous (stripReflectMinus a) :=
  (Complex.continuous_conj.neg.sub continuous_const).sub continuous_const

/-- `stripReflectPlus a` maps `singleStrip a` into itself. -/
theorem mapsTo_stripReflectPlus_singleStrip (a : ℝ) :
    Set.MapsTo (stripReflectPlus a) (singleStrip a) (singleStrip a) := fun z hz ↦ by
  rw [mem_singleStrip_iff] at hz ⊢; rw [stripReflectPlus_re]; exact ⟨by linarith, by linarith⟩

/-- `stripReflectMinus a` maps `singleStrip a` into itself. -/
theorem mapsTo_stripReflectMinus_singleStrip (a : ℝ) :
    Set.MapsTo (stripReflectMinus a) (singleStrip a) (singleStrip a) := fun z hz ↦ by
  rw [mem_singleStrip_iff] at hz ⊢; rw [stripReflectMinus_re]; exact ⟨by linarith, by linarith⟩

/-- `stripReflectPlus a` maps `verticalClosedStrip (-spiralStripWidth a) 0` into itself. -/
theorem mapsTo_stripReflectPlus_verticalClosedStrip (a : ℝ) :
    Set.MapsTo (stripReflectPlus a) (verticalClosedStrip (-spiralStripWidth a) 0)
      (verticalClosedStrip (-spiralStripWidth a) 0) := fun z hz ↦ by
  rw [mem_verticalClosedStrip_iff, Set.mem_Icc] at hz ⊢
  rw [stripReflectPlus_re]; constructor <;> linarith

/-- `stripReflectMinus a` maps `verticalClosedStrip (-spiralStripWidth a) 0` into itself. -/
theorem mapsTo_stripReflectMinus_verticalClosedStrip (a : ℝ) :
    Set.MapsTo (stripReflectMinus a) (verticalClosedStrip (-spiralStripWidth a) 0)
      (verticalClosedStrip (-spiralStripWidth a) 0) := fun z hz ↦ by
  rw [mem_verticalClosedStrip_iff, Set.mem_Icc] at hz ⊢
  rw [stripReflectMinus_re]; constructor <;> linarith

/-- `stripReflectPlus a` is a left inverse of `stripReflectMinus a`. -/
@[simp] theorem stripReflectPlus_stripReflectMinus (a : ℝ) (z : ℂ) :
    stripReflectPlus a (stripReflectMinus a z) = z := by apply Complex.ext <;> simp

/-- `stripReflectMinus a` is a left inverse of `stripReflectPlus a`. -/
@[simp] theorem stripReflectMinus_stripReflectPlus (a : ℝ) (z : ℂ) :
    stripReflectMinus a (stripReflectPlus a z) = z := by apply Complex.ext <;> simp

/-- Every iterate `(stripReflectMinus a)^[k]` shifts `.im` downward by `k * (2π / (1 + a^2))`. -/
theorem im_iterate_stripReflectMinus (a : ℝ) (k : ℕ) (z : ℂ) :
    ((stripReflectMinus a)^[k] z).im = z.im - (k : ℝ) * (2 * Real.pi / (1 + a ^ 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', stripReflectMinus_im, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Even iterates `(stripReflectMinus a)^[2 * m]` translate downward by `4πm / (1 + a^2)`. -/
theorem iterate_two_mul_stripReflectMinus (a : ℝ) (m : ℕ) (z : ℂ) :
    (stripReflectMinus a)^[2 * m] z =
      z - ((4 * Real.pi * (m : ℝ) / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, Function.iterate_add_apply, ih]
    change stripReflectMinus a (stripReflectMinus a _) = _
    rw [stripReflectMinus_def, stripReflectMinus_def]
    simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      starRingEnd_self_apply]; push_cast; ring

/-- Auxiliary reflected field `z ↦ w (stripReflectPlus a z)` on the conformal strip. -/
def stripAuxG (a : ℝ) (w : ℂ → ℂ) (z : ℂ) : ℂ := w (stripReflectPlus a z)
theorem stripAuxG_def (a : ℝ) (w : ℂ → ℂ) (z : ℂ) :
    stripAuxG a w z = w (stripReflectPlus a z) := rfl

/-- Auxiliary sum `z ↦ conj (w z) + w (stripReflectPlus a z)` pairing the strip boundary edges. -/
def stripAuxH (a : ℝ) (w : ℂ → ℂ) (z : ℂ) : ℂ := starRingEnd ℂ (w z) + w (stripReflectPlus a z)
theorem stripAuxH_def (a : ℝ) (w : ℂ → ℂ) (z : ℂ) :
    stripAuxH a w z = starRingEnd ℂ (w z) + w (stripReflectPlus a z) := rfl

/-- Imaginary part of `stripAuxH a w z` as the reflected difference of imaginary parts of `w`. -/
theorem im_stripAuxH (a : ℝ) (w : ℂ → ℂ) (z : ℂ) :
    (stripAuxH a w z).im = (w (stripReflectPlus a z)).im - (w z).im := by
  simp [stripAuxH_def, sub_eq_add_neg, add_comm]

/-- If `w` is antiholomorphic on `singleStrip a`, then `stripAuxG a w` is holomorphic there. -/
theorem differentiableOn_stripAuxG {a : ℝ} {w : ℂ → ℂ}
    (hanti : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleStrip a)) :
    DifferentiableOn ℂ (stripAuxG a w) (singleStrip a) := by
  let F : ℂ → ℂ := starRingEnd ℂ ∘ w
  let ψ : ℂ → ℂ := fun z ↦
    -z - (spiralStripWidth a : ℂ) - ((2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I
  have hψ : Differentiable ℂ ψ := (differentiable_id.neg.sub_const _).sub_const _
  have hconj_ψ : ∀ u : ℂ, starRingEnd ℂ (ψ u) = stripReflectPlus a u := fun u ↦ by
    simp only [ψ, stripReflectPlus_def, map_sub, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, sub_neg_eq_add]
  intro z hz
  have hF_at : DifferentiableAt ℂ F (stripReflectPlus a z) := hanti.differentiableAt
    ((isOpen_singleStrip a).mem_nhds (mapsTo_stripReflectPlus_singleStrip a hz))
  have heq : starRingEnd ℂ (stripReflectPlus a z) = ψ z := by
    rw [← hconj_ψ z, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hcc : DifferentiableAt ℂ (starRingEnd ℂ ∘ F ∘ starRingEnd ℂ) (ψ z) := by
    simpa [heq] using hF_at.conj_conj
  exact ((show ((starRingEnd ℂ ∘ F ∘ starRingEnd ℂ) ∘ ψ) = stripAuxG a w by
    ext u; simp [F, stripAuxG_def, hconj_ψ]) ▸ hcc.comp z (hψ z)).differentiableWithinAt

/-- If `w` is antiholomorphic on `singleStrip a`, then `stripAuxH a w` is holomorphic there. -/
theorem differentiableOn_stripAuxH {a : ℝ} {w : ℂ → ℂ}
    (hanti : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleStrip a)) :
    DifferentiableOn ℂ (stripAuxH a w) (singleStrip a) :=
  hanti.add (differentiableOn_stripAuxG hanti)

/-- Continuity of `stripAuxG a w` on `verticalClosedStrip (-spiralStripWidth a) 0`. -/
theorem continuousOn_stripAuxG {a : ℝ} {w : ℂ → ℂ}
    (hcont : ContinuousOn w (verticalClosedStrip (-spiralStripWidth a) 0)) :
    ContinuousOn (stripAuxG a w) (verticalClosedStrip (-spiralStripWidth a) 0) :=
  hcont.comp (continuous_stripReflectPlus a).continuousOn
    (mapsTo_stripReflectPlus_verticalClosedStrip a)

/-- Continuity of `stripAuxH a w` on `verticalClosedStrip (-spiralStripWidth a) 0`. -/
theorem continuousOn_stripAuxH {a : ℝ} {w : ℂ → ℂ}
    (hcont : ContinuousOn w (verticalClosedStrip (-spiralStripWidth a) 0)) :
    ContinuousOn (stripAuxH a w) (verticalClosedStrip (-spiralStripWidth a) 0) :=
  (Complex.continuous_conj.comp_continuousOn hcont).add (continuousOn_stripAuxG hcont)

/-- Boundary values of `stripAuxH a w` along `i ℝ` under the normal and jump conditions. -/
theorem stripAuxH_imag_axis {a μ g : ℝ} {w : ℂ → ℂ}
    (hb_re : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_im : ∀ y : ℝ,
      (w (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
        (w ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y))
    (y : ℝ) :
    stripAuxH a w ((y : ℂ) * Complex.I) =
      (((2 * μ : ℝ) : ℂ) + ((2 * a * g : ℝ) : ℂ) * Complex.I) * (Real.exp (2 * a * y) : ℂ) := by
  have hrefl : stripReflectPlus a ((y : ℂ) * Complex.I) =
      -(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [stripReflectPlus_def, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add]
    ring
  rw [stripAuxH_def, hrefl]
  have hre₂ := (hb_re (y + 2 * Real.pi / (1 + a ^ 2))).2; rw [add_sub_cancel_right] at hre₂
  apply Complex.ext
  · simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    rw [(hb_re y).1, hre₂]; ring
  · simp only [Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
    linarith [hb_im y]

/-- On `verticalClosedStrip (-spiralStripWidth a) 0` (`a > 0`), any antiholomorphic solution of
the single-strip boundary conditions satisfies `stripAuxH a w z = (2μ + 2agi) * exp(-2aiz)`. -/
theorem stripAuxH_eq_exp_on_verticalClosedStrip {a μ g : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hanti : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleStrip a))
    (hcont : ContinuousOn w (verticalClosedStrip (-spiralStripWidth a) 0))
    (hb_re : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_im : ∀ y : ℝ,
      (w (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
        (w ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y)) :
    ∀ z ∈ verticalClosedStrip (-spiralStripWidth a) 0,
      stripAuxH a w z = (((2 * μ : ℝ) : ℂ) + ((2 * a * g : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-2 * (a : ℂ) * Complex.I * z) := by
  let H₀ : ℂ → ℂ := fun z ↦ (((2 * μ : ℝ) : ℂ) + ((2 * a * g : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-2 * (a : ℂ) * Complex.I * z)
  have hH₀_diff : Differentiable ℂ H₀ :=
    ((differentiable_id.const_mul (-2 * (a : ℂ) * Complex.I)).cexp).const_mul _
  have hzero : ∀ y : ℝ, (fun z ↦ stripAuxH a w z - H₀ z) ((0 : ℝ) + (y : ℂ) * Complex.I) = 0 := by
    intro y; rw [Complex.ofReal_zero, zero_add]
    have hexp : -2 * (a : ℂ) * Complex.I * ((y : ℂ) * Complex.I) = ((2 * a * y : ℝ) : ℂ) := by
      rw [show -2 * (a : ℂ) * Complex.I * ((y : ℂ) * Complex.I) =
        -2 * (a : ℂ) * (y : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      push_cast; ring
    dsimp [H₀]; rw [stripAuxH_imag_axis hb_re hb_im y, hexp, Complex.ofReal_exp, sub_self]
  have heq := eqOn_zero_verticalClosedStrip (neg_lt_zero.mpr (spiralStripWidth_pos ha))
    ((differentiableOn_stripAuxH hanti).sub hH₀_diff.differentiableOn)
    ((continuousOn_stripAuxH hcont).sub hH₀_diff.continuous.continuousOn) hzero
  exact fun z hz ↦ sub_eq_zero.mp (heq hz)

/-- Necessity of pressure matching for any antiholomorphic solution on `singleStrip a` (`a > 0`)
continuous up to `verticalClosedStrip (-spiralStripWidth a) 0`. -/
theorem im_pressure_eq_of_singleStrip_bvp {a μ g : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hanti : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleStrip a))
    (hcont : ContinuousOn w (verticalClosedStrip (-spiralStripWidth a) 0))
    (hb_re : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_im : ∀ y : ℝ,
      (w (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
        (w ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y)) :
    2 * a * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) =
      μ * (2 * Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) -
        Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) -
        Real.exp (4 * Real.pi * a / (1 + a ^ 2))) := by
  have hmem : -(spiralStripWidth a : ℂ) ∈ verticalClosedStrip (-spiralStripWidth a) 0 := by
    rw [mem_verticalClosedStrip_iff]; simp [(spiralStripWidth_pos ha).le]
  have hval := stripAuxH_eq_exp_on_verticalClosedStrip ha hanti hcont hb_re hb_im _ hmem
  have hrefl : stripReflectPlus a (-(spiralStripWidth a : ℂ)) =
      ((2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [stripReflectPlus_def, map_neg, Complex.conj_ofReal]; ring
  have hlhs : (stripAuxH a w (-(spiralStripWidth a : ℂ))).re =
      μ * Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) +
        μ * Real.exp (4 * Real.pi * a / (1 + a ^ 2)) := by
    rw [stripAuxH_def, hrefl, Complex.add_re, Complex.conj_re]
    have h1 := (hb_re 0).2; simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub] at h1
    rw [h1, (hb_re (2 * Real.pi / (1 + a ^ 2))).1]; congr 2 <;> congr 1 <;> ring
  have hexp_arg : -2 * (a : ℂ) * Complex.I * (-(spiralStripWidth a : ℂ)) =
      ((4 * Real.pi * a ^ 2 / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [spiralStripWidth_def]; push_cast; ring
  have hrhs : ((((2 * μ : ℝ) : ℂ) + ((2 * a * g : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-2 * (a : ℂ) * Complex.I * (-(spiralStripWidth a : ℂ)))).re =
      2 * μ * Real.cos (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) -
        2 * a * g * Real.sin (4 * Real.pi * a ^ 2 / (1 + a ^ 2)) := by
    rw [hexp_arg, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]; ring
  have hre := congrArg Complex.re hval; rw [hlhs, hrhs] at hre; linarith

/-! ### Single-strip antiholomorphic uniqueness and series representation -/

/-- Telescopic sum identity for `(w z).im` along iterates of `stripReflectMinus a`. -/
theorem im_sub_iterate_stripReflectMinus (a : ℝ) (w : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (w z).im = (w ((stripReflectMinus a)^[n] z)).im +
      ∑ k ∈ Finset.range n, (stripAuxH a w ((stripReflectMinus a)^[k + 1] z)).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply' (stripReflectMinus a) n z, ih]
    have hstep : (stripAuxH a w (stripReflectMinus a ((stripReflectMinus a)^[n] z))).im =
        (w ((stripReflectMinus a)^[n] z)).im -
          (w (stripReflectMinus a ((stripReflectMinus a)^[n] z))).im := by
      rw [im_stripAuxH, stripReflectPlus_stripReflectMinus]
    change _ = _ + (_ + (stripAuxH a w (stripReflectMinus a ((stripReflectMinus a)^[n] z))).im)
    linarith [hstep]

/-- Even-iterate telescopic formula for `(w z).im` via vertical shift `4πm / (1 + a^2)`. -/
theorem im_eq_add_sum_two_mul_stripReflectMinus (a : ℝ) (w : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    (w z).im = (w (z - ((4 * Real.pi * (m : ℝ) / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im +
      ∑ k ∈ Finset.range (2 * m), (stripAuxH a w ((stripReflectMinus a)^[k + 1] z)).im := by
  rw [← iterate_two_mul_stripReflectMinus a m z]
  exact im_sub_iterate_stripReflectMinus a w (2 * m) z

/-- Convergent series representation `(w z).im = ∑_{k=0}^∞ Im(stripAuxH a w (P_-^{k+1} z))` on
`singleStrip a` under the single-strip boundary conditions and pointwise lower decay. -/
theorem hasSum_im_stripAuxH {a μ g : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hanti : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleStrip a))
    (hcont : ContinuousOn w (verticalClosedStrip (-spiralStripWidth a) 0))
    (hb_re : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_im : ∀ y : ℝ,
      (w (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
        (w ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y))
    (hdecay : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ w ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0))
    {z : ℂ} (hz : z ∈ singleStrip a) :
    HasSum (fun k : ℕ ↦ (stripAuxH a w ((stripReflectMinus a)^[k + 1] z)).im) (w z).im := by
  let f : ℕ → ℝ := fun k ↦ (stripAuxH a w ((stripReflectMinus a)^[k + 1] z)).im
  let C : ℝ := ‖(((2 * μ : ℝ) : ℂ) + ((2 * a * g : ℝ) : ℂ) * Complex.I)‖ *
    Real.exp (2 * a * z.im - 4 * Real.pi * a / (1 + a ^ 2))
  let r : ℝ := Real.exp (-4 * Real.pi * a / (1 + a ^ 2))
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, ha]) (by positivity))
  have hnorm_le : ∀ k : ℕ, ‖f k‖ ≤ C * r ^ k := fun k ↦ by
    set ζ : ℂ := (stripReflectMinus a)^[k + 1] z
    have hmem : ζ ∈ singleStrip a := (mapsTo_stripReflectMinus_singleStrip a).iterate (k + 1) hz
    have hH := stripAuxH_eq_exp_on_verticalClosedStrip ha hanti hcont hb_re hb_im ζ
      ⟨(mem_singleStrip_iff.mp hmem).1.le, (mem_singleStrip_iff.mp hmem).2.le⟩
    have him_ζ : ζ.im = z.im - ((k : ℝ) + 1) * (2 * Real.pi / (1 + a ^ 2)) := by
      simpa [ζ, Nat.cast_add, Nat.cast_one] using im_iterate_stripReflectMinus a (k + 1) z
    have hexp_eq : Real.exp ((-2 * (a : ℂ) * Complex.I * ζ).re) =
        Real.exp (2 * a * z.im - 4 * Real.pi * a / (1 + a ^ 2)) * r ^ k := by
      rw [show (-2 * (a : ℂ) * Complex.I * ζ).re = 2 * a * ζ.im by simp [Complex.mul_re],
        ← Real.exp_nat_mul, ← Real.exp_add, him_ζ]; congr 1; ring
    calc ‖f k‖ = |(stripAuxH a w ζ).im| := Real.norm_eq_abs _
      _ ≤ ‖stripAuxH a w ζ‖ := Complex.abs_im_le_norm _
      _ = C * r ^ k := by rw [hH, norm_mul, Complex.norm_exp, hexp_eq, ← mul_assoc]
  have hsum : Summable f := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr₁).mul_left C)).of_norm
  have hlim_even_sum := hsum.hasSum.tendsto_sum_nat.comp
    ((tendsto_natCast_atTop_iff (R := ℕ)).mp (tendsto_id.const_mul_atTop' (by decide : 0 < 2)))
  rw [mem_singleStrip_iff] at hz
  have hy_atBot :
      Tendsto (fun m : ℕ ↦ z.im - 4 * Real.pi * (m : ℝ) / (1 + a ^ 2)) atTop atBot := by
    have hmul : Tendsto (fun m : ℕ ↦ (4 * Real.pi / (1 + a ^ 2)) * (m : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact ((tendsto_const_nhds (x := z.im)).add_atBot
      (tendsto_neg_atTop_atBot.comp hmul)).congr fun _ ↦ by dsimp; ring
  have hrem_zero : Tendsto
      (fun m : ℕ ↦ (w (z - ((4 * Real.pi * (m : ℝ) / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im)
      atTop (𝓝 0) :=
    ((Complex.continuous_im.tendsto 0).comp ((hdecay z.re hz.1 hz.2).comp hy_atBot)).congr
      fun _ ↦ by dsimp; congr 2; (conv_rhs => rw [← Complex.re_add_im z]); push_cast; ring
  have hlim_tele : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 * m), f k) atTop (𝓝 (w z).im) := by
    have hsub := (tendsto_const_nhds (x := (w z).im)).sub hrem_zero; rw [sub_zero] at hsub
    exact hsub.congr fun m ↦ by linarith [im_eq_add_sum_two_mul_stripReflectMinus a w m z]
  exact (tendsto_nhds_unique hlim_even_sum hlim_tele) ▸ hsum.hasSum

private lemma dir_deriv_im_eq_zero {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (him : ∀ u ∈ U, (F u).im = 0) {z : ℂ} (hz : z ∈ U) (v : ℂ) :
    (v * deriv F z).im = 0 := by
  have hd : HasDerivAt F (deriv F z) z := (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hγ : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
  have hslope := (Complex.continuous_im.tendsto (v • deriv F z)).comp
    (hasDerivAt_iff_tendsto_slope_zero.mp (hd.scomp_of_eq 0 hγ (by simp)))
  have hev : (Complex.im ∘ fun t : ℝ ↦ t⁻¹ • ((F ∘ fun s : ℝ ↦ z + (s : ℂ) * v) (0 + t) -
      (F ∘ fun s : ℝ ↦ z + (s : ℂ) * v) 0)) =ᶠ[𝓝[≠] 0] fun _ ↦ (0 : ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ z + (t : ℂ) * v) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    filter_upwards [nhdsWithin_le_nhds
      (hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hz))] with t ht
    simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.real_smul, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      him _ ht, him z hz, sub_self, mul_zero, zero_mul]
  simpa [smul_eq_mul] using tendsto_nhds_unique hslope (tendsto_const_nhds.congr' hev.symm)

private lemma deriv_eq_zero_of_im_eq_zero {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (him : ∀ u ∈ U, (F u).im = 0) {z : ℂ} (hz : z ∈ U) :
    deriv F z = 0 :=
  Complex.ext (by simpa [Complex.mul_im] using dir_deriv_im_eq_zero hU hF him hz Complex.I)
    (by simpa using dir_deriv_im_eq_zero hU hF him hz 1)

/-- Uniqueness of antiholomorphic velocity fields on `singleStrip a` (`a > 0`) under the
single-strip normal boundary condition, tangential jump condition, and pointwise lower decay. -/
theorem singleStrip_antiholomorphic_unique {a μ g : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ → ℂ}
    (hanti₁ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₁) (singleStrip a))
    (hanti₂ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₂) (singleStrip a))
    (hcont₁ : ContinuousOn w₁ (verticalClosedStrip (-spiralStripWidth a) 0))
    (hcont₂ : ContinuousOn w₂ (verticalClosedStrip (-spiralStripWidth a) 0))
    (hb_re₁ : ∀ y : ℝ, (w₁ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w₁ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_re₂ : ∀ y : ℝ, (w₂ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w₂ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_im₁ : ∀ y : ℝ, (w₁ (-(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (w₁ ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y))
    (hb_im₂ : ∀ y : ℝ, (w₂ (-(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (w₂ ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y))
    (hdecay₁ : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ w₁ ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0))
    (hdecay₂ : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ w₂ ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0)) :
    Set.EqOn w₁ w₂ (singleStrip a) := by
  have hH_eq : ∀ ζ ∈ verticalClosedStrip (-spiralStripWidth a) 0,
      stripAuxH a w₁ ζ = stripAuxH a w₂ ζ := fun ζ hζ ↦ by
    rw [stripAuxH_eq_exp_on_verticalClosedStrip ha hanti₁ hcont₁ hb_re₁ hb_im₁ ζ hζ,
      stripAuxH_eq_exp_on_verticalClosedStrip ha hanti₂ hcont₂ hb_re₂ hb_im₂ ζ hζ]
  have him_eq : ∀ z ∈ singleStrip a, (w₁ z).im = (w₂ z).im := fun z hz ↦ by
    have hs₁ := hasSum_im_stripAuxH ha hanti₁ hcont₁ hb_re₁ hb_im₁ hdecay₁ hz
    have hs₂ := hasSum_im_stripAuxH ha hanti₂ hcont₂ hb_re₂ hb_im₂ hdecay₂ hz
    have hfun : (fun k : ℕ ↦ (stripAuxH a w₁ ((stripReflectMinus a)^[k + 1] z)).im) =
        fun k : ℕ ↦ (stripAuxH a w₂ ((stripReflectMinus a)^[k + 1] z)).im := by
      ext k; have hmem := (mapsTo_stripReflectMinus_singleStrip a).iterate (k + 1) hz
      rw [hH_eq _ ⟨(mem_singleStrip_iff.mp hmem).1.le, (mem_singleStrip_iff.mp hmem).2.le⟩]
    exact (hfun ▸ hs₁).unique hs₂
  let F : ℂ → ℂ := fun z ↦ starRingEnd ℂ (w₁ z - w₂ z)
  have hF_holo : DifferentiableOn ℂ F (singleStrip a) :=
    (show F = (starRingEnd ℂ ∘ w₁) - (starRingEnd ℂ ∘ w₂) by ext z; simp [F]) ▸ hanti₁.sub hanti₂
  have hF_deriv : Set.EqOn (deriv F) 0 (singleStrip a) := fun z hz ↦
    deriv_eq_zero_of_im_eq_zero (isOpen_singleStrip a) hF_holo
      (fun u hu ↦ by simp [F, him_eq u hu]) hz
  intro z hz; have hz_mem := mem_singleStrip_iff.mp hz
  have hconst : ∀ y : ℝ, F ((z.re : ℂ) + (y : ℂ) * Complex.I) = F z := fun y ↦
    (isOpen_singleStrip a).is_const_of_deriv_eq_zero (convex_singleStrip a).isPreconnected
      hF_holo hF_deriv (by rw [mem_singleStrip_iff]; simpa using hz_mem) hz
  have hsub_lim : Tendsto (fun y : ℝ ↦ w₁ ((z.re : ℂ) + (y : ℂ) * Complex.I) -
      w₂ ((z.re : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0) := by
    simpa only [sub_self] using (hdecay₁ z.re hz_mem.1 hz_mem.2).sub
      (hdecay₂ z.re hz_mem.1 hz_mem.2)
  have hlim_zero : Tendsto (fun y : ℝ ↦ F ((z.re : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0) := by
    rw [← map_zero (starRingEnd ℂ)]
    exact ((Complex.continuous_conj.tendsto 0).comp hsub_lim).congr fun _ ↦ rfl
  have hFz : F z = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun y ↦ (hconst y).symm) hlim_zero
  exact sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp hFz)

/-- Closed-strip version of `singleStrip_antiholomorphic_unique`. -/
theorem singleStrip_antiholomorphic_unique_closed {a μ g : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ → ℂ}
    (hanti₁ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₁) (singleStrip a))
    (hanti₂ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₂) (singleStrip a))
    (hcont₁ : ContinuousOn w₁ (verticalClosedStrip (-spiralStripWidth a) 0))
    (hcont₂ : ContinuousOn w₂ (verticalClosedStrip (-spiralStripWidth a) 0))
    (hb_re₁ : ∀ y : ℝ, (w₁ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w₁ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_re₂ : ∀ y : ℝ, (w₂ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (w₂ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_im₁ : ∀ y : ℝ, (w₁ (-(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (w₁ ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y))
    (hb_im₂ : ∀ y : ℝ, (w₂ (-(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (w₂ ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y))
    (hdecay₁ : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ w₁ ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0))
    (hdecay₂ : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ w₂ ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0)) :
    Set.EqOn w₁ w₂ (verticalClosedStrip (-spiralStripWidth a) 0) :=
  (singleStrip_antiholomorphic_unique ha hanti₁ hanti₂ hcont₁ hcont₂ hb_re₁ hb_re₂ hb_im₁
    hb_im₂ hdecay₁ hdecay₂).of_subset_closure hcont₁ hcont₂
    (fun _ hz ↦ ⟨(mem_singleStrip_iff.mp hz).1.le, (mem_singleStrip_iff.mp hz).2.le⟩)
    (by rw [closure_singleStrip ha])

/-- Homogeneous single-strip uniqueness: an antiholomorphic field on `singleStrip a` (`a > 0`)
with zero boundary real parts, periodic boundary imaginary part, and pointwise lower decay
vanishes on `singleStrip a`. -/
theorem singleStrip_antiholomorphic_eq_zero {a : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hanti : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleStrip a))
    (hcont : ContinuousOn w (verticalClosedStrip (-spiralStripWidth a) 0))
    (hb_re : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).re = 0 ∧
      (w (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re = 0)
    (hb_im : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).im =
      (w (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im)
    (hdecay : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ w ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0)) :
    Set.EqOn w 0 (singleStrip a) :=
  singleStrip_antiholomorphic_unique (μ := 0) (g := 0) ha hanti (by simp [Function.comp_def])
    hcont continuousOn_const (fun y ↦ by simpa using hb_re y) (fun _ ↦ by simp)
    (fun y ↦ by rw [← hb_im y, sub_self]; simp) (fun _ ↦ by simp)
    hdecay (fun _ _ _ ↦ tendsto_const_nhds)

/-- Closed-strip version of `singleStrip_antiholomorphic_eq_zero`. -/
theorem singleStrip_antiholomorphic_eq_zero_closed {a : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hanti : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleStrip a))
    (hcont : ContinuousOn w (verticalClosedStrip (-spiralStripWidth a) 0))
    (hb_re : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).re = 0 ∧
      (w (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re = 0)
    (hb_im : ∀ y : ℝ, (w ((y : ℂ) * Complex.I)).im =
      (w (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im)
    (hdecay : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ w ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0)) :
    Set.EqOn w 0 (verticalClosedStrip (-spiralStripWidth a) 0) :=
  (singleStrip_antiholomorphic_eq_zero ha hanti hcont hb_re hb_im hdecay).of_subset_closure
    hcont continuousOn_const
    (fun _ hz ↦ ⟨(mem_singleStrip_iff.mp hz).1.le, (mem_singleStrip_iff.mp hz).2.le⟩)
    (by rw [closure_singleStrip ha])

/-! ### Remark 4.2: Widder harmonic-strip critical growth exponent and counterexample -/

/-- Critical Widder harmonic-strip growth exponent `π / W = (a + a⁻¹) / 2` on the conformal strip
`singleStrip a` of width `W = 2πa / (1 + a^2)`. -/
theorem pi_div_spiralStripWidth {a : ℝ} (ha : 0 < a) :
    Real.pi / spiralStripWidth a = (a + a⁻¹) / 2 := by
  rw [spiralStripWidth_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [ha.ne', hpi]; ring

/-- **Remark 4.2 (repaired threshold)**: on a strip of width `W = 2πa / (1 + a^2)`, the boundary
growth rate `2 * a` is strictly below Widder's critical harmonic uniqueness exponent
`π / W = (a + a⁻¹) / 2` if and only if `a < 1 / √3` (not `a ≤ 1`). -/
theorem widder_sharp_growth_exponent_lt_iff {a : ℝ} (ha : 0 < a) :
    2 * a < Real.pi / spiralStripWidth a ↔ a < 1 / Real.sqrt 3 := by
  rw [pi_div_spiralStripWidth ha]
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hmul : (a + a⁻¹) / 2 * a = (a ^ 2 + 1) / 2 := by
    field_simp [ha.ne']
  constructor
  · intro h
    have hlt_sq : a ^ 2 < (1 / Real.sqrt 3) ^ 2 := by
      rw [hsq]
      nlinarith [mul_lt_mul_of_pos_right h ha]
    exact lt_of_not_ge fun hge ↦ not_lt.mpr (pow_le_pow_left₀ (by positivity) hge 2) hlt_sq
  · intro h
    have hlt_sq : a ^ 2 < 1 / 3 := by
      rw [← hsq]; exact pow_lt_pow_left₀ h ha.le two_ne_zero
    have hprod : (2 * a) * a < (a + a⁻¹) / 2 * a := by rw [hmul]; linarith
    exact lt_of_mul_lt_mul_right hprod ha.le

/-- Harmonic counterexample `u(x + i y) = sin((1 + a²) x / (2a)) * exp((1 + a²) y / (2a))`
vanishing on both vertical boundaries of `singleStrip a`. -/
def widderCounterexample (a : ℝ) (z : ℂ) : ℝ :=
  Real.sin ((1 + a ^ 2) / (2 * a) * z.re) * Real.exp ((1 + a ^ 2) / (2 * a) * z.im)

/-- **Erratum counterexample (Section 4, Remark 4.2)**: for every `a > 0`, `widderCounterexample a`
is harmonic on `ℂ` (hence on `singleStrip a`), continuous up to `verticalClosedStrip`, vanishes
identically on both strip edges `x = 0` and `x = -spiralStripWidth a`, is nonzero at the midpoint
`-spiralStripWidth a / 2 ∈ singleStrip a`, and obeys the sharp bound
`|u z| ≤ exp(((a + a⁻¹) / 2) * |z.im|)` — hence `|u z| / exp((a + a⁻¹) * |z.im|) ≤ exp(-((a + a⁻¹)
/ 2) * |z.im|)`, refuting uniqueness in the class `O(exp((a + a⁻¹) |y|))` claimed in Remark 4.2. -/
theorem widder_remark4_2_counterexample {a : ℝ} (ha : 0 < a) :
    let u := widderCounterexample a
    let z₀ : ℂ := -((spiralStripWidth a / 2 : ℝ) : ℂ)
    InnerProductSpace.HarmonicOnNhd u Set.univ ∧
      Continuous u ∧
      (∀ y : ℝ, u ((y : ℂ) * Complex.I) = 0) ∧
      (∀ y : ℝ, u (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I) = 0) ∧
      z₀ ∈ singleStrip a ∧
      u z₀ = -1 ∧
      (∀ z : ℂ, |u z| ≤ Real.exp ((a + a⁻¹) / 2 * |z.im|)) ∧
      (∀ z : ℂ, |u z| / Real.exp ((a + a⁻¹) * |z.im|) ≤
        Real.exp (-((a + a⁻¹) / 2) * |z.im|)) := by
  intro u z₀
  set κ : ℝ := (1 + a ^ 2) / (2 * a)
  have hκ_eq : κ = (a + a⁻¹) / 2 := by dsimp [κ]; field_simp [ha.ne']; ring
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let f : ℂ → ℂ := fun z ↦ Complex.I * Complex.exp (-Complex.I * (κ : ℂ) * z)
  have hf_diff : Differentiable ℂ f :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).const_mul _
  have hf_re : (fun z : ℂ ↦ (f z).re) = u := by
    funext z
    have harg : -Complex.I * (κ : ℂ) * z =
        ((κ * z.im : ℝ) : ℂ) + ((-(κ * z.re) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im] <;> ring
    dsimp [f, u, widderCounterexample]
    rw [harg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
      Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hharm : InnerProductSpace.HarmonicOnNhd u Set.univ := fun z _ ↦ by
    rw [← hf_re]; exact (hf_diff.analyticAt z).harmonicAt_re
  have hcont : Continuous u := by
    rw [← hf_re]; exact Complex.continuous_re.comp hf_diff.continuous
  have hedgeR : ∀ y : ℝ, u ((y : ℂ) * Complex.I) = 0 := fun y ↦ by
    dsimp [u, widderCounterexample]; simp
  have hedgeL : ∀ y : ℝ, u (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I) = 0 := fun y ↦ by
    dsimp [u, widderCounterexample]
    simp only [ofReal_mul_I_re, add_zero]
    rw [spiralStripWidth_def, show (1 + a ^ 2) / (2 * a) * -(2 * Real.pi * a / (1 + a ^ 2)) =
      -Real.pi by field_simp [ha.ne'], Real.sin_neg, Real.sin_pi, neg_zero, zero_mul]
  have hz₀_mem : z₀ ∈ singleStrip a := by
    rw [mem_singleStrip_iff]; simpa [z₀] using spiralStripWidth_pos ha
  have hz₀_val : u z₀ = -1 := by
    dsimp [u, widderCounterexample, z₀]
    rw [neg_zero, mul_zero, Real.exp_zero, mul_one, spiralStripWidth_def,
      show (1 + a ^ 2) / (2 * a) * -(2 * Real.pi * a / (1 + a ^ 2) / 2) = -(Real.pi / 2) by
        field_simp [ha.ne'], Real.sin_neg, Real.sin_pi_div_two]
  have hbound : ∀ z : ℂ, |u z| ≤ Real.exp ((a + a⁻¹) / 2 * |z.im|) := fun z ↦ by
    dsimp [u, widderCounterexample]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← hκ_eq]
    calc |Real.sin (κ * z.re)| * Real.exp (κ * z.im)
        ≤ 1 * Real.exp (κ * |z.im|) :=
          mul_le_mul (Real.abs_sin_le_one _)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hκ_pos.le))
            (Real.exp_pos _).le zero_le_one
      _ = Real.exp (κ * |z.im|) := one_mul _
  have hratio : ∀ z : ℂ, |u z| / Real.exp ((a + a⁻¹) * |z.im|) ≤
      Real.exp (-((a + a⁻¹) / 2) * |z.im|) := fun z ↦ by
    calc |u z| / Real.exp ((a + a⁻¹) * |z.im|)
        ≤ Real.exp ((a + a⁻¹) / 2 * |z.im|) / Real.exp ((a + a⁻¹) * |z.im|) :=
          div_le_div_of_nonneg_right (hbound z) (Real.exp_pos _).le
      _ = Real.exp (-((a + a⁻¹) / 2) * |z.im|) := by
          rw [← Real.exp_sub]; congr 1; ring
  exact ⟨hharm, hcont, hedgeR, hedgeL, hz₀_mem, hz₀_val, hbound, hratio⟩

/-! ### Slit-strip uniqueness for a family of concentric spirals -/

/-- Closure of `multiSubStrip a θ m` as a closed vertical sub-strip. -/
theorem closure_multiSubStrip {a : ℝ} (ha : 0 < a) {M : ℕ} {θ : Fin M → ℝ}
    (hmono : StrictMono θ) (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) (m : Fin M) :
    closure (multiSubStrip a θ m) =
      verticalClosedStrip (stripAxisBound a θ (m.val + 1)) (stripAxisBound a θ m.val) :=
  closure_verticalStrip
    (stripAxisBound_lt_of_lt ha hmono hθ_lt (Nat.lt_succ_self m.val) m.isLt)

/-- Under `0 = θ 0 < θ 1 < ... < θ (M - 1) < 2π`, the closures of `multiSubStrip a θ m` cover
`verticalClosedStrip (-spiralStripWidth a) 0`. -/
theorem iUnion_closure_multiSubStrip {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) :
    (⋃ m : Fin M, closure (multiSubStrip a θ m)) =
      verticalClosedStrip (-spiralStripWidth a) 0 := by
  refine Subset.antisymm (iUnion_subset fun m ↦ closure_minimal (fun z hz ↦ by
      have hm := mem_multiStrip_iff.mp
        ((multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt) ▸ mem_iUnion.mpr ⟨m, hz⟩)
      exact ⟨(mem_singleStrip_iff.mp hm.1).1.le, (mem_singleStrip_iff.mp hm.1).2.le⟩)
    (isClosed_verticalClosedStrip _ _))
    (closure_singleStrip ha ▸ closure_minimal (fun z hz ↦ ?_)
      (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure))
  by_cases hnot : ∀ m : Fin M, 0 < m.val → z ∉ stripLine a (θ m)
  · rcases mem_iUnion.mp ((multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt) ▸
        mem_multiStrip_iff.mpr ⟨hz, hnot⟩) with ⟨m, hzm⟩
    exact mem_iUnion.mpr ⟨m, subset_closure hzm⟩
  · push Not at hnot; rcases hnot with ⟨m, _, hline⟩; refine mem_iUnion.mpr ⟨m, ?_⟩
    rw [closure_multiSubStrip ha hmono hθ_lt m, mem_verticalClosedStrip_iff]
    have hlt := stripAxisBound_lt_of_lt ha hmono hθ_lt (Nat.lt_succ_self m.val) m.isLt
    rw [stripAxisBound_of_lt a θ m.isLt, ← mem_stripLine_iff.mp hline] at hlt ⊢
    exact ⟨hlt.le, le_rfl⟩

private lemma differentiableOn_of_continuousOn_diff_verticalLines {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → ℂ} (hcont : ContinuousOn F Ω) (s : Finset ℝ)
    (hdiff : DifferentiableOn ℂ F (Ω \ ⋃ c ∈ s, {z : ℂ | z.re = c})) :
    DifferentiableOn ℂ F Ω := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using hdiff
  | cons c t hct ih =>
    have hT : IsClosed (⋃ x ∈ t, {z : ℂ | z.re = x}) :=
      t.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_eq Complex.continuous_re continuous_const
    refine ih (TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_re_eq (c := c)
      (hΩ.sdiff hT) (hcont.mono sdiff_subset) (hdiff.mono fun _ hz ↦ ⟨hz.1.1, fun hmem ↦ ?_⟩))
    rcases mem_iUnion₂.mp hmem with ⟨x, hx, hzx⟩
    exact (Finset.mem_cons.mp hx).elim (fun hxc ↦ hz.2 (hxc ▸ hzx)) fun hxt ↦
      hz.1.2 (mem_iUnion₂.mpr ⟨x, hxt, hzx⟩)

/-- Uniqueness of antiholomorphic velocity fields on the slit strip `multiStrip a θ` (`a > 0`,
`M > 0`, `0 = θ 0 < θ 1 < ... < θ (M - 1) < 2π`) admitting sub-strip continuous boundary
extensions satisfying the interior jump conditions along `stripLine a (θ m)`, the outer strip
boundary conditions on `ℓ_0` and `ℓ_M`, and uniform decay on `multiStrip a θ` as `z.im → -∞`. -/
theorem multiStrip_antiholomorphic_unique {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) (μ : ℝ) (g : Fin M → ℝ)
    {w₁ w₂ : ℂ → ℂ} {W₁ W₂ : Fin M → ℂ → ℂ}
    (hanti₁ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₁) (multiStrip a θ))
    (hanti₂ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₂) (multiStrip a θ))
    (hcont₁ : ∀ m : Fin M, ContinuousOn (W₁ m) (closure (multiSubStrip a θ m)))
    (hcont₂ : ∀ m : Fin M, ContinuousOn (W₂ m) (closure (multiSubStrip a θ m)))
    (heq₁ : ∀ m : Fin M, Set.EqOn (W₁ m) w₁ (multiSubStrip a θ m))
    (heq₂ : ∀ m : Fin M, Set.EqOn (W₂ m) w₂ (multiSubStrip a θ m))
    (hb_int_re₁ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₁ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).re =
        μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))) ∧
      (W₁ m z).re = μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_int_re₂ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₂ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).re =
        μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))) ∧
      (W₂ m z).re = μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_int_im₁ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₁ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).im - (W₁ m z).im =
        2 * a * g m * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_int_im₂ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₂ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).im - (W₂ m z).im =
        2 * a * g m * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_ext_re₁ : ∀ y : ℝ, (W₁ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (W₁ ⟨M - 1, Nat.pred_lt hM.ne'⟩ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_ext_re₂ : ∀ y : ℝ, (W₂ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (W₂ ⟨M - 1, Nat.pred_lt hM.ne'⟩ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_ext_im₁ : ∀ y : ℝ, (W₁ ⟨M - 1, Nat.pred_lt hM.ne'⟩
        (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (W₁ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im = 2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y))
    (hb_ext_im₂ : ∀ y : ℝ, (W₂ ⟨M - 1, Nat.pred_lt hM.ne'⟩
        (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (W₂ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im = 2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y))
    (hdecay₁ : ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ multiStrip a θ, z.im ≤ Y → ‖w₁ z‖ < ε)
    (hdecay₂ : ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ multiStrip a θ, z.im ≤ Y → ‖w₂ z‖ < ε) :
    Set.EqOn w₁ w₂ (multiStrip a θ) := by
  classical
  let Δ : Fin M → ℂ → ℂ := fun m z ↦ W₁ m z - W₂ m z
  have hcompat_lt : ∀ (m₁ m₂ : Fin M), m₁.val < m₂.val → ∀ {z : ℂ},
      z ∈ closure (multiSubStrip a θ m₁) → z ∈ closure (multiSubStrip a θ m₂) → Δ m₁ z = Δ m₂ z :=
    fun m₁ m₂ hlt z hz₁ hz₂ ↦ by
      rw [closure_multiSubStrip ha hmono hθ_lt m₁, mem_verticalClosedStrip_iff] at hz₁
      rw [closure_multiSubStrip ha hmono hθ_lt m₂, mem_verticalClosedStrip_iff] at hz₂
      rcases eq_or_lt_of_le (show m₁.val + 1 ≤ m₂.val from hlt) with heq | hlt'
      · have hm₂_pos : 0 < m₂.val := by omega
        have hz_line : z ∈ stripLine a (θ m₂) := by
          rw [mem_stripLine_iff, ← stripAxisBound_of_lt a θ m₂.isLt]; rw [heq] at hz₁
          linarith [hz₁.1, hz₂.2]
        have hr₁ := hb_int_re₁ m₂ hm₂_pos hz_line; have hr₂ := hb_int_re₂ m₂ hm₂_pos hz_line
        have hi₁ := hb_int_im₁ m₂ hm₂_pos hz_line; have hi₂ := hb_int_im₂ m₂ hm₂_pos hz_line
        rw [show m₁ = ⟨m₂.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m₂.isLt⟩ from
          Fin.ext (by dsimp; omega)]
        apply Complex.ext <;> simp only [Δ, Complex.sub_re, Complex.sub_im]
        · linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
        · linarith [hi₁, hi₂]
      · linarith [hz₁.1, hz₂.2, stripAxisBound_lt_of_lt ha hmono hθ_lt hlt' m₂.isLt.le]
  have hcompat : ∀ (m₁ m₂ : Fin M) {z : ℂ}, z ∈ closure (multiSubStrip a θ m₁) →
      z ∈ closure (multiSubStrip a θ m₂) → Δ m₁ z = Δ m₂ z := fun m₁ m₂ z hz₁ hz₂ ↦ by
    rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
    · exact hcompat_lt m₁ m₂ hlt hz₁ hz₂
    · rw [Fin.ext heq]
    · exact (hcompat_lt m₂ m₁ hgt hz₂ hz₁).symm
  let δ : ℂ → ℂ := fun z ↦
    if h : ∃ m : Fin M, z ∈ closure (multiSubStrip a θ m) then Δ h.choose z else 0
  have hδ_eq : ∀ (m : Fin M) {z : ℂ}, z ∈ closure (multiSubStrip a θ m) → δ z = Δ m z := by
    intro m z hz; dsimp only [δ]; split_ifs with hex
    · exact hcompat hex.choose m hex.choose_spec hz
    · exact False.elim (hex ⟨m, hz⟩)
  have hδ_multi : ∀ {z : ℂ}, z ∈ multiStrip a θ → δ z = w₁ z - w₂ z := fun {z} hz ↦ by
    rcases mem_iUnion.mp ((multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt) ▸ hz)
      with ⟨m, hm⟩
    rw [hδ_eq m (subset_closure hm)]; simp [Δ, heq₁ m hm, heq₂ m hm]
  have hδ_cont : ContinuousOn δ (verticalClosedStrip (-spiralStripWidth a) 0) :=
    iUnion_closure_multiSubStrip ha hM hθ₀ hmono hθ_lt ▸
      (locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_closure) fun m ↦
        ((hcont₁ m).sub (hcont₂ m)).congr fun _ hz ↦ hδ_eq m hz
  have hδ_anti : DifferentiableOn ℂ (starRingEnd ℂ ∘ δ) (singleStrip a) := by
    let s : Finset ℝ := (Finset.univ.filter fun m : Fin M ↦ 0 < m.val).image
      fun m ↦ -(a * θ m / (1 + a ^ 2))
    refine differentiableOn_of_continuousOn_diff_verticalLines (isOpen_singleStrip a)
      (Complex.continuous_conj.comp_continuousOn (hδ_cont.mono fun _ hz ↦
        ⟨(mem_singleStrip_iff.mp hz).1.le, (mem_singleStrip_iff.mp hz).2.le⟩)) s ?_
    refine ((hanti₁.sub hanti₂).congr fun z hz ↦ by simp [Function.comp_apply, hδ_multi hz]).mono
      fun z hz ↦ mem_multiStrip_iff.mpr ⟨hz.1, fun m hm hline ↦ hz.2 ?_⟩
    exact mem_biUnion
      (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩, rfl⟩) hline
  have hm0_right (y : ℝ) : (y : ℂ) * Complex.I ∈ closure (multiSubStrip a θ ⟨0, hM⟩) := by
    rw [closure_multiSubStrip ha hmono hθ_lt ⟨0, hM⟩, mem_verticalClosedStrip_iff]
    have hlt0 := stripAxisBound_lt_of_lt ha hmono hθ_lt Nat.zero_lt_one hM
    rw [stripAxisBound_of_lt a θ hM, hθ₀] at hlt0 ⊢
    simp only [mul_zero, zero_div, neg_zero] at hlt0 ⊢; simpa using hlt0.le
  let mLast : Fin M := ⟨M - 1, Nat.pred_lt hM.ne'⟩
  have hmLast_left (y : ℝ) :
      -(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I ∈ closure (multiSubStrip a θ mLast) := by
    rw [closure_multiSubStrip ha hmono hθ_lt mLast, mem_verticalClosedStrip_iff]
    have hltL := stripAxisBound_lt_of_lt ha hmono hθ_lt (Nat.pred_lt hM.ne') le_rfl
    rw [stripAxisBound_of_le a θ le_rfl] at hltL
    rw [show mLast.val + 1 = M from Nat.sub_add_cancel hM, stripAxisBound_of_le a θ le_rfl]
    exact ⟨by simp, by simpa [mLast] using hltL.le⟩
  have hδ_re (y : ℝ) : (δ ((y : ℂ) * Complex.I)).re = 0 ∧
      (δ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re = 0 := by
    rw [hδ_eq ⟨0, hM⟩ (hm0_right y), hδ_eq mLast (hmLast_left y)]
    simp [Δ, mLast, (hb_ext_re₁ y).1, (hb_ext_re₂ y).1, (hb_ext_re₁ y).2, (hb_ext_re₂ y).2]
  have hδ_im (y : ℝ) : (δ ((y : ℂ) * Complex.I)).im = (δ (-(spiralStripWidth a : ℂ) +
      ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im := by
    rw [hδ_eq ⟨0, hM⟩ (hm0_right y), hδ_eq mLast (hmLast_left (y + 2 * Real.pi / (1 + a ^ 2)))]
    simp only [Δ, mLast, Complex.sub_im]; linarith [hb_ext_im₁ y, hb_ext_im₂ y]
  have h_dense : verticalClosedStrip (-spiralStripWidth a) 0 ⊆ closure (multiStrip a θ) :=
    iUnion_closure_multiSubStrip ha hM hθ₀ hmono hθ_lt ▸ iUnion_subset fun m ↦ closure_mono
      ((multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt).symm ▸ subset_iUnion _ m)
  have hδ_decay : ∀ x : ℝ, -spiralStripWidth a < x → x < 0 →
      Tendsto (fun y : ℝ ↦ δ ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0) := by
    intro x hx1 hx2; rw [Metric.tendsto_nhds]; intro ε hε
    rcases hdecay₁ (ε / 4) (by linarith) with ⟨Y₁, hY₁⟩
    rcases hdecay₂ (ε / 4) (by linarith) with ⟨Y₂, hY₂⟩
    let Y : ℝ := min Y₁ Y₂
    let S : Set ℂ := multiStrip a θ ∩ {z : ℂ | z.im < Y}
    have hS_sub : S ⊆ verticalClosedStrip (-spiralStripWidth a) 0 := fun z hz ↦
      ⟨(mem_singleStrip_iff.mp (mem_multiStrip_iff.mp hz.1).1).1.le,
        (mem_singleStrip_iff.mp (mem_multiStrip_iff.mp hz.1).1).2.le⟩
    have hS_norm : ∀ z ∈ S, ‖δ z‖ ≤ ε / 2 := fun z hz ↦ by
      rw [hδ_multi hz.1]
      linarith [norm_sub_le (w₁ z) (w₂ z), hY₁ z hz.1 (le_trans hz.2.le (min_le_left _ _)),
        hY₂ z hz.1 (le_trans hz.2.le (min_le_right _ _))]
    rw [Filter.eventually_atBot]; refine ⟨Y - 1, fun y hy ↦ ?_⟩
    let z₀ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz₀_cl : z₀ ∈ verticalClosedStrip (-spiralStripWidth a) 0 := by
      rw [mem_verticalClosedStrip_iff]; simpa [z₀] using And.intro hx1.le hx2.le
    have hz₀_S : z₀ ∈ closure S := mem_closure_iff.mpr fun U hU hzU ↦
      let ⟨ζ, ⟨hζU, hζY⟩, hζM⟩ := mem_closure_iff.mp (h_dense hz₀_cl) _
        (hU.inter (isOpen_lt Complex.continuous_im continuous_const))
        ⟨hzU, by simp [z₀]; linarith⟩
      ⟨ζ, hζU, hζM, hζY⟩
    have hne : (𝓝[S] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₀_S
    have hle : ‖δ z₀‖ ≤ ε / 2 := le_of_tendsto ((continuous_norm.tendsto _).comp
      ((hδ_cont z₀ hz₀_cl).tendsto.mono_left (nhdsWithin_mono z₀ hS_sub)))
      (eventually_nhdsWithin_of_forall hS_norm)
    rw [dist_zero_right]; linarith
  have hδ_zero := singleStrip_antiholomorphic_eq_zero ha hδ_anti hδ_cont hδ_re hδ_im hδ_decay
  exact fun z hz ↦ sub_eq_zero.mp (hδ_multi hz ▸ hδ_zero (mem_multiStrip_iff.mp hz).1)

/-- Closure-trace companion to `multiStrip_antiholomorphic_unique`: the sub-strip continuous
extensions `W₁ m` and `W₂ m` coincide on `closure (multiSubStrip a θ m)` for every `m : Fin M`. -/
theorem multiStrip_antiholomorphic_unique_closure {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) (μ : ℝ) (g : Fin M → ℝ)
    {w₁ w₂ : ℂ → ℂ} {W₁ W₂ : Fin M → ℂ → ℂ}
    (hanti₁ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₁) (multiStrip a θ))
    (hanti₂ : DifferentiableOn ℂ (starRingEnd ℂ ∘ w₂) (multiStrip a θ))
    (hcont₁ : ∀ m : Fin M, ContinuousOn (W₁ m) (closure (multiSubStrip a θ m)))
    (hcont₂ : ∀ m : Fin M, ContinuousOn (W₂ m) (closure (multiSubStrip a θ m)))
    (heq₁ : ∀ m : Fin M, Set.EqOn (W₁ m) w₁ (multiSubStrip a θ m))
    (heq₂ : ∀ m : Fin M, Set.EqOn (W₂ m) w₂ (multiSubStrip a θ m))
    (hb_int_re₁ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₁ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).re =
        μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))) ∧
      (W₁ m z).re = μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_int_re₂ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₂ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).re =
        μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))) ∧
      (W₂ m z).re = μ * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_int_im₁ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₁ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).im - (W₁ m z).im =
        2 * a * g m * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_int_im₂ : ∀ m : Fin M, 0 < m.val → ∀ {z : ℂ}, z ∈ stripLine a (θ m) →
      (W₂ ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ z).im - (W₂ m z).im =
        2 * a * g m * Real.exp (2 * a * (z.im - θ m / (1 + a ^ 2))))
    (hb_ext_re₁ : ∀ y : ℝ, (W₁ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (W₁ ⟨M - 1, Nat.pred_lt hM.ne'⟩ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_ext_re₂ : ∀ y : ℝ, (W₂ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (W₂ ⟨M - 1, Nat.pred_lt hM.ne'⟩ (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))))
    (hb_ext_im₁ : ∀ y : ℝ, (W₁ ⟨M - 1, Nat.pred_lt hM.ne'⟩
        (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (W₁ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im = 2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y))
    (hb_ext_im₂ : ∀ y : ℝ, (W₂ ⟨M - 1, Nat.pred_lt hM.ne'⟩
        (-(spiralStripWidth a : ℂ) + ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
      (W₂ ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im = 2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y))
    (hdecay₁ : ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ multiStrip a θ, z.im ≤ Y → ‖w₁ z‖ < ε)
    (hdecay₂ : ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ multiStrip a θ, z.im ≤ Y → ‖w₂ z‖ < ε)
    (m : Fin M) : Set.EqOn (W₁ m) (W₂ m) (closure (multiSubStrip a θ m)) :=
  (Set.EqOn.of_subset_closure (s := multiSubStrip a θ m)
    (fun _ hz ↦ (heq₁ m hz).trans ((multiStrip_antiholomorphic_unique ha hM hθ₀ hmono hθ_lt μ g
      hanti₁ hanti₂ hcont₁ hcont₂ heq₁ heq₂ hb_int_re₁ hb_int_re₂ hb_int_im₁ hb_int_im₂
      hb_ext_re₁ hb_ext_re₂ hb_ext_im₁ hb_ext_im₂ hdecay₁ hdecay₂
      ((multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt) ▸ mem_iUnion.mpr ⟨m, hz⟩)).trans
      (heq₂ m hz).symm)) (hcont₁ m) (hcont₂ m) subset_closure Subset.rfl)

end

end Papers.arxiv_2508_03554
