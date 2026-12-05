module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12257.Invariant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Separation.InvFunOn

/-!
# Behavioral-Feedback SIR Model: Force of Infection Inverse and Peak Curve

Formalization of Lemma 2 and the forward peak curve `φ(y) = ψ(x̃(y), y)`
from Section 2.4 of Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and
Francesca Parise, *Behavioral-feedback SIR epidemic model: analysis and control*
(`arXiv:2509.12257v1`), proved directly under standard Lean axioms.

## Main declarations

* **Force of infection & inverse**: `forceRate` (`f(x) = x * b(x)`),
  `forceInv` (`f⁻¹`), `xTildeGamma` (`x̃_γ = f⁻¹(γ)`), and `xTilde`
  (`x̃(y) = f⁻¹(γ * (1 + a * y))`), with strict monotonicity, continuity, derivatives, and
  range inclusions (`lt_b_one_of_one_lt_reproNum`, `xTildeGamma_mem_Ioo`, `xTilde_mem_Ioc`).
* **Peak threshold & forward peak curve**: `peakUpperY` (`y_a`), `peakPhi`
  (`φ(y) = ψ(x̃(y), y)`), regularity (`continuousOn_peakPhi_Icc`, `continuousOn_peakPhi`,
  `hasDerivWithinAt_peakPhi`, `hasDerivAt_peakPhi`), strict monotonicity
  (`strictMonoOn_peakPhi_Icc`, `strictMonoOn_peakPhi`), and image/bijectivity
  (`image_peakPhi_Ioc`, `image_peakPhi_Ioo`, `bijOn_peakPhi`).

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 2.4, Lemma 2 (`\label{lemma:tech}`, `\eqref{x_2}`, `\eqref{ya}`, `\eqref{phi}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

/-! ### 1. Force of Infection and Its Inverse -/

section ForceOfInfection

/-- Force of infection factor `f(x) = x * b(x)`. -/
def forceRate (b : ℝ → ℝ) (x : ℝ) : ℝ := x * b x
/-- Defining equality for `forceRate`. -/
theorem forceRate_def (b : ℝ → ℝ) (x : ℝ) : forceRate b x = x * b x := rfl
/-- `forceRate b 0 = 0`. -/
@[simp] theorem forceRate_zero (b : ℝ → ℝ) : forceRate b 0 = 0 := by simp [forceRate_def]
/-- `forceRate b 1 = b 1`. -/
@[simp] theorem forceRate_one (b : ℝ → ℝ) : forceRate b 1 = b 1 := by simp [forceRate_def]

/-- `forceRate b` is strictly increasing on `[0, 1]` when `b` is positive and non-decreasing. -/
theorem strictMonoOn_forceRate {b : ℝ → ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) : StrictMonoOn (forceRate b) (Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  simp only [forceRate_def]
  exact (mul_lt_mul_of_pos_right hlt (hb_pos x₁ hx₁)).trans_le
    (mul_le_mul_of_nonneg_left (hb_mono hx₁ hx₂ hlt.le) hx₂.1)

/-- Continuity of `forceRate b` on `[0, 1]`. -/
theorem continuousOn_forceRate {b : ℝ → ℝ} (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (forceRate b) (Icc 0 1) := continuousOn_id.mul hb_cont

/-- Derivative of `forceRate b` within `[0, 1]` and its strict positivity. -/
theorem hasDerivWithinAt_forceRate {b : ℝ → ℝ} {x : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (forceRate b) (b x + x * derivWithin b (Icc 0 1) x) (Icc 0 1) x ∧
      0 < b x + x * derivWithin b (Icc 0 1) x := by
  have hd : HasDerivWithinAt (forceRate b) (b x + x * derivWithin b (Icc 0 1) x) (Icc 0 1) x := by
    change HasDerivWithinAt (fun s ↦ s * b s) (b x + x * derivWithin b (Icc 0 1) x) (Icc 0 1) x
    simpa only [one_mul, add_comm] using
      (hasDerivAt_id' x).hasDerivWithinAt.fun_mul (hb_diff x hx).hasDerivWithinAt
  exact ⟨hd, by linarith [hb_pos x hx, mul_nonneg hx.1 (hb_mono.derivWithin_nonneg (x := x))]⟩

/-- Interior derivative of `forceRate b` on `(0, 1)` and its strict positivity. -/
theorem hasDerivAt_forceRate {b : ℝ → ℝ} {x : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (forceRate b) (b x + x * deriv b x) x ∧ 0 < b x + x * deriv b x := by
  have h := hasDerivWithinAt_forceRate hb_pos hb_mono hb_diff (Ioo_subset_Icc_self hx)
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  rw [derivWithin_of_mem_nhds hnhds] at h
  exact ⟨h.1.hasDerivAt hnhds, h.2⟩

/-- Image of `[0, 1]` under `forceRate b` is `[0, b(1)]`. -/
theorem image_forceRate_Icc {b : ℝ → ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1)) :
    forceRate b '' Icc 0 1 = Icc 0 (b 1) := by
  simpa only [forceRate_zero, forceRate_one] using
    (continuousOn_forceRate hb_cont).image_Icc_of_monotoneOn zero_le_one
      (strictMonoOn_forceRate hb_pos hb_mono).monotoneOn

/-- Image of `(0, 1)` under `forceRate b` is `(0, b(1))`. -/
theorem image_forceRate_Ioo {b : ℝ → ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1)) :
    forceRate b '' Ioo 0 1 = Ioo 0 (b 1) := by
  simpa only [forceRate_zero, forceRate_one] using
    (continuousOn_forceRate hb_cont).image_Ioo_of_strictMonoOn zero_le_one
      (strictMonoOn_forceRate hb_pos hb_mono)

/-- Global inverse `f⁻¹` of `forceRate b` on `[0, 1]`. -/
def forceInv (b : ℝ → ℝ) (z : ℝ) : ℝ := Function.invFunOn (forceRate b) (Icc 0 1) z
/-- Defining equality for `forceInv`. -/
theorem forceInv_def (b : ℝ → ℝ) (z : ℝ) :
    forceInv b z = Function.invFunOn (forceRate b) (Icc 0 1) z := rfl

/-- For `z ∈ [0, b(1)]`, `forceInv b z ∈ [0, 1]`. -/
theorem forceInv_mem_Icc {b : ℝ → ℝ} {z : ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1))
    (hz : z ∈ Icc 0 (b 1)) : forceInv b z ∈ Icc 0 1 := by
  rw [← image_forceRate_Icc hb_pos hb_mono hb_cont] at hz
  exact Function.invFunOn_mem hz

/-- Right-inverse property `forceRate b (forceInv b z) = z` on `[0, b(1)]`. -/
theorem forceRate_forceInv {b : ℝ → ℝ} {z : ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1))
    (hz : z ∈ Icc 0 (b 1)) : forceRate b (forceInv b z) = z := by
  rw [← image_forceRate_Icc hb_pos hb_mono hb_cont] at hz
  exact Function.invFunOn_eq hz

/-- Left-inverse property `forceInv b (forceRate b x) = x` on `[0, 1]`. -/
theorem forceInv_forceRate {b : ℝ → ℝ} {x : ℝ} (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hx : x ∈ Icc 0 1) : forceInv b (forceRate b x) = x :=
  (strictMonoOn_forceRate hb_pos hb_mono).injOn.leftInvOn_invFunOn hx

/-- `forceInv b 0 = 0`. -/
theorem forceInv_zero {b : ℝ → ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) : forceInv b 0 = 0 := by
  simpa only [forceRate_zero] using forceInv_forceRate hb_pos hb_mono ⟨le_rfl, zero_le_one⟩

/-- `forceInv b (b 1) = 1`. -/
theorem forceInv_one {b : ℝ → ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) : forceInv b (b 1) = 1 := by
  simpa only [forceRate_one] using forceInv_forceRate hb_pos hb_mono ⟨zero_le_one, le_rfl⟩

/-- For `z ∈ (0, b(1))`, `forceInv b z ∈ (0, 1)`. -/
theorem forceInv_mem_Ioo {b : ℝ → ℝ} {z : ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1))
    (hz : z ∈ Ioo 0 (b 1)) : forceInv b z ∈ Ioo 0 1 := by
  rw [← image_forceRate_Ioo hb_pos hb_mono hb_cont] at hz
  rcases hz with ⟨x, hx, rfl⟩
  rwa [forceInv_forceRate hb_pos hb_mono (Ioo_subset_Icc_self hx)]

/-- For `z ∈ (0, b(1)]`, `forceInv b z ∈ (0, 1]`. -/
theorem forceInv_mem_Ioc {b : ℝ → ℝ} {z : ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1))
    (hz : z ∈ Ioc 0 (b 1)) : forceInv b z ∈ Ioc 0 1 := by
  have hm := forceInv_mem_Icc hb_pos hb_mono hb_cont (Ioc_subset_Icc_self hz)
  refine ⟨lt_of_le_of_ne hm.1 fun h0 ↦ ?_, hm.2⟩
  have h0' := forceRate_forceInv hb_pos hb_mono hb_cont (Ioc_subset_Icc_self hz)
  rw [← h0, forceRate_zero] at h0'
  exact hz.1.ne h0'

/-- `forceInv b` is strictly increasing on `[0, b(1)]`. -/
theorem strictMonoOn_forceInv {b : ℝ → ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1)) :
    StrictMonoOn (forceInv b) (Icc 0 (b 1)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  by_contra hle
  have hmono := (strictMonoOn_forceRate hb_pos hb_mono).monotoneOn
    (forceInv_mem_Icc hb_pos hb_mono hb_cont hz₂)
    (forceInv_mem_Icc hb_pos hb_mono hb_cont hz₁) (not_lt.mp hle)
  rw [forceRate_forceInv hb_pos hb_mono hb_cont hz₂,
    forceRate_forceInv hb_pos hb_mono hb_cont hz₁] at hmono
  exact hlt.not_ge hmono

/-- `forceInv b` is continuous on `[0, b(1)]`. -/
theorem continuousOn_forceInv {b : ℝ → ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (forceInv b) (Icc 0 (b 1)) := by
  rw [← image_forceRate_Icc hb_pos hb_mono hb_cont]
  exact (continuousOn_forceRate hb_cont).continuousOn_invFunOn_image_of_isCompact
    isCompact_Icc subset_rfl (strictMonoOn_forceRate hb_pos hb_mono).injOn (by simp)

/-- Derivative of `forceInv b` within `[0, b(1)]`. -/
theorem hasDerivWithinAt_forceInv {b : ℝ → ℝ} {z : ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hz : z ∈ Icc 0 (b 1)) :
    HasDerivWithinAt (forceInv b)
      (b (forceInv b z) + forceInv b z * derivWithin b (Icc 0 1) (forceInv b z))⁻¹
      (Icc 0 (b 1)) z := by
  have hb_cont := hb_diff.continuousOn
  have hd := hasDerivWithinAt_forceRate hb_pos hb_mono hb_diff
    (forceInv_mem_Icc hb_pos hb_mono hb_cont hz)
  set d := b (forceInv b z) + forceInv b z * derivWithin b (Icc 0 1) (forceInv b z)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd.2.ne')
  have hf_fderiv : HasFDerivWithinAt (forceRate b) (e : ℝ →L[ℝ] ℝ) (Icc 0 1) (forceInv b z) := by
    convert hd.1.hasFDerivWithinAt using 1
    ext; simp [e, ContinuousLinearEquiv.unitsEquivAut_apply, smul_eq_mul]
  have hg_ten : Tendsto (forceInv b) (𝓝[Icc 0 (b 1)] z) (𝓝[Icc 0 1] (forceInv b z)) :=
    ((continuousOn_forceInv hb_pos hb_mono hb_cont) z hz).tendsto_nhdsWithin
      fun _ hw ↦ forceInv_mem_Icc hb_pos hb_mono hb_cont hw
  have hinv_eq : ∀ᶠ w in 𝓝[Icc 0 (b 1)] z, forceRate b (forceInv b w) = w :=
    eventually_mem_nhdsWithin.mono fun _ hw ↦ forceRate_forceInv hb_pos hb_mono hb_cont hw
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  convert HasFDerivWithinAt.of_local_left_inverse hg_ten hf_fderiv hz hinv_eq using 1
  ext; simp [e, smul_eq_mul]

/-- Interior derivative of `forceInv b` on `(0, b(1))`. -/
theorem hasDerivAt_forceInv {b : ℝ → ℝ} {z : ℝ} (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hz : z ∈ Ioo 0 (b 1)) :
    HasDerivAt (forceInv b)
      (b (forceInv b z) + forceInv b z * deriv b (forceInv b z))⁻¹ z := by
  have hx := forceInv_mem_Ioo hb_pos hb_mono hb_diff.continuousOn hz
  have hd := hasDerivWithinAt_forceInv hb_pos hb_mono hb_diff (Ioo_subset_Icc_self hz)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hd
  exact hd.hasDerivAt (Icc_mem_nhds hz.1 hz.2)

/-- Threshold susceptibility `x̃_γ = f⁻¹(γ)`. -/
def xTildeGamma (b : ℝ → ℝ) (γ : ℝ) : ℝ := forceInv b γ
/-- Defining equality for `xTildeGamma`. -/
theorem xTildeGamma_def (b : ℝ → ℝ) (γ : ℝ) : xTildeGamma b γ = forceInv b γ := rfl
/-- Peak susceptibility curve `x̃(y) = f⁻¹(γ * (1 + a * y))`. -/
def xTilde (b : ℝ → ℝ) (a γ y : ℝ) : ℝ := forceInv b (γ * (1 + a * y))
/-- Defining equality for `xTilde`. -/
theorem xTilde_def (b : ℝ → ℝ) (a γ y : ℝ) :
    xTilde b a γ y = forceInv b (γ * (1 + a * y)) := rfl
/-- When `a = 0`, `xTilde b 0 γ y = xTildeGamma b γ`. -/
@[simp] theorem xTilde_zero_left (b : ℝ → ℝ) (γ y : ℝ) : xTilde b 0 γ y = xTildeGamma b γ := by
  simp [xTilde_def, xTildeGamma_def]
/-- At `y = 0`, `xTilde b a γ 0 = xTildeGamma b γ`. -/
@[simp] theorem xTilde_zero_right (b : ℝ → ℝ) (a γ : ℝ) : xTilde b a γ 0 = xTildeGamma b γ := by
  simp [xTilde_def, xTildeGamma_def]

/-- Existence of any state `p ∈ stateSetS` with `reproNum b a γ p > 1` implies `γ < b(1)`. -/
theorem lt_b_one_of_one_lt_reproNum {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ stateSetS) (hR : 1 < reproNum b a γ p) : γ < b 1 := by
  have hm := mem_Icc_of_mem_stateSetS hp
  have h1 : reproNum b a γ p ≤ reproNum b a γ (p.1, 0) :=
    reproNum_antitoneOn_snd ha hγ hb_pos hm.1 (le_refl (0 : ℝ)) hm.2.1 hm.2.1
  have h2 : reproNum b a γ (p.1, 0) ≤ reproNum b a γ (1, 0) :=
    (reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono le_rfl).monotoneOn
      hm.1 ⟨zero_le_one, le_rfl⟩ hm.1.2
  have h3 : reproNum b a γ (1, 0) = b 1 / γ := by simp [reproNum_apply]
  exact (one_lt_div hγ).mp (hR.trans_le (h1.trans (h2.trans_eq h3)))

/-- If `γ < b(1)`, then `xTildeGamma b γ ∈ (0, 1)`. -/
theorem xTildeGamma_mem_Ioo_of_lt {b : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1) : xTildeGamma b γ ∈ Ioo 0 1 :=
  forceInv_mem_Ioo hb_pos hb_mono hb_cont ⟨hγ, hγb⟩

/-- Assuming `∃ p₀ ∈ stateSetSPos, 1 < reproNum b a γ p₀`, `x̃_γ ∈ (0, 1)`. -/
theorem xTildeGamma_mem_Ioo {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1))
    (hex : ∃ p₀ ∈ stateSetSPos, 1 < reproNum b a γ p₀) : xTildeGamma b γ ∈ Ioo 0 1 := by
  rcases hex with ⟨p₀, hp₀, hR⟩
  exact xTildeGamma_mem_Ioo_of_lt hγ hb_pos hb_mono hb_cont
    (lt_b_one_of_one_lt_reproNum ha hγ hb_pos hb_mono (stateSetSPos_subset_stateSetS hp₀) hR)

/-- Assuming `∃ p₀ ∈ stateSetSPos, 1 < reproNum b a γ p₀` and `a > 0`,
`x̃(y) ∈ (0, 1]` for all `y ∈ (0, min 1 ((b 1 - γ) / (a * γ))]`. -/
theorem xTilde_mem_Ioc {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1))
    (hex : ∃ p₀ ∈ stateSetSPos, 1 < reproNum b a γ p₀)
    (hy : y ∈ Ioc 0 (min 1 ((b 1 - γ) / (a * γ)))) : xTilde b a γ y ∈ Ioc 0 1 := by
  rcases hex with ⟨p₀, hp₀, hR⟩
  have hγb :=
    lt_b_one_of_one_lt_reproNum ha.le hγ hb_pos hb_mono (stateSetSPos_subset_stateSetS hp₀) hR
  have hmul : y * (a * γ) ≤ b 1 - γ :=
    (le_div_iff₀ (mul_pos ha hγ)).mp (hy.2.trans (min_le_right _ _))
  exact forceInv_mem_Ioc hb_pos hb_mono hb_cont
    ⟨mul_pos hγ (by linarith [mul_pos ha hy.1]),
      by linarith [show γ * (1 + a * y) = γ + y * (a * γ) by ring]⟩

private theorem xTilde_mem_Ioo_of_lt {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1))
    (hy0 : 0 ≤ y) (hy_lt : y < (b 1 - γ) / (a * γ)) : xTilde b a γ y ∈ Ioo 0 1 := by
  have hmul : y * (a * γ) < b 1 - γ := (lt_div_iff₀ (mul_pos ha hγ)).mp hy_lt
  exact forceInv_mem_Ioo hb_pos hb_mono hb_cont
    ⟨mul_pos hγ (by linarith [mul_nonneg ha.le hy0]),
      by linarith [show γ * (1 + a * y) = γ + y * (a * γ) by ring]⟩

end ForceOfInfection

/-! ### 2. Peak Threshold `y_a` and Forward Peak Curve `φ` -/

section PeakCharacterization

/-- Upper threshold `y_a` for the infection peak domain: `1` if `a = 0`, and
`min 1 ((b(1) - γ) / (a * γ))` if `a ≠ 0`. -/
def peakUpperY (b : ℝ → ℝ) (a γ : ℝ) : ℝ :=
  if a = 0 then 1 else min 1 ((b 1 - γ) / (a * γ))
/-- Defining equality for `peakUpperY`. -/
theorem peakUpperY_def (b : ℝ → ℝ) (a γ : ℝ) :
    peakUpperY b a γ = if a = 0 then 1 else min 1 ((b 1 - γ) / (a * γ)) := rfl
/-- When `a = 0`, `peakUpperY b 0 γ = 1`. -/
@[simp] theorem peakUpperY_zero (b : ℝ → ℝ) (γ : ℝ) : peakUpperY b 0 γ = 1 := by
  simp [peakUpperY_def]
/-- When `a ≠ 0`, `peakUpperY b a γ = min 1 ((b 1 - γ) / (a * γ))`. -/
theorem peakUpperY_of_ne_zero (b : ℝ → ℝ) {a : ℝ} (γ : ℝ) (ha : a ≠ 0) :
    peakUpperY b a γ = min 1 ((b 1 - γ) / (a * γ)) := by simp [peakUpperY_def, ha]
/-- Upper bound `peakUpperY b a γ ≤ 1`. -/
theorem peakUpperY_le_one (b : ℝ → ℝ) (a γ : ℝ) : peakUpperY b a γ ≤ 1 := by
  by_cases ha : a = 0 <;> simp [peakUpperY_def, ha]

/-- Positivity `0 < peakUpperY b a γ` whenever `0 ≤ a`, `0 < γ`, and `γ < b(1)`. -/
theorem peakUpperY_pos {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) (hγb : γ < b 1) :
    0 < peakUpperY b a γ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [peakUpperY_zero]
  · rw [peakUpperY_of_ne_zero b γ ha_pos.ne']
    exact lt_min zero_lt_one (div_pos (sub_pos.mpr hγb) (mul_pos ha_pos hγ))

private lemma mul_one_add_mem_Ioc_of_mem_Icc {b : ℝ → ℝ} {a γ y : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hγb : γ < b 1) (hy : y ∈ Icc 0 (peakUpperY b a γ)) :
    γ * (1 + a * y) ∈ Ioc 0 (b 1) := by
  refine ⟨mul_pos hγ (by linarith [mul_nonneg ha hy.1]), ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · linarith
  · rw [peakUpperY_of_ne_zero b γ ha_pos.ne'] at hy
    have hmul : y * (a * γ) ≤ b 1 - γ :=
      (le_div_iff₀ (mul_pos ha_pos hγ)).mp (hy.2.trans (min_le_right _ _))
    linarith [show γ * (1 + a * y) = γ + y * (a * γ) by ring]

/-- For `y ∈ [0, y_a]`, `x̃(y) ∈ (0, 1]` whenever `0 ≤ a`, `0 < γ < b(1)`. -/
theorem xTilde_mem_Ioc_of_mem_Icc {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Icc 0 (peakUpperY b a γ)) : xTilde b a γ y ∈ Ioc 0 1 :=
  forceInv_mem_Ioc hb_pos hb_mono hb_cont (mul_one_add_mem_Ioc_of_mem_Icc ha hγ hγb hy)

/-- Along the curve `(x̃(y), y)` for `y ∈ [0, y_a]`, `R(x̃(y), y) = 1`. -/
theorem reproNum_xTilde_eq_one {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Icc 0 (peakUpperY b a γ)) : reproNum b a γ (xTilde b a γ y, y) = 1 := by
  have hz := mul_one_add_mem_Ioc_of_mem_Icc ha hγ hγb hy
  have hfr := forceRate_forceInv hb_pos hb_mono hb_cont (Ioc_subset_Icc_self hz)
  rw [reproNum_apply, ← forceRate_def, xTilde_def, hfr]
  exact div_self hz.1.ne'

/-- Along the curve `(x̃(y), y)` for `y ∈ [0, y_a]`, `ρ(x̃(y), y) = 0`. -/
theorem rho_xTilde_eq_zero {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Icc 0 (peakUpperY b a γ)) : rho b a γ (xTilde b a γ y, y) = 0 := by
  rw [rho_apply, reproNum_xTilde_eq_one ha hγ hb_pos hb_mono hb_cont hγb hy]; ring

/-- Derivative of `x̃` within `[0, y_a]` at any `y ∈ [0, y_a]`. -/
theorem hasDerivWithinAt_xTilde {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Icc 0 (peakUpperY b a γ)) :
    HasDerivWithinAt (xTilde b a γ)
      ((a * γ) * (b (xTilde b a γ y) + xTilde b a γ y *
        derivWithin b (Icc 0 1) (xTilde b a γ y))⁻¹)
      (Icc 0 (peakUpperY b a γ)) y := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa [funext (xTilde_zero_left b γ)] using
      hasDerivWithinAt_const y (Icc 0 (peakUpperY b 0 γ)) (xTildeGamma b γ)
  · have hinv := hasDerivWithinAt_forceInv hb_pos hb_mono hb_diff
      (Ioc_subset_Icc_self (mul_one_add_mem_Ioc_of_mem_Icc ha_pos.le hγ hγb hy))
    have harg : HasDerivWithinAt (fun u ↦ γ * (1 + a * u)) (a * γ)
        (Icc 0 (peakUpperY b a γ)) y :=
      ((((hasDerivAt_id' y).const_mul a).const_add 1).const_mul γ).congr_deriv (by ring)
        |>.hasDerivWithinAt
    have hmap : MapsTo (fun u ↦ γ * (1 + a * u)) (Icc 0 (peakUpperY b a γ)) (Icc 0 (b 1)) :=
      fun _ hu ↦ Ioc_subset_Icc_self (mul_one_add_mem_Ioc_of_mem_Icc ha_pos.le hγ hγb hu)
    refine (HasDerivWithinAt.comp y hinv harg hmap).congr_deriv ?_
    simp only [xTilde_def]; ring

/-- For `y ∈ [0, y_a)`, `x̃(y) ∈ (0, 1)` whenever `0 ≤ a` and `0 < γ < b(1)`. -/
theorem xTilde_mem_Ioo_of_mem_Ico {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Ico 0 (peakUpperY b a γ)) : xTilde b a γ y ∈ Ioo 0 1 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa only [xTilde_zero_left] using xTildeGamma_mem_Ioo_of_lt hγ hb_pos hb_mono hb_cont hγb
  · rw [peakUpperY_of_ne_zero b γ ha_pos.ne'] at hy
    exact xTilde_mem_Ioo_of_lt ha_pos hγ hb_pos hb_mono hb_cont hy.1
      (hy.2.trans_le (min_le_right _ _))

/-- Continuity of `x̃` on `[0, y_a]` when `0 ≤ a` and `0 < γ < b(1)`. -/
theorem continuousOn_xTilde {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1) :
    ContinuousOn (xTilde b a γ) (Icc 0 (peakUpperY b a γ)) :=
  (continuousOn_forceInv hb_pos hb_mono hb_cont).comp
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
    fun _ hy ↦ Ioc_subset_Icc_self (mul_one_add_mem_Ioc_of_mem_Icc ha hγ hγb hy)

/-- Interior derivative of `x̃` on `(0, y_a)`. -/
theorem hasDerivAt_xTilde {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Ioo 0 (peakUpperY b a γ)) :
    HasDerivAt (xTilde b a γ)
      ((a * γ) * (b (xTilde b a γ y) + xTilde b a γ y * deriv b (xTilde b a γ y))⁻¹) y := by
  have hx := xTilde_mem_Ioo_of_mem_Ico ha hγ hb_pos hb_mono hb_diff.continuousOn hγb
    ⟨hy.1.le, hy.2⟩
  have hd := hasDerivWithinAt_xTilde ha hγ hb_pos hb_mono hb_diff hγb (Ioo_subset_Icc_self hy)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hd
  exact hd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)

/-- Peak invariant curve `φ(y) = ψ(x̃(y), y)`. -/
def peakPhi (b : ℝ → ℝ) (a γ y : ℝ) : ℝ := psiFn b a γ (xTilde b a γ y, y)
/-- Defining equality for `peakPhi`. -/
theorem peakPhi_def (b : ℝ → ℝ) (a γ y : ℝ) :
    peakPhi b a γ y = psiFn b a γ (xTilde b a γ y, y) := rfl
/-- Value of `peakPhi` at `y = 0`: `φ(0) = ψ(x̃_γ, 0)`. -/
@[simp] theorem peakPhi_zero (b : ℝ → ℝ) (a γ : ℝ) :
    peakPhi b a γ 0 = psiFn b a γ (xTildeGamma b γ, 0) := by simp [peakPhi_def]

/-- Continuity of `peakPhi` on `[0, y_a]` when `0 ≤ a` and `0 < γ < b(1)`. -/
theorem continuousOn_peakPhi_Icc {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1) :
    ContinuousOn (peakPhi b a γ) (Icc 0 (peakUpperY b a γ)) :=
  (continuousOn_psiFn hb_pos hb_cont).comp
    ((continuousOn_xTilde ha hγ hb_pos hb_mono hb_cont hγb).prodMk continuousOn_id)
    fun _ hy ↦ ⟨xTilde_mem_Ioc_of_mem_Icc ha hγ hb_pos hb_mono hb_cont hγb hy, mem_univ _⟩

/-- Continuity of `peakPhi` on `(0, y_a]`. -/
theorem continuousOn_peakPhi {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hγb : γ < b 1) :
    ContinuousOn (peakPhi b a γ) (Ioc 0 (peakUpperY b a γ)) :=
  (continuousOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_cont hγb).mono Ioc_subset_Icc_self

private lemma hasDerivWithinAt_peakPhi_Icc {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Icc 0 (peakUpperY b a γ)) :
    HasDerivWithinAt (peakPhi b a γ) (Real.exp (-gFn b a γ (xTilde b a γ y)))
      (Icc 0 (peakUpperY b a γ)) y := by
  have hb_cont := hb_diff.continuousOn
  have hp_mem : (xTilde b a γ y, y) ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨xTilde_mem_Ioc_of_mem_Icc ha hγ hb_pos hb_mono hb_cont hγb hy, mem_univ _⟩
  have hpsi := hasFDerivWithinAt_psiFn (a := a) (γ := γ) hb_pos hb_cont hp_mem
  have hcurve := (hasDerivWithinAt_xTilde ha hγ hb_pos hb_mono hb_diff hγb hy).prodMk
    (hasDerivAt_id' y).hasDerivWithinAt
  have hmap : MapsTo (fun u ↦ (xTilde b a γ u, u)) (Icc 0 (peakUpperY b a γ))
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun _ hu ↦
    ⟨xTilde_mem_Ioc_of_mem_Icc ha hγ hb_pos hb_mono hb_cont hγb hu, mem_univ _⟩
  refine (HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun u ↦ (xTilde b a γ u, u))
    y hpsi hcurve hmap).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, rho_xTilde_eq_zero ha hγ hb_pos hb_mono hb_cont hγb hy]
  ring

/-- Derivative of `peakPhi` within `(0, y_a]` equals `exp (-g(x̃(y)))`. -/
theorem hasDerivWithinAt_peakPhi {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Ioc 0 (peakUpperY b a γ)) :
    HasDerivWithinAt (peakPhi b a γ) (Real.exp (-gFn b a γ (xTilde b a γ y)))
      (Ioc 0 (peakUpperY b a γ)) y :=
  (hasDerivWithinAt_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb
    (Ioc_subset_Icc_self hy)).mono Ioc_subset_Icc_self

/-- Interior derivative of `peakPhi` on `(0, y_a)` equals `exp (-g(x̃(y)))`. -/
theorem hasDerivAt_peakPhi {b : ℝ → ℝ} {a γ y : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1)
    (hy : y ∈ Ioo 0 (peakUpperY b a γ)) :
    HasDerivAt (peakPhi b a γ) (Real.exp (-gFn b a γ (xTilde b a γ y))) y :=
  (hasDerivWithinAt_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb
    (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)

/-- `peakPhi` is strictly increasing on `[0, y_a]`. -/
theorem strictMonoOn_peakPhi_Icc {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1) :
    StrictMonoOn (peakPhi b a γ) (Icc 0 (peakUpperY b a γ)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 (peakUpperY b a γ))
    (continuousOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff.continuousOn hγb)
    (fun _ hy ↦ (hasDerivAt_peakPhi ha hγ hb_pos hb_mono hb_diff hγb
      (interior_Icc (a := (0 : ℝ)) (b := peakUpperY b a γ) ▸ hy)).hasDerivWithinAt)
    (fun _ _ ↦ Real.exp_pos _)

/-- `peakPhi` is strictly increasing on `(0, y_a]`. -/
theorem strictMonoOn_peakPhi {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1) :
    StrictMonoOn (peakPhi b a γ) (Ioc 0 (peakUpperY b a γ)) :=
  (strictMonoOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb).mono Ioc_subset_Icc_self

/-- Image of `(0, y_a]` under `peakPhi` is `(φ(0), φ(y_a)]`. -/
theorem image_peakPhi_Ioc {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1) :
    peakPhi b a γ '' Ioc 0 (peakUpperY b a γ) =
      Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ)) :=
  (continuousOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff.continuousOn hγb).image_Ioc_of_strictMonoOn
    (peakUpperY_pos ha hγ hγb).le (strictMonoOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb)

/-- Image of `(0, y_a)` under `peakPhi` is `(φ(0), φ(y_a))`. -/
theorem image_peakPhi_Ioo {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1) :
    peakPhi b a γ '' Ioo 0 (peakUpperY b a γ) =
      Ioo (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ)) :=
  (continuousOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff.continuousOn hγb).image_Ioo_of_strictMonoOn
    (peakUpperY_pos ha hγ hγb).le (strictMonoOn_peakPhi_Icc ha hγ hb_pos hb_mono hb_diff hγb)

/-- `peakPhi` maps `(0, y_a]` bijectively onto `(φ(0), φ(y_a)]`. -/
theorem bijOn_peakPhi {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hγb : γ < b 1) :
    BijOn (peakPhi b a γ) (Ioc 0 (peakUpperY b a γ))
      (Ioc (peakPhi b a γ 0) (peakPhi b a γ (peakUpperY b a γ))) := by
  rw [← image_peakPhi_Ioc ha hγ hb_pos hb_mono hb_diff hγb]
  exact (strictMonoOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb).injOn.bijOn_image

end PeakCharacterization

end Papers.arxiv_2509_12257
