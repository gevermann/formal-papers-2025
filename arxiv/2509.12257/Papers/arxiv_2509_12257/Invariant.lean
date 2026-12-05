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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2509_12257.Unimodality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Behavioral-Feedback SIR Model: Integrating Factor and Invariant of Motion

Formalization of Section 2.3 (Proposition 2) of Martina Alutto,
Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise, *Behavioral-feedback
SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`), proved directly from the
BF-SIR differential equations under standard Lean axioms.

## Main declarations

* **Integrating exponent**: `gFn` (`gFn_def`, `gFn_one`, `gFn_nonpos`, `gFn_sub_gFn`,
  `hasDerivWithinAt_gFn`, `hasDerivAt_gFn`, `monotoneOn_gFn`, `continuousOn_gFn`,
  `contDiffOn_gFn`), defining `g(x) = ∫ s in 1..x, γ * a / (s * b s)` on `(0, 1]`.
* **Invariant of motion**: `psiFn` (`psiFn_def`, `psiFn_apply`, `psiFn_one_zero`,
  `hasFDerivWithinAt_psiFn`, `hasFDerivAt_psiFn`, `contDiffOn_psiFn`, `continuousOn_psiFn`,
  `psiFn_differentiableOn_stateSetSPos`, `contDiffOn_psiFn_stateSetSPos`), defining
  `ψ(x, y) = y * exp (-g(x)) - ∫ s in 1..x, exp (-g(s)) * (-1 + γ / (s * b s))`.
* **PDE characterizations & trajectory invariance**: `partialSnd_psiFn`, `partialFst_psiFn`,
  `bfSirSol_mem_stateSetSPos`, `uniqueDiffOn_stateSetSPos`,
  `isBFSIRInvariant_iff_fderivWithin_eq_rho_mul`,
  `isBFSIRInvariant_iff_partialFst_eq_rho_mul_partialSnd`, and `psiFn_invariant`
  (Proposition 2).

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 2.3, Proposition 2 (`\label{prop:invariant}`, `\eqref{Psi_partial}`, `\eqref{eq:g}`,
  `\eqref{psi}`, `\eqref{eq:psi-partial}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2509_12257

/-! ### 1. Invariant of Motion -/

section InvariantOfMotion

/-- Integrating exponent `g(x) = ∫ s in 1..x, γ * a / (s * b s)` on `(0, 1]`. -/
def gFn (b : ℝ → ℝ) (a γ x : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..x, γ * a / (s * b s)

/-- Defining equality for `gFn`. -/
theorem gFn_def (b : ℝ → ℝ) (a γ x : ℝ) :
    gFn b a γ x = ∫ s in (1 : ℝ)..x, γ * a / (s * b s) := rfl

/-- Normalization `g(1) = 0`. -/
@[simp]
theorem gFn_one (b : ℝ → ℝ) (a γ : ℝ) : gFn b a γ 1 = 0 := by
  simp [gFn_def]

/-- Nonpositivity `g(x) ≤ 0` for `x ∈ (0, 1]`. -/
theorem gFn_nonpos {b : ℝ → ℝ} {a γ x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hx : x ∈ Ioc 0 1) :
    gFn b a γ x ≤ 0 := by
  rw [gFn_def, intervalIntegral.integral_symm, neg_nonpos]
  refine intervalIntegral.integral_nonneg hx.2 fun s hs ↦ ?_
  have hs0 : 0 < s := hx.1.trans_le hs.1
  have hbs : 0 < b s := hb_pos s ⟨hs0.le, hs.2⟩
  exact div_nonneg (mul_nonneg hγ.le ha) (mul_pos hs0 hbs).le

private lemma continuousOn_gIntegrand {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (fun s ↦ γ * a / (s * b s)) (Ioc 0 1) := by
  have hb_ioc : ContinuousOn b (Ioc 0 1) := hb_cont.mono Ioc_subset_Icc_self
  refine continuousOn_const.div (continuousOn_id.mul hb_ioc) fun s hs ↦ ?_
  have hbs : 0 < b s := hb_pos s (Ioc_subset_Icc_self hs)
  exact (mul_pos hs.1 hbs).ne'

private lemma intervalIntegrable_gIntegrand {b : ℝ → ℝ} {a γ x₁ x₂ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    IntervalIntegrable (fun s ↦ γ * a / (s * b s)) volume x₁ x₂ :=
  ((continuousOn_gIntegrand hb_pos hb_cont).mono
    (ordConnected_Ioc.uIcc_subset hx₁ hx₂)).intervalIntegrable

/-- Additivity of `gFn` along subintervals of `(0, 1]`. -/
theorem gFn_sub_gFn {b : ℝ → ℝ} {a γ x₁ x₂ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    (hx₁ : x₁ ∈ Ioc 0 1) (hx₂ : x₂ ∈ Ioc 0 1) :
    gFn b a γ x₂ - gFn b a γ x₁ = ∫ s in x₁..x₂, γ * a / (s * b s) := by
  rw [gFn_def, gFn_def, sub_eq_iff_eq_add', eq_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_gIntegrand hb_pos hb_cont ⟨zero_lt_one, le_rfl⟩ hx₁)
    (intervalIntegrable_gIntegrand hb_pos hb_cont hx₁ hx₂)

/-- Derivative of `gFn` within `(0, 1]` at any `x ∈ (0, 1]`. -/
theorem hasDerivWithinAt_gFn {b : ℝ → ℝ} {a γ x : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    (hx : x ∈ Ioc 0 1) :
    HasDerivWithinAt (gFn b a γ) (γ * a / (x * b x)) (Ioc 0 1) x := by
  let c : ℝ := x / 2
  have hc_pos : 0 < c := half_pos hx.1
  have hc_lt : c < x := half_lt_self hx.1
  have hsub : Icc c 1 ⊆ Ioc 0 1 := fun s hs ↦ ⟨hc_pos.trans_le hs.1, hs.2⟩
  have hcont_sub : ContinuousOn (fun s ↦ γ * a / (s * b s)) (Icc c 1) :=
    (continuousOn_gIntegrand hb_pos hb_cont).mono hsub
  have hx_mem : Fact (x ∈ Icc c 1) := ⟨⟨hc_lt.le, hx.2⟩⟩
  have hint : IntervalIntegrable (fun s ↦ γ * a / (s * b s)) volume 1 x :=
    intervalIntegrable_gIntegrand hb_pos hb_cont ⟨zero_lt_one, le_rfl⟩ hx
  have hd_icc : HasDerivWithinAt (gFn b a γ) (γ * a / (x * b x)) (Icc c 1) x :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      (hcont_sub.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hcont_sub x hx_mem.out)
  refine hd_icc.mono_of_mem_nhdsWithin ?_
  have hnhds : Ioi c ∈ 𝓝 x := Ioi_mem_nhds hc_lt
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s hs_gt hs_ioc
  exact ⟨hs_gt.le, hs_ioc.2⟩

/-- Interior derivative of `gFn` at any `x ∈ (0, 1)`. -/
theorem hasDerivAt_gFn {b : ℝ → ℝ} {a γ x : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (gFn b a γ) (γ * a / (x * b x)) x :=
  (hasDerivWithinAt_gFn hb_pos hb_cont (Ioo_subset_Ioc_self hx)).hasDerivAt
    (Ioc_mem_nhds hx.1 hx.2)

/-- `gFn` is monotonically non-decreasing on `(0, 1]`. -/
theorem monotoneOn_gFn {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    MonotoneOn (gFn b a γ) (Ioc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hle
  rw [← sub_nonneg, gFn_sub_gFn hb_pos hb_cont hx₁ hx₂]
  refine intervalIntegral.integral_nonneg hle fun s hs ↦ ?_
  have hs0 : 0 < s := hx₁.1.trans_le hs.1
  have hs1 : s ≤ 1 := hs.2.trans hx₂.2
  exact div_nonneg (mul_nonneg hγ.le ha) (mul_pos hs0 (hb_pos s ⟨hs0.le, hs1⟩)).le

/-- `gFn` is continuous on `(0, 1]`. -/
theorem continuousOn_gFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (gFn b a γ) (Ioc 0 1) := fun _ hx ↦
  (hasDerivWithinAt_gFn hb_pos hb_cont hx).continuousWithinAt

/-- `gFn` is `C¹` on `(0, 1)` assuming only continuity and positivity of `b`. -/
theorem contDiffOn_gFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContDiffOn ℝ 1 (gFn b a γ) (Ioo 0 1) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx ↦ (hasDerivAt_gFn hb_pos hb_cont hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  have hfderiv : EqOn (fderiv ℝ (gFn b a γ))
      (fun x ↦ (γ * a / (x * b x)) • ContinuousLinearMap.id ℝ ℝ) (Ioo 0 1) := by
    intro x hx
    ext
    simpa [smul_eq_mul] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      (hasDerivAt_gFn hb_pos hb_cont hx).hasFDerivAt.fderiv
  refine ContinuousOn.congr ?_ hfderiv
  have hcont := (continuousOn_gIntegrand (a := a) (γ := γ) hb_pos hb_cont).mono Ioo_subset_Ioc_self
  exact hcont.smul continuousOn_const

/-- Invariant of motion `ψ(x, y) = y * exp (-g(x)) - ∫ s in 1..x, exp (-g(s)) * (-1 + γ/(s b s))`.
-/
def psiFn (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * Real.exp (-gFn b a γ p.1) -
    ∫ s in (1 : ℝ)..p.1, Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s))

/-- Defining equality for `psiFn`. -/
theorem psiFn_def (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) :
    psiFn b a γ p = p.2 * Real.exp (-gFn b a γ p.1) -
      ∫ s in (1 : ℝ)..p.1, Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s)) := rfl

/-- Componentwise evaluation of `psiFn`. -/
@[simp, grind =]
theorem psiFn_apply (b : ℝ → ℝ) (a γ x y : ℝ) :
    psiFn b a γ (x, y) = y * Real.exp (-gFn b a γ x) -
      ∫ s in (1 : ℝ)..x, Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s)) := rfl

/-- Normalization `ψ(1, 0) = 0`. -/
theorem psiFn_one_zero (b : ℝ → ℝ) (a γ : ℝ) : psiFn b a γ (1, 0) = 0 := by
  simp [psiFn_def]

private lemma continuousOn_psiIntegrand {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (fun s ↦ Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s))) (Ioc 0 1) := by
  have hg : ContinuousOn (fun s ↦ Real.exp (-gFn b a γ s)) (Ioc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_gFn hb_pos hb_cont).neg
  have hb_ioc : ContinuousOn b (Ioc 0 1) := hb_cont.mono Ioc_subset_Icc_self
  have hrat : ContinuousOn (fun s ↦ -1 + γ / (s * b s)) (Ioc 0 1) :=
    continuousOn_const.add (continuousOn_const.div (continuousOn_id.mul hb_ioc) fun s hs ↦
      (mul_pos hs.1 (hb_pos s (Ioc_subset_Icc_self hs))).ne')
  exact hg.mul hrat

private lemma hasDerivWithinAt_psiIntegral {b : ℝ → ℝ} {a γ x : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    (hx : x ∈ Ioc 0 1) :
    HasDerivWithinAt
      (fun u ↦ ∫ s in (1 : ℝ)..u, Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s)))
      (Real.exp (-gFn b a γ x) * (-1 + γ / (x * b x))) (Ioc 0 1) x := by
  let c : ℝ := x / 2
  have hc_pos : 0 < c := half_pos hx.1
  have hc_lt : c < x := half_lt_self hx.1
  have hsub : Icc c 1 ⊆ Ioc 0 1 := fun s hs ↦ ⟨hc_pos.trans_le hs.1, hs.2⟩
  have hcont_sub : ContinuousOn
      (fun s ↦ Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s))) (Icc c 1) :=
    (continuousOn_psiIntegrand hb_pos hb_cont).mono hsub
  have hx_mem : Fact (x ∈ Icc c 1) := ⟨⟨hc_lt.le, hx.2⟩⟩
  have hint : IntervalIntegrable
      (fun s ↦ Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s))) volume 1 x :=
    ((continuousOn_psiIntegrand hb_pos hb_cont).mono
      (ordConnected_Ioc.uIcc_subset ⟨zero_lt_one, le_rfl⟩ hx)).intervalIntegrable
  have hd_icc : HasDerivWithinAt
      (fun u ↦ ∫ s in (1 : ℝ)..u, Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s)))
      (Real.exp (-gFn b a γ x) * (-1 + γ / (x * b x))) (Icc c 1) x :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      (hcont_sub.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hcont_sub x hx_mem.out)
  refine hd_icc.mono_of_mem_nhdsWithin ?_
  have hnhds : Ioi c ∈ 𝓝 x := Ioi_mem_nhds hc_lt
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s hs_gt hs_ioc
  exact ⟨hs_gt.le, hs_ioc.2⟩

/-- Fréchet derivative of `psiFn` within `(0, 1] × ℝ` at every `p ∈ (0, 1] × ℝ`. -/
theorem hasFDerivWithinAt_psiFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    HasFDerivWithinAt (psiFn b a γ)
      ((Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p := by
  have hx : p.1 ∈ Ioc (0 : ℝ) 1 := hp.1
  have hfst : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt
  have hsnd : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivWithinAt
  have hexp_1d : HasDerivWithinAt (fun u ↦ Real.exp (-gFn b a γ u))
      (Real.exp (-gFn b a γ p.1) * -(γ * a / (p.1 * b p.1))) (Ioc 0 1) p.1 :=
    ((hasDerivWithinAt_gFn hb_pos hb_cont hx).neg).exp
  have hexp : HasFDerivWithinAt (fun q : ℝ × ℝ ↦ Real.exp (-gFn b a γ q.1))
      ((Real.exp (-gFn b a γ p.1) * -(γ * a / (p.1 * b p.1))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ)
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p := by
    have hcomp := hexp_1d.hasFDerivWithinAt.comp p hfst fun q hq ↦ hq.1
    refine hcomp.congr_fderiv ?_
    ext <;> simp [smul_eq_mul]
  have hprod := hsnd.mul hexp
  have hint_1d := hasDerivWithinAt_psiIntegral (a := a) (γ := γ) hb_pos hb_cont hx
  have hint : HasFDerivWithinAt
      (fun q : ℝ × ℝ ↦ ∫ s in (1 : ℝ)..q.1, Real.exp (-gFn b a γ s) * (-1 + γ / (s * b s)))
      ((Real.exp (-gFn b a γ p.1) * (-1 + γ / (p.1 * b p.1))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ)
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p := by
    have hcomp := hint_1d.hasFDerivWithinAt.comp p hfst fun q hq ↦ hq.1
    refine hcomp.congr_fderiv ?_
    ext <;> simp [smul_eq_mul]
  have hsub := hprod.sub hint
  refine hsub.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [smul_eq_mul, rho_eq]
  ring

/-- Interior Fréchet derivative of `psiFn` on `(0, 1) × ℝ`, assuming only `ContinuousOn b` and
positivity of `b`. -/
theorem hasFDerivAt_psiFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    HasFDerivAt (psiFn b a γ)
      ((Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hmem : Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)
  exact (hasFDerivWithinAt_psiFn hb_pos hb_cont ⟨Ioo_subset_Ioc_self hp.1, hp.2⟩).hasFDerivAt
    hmem

/-- `psiFn` is `C¹` on `(0, 1) × ℝ` assuming only continuity and positivity of `b`. -/
theorem contDiffOn_psiFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContDiffOn ℝ 1 (psiFn b a γ) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun p hp ↦ (hasFDerivAt_psiFn hb_pos hb_cont hp).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  have hfderiv : EqOn (fderiv ℝ (psiFn b a γ))
      (fun p ↦ (Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun p hp ↦
    (hasFDerivAt_psiFn hb_pos hb_cont hp).fderiv
  refine ContinuousOn.congr ?_ hfderiv
  have hg_fst : ContinuousOn (fun p : ℝ × ℝ ↦ gFn b a γ p.1)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ((continuousOn_gFn hb_pos hb_cont).mono Ioo_subset_Ioc_self).comp
      continuousOn_fst fun _ hp ↦ hp.1
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-gFn b a γ p.1))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    Real.continuous_exp.comp_continuousOn hg_fst.neg
  have hrho_cont : ContinuousOn (rho b a γ) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    have heq : EqOn (rho b a γ)
        (fun p : ℝ × ℝ ↦ 1 - γ * (1 + a * p.2) / (p.1 * b p.1))
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun p _ ↦ rho_eq b a γ p
    refine ContinuousOn.congr ?_ heq
    have hb1 : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      hb_cont.comp continuousOn_fst fun _ hp ↦ Ioo_subset_Icc_self hp.1
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ γ * (1 + a * p.2))
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_snd))
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * b p.1)
        (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := continuousOn_fst.mul hb1
    refine continuousOn_const.sub (hnum.div hden fun p hp ↦ ?_)
    exact (mul_pos hp.1.1 (hb_pos p.1 (Ioo_subset_Icc_self hp.1))).ne'
  exact ((hg_cont.mul hrho_cont).smul continuousOn_const).add
    (hg_cont.smul continuousOn_const)

/-- `psiFn` is continuous on `(0, 1] × ℝ`. -/
theorem continuousOn_psiFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (psiFn b a γ) (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun _ hp ↦
  (hasFDerivWithinAt_psiFn hb_pos hb_cont hp).continuousWithinAt

/-- Second partial derivative `ψ_y(x, y) = exp (-g(x))` on `(0, 1) × ℝ`. -/
theorem partialSnd_psiFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    partialSnd (psiFn b a γ) p = Real.exp (-gFn b a γ p.1) := by
  rw [(hasFDerivAt_psiFn hb_pos hb_cont hp).partialSnd_eq]
  simp

/-- First partial derivative `ψ_x(x, y) = exp (-g(x)) * ρ(x, y)` on `(0, 1) × ℝ`. -/
theorem partialFst_psiFn {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    partialFst (psiFn b a γ) p = Real.exp (-gFn b a γ p.1) * rho b a γ p := by
  rw [(hasFDerivAt_psiFn hb_pos hb_cont hp).partialFst_eq]
  simp

private lemma stateSetSPos_subset_Ioo_prod_univ :
    stateSetSPos ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun _ hp ↦
  ⟨⟨hp.1, (fst_lt_one_of_mem_stateSetSPos hp).1⟩, mem_univ _⟩

/-- `psiFn` is differentiable on `stateSetSPos` assuming only continuity and positivity of `b`. -/
theorem psiFn_differentiableOn_stateSetSPos {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    DifferentiableOn ℝ (psiFn b a γ) stateSetSPos := fun _ hp ↦
  (hasFDerivAt_psiFn hb_pos hb_cont
    (stateSetSPos_subset_Ioo_prod_univ hp)).differentiableAt.differentiableWithinAt

/-- `psiFn` is `C¹` on `stateSetSPos` assuming only continuity and positivity of `b`. -/
theorem contDiffOn_psiFn_stateSetSPos {b : ℝ → ℝ} {a γ : ℝ}
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContDiffOn ℝ 1 (psiFn b a γ) stateSetSPos :=
  (contDiffOn_psiFn hb_pos hb_cont).mono stateSetSPos_subset_Ioo_prod_univ

/-- Any BF-SIR solution starting in `stateSetSPos` remains in `stateSetSPos` for all `t ≥ 0`. -/
theorem bfSirSol_mem_stateSetSPos {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetSPos) {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    ∀ t ∈ Ici 0, sol t ∈ stateSetSPos := by
  intro t ht
  have hy_pos : 0 < (sol t).2 := (bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀.2.1 t ht
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hb_cont).bddAbove
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let u : ℝ → ℝ := fun s ↦ (sol s).1 * Real.exp (M' * s)
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuous_fst.comp_continuousOn hsol.continuousOn).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hu_mono : MonotoneOn u (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hu_cont
      (f' := fun s ↦ (-b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 +
        (sol s).1 * M') * Real.exp (M' * s)) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hx' : HasDerivAt (fun r ↦ (sol r).1)
          (-b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2) s :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hsol.hasDerivAt hs)).congr_deriv (by dsimp; rw [bfSirField_def])
      have hexp' : HasDerivAt (fun r ↦ Real.exp (M' * r)) (M' * Real.exp (M' * s)) s :=
        (((hasDerivAt_id' s).const_mul M').exp).congr_deriv (by ring)
      exact ((hx'.mul hexp').congr_deriv (by ring)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain hs.le)
      have hden : 1 ≤ 1 + a * (sol s).2 := by linarith [mul_nonneg ha hm.2.1]
      have hb_le : b (sol s).1 ≤ M' :=
        (hM ⟨(sol s).1, hm.1, rfl⟩).trans (le_max_left _ _)
      have hrate : b (sol s).1 / (1 + a * (sol s).2) * (sol s).2 ≤ M' := by
        calc b (sol s).1 / (1 + a * (sol s).2) * (sol s).2
            ≤ b (sol s).1 * (sol s).2 := mul_le_mul_of_nonneg_right
                (div_le_self (hb_pos _ hm.1).le hden) hm.2.1
          _ ≤ b (sol s).1 * 1 := mul_le_mul_of_nonneg_left hm.2.2 (hb_pos _ hm.1).le
          _ ≤ M' := by rw [mul_one]; exact hb_le
      have heq : (-b (sol s).1 / (1 + a * (sol s).2) * (sol s).1 * (sol s).2 +
          (sol s).1 * M') * Real.exp (M' * s) =
          (M' - b (sol s).1 / (1 + a * (sol s).2) * (sol s).2) *
            (sol s).1 * Real.exp (M' * s) := by ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hrate) hm.1.1) (Real.exp_pos _).le
  have hle : u 0 ≤ u t := hu_mono le_rfl ht ht
  simp only [u, hsol.apply_zero, mul_zero, Real.exp_zero, mul_one] at hle
  have hx_pos : 0 < (sol t).1 :=
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp (hp₀.1.trans_le hle)
  exact ⟨hx_pos, hy_pos, (hsol.mem_domain ht).2.2⟩

/-- `stateSetSPos` is a set of unique differentiability in `ℝ × ℝ`. -/
theorem uniqueDiffOn_stateSetSPos : UniqueDiffOn ℝ stateSetSPos := by
  have hconv : Convex ℝ stateSetSPos := by
    rintro p hp q hq u v hu hv huv
    simp only [mem_stateSetSPos_iff] at hp hq ⊢
    have hpos : ∀ {c d : ℝ}, 0 < c → 0 < d → 0 < u * c + v * d := fun hc hd ↦ by
      rcases hu.eq_or_lt with rfl | hu'
      · have hv' : v = 1 := by linarith
        simpa [hv'] using hd
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hc) (mul_nonneg hv hd.le)
    refine ⟨hpos hp.1 hq.1, hpos hp.2.1 hq.2.1, ?_⟩
    calc (u * p.1 + v * q.1) + (u * p.2 + v * q.2)
        = u * (p.1 + p.2) + v * (q.1 + q.2) := by ring
      _ ≤ u * 1 + v * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2.2 hu) (mul_le_mul_of_nonneg_left hq.2.2 hv)
      _ = 1 := by linarith
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hU_sub : U ⊆ stateSetSPos := fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le⟩
  have hmem : ((1 / 3 : ℝ), (1 / 3 : ℝ)) ∈ U := by norm_num [U]
  exact uniqueDiffOn_convex hconv
    ⟨(1 / 3, 1 / 3), interior_mono hU_sub (hU_open.interior_eq.symm ▸ hmem)⟩

private lemma clm_bfSirField_eq_zero_iff {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) {q : ℝ × ℝ} (hq : q ∈ stateSetSPos)
    (L : ℝ × ℝ →L[ℝ] ℝ) :
    L (bfSirField b a γ q) = 0 ↔ L (1, 0) = rho b a γ q * L (0, 1) := by
  have happly : ∀ v : ℝ × ℝ, L v = v.1 * L (1, 0) + v.2 * L (0, 1) := fun v ↦ by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
  have hR_pos := reproNum_pos ha hγ hb_pos hq
  have hrho : rho b a γ q * reproNum b a γ q = reproNum b a γ q - 1 := by
    rw [rho_def]; field_simp [hR_pos.ne']
  have hpos : γ * q.2 * reproNum b a γ q ≠ 0 := (mul_pos (mul_pos hγ hq.2.1) hR_pos).ne'
  rw [happly, bfSirField_fst_eq_reproNum ha hγ hq.2.1.le,
    bfSirField_snd_eq_reproNum ha hγ hq.2.1.le, ← hrho,
    show (-reproNum b a γ q * γ * q.2) * L (1, 0) +
        (rho b a γ q * reproNum b a γ q * γ * q.2) * L (0, 1) =
      γ * q.2 * reproNum b a γ q * (-L (1, 0) + rho b a γ q * L (0, 1)) by ring,
    mul_eq_zero, or_iff_right hpos, neg_add_eq_zero]

/-- Intrinsic PDE characterization of differentiable invariants of motion on `stateSetSPos`:
for any `Ψ : ℝ × ℝ → ℝ` differentiable within `stateSetSPos`, `Ψ` is constant along every BF-SIR
trajectory starting in `stateSetSPos` if and only if
`fderivWithin ℝ Ψ stateSetSPos p (1, 0) = rho b a γ p * fderivWithin ℝ Ψ stateSetSPos p (0, 1)`
for every `p ∈ stateSetSPos`. -/
theorem isBFSIRInvariant_iff_fderivWithin_eq_rho_mul {b : ℝ → ℝ} {a γ : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s)
    (hb_cont : ContinuousOn b (Icc 0 1)) {Ψ : ℝ × ℝ → ℝ}
    (hΨ : DifferentiableOn ℝ Ψ stateSetSPos) :
    (∀ p₀ ∈ stateSetSPos, ∀ sol, IsBFSIRSol b a γ p₀ sol →
        ∀ t ∈ Ici 0, Ψ (sol t) = Ψ p₀) ↔
      (∀ p ∈ stateSetSPos,
        fderivWithin ℝ Ψ stateSetSPos p (1, 0) =
          rho b a γ p * fderivWithin ℝ Ψ stateSetSPos p (0, 1)) := by
  constructor
  · intro hinv p hp
    obtain ⟨sol, hsol⟩ := exists_bfSirSol ha hγ hb_cont (stateSetSPos_subset_stateSetS hp)
    have hmaps : MapsTo sol (Ici 0) stateSetSPos :=
      bfSirSol_mem_stateSetSPos ha hb_pos hb_cont hp hsol
    have hconst : (Ψ ∘ sol) =ᶠ[𝓝[Ici 0] 0] fun _ ↦ Ψ p := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hinv p hp sol hsol t ht
    have hderiv0 : HasDerivWithinAt (Ψ ∘ sol) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Ici 0) (Ψ p)).congr_of_eventuallyEq hconst
        (hinv p hp sol hsol 0 le_rfl)
    have hΨ0 : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ stateSetSPos p) stateSetSPos (sol 0) := by
      simpa only [hsol.apply_zero] using (hΨ p hp).hasFDerivWithinAt
    have hcomp := hΨ0.comp_hasDerivWithinAt 0 (hsol.hasDerivWithinAt le_rfl) hmaps
    have hval := (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ hcomp hderiv0
    rw [hsol.apply_zero] at hval
    exact (clm_bfSirField_eq_zero_iff ha hγ hb_pos hp _).mp hval
  · intro hpde p₀ hp₀ sol hsol t ht
    have hmaps : MapsTo sol (Ici 0) stateSetSPos :=
      bfSirSol_mem_stateSetSPos ha hb_pos hb_cont hp₀ hsol
    let f : ℝ → ℝ := Ψ ∘ sol
    have hf_cont : ContinuousOn f (Ici 0) := hΨ.continuousOn.comp hsol.continuousOn hmaps
    have hf_deriv : ∀ s ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt f 0 (interior (Ici 0)) s := by
      intro s hs
      rw [interior_Ici] at hs
      have hs_pos : sol s ∈ stateSetSPos := hmaps hs.le
      have hcomp := (hΨ (sol s) hs_pos).hasFDerivWithinAt.comp_hasDerivWithinAt s
        (hsol.hasDerivAt hs).hasDerivWithinAt hmaps
      exact (hcomp.congr_deriv ((clm_bfSirField_eq_zero_iff ha hγ hb_pos hs_pos _).mpr
        (hpde (sol s) hs_pos))).mono interior_subset
    have hf_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv
      fun _ _ ↦ le_rfl
    have hf_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hf_cont hf_deriv
      fun _ _ ↦ le_rfl
    simpa only [f, Function.comp_apply, hsol.apply_zero] using
      le_antisymm (hf_anti le_rfl ht ht) (hf_mono le_rfl ht ht)

/-- Coordinate-partial PDE characterization of invariants of motion differentiable at every point
of `stateSetSPos`: `Ψ` is constant along every BF-SIR trajectory starting in `stateSetSPos` if and
only if `partialFst Ψ p = rho b a γ p * partialSnd Ψ p` for every `p ∈ stateSetSPos`. -/
theorem isBFSIRInvariant_iff_partialFst_eq_rho_mul_partialSnd {b : ℝ → ℝ} {a γ : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s)
    (hb_cont : ContinuousOn b (Icc 0 1)) {Ψ : ℝ × ℝ → ℝ}
    (hΨ : ∀ p ∈ stateSetSPos, DifferentiableAt ℝ Ψ p) :
    (∀ p₀ ∈ stateSetSPos, ∀ sol, IsBFSIRSol b a γ p₀ sol →
        ∀ t ∈ Ici 0, Ψ (sol t) = Ψ p₀) ↔
      (∀ p ∈ stateSetSPos, partialFst Ψ p = rho b a γ p * partialSnd Ψ p) := by
  refine (isBFSIRInvariant_iff_fderivWithin_eq_rho_mul ha hγ hb_pos hb_cont
    fun p hp ↦ (hΨ p hp).differentiableWithinAt).trans (forall₂_congr fun p hp ↦ ?_)
  rw [(hΨ p hp).fderivWithin (uniqueDiffOn_stateSetSPos p hp),
    ← (hΨ p hp).hasFDerivAt.partialFst_eq, ← (hΨ p hp).hasFDerivAt.partialSnd_eq]

/-- `psiFn` is an invariant of motion along every BF-SIR trajectory starting in `stateSetSPos`. -/
theorem psiFn_invariant {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_cont : ContinuousOn b (Icc 0 1))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetSPos) {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    ∀ t ∈ Ici 0, psiFn b a γ (sol t) = psiFn b a γ p₀ := by
  refine (isBFSIRInvariant_iff_partialFst_eq_rho_mul_partialSnd ha hγ hb_pos hb_cont
    fun p hp ↦ (hasFDerivAt_psiFn hb_pos hb_cont
      (stateSetSPos_subset_Ioo_prod_univ hp)).differentiableAt).mpr
    (fun p hp ↦ ?_) p₀ hp₀ sol hsol
  have hp_open := stateSetSPos_subset_Ioo_prod_univ hp
  rw [partialFst_psiFn hb_pos hb_cont hp_open, partialSnd_psiFn hb_pos hb_cont hp_open, mul_comm]

end InvariantOfMotion

end Papers.arxiv_2509_12257
