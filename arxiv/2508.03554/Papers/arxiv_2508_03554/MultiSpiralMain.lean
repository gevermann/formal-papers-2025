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

public import Papers.arxiv_2508_03554.SpiralExplicitPDE
public import Papers.arxiv_2508_03554.SpiralWitnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_03554.StripUniqueness

/-!
# Multi-Branch Prandtl Spirals: Uniqueness, Boundary Equations, and CKO Velocity Formula

This module establishes the main multi-spiral theorems of Sections 6–8 of
`Prandtl_conformal_508.tex` (arXiv:2508.03554v1) under standard Lean axioms:

* **Theorem 6.2 (`\label{th-spiral-unique}`, `\eqref{curl-form}`)**: uniqueness of weak
  divergence-free velocity fields with vorticity supported on `M` concentric logarithmic spirals
  satisfying velocity matching `\eqref{vel_match-m}` and `O(|z|)` origin decay
  (`multiSpiral_uniqueness`, `multiStripVel_unique`).
* **Section 7 discrete boundary equations `(B₁)`–`(B₆)` and `\eqref{eq-z-zero}`**: explicit
  boundary relations for `multiCoeffA₁` and `multiCoeffA₂` (`multiCoeff_B1`, `multiCoeff_B2`,
  `multiCoeff_B3`, `multiCoeff_B5_B6`, extending `multiCoeff_B4`).
* **Converse PDE verification (`ckoMultiVelocity_solves_pde`)**: `ckoMultiVelocity a θ g` solves
  the weak divergence-free equation, weak `μH[1]` multi-spiral curl, one-sided limits, normal
  continuity, branchwise tangential jumps, and `O(|z|)` decay unconditionally, and satisfies
  `IsSpiralVelocityMatching` under `multiPressureDiscCond`.
* **Proposition 7.1 & Theorem 8.2**: repaired
  identification of strip and spiral-frame velocity and potential (`multiSpiral_eq_multiStripVel`,
  `multiSpiral_eq_cko`), together with the counterexample showing that `\eqref{vel_match-m}`
  cannot be omitted (`multiSpiral_missing_vel_match_counterexample`).
* **Intended-domain non-vacuity**: simultaneous witness at `a = 2`, `M = 2`, `θ = ![0, π]`.
-/

@[expose] public section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace ENNReal

namespace Papers.arxiv_2508_03554

noncomputable section

/-! ### Section 7 discrete boundary equations `(B₁)`–`(B₆)` -/

/-- Discrete outer right-edge boundary identity `(B₁)` for `multiCoeffA₁`, `multiCoeffA₂`. -/
theorem multiCoeff_B1 {a μ : ℝ} {M : ℕ} (hM : 0 < M) {θ g : Fin M → ℝ} (ha : 0 < a)
    (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hIm : ∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a) :
    μ = multiCoeffA₂ a (g ⟨0, hM⟩) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ 0 < l.val),
        multiCoeffA₁ a (g l) * Real.sin ((2 * Real.pi - θ l) * (spiralParamA a).im) *
          Real.exp ((θ l - 2 * Real.pi) * (spiralParamA a).re) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ 0 < l.val),
        multiCoeffA₂ a (g l) * Real.cos ((2 * Real.pi - θ l) * (spiralParamA a).im) *
          Real.exp ((θ l - 2 * Real.pi) * (spiralParamA a).re) := by
  have hb := multiCoeff_B4 ha hIm ⟨0, hM⟩
  rw [hθ₀, zero_mul, Real.exp_zero, mul_one] at hb
  have hm0_not : ¬ (⟨0, hM⟩ : Fin M) < ⟨0, hM⟩ := lt_irrefl _
  have hsplit : ∀ f : Fin M → ℝ,
      ∑ l : Fin M, f l = f ⟨0, hM⟩ + ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ 0 < l.val), f l :=
    fun f ↦ by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin M ↦ 0 < l.val) f).symm
      have hzero : Finset.univ.filter (fun l : Fin M ↦ ¬ 0 < l.val) = {⟨0, hM⟩} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ by subst h; rfl⟩
      rw [hpart, hzero, Finset.sum_singleton, add_comm]
  rw [hb, hsplit (fun l : Fin M ↦ _), hsplit (fun l : Fin M ↦ _)]
  simp only [hm0_not, ↓reduceIte, hθ₀, zero_add, sub_self, zero_mul, Real.sin_zero, Real.cos_zero,
    mul_zero, mul_one, Real.exp_zero]
  have hf1 : ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ 0 < l.val),
      multiCoeffA₁ a (g l) *
        Real.sin (((if (⟨0, hM⟩ : Fin M) < l then 2 * Real.pi else 0) + 0 - θ l) *
          (spiralParamA a).im) *
        Real.exp ((θ l - if (⟨0, hM⟩ : Fin M) < l then 2 * Real.pi else 0) *
          (spiralParamA a).re) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ 0 < l.val),
        multiCoeffA₁ a (g l) * Real.sin ((2 * Real.pi - θ l) * (spiralParamA a).im) *
          Real.exp ((θ l - 2 * Real.pi) * (spiralParamA a).re) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : (⟨0, hM⟩ : Fin M) < l := Fin.lt_def.mpr (Finset.mem_filter.mp hl).2
    simp only [hlt, ↓reduceIte, add_zero]
  have hf2 : ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ 0 < l.val),
      multiCoeffA₂ a (g l) *
        Real.cos (((if (⟨0, hM⟩ : Fin M) < l then 2 * Real.pi else 0) + 0 - θ l) *
          (spiralParamA a).im) *
        Real.exp ((θ l - if (⟨0, hM⟩ : Fin M) < l then 2 * Real.pi else 0) *
          (spiralParamA a).re) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ 0 < l.val),
        multiCoeffA₂ a (g l) * Real.cos ((2 * Real.pi - θ l) * (spiralParamA a).im) *
          Real.exp ((θ l - 2 * Real.pi) * (spiralParamA a).re) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : (⟨0, hM⟩ : Fin M) < l := Fin.lt_def.mpr (Finset.mem_filter.mp hl).2
    simp only [hlt, ↓reduceIte, add_zero]
  rw [hf1, hf2]; ring

/-- Discrete outer left-edge boundary identity `(B₂)` for `multiCoeffA₁`, `multiCoeffA₂`. -/
theorem multiCoeff_B2 {a μ : ℝ} {M : ℕ} (hM : 0 < M) {θ g : Fin M → ℝ} (ha : 0 < a)
    (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hIm : ∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a) :
    μ * Real.exp (2 * Real.pi * (spiralParamA a).re) =
      ∑ l : Fin M, multiCoeffA₁ a (g l) *
          Real.sin ((2 * Real.pi - θ l) * (spiralParamA a).im) *
          Real.exp (θ l * (spiralParamA a).re) +
        ∑ l : Fin M, multiCoeffA₂ a (g l) *
          Real.cos ((2 * Real.pi - θ l) * (spiralParamA a).im) *
          Real.exp (θ l * (spiralParamA a).re) := by
  have : NeZero M := ⟨hM.ne'⟩
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  have hb := multiStripBranchVel_re_outer_left_of_imCond ha hθ₀ hIm 0
  rw [show Real.exp (2 * a * (0 - 2 * Real.pi / (1 + a ^ 2))) =
    Real.exp (2 * Real.pi * (spiralParamA a).re) by rw [spiralParamA_re]; congr 1; ring] at hb
  rw [← hb, multiStripBranchVel_re, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hnot : ¬ mLast < l := by simp only [mLast, Fin.lt_def]; omega
  simp only [mLast, hnot, ↓reduceIte]
  have hpt : (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) + (0 : ℝ) * Complex.I) =
      ((-2 * Real.pi * a / (1 + a ^ 2) : ℝ) : ℂ) := by
    push_cast; simp
  have hre_pt : (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) + (0 : ℝ) * Complex.I).re =
      -2 * Real.pi * a / (1 + a ^ 2) := by
    rw [hpt, Complex.ofReal_re]
  have him_pt :
      (-2 * (Real.pi : ℂ) * (a : ℂ) / (1 + (a : ℂ) ^ 2) + (0 : ℝ) * Complex.I).im = 0 := by
    rw [hpt, Complex.ofReal_im]
  have hphase : 2 * a * (-2 * Real.pi * a / (1 + a ^ 2)) - θ l * (spiralParamA a).im =
      (2 * Real.pi - θ l) * (spiralParamA a).im := by
    rw [spiralParamA_im]; ring
  rw [multiStripAmpR_def, multiStripPhase_def, him_pt, hre_pt]
  simp only [mul_zero, zero_add, add_zero, hphase]
  ring

/-- Discrete boundary identity `(B₃)` (and `\eqref{eq-z-zero}` for `m = 0`). -/
theorem multiCoeff_B3 (a : ℝ) {M : ℕ} (g : Fin M → ℝ) (m : Fin M) :
    multiCoeffA₂ a (g m) =
      (multiCoeffA₁ a (g m) * Real.sin (2 * Real.pi * (spiralParamA a).im) +
          multiCoeffA₂ a (g m) * Real.cos (2 * Real.pi * (spiralParamA a).im)) *
        Real.exp (-2 * Real.pi * (spiralParamA a).re) :=
  multiCoeff_boundary_rel a (g m)

/-- Discrete tangential-jump identity `(B₅)` (for `m = 0`) and `(B₆)` (for `1 ≤ m`). -/
theorem multiCoeff_B5_B6 (a : ℝ) {M : ℕ} (g : Fin M → ℝ) (m : Fin M) :
    2 * a * g m =
      multiCoeffA₂ a (g m) * Real.sin (2 * Real.pi * (spiralParamA a).im) *
          Real.exp (-2 * Real.pi * (spiralParamA a).re) +
        multiCoeffA₁ a (g m) *
          (1 - Real.cos (2 * Real.pi * (spiralParamA a).im) *
            Real.exp (-2 * Real.pi * (spiralParamA a).re)) := by
  linarith [multiCoeff_jump_rel a (g m)]

/-! ### Theorem 6.2: multi-spiral uniqueness -/

/-- Strip-frame uniqueness for Theorem 6.2: if `w₁, w₂` solve the `M`-spiral weak divergence,
weak curl, one-sided limit, velocity-matching, and `O(|z|)` origin decay conditions, then their
conformal strip transforms coincide on the slit strip `multiStrip a θ`. -/
theorem multiStripVel_unique {a μ : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w₁ w₂ : ℂ → ℂ}
    (hdiv₁ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₁)
    (hdiv₂ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₂)
    (hcurl₁ : IsWeakMultiSpiralCurl a θ g w₁)
    (hcurl₂ : IsWeakMultiSpiralCurl a θ g w₂)
    (hlim₁ : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w₁)
    (hlim₂ : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w₂)
    (hvel₁ : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w₁)
    (hvel₂ : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w₂)
    (hbigO₁ : w₁ =O[𝓝[multiSpiralComplement a θ] 0] id)
    (hbigO₂ : w₂ =O[𝓝[multiSpiralComplement a θ] 0] id) :
    EqOn (stripTransformVel a w₁) (stripTransformVel a w₂) (multiStrip a θ) := by
  have hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi := fun m ↦
    ⟨by rw [← hθ₀]; exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.val)), hθ_lt m⟩
  obtain ⟨W₁, hW₁_c, hW₁_eq, _, hW₁_int, hW₁_ext⟩ :=
    multi_strip_boundary_eqs_of_weak ha hM hθ₀ hmono hθ_lt hdiv₁ hcurl₁ hlim₁ hvel₁
  obtain ⟨W₂, hW₂_c, hW₂_eq, _, hW₂_int, hW₂_ext⟩ :=
    multi_strip_boundary_eqs_of_weak ha hM hθ₀ hmono hθ_lt hdiv₂ hcurl₂ hlim₂ hvel₂
  have hanti₁ := (differentiableOn_conj_of_weakDivCurl_multi ha hM hθ₀ hθ_range hlim₁.1 hdiv₁
    hcurl₁).2
  have hanti₂ := (differentiableOn_conj_of_weakDivCurl_multi ha hM hθ₀ hθ_range hlim₂.1 hdiv₂
    hcurl₂).2
  have hd₁ := (uniform_decay_stripTransformVel_multi ha hM hθ₀ hθ_range hbigO₁).2
  have hd₂ := (uniform_decay_stripTransformVel_multi ha hM hθ₀ hθ_range hbigO₂).2
  have hzeq : ∀ (m : Fin M) {z : ℂ}, z ∈ stripLine a (θ m) →
      z = -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := fun m z hz ↦ by
    apply Complex.ext
    · rw [mem_stripLine_iff.mp hz, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring
    · rw [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.I_re]
      ring
  exact multiStrip_antiholomorphic_unique ha hM hθ₀ hmono hθ_lt μ g hanti₁ hanti₂
    hW₁_c hW₂_c hW₁_eq hW₂_eq
    (fun m hm {z} hz ↦ by
      have h := hW₁_int m hm z.im; rw [← hzeq m hz] at h; exact ⟨h.1, h.2.1⟩)
    (fun m hm {z} hz ↦ by
      have h := hW₂_int m hm z.im; rw [← hzeq m hz] at h; exact ⟨h.1, h.2.1⟩)
    (fun m hm {z} hz ↦ by
      have h := hW₁_int m hm z.im; rw [← hzeq m hz] at h; exact h.2.2)
    (fun m hm {z} hz ↦ by
      have h := hW₂_int m hm z.im; rw [← hzeq m hz] at h; exact h.2.2)
    (fun y ↦ ⟨(hW₁_ext y).1, (hW₁_ext y).2.1⟩) (fun y ↦ ⟨(hW₂_ext y).1, (hW₂_ext y).2.1⟩)
    (fun y ↦ (hW₁_ext y).2.2) (fun y ↦ (hW₂_ext y).2.2) hd₁ hd₂

/-- **Theorem 6.2 (`\label{th-spiral-unique}`, `\eqref{curl-form}`)**: any two weakly
divergence-free velocity fields `w₁, w₂` on `ℂ` with vorticity `∑ k, γ_k dμH[1]|_{Σ_k}`,
continuous on `multiSpiralComplement a θ` with one-sided limits on `multiSpiral a θ`,
satisfying velocity matching `\eqref{vel_match-m}` and `O(|z|)` decay near `0`, coincide on
`multiSpiralComplement a θ`. -/
theorem multiSpiral_uniqueness {a μ : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w₁ w₂ : ℂ → ℂ}
    (hdiv₁ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₁)
    (hdiv₂ : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w₂)
    (hcurl₁ : IsWeakMultiSpiralCurl a θ g w₁)
    (hcurl₂ : IsWeakMultiSpiralCurl a θ g w₂)
    (hlim₁ : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w₁)
    (hlim₂ : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w₂)
    (hvel₁ : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w₁)
    (hvel₂ : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w₂)
    (hbigO₁ : w₁ =O[𝓝[multiSpiralComplement a θ] 0] id)
    (hbigO₂ : w₂ =O[𝓝[multiSpiralComplement a θ] 0] id) :
    EqOn w₁ w₂ (multiSpiralComplement a θ) := by
  have hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi := fun m ↦
    ⟨by rw [← hθ₀]; exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.val)), hθ_lt m⟩
  have hstrip := multiStripVel_unique ha hM hθ₀ hmono hθ_lt hdiv₁ hdiv₂ hcurl₁ hcurl₂
    hlim₁ hlim₂ hvel₁ hvel₂ hbigO₁ hbigO₂
  have hbij := bijOn_spiralToStripMap_multiSpiralComplement ha hM hθ₀ hθ_range
  intro z hz
  have hmem : spiralToStripMap a z ∈ multiStrip a θ := hbij.mapsTo hz
  have heq := hstrip hmem
  simp only [stripTransformVel_def, stripToSpiralMap_spiralToStripMap_of_ne_zero a hz.1] at heq
  exact mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a _))
    heq

/-! ### Converse PDE verification for `ckoMultiVelocity`, Prop. 7.1, and Thm. 8.2 -/

/-- Converse PDE verification for CKO's multi-spiral velocity field `ckoMultiVelocity a θ g`:
it solves weak divergence-freeness, weak `μH[1]` multi-spiral curl, one-sided limits, normal
continuity, branchwise tangential jumps, and `O(|z|)` decay unconditionally; and under the
imaginary discrete pressure condition `∑ k, (B_{mk}).im g_k = -μ / a` (in particular
`multiPressureDiscCond a μ θ g`), it also satisfies `IsSpiralVelocityMatching a μ`. -/
theorem ckoMultiVelocity_solves_pde {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (g : Fin M → ℝ) (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) :
    LocallyIntegrable (ckoMultiVelocity a θ g) volume ∧
      ckoMultiVelocity a θ g =O[𝓝[multiSpiralComplement a θ] 0] id ∧
      HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ)
        (ckoMultiVelocity a θ g) ∧
      HasSpiralNormalContinuity a (multiSpiralComplement a θ) (multiSpiral a θ)
        (ckoMultiVelocity a θ g) ∧
      (∀ m : Fin M, HasSpiralTangentialJump a (g m) (multiSpiralComplement a θ)
        (Set.range (spiralCurve a (θ m))) (ckoMultiVelocity a θ g)) ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (ckoMultiVelocity a θ g) ∧
      IsWeakMultiSpiralCurl a θ g (ckoMultiVelocity a θ g) ∧
      (∀ μ : ℝ, (∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a) →
        IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ)
          (ckoMultiVelocity a θ g)) := by
  have : NeZero M := ⟨hM.ne'⟩
  let B := multiStripBranchVel a θ g
  have hB_holo : ∀ m : Fin M, Differentiable ℂ (starRingEnd ℂ ∘ B m) :=
    differentiable_conj_multiStripBranchVel a θ g
  have hB_cont : ∀ m : Fin M, Continuous (B m) := fun m ↦
    (Complex.continuous_conj.comp (hB_holo m).continuous).congr fun _ ↦ Complex.conj_conj _
  have hB_eq : ∀ m : Fin M,
      EqOn (B m) (stripTransformVel a (ckoMultiVelocity a θ g)) (multiSubStrip a θ m) :=
    fun m ζ hζ ↦ by
      rw [stripTransformVel_def,
        ckoMultiVelocity_stripToSpiralMap_mul_conj_deriv_branch ha hM g hθ₀ hmono hθ_lt hζ]
  let C₀ : Fin M → ℝ := fun m ↦
    (multiStripBranchVel_decay_uniform a θ g m).choose
  have hC₀_spec : ∀ m : Fin M, 0 ≤ C₀ m ∧ ∀ x y : ℝ, x ∈ Icc (-2 * Real.pi * a / (1 + a ^ 2)) 0 →
      ‖B m ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₀ m * Real.exp (2 * a * y) :=
    fun m ↦ (multiStripBranchVel_decay_uniform a θ g m).choose_spec
  let C : ℝ := ∑ m : Fin M, C₀ m
  have hC : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ (hC₀_spec m).1
  have hx_sub : ∀ (m : Fin M) {x : ℝ},
      x ∈ Icc (stripAxisBound a θ (m.val + 1)) (stripAxisBound a θ m.val) →
      x ∈ Icc (-2 * Real.pi * a / (1 + a ^ 2)) 0 := fun m x hx ↦ by
    have hlow : -2 * Real.pi * a / (1 + a ^ 2) ≤ stripAxisBound a θ (m.val + 1) := by
      have hW : -2 * Real.pi * a / (1 + a ^ 2) = stripAxisBound a θ M := by
        rw [stripAxisBound_of_le a θ le_rfl, spiralStripWidth_def]; ring
      rw [hW]
      rcases eq_or_lt_of_le (show m.val + 1 ≤ M from m.isLt) with heq | hlt
      · rw [heq]
      · exact (stripAxisBound_lt_of_lt ha hmono hθ_lt hlt le_rfl).le
    have hhi : stripAxisBound a θ m.val ≤ 0 := by
      rw [stripAxisBound_of_lt a θ m.isLt]
      have hθm : 0 ≤ θ m := by rw [← hθ₀]; exact hmono.monotone (Fin.zero_le m)
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg ha.le hθm) (by positivity))
    exact ⟨hlow.trans hx.1, hx.2.trans hhi⟩
  have hB_bound : ∃ C ≥ 0, ∀ (m : Fin M) (x : ℝ),
      x ∈ Icc (stripAxisBound a θ (m.val + 1)) (stripAxisBound a θ m.val) → ∀ y : ℝ,
      ‖B m ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (2 * a * y) := by
    refine ⟨C, hC, fun m x hx y ↦ ?_⟩
    have hle := (hC₀_spec m).2 x y (hx_sub m hx)
    have hC_m : C₀ m ≤ C :=
      Finset.single_le_sum (fun k _ ↦ (hC₀_spec k).1) (Finset.mem_univ m)
    exact hle.trans (mul_le_mul_of_nonneg_right hC_m (Real.exp_pos _).le)
  have hB_int : ∀ (m : Fin M) (hm : 0 < m.val) (y : ℝ),
      let mPrev : Fin M := ⟨m.val - 1, lt_trans (Nat.sub_lt hm zero_lt_one) m.isLt⟩
      let ζ : ℂ := -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
      (B mPrev ζ).re = (B m ζ).re ∧
        (B mPrev ζ).im - (B m ζ).im = 2 * a * g m * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) :=
    fun m hm y ↦ by
      intro mPrev ζ
      have hsucc : mPrev.val + 1 = m.val := Nat.sub_add_cancel hm
      have hζ_eq : ζ = -a * θ m / (1 + a ^ 2) + y * Complex.I := by
        dsimp [ζ]; push_cast; ring
      rw [hζ_eq]
      exact ⟨(multiStripBranchVel_re_cont a θ g hsucc y).symm,
        multiStripBranchVel_im_jump a θ g hsucc y⟩
  have hB_per : ∀ y : ℝ,
      let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      let ζ_per : ℂ := -(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I
      (B mLast ζ_per).re = (B ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re ∧
        (B mLast ζ_per).im - (B ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im =
          2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y) := fun y ↦ by
    intro mLast ζ_per
    have hζ_eq : ζ_per = -2 * Real.pi * a / (1 + a ^ 2) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
      dsimp [ζ_per]; rw [spiralStripWidth_def]; congr 1; push_cast; ring
    have hζ_eq_j : ζ_per = -2 * Real.pi * a / (1 + a ^ 2) +
        (y + 2 * Real.pi / (1 + a ^ 2)) * Complex.I := by
      dsimp [ζ_per]; rw [spiralStripWidth_def]; push_cast; ring
    have hrel := multiStripBranchVel_re_outer_rel a g hθ₀ (y + 2 * Real.pi / (1 + a ^ 2))
    have hshift : (B 0 ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) * Complex.I)).re *
        Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) =
        (B ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re := by
      have h0 : (0 : Fin M) = ⟨0, hM⟩ := rfl
      rw [h0]
      simp only [B, multiStripBranchVel_re, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hre_0 : ∀ t : ℝ, ((t : ℂ) * Complex.I).re = 0 := fun t ↦ by simp
      have him_0 : ∀ t : ℝ, ((t : ℂ) * Complex.I).im = t := fun t ↦ by simp
      have hden_ne : 1 + a ^ 2 ≠ 0 := by positivity
      have hexp_s : Real.exp (multiStripAmpR a (θ l)
            (if (⟨0, hM⟩ : Fin M) < l then -(1 : ℝ) else 0)
            ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) * Complex.I)) *
          Real.exp (-4 * Real.pi * a / (1 + a ^ 2)) =
          Real.exp (multiStripAmpR a (θ l)
            (if (⟨0, hM⟩ : Fin M) < l then -(1 : ℝ) else 0) ((y : ℂ) * Complex.I)) := by
        rw [← Real.exp_add, multiStripAmpR_def, multiStripAmpR_def, him_0, him_0]
        congr 1; field_simp [hden_ne]; ring
      have hph_s : multiStripPhase a (θ l)
            (if (⟨0, hM⟩ : Fin M) < l then -(1 : ℝ) else 0)
            ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) * Complex.I) =
          multiStripPhase a (θ l)
            (if (⟨0, hM⟩ : Fin M) < l then -(1 : ℝ) else 0) ((y : ℂ) * Complex.I) := by
        rw [multiStripPhase_def, multiStripPhase_def, hre_0, hre_0]
      rw [hph_s, ← hexp_s]; ring
    have him_j := multiStripBranchVel_im_outer_jump a g hθ₀ y
    refine ⟨?_, ?_⟩
    · rw [hζ_eq]; exact hrel.trans hshift
    · rw [hζ_eq_j]; exact him_j
  have hpde := converse_multi_spiral_pde ha hM hθ₀ hmono hθ_lt (fun m ↦ (hB_cont m).continuousOn)
    (fun m ↦ (hB_holo m).differentiableOn) hB_eq hB_bound hB_int hB_per
  have hnorm := hasSpiralNormalContinuity_of_weak_multi ha hM hθ₀ hmono hθ_lt hpde.2.2.2.1
    hpde.2.2.2.2 hpde.2.2.1
  have htan := hasSpiralTangentialJump_of_weak_multi ha hM hθ₀ hmono hθ_lt hpde.2.2.2.1
    hpde.2.2.2.2 hpde.2.2.1
  refine ⟨hpde.1, hpde.2.1, hpde.2.2.1, hnorm, htan, hpde.2.2.2.1, hpde.2.2.2.2, fun μ hIm ↦ ?_⟩
  exact converse_multi_spiral_velocity_matching ha hM hθ₀ hmono hθ_lt
    (fun m ↦ (hB_cont m).continuousOn) hB_eq hnorm fun m y ↦ by
      have hl := multiStripBranchVel_re_on_line_of_imCond ha hIm m y
      rwa [show -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        -a * θ m / (1 + a ^ 2) + y * Complex.I by push_cast; ring]

/-- **Proposition 7.1 (`\label{prop-form}`, repaired)**: under `0 < a`, `0 < M`, `θ 0 = 0`,
`StrictMono θ`, `∀ m, θ m < 2π`, the imaginary discrete pressure condition
`∑ k, (B_{mk}).im g_k = -μ / a`, and velocity matching `\eqref{vel_match-m}`, the strip transform of
`w` equals `multiStripVel a θ g` on `multiStrip a θ` and `multiStripBranchVel a θ g m` on each
`multiSubStrip a θ m`. -/
theorem multiSpiral_eq_multiStripVel {a μ : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi)
    (hIm : ∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a)
    {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hvel : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hbigO : w =O[𝓝[multiSpiralComplement a θ] 0] id) :
    EqOn (stripTransformVel a w) (multiStripVel a θ g) (multiStrip a θ) ∧
      ∀ m : Fin M, EqOn (stripTransformVel a w) (multiStripBranchVel a θ g m)
        (multiSubStrip a θ m) := by
  have hcko := ckoMultiVelocity_solves_pde ha hM g hθ₀ hmono hθ_lt
  have hstrip := multiStripVel_unique ha hM hθ₀ hmono hθ_lt hdiv hcko.2.2.2.2.2.1 hcurl
    hcko.2.2.2.2.2.2.1 hlim hcko.2.2.1 hvel (hcko.2.2.2.2.2.2.2 μ hIm) hbigO hcko.2.1
  have heq_vel : EqOn (stripTransformVel a w) (multiStripVel a θ g) (multiStrip a θ) :=
    fun ζ hζ ↦ by
      rw [hstrip hζ, stripTransformVel_def,
        ckoMultiVelocity_stripToSpiralMap_mul_conj_deriv ha hM g hθ₀ hmono hθ_lt hζ]
  refine ⟨heq_vel, fun m ζ hζ ↦ ?_⟩
  have hmulti : ζ ∈ multiStrip a θ := by
    rw [multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt]; exact mem_iUnion.mpr ⟨m, hζ⟩
  rw [heq_vel hmulti, multiStripVel_eq_branch_of_mem_multiSubStrip ha hM g hθ₀ hmono hθ_lt hζ]

/-- **Theorem 8.2 (`\label{th_wiele_spiral}`, repaired)**: under the multi-spiral weak PDE,
velocity matching `\eqref{vel_match-m}`, `O(|z|)` decay, and the imaginary discrete pressure
condition (in particular `multiPressureDiscCond a μ θ g`), `w` equals `ckoMultiVelocity a θ g` on
`multiSpiralComplement a θ` and `(w z)* = Φ'(z)` for `Φ = ckoMultiPotential a θ g`. -/
theorem multiSpiral_eq_cko {a μ : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi)
    (hIm : ∀ m : Fin M, ∑ k : Fin M, (multiMatrixB a θ m k).im * g k = -μ / a)
    {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hvel : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hbigO : w =O[𝓝[multiSpiralComplement a θ] 0] id) :
    EqOn w (ckoMultiVelocity a θ g) (multiSpiralComplement a θ) ∧
      (∀ z ∈ multiSpiralComplement a θ,
        HasDerivAt (ckoMultiPotential a θ g) (starRingEnd ℂ (w z)) z) ∧
      (∀ ζ ∈ multiStrip a θ,
        ckoMultiPotential a θ g (stripToSpiralMap a ζ) = multiStripPotential a θ g ζ) := by
  have hcko := ckoMultiVelocity_solves_pde ha hM g hθ₀ hmono hθ_lt
  have hw_eq := multiSpiral_uniqueness ha hM hθ₀ hmono hθ_lt hdiv hcko.2.2.2.2.2.1 hcurl
    hcko.2.2.2.2.2.2.1 hlim hcko.2.2.1 hvel (hcko.2.2.2.2.2.2.2 μ hIm) hbigO hcko.2.1
  refine ⟨hw_eq, fun z hz ↦ ?_, fun ζ hζ ↦
    ckoMultiPotential_stripToSpiralMap ha hM g hθ₀ hmono hθ_lt hζ⟩
  rw [hw_eq hz]
  exact hasDerivAt_ckoMultiPotential ha hM g hθ₀ hmono hθ_lt hz

/-- Corollaries of `multiSpiral_eq_multiStripVel` and `multiSpiral_eq_cko` assuming the full
complex discrete system `multiPressureDiscCond a μ θ g` (`\eqref{eq-disc2}`). -/
theorem multiSpiral_eq_cko_of_discCond {a μ : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi)
    (hdisc : multiPressureDiscCond a μ θ g) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hvel : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hbigO : w =O[𝓝[multiSpiralComplement a θ] 0] id) :
    EqOn (stripTransformVel a w) (multiStripVel a θ g) (multiStrip a θ) ∧
      EqOn w (ckoMultiVelocity a θ g) (multiSpiralComplement a θ) :=
  ⟨(multiSpiral_eq_multiStripVel ha hM hθ₀ hmono hθ_lt
      (multiPressureDiscCond_im ha hdisc) hdiv hcurl hlim hvel hbigO).1,
    (multiSpiral_eq_cko ha hM hθ₀ hmono hθ_lt
      (multiPressureDiscCond_im ha hdisc) hdiv hcurl hlim hvel hbigO).1⟩

/-! ### Errata counterexamples and multi-spiral intended-domain non-vacuity -/

/-- **Erratum counterexample (Prop. 7.1 & Thm. 8.2 missing `\eqref{vel_match-m}`)**: at `a = 2`,
`M = 2`, `θ = ![0, π]`, `g = ![multiWitnessTwoGVal, multiWitnessTwoGVal]`, `μ = multiWitnessTwoMu`,
`w = ckoMultiVelocity 2 θ g + starRingEnd ℂ` satisfies `multiPressureDiscCond`, weak
divergence-freeness, weak multi-spiral curl, one-sided limits, normal continuity, tangential jumps,
and `O(|z|)` decay, yet differs from `multiStripVel 2 θ g` on `multiStrip 2 θ` and from
`ckoMultiVelocity 2 θ g` on `multiSpiralComplement 2 θ`. -/
theorem multiSpiral_missing_vel_match_counterexample :
    let a : ℝ := 2
    let M : ℕ := 2
    let θ : Fin M → ℝ := ![0, Real.pi]
    let g : Fin M → ℝ := ![multiWitnessTwoGVal, multiWitnessTwoGVal]
    let μ : ℝ := multiWitnessTwoMu
    let w : ℂ → ℂ := ckoMultiVelocity a θ g + (starRingEnd ℂ : ℂ → ℂ)
    let ζ₀ : ℂ := -((spiralStripWidth a / 4 : ℝ) : ℂ)
    let z₀ : ℂ := stripToSpiralMap a ζ₀
    ζ₀ ∈ multiStrip a θ ∧
      z₀ ∈ multiSpiralComplement a θ ∧
      multiPressureDiscCond a μ θ g ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakMultiSpiralCurl a θ g w ∧
      HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w ∧
      HasSpiralNormalContinuity a (multiSpiralComplement a θ) (multiSpiral a θ) w ∧
      (∀ m : Fin M, HasSpiralTangentialJump a (g m) (multiSpiralComplement a θ)
        (Set.range (spiralCurve a (θ m))) w) ∧
      w =O[𝓝[multiSpiralComplement a θ] 0] id ∧
      stripTransformVel a w ζ₀ ≠ multiStripVel a θ g ζ₀ ∧
      w z₀ ≠ ckoMultiVelocity a θ g z₀ := by
  intro a M θ g μ w ζ₀ z₀
  obtain ⟨ha, hmu_pos, hg_pos, hθ0, hmono, hθ_lt, hg_ne, hdisc⟩ := multiSpiral_witness_a_two
  have hcko := ckoMultiVelocity_solves_pde ha (by norm_num : 0 < M) g hθ0 hmono hθ_lt
  have hF := differentiable_conj_starRingEnd_and_map_zero
  have hpert := antiholomorphic_add_preserves_multi_spiral ha (by norm_num : 0 < M)
    hθ0 hmono hθ_lt hcko.2.2.2.2.2.1 hcko.2.2.2.2.2.2.1 hcko.2.2.1 hcko.2.1 hF.1 hF.2
  have hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi := fun m ↦
    ⟨by rw [← hθ0]; exact hmono.monotone (Fin.zero_le m), hθ_lt m⟩
  have hζ₀_sub : ζ₀ ∈ multiSubStrip a θ 0 := by
    rw [mem_multiSubStrip_iff]
    change stripAxisBound a θ 1 < ζ₀.re ∧ ζ₀.re < stripAxisBound a θ 0
    rw [stripAxisBound_of_lt a θ (by norm_num : (0 : ℕ) < M),
      stripAxisBound_of_lt a θ (by norm_num : (1 : ℕ) < M)]
    have hθ1 : θ ⟨1, by norm_num⟩ = Real.pi := rfl
    have hθ0' : θ ⟨0, by norm_num⟩ = 0 := rfl
    have hW_eq : spiralStripWidth a / 4 = Real.pi * a / (2 * (1 + a ^ 2)) := by
      rw [spiralStripWidth_def]; ring
    have hζ₀_re : ζ₀.re = -(spiralStripWidth a / 4) := by
      simp [ζ₀]
    rw [hζ₀_re, hθ0', hθ1, hW_eq]; norm_num [a]; constructor <;> linarith [Real.pi_pos]
  have hζ₀_multi : ζ₀ ∈ multiStrip a θ := by
    rw [multiStrip_eq_iUnion_multiSubStrip ha (by norm_num : 0 < M) hθ0 hmono hθ_lt]
    exact mem_iUnion.mpr ⟨0, hζ₀_sub⟩
  have hz₀_multi : z₀ ∈ multiSpiralComplement a θ :=
    (bijOn_stripToSpiralMap_multiStrip ha (by norm_num : 0 < M) hθ0 hθ_range).mapsTo hζ₀_multi
  have hconj_ne : (starRingEnd ℂ : ℂ → ℂ) z₀ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz₀_multi.1
  have hd_ne : starRingEnd ℂ (deriv (stripToSpiralMap a) ζ₀) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (deriv_stripToSpiralMap_ne_zero a ζ₀)
  have hst_ne : stripTransformVel a w ζ₀ ≠ multiStripVel a θ g ζ₀ := by
    dsimp [w]
    rw [stripTransformVel_def, Pi.add_apply, add_mul,
      ckoMultiVelocity_stripToSpiralMap_mul_conj_deriv ha (by norm_num : 0 < M) g hθ0 hmono
        hθ_lt hζ₀_multi]
    exact fun heq ↦ mul_ne_zero hconj_ne hd_ne (add_eq_left.mp heq)
  have hw_ne : w z₀ ≠ ckoMultiVelocity a θ g z₀ := by
    dsimp [w]; exact fun heq ↦ hconj_ne (add_eq_left.mp heq)
  exact ⟨hζ₀_multi, hz₀_multi, hdisc, hpert.1, hpert.2.1, hpert.2.2.1, hpert.2.2.2.1,
    hpert.2.2.2.2.1, hpert.2.2.2.2.2, hst_ne, hw_ne⟩

/-- Multi-spiral antiholomorphic perturbation preservation and holomorphic counterexamples
(`z ↦ z` and `z ↦ i z`) evaluated on `ckoMultiVelocity`. -/
theorem multiSpiral_perturbation_dichotomy :
    let a : ℝ := 2
    let M : ℕ := 2
    let θ : Fin M → ℝ := ![0, Real.pi]
    let g : Fin M → ℝ := ![multiWitnessTwoGVal, multiWitnessTwoGVal]
    let w : ℂ → ℂ := ckoMultiVelocity a θ g
    (TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + (starRingEnd ℂ : ℂ → ℂ)) ∧
      IsWeakMultiSpiralCurl a θ g (w + (starRingEnd ℂ : ℂ → ℂ)) ∧
      (w + (starRingEnd ℂ : ℂ → ℂ)) =O[𝓝[multiSpiralComplement a θ] 0] id) ∧
    ¬ TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + id) ∧
    ¬ IsWeakMultiSpiralCurl a θ g (fun z ↦ w z + Complex.I * z) := by
  intro a M θ g w
  obtain ⟨ha, _, _, hθ0, hmono, hθ_lt, _, _⟩ := multiSpiral_witness_a_two
  have hcko := ckoMultiVelocity_solves_pde ha (by norm_num : 0 < M) g hθ0 hmono hθ_lt
  have hF := differentiable_conj_starRingEnd_and_map_zero
  have hpert := antiholomorphic_add_preserves_multi_spiral ha (by norm_num : 0 < M)
    hθ0 hmono hθ_lt hcko.2.2.2.2.2.1 hcko.2.2.2.2.2.2.1 hcko.2.2.1 hcko.2.1 hF.1 hF.2
  exact ⟨⟨hpert.1, hpert.2.1, hpert.2.2.2.2.2⟩,
    not_isWeakDivergenceFreeOn_add_id.2.2 hcko.2.2.2.2.2.1,
    not_isWeakMultiSpiralCurl_add_I_mul_id hcko.2.2.2.2.2.2.1⟩

/-- Simultaneous intended-domain non-vacuity witness for Theorem 6.2 (`th-spiral-unique`),
Proposition 7.1 (`prop-form`), and Theorem 8.2 (`th_wiele_spiral`) at `a = 2`, `M = 2`,
`θ = ![0, π]`, `μ = multiWitnessTwoMu > 0`, `g = ![multiWitnessTwoGVal, multiWitnessTwoGVal]`. -/
theorem multiSpiral_intended_domain_witness :
    let a : ℝ := 2
    let M : ℕ := 2
    let θ : Fin M → ℝ := ![0, Real.pi]
    let g : Fin M → ℝ := ![multiWitnessTwoGVal, multiWitnessTwoGVal]
    let μ : ℝ := multiWitnessTwoMu
    let w : ℂ → ℂ := ckoMultiVelocity a θ g
    0 < a ∧ 0 < μ ∧ (∀ k : Fin M, 0 < g k) ∧ θ 0 = 0 ∧ StrictMono θ ∧
      (∀ k : Fin M, θ k < 2 * Real.pi) ∧
      multiPressureDiscCond a μ θ g ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakMultiSpiralCurl a θ g w ∧
      HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w ∧
      IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w ∧
      w =O[𝓝[multiSpiralComplement a θ] 0] id ∧
      EqOn (stripTransformVel a w) (multiStripVel a θ g) (multiStrip a θ) := by
  intro a M θ g μ w
  obtain ⟨ha, hmu_pos, hg_pos, hθ0, hmono, hθ_lt, _, hdisc⟩ := multiSpiral_witness_a_two
  have hcko := ckoMultiVelocity_solves_pde ha (by norm_num : 0 < M) g hθ0 hmono hθ_lt
  have hvel := hcko.2.2.2.2.2.2.2 μ (multiPressureDiscCond_im ha hdisc)
  have heq := multiSpiral_eq_cko_of_discCond ha (by norm_num : 0 < M) hθ0 hmono hθ_lt hdisc
    hcko.2.2.2.2.2.1 hcko.2.2.2.2.2.2.1 hcko.2.2.1 hvel hcko.2.1
  exact ⟨ha, hmu_pos, fun k ↦ by fin_cases k <;> exact hg_pos, hθ0, hmono, hθ_lt, hdisc,
    hcko.2.2.2.2.2.1, hcko.2.2.2.2.2.2.1, hcko.2.2.1, hvel, hcko.2.1, heq.1⟩

end

end Papers.arxiv_2508_03554
