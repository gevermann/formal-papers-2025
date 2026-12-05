module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ExteriorConformal
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_23343.ApproxMethod
public import Papers.arxiv_2511_23343.BaseCollar
public import Papers.arxiv_2511_23343.Parameters
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Complex.SubharmonicGluing.Puncture
import PaperLib.Analysis.Complex.SubharmonicGluing.Radial
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Subharmonic Base Weights and `prop:sh_u1` (`arXiv:2511.23343v1`, Section 4.2)

Subharmonic outer-weight gluing (`exists_glued_outer_weight`), smooth radial base weight
`baseSmoothWeight`, errata counterexamples (`prop_sh_u1_superharmonic_disproof` and
`base_u1_tau1_growth_disproof`), and the repaired Proposition 4.4 (`prop_sh_u1`) for
Adi Glücksam and Leticia Pardo-Simón, *"Simply Connected Wandering Domains of Small Order
Entire Functions"* (`arXiv:2511.23343v1`), proved under standard Lean axioms.

## Main declarations

* `baseSmoothWeight`, `baseSmoothWeight_psh_and_laplacian`, `baseSmoothWeight_add_one_le`:
  smooth globally strictly subharmonic radial base weight `(1 + ‖z‖ ^ 2) ^ (α / 2)`.
* `prop_sh_u1_superharmonic_disproof`, `base_u1_tau1_growth_disproof`: disproofs of the
  literal `B(0, A_U + 1)` cutoff in `\label{prop:sh_u1}` and the `τ₁`-scaled growth bound in
  `L921`.
* `gluedRTilde`, `exists_glued_outer_weight`, `prop_sh_u1`: general harmonic-outer gluing
  construction and repaired Proposition 4.4 with gluing radius `τ₁ / 2` and `EReal` codomain.
-/

public section

namespace Papers.arxiv_2511_23343

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian Real

private lemma ite_true_of {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]
private lemma ite_false_of {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ### 1. Smooth Radial Base Weight `baseSmoothWeight` -/

/-- Smooth radial base potential `z ↦ (1 + ‖z‖ ^ 2) ^ (α / 2)` on `ℂ`, agreeing
asymptotically with `‖z‖ ^ α` while remaining `C²` and strictly subharmonic across `0`. -/
noncomputable def baseSmoothWeight (α : ℝ) (z : ℂ) : ℝ := (1 + ‖z‖ ^ 2) ^ (α / 2)

/-- Unapplied definitional equation for `baseSmoothWeight`. -/
theorem baseSmoothWeight_def :
    baseSmoothWeight = fun α z ↦ (1 + ‖z‖ ^ 2) ^ (α / 2) := by rfl

/-- Applied definitional equation for `baseSmoothWeight`. -/
@[simp]
theorem baseSmoothWeight_apply (α : ℝ) (z : ℂ) :
    baseSmoothWeight α z = (1 + ‖z‖ ^ 2) ^ (α / 2) := by rfl

/-- `baseSmoothWeight α - c` is `C²`, globally plurisubharmonic on `ℂ`, and satisfies the
explicit radial Laplacian formula away from `0`. -/
theorem baseSmoothWeight_psh_and_laplacian {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    ContDiff ℝ 2 (fun z : ℂ ↦ baseSmoothWeight α z - c) ∧
    Complex.IsPlurisubharmonicOn (fun z : ℂ ↦ ((baseSmoothWeight α z - c : ℝ) : EReal)) Set.univ ∧
    ∀ z : ℂ, z ≠ 0 → Δ (fun w : ℂ ↦ baseSmoothWeight α w - c) z =
      α * (1 + ‖z‖ ^ 2) ^ (α / 2 - 2) * (α * ‖z‖ ^ 2 + 2) := by
  let h : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (α / 2) - c
  have hpos : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r ↦ by positivity
  have hh_c2 : ContDiff ℝ 2 h := contDiff_iff_contDiffAt.2 fun r ↦
    ((Real.contDiffAt_rpow_const_of_ne (hpos r).ne').comp r
      (contDiffAt_const.add (contDiffAt_id.pow 2))).sub contDiffAt_const
  have hh_d1 : ∀ r : ℝ, deriv h r = α * r * (1 + r ^ 2) ^ (α / 2 - 1) := fun r ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add (1 : ℝ)
    change deriv (fun t : ℝ ↦ (1 + t ^ 2) ^ (α / 2) - c) r = _
    rw [((hq.rpow_const (p := α / 2) (Or.inl (hpos r).ne')).sub_const c).deriv]; ring
  have hh_d2 : ∀ r : ℝ, deriv (deriv h) r =
      α * (1 + r ^ 2) ^ (α / 2 - 2) * (1 + (α - 1) * r ^ 2) := fun r ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_id r).pow 2).const_add (1 : ℝ)
    have hd : HasDerivAt (deriv h)
        (α * (1 * (1 + r ^ 2) ^ (α / 2 - 1) +
          r * (2 * r * (α / 2 - 1) * (1 + r ^ 2) ^ (α / 2 - 1 - 1)))) r :=
      (((hasDerivAt_id' r).mul
        (hq.rpow_const (p := α / 2 - 1) (Or.inl (hpos r).ne'))).const_mul α).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (hh_d1 t).trans (mul_assoc _ _ _))
    rw [hd.deriv, show α / 2 - 1 - 1 = α / 2 - 2 by ring,
      show (1 + r ^ 2) ^ (α / 2 - 1) = (1 + r ^ 2) ^ (α / 2 - 2) * (1 + r ^ 2) by
        rw [show α / 2 - 1 = (α / 2 - 2) + 1 by ring, Real.rpow_add (hpos r), Real.rpow_one]]
    ring
  have hrad : ∀ r : ℝ, 0 < r → deriv (deriv h) r + deriv h r / r =
      α * (1 + r ^ 2) ^ (α / 2 - 2) * (α * r ^ 2 + 2) := fun r hr ↦ by
    rw [hh_d2 r, hh_d1 r, show (1 + r ^ 2) ^ (α / 2 - 1) =
        (1 + r ^ 2) ^ (α / 2 - 2) * (1 + r ^ 2) by
      rw [show α / 2 - 1 = (α / 2 - 2) + 1 by ring, Real.rpow_add (hpos r), Real.rpow_one]]
    field_simp [hr.ne']; ring
  have hc2_z : ContDiff ℝ 2 (fun z : ℂ ↦ baseSmoothWeight α z - c) :=
    contDiff_iff_contDiffAt.2 fun z ↦
      ((Real.contDiffAt_rpow_const_of_ne (p := α / 2) (hpos ‖z‖).ne').comp z
        (contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt) |>.sub
          (contDiffAt_const (c := c))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hpsh := (Complex.isPlurisubharmonicOn_radial_of_laplacian_nonneg
    hh_c2.continuous.continuousOn hh_c2.contDiffOn
    fun r hr ↦ by rw [hrad r hr]; have := hα.1; positivity).congr fun _ _ ↦ rfl
  refine ⟨hc2_z, hpsh, fun z hz ↦ ?_⟩
  rw [show (fun w : ℂ ↦ baseSmoothWeight α w - c) = fun w ↦ h ‖w‖ from rfl,
    Complex.laplacian_comp_norm_complex_eq hh_c2.contDiffAt hz, hrad ‖z‖ (norm_pos_iff.mpr hz)]

/-- Unit-ball increment upper bound `baseSmoothWeight α w ≤ ‖z‖ ^ α + 3 / 2` for `w ∈ ball z 1`
and `α ∈ (0, 1)`. -/
theorem baseSmoothWeight_add_one_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {z w : ℂ} (hw : w ∈ Metric.ball z 1) : baseSmoothWeight α w ≤ ‖z‖ ^ α + 3 / 2 := by
  have hwn : ‖w‖ ≤ ‖z‖ + 1 :=
    (norm_le_norm_add_norm_sub' w z).trans (by linarith [mem_ball_iff_norm.mp hw])
  have hsq : 1 + ‖w‖ ^ 2 ≤ (‖z‖ + 3 / 2) ^ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hwn 2
    nlinarith only [h1, norm_nonneg z]
  have hpow := Real.rpow_le_rpow (by positivity) hsq (by linarith [hα.1] : 0 ≤ α / 2)
  have hsq_eq : ((‖z‖ + 3 / 2) ^ 2) ^ (α / 2) = (‖z‖ + 3 / 2) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hadd := Real.rpow_add_le_add_rpow (norm_nonneg z) (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    hα.1.le hα.2.le
  have hc : (3 / 2 : ℝ) ^ α ≤ 3 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.2.le).trans_eq (Real.rpow_one _)
  rw [baseSmoothWeight_apply]; linarith

/-! ### 2. Errata Disproofs for `prop:sh_u1` and `L921` -/

/-- Erratum disproof for `\label{prop:sh_u1}` (`L810–877`): when `A_U + 1 < A_U / α` (for
instance when `α ∈ (0, 3 / 4)` and `3 ≤ A_U`), no globally subharmonic function `u₁ : ℂ → EReal`
can equal `τ₁ * (‖z‖ - A_U) ^ α` outside `B(-τ₁, τ₁ / 4) ∪ B(0, A_U + 1) ∪ B(τ₁, τ₁ / 4)`,
because `Δ (τ₁ * (‖z‖ - A_U) ^ α) < 0` on `{A_U < ‖z‖ < A_U / α}`. -/
theorem prop_sh_u1_superharmonic_disproof {α A_U τ₁ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hA : 0 < A_U) (hτ₁ : 0 < τ₁)
    (h_gap : A_U + 1 < A_U / α) :
    ¬ ∃ u₁ : ℂ → EReal,
      Complex.IsPlurisubharmonicOn u₁ Set.univ ∧
      ∀ z : ℂ, z ∉ Metric.ball (-(τ₁ : ℂ)) (τ₁ / 4) ∪ Metric.ball (0 : ℂ) (A_U + 1) ∪
          Metric.ball (τ₁ : ℂ) (τ₁ / 4) →
        u₁ z = ((τ₁ * (‖z‖ - A_U) ^ α : ℝ) : EReal) := by
  rintro ⟨u₁, hu₁_psh, hu₁_eq⟩
  let r₀ := (A_U + 1 + A_U / α) / 2; let z₀ : ℂ := (r₀ : ℂ) * Complex.I
  have hr₀_lo : A_U + 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_hi : r₀ < A_U / α := by dsimp [r₀]; linarith
  have hz₀_norm : ‖z₀‖ = r₀ := by
    dsimp [z₀]; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by linarith)]
  let W := (Metric.closedBall (-(τ₁ : ℂ)) (τ₁ / 4))ᶜ ∩ (Metric.closedBall (0 : ℂ) (A_U + 1))ᶜ ∩
    (Metric.closedBall (τ₁ : ℂ) (τ₁ / 4))ᶜ ∩ {w : ℂ | A_U + 1 < ‖w‖ ∧ ‖w‖ < A_U / α}
  have hW_open : IsOpen W :=
    (((isClosed_closedBall.isOpen_compl.inter isClosed_closedBall.isOpen_compl).inter
      isClosed_closedBall.isOpen_compl).inter ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))
  have hz₀_W : z₀ ∈ W := by
    have hre1 : τ₁ ≤ ‖z₀ - (-(τ₁ : ℂ))‖ := by
      have h := Complex.abs_re_le_norm (z₀ - (-(τ₁ : ℂ)))
      rwa [show (z₀ - (-(τ₁ : ℂ))).re = τ₁ by simp [z₀], abs_of_pos hτ₁] at h
    have hre2 : τ₁ ≤ ‖z₀ - (τ₁ : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (z₀ - (τ₁ : ℂ))
      rwa [show (z₀ - (τ₁ : ℂ)).re = -τ₁ by simp [z₀], abs_neg, abs_of_pos hτ₁] at h
    refine ⟨⟨⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, fun hm ↦ ?_⟩, ⟨hz₀_norm ▸ hr₀_lo, hz₀_norm ▸ hr₀_hi⟩⟩
    · linarith [mem_closedBall_iff_norm.mp hm]
    · linarith [mem_closedBall_zero_iff.mp hm]
    · linarith [mem_closedBall_iff_norm.mp hm]
  have hW_eq : EqOn u₁ (fun w : ℂ ↦ ((τ₁ * (‖w‖ - A_U) ^ α : ℝ) : EReal)) W := fun w hw ↦
    hu₁_eq w (by rintro ((h | h) | h) <;>
      [exact hw.1.1.1 (ball_subset_closedBall h); exact hw.1.1.2 (ball_subset_closedBall h);
       exact hw.1.2 (ball_subset_closedBall h)])
  have hw_c2 : ContDiffOn ℝ 2 (fun w : ℂ ↦ τ₁ * (‖w‖ - A_U) ^ α) W := fun w hw ↦
    (rpow_sub_laplacian_eq hA (by linarith [hw.2.1] : A_U < ‖w‖)).1.contDiffWithinAt
  have hlap_nn :=
    (Complex.isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn hW_open hw_c2).1
      ((hu₁_psh.mono (subset_univ W)).congr hW_eq) z₀ hz₀_W
  have hneg : α - A_U / ‖z₀‖ < 0 := by
    rw [sub_neg, lt_div_iff₀ (by linarith only [hr₀_lo, hA, hz₀_norm]), mul_comm]
    exact (lt_div_iff₀ hα.1).mp (hz₀_norm ▸ hr₀_hi)
  have hlap_neg : Δ (fun w : ℂ ↦ τ₁ * (‖w‖ - A_U) ^ α) z₀ < 0 := by
    rw [(rpow_sub_laplacian_eq hA (by linarith only [hr₀_lo, hz₀_norm] : A_U < ‖z₀‖)).2]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hτ₁ hα.1) (Real.rpow_pos_of_pos (by linarith only [hr₀_lo, hz₀_norm]) _))
      hneg
  linarith only [hlap_nn, hlap_neg]

/-- Erratum disproof for `L921`: for any `α ∈ (0, 1)`, `A_U > 0`, and `τ₁ ≥ 2`, the `τ₁`-scaled
outer weight satisfies `τ₁ * (‖z‖ - A_U) ^ α - ‖z‖ ^ α → ∞` and exceeds
`log (15 * R ^ 4 * τ₁ ^ 6)` arbitrarily far out, preventing `(S_b)` from following from
`‖f z‖ ^ 2 * exp (-u₁ z) ≤ 1`. -/
theorem base_u1_tau1_growth_disproof {α A_U τ₁ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (_hA : 0 < A_U) (hτ₁ : 2 ≤ τ₁) :
    Tendsto (fun z : ℂ ↦ τ₁ * (‖z‖ - A_U) ^ α - ‖z‖ ^ α) (cobounded ℂ) atTop ∧
    ∀ M : ℝ, ∃ R : ℝ, max M (2 * τ₁) ≤ R ∧
      15 * R ^ 4 * τ₁ ^ 6 < Real.exp (τ₁ * (R - A_U) ^ α - R ^ α) ∧
      ∃ c : ℂ, ‖c‖ ^ 2 * Real.exp (-(τ₁ * (R - A_U) ^ α)) = 1 ∧
        15 * R ^ 4 * τ₁ ^ 6 < ‖c‖ ^ 2 * Real.exp (-R ^ α) := by
  let c₀ : ℝ := 1 - (3 / 4 : ℝ) ^ (1 / α)
  have hc₀_pos : 0 < c₀ :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos one_pos hα.1))
  let r₀ := max (A_U / c₀) 1
  have hlower : ∀ r : ℝ, r₀ ≤ r → (1 / 2 : ℝ) * r ^ α ≤ τ₁ * (r - A_U) ^ α - r ^ α :=
    fun r hr ↦ by
      have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
      have hAr : A_U ≤ c₀ * r := by
        have h1 := (div_le_iff₀ hc₀_pos).mp ((le_max_left _ _).trans hr); rwa [mul_comm] at h1
      have hrpow := Real.rpow_le_rpow (by positivity)
        (show (3 / 4 : ℝ) ^ (1 / α) * r ≤ r - A_U by dsimp [c₀] at hAr; linarith) hα.1.le
      rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel hα.1.ne', Real.rpow_one] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow (show 0 ≤ τ₁ by linarith)
      nlinarith only [hmul, hrpow, hτ₁, Real.rpow_pos_of_pos (by linarith : 0 < r) α]
  refine ⟨?_, fun M ↦ ?_⟩
  · have hev : ∀ᶠ z : ℂ in cobounded ℂ,
        (1 / 2 : ℝ) * ‖z‖ ^ α ≤ τ₁ * (‖z‖ - A_U) ^ α - ‖z‖ ^ α :=
      ((tendsto_norm_atTop_iff_cobounded.mpr (tendsto_id (α := ℂ))).eventually
        (eventually_ge_atTop r₀)).mono fun z hz ↦ hlower ‖z‖ hz
    exact tendsto_atTop_mono' _ hev
      (((tendsto_rpow_atTop hα.1).comp
        (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id)).const_mul_atTop (by norm_num))
  · let B := max 1 (32 / α + 4 * |Real.log (15 * τ₁ ^ 6)| + 1)
    let R := max (max M (2 * τ₁)) (max r₀ (B ^ (2 / α)))
    have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hB_le : B ≤ R ^ (α / 2) := by
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h2 := Real.rpow_le_rpow (by positivity)
        ((le_max_right r₀ (B ^ (2 / α))).trans (le_max_right (max M (2 * τ₁)) _))
        (half_pos hα.1).le
      rwa [← Real.rpow_mul hB_pos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.1.ne'],
        Real.rpow_one] at h2
    have hR_log : Real.log R ≤ (2 / α) * R ^ (α / 2) :=
      (real_log_le_rpow_div (by linarith : 0 < R) (half_pos hα.1)).trans_eq (by ring)
    have h4log : 4 * Real.log R ≤ (1 / 4 : ℝ) * R ^ α := by
      have hsq : R ^ α = R ^ (α / 2) * R ^ (α / 2) := by
        rw [← Real.rpow_add (by linarith), add_halves]
      have hB1 : 32 / α ≤ R ^ (α / 2) :=
        (by linarith [le_max_right 1 (32 / α + 4 * |Real.log (15 * τ₁ ^ 6)| + 1),
          abs_nonneg (Real.log (15 * τ₁ ^ 6))] : 32 / α ≤ B).trans hB_le
      have h8α : 8 / α ≤ (1 / 4 : ℝ) * R ^ (α / 2) := by
        rw [show (8 : ℝ) / α = (1 / 4) * (32 / α) by ring]; linarith
      calc 4 * Real.log R ≤ 4 * ((2 / α) * R ^ (α / 2)) :=
            mul_le_mul_of_nonneg_left hR_log zero_le_four
        _ = (8 / α) * R ^ (α / 2) := by ring
        _ ≤ ((1 / 4 : ℝ) * R ^ (α / 2)) * R ^ (α / 2) :=
            mul_le_mul_of_nonneg_right h8α (by positivity)
        _ = (1 / 4 : ℝ) * R ^ α := by rw [hsq]; ring
    have hconst : Real.log (15 * τ₁ ^ 6) < (1 / 4 : ℝ) * R ^ α := by
      have h1 : 4 * |Real.log (15 * τ₁ ^ 6)| + 1 ≤ R ^ (α / 2) :=
        (by linarith [le_max_right 1 (32 / α + 4 * |Real.log (15 * τ₁ ^ 6)| + 1),
          div_pos (by norm_num : (0 : ℝ) < 32) hα.1] :
          4 * |Real.log (15 * τ₁ ^ 6)| + 1 ≤ B).trans hB_le
      have h2 : R ^ (α / 2) ≤ R ^ α := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [hα.1])
      linarith [le_abs_self (Real.log (15 * τ₁ ^ 6)), (le_max_left _ _).trans hB_le]
    have hlog_tot : Real.log (15 * R ^ 4 * τ₁ ^ 6) < τ₁ * (R - A_U) ^ α - R ^ α := by
      rw [show 15 * R ^ 4 * τ₁ ^ 6 = (15 * τ₁ ^ 6) * R ^ 4 by ring,
        Real.log_mul (by positivity) (pow_ne_zero 4 (by linarith)), Real.log_pow]
      push_cast; linarith [hlower R (le_trans (le_max_left _ _) (le_max_right _ _))]
    have hexp := Real.exp_lt_exp.mpr hlog_tot; rw [Real.exp_log (by positivity)] at hexp
    let c : ℂ := ((Real.exp ((τ₁ * (R - A_U) ^ α) / 2) : ℝ) : ℂ)
    have hc_sq : ‖c‖ ^ 2 = Real.exp (τ₁ * (R - A_U) ^ α) := by
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_nat_mul]; congr 1; ring
    refine ⟨R, le_max_left _ _, hexp, c, ?_, ?_⟩
    · rw [hc_sq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [hc_sq, ← Real.exp_add, ← sub_eq_add_neg]; exact hexp

/-! ### 3. General Harmonic-Outer Gluing and Repaired Proposition 4.4 -/

private lemma exterior_log_norm_psh_cont {D : Set ℂ} [DecidablePred (· ∈ D)]
    (hD_open : IsOpen D) (hD_jd : TauCeti.IsJordanDomain D) {C : ℝ} (hC_pos : 0 < C) :
    let v : ℂ → ℝ := fun z ↦ if z ∈ D then 0 else C * Real.log ‖Complex.exteriorConformalMap D z‖
    Continuous v ∧ Complex.IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Set.univ ∧
    (∀ z ∈ frontier D, ‖Complex.exteriorConformalMap D z‖ = 1) ∧
    (∀ z ∈ (closure D)ᶜ, 1 < ‖Complex.exteriorConformalMap D z‖) := by
  let φ := Complex.exteriorConformalMap D
  let v : ℂ → ℝ := fun z ↦ if z ∈ D then 0 else C * Real.log ‖φ z‖
  have hφ_fr : ∀ z ∈ frontier D, ‖φ z‖ = 1 := fun z hz ↦
    mem_sphere_zero_iff_norm.mp ((Complex.exteriorConformalMap_bijOn_frontier hD_jd).mapsTo hz)
  have hφ_gt : ∀ z ∈ (closure D)ᶜ, 1 < ‖φ z‖ := fun z hz ↦ by
    simpa [mem_closedBall_zero_iff] using
      (Complex.exteriorConformalMap_bijOn_compl_closure hD_jd).mapsTo hz
  have hφ_ne : ∀ z ∈ Dᶜ, φ z ≠ 0 := fun z hz ↦ by
    have h := (Complex.exteriorConformalMap_bijOn_compl hD_jd).mapsTo hz
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at h
    exact norm_ne_zero_iff.mp (by linarith only [h])
  have hlog_c : ContinuousOn (fun z ↦ C * Real.log ‖φ z‖) Dᶜ :=
    (continuousOn_const.mul ((Complex.exteriorConformalMap_continuousOn hD_jd).norm.log
      fun z hz ↦ norm_ne_zero_iff.mpr (hφ_ne z hz))).congr fun _ _ ↦ rfl
  have hv_cont : Continuous v := by
    have huniv : closure D ∪ Dᶜ = Set.univ := by
      ext z; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      exact (em (z ∈ D)).imp_left fun h ↦ subset_closure h
    rw [← continuousOn_univ, ← huniv,
      continuousOn_union_iff_of_isClosed isClosed_closure hD_open.isClosed_compl]
    refine ⟨(continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_,
      hlog_c.congr fun z hz ↦ ite_false_of hz⟩
    by_cases hzD : z ∈ D
    · simp [v, hzD]
    · simp [v, hzD, hφ_fr z ⟨hz, by rwa [hD_open.interior_eq]⟩]
  have hv_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) Set.univ := by
    classical
    let S_ext : Set ℂ := (closure D)ᶜ
    have hS_open : IsOpen S_ext := isClosed_closure.isOpen_compl
    have hS_cl : closure S_ext ⊆ Dᶜ :=
      hD_open.isClosed_compl.closure_subset_iff.mpr (compl_subset_compl.mpr subset_closure)
    have hlog_psh : Complex.IsPlurisubharmonicOn
        (fun z ↦ ((C * Real.log ‖φ z‖ : ℝ) : EReal)) S_ext :=
      ((Complex.isPlurisubharmonicOn_log_ofReal_norm hS_open
        (Complex.exteriorConformalMap_differentiableOn hD_jd)).const_mul hC_pos.le).congr
        fun z hz ↦ by
          dsimp only; rw [ENNReal.log_ofReal_of_pos (by linarith [hφ_gt z hz]), ← EReal.coe_mul]
    have hglue := Complex.isPlurisubharmonicOn_gluing_subset_of_le (S := S_ext) isOpen_univ
      hS_open (subset_univ _) (Complex.isPlurisubharmonicOn_coe_const 0 Set.univ)
      (hlog_c.mono (inter_subset_right.trans hS_cl)) hlog_psh fun ζ ⟨_, hζ_cl, hζ_nint⟩ ↦ by
        have hζ_fr : ζ ∈ frontier D :=
          ⟨notMem_compl_iff.mp (by rwa [hS_open.interior_eq] at hζ_nint),
            by rw [hD_open.interior_eq]; exact hS_cl hζ_cl⟩
        rw [hφ_fr ζ hζ_fr, Real.log_one, mul_zero]
    refine hglue.congr fun z _ ↦ ?_; dsimp only
    by_cases hzS : z ∈ S_ext
    · rw [ite_true_of hzS, max_eq_right (EReal.coe_le_coe_iff.mpr
        (mul_nonneg hC_pos.le (Real.log_nonneg (hφ_gt z hzS).le)))]
      exact congrArg (fun x : ℝ ↦ (x : EReal))
        (ite_false_of fun hm ↦ hzS (subset_closure hm)).symm
    · rw [ite_false_of hzS]; by_cases hzD : z ∈ D
      · simp [v, hzD]
      · simp [v, hzD, hφ_fr z ⟨notMem_compl_iff.mp hzS, by rwa [hD_open.interior_eq]⟩]
  exact ⟨hv_cont, hv_psh, hφ_fr, hφ_gt⟩

/-- Intermediate gluing radius `r̃ = 1 + (3 * ρ₁ + ρ₀) / 4` inside `(1 + ρ₁, r₀)`. -/
noncomputable def gluedRTilde (τ : ℕ → ℝ) : ℝ :=
  1 + (3 * collarRadius τ 1 + collarRadius τ 0) / 4

/-- Unapplied definitional equation for `gluedRTilde`. -/
theorem gluedRTilde_def :
    gluedRTilde = fun τ ↦ 1 + (3 * collarRadius τ 1 + collarRadius τ 0) / 4 := by rfl

/-- Applied definitional equation for `gluedRTilde`. -/
@[simp]
theorem gluedRTilde_apply (τ : ℕ → ℝ) :
    gluedRTilde τ = 1 + (3 * collarRadius τ 1 + collarRadius τ 0) / 4 := by rfl

/-- General harmonic-outer gluing and two-puncture construction on `V₁ = midCollarDomain U τ 0`
and `U₀ = collarDomain U τ 0`, shared by `prop_sh_u1` and `exists_repaired_base_weight`. -/
theorem exists_glued_outer_weight {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {τ : ℕ → ℝ} {α r_in R_out c₀ A_max : ℝ} (hτ : IsAdmissibleScaleSeq α τ) (hc₀_pos : 0 < c₀)
    (hρ₀ : collarRadius τ 0 < riemannExtRadius U / 2)
    (h_ext : Metric.ball (0 : ℂ) r_in ⊆ U ∧
      closure (collarDomain U τ 0) ⊆ Metric.ball (0 : ℂ) R_out ∧
      domainOuterRadius U τ ≤ A_max ∧
      (∀ z ∈ (closure (midCollarDomain U τ 0))ᶜ,
        ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) z‖ ≤ ‖z‖ / r_in) ∧
      (∀ z : ℂ, R_out ≤ ‖z‖ → z ∈ (closure (midCollarDomain U τ 0))ᶜ ∧
        ‖z‖ / R_out ≤ ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) z‖) ∧
      (∀ z ∈ frontier (collarDomain U τ 0),
        c₀ * collarRadius τ 0 ≤
          Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) z‖))
    {w_out : ℂ → ℝ} {r_glue C₁ C₂ m_punc : ℝ}
    (hr_glue_ge : domainOuterRadius U τ ≤ r_glue) (hr_glue_lt : r_glue < τ 1 / 2)
    (hτ1_gt16 : 16 < τ 1) (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂) (hm_punc_pos : 0 < m_punc)
    (hC₁₂ : (3 / (2 * c₀)) * C₁ ≤ C₂)
    (hw_cont : ∀ z : ℂ, r_glue ≤ ‖z‖ → ContinuousAt w_out z)
    (hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w_out z : EReal)) {z : ℂ | r_glue < ‖z‖})
    (hw_glue_in : ∀ ζ ∈ Metric.sphere (0 : ℂ) r_glue,
      w_out ζ < C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖)
    (hw_glue_out : ∀ ζ ∈ Metric.sphere (0 : ℂ) (τ 1 / 2),
      C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ < w_out ζ)
    (hw_c2_punc : ∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ),
      ContDiffOn ℝ 2 w_out (Metric.ball a (τ 1 / 4)))
    (hw_lap_punc : ∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ),
      ∀ z ∈ Metric.ball a (τ 1 / 4), m_punc ≤ Δ w_out z) :
    ∃ u : ℂ → EReal,
      Complex.IsPlurisubharmonicOn u Set.univ ∧ u 0 = ⊥ ∧
      (∀ z : ℂ, z ∉ ({(0 : ℂ), -(τ 1 : ℂ), (τ 1 : ℂ)} : Set ℂ) → u z ≠ ⊥ ∧ u z ≠ ⊤) ∧
      (∀ z : ℂ, τ 1 / 2 ≤ ‖z‖ →
        z ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (τ 1 : ℂ) (τ 1 / 4) →
        u z = (w_out z : EReal)) ∧
      (∀ z ∈ closure (collarDomain U τ 0) \ midCollarDomain U τ 0,
        (0 : EReal) < u z ∧ u z < ⊤) ∧
      (∀ z ∈ closure (collarDomain U τ 1),
        u z ≤ ((C₁ * Real.log ((1 + collarRadius τ 1) / gluedRTilde τ) : ℝ) : EReal)) ∧
      (∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ), ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z ∈ Metric.ball a (δ * (τ 1 / 4)),
          u z ≤ ((sSup (w_out '' Metric.closedBall a (τ 1 / 4)) -
            (3 / 16 : ℝ) * (τ 1 / 4) ^ 2 * m_punc * Real.log (1 / δ) : ℝ) : EReal)) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (gluedRTilde τ),
        ∀ z ∈ riemannMapExt U '' Metric.closedBall (0 : ℂ) r,
          u z ≤ ((C₁ * Real.log (r / gluedRTilde τ) : ℝ) : EReal)) := by
  classical
  have hρ_ext : collarRadius τ 0 < riemannExtRadius U :=
    hρ₀.trans (half_lt_self (riemannExtRadius_pos hU))
  let U₀ := collarDomain U τ 0; let V₁ := midCollarDomain U τ 0
  let U₁ := collarDomain U τ 1; let A_U := domainOuterRadius U τ
  have hU₀_open := isOpen_collarDomain hU hτ hρ_ext 0
  have hV₁_open := isOpen_midCollarDomain hU hτ hρ_ext 0
  have hV₁_jd := isJordanDomain_midCollarDomain hU hτ hρ_ext
  have hV₁_sub_U₀ := midCollarDomain_subset_collarDomain (U := U) hτ 0
  have hV₁_cl_sub_U₀ : closure V₁ ⊆ U₀ := by
    dsimp [V₁, U₀]; rw [closure_midCollarDomain hU hτ hρ_ext 0, collarDomain_apply]
    exact image_mono (closedBall_subset_ball (midRadius_bounds hτ 0).2)
  have hU₀_cl_ball_A := closure_collarDomain_zero_subset_ball_domainOuterRadius hU hτ hρ_ext
  let φ₂ := Complex.exteriorConformalMap V₁
  let v_phi2 : ℂ → ℝ := fun z ↦ if z ∈ V₁ then 0 else C₂ * Real.log ‖φ₂ z‖
  have hv_phi2_eq : ∀ ζ : ℂ, ζ ∉ V₁ → v_phi2 ζ = C₂ * Real.log ‖φ₂ ζ‖ := fun ζ hζ ↦
    ite_false_of hζ
  obtain ⟨hv_phi2_cont, hv_phi2_psh, hφ₂_fr, _⟩ :=
    exterior_log_norm_psh_cont hV₁_open hV₁_jd hC₂_pos
  let B_half := Metric.ball (0 : ℂ) (τ 1 / 2); let U_out := {w : ℂ | r_glue < ‖w‖}
  have hA_pos : 0 < A_U := by linarith [domainOuterRadius_apply U τ, Metric.diam_nonneg (s := U₀)]
  have hr_glue_pos : 0 < r_glue := lt_of_lt_of_le hA_pos hr_glue_ge
  let v_out : ℂ → ℝ := fun z ↦
    if z ∈ B_half then (if z ∈ U_out then max (v_phi2 z) (w_out z) else v_phi2 z) else w_out z
  have hv_out_ge_half : ∀ z : ℂ, τ 1 / 2 ≤ ‖z‖ → v_out z = w_out z := fun z hz ↦
    ite_false_of fun hm ↦ by linarith only [hz, mem_ball_zero_iff.mp hm]
  have hv_out_le_glue : ∀ z : ℂ, ‖z‖ ≤ r_glue → v_out z = v_phi2 z := fun z hz ↦ by
    dsimp [v_out, B_half, U_out]
    rw [ite_true_of (mem_ball_zero_iff.mpr (hz.trans_lt hr_glue_lt)),
      ite_false_of (not_lt.mpr hz)]
  have hznV_of : ∀ ζ : ℂ, r_glue ≤ ‖ζ‖ → ζ ∉ V₁ := fun ζ hζ hm ↦ by
    linarith only [hζ, hr_glue_ge,
      mem_ball_zero_iff.mp (hU₀_cl_ball_A (subset_closure (hV₁_sub_U₀ hm)))]
  have hv_out_cont : Continuous v_out := by
    let K₁ := Metric.closedBall (0 : ℂ) r_glue
    let K₂ := Metric.closedBall (0 : ℂ) (τ 1 / 2) ∩ (Metric.ball (0 : ℂ) r_glue)ᶜ
    let K₃ := (Metric.ball (0 : ℂ) (τ 1 / 2))ᶜ
    have huniv : K₁ ∪ K₂ ∪ K₃ = Set.univ := by
      ext z; simp only [K₁, K₂, K₃, mem_union, mem_inter_iff, mem_compl_iff,
        mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_univ, iff_true]
      rcases le_or_gt ‖z‖ r_glue with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_or_ge ‖z‖ (τ 1 / 2) with h2 | h2
        · exact Or.inl (Or.inr ⟨h2.le, h1.le⟩)
        · exact Or.inr h2
    rw [← continuousOn_univ, ← huniv,
      continuousOn_union_iff_of_isClosed (isClosed_closedBall.union
        (isClosed_closedBall.inter isOpen_ball.isClosed_compl)) isOpen_ball.isClosed_compl,
      continuousOn_union_iff_of_isClosed isClosed_closedBall
        (isClosed_closedBall.inter isOpen_ball.isClosed_compl)]
    have hw_c : ContinuousOn w_out {z : ℂ | r_glue ≤ ‖z‖} :=
      fun z hz ↦ (hw_cont z hz).continuousWithinAt
    have hw_c2 : ContinuousOn w_out K₂ :=
      hw_c.mono fun _ hz ↦ not_lt.mp (mt mem_ball_zero_iff.mpr hz.2)
    refine ⟨⟨hv_phi2_cont.continuousOn.congr fun z hz ↦
        hv_out_le_glue z (mem_closedBall_zero_iff.mp hz),
      (hv_phi2_cont.continuousOn.sup hw_c2).congr fun z hz ↦ ?_⟩,
      (hw_c.mono fun z hz ↦ hr_glue_lt.le.trans (not_lt.mp (mt mem_ball_zero_iff.mpr hz))).congr
        fun z hz ↦ hv_out_ge_half z (not_lt.mp (mt mem_ball_zero_iff.mpr hz))⟩
    have hge : r_glue ≤ ‖z‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hz.2)
    have hznV : z ∉ V₁ := hznV_of z hge
    rcases eq_or_lt_of_le hge with h_eq1 | h_gt1
    · have hlt : w_out z < v_phi2 z :=
        (hv_phi2_eq z hznV).symm ▸ hw_glue_in z (mem_sphere_zero_iff_norm.mpr h_eq1.symm)
      exact (hv_out_le_glue z h_eq1.symm.le).trans (max_eq_left hlt.le).symm
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz.1) with h_eq2 | h_lt2
      · have hlt : v_phi2 z < w_out z :=
          (hv_phi2_eq z hznV).symm ▸ hw_glue_out z (mem_sphere_zero_iff_norm.mpr h_eq2)
        exact (hv_out_ge_half z h_eq2.ge).trans (max_eq_right hlt.le).symm
      · dsimp [v_out, B_half, U_out]
        rw [ite_true_of (mem_ball_zero_iff.mpr h_lt2), ite_true_of h_gt1]
  have hv_out_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (v_out z : EReal)) Set.univ := by
    have hfr_out : frontier U_out = Metric.sphere (0 : ℂ) r_glue := by
      rw [show U_out = (Metric.closedBall (0 : ℂ) r_glue)ᶜ by ext z; simp [U_out],
        frontier_compl, frontier_closedBall (0 : ℂ) hr_glue_pos.ne']
    have hlim1 : ∀ ζ ∈ B_half ∩ frontier U_out,
        Filter.limsup (fun z ↦ (w_out z : EReal)) (𝓝[U_out] ζ) ≤ (v_phi2 ζ : EReal) := by
      intro ζ ⟨_, hζ_fr⟩; have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) r_glue := hfr_out ▸ hζ_fr
      have hnb : (𝓝[U_out] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_fr.1
      refine ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        (hw_cont ζ (mem_sphere_zero_iff_norm.mp hζ_sph).ge).tendsto |>.mono_left
          nhdsWithin_le_nhds).limsup_eq.le.trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [hv_phi2_eq _ (hznV_of ζ (mem_sphere_zero_iff_norm.mp hζ_sph).ge)]
      exact (hw_glue_in ζ hζ_sph).le
    have hlim2 : ∀ ζ ∈ U_out ∩ frontier B_half,
        Filter.limsup (fun z ↦ (v_phi2 z : EReal)) (𝓝[B_half] ζ) ≤ (w_out ζ : EReal) := by
      intro ζ ⟨_, hζ_fr⟩
      have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) (τ 1 / 2) :=
        frontier_ball (0 : ℂ) (by positivity : τ 1 / 2 ≠ 0) ▸ hζ_fr
      have hnb : (𝓝[B_half] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_fr.1
      refine ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        hv_phi2_cont.continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds).limsup_eq.le.trans
          (EReal.coe_le_coe_iff.mpr ?_)
      change v_phi2 ζ ≤ w_out ζ
      rw [hv_phi2_eq _ (hznV_of ζ (hr_glue_lt.le.trans (mem_sphere_zero_iff_norm.mp hζ_sph).ge))]
      exact (hw_glue_out ζ hζ_sph).le
    have hglued := subharmonic_gluing_union isOpen_ball
      (isOpen_lt continuous_const continuous_norm) (hv_phi2_psh.mono (subset_univ _)) hw_psh
      hlim1 hlim2
    rw [show B_half ∪ U_out = Set.univ by
      ext z; simp only [mem_union, B_half, U_out, mem_ball_zero_iff, Set.mem_ofPred_eq,
        mem_univ, iff_true]
      exact (le_or_gt (τ 1 / 2) ‖z‖).symm.imp_right (lt_of_lt_of_le hr_glue_lt)] at hglued
    have hmax_coe : ∀ x y : ℝ, max (x : EReal) (y : EReal) = ((max x y : ℝ) : EReal) :=
      fun x y ↦ by rcases le_total x y with h | h <;> simp [h]
    refine hglued.congr fun z _ ↦ ?_; dsimp only [v_out, B_half, U_out, v_phi2, φ₂, V₁]
    split_ifs <;> rfl
  let a : Fin 2 → ℂ := ![-(τ 1 : ℂ), (τ 1 : ℂ)]
  let r_p : Fin 2 → ℝ := fun _ ↦ τ 1 / 4; let m_p : Fin 2 → ℝ := fun _ ↦ m_punc
  have hτ1_pos : 0 < τ 1 := by linarith only [hτ1_gt16]
  have hdisj : Pairwise fun j k ↦
      Disjoint (Metric.closedBall (a j) (r_p j)) (Metric.closedBall (a k) (r_p k)) := by
    have h2t : ‖(τ 1 : ℂ) - (-(τ 1 : ℂ))‖ = 2 * τ 1 := by
      rw [sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hτ1_pos.le]
    have hpair : ∀ u v : ℂ, ‖u - v‖ = 2 * τ 1 →
        Disjoint (Metric.closedBall u (τ 1 / 4)) (Metric.closedBall v (τ 1 / 4)) := fun u v huv ↦
      disjoint_left.2 fun w hw1 hw2 ↦ by
        rw [mem_closedBall, dist_eq_norm] at hw1 hw2
        have htri := norm_sub_le (w - v) (w - u)
        rw [show (w - v) - (w - u) = u - v by ring, huv] at htri
        linarith only [htri, hw1, hw2, hτ1_pos]
    intro j k hjk; fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hpair _ _ (norm_sub_rev (τ 1 : ℂ) (-(τ 1 : ℂ)) ▸ h2t)
    · exact hpair _ _ h2t
    · exact absurd rfl hjk
  have hball_gt_half : ∀ k : Fin 2, ∀ z ∈ Metric.closedBall (a k) (r_p k), τ 1 / 2 < ‖z‖ := by
    intro k z hz; rw [mem_closedBall, dist_eq_norm] at hz
    have hna : ‖a k‖ = τ 1 := by
      fin_cases k <;> simp [a, Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le]
    have htri := norm_sub_norm_le (a k) z; rw [norm_sub_rev, hna] at htri
    dsimp [r_p] at hz; linarith only [htri, hz, hτ1_pos]
  let v_punc := Complex.puncturePotential v_out a r_p m_p
  obtain ⟨hv_punc_psh, hv_punc_out, hv_punc_in⟩ := Complex.punctureLemma_fin_of_contDiffOn
    (fun _ ↦ by dsimp [r_p]; positivity) (fun _ ↦ hm_punc_pos.le) hdisj hv_out_cont hv_out_psh
    (fun k ↦ (hw_c2_punc (a k) (by fin_cases k <;> simp [a])).congr fun z hz ↦
      hv_out_ge_half z (hball_gt_half k z (ball_subset_closedBall hz)).le)
    fun k z hz ↦ by
      rw [laplacian_congr_nhds (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (hball_gt_half k z (ball_subset_closedBall hz))) fun y hy ↦ hv_out_ge_half y hy.le)]
      exact hw_lap_punc (a k) (by fin_cases k <;> simp [a]) z hz
  let r_tilde := gluedRTilde τ
  have hr_tilde_gt1 : 1 < r_tilde := by
    dsimp [r_tilde]; rw [gluedRTilde_apply]
    linarith only [collarRadius_pos hτ 0, collarRadius_pos hτ 1]
  have hr_tilde_hi : r_tilde < midRadius τ 0 := by
    dsimp [r_tilde]; rw [gluedRTilde_apply, midRadius_apply]
    linarith only [collarRadius_succ_le_half hτ 0, collarRadius_pos hτ 0]
  let φ₁ := riemannMapInv U
  let w₁ : ℂ → EReal := fun z ↦
    (C₁ : EReal) * (ENNReal.log (ENNReal.ofReal ‖φ₁ z‖) + ((-Real.log r_tilde : ℝ) : EReal))
  have hU₀_cl_sub_ball :
      closure U₀ ⊆ riemannMapExt U '' Metric.ball (0 : ℂ) (1 + riemannExtRadius U) := by
    dsimp [U₀]; rw [closure_collarDomain hU hτ hρ_ext 0]
    exact image_mono (closedBall_subset_ball (by linarith only [hρ_ext]))
  have hU₀_cl_sub_ext :
      closure U₀ ⊆ riemannMapExt U '' Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    hU₀_cl_sub_ball.trans
      (image_mono (ball_subset_ball (by linarith only [riemannExtRadius_pos hU])))
  have hw₁_psh : Complex.IsPlurisubharmonicOn w₁ U₀ :=
    ((Complex.isPlurisubharmonicOn_log_ofReal_norm hU₀_open
      ((differentiableOn_riemannMapInv hU).mono (subset_closure.trans hU₀_cl_sub_ext))).add
        (Complex.isPlurisubharmonicOn_coe_const (-Real.log r_tilde) U₀)).const_mul hC₁_pos.le
  have hφ₁_mem_eval : ∀ z ∈ closure U₀, ∃ ξ ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ 0),
      riemannMapExt U ξ = z ∧ φ₁ z = ξ := fun z hz ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := closure_collarDomain hU hτ hρ_ext 0 ▸ hz
    exact ⟨ξ, hξ, rfl, riemannMapInv_leftInv hU
      (closedBall_subset_ball (by linarith only [hρ_ext, riemannExtRadius_pos hU]) hξ)⟩
  have hw₁_eq_of_ne : ∀ z : ℂ, φ₁ z ≠ 0 →
      w₁ z = ((C₁ * Real.log (‖φ₁ z‖ / r_tilde) : ℝ) : EReal) := fun z hne ↦ by
    dsimp [w₁]
    rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hne), ← EReal.coe_neg, ← EReal.coe_add,
      ← sub_eq_add_neg, ← Real.log_div (norm_pos_iff.mpr hne).ne'
        (by linarith only [hr_tilde_gt1]), ← EReal.coe_mul]
  have hw₁_contAt_of_ne : ∀ z ∈ closure U₀, φ₁ z ≠ 0 → ContinuousAt w₁ z := fun z hz hne ↦ by
    have hS_open := isOpen_image_riemannMapExt_ball hU (r := 1 + riemannExtRadius U)
      ⟨by linarith only [riemannExtRadius_pos hU], by linarith only [riemannExtRadius_pos hU]⟩
    have hφ₁_ca : ContinuousAt φ₁ z := ((differentiableOn_riemannMapInv hU).continuousOn.mono
      (image_mono (ball_subset_ball (by linarith only [riemannExtRadius_pos hU])))).continuousAt
        (hS_open.mem_nhds (hU₀_cl_sub_ball hz))
    have hlog_ca : ContinuousAt (fun y : ℂ ↦ Real.log (‖φ₁ y‖ / r_tilde)) z :=
      ContinuousAt.comp (f := fun y : ℂ ↦ ‖φ₁ y‖ / r_tilde)
        (Real.continuousAt_log (div_pos (norm_pos_iff.mpr hne)
          (by linarith only [hr_tilde_gt1] : 0 < r_tilde)).ne')
        (hφ₁_ca.norm.div_const r_tilde)
    have hmul_ca : ContinuousAt (fun y : ℂ ↦ C₁ * Real.log (‖φ₁ y‖ / r_tilde)) z :=
      (continuousAt_const (y := C₁)).mul hlog_ca
    refine ContinuousAt.congr (ContinuousAt.comp (f := fun y : ℂ ↦ C₁ * Real.log (‖φ₁ y‖ / r_tilde))
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt hmul_ca) ?_
    filter_upwards [hφ₁_ca.norm.eventually_ne (norm_ne_zero_iff.mpr hne)] with y hy
    exact (hw₁_eq_of_ne y (norm_ne_zero_iff.mp hy)).symm
  have hU₀_disj_punc : ∀ z ∈ closure U₀, ∀ k : Fin 2, z ∉ Metric.closedBall (a k) (r_p k) :=
    fun z hz k hm ↦ by
      linarith only [mem_ball_zero_iff.mp (hU₀_cl_ball_A hz), hball_gt_half k z hm, hr_glue_ge,
        hr_glue_lt]
  let u : ℂ → EReal := fun z ↦
    if z ∈ U₀ then (if z ∈ (closure V₁)ᶜ then max (w₁ z) (v_punc z) else w₁ z) else v_punc z
  have hu_psh : Complex.IsPlurisubharmonicOn u Set.univ := by
    have hlim_v : ∀ ζ ∈ U₀ ∩ frontier ((closure V₁)ᶜ),
        Filter.limsup v_punc (𝓝[(closure V₁)ᶜ] ζ) ≤ w₁ ζ := by
      intro ζ ⟨hζU, hζ_fr⟩
      have hζ_nV : ζ ∉ V₁ := fun hm ↦
        let ⟨y, hy⟩ := mem_closure_iff_nhds.mp hζ_fr.1 V₁ (hV₁_open.mem_nhds hm)
        hy.2 (subset_closure hy.1)
      have hζ_frV : ζ ∈ frontier V₁ := by
        have hint : interior ((closure V₁)ᶜ) = (closure V₁)ᶜ :=
          isClosed_closure.isOpen_compl.interior_eq
        exact ⟨notMem_compl_iff.mp (hint ▸ hζ_fr.2), by rwa [hV₁_open.interior_eq]⟩
      have h_ev : v_punc =ᶠ[𝓝 ζ] fun z ↦ (v_out z : EReal) := by
        have hζ_npunc : ζ ∈ (Metric.closedBall (a 0) (r_p 0) ∪
            Metric.closedBall (a 1) (r_p 1))ᶜ := by
          rintro (h0 | h1) <;> exact hU₀_disj_punc ζ (subset_closure hζU) _ (by assumption)
        filter_upwards [(isClosed_closedBall.union isClosed_closedBall).isOpen_compl.mem_nhds
          hζ_npunc] with y hy
        exact hv_punc_out y fun k hk ↦ by
          fin_cases k <;> [exact hy (Or.inl (ball_subset_closedBall hk));
            exact hy (Or.inr (ball_subset_closedBall hk))]
      have hnb : (𝓝[(closure V₁)ᶜ] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_fr.1
      have hv_zero : v_out ζ = 0 := by
        rw [hv_out_le_glue ζ ((mem_ball_zero_iff.mp
          (hU₀_cl_ball_A (subset_closure hζU))).le.trans hr_glue_ge),
          hv_phi2_eq _ hζ_nV, hφ₂_fr ζ hζ_frV, Real.log_one, mul_zero]
      have hw₁_pos : (0 : EReal) ≤ w₁ ζ := by
        obtain ⟨ξ, hξ, rfl⟩ := frontier_midCollarDomain hU hτ hρ_ext 0 ▸ hζ_frV
        have hξ_norm : ‖φ₁ (riemannMapExt U ξ)‖ = midRadius τ 0 := by
          dsimp [φ₁]; rw [riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr (by
            rw [mem_sphere_zero_iff_norm.mp hξ]
            linarith only [(midRadius_bounds hτ 0).2, hρ_ext, riemannExtRadius_pos hU])),
            mem_sphere_zero_iff_norm.mp hξ]
        have hφ₁_ne : φ₁ (riemannMapExt U ξ) ≠ 0 := norm_ne_zero_iff.mp (by
          rw [hξ_norm]; linarith only [(midRadius_bounds hτ 0).1, collarRadius_pos hτ 1])
        rw [hw₁_eq_of_ne _ hφ₁_ne, hξ_norm]
        exact EReal.coe_nonneg.mpr (mul_nonneg hC₁_pos.le
          (Real.log_nonneg ((one_le_div (by linarith only [hr_tilde_gt1])).mpr hr_tilde_hi.le)))
      exact (((((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        hv_out_cont.continuousAt.tendsto).congr' h_ev.symm).mono_left
          nhdsWithin_le_nhds).limsup_eq.le.trans_eq (by simp [hv_zero])).trans hw₁_pos
    have hlim_w : ∀ ζ ∈ (closure V₁)ᶜ ∩ frontier U₀,
        Filter.limsup w₁ (𝓝[U₀] ζ) ≤ v_punc ζ := by
      intro ζ ⟨hζ_compl, hζ_fr⟩
      obtain ⟨η, hη, rfl⟩ := frontier_collarDomain hU hτ hρ_ext 0 ▸ hζ_fr
      have hη_b : η ∈ Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
        mem_ball_zero_iff.mpr (by
          rw [mem_sphere_zero_iff_norm.mp hη]; linarith only [hρ_ext, riemannExtRadius_pos hU])
      have hφ₁_norm : ‖φ₁ (riemannMapExt U η)‖ = 1 + collarRadius τ 0 := by
        dsimp [φ₁]; rw [riemannMapInv_leftInv hU hη_b, mem_sphere_zero_iff_norm.mp hη]
      have hne : φ₁ (riemannMapExt U η) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hφ₁_norm]; linarith only [collarRadius_pos hτ 0])
      have hnb : (𝓝[U₀] (riemannMapExt U η)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_fr.1
      have hw₁_le : w₁ (riemannMapExt U η) ≤ v_punc (riemannMapExt U η) := by
        have hv_eq : v_punc (riemannMapExt U η) =
            ((C₂ * Real.log ‖φ₂ (riemannMapExt U η)‖ : ℝ) : EReal) := by
          dsimp [v_punc]
          rw [hv_punc_out _ (fun k hk ↦ hU₀_disj_punc _ hζ_fr.1 k (ball_subset_closedBall hk)),
            hv_out_le_glue _ ((mem_ball_zero_iff.mp (hU₀_cl_ball_A hζ_fr.1)).le.trans hr_glue_ge),
            hv_phi2_eq _ fun hm ↦ hζ_compl (subset_closure hm)]
          simp only [← EReal.coe_mul]
        rw [hw₁_eq_of_ne _ hne, hφ₁_norm, hv_eq, EReal.coe_le_coe_iff]
        have hρ₀_pos := collarRadius_pos hτ 0
        have hlog_ub : Real.log ((1 + collarRadius τ 0) / r_tilde) ≤
            (3 / 4 : ℝ) * collarRadius τ 0 := by
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (add_pos zero_lt_one hρ₀_pos) (by linarith only [hr_tilde_gt1]))
          have hsub : (1 + collarRadius τ 0) / r_tilde - 1 =
              (3 / 4 : ℝ) * (collarRadius τ 0 - collarRadius τ 1) / r_tilde := by
            have hne_rt : r_tilde ≠ 0 := by linarith only [hr_tilde_gt1]
            rw [div_sub_one hne_rt, div_eq_div_iff hne_rt hne_rt]
            dsimp [r_tilde]; rw [gluedRTilde_apply]; ring
          rw [hsub] at h1
          exact h1.trans ((div_le_iff₀ (by linarith only [hr_tilde_gt1])).mpr
            (by nlinarith only [collarRadius_pos hτ 0, collarRadius_pos hτ 1, hr_tilde_gt1]))
        have hc12' : (3 / 2 : ℝ) * C₁ ≤ C₂ * c₀ := by
          have h := mul_le_mul_of_nonneg_right hC₁₂ hc₀_pos.le
          rwa [show 3 / (2 * c₀) * C₁ * c₀ = 3 / 2 * C₁ by field_simp [hc₀_pos.ne']] at h
        exact ((mul_le_mul_of_nonneg_left hlog_ub hC₁_pos.le).trans
          (by nlinarith only [hc12', hC₁_pos, hρ₀_pos])).trans
            (mul_le_mul_of_nonneg_left (h_ext.2.2.2.2.2 _ hζ_fr) hC₂_pos.le)
      exact ((hw₁_contAt_of_ne _ hζ_fr.1 hne).tendsto.mono_left
        nhdsWithin_le_nhds).limsup_eq.le.trans hw₁_le
    have hglued := subharmonic_gluing_union hU₀_open isClosed_closure.isOpen_compl
      hw₁_psh (hv_punc_psh.mono (subset_univ _)) hlim_v hlim_w
    rwa [show U₀ ∪ (closure V₁)ᶜ = Set.univ by
      ext z; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hz : z ∈ closure V₁; · exact Or.inl (hV₁_cl_sub_U₀ hz)
      exact Or.inr hz] at hglued
  have hu_subdisc : ∀ r ∈ Set.Ioo (0 : ℝ) r_tilde,
      ∀ z ∈ riemannMapExt U '' Metric.closedBall (0 : ℂ) r,
        u z ≤ ((C₁ * Real.log (r / r_tilde) : ℝ) : EReal) := by
    intro r hr z hz
    have hz_V₁ : z ∈ V₁ := by
      dsimp [V₁]; rw [midCollarDomain_apply]
      exact image_mono (closedBall_subset_ball (hr.2.trans hr_tilde_hi)) hz
    dsimp [u]
    rw [ite_true_of (hV₁_sub_U₀ hz_V₁), ite_false_of fun hm ↦ hm (subset_closure hz_V₁)]
    by_cases hz0 : z = 0
    · subst hz0; dsimp [w₁, φ₁]; rw [riemannMapInv_zero hU]
      simp [EReal.coe_mul_bot_of_pos hC₁_pos]
    · obtain ⟨ξ, hξ, rfl⟩ := hz
      have hξ_eq : φ₁ (riemannMapExt U ξ) = ξ := riemannMapInv_leftInv hU (closedBall_subset_ball
        (by linarith only [hr.2, hr_tilde_hi, (midRadius_bounds hτ 0).2, hρ_ext,
          riemannExtRadius_pos hU]) hξ)
      have hξ0 : ξ ≠ 0 := fun h ↦ hz0 (by rw [h, riemannMapExt_zero hU])
      rw [hw₁_eq_of_ne _ (by rw [hξ_eq]; exact hξ0), hξ_eq]
      simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos (norm_pos_iff.mpr hξ0) (by linarith only [hr_tilde_gt1]))
        (div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp hξ)
          (by linarith only [hr_tilde_gt1]))) hC₁_pos.le
  refine ⟨u, hu_psh, ?_, ?_, ?_, ?_, ?_, ?_, hu_subdisc⟩
  · have h0_V₁ : (0 : ℂ) ∈ V₁ := (subset_collarDomain hU hτ 1).trans
      (collarDomain_succ_subset_midCollarDomain (U := U) hτ 0)
      ((isNormalizedAnalyticDomain_iff U).1 hU).2.2.2.2
    dsimp [u]
    rw [ite_true_of (hV₁_sub_U₀ h0_V₁), ite_false_of fun hm ↦ hm (subset_closure h0_V₁)]
    dsimp [w₁, φ₁]; rw [riemannMapInv_zero hU]; simp [EReal.coe_mul_bot_of_pos hC₁_pos]
  · intro z hz; refine ⟨?_, hu_psh.ne_top (mem_univ z)⟩
    have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
    have hz1 : z ≠ -(τ 1 : ℂ) := fun h ↦ hz (by simp [h])
    have hz2 : z ≠ (τ 1 : ℂ) := fun h ↦ hz (by simp [h])
    have hv_punc_ne_bot : v_punc z ≠ ⊥ := by
      by_cases h_in : ∃ k : Fin 2, z ∈ Metric.ball (a k) (r_p k)
      · obtain ⟨k, hk⟩ := h_in
        have hza : z ≠ a k := by fin_cases k <;> simp [a, hz1, hz2]
        dsimp [v_punc]
        rw [Complex.puncturePotential_apply_of_mem v_out a r_p m_p
          (fun _ _ hij ↦ (hdisj hij).mono ball_subset_closedBall ball_subset_closedBall) hk,
          Complex.punctureDiscModel_apply_ne hza, ← EReal.coe_add]; exact EReal.coe_ne_bot _
      · push Not at h_in; dsimp [v_punc]; rw [hv_punc_out z h_in]; exact EReal.coe_ne_bot _
    by_cases hzU : z ∈ U₀
    · obtain ⟨ξ, _, hξ_eq, hφ₁_eq⟩ := hφ₁_mem_eval z (subset_closure hzU)
      have hw₁_ne : w₁ z ≠ ⊥ := by
        rw [hw₁_eq_of_ne z (fun h ↦ hz0 (by rw [← hξ_eq, ← hφ₁_eq, h, riemannMapExt_zero hU]))]
        exact EReal.coe_ne_bot _
      dsimp [u]; rw [ite_true_of hzU]
      split_ifs; exacts [fun hbot ↦ hw₁_ne (le_antisymm (hbot ▸ le_max_left _ _) bot_le), hw₁_ne]
    · dsimp [u]; rw [ite_false_of hzU]; exact hv_punc_ne_bot
  · intro z hz_norm hz_np
    have hz_nU₀ : z ∉ U₀ := fun hm ↦ by
      linarith only [mem_ball_zero_iff.mp (hU₀_cl_ball_A (subset_closure hm)), hr_glue_ge,
        hr_glue_lt, hz_norm]
    have hz_np' : ∀ k : Fin 2, z ∉ Metric.ball (a k) (r_p k) := fun k hk ↦ by
      fin_cases k <;> [exact hz_np (Or.inl hk); exact hz_np (Or.inr hk)]
    dsimp [u, v_punc]; rw [ite_false_of hz_nU₀, hv_punc_out z hz_np', hv_out_ge_half z hz_norm]
  · intro z ⟨hz_clU, hz_nV⟩; refine ⟨?_, hu_psh.lt_top (mem_univ z)⟩
    by_cases hzU : z ∈ U₀
    · obtain ⟨ξ, _, hξ_eq, hφ₁_eq⟩ := hφ₁_mem_eval z hz_clU
      have hξ_ge : midRadius τ 0 ≤ ‖ξ‖ := by
        by_contra! hlt; refine hz_nV ?_; rw [← hξ_eq]
        rw [midCollarDomain_apply]
        exact mem_image_of_mem _ (mem_ball_zero_iff.mpr hlt)
      have hw₁_pos : (0 : EReal) < w₁ z := by
        have hne : φ₁ z ≠ 0 := norm_ne_zero_iff.mp (by
          rw [hφ₁_eq]; linarith only [hξ_ge, (midRadius_bounds hτ 0).1, collarRadius_pos hτ 1])
        rw [hw₁_eq_of_ne z hne, EReal.coe_pos]
        exact mul_pos hC₁_pos (Real.log_pos ((one_lt_div (by linarith only [hr_tilde_gt1])).mpr
          (hr_tilde_hi.trans_le (hφ₁_eq ▸ hξ_ge))))
      dsimp [u]; rw [ite_true_of hzU]
      split_ifs; exacts [hw₁_pos.trans_le (le_max_left _ _), hw₁_pos]
    · have hnp : ∀ k : Fin 2, z ∉ Metric.ball (a k) (r_p k) :=
        fun k hk ↦ hU₀_disj_punc z hz_clU k (ball_subset_closedBall hk)
      dsimp [u, v_punc]
      rw [ite_false_of hzU, hv_punc_out z hnp,
        hv_out_le_glue z ((mem_ball_zero_iff.mp (hU₀_cl_ball_A hz_clU)).le.trans hr_glue_ge),
        hv_phi2_eq _ hz_nV, EReal.coe_pos]
      exact mul_pos hC₂_pos (lt_of_lt_of_le (mul_pos hc₀_pos (collarRadius_pos hτ 0))
        (h_ext.2.2.2.2.2 z ⟨hz_clU, by rwa [hU₀_open.interior_eq]⟩))
  · intro z hz
    have h1r_lt : 1 + collarRadius τ 1 < r_tilde := by
      dsimp [r_tilde]; rw [gluedRTilde_apply]
      linarith only [collarRadius_succ_le_half hτ 0, collarRadius_pos hτ 0]
    exact hu_subdisc (1 + collarRadius τ 1)
      ⟨by linarith only [collarRadius_pos hτ 1], h1r_lt⟩ z
      (by rwa [← closure_collarDomain hU hτ hρ_ext 1])
  · intro a₀ ha₀ δ hδ z hz
    obtain ⟨k, rfl⟩ : ∃ k : Fin 2, a₀ = a k := by
      rcases ha₀ with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, by simp [a]⟩]
    have hz_nU₀ : z ∉ U₀ := fun hm ↦ hU₀_disj_punc z (subset_closure hm) k
      (ball_subset_closedBall ((mem_ball.mp hz).trans
        (mul_lt_of_lt_one_left (by positivity) hδ.2)))
    have hsSup_eq : sSup (v_out '' Metric.closedBall (a k) (r_p k)) =
        sSup (w_out '' Metric.closedBall (a k) (r_p k)) := by
      congr 1; ext y; simp only [mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hv_out_ge_half x (hball_gt_half k x hx).le).symm.trans
        hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (hv_out_ge_half x (hball_gt_half k x hx).le).trans hxy⟩⟩
    dsimp [u, v_punc]; rw [ite_false_of hz_nU₀]
    simp only [← EReal.coe_mul, ← EReal.coe_sub]
    rw [show r_p k = τ 1 / 4 from rfl] at hsSup_eq
    exact (hv_punc_in k δ hδ z hz).trans_eq (by rw [hsSup_eq])

/-- Logarithm and squared-logarithm bounds in terms of `x ^ (q / 2)` and `x ^ q` for `1 ≤ x`
and `0 < q`. -/
theorem log_bound_of_rpow {x q : ℝ} (hx : 1 ≤ x) (hq : 0 < q) :
    Real.log x ≤ (2 / q) * x ^ (q / 2) ∧ Real.log x ^ 2 ≤ (4 / q ^ 2) * x ^ q := by
  have h1 : Real.log x ≤ (2 / q) * x ^ (q / 2) :=
    (real_log_le_rpow_div (by linarith : 0 < x) (half_pos hq)).trans_eq (by ring)
  have hsq : Real.log x ^ 2 ≤ ((2 / q) * x ^ (q / 2)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hx) h1 2
  have hpow : (x ^ (q / 2)) ^ 2 = x ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
  exact ⟨h1, hsq.trans_eq (by rw [mul_pow, hpow]; ring)⟩

/-- Puncture-ball upper bound on `Metric.ball a 4` from the `δ`-rescaled puncture estimate on
`Metric.ball a (δ * (τ₁ / 4))`. -/
theorem puncture_ball_four_le {u : ℂ → EReal} {w_out : ℂ → ℝ} {a : ℂ}
    {τ₁ m_punc c_p M_top target : ℝ} (hc_p : 0 < c_p) (_hM_pos : 0 < M_top)
    (hτ17 : 17 < τ₁) (hτ_exp : 16 * Real.exp (5 / c_p) < τ₁) (htarg : target ≤ 4 * M_top)
    (h_punc : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball a (δ * (τ₁ / 4)),
      u z ≤ ((sSup (w_out '' Metric.closedBall a (τ₁ / 4)) -
        (3 / 16 : ℝ) * (τ₁ / 4) ^ 2 * m_punc * Real.log (1 / δ) : ℝ) : EReal))
    (hsSup : sSup (w_out '' Metric.closedBall a (τ₁ / 4)) ≤ M_top)
    (hcoeff : (3 / 16 : ℝ) * (τ₁ / 4) ^ 2 * m_punc = c_p * M_top) :
    ∀ z ∈ Metric.ball a 4, u z ≤ ((-target : ℝ) : EReal) := by
  intro z hz
  have hδ : (16 / τ₁) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hzb : z ∈ Metric.ball a ((16 / τ₁) * (τ₁ / 4)) := by
    simpa [show (16 / τ₁) * (τ₁ / 4) = 4 by
      field_simp [(by linarith : τ₁ ≠ 0)]; norm_num] using hz
  have hlog : 5 / c_p < Real.log (1 / (16 / τ₁)) := by
    rw [one_div_div, ← Real.exp_lt_exp, Real.exp_log (by positivity)]
    exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 16)).mpr hτ_exp
  have hprod := mul_le_mul_of_nonneg_left hlog.le (show 0 ≤ c_p * M_top by positivity)
  rw [show c_p * M_top * (5 / c_p) = 5 * M_top by field_simp [hc_p.ne']] at hprod
  exact (h_punc (16 / τ₁) hδ z hzb).trans (EReal.coe_le_coe_iff.mpr (by rw [hcoeff]; linarith))

/-- Repaired Proposition 4.4 (`\label{prop:sh_u1}`): using the gluing radius `τ₁ / 2` (in place
of `A_U + 1`) and `EReal` codomain, for `τ 1` sufficiently large there exists a globally
subharmonic function `u₁ : ℂ → EReal` equal to `τ₁ * (‖z‖ - A_U) ^ α` outside
`B(-τ₁, τ₁ / 4) ∪ B(0, τ₁ / 2) ∪ B(τ₁, τ₁ / 4)`, strictly positive on `closure U₀ \ V₁`, and
at most `-3 * τ₁ ^ α` on `B(-τ₁, 4) ∪ closure U₁ ∪ B(τ₁, 4)`. -/
theorem prop_sh_u1 {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∃ u₁ : ℂ → EReal,
        Complex.IsPlurisubharmonicOn u₁ Set.univ ∧ u₁ 0 = ⊥ ∧
        (∀ z : ℂ, z ∉ ({(0 : ℂ), -(τ 1 : ℂ), (τ 1 : ℂ)} : Set ℂ) → u₁ z ≠ ⊥ ∧ u₁ z ≠ ⊤) ∧
        (∀ z : ℂ, z ∉ Metric.ball (-(τ 1 : ℂ)) (τ 1 / 4) ∪ Metric.ball (0 : ℂ) (τ 1 / 2) ∪
            Metric.ball (τ 1 : ℂ) (τ 1 / 4) →
          u₁ z = ((τ 1 * (‖z‖ - domainOuterRadius U τ) ^ α : ℝ) : EReal)) ∧
        (∀ z ∈ closure (collarDomain U τ 0) \ midCollarDomain U τ 0,
          (0 : EReal) < u₁ z ∧ u₁ z < ⊤) ∧
        (∀ z ∈ Metric.ball (-(τ 1 : ℂ)) 4 ∪ closure (collarDomain U τ 1) ∪
            Metric.ball (τ 1 : ℂ) 4,
          u₁ z ≤ ((-3 * τ 1 ^ α : ℝ) : EReal)) := by
  have hα_pos : 0 < α := hα.1
  obtain ⟨r_in, R_out, c₀, A_max, hr_in_pos, hR_gt1, hc₀_pos, _, h_bnd⟩ :=
    exterior_log_norm_collar_bounds hU
  let T_ext := Real.exp (Real.exp (2 / riemannExtRadius U))
  let r_glue := max (A_max / α + 1) (2 * R_out); let B_gl := 2 * r_glue ^ α / Real.log 2
  let K_c := (72 / c₀) * (16 / α ^ 2) + B_gl * (4 / α) +
    ((72 / c₀) * (4 / α) + B_gl) * |Real.log (2 * r_in)| + 1
  let c_p := 3 * α ^ 2 / 800
  let T := max (max (max T_ext (2 * r_in)) (max (4 * r_glue) (8 * A_max / (3 * α))))
    (max (max 17 (4 * A_max)) (max ((4 * K_c + 1) ^ (2 / α)) (16 * Real.exp (5 / c_p))))
  refine ⟨T, lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))), fun τ hτ hT ↦ ?_⟩
  simp only [T, max_lt_iff] at hT
  rcases hT with ⟨⟨⟨hT_ext, hτ1_in_lt⟩, ⟨hτ1_gt_4rg, hτ1_gt_Aα⟩⟩,
    ⟨⟨hτ1_gt17, hτ1_gt_4A⟩, ⟨hτ1_gt_Kc, hτ1_gt_punc⟩⟩⟩
  have hτ1_pos : 0 < τ 1 := by linarith only [hτ1_gt17]
  have hτ1_ge1 : 1 ≤ τ 1 := by linarith only [hτ1_gt17]
  have hρ₀ : collarRadius τ 0 < riemannExtRadius U / 2 := by
    have h1 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hT_ext)).mpr hT_ext
    have h2 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
    rw [collarRadius_apply]
    exact (one_div_lt_one_div_of_lt (div_pos two_pos (riemannExtRadius_pos hU)) h2).trans_eq
      (by field_simp)
  have h_ext := h_bnd α τ hτ hρ₀; let A_U := domainOuterRadius U τ
  have hA_max_le : A_U ≤ A_max := h_ext.2.2.1
  have hA_ge1 : 1 ≤ A_U := by
    dsimp [A_U]; linarith only [domainOuterRadius_apply U τ,
      Metric.diam_nonneg (s := collarDomain U τ 0)]
  have hA_pos : 0 < A_U := by linarith only [hA_ge1]
  have hA_lt : A_U < A_U / α := by rw [lt_div_iff₀ hα_pos]; nlinarith only [hα_pos, hα.2, hA_ge1]
  have hA_div_rg : A_U / α < r_glue :=
    (by linarith only [div_le_div_of_nonneg_right hA_max_le hα_pos.le] :
      A_U / α < A_max / α + 1).trans_le (le_max_left _ _)
  have hr_glue_ge_A : A_U ≤ r_glue := (hA_lt.trans hA_div_rg).le
  have h2R_le_rg : 2 * R_out ≤ r_glue := le_max_right _ _
  have hrg_pos : 0 < r_glue := lt_of_lt_of_le hA_pos hr_glue_ge_A
  let r_tilde := gluedRTilde τ
  have hr_tilde_lo : 1 + collarRadius τ 1 < r_tilde := by
    dsimp [r_tilde]; rw [gluedRTilde_apply]
    linarith only [collarRadius_succ_le_half hτ 0, collarRadius_pos hτ 0]
  let C₁ := 3 * τ 1 ^ α / Real.log (r_tilde / (1 + collarRadius τ 1))
  let C₂ := max ((3 / (2 * c₀)) * C₁) (B_gl * τ 1)
  obtain ⟨hlog_den_pos, _, hC₂_log⟩ := glued_C₁_C₂_bounds hα hτ hr_in_pos hc₀_pos
    (B := B_gl * τ 1) (p := α) (τ_pow := τ 1 ^ α)
    (mul_nonneg (by positivity) hτ1_pos.le) (Real.rpow_nonneg hτ1_pos.le α) hτ1_in_lt.le rfl
  have hlog_rt_pos : 0 < Real.log (r_tilde / (1 + collarRadius τ 1)) := hlog_den_pos
  have hC₁_pos : 0 < C₁ :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hτ1_pos α)) hlog_rt_pos
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let m_punc := τ 1 * (α ^ 2 / 2) * (5 * τ 1 / 4) ^ (α - 2)
  let w_out : ℂ → ℝ := fun z ↦ τ 1 * (‖z‖ - A_U) ^ α
  have hw_cont : ∀ z : ℂ, r_glue ≤ ‖z‖ → ContinuousAt w_out z := fun z hz ↦
    (rpow_sub_laplacian_eq hA_pos (hA_lt.trans (hA_div_rg.trans_le hz))).1.continuousAt
  have hw_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (w_out z : EReal))
      {z : ℂ | r_glue < ‖z‖} := by
    refine (Complex.isPlurisubharmonicOn_coe_iff_laplacian_nonneg_of_contDiffOn
      (isOpen_lt continuous_const continuous_norm)
      (fun z hz ↦ (rpow_sub_laplacian_eq hA_pos (hr_glue_ge_A.trans_lt hz)).1.contDiffWithinAt)).2
      fun z hz ↦ ?_
    have hzn : 0 < ‖z‖ := lt_trans hA_pos (hr_glue_ge_A.trans_lt hz)
    rw [(rpow_sub_laplacian_eq hA_pos (hr_glue_ge_A.trans_lt hz)).2]
    have hsub_nn : 0 ≤ α - A_U / ‖z‖ := by
      rw [sub_nonneg, div_le_iff₀ hzn, mul_comm]
      exact ((div_lt_iff₀ hα_pos).mp (hA_div_rg.trans hz)).le
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_pos_of_pos (by linarith only [hr_glue_ge_A.trans_lt hz]) _).le) hsub_nn
  have hw_glue_in : ∀ ζ ∈ Metric.sphere (0 : ℂ) r_glue,
      w_out ζ < C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ := by
    intro ζ hζ; have hζ_norm : ‖ζ‖ = r_glue := mem_sphere_zero_iff_norm.mp hζ
    have hφ2 := (h_ext.2.2.2.2.1 ζ (by linarith only [hζ_norm, h2R_le_rg, hR_gt1])).2
    have h2_le : (2 : ℝ) ≤ ‖ζ‖ / R_out :=
      (le_div_iff₀ (by linarith only [hR_gt1])).mpr (by linarith only [hζ_norm, h2R_le_rg])
    have hlog2 := Real.log_le_log zero_lt_two (h2_le.trans hφ2)
    have hw_ub : w_out ζ ≤ τ 1 * r_glue ^ α := by
      dsimp [w_out]; rw [hζ_norm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by linarith only [hA_pos, hr_glue_ge_A]) (by linarith only [hA_pos]) hα_pos.le)
        hτ1_pos.le
    calc w_out ζ ≤ τ 1 * r_glue ^ α := hw_ub
      _ < 2 * τ 1 * r_glue ^ α := by linarith only [show 0 < τ 1 * r_glue ^ α by positivity]
      _ = (B_gl * τ 1) * Real.log 2 := by dsimp [B_gl]; field_simp [(Real.log_pos one_lt_two).ne']
      _ ≤ C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ :=
          mul_le_mul (le_max_right _ _) hlog2 (Real.log_pos one_lt_two).le hC₂_pos.le
  have hw_glue_out : ∀ ζ ∈ Metric.sphere (0 : ℂ) (τ 1 / 2),
      C₂ * Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ < w_out ζ := by
    intro ζ hζ; have hζ_norm : ‖ζ‖ = τ 1 / 2 := mem_sphere_zero_iff_norm.mp hζ
    have hζ_compl := (h_ext.2.2.2.2.1 ζ
      (by linarith only [hζ_norm, hτ1_gt_4rg, h2R_le_rg, hR_gt1])).1
    have hlog_ub : Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) ζ‖ ≤
        Real.log (τ 1 / (2 * r_in)) := by
      refine Real.log_le_log ?_ ((h_ext.2.2.2.1 ζ hζ_compl).trans_eq (by rw [hζ_norm]; ring))
      have h := (Complex.exteriorConformalMap_bijOn_compl_closure (isJordanDomain_midCollarDomain
        hU hτ (hρ₀.trans (half_lt_self (riemannExtRadius_pos hU))))).mapsTo hζ_compl
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h; linarith only [h]
    obtain ⟨hlog_pow, hlog_sq⟩ := log_bound_of_rpow hτ1_ge1 (half_pos hα_pos)
    rw [show (2 : ℝ) / (α / 2) = 4 / α by ring, show (α / 2) / 2 = α / 4 by ring] at hlog_pow
    rw [show (4 : ℝ) / (α / 2) ^ 2 = 16 / α ^ 2 by ring] at hlog_sq
    have hτa_le : τ 1 ^ α ≤ τ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hτ1_ge1 hα.2.le).trans_eq (Real.rpow_one _)
    have hτ1_pow : τ 1 ≤ τ 1 ^ (1 + α / 2) := (Real.rpow_one (τ 1)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hτ1_ge1 (by linarith only [hα_pos]))
    have hτ_split : τ 1 * τ 1 ^ (α / 2) = τ 1 ^ (1 + α / 2) := by
      rw [Real.rpow_add hτ1_pos, Real.rpow_one]
    have hlog_le2 : Real.log (τ 1) ≤ (4 / α) * τ 1 ^ (α / 2) := hlog_pow.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hτ1_ge1
        (by linarith only [hα_pos])) (by positivity))
    have h1 : Real.log (τ 1) ^ 2 * τ 1 ^ α ≤ (16 / α ^ 2) * τ 1 ^ (1 + α / 2) :=
      (mul_le_mul hlog_sq hτa_le (by positivity) (by positivity)).trans_eq
        (by rw [mul_assoc, mul_comm _ (τ 1), hτ_split])
    have h2 : Real.log (τ 1) * τ 1 ^ α ≤ (4 / α) * τ 1 ^ (1 + α / 2) :=
      (mul_le_mul hlog_le2 hτa_le (by positivity) (by positivity)).trans_eq
        (by rw [mul_assoc, mul_comm _ (τ 1), hτ_split])
    have hC2_ub : C₂ * Real.log (τ 1 / (2 * r_in)) ≤ K_c * τ 1 ^ (1 + α / 2) := by
      have hB1 : B_gl * τ 1 * Real.log (τ 1) ≤ B_gl * (4 / α) * τ 1 ^ (1 + α / 2) :=
        (mul_le_mul_of_nonneg_left hlog_le2 (by positivity)).trans_eq (by rw [← hτ_split]; ring)
      have hB2 : B_gl * τ 1 * |Real.log (2 * r_in)| ≤
          B_gl * |Real.log (2 * r_in)| * τ 1 ^ (1 + α / 2) :=
        (mul_le_mul_of_nonneg_left hτ1_pow (by positivity)).trans_eq' (by ring)
      have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 72 / c₀ by positivity)
      have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (72 / c₀) * |Real.log (2 * r_in)| by
        positivity)
      have hsum := add_le_add (add_le_add h1' h2') (add_le_add hB1 hB2)
      have hrhs : ((72 / c₀) * Real.log (τ 1) ^ 2 +
          (72 / c₀) * |Real.log (2 * r_in)| * Real.log (τ 1)) * τ 1 ^ α +
          B_gl * τ 1 * (Real.log (τ 1) + |Real.log (2 * r_in)|) =
          72 / c₀ * (Real.log (τ 1) ^ 2 * τ 1 ^ α) +
            72 / c₀ * |Real.log (2 * r_in)| * (Real.log (τ 1) * τ 1 ^ α) +
            (B_gl * τ 1 * Real.log (τ 1) + B_gl * τ 1 * |Real.log (2 * r_in)|) := by ring
      have hp : 0 ≤ τ 1 ^ (1 + α / 2) := (Real.rpow_pos_of_pos hτ1_pos _).le
      refine hC₂_log.trans (hrhs ▸ hsum.trans ?_)
      dsimp [K_c]; nlinarith only [hp]
    have hKc_lt : K_c * τ 1 ^ (1 + α / 2) < (1 / 4 : ℝ) * τ 1 ^ (1 + α) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hτ1_gt_Kc (half_pos hα_pos)
      rw [← Real.rpow_mul (by positivity), show (2 / α) * (α / 2) = 1 by field_simp [hα_pos.ne'],
        Real.rpow_one] at hpow
      have hmul := mul_lt_mul_of_pos_right
        (show K_c < (1 / 4 : ℝ) * τ 1 ^ (α / 2) by linarith only [hpow])
        (Real.rpow_pos_of_pos hτ1_pos (1 + α / 2))
      have hadd : τ 1 ^ (α / 2) * τ 1 ^ (1 + α / 2) = τ 1 ^ (1 + α) := by
        rw [← Real.rpow_add hτ1_pos]; congr 1; ring
      have hrew : (1 / 4 : ℝ) * τ 1 ^ (α / 2) * τ 1 ^ (1 + α / 2) =
          (1 / 4 : ℝ) * (τ 1 ^ (α / 2) * τ 1 ^ (1 + α / 2)) := by ring
      linarith only [hmul, hadd, hrew]
    have hw_lb : (1 / 4 : ℝ) * τ 1 ^ (1 + α) ≤ w_out ζ := by
      have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num)
          (by norm_num : (1 / 4 : ℝ) ≤ 1) hα.2.le
      have hrpow : (1 / 4 : ℝ) * τ 1 ^ α ≤ (‖ζ‖ - A_U) ^ α :=
        (mul_le_mul_of_nonneg_right h14 (by positivity)).trans <|
          (by rw [← Real.mul_rpow (by norm_num) hτ1_pos.le]; ring_nf :
            (1 / 4 : ℝ) ^ α * τ 1 ^ α = (τ 1 / 4) ^ α).trans_le <|
            Real.rpow_le_rpow (by linarith only [hτ1_pos])
              (by rw [hζ_norm]; linarith only [hτ1_gt_4A, hA_max_le]) hα_pos.le
      exact (mul_le_mul_of_nonneg_left hrpow hτ1_pos.le).trans_eq'
        (by rw [Real.rpow_add hτ1_pos, Real.rpow_one]; ring)
    exact ((mul_le_mul_of_nonneg_left hlog_ub hC₂_pos.le).trans hC2_ub).trans_lt
      (hKc_lt.trans_le hw_lb)
  have hw_lap : ∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ), ∀ z ∈ Metric.ball a (τ 1 / 4),
      ContDiffAt ℝ 2 w_out z ∧ m_punc ≤ Δ w_out z := by
    intro a ha z hz; have hna : ‖a‖ = τ 1 := by rcases ha with rfl | rfl <;>
      simp [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le]
    have hdist : ‖z - a‖ < τ 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hz
    have hz_lo : 3 * τ 1 / 4 ≤ ‖z‖ := by
      have h := norm_sub_norm_le a z; rw [norm_sub_rev, hna] at h; linarith only [h, hdist]
    have hz_hi : ‖z‖ ≤ 5 * τ 1 / 4 := by
      have h := norm_le_norm_add_norm_sub' z a; rw [hna] at h; linarith only [h, hdist]
    have hAz : A_U < ‖z‖ := by linarith only [hA_pos, hτ1_gt_4A, hA_max_le, hz_lo]
    have hcr := rpow_sub_laplacian_eq (α := α) (τ₁ := τ 1) hA_pos hAz
    refine ⟨hcr.1, ?_⟩; rw [hcr.2]
    have hA_div : A_U / ‖z‖ ≤ α / 2 := by
      rw [div_le_iff₀ (by linarith only [hA_pos, hAz])]
      have h1 : A_U ≤ (3 / 8 : ℝ) * α * τ 1 := by
        have h' := mul_le_mul_of_nonneg_right hτ1_gt_Aα.le (show 0 ≤ 3 * α by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at h'; linarith only [h', hA_max_le]
      nlinarith only [h1, hz_lo, hα_pos]
    have hrpow_le : (5 * τ 1 / 4) ^ (α - 2) ≤ (‖z‖ - A_U) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (x := ‖z‖ - A_U) (y := 5 * τ 1 / 4)
        (by linarith only [hAz]) (by linarith only [hA_pos, hz_hi]) (by linarith only [hα.2])
    have h54 : 5 * τ 1 / 4 = τ 1 * (5 / 4) := by ring
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
      (show α / 2 ≤ α - A_U / ‖z‖ by linarith only [hA_div])
      (by positivity) (by positivity)).trans_eq' (by dsimp [m_punc]; rw [h54]; ring)
  obtain ⟨u₁, hu₁_psh, hu₁_bot, hu₁_fin, hu₁_out, hu₁_pos, hu₁_U₁, hu₁_punc, _⟩ :=
    exists_glued_outer_weight hU hτ hc₀_pos hρ₀ h_ext hr_glue_ge_A
      (by linarith only [hτ1_gt_4rg, hrg_pos]) (by linarith only [hτ1_gt17]) hC₁_pos hC₂_pos
      (by positivity) (le_max_left _ _) hw_cont hw_psh hw_glue_in hw_glue_out
      (fun a ha z hz ↦ (hw_lap a ha z hz).1.contDiffWithinAt)
      (fun a ha z hz ↦ (hw_lap a ha z hz).2)
  refine ⟨u₁, hu₁_psh, hu₁_bot, hu₁_fin, ?_, hu₁_pos, ?_⟩
  · intro z hz
    exact hu₁_out z (not_lt.mp (fun h ↦ hz (Or.inl (Or.inr (mem_ball_zero_iff.mpr h)))))
      (by rintro (h | h); exacts [hz (Or.inl (Or.inl h)), hz (Or.inr h)])
  · intro z hz
    have hball_le : ∀ a ∈ ({(-(τ 1 : ℂ)), (τ 1 : ℂ)} : Set ℂ),
        ∀ w ∈ Metric.ball a 4, u₁ w ≤ ((-3 * τ 1 ^ α : ℝ) : EReal) := by
      intro a ha
      have hna : ‖a‖ = τ 1 := by rcases ha with rfl | rfl <;>
        simp [Complex.norm_real, Real.norm_of_nonneg hτ1_pos.le]
      have hsSup : sSup (w_out '' Metric.closedBall a (τ 1 / 4)) ≤
          (5 / 4 : ℝ) ^ α * τ 1 ^ (1 + α) := by
        refine csSup_le ⟨w_out a, mem_image_of_mem w_out
          (mem_closedBall_self (div_nonneg hτ1_pos.le zero_le_four))⟩ ?_
        rintro _ ⟨w, hw, rfl⟩; rw [mem_closedBall, dist_eq_norm] at hw
        have hwn : ‖w‖ ≤ 5 * τ 1 / 4 :=
          (norm_le_norm_add_norm_sub' w a).trans (by linarith only [hna, hw])
        have hwa : 0 ≤ ‖w‖ - A_U := by
          have h := norm_sub_norm_le a w; rw [norm_sub_rev, hna] at h
          linarith only [h, hw, hτ1_gt_4A, hA_max_le, hτ1_pos]
        calc w_out w ≤ τ 1 * (5 * τ 1 / 4) ^ α :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hwa (show ‖w‖ - A_U ≤ 5 * τ 1 / 4 by
                  linarith only [hwn, hA_pos]) hα_pos.le) hτ1_pos.le
          _ = (5 / 4 : ℝ) ^ α * τ 1 ^ (1 + α) := by
              rw [show 5 * τ 1 / 4 = (5 / 4 : ℝ) * τ 1 by ring,
                Real.mul_rpow (by norm_num) hτ1_pos.le, ← mul_assoc, mul_comm (τ 1) _, mul_assoc,
                Real.rpow_add hτ1_pos, Real.rpow_one]
      have hcoeff : (3 / 16 : ℝ) * (τ 1 / 4) ^ 2 * m_punc =
          c_p * ((5 / 4 : ℝ) ^ α * τ 1 ^ (1 + α)) := by
        dsimp [m_punc, c_p]
        rw [show 5 * τ 1 / 4 = (5 / 4 : ℝ) * τ 1 by ring, Real.mul_rpow (by norm_num) hτ1_pos.le,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 5 / 4), Real.rpow_sub hτ1_pos,
          show ((5 / 4 : ℝ) ^ (2 : ℝ)) = 25 / 16 by norm_num,
          show τ 1 ^ (2 : ℝ) = τ 1 ^ 2 by norm_cast]
        have h1a : τ 1 * τ 1 ^ α = τ 1 ^ (1 + α) := by rw [Real.rpow_add hτ1_pos, Real.rpow_one]
        field_simp [hτ1_pos.ne']; rw [← h1a]; ring
      have htarg : 3 * τ 1 ^ α ≤ 4 * ((5 / 4 : ℝ) ^ α * τ 1 ^ (1 + α)) := by
        have h1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 5 / 4) hα_pos.le
        have h2 := Real.rpow_le_rpow_of_exponent_le hτ1_ge1
          (by linarith only [hα_pos] : α ≤ 1 + α)
        nlinarith only [h1, h2, Real.rpow_pos_of_pos hτ1_pos α]
      simpa [neg_mul] using puncture_ball_four_le (by positivity) (by positivity) hτ1_gt17
        hτ1_gt_punc htarg (hu₁_punc a ha) hsSup hcoeff
    rcases hz with (hz | hz) | hz
    · exact hball_le (-(τ 1 : ℂ)) (Or.inl rfl) z hz
    · have heq : C₁ * Real.log ((1 + collarRadius τ 1) / gluedRTilde τ) = -3 * τ 1 ^ α := by
        dsimp [C₁]
        have hρ1_pos : 0 < 1 + collarRadius τ 1 := by linarith only [collarRadius_pos hτ 1]
        have hrt_pos : 0 < r_tilde := by linarith only [hr_tilde_lo, hρ1_pos]
        rw [Real.log_div hρ1_pos.ne' hrt_pos.ne',
          show Real.log (1 + collarRadius τ 1) - Real.log r_tilde =
            -(Real.log r_tilde - Real.log (1 + collarRadius τ 1)) by ring,
          ← Real.log_div hrt_pos.ne' hρ1_pos.ne', div_mul_eq_mul_div, mul_neg, neg_div,
          mul_div_cancel_right₀ _ hlog_rt_pos.ne', neg_mul]
      exact (hu₁_U₁ z hz).trans_eq (by rw [heq])
    · exact hball_le (τ 1 : ℂ) (Or.inr rfl) z hz

end Papers.arxiv_2511_23343
