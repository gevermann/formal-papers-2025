module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and
Santos Richard Wieller Sanguino Bejarano, "Analyticity for Double Wall Carbon Nanotubes Modeled as
Timoshenko Beams with Kelvin-Voigt and Intermediate Damping", arXiv:2510.09865 (v1),
https://arxiv.org/abs/2510.09865v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_09865.SingleTimoshenkoOperator
public import PaperLib.Analysis.Semigroups.GearhartPruss

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Single Timoshenko Beam System: Well-Posedness and Uniform Exponential Stability

Formalizes contraction semigroup generation and uniform exponential stability for Section 6 of
the source paper on `TimoshenkoPhaseSpace q` under standard Lean axioms:

* `dissipation_bound_imag_shift`, `exists_timoshenko_imag_shift_bound`,
  `zero_mem_resolventSet_timoshenkoOperator` ($\alpha \in [0, 1]$).
* `timoshenkoSemigroup`, `timoshenkoSemigroup_isComplexLinear`,
  `timoshenkoSemigroup_complexGenerator`, `timoshenkoEnergy_orbit_le`.
* `imag_mem_resolventSet_and_norm_resolvent_le`, `imag_mem_resolventSet_timoshenkoOperator`,
  `timoshenkoSemigroup_isUniformlyExponentiallyStable`, and physical stability witnesses on
  `TimoshenkoCoefficients.physical` for $\alpha = 1/4$ and $\alpha = 1/2$.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 6:
  `\label{TEq1.1}`–`\label{TEq1.4}`, `\label{Lemma10}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set TauCeti.Semigroups Topology
open scoped InnerProductSpace LinearPMap NNReal Real

private lemma re_inner_self_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private lemma im_inner_self_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).im = 0 := by simpa using inner_self_im (𝕜 := ℂ) x

private lemma re_inner_le_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪x, y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm x y)

private lemma re_inner_le_mul_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w ca cb n₁ n₂ : ℝ} (hw : 0 ≤ w) {x y : E}
    (hx : ‖x‖ ≤ ca * n₁) (hy : ‖y‖ ≤ cb * n₂) :
    w * (⟪x, y⟫_ℂ).re ≤ (w * ca * cb) * (n₁ * n₂) :=
  ((mul_le_mul_of_nonneg_left (re_inner_le_norm x y) hw).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg y)
      ((norm_nonneg x).trans hx)) hw)).trans_eq (by ring)

private lemma norm_ofReal_mul_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {w c n : ℝ} (hw : 0 ≤ w) {x y : E} (hy : ‖y‖ ≤ c * n) :
    ‖(w : ℂ) * ⟪x, y⟫_ℂ‖ ≤ (w * ‖x‖ * c) * n := by
  rw [norm_mul, Complex.norm_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) hw).trans_eq (by ring)

private lemma re_imag_mul_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℝ) (x : E) : (((lam : ℂ) * Complex.I) * ⟪x, x⟫_ℂ).re = 0 := by
  rw [Complex.mul_re, im_inner_self_c]; simp

private lemma young_weighted {a b k ε : ℝ} (hε : 0 < ε) :
    k * (a * b) ≤ (ε / 2) * a ^ 2 + (k ^ 2 / (2 * ε)) * b ^ 2 := by
  have hdiv := div_nonneg (sq_nonneg (ε * a - k * b)) (mul_pos zero_lt_two hε).le
  linarith [show (ε * a - k * b) ^ 2 / (2 * ε) =
    (ε / 2) * a ^ 2 + (k ^ 2 / (2 * ε)) * b ^ 2 - k * (a * b) by field_simp [hε.ne']; ring]

/-! ### 1. Imaginary-Shift Dissipation and Coercivity Estimates -/

/-- Dissipation bound along imaginary shifts:
$\gamma_1 \|\tilde{u}_x - \tilde{v}\|^2 + \gamma_2 \|A_*^{\alpha/2} \tilde{v}\|^2 \le
\|(i\lambda I - \mathbb{B}_1) U\| \|U\|$. -/
theorem dissipation_bound_imag_shift (q : TimoshenkoCoefficients) (α : ℝ) (lam : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    q.γ₁ * ‖timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot‖ ^ 2 +
      q.γ₂ * ‖timoshenkoNeumannRpow q (α / 2)
        ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩‖ ^ 2 ≤
      ‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U‖ *
        ‖(U : TimoshenkoPhaseSpace q)‖ := by
  set F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
  have hre : (⟪F, (U : TimoshenkoPhaseSpace q)⟫_ℂ).re =
      -(⟪timoshenkoOperator q α U, (U : TimoshenkoPhaseSpace q)⟫_ℂ).re := by
    rw [inner_sub_left, inner_smul_left]
    have hconj : starRingEnd ℂ ((lam : ℂ) * Complex.I) = -((lam : ℂ) * Complex.I) := by simp
    rw [hconj, neg_mul, Complex.sub_re, Complex.neg_re, re_imag_mul_inner_self, neg_zero, zero_sub]
  have hle := re_inner_le_norm F (U : TimoshenkoPhaseSpace q)
  rw [hre, re_inner_timoshenkoOperator_eq] at hle; linarith

private lemma inner_smul_imag_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z : ℂ} (hz : starRingEnd ℂ z = -z) {x y f : E} (h : z • x = y + f) :
    ⟪x, z • y⟫_ℂ = -(⟪y, y⟫_ℂ + ⟪f, y⟫_ℂ) := by
  rw [inner_smul_right]
  have h1 : ⟪z • x, y⟫_ℂ = -z * ⟪x, y⟫_ℂ := by rw [inner_smul_left, hz]
  rw [h, inner_add_left, neg_mul] at h1; exact neg_eq_iff_eq_neg.mp h1.symm

private lemma potential_energy_re_identity (q : TimoshenkoCoefficients) {α : ℝ}
    (hα_half : α / 2 ≤ 1 / 2) (lam : ℝ) (U : (timoshenkoOperator q α).domain) :
    let F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
    q.κ₁ * ‖timoshenkoShear q U.1‖ ^ 2 + q.b₁ * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 =
      q.ρ₁ * ‖U.1.uDot‖ ^ 2 + q.ρ₂ * ‖U.1.vDot‖ ^ 2 +
      q.ρ₁ * (⟪(U.1.u : intervalL2 0 q.l), F.uDot⟫_ℂ).re +
      q.ρ₂ * (⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl), F.vDot⟫_ℂ).re +
      q.ρ₁ * (⟪(F.u : intervalL2 0 q.l), U.1.uDot⟫_ℂ).re +
      q.ρ₂ * (⟪(F.v : intervalZeroMeanL2 0 q.l q.hl), U.1.vDot⟫_ℂ).re +
      q.γ₁ * (⟪timoshenkoDirichletDeriv q U.1.u, timoshenkoDirichletDeriv q F.u⟫_ℂ).re +
      q.γ₁ * (⟪timoshenkoShear q U.1, U.1.vDot⟫_ℂ).re +
      q.γ₂ * (⟪timoshenkoNeumannRpow q (α / 2)
          ⟨(U.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half U.1.v.2⟩,
        timoshenkoNeumannRpow q (α / 2)
          ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩⟫_ℂ).re +
      q.γ₁ * (⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl),
        timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩⟫_ℂ).re := by
  intro F; let z : ℂ := (lam : ℂ) * Complex.I
  have hz_conj : starRingEnd ℂ z = -z := by simp [z]
  have hFu_dom : ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ = z • U.1.u - F.u := by
    have h : F.u = z • U.1.u - ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ := by
      simp only [F, TimoshenkoPhaseSpace.sub_u, TimoshenkoPhaseSpace.smul_u, timoshenkoOperator_u]
      rfl
    rw [h]; abel
  have hFv_dom : ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩ = z • U.1.v - F.v := by
    have h : F.v = z • U.1.v - ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩ := by
      simp only [F, TimoshenkoPhaseSpace.sub_v, TimoshenkoPhaseSpace.smul_v, timoshenkoOperator_v]
      rfl
    rw [h]; abel
  have hFu_val : z • (U.1.u : intervalL2 0 q.l) = U.1.uDot + (F.u : intervalL2 0 q.l) := by
    have h := congrArg (fun x : (timoshenkoDirichletRpow q (1 / 2)).domain ↦
      (x : intervalL2 0 q.l)) hFu_dom
    dsimp only at h; rw [Submodule.coe_sub, SetLike.val_smul] at h
    exact eq_add_of_sub_eq h.symm
  have hFv_val : z • (U.1.v : intervalZeroMeanL2 0 q.l q.hl) =
      U.1.vDot + (F.v : intervalZeroMeanL2 0 q.l q.hl) := by
    have h := congrArg (fun x : (timoshenkoNeumannRpow q (1 / 2)).domain ↦
      (x : intervalZeroMeanL2 0 q.l q.hl)) hFv_dom
    dsimp only at h; rw [Submodule.coe_sub, SetLike.val_smul] at h
    exact eq_add_of_sub_eq h.symm
  have hFv_rpow : timoshenkoNeumannRpow q (α / 2)
      ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩ =
      z • timoshenkoNeumannRpow q (α / 2)
          ⟨(U.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half U.1.v.2⟩ -
        timoshenkoNeumannRpow q (α / 2)
          ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩ := by
    have h : (⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩ :
        (timoshenkoNeumannRpow q (α / 2)).domain) =
        z • ⟨(U.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half U.1.v.2⟩ -
          ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩ := by
      apply Subtype.ext; rw [Submodule.coe_sub, SetLike.val_smul]
      exact eq_sub_of_add_eq hFv_val.symm
    rw [h, LinearPMap.map_sub, LinearPMap.map_smul]
  have hdsh_u : ⟪timoshenkoDirichletDeriv q U.1.u,
      timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot⟫_ℂ =
      z * ⟪timoshenkoDirichletDeriv q U.1.u, timoshenkoDirichletDeriv q U.1.u⟫_ℂ -
      ⟪timoshenkoDirichletDeriv q U.1.u, timoshenkoDirichletDeriv q F.u⟫_ℂ -
      ⟪timoshenkoShear q U.1, U.1.vDot⟫_ℂ -
      ⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl), U.1.vDot⟫_ℂ := by
    have hsp : timoshenkoDirichletDeriv q U.1.u =
        timoshenkoShear q U.1 + (U.1.v : intervalZeroMeanL2 0 q.l q.hl) := by
      rw [timoshenkoShear_apply]; abel
    rw [inner_sub_right, hFu_dom, map_sub, map_smul, inner_sub_right, inner_smul_right]
    conv_lhs => rhs; rw [hsp, inner_add_left]
    ring
  have hFuDot : F.uDot = z • U.1.uDot - (timoshenkoOperator q α U).uDot := by
    simp only [F, TimoshenkoPhaseSpace.sub_uDot, TimoshenkoPhaseSpace.smul_uDot]; rfl
  have hFvDot : F.vDot = z • U.1.vDot - (timoshenkoOperator q α U).vDot := by
    simp only [F, TimoshenkoPhaseSpace.sub_vDot, TimoshenkoPhaseSpace.smul_vDot]; rfl
  have hre_u := congrArg Complex.re (show (q.ρ₁ : ℂ) * ⟪(U.1.u : intervalL2 0 q.l), F.uDot⟫_ℂ =
      (q.ρ₁ : ℂ) * ⟪(U.1.u : intervalL2 0 q.l), z • U.1.uDot⟫_ℂ -
      (q.ρ₁ : ℂ) * ⟪(U.1.u : intervalL2 0 q.l), (timoshenkoOperator q α U).uDot⟫_ℂ by
    rw [← mul_sub, ← inner_sub_right, hFuDot])
  rw [inner_smul_imag_eq hz_conj hFu_val, inner_timoshenkoOperator_uDot, hdsh_u] at hre_u
  have hre_v := congrArg Complex.re (show
      (q.ρ₂ : ℂ) * ⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl), F.vDot⟫_ℂ =
      (q.ρ₂ : ℂ) * ⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl), z • U.1.vDot⟫_ℂ -
      (q.ρ₂ : ℂ) * ⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl),
        (timoshenkoOperator q α U).vDot⟫_ℂ by
    rw [← mul_sub, ← inner_sub_right, hFvDot])
  rw [inner_smul_imag_eq hz_conj hFv_val,
    inner_timoshenkoOperator_vDot q α U U.1.v (neumann_dom_mono q hα_half U.1.v.2),
    hFv_rpow, inner_sub_right, inner_smul_right, inner_sub_right] at hre_v
  have hz1 : (z * ⟪timoshenkoDirichletDeriv q U.1.u, timoshenkoDirichletDeriv q U.1.u⟫_ℂ).re = 0 :=
    re_imag_mul_inner_self lam _
  have hz2 : (z * ⟪timoshenkoNeumannRpow q (α / 2)
        ⟨(U.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half U.1.v.2⟩,
      timoshenkoNeumannRpow q (α / 2)
        ⟨(U.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half U.1.v.2⟩⟫_ℂ).re =
      0 :=
    re_imag_mul_inner_self lam _
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, re_inner_self_c,
    hz1, hz2] at hre_u hre_v
  have hsh_re : q.κ₁ * ((⟪timoshenkoDirichletDeriv q U.1.u, timoshenkoShear q U.1⟫_ℂ).re -
      (⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl), timoshenkoShear q U.1⟫_ℂ).re) =
      q.κ₁ * ‖timoshenkoShear q U.1‖ ^ 2 := by
    rw [← Complex.sub_re, ← inner_sub_left, ← timoshenkoShear_apply, re_inner_self_c]
  linarith

/-- Uniform imaginary-shift coercive estimate $\|U\|_{\mathcal{H}_1}^2 \le C \|(i\lambda I -
\mathbb{B}_1) U\|_{\mathcal{H}_1} \|U\|_{\mathcal{H}_1}$ across all $\lambda \in \mathbb{R}$ for
$\alpha \in [0, 1]$. -/
theorem exists_timoshenko_imag_shift_bound (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (lam : ℝ) (U : (timoshenkoOperator q α).domain),
      ‖(U : TimoshenkoPhaseSpace q)‖ ^ 2 ≤
        C * ‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U‖ *
          ‖(U : TimoshenkoPhaseSpace q)‖ ∧
        ‖(U : TimoshenkoPhaseSpace q)‖ ≤
          C * ‖((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) -
            timoshenkoOperator q α U‖ := by
  let c₀ : ℝ := (Real.pi / (q.l - 0)) ^ 2
  have hc₀ : 0 < c₀ := timoshenko_gap_pos q
  have hα0 : 0 ≤ α / 2 := by linarith [hα.1]
  have hα_half : α / 2 ≤ 1 / 2 := by linarith [hα.2]
  let C_vDot : ℝ := (c₀ ^ (0 - α / 2)) ^ 2 * q.γ₂⁻¹
  let C_duDot : ℝ := 2 * q.γ₁⁻¹ + 2 * C_vDot
  let C_uDot : ℝ := (q.l / Real.pi) ^ 2 * C_duDot
  let Cdu : ℝ := Real.sqrt q.κ₁⁻¹ + (q.l / Real.pi) * Real.sqrt q.b₁⁻¹
  let Cu : ℝ := (q.l / Real.pi) * Cdu
  let Cv : ℝ := (q.l / Real.pi) * Real.sqrt q.b₁⁻¹
  let C_pot : ℝ := q.ρ₁ * C_uDot + q.ρ₂ * C_vDot +
    2 * (q.ρ₁ * Cu * Real.sqrt q.ρ₁⁻¹) + 2 * (q.ρ₂ * Cv * Real.sqrt q.ρ₂⁻¹) +
    q.γ₁ * Cdu * Cdu + (q.γ₁ ^ 2 / (2 * q.κ₁)) * C_vDot +
    q.γ₂ * (c₀ ^ (α / 2 - 1 / 2)) ^ 2 * q.b₁⁻¹ +
    ((q.γ₁ * (q.l / Real.pi)) ^ 2 / (2 * q.b₁)) * C_duDot
  let C_tot : ℝ := q.ρ₁ * C_uDot + q.ρ₂ * C_vDot + 2 * C_pot + 1
  have hC_pos : 0 < C_tot := by
    have := q.hl.le; have := q.hb₁.le; have := q.hκ₁.le
    have := q.hρ₁.le; have := q.hρ₂.le; have := q.hγ₁.le; have := q.hγ₂.le; positivity
  refine ⟨C_tot, hC_pos, fun lam U ↦ ?_⟩
  set F := ((lam : ℂ) * Complex.I) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U
  have hdiss := dissipation_bound_imag_shift q α lam U
  set dsh := timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot
  have hdsh_sq : ‖dsh‖ ^ 2 ≤ q.γ₁⁻¹ * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    rw [le_inv_mul_iff₀ q.hγ₁]
    linarith [mul_nonneg q.hγ₂.le (sq_nonneg
      ‖timoshenkoNeumannRpow q (α / 2) ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩‖)]
  have hrpow_vDot_sq :
      ‖timoshenkoNeumannRpow q (α / 2) ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩‖ ^ 2 ≤
        q.γ₂⁻¹ * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    rw [le_inv_mul_iff₀ q.hγ₂]; linarith [mul_nonneg q.hγ₁.le (sq_nonneg ‖dsh‖)]
  have hvDot_sq : ‖U.1.vDot‖ ^ 2 ≤ C_vDot * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    have h0 := LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
      (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
      (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) hc₀
      (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) hα0
      ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩
    rw [LinearPMap.rpow_zero_apply] at h0
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h0 2; rw [mul_pow] at hsq
    exact hsq.trans <| (mul_le_mul_of_nonneg_left hrpow_vDot_sq (sq_nonneg _)).trans_eq (by ring)
  have hduDot_sq : ‖timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩‖ ^ 2 ≤
      C_duDot * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    have hsp : timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ =
        dsh + U.1.vDot := by dsimp only [dsh]; abel
    have htri := hsp ▸ norm_add_le dsh U.1.vDot
    have h2 : (‖dsh‖ + ‖U.1.vDot‖) ^ 2 ≤ 2 * ‖dsh‖ ^ 2 + 2 * ‖U.1.vDot‖ ^ 2 := by
      nlinarith [sq_nonneg (‖dsh‖ - ‖U.1.vDot‖)]
    dsimp only [C_duDot]; linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have huDot_sq : ‖U.1.uDot‖ ^ 2 ≤ C_uDot * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    have hp := norm_le_mul_norm_dirichletDeriv1D 0 q.l q.hl ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩
    rw [sub_zero] at hp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2; rw [mul_pow] at hsq
    exact hsq.trans <| (mul_le_mul_of_nonneg_left hduDot_sq (sq_nonneg _)).trans_eq (by ring)
  have hsum_re := potential_energy_re_identity q hα_half lam U
  dsimp only at hsum_re
  have hCdu_nn : 0 ≤ Cdu := by dsimp only [Cdu]; have := q.hl.le; positivity
  have hb1 : q.ρ₁ * (⟪(U.1.u : intervalL2 0 q.l), F.uDot⟫_ℂ).re ≤
      (q.ρ₁ * Cu * Real.sqrt q.ρ₁⁻¹) * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    refine (re_inner_le_mul_of_norm_le q.hρ₁.le
      (timoshenko_norm_u_le U.1) (timoshenko_norm_uDot_le F)).trans_eq ?_
    dsimp only [Cu, Cdu]; ring
  have hb2 : q.ρ₂ * (⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl), F.vDot⟫_ℂ).re ≤
      (q.ρ₂ * Cv * Real.sqrt q.ρ₂⁻¹) * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    refine (re_inner_le_mul_of_norm_le q.hρ₂.le
      (timoshenko_norm_v_le U.1) (timoshenko_norm_vDot_le F)).trans_eq ?_
    dsimp only [Cv]; ring
  have hb3 : q.ρ₁ * (⟪(F.u : intervalL2 0 q.l), U.1.uDot⟫_ℂ).re ≤
      (q.ρ₁ * Cu * Real.sqrt q.ρ₁⁻¹) * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) :=
    re_inner_le_mul_of_norm_le q.hρ₁.le (timoshenko_norm_u_le F) (timoshenko_norm_uDot_le U.1)
  have hb4 : q.ρ₂ * (⟪(F.v : intervalZeroMeanL2 0 q.l q.hl), U.1.vDot⟫_ℂ).re ≤
      (q.ρ₂ * Cv * Real.sqrt q.ρ₂⁻¹) * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) :=
    re_inner_le_mul_of_norm_le q.hρ₂.le (timoshenko_norm_v_le F) (timoshenko_norm_vDot_le U.1)
  have hb5 : q.γ₁ * (⟪timoshenkoDirichletDeriv q U.1.u, timoshenkoDirichletDeriv q F.u⟫_ℂ).re ≤
      (q.γ₁ * Cdu * Cdu) * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    refine (mul_le_mul_of_nonneg_left (re_inner_le_norm _ _) q.hγ₁.le).trans ?_
    rw [norm_dirichletDeriv1D, norm_dirichletDeriv1D]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (timoshenko_norm_dirichletHalf_u_le U.1)
      (timoshenko_norm_dirichletHalf_u_le F) (norm_nonneg _) (mul_nonneg hCdu_nn (norm_nonneg _)))
      q.hγ₁.le).trans_eq (by dsimp only [Cdu]; ring)
  have hb6 : q.γ₁ * (⟪timoshenkoShear q U.1, U.1.vDot⟫_ℂ).re ≤
      (q.κ₁ / 2) * ‖timoshenkoShear q U.1‖ ^ 2 +
        ((q.γ₁ ^ 2 / (2 * q.κ₁)) * C_vDot) * (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    have hcs := (mul_le_mul_of_nonneg_left (re_inner_le_norm (timoshenkoShear q U.1) U.1.vDot)
      q.hγ₁.le).trans (young_weighted q.hκ₁)
    have hm := mul_le_mul_of_nonneg_left hvDot_sq
      (show 0 ≤ q.γ₁ ^ 2 / (2 * q.κ₁) by have := q.hκ₁.le; positivity)
    linarith
  have hb7 : q.γ₂ * (⟪timoshenkoNeumannRpow q (α / 2)
        ⟨(U.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half U.1.v.2⟩,
      timoshenkoNeumannRpow q (α / 2)
        ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩⟫_ℂ).re ≤
      (q.γ₂ * (c₀ ^ (α / 2 - 1 / 2)) ^ 2 * q.b₁⁻¹) *
        (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    have hc_nn : 0 ≤ c₀ ^ (α / 2 - 1 / 2) := Real.rpow_nonneg hc₀.le _
    have hr_U := (LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
      (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
      (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) hc₀
      (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) hα_half U.1.v).trans
      (mul_le_mul_of_nonneg_left (timoshenko_norm_neumannHalf_v_le U.1) hc_nn)
    have hr_F := (LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
      (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
      (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) hc₀
      (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) hα_half F.v).trans
      (mul_le_mul_of_nonneg_left (timoshenko_norm_neumannHalf_v_le F) hc_nn)
    refine (mul_le_mul_of_nonneg_left (re_inner_le_norm _ _) q.hγ₂.le).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul hr_U hr_F (norm_nonneg _) (by positivity))
        q.hγ₂.le).trans_eq ?_
    calc q.γ₂ * ((c₀ ^ (α / 2 - 1 / 2) * (Real.sqrt q.b₁⁻¹ * ‖(U : TimoshenkoPhaseSpace q)‖)) *
          (c₀ ^ (α / 2 - 1 / 2) * (Real.sqrt q.b₁⁻¹ * ‖F‖)))
        = (q.γ₂ * (c₀ ^ (α / 2 - 1 / 2)) ^ 2 * (Real.sqrt q.b₁⁻¹ * Real.sqrt q.b₁⁻¹)) *
            (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (inv_nonneg.mpr q.hb₁.le)]
  have hb8 : q.γ₁ * (⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl),
        timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩⟫_ℂ).re ≤
      (q.b₁ / 2) * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ ^ 2 +
        (((q.γ₁ * (q.l / Real.pi)) ^ 2 / (2 * q.b₁)) * C_duDot) *
          (‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖) := by
    have hp := norm_le_mul_norm_neumannZeroMeanDeriv1D 0 q.l q.hl U.1.v
    rw [sub_zero, norm_neumannZeroMeanDeriv1D] at hp
    change ‖(U.1.v : intervalZeroMeanL2 0 q.l q.hl)‖ ≤
      (q.l / Real.pi) * ‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ at hp
    set k := q.γ₁ * (q.l / Real.pi)
    set d := timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩
    have hprod : q.γ₁ * (⟪(U.1.v : intervalZeroMeanL2 0 q.l q.hl), d⟫_ℂ).re ≤
        k * (‖timoshenkoNeumannRpow q (1 / 2) U.1.v‖ * ‖d‖) := by
      refine (mul_le_mul_of_nonneg_left (re_inner_le_norm _ _) q.hγ₁.le).trans ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (norm_nonneg d))
        q.hγ₁.le).trans_eq (by dsimp only [k]; ring)
    have hcs := hprod.trans (young_weighted (k := k) (ε := q.b₁) q.hb₁)
    have hm := mul_le_mul_of_nonneg_left hduDot_sq
      (show 0 ≤ k ^ 2 / (2 * q.b₁) by have := q.hb₁.le; positivity)
    dsimp only [k] at hcs hm
    linarith
  have hsq_bound : ‖(U : TimoshenkoPhaseSpace q)‖ ^ 2 ≤
      C_tot * ‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖ := by
    rw [timoshenko_norm_sq_eq]
    have hu1 := mul_le_mul_of_nonneg_left huDot_sq q.hρ₁.le
    have hv1 := mul_le_mul_of_nonneg_left hvDot_sq q.hρ₂.le
    have hnn : 0 ≤ ‖F‖ * ‖(U : TimoshenkoPhaseSpace q)‖ := by positivity
    dsimp only [C_tot, C_pot]; linarith
  refine ⟨hsq_bound, ?_⟩
  by_cases hU0 : ‖(U : TimoshenkoPhaseSpace q)‖ = 0
  · rw [hU0]; positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq_bound)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hU0))

/-! ### 2. Origin Invertibility $0 \in \rho(\mathbb{B}_1)$ and Contraction Semigroup -/

private def staticSubmodule (q : TimoshenkoCoefficients) :
    Submodule ℂ (TimoshenkoPhaseSpace q) where
  carrier := {W | W.uDot = 0 ∧ W.vDot = 0}
  zero_mem' := ⟨TimoshenkoPhaseSpace.zero_uDot, TimoshenkoPhaseSpace.zero_vDot⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' _ _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private instance instCompleteSpaceStaticSubmodule (q : TimoshenkoCoefficients) :
    CompleteSpace (staticSubmodule q) := by
  let projU : TimoshenkoPhaseSpace q →ₗ[ℂ] intervalL2 0 q.l :=
    ⟨⟨fun W ↦ W.uDot, fun _ _ ↦ TimoshenkoPhaseSpace.add_uDot _ _⟩,
      fun _ _ ↦ TimoshenkoPhaseSpace.smul_uDot _ _⟩
  let projV : TimoshenkoPhaseSpace q →ₗ[ℂ] intervalZeroMeanL2 0 q.l q.hl :=
    ⟨⟨fun W ↦ W.vDot, fun _ _ ↦ TimoshenkoPhaseSpace.add_vDot _ _⟩,
      fun _ _ ↦ TimoshenkoPhaseSpace.smul_vDot _ _⟩
  exact ((isClosed_eq (projU.mkContinuous (Real.sqrt q.ρ₁⁻¹) timoshenko_norm_uDot_le).continuous
      continuous_const).inter
    (isClosed_eq (projV.mkContinuous (Real.sqrt q.ρ₂⁻¹) timoshenko_norm_vDot_le).continuous
      continuous_const)).completeSpace_coe

private lemma norm_sum4_le {z₁ z₂ z₃ z₄ : ℂ} {c₁ c₂ c₃ c₄ w : ℝ}
    (h₁ : ‖z₁‖ ≤ c₁ * w) (h₂ : ‖z₂‖ ≤ c₂ * w) (h₃ : ‖z₃‖ ≤ c₃ * w) (h₄ : ‖z₄‖ ≤ c₄ * w) :
    ‖z₁ + z₂ + z₃ + z₄‖ ≤ (c₁ + c₂ + c₃ + c₄) * w := by
  linarith [norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]

private def staticRieszLin (q : TimoshenkoCoefficients) {α : ℝ} (hα_half : α / 2 ≤ 1 / 2)
    (F : TimoshenkoPhaseSpace q) : staticSubmodule q →ₗ[ℂ] ℂ where
  toFun W :=
    (q.γ₁ : ℂ) * ⟪timoshenkoShear q F, timoshenkoShear q W.1⟫_ℂ +
    (q.γ₂ : ℂ) * ⟪timoshenkoNeumannRpow q (α / 2)
        ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩,
      timoshenkoNeumannRpow q (α / 2)
        ⟨(W.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half W.1.v.2⟩⟫_ℂ +
    (q.ρ₁ : ℂ) * ⟪F.uDot, (W.1.u : intervalL2 0 q.l)⟫_ℂ +
    (q.ρ₂ : ℂ) * ⟪F.vDot, (W.1.v : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ
  map_add' W₁ W₂ := by
    have hdom : (⟨((W₁ + W₂).1.v : intervalZeroMeanL2 0 q.l q.hl),
          neumann_dom_mono q hα_half (W₁ + W₂).1.v.2⟩ :
          (timoshenkoNeumannRpow q (α / 2)).domain) =
        ⟨_, neumann_dom_mono q hα_half W₁.1.v.2⟩ +
          ⟨_, neumann_dom_mono q hα_half W₂.1.v.2⟩ :=
      Subtype.ext (by simp only [Submodule.coe_add, TimoshenkoPhaseSpace.add_v])
    rw [hdom, (timoshenkoNeumannRpow q (α / 2)).map_add, Submodule.coe_add W₁ W₂,
      TimoshenkoPhaseSpace.add_u, TimoshenkoPhaseSpace.add_v, Submodule.coe_add,
      Submodule.coe_add, (timoshenkoShear q).map_add, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right]; ring
  map_smul' c W := by
    have hdom : (⟨((c • W).1.v : intervalZeroMeanL2 0 q.l q.hl),
          neumann_dom_mono q hα_half (c • W).1.v.2⟩ :
          (timoshenkoNeumannRpow q (α / 2)).domain) =
        c • ⟨_, neumann_dom_mono q hα_half W.1.v.2⟩ :=
      Subtype.ext (by simp only [SetLike.val_smul, TimoshenkoPhaseSpace.smul_v])
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [hdom, (timoshenkoNeumannRpow q (α / 2)).map_smul,
      show (c • W).1 = c • W.1 by simp only [SetLike.val_smul], TimoshenkoPhaseSpace.smul_u,
      TimoshenkoPhaseSpace.smul_v, SetLike.val_smul, SetLike.val_smul,
      (timoshenkoShear q).map_smul, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right]; ring

private lemma riesz_static_witness (q : TimoshenkoCoefficients) {α : ℝ}
    (hα_half : α / 2 ≤ 1 / 2) (F : TimoshenkoPhaseSpace q) :
    ∃ W₀ : staticSubmodule q, ∀ W : staticSubmodule q,
      ⟪W₀.1, W.1⟫_ℂ = staticRieszLin q hα_half F W := by
  let c₀ : ℝ := (Real.pi / (q.l - 0)) ^ 2
  have hc₀ : 0 < c₀ := timoshenko_gap_pos q
  set f_α := timoshenkoNeumannRpow q (α / 2)
    ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩
  let ℓ := (staticRieszLin q hα_half F).mkContinuous
    (q.γ₁ * ‖timoshenkoShear q F‖ * Real.sqrt q.κ₁⁻¹ +
      q.γ₂ * ‖f_α‖ * (c₀ ^ (α / 2 - 1 / 2) * Real.sqrt q.b₁⁻¹) +
      q.ρ₁ * ‖F.uDot‖ *
        ((q.l / Real.pi) * (Real.sqrt q.κ₁⁻¹ + (q.l / Real.pi) * Real.sqrt q.b₁⁻¹)) +
      q.ρ₂ * ‖F.vDot‖ * ((q.l / Real.pi) * Real.sqrt q.b₁⁻¹)) fun W ↦ by
    have hnW : ‖(W : TimoshenkoPhaseSpace q)‖ = ‖W‖ := Submodule.norm_coe W
    have hrW : ‖timoshenkoNeumannRpow q (α / 2)
          ⟨(W.1.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half W.1.v.2⟩‖ ≤
        (c₀ ^ (α / 2 - 1 / 2) * Real.sqrt q.b₁⁻¹) * ‖W‖ := by
      refine ((LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
        (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
        (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) hc₀
        (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) hα_half W.1.v).trans
        (mul_le_mul_of_nonneg_left (timoshenko_norm_neumannHalf_v_le W.1)
          (Real.rpow_nonneg hc₀.le _))).trans_eq ?_
      rw [hnW]; ring
    exact norm_sum4_le
      (norm_ofReal_mul_inner_le q.hγ₁.le ((timoshenko_norm_shear_le W.1).trans_eq (by rw [hnW])))
      (norm_ofReal_mul_inner_le q.hγ₂.le hrW)
      (norm_ofReal_mul_inner_le q.hρ₁.le ((timoshenko_norm_u_le W.1).trans_eq (by rw [hnW])))
      (norm_ofReal_mul_inner_le q.hρ₂.le ((timoshenko_norm_v_le W.1).trans_eq (by rw [hnW])))
  exact ⟨(InnerProductSpace.toDual ℂ (staticSubmodule q)).symm ℓ, fun W ↦ by
    change ⟪_, W⟫_ℂ = ℓ W; exact InnerProductSpace.toDual_symm_apply⟩

private lemma var_dir_of_riesz (q : TimoshenkoCoefficients) {α : ℝ} (hα_half : α / 2 ≤ 1 / 2)
    (F : TimoshenkoPhaseSpace q) (W₀ : staticSubmodule q)
    (hriesz : ∀ W : staticSubmodule q, ⟪W₀.1, W.1⟫_ℂ = staticRieszLin q hα_half F W)
    (huDot_mem : -(F.u : intervalL2 0 q.l) ∈ (timoshenkoDirichletRpow q (1 / 2)).domain)
    (hvDot_mem : -(F.v : intervalZeroMeanL2 0 q.l q.hl) ∈
      (timoshenkoNeumannRpow q (1 / 2)).domain)
    (φ : (timoshenkoDirichletRpow q (1 / 2)).domain) :
    ⟪timoshenkoDirichletDeriv q φ, timoshenkoDirichletDeriv q
        ((q.κ₁ : ℂ) • W₀.1.u + (q.γ₁ : ℂ) • ⟨-(F.u : intervalL2 0 q.l), huDot_mem⟩)⟫_ℂ =
      ⟪(φ : intervalL2 0 q.l),
        -(q.κ₁ : ℂ) • timoshenkoNeumannDeriv q W₀.1.v -
        (q.γ₁ : ℂ) • timoshenkoNeumannDeriv q ⟨-(F.v : intervalZeroMeanL2 0 q.l q.hl), hvDot_mem⟩ +
        (q.ρ₁ : ℂ) • F.uDot⟫_ℂ := by
  have hz_rpow : timoshenkoNeumannRpow q (α / 2)
      ⟨((0 : (timoshenkoNeumannRpow q (1 / 2)).domain) : intervalZeroMeanL2 0 q.l q.hl),
        neumann_dom_mono q hα_half (0 : (timoshenkoNeumannRpow q (1 / 2)).domain).2⟩ = 0 :=
    (timoshenkoNeumannRpow q (α / 2)).map_zero
  let testPhi : staticSubmodule q := ⟨⟨φ, 0, 0, 0⟩, rfl, rfl⟩
  have hsh_phi : timoshenkoShear q testPhi.1 = timoshenkoDirichletDeriv q φ := by
    rw [timoshenkoShear_apply]; dsimp only [testPhi]; rw [Submodule.coe_zero, sub_zero]
  have hlhs : ⟪W₀.1, testPhi.1⟫_ℂ =
      (q.κ₁ : ℂ) * ⟪timoshenkoShear q W₀.1, timoshenkoDirichletDeriv q φ⟫_ℂ := by
    rw [timoshenko_inner_eq, hsh_phi]; dsimp only [testPhi]
    rw [(timoshenkoNeumannRpow q (1 / 2)).map_zero]
    simp only [inner_zero_right, mul_zero, add_zero, zero_add]
  have hrhs : staticRieszLin q hα_half F testPhi =
      (q.γ₁ : ℂ) * ⟪timoshenkoShear q F, timoshenkoDirichletDeriv q φ⟫_ℂ +
      (q.ρ₁ : ℂ) * ⟪F.uDot, (φ : intervalL2 0 q.l)⟫_ℂ := by
    dsimp only [staticRieszLin, LinearMap.coe_mk, AddHom.coe_mk]; rw [hsh_phi]; dsimp only [testPhi]
    rw [hz_rpow, Submodule.coe_zero]; simp only [inner_zero_right, mul_zero, add_zero]
  have hr := congrArg (starRingEnd ℂ) (hlhs.symm.trans ((hriesz testPhi).trans hrhs))
  simp only [map_add, Complex.conj_ofReal, map_mul, inner_conj_symm] at hr
  have hneg_u : (⟨-(F.u : intervalL2 0 q.l), huDot_mem⟩ :
      (timoshenkoDirichletRpow q (1 / 2)).domain) = -F.u := Subtype.ext rfl
  have hneg_v : (⟨-(F.v : intervalZeroMeanL2 0 q.l q.hl), hvDot_mem⟩ :
      (timoshenkoNeumannRpow q (1 / 2)).domain) = -F.v := Subtype.ext rfl
  have hw_deriv : timoshenkoDirichletDeriv q
      ((q.κ₁ : ℂ) • W₀.1.u + (q.γ₁ : ℂ) • ⟨-(F.u : intervalL2 0 q.l), huDot_mem⟩) =
      (q.κ₁ : ℂ) • timoshenkoDirichletDeriv q W₀.1.u -
        (q.γ₁ : ℂ) • timoshenkoDirichletDeriv q F.u := by
    rw [(timoshenkoDirichletDeriv q).map_add, (timoshenkoDirichletDeriv q).map_smul,
      (timoshenkoDirichletDeriv q).map_smul, hneg_u, (timoshenkoDirichletDeriv q).map_neg,
      smul_neg, sub_eq_add_neg]
  rw [hw_deriv, hneg_v, (timoshenkoNeumannDeriv q).map_neg, inner_sub_right, inner_smul_right,
    inner_smul_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_neg_right, inner_phi_neumannDeriv q φ W₀.1.v,
    inner_phi_neumannDeriv q φ F.v]
  rw [timoshenkoShear_apply q W₀.1, timoshenkoShear_apply q F, inner_sub_right,
    inner_sub_right] at hr
  generalize ⟪timoshenkoDirichletDeriv q φ, timoshenkoDirichletDeriv q W₀.1.u⟫_ℂ = z₁,
    ⟪timoshenkoDirichletDeriv q φ, (W₀.1.v : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ = z₂,
    ⟪timoshenkoDirichletDeriv q φ, timoshenkoDirichletDeriv q F.u⟫_ℂ = z₃,
    ⟪timoshenkoDirichletDeriv q φ, (F.v : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ = z₄,
    ⟪(φ : intervalL2 0 q.l), F.uDot⟫_ℂ = z₅ at hr ⊢
  linear_combination hr

private lemma var_neu_of_riesz (q : TimoshenkoCoefficients) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (F : TimoshenkoPhaseSpace q) (W₀ : staticSubmodule q)
    (hriesz : ∀ W : staticSubmodule q,
      ⟪W₀.1, W.1⟫_ℂ = staticRieszLin q (by linarith [hα.2] : α / 2 ≤ 1 / 2) F W)
    (huDot_mem : -(F.u : intervalL2 0 q.l) ∈ (timoshenkoDirichletRpow q (1 / 2)).domain)
    (hvDot_sub : -(F.v : intervalZeroMeanL2 0 q.l q.hl) ∈ (timoshenkoNeumannRpow q (α - 1)).domain)
    (hrpow_vDot_mem : timoshenkoNeumannRpow q (α - 1)
        ⟨-(F.v : intervalZeroMeanL2 0 q.l q.hl), hvDot_sub⟩ ∈
      (timoshenkoNeumannRpow q (1 / 2)).domain)
    (hvDot_add : -(F.v : intervalZeroMeanL2 0 q.l q.hl) ∈
      (timoshenkoNeumannRpow q (1 / 2 + (α - 1))).domain)
    (ψ : (timoshenkoNeumannRpow q (1 / 2)).domain) :
    ⟪timoshenkoNeumannDeriv q ψ, timoshenkoNeumannDeriv q ((q.b₁ : ℂ) • W₀.1.v +
        (q.γ₂ : ℂ) • ⟨timoshenkoNeumannRpow q (α - 1)
          ⟨-(F.v : intervalZeroMeanL2 0 q.l q.hl), hvDot_sub⟩, hrpow_vDot_mem⟩)⟫_ℂ =
      ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl),
        (q.κ₁ : ℂ) • timoshenkoShear q ⟨W₀.1.u, -(F.u : intervalL2 0 q.l), W₀.1.v,
            -(F.v : intervalZeroMeanL2 0 q.l q.hl)⟩ +
        (q.γ₁ : ℂ) • (timoshenkoDirichletDeriv q ⟨-(F.u : intervalL2 0 q.l), huDot_mem⟩ -
          -(F.v : intervalZeroMeanL2 0 q.l q.hl)) +
        (q.ρ₂ : ℂ) • F.vDot⟫_ℂ := by
  have hc₀ : 0 < (Real.pi / (q.l - 0)) ^ 2 := timoshenko_gap_pos q
  have hα_half : α / 2 ≤ 1 / 2 := by linarith [hα.2]
  let testPsi : staticSubmodule q := ⟨⟨0, 0, ψ, 0⟩, rfl, rfl⟩
  have hsh_psi : timoshenkoShear q testPsi.1 = -(ψ : intervalZeroMeanL2 0 q.l q.hl) := by
    rw [timoshenkoShear_apply]; dsimp only [testPsi]
    rw [(timoshenkoDirichletDeriv q).map_zero, zero_sub]
  have hlhs : ⟪W₀.1, testPsi.1⟫_ℂ =
      -(q.κ₁ : ℂ) * ⟪timoshenkoShear q W₀.1, (ψ : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ +
      (q.b₁ : ℂ) * ⟪timoshenkoNeumannRpow q (1 / 2) W₀.1.v,
        timoshenkoNeumannRpow q (1 / 2) ψ⟫_ℂ := by
    rw [timoshenko_inner_eq, hsh_psi, inner_neg_right, mul_neg, neg_mul]; dsimp only [testPsi]
    simp only [inner_zero_right, mul_zero, add_zero, zero_add]
  have hrhs : staticRieszLin q hα_half F testPsi =
      -(q.γ₁ : ℂ) * ⟪timoshenkoShear q F, (ψ : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ +
      (q.γ₂ : ℂ) * ⟪timoshenkoNeumannRpow q (α / 2)
          ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩,
        timoshenkoNeumannRpow q (α / 2)
          ⟨(ψ : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half ψ.2⟩⟫_ℂ +
      (q.ρ₂ : ℂ) * ⟪F.vDot, (ψ : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ := by
    dsimp only [staticRieszLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsh_psi, inner_neg_right, mul_neg, neg_mul]; dsimp only [testPsi]
    rw [Submodule.coe_zero]; simp only [inner_zero_right, mul_zero, add_zero]
  have hr := congrArg (starRingEnd ℂ) (hlhs.symm.trans ((hriesz testPsi).trans hrhs))
  simp only [map_add, map_neg, Complex.conj_ofReal, map_mul, inner_conj_symm] at hr
  rw [inner_neumannZeroMeanDeriv1D, LinearPMap.map_add, LinearPMap.map_smul,
    LinearPMap.map_smul, inner_add_right, inner_smul_right, inner_smul_right]
  have hcomp := LinearPMap.rpow_rpow_apply_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) hc₀
    (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) (1 / 2) (α - 1)
    ⟨-(F.v : intervalZeroMeanL2 0 q.l q.hl), hvDot_sub⟩ hvDot_add
  have hnegF : (⟨-(F.v : intervalZeroMeanL2 0 q.l q.hl), hvDot_add⟩ :
      (timoshenkoNeumannRpow q (1 / 2 + (α - 1))).domain) =
      -⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q (by linarith [hα.2]) F.v.2⟩ :=
    Subtype.ext rfl
  have hsplit := LinearPMap.inner_rpow_rpow_eq_of_add_eq_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) hc₀
    (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (p := 1 / 2) (q := 1 / 2 + (α - 1)) (r := α / 2) (s := α / 2) (by ring)
    ψ (neumann_dom_mono q hα_half ψ.2)
    ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q (by linarith [hα.2]) F.v.2⟩
    (neumann_dom_mono q hα_half F.v.2)
  rw [hcomp, hnegF, LinearPMap.map_neg, inner_neg_right, hsplit]
  have hd_neg : timoshenkoDirichletDeriv q ⟨-(F.u : intervalL2 0 q.l), huDot_mem⟩ -
      -(F.v : intervalZeroMeanL2 0 q.l q.hl) =
      -(timoshenkoDirichletDeriv q F.u - (F.v : intervalZeroMeanL2 0 q.l q.hl)) := by
    have hneg_u : (⟨-(F.u : intervalL2 0 q.l), huDot_mem⟩ :
        (timoshenkoDirichletRpow q (1 / 2)).domain) = -F.u := Subtype.ext rfl
    rw [hneg_u, (timoshenkoDirichletDeriv q).map_neg]; abel
  rw [hd_neg, timoshenkoShear_apply, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_neg_right]
  rw [timoshenkoShear_apply q W₀.1, timoshenkoShear_apply q F] at hr
  generalize ⟪timoshenkoNeumannRpow q (1 / 2) ψ, timoshenkoNeumannRpow q (1 / 2) W₀.1.v⟫_ℂ = z₁,
    ⟪timoshenkoNeumannRpow q (α / 2)
      ⟨(ψ : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half ψ.2⟩,
      timoshenkoNeumannRpow q (α / 2)
        ⟨(F.v : intervalZeroMeanL2 0 q.l q.hl), neumann_dom_mono q hα_half F.v.2⟩⟫_ℂ = z₂,
    ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl),
      timoshenkoDirichletDeriv q W₀.1.u - (W₀.1.v : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ = z₃,
    ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl),
      timoshenkoDirichletDeriv q F.u - (F.v : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ = z₄,
    ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl), F.vDot⟫_ℂ = z₅ at hr ⊢
  linear_combination hr

/-- Origin invertibility $0 \in \rho(\mathbb{B}_1)$ for every $\alpha \in [0, 1]$ via the
Riesz/Lax–Milgram variational formulation on $D(A^{1/2}) \times D(A_*^{1/2})$. -/
theorem zero_mem_resolventSet_timoshenkoOperator (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (0 : ℂ) ∈ (timoshenkoOperator q α).resolventSet := by
  have hc₀ : 0 < (Real.pi / (q.l - 0)) ^ 2 := timoshenko_gap_pos q
  have hα_half : α / 2 ≤ 1 / 2 := by linarith [hα.2]
  have hsurj : Function.Surjective (fun U : (timoshenkoOperator q α).domain ↦
      (0 : ℂ) • (U : TimoshenkoPhaseSpace q) - timoshenkoOperator q α U) := by
    intro F
    obtain ⟨W₀, hriesz⟩ := riesz_static_witness q hα_half F
    let uDotSol : intervalL2 0 q.l := -(F.u : intervalL2 0 q.l)
    let vDotSol : intervalZeroMeanL2 0 q.l q.hl := -(F.v : intervalZeroMeanL2 0 q.l q.hl)
    let U : TimoshenkoPhaseSpace q := ⟨W₀.1.u, uDotSol, W₀.1.v, vDotSol⟩
    have huDot_mem := Submodule.neg_mem (timoshenkoDirichletRpow q (1 / 2)).domain F.u.2
    have hvDot_mem := Submodule.neg_mem (timoshenkoNeumannRpow q (1 / 2)).domain F.v.2
    have hvDot_sub := neumann_dom_mono q (by linarith [hα.2] : α - 1 ≤ 1 / 2) hvDot_mem
    let wDir : (timoshenkoDirichletRpow q (1 / 2)).domain :=
      (q.κ₁ : ℂ) • W₀.1.u + (q.γ₁ : ℂ) • ⟨uDotSol, huDot_mem⟩
    obtain ⟨hwDir_mem, hwDir_eq⟩ :=
      mem_dirichletLaplacian1D_domain_and_eq_of_forall_inner_deriv 0 q.l q.hl wDir _
        (var_dir_of_riesz q hα_half F W₀ hriesz huDot_mem hvDot_mem)
    have hvDot_add := neumann_dom_mono q (by linarith [hα.2] : 1 / 2 + (α - 1) ≤ 1 / 2) hvDot_mem
    have hrpow_vDot_mem := LinearPMap.rpow_rpow_mem_domain_of_spectralGap
      (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
      (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) hc₀
      (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) (1 / 2) (α - 1)
      ⟨vDotSol, hvDot_sub⟩ hvDot_add
    let wNeu : (timoshenkoNeumannRpow q (1 / 2)).domain :=
      (q.b₁ : ℂ) • W₀.1.v +
        (q.γ₂ : ℂ) • ⟨timoshenkoNeumannRpow q (α - 1) ⟨vDotSol, hvDot_sub⟩, hrpow_vDot_mem⟩
    obtain ⟨hwNeu_mem, hwNeu_eq⟩ :=
      mem_neumannZeroMeanLaplacian1D_domain_and_eq_of_forall_inner_deriv 0 q.l q.hl wNeu _
        (var_neu_of_riesz q hα F W₀ hriesz huDot_mem hvDot_sub hrpow_vDot_mem hvDot_add)
    have hU_dom : U ∈ (timoshenkoOperator q α).domain :=
      (timoshenkoOperator_domain q α).symm ▸ (mem_timoshenkoDomain_iff q α U).mpr
        ((isInTimoshenkoDomain_iff q α U).mpr
          ⟨huDot_mem, hvDot_mem, hvDot_sub, hwDir_mem, hwNeu_mem⟩)
    refine ⟨⟨U, hU_dom⟩, ?_⟩
    dsimp only; rw [zero_smul, zero_sub]
    refine TimoshenkoPhaseSpace.ext
      (Subtype.ext (by simp [TimoshenkoPhaseSpace.neg_u, timoshenkoOperator_u, U, uDotSol])) ?_
      (Subtype.ext (by simp [TimoshenkoPhaseSpace.neg_v, timoshenkoOperator_v, U, vDotSol])) ?_
    · rw [TimoshenkoPhaseSpace.neg_uDot, timoshenkoOperator_uDot]
      have hmk1 : (⟨_, timoshenkoOperator_dirichlet_mem ⟨U, hU_dom⟩⟩ :
          (timoshenkoDirichletOp q).domain) = ⟨(wDir : intervalL2 0 q.l), hwDir_mem⟩ :=
        Subtype.ext rfl
      have hmk2 : (⟨(⟨U, hU_dom⟩ : (timoshenkoOperator q α).domain).1.vDot,
            timoshenkoOperator_v_mem ⟨U, hU_dom⟩⟩ :
          (timoshenkoNeumannRpow q (1 / 2)).domain) = ⟨vDotSol, hvDot_mem⟩ := rfl
      rw [hmk1, hmk2, hwDir_eq]
      have halg : -(-(q.κ₁ : ℂ) • timoshenkoNeumannDeriv q W₀.1.v -
            (q.γ₁ : ℂ) • timoshenkoNeumannDeriv q ⟨vDotSol, hvDot_mem⟩ + (q.ρ₁ : ℂ) • F.uDot) -
          (q.κ₁ : ℂ) • timoshenkoNeumannDeriv q (⟨U, hU_dom⟩ :
            (timoshenkoOperator q α).domain).1.v -
          (q.γ₁ : ℂ) • timoshenkoNeumannDeriv q ⟨vDotSol, hvDot_mem⟩ =
          -(q.ρ₁ : ℂ) • F.uDot := by
        change -(_ - _ + _) - (q.κ₁ : ℂ) • timoshenkoNeumannDeriv q W₀.1.v - _ = _; module
      rw [halg, neg_smul, smul_neg, neg_neg,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr q.hρ₁.ne')]
    · rw [TimoshenkoPhaseSpace.neg_vDot, timoshenkoOperator_vDot]
      have hmk1 : (⟨_, timoshenkoOperator_neumann_mem ⟨U, hU_dom⟩⟩ :
          (timoshenkoNeumannOp q).domain) =
          ⟨(wNeu : intervalZeroMeanL2 0 q.l q.hl), hwNeu_mem⟩ := Subtype.ext rfl
      have hmk2 : (⟨(⟨U, hU_dom⟩ : (timoshenkoOperator q α).domain).1.uDot,
            timoshenkoOperator_u_mem ⟨U, hU_dom⟩⟩ :
          (timoshenkoDirichletRpow q (1 / 2)).domain) = ⟨uDotSol, huDot_mem⟩ := rfl
      rw [hmk1, hmk2, hwNeu_eq]
      have halg : -((q.κ₁ : ℂ) • timoshenkoShear q U +
            (q.γ₁ : ℂ) • (timoshenkoDirichletDeriv q ⟨uDotSol, huDot_mem⟩ - vDotSol) +
            (q.ρ₂ : ℂ) • F.vDot) +
          (q.κ₁ : ℂ) • timoshenkoShear q (⟨U, hU_dom⟩ : (timoshenkoOperator q α).domain).1 +
          (q.γ₁ : ℂ) • (timoshenkoDirichletDeriv q ⟨uDotSol, huDot_mem⟩ -
            (⟨U, hU_dom⟩ : (timoshenkoOperator q α).domain).1.vDot) =
          -(q.ρ₂ : ℂ) • F.vDot := by
        change -(_ + _ + _) + (q.κ₁ : ℂ) • timoshenkoShear q U +
          (q.γ₁ : ℂ) • (timoshenkoDirichletDeriv q ⟨uDotSol, huDot_mem⟩ - vDotSol) = _; module
      rw [halg, neg_smul, smul_neg, neg_neg,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr q.hρ₂.ne')]
  obtain ⟨C, hC, hbd⟩ := exists_timoshenko_imag_shift_bound q hα
  refine LinearPMap.mem_resolventSet_of_surjective_of_norm_le hsurj (inv_pos.mpr hC) fun U ↦ ?_
  rw [inv_mul_le_iff₀ hC]; simpa using (hbd 0 U).2

private lemma exists_timoshenkoSemigroup (q : TimoshenkoCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (S : ContractionSemigroup (TimoshenkoPhaseSpace q))
      (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = timoshenkoOperator q α :=
  liu_zheng_contraction_generation (dense_timoshenkoOperator_domain q α)
    (re_inner_timoshenkoOperator_nonpos q α) (zero_mem_resolventSet_timoshenkoOperator q hα)

/-- Contraction $C_0$-semigroup $S_1(t) = e^{t \mathbb{B}_1}$ generated by `timoshenkoOperator q α`
for $\alpha \in [0, 1]$. -/
def timoshenkoSemigroup (q : TimoshenkoCoefficients) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ContractionSemigroup (TimoshenkoPhaseSpace q) :=
  (exists_timoshenkoSemigroup q α hα).choose

/-- Complex linearity of `timoshenkoSemigroup q α hα`. -/
theorem timoshenkoSemigroup_isComplexLinear (q : TimoshenkoCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.IsComplexLinear :=
  (exists_timoshenkoSemigroup q α hα).choose_spec.choose

/-- Identification of the complex infinitesimal generator of `timoshenkoSemigroup q α hα` with
`timoshenkoOperator q α`. -/
@[simp, grind =]
theorem timoshenkoSemigroup_complexGenerator (q : TimoshenkoCoefficients) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.complexGenerator
      (timoshenkoSemigroup_isComplexLinear q α hα) = timoshenkoOperator q α :=
  (exists_timoshenkoSemigroup q α hα).choose_spec.choose_spec

/-- Mechanical energy $\mathfrak{E}_1$ is non-increasing along mild orbits of
`timoshenkoSemigroup`. -/
theorem timoshenkoEnergy_orbit_le (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (U₀ : TimoshenkoPhaseSpace q) (t : ℝ≥0) :
    timoshenkoEnergy q (timoshenkoSemigroup q α hα t U₀) ≤ timoshenkoEnergy q U₀ := by
  rw [timoshenkoEnergy_apply, timoshenkoEnergy_apply]
  have hnorm : ‖timoshenkoSemigroup q α hα t U₀‖ ≤ ‖U₀‖ :=
    ((timoshenkoSemigroup q α hα t).le_opNorm U₀).trans <|
      (mul_le_mul_of_nonneg_right ((timoshenkoSemigroup q α hα).contracting t)
        (norm_nonneg _)).trans_eq (one_mul _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num)

/-! ### 3. Imaginary Axis $i\mathbb{R} \subseteq \rho(\mathbb{B}_1)$ and Exponential Stability -/

/-- The entire imaginary axis $i\mathbb{R}$ lies in $\rho(\mathbb{B}_1)$ for all
$\alpha \in [0, 1]$, with uniformly bounded resolvent norm. -/
theorem imag_mem_resolventSet_and_norm_resolvent_le (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ lam : ℝ, (lam : ℂ) * Complex.I ∈ (timoshenkoOperator q α).resolventSet) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ lam : ℝ,
        ‖(timoshenkoOperator q α).resolvent ((lam : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨C, hC, hbd⟩ := exists_timoshenko_imag_shift_bound q hα
  let U_im : Set ℂ := {z : ℂ | z.re = 0}
  have hconv : Convex ℝ U_im := by
    intro z₁ hz₁ z₂ hz₂ a b _ _ _
    have h₁ : z₁.re = 0 := hz₁; have h₂ : z₂.re = 0 := hz₂
    change (a • z₁ + b • z₂).re = 0; simp [Complex.add_re, Complex.real_smul, h₁, h₂]
  have hres_pt (z : ℂ) (hzU : z ∈ U_im) (hz : z ∈ (timoshenkoOperator q α).resolventSet) :
      ‖(timoshenkoOperator q α).resolvent z‖ ≤ C := by
    have hre : z.re = 0 := hzU
    have hz_eq : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
    have hlow : ∀ x : (timoshenkoOperator q α).domain,
        C⁻¹ * ‖(x : TimoshenkoPhaseSpace q)‖ ≤
          ‖z • (x : TimoshenkoPhaseSpace q) - timoshenkoOperator q α x‖ := fun x ↦ by
      rw [hz_eq, inv_mul_le_iff₀ hC]; exact (hbd z.im x).2
    simpa only [inv_inv] using
      (LinearPMap.isResolventAt_resolvent hz).norm_le_inv (inv_pos.mpr hC) hlow
  have hsub : U_im ⊆ (timoshenkoOperator q α).resolventSet :=
    LinearPMap.subset_resolventSet_of_convex_of_norm_resolvent_le hconv Complex.zero_re
      (zero_mem_resolventSet_timoshenkoOperator q hα) hres_pt
  exact ⟨fun lam ↦ hsub (by simp [U_im]), C, hC, fun lam ↦ hres_pt _ (by simp [U_im])
    (hsub (by simp [U_im]))⟩

/-- Imaginary-axis resolvent inclusion $i\mathbb{R} \subseteq \rho(\mathbb{B}_1)$ for all
$\alpha \in [0, 1]$. -/
theorem imag_mem_resolventSet_timoshenkoOperator (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) :
    (lam : ℂ) * Complex.I ∈ (timoshenkoOperator q α).resolventSet :=
  (imag_mem_resolventSet_and_norm_resolvent_le q hα).1 lam

/-- Uniform exponential stability of the single Timoshenko semigroup $S_1(t) = e^{t \mathbb{B}_1}$
across the entire fractional damping range $\alpha \in [0, 1]$. -/
theorem timoshenkoSemigroup_isUniformlyExponentiallyStable (q : TimoshenkoCoefficients) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (timoshenkoSemigroup q α hα).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  rw [(timoshenkoSemigroup q α hα).isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
    (timoshenkoSemigroup_isComplexLinear q α hα), timoshenkoSemigroup_complexGenerator]
  obtain ⟨hmem, K, _, hK⟩ := imag_mem_resolventSet_and_norm_resolvent_le q hα
  exact ⟨hmem, K, hK⟩

/-! ### 4. Physical Stability Witnesses -/

/-- Witness of uniform exponential stability on `TimoshenkoCoefficients.physical` at $\alpha = 1/4$
and $\alpha = 1/2$. -/
theorem timoshenkoSemigroup_physical_exponential_stability_witness :
    let q := TimoshenkoCoefficients.physical
    StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
        (timoshenkoSemigroup q (1 / 4) (by norm_num)).toStronglyContinuousSemigroup ∧
      StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
        (timoshenkoSemigroup q (1 / 2) (by norm_num)).toStronglyContinuousSemigroup :=
  ⟨timoshenkoSemigroup_isUniformlyExponentiallyStable _ (α := 1 / 4) (by norm_num),
    timoshenkoSemigroup_isUniformlyExponentiallyStable _ (α := 1 / 2) (by norm_num)⟩

end Papers.arxiv_2510_09865
