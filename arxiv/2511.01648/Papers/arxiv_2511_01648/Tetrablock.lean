module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import «Papers».arxiv_2511_01648.«Domains»

import Mathlib.Analysis.Complex.AbsMax

/-!
# Polynomial and Rational Characterizations of $\Gamma_{E(2;2;1,1)}$, $\Gamma_{E(3;3;1,1,1)}$, and
$\Gamma_{E(3;2;1,2)}$

This module formalizes under standard Lean axioms the polynomial, Schur-function, defect-PSD,
Abouhajar–White–Young, and rational pencil characterizations of the closed tetrablock
$\Gamma_{E(2;2;1,1)}$, the generalized tetrablock $\Gamma_{E(3;3;1,1,1)}$, and the
$\mu_{1,3}$-domain $\Gamma_{E(3;2;1,2)}$ used across Sections 3–5 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`).

## Main declarations

- **Tetrablock characterizations**: `mem_closedTetrablock_iff`, `mem_closedTetrablock_iff_schur`,
  `mem_closedTetrablock_iff_psd`, `mem_closedTetrablock_iff_abouhajar`,
  `norm_le_one_of_mem_closedTetrablock`.
- **$\Gamma_{E(3;3;1,1,1)}$ characterizations**: `mem_closedGamma33_iff`, `gamma33Pencil`,
  `mem_closedGamma33_iff_pencil`.
- **$\Gamma_{E(3;2;1,2)}$ characterizations**: `mem_closedGamma32_iff`, `gamma32Pencil`,
  `mem_closedGamma32_iff_pencil`.
-/

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal NNReal
  InnerProductSpace

namespace Papers.arxiv_2511_01648

private lemma one_sub_mul_ne_zero_forall_unitDisc_iff (a : ℂ) :
    (∀ z ∈ unitDisc, 1 - a * z ≠ 0) ↔ ‖a‖ ≤ 1 := by
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgt
      linarith
    have hz : a⁻¹ ∈ unitDisc := by
      rw [mem_unitDisc_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    exact h a⁻¹ hz (by simp [mul_inv_cancel₀ ha0])
  · intro hle z hz h0
    rw [mem_unitDisc_iff] at hz
    have h1 : ‖a * z‖ < 1 := by
      calc ‖a * z‖ = ‖a‖ * ‖z‖ := norm_mul a z
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
        _ < 1 := by simpa using hz
    have heq : a * z = 1 := by linear_combination -h0
    rw [heq, norm_one] at h1
    exact lt_irrefl 1 h1

private lemma norm_sub_sq_complex (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (starRingEnd ℂ u * v).re := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma norm_add_sq_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (starRingEnd ℂ u * v).re := by
  have h := norm_sub_sq_complex u (-v)
  rw [sub_neg_eq_add, norm_neg, mul_neg, Complex.neg_re] at h
  linarith

private lemma mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.ofReal_pow, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma conj_mul_eq_norm_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_eq_norm_sq]

private lemma exists_norm_eq_one_mul_eq_norm (w : ℂ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ w * ζ = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨starRingEnd ℂ w / ‖w‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        div_self hw_pos.ne']
    · calc w * (starRingEnd ℂ w / ‖w‖)
          = (w * starRingEnd ℂ w) / ‖w‖ := by ring
        _ = ((‖w‖ ^ 2 : ℝ) : ℂ) / ‖w‖ := by rw [mul_conj_eq_norm_sq]
        _ = ‖w‖ := by
            rw [Complex.ofReal_pow]
            have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
            field_simp [hne]

private lemma radial_norm_le_of_unitDisc {a b c ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hdisc : ∀ z ∈ unitDisc, ‖b - c * z‖ ≤ ‖1 - a * z‖) :
    ‖b - c * ζ‖ ≤ ‖1 - a * ζ‖ := by
  have hcont1 : Continuous (fun r : ℝ ↦ ‖b - c * ((r : ℂ) * ζ)‖) :=
    continuous_norm.comp (continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.mul continuous_const)))
  have hcont2 : Continuous (fun r : ℝ ↦ ‖1 - a * ((r : ℂ) * ζ)‖) :=
    continuous_norm.comp (continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.mul continuous_const)))
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖b - c * ((r : ℂ) * ζ)‖ ≤ ‖1 - a * ((r : ℂ) * ζ)‖ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    apply hdisc
    rw [mem_unitDisc_iff, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hlim := le_of_tendsto_of_tendsto
    (hcont1.continuousWithinAt (s := Set.Iio 1))
    (hcont2.continuousWithinAt (s := Set.Iio 1)) hev
  simpa using hlim

private lemma mobius_bound_on_unitDisc_iff (a b c : ℂ) (ha : ‖a‖ ≤ 1) :
    (∀ z ∈ unitDisc, ‖b - c * z‖ ≤ ‖1 - a * z‖) ↔
      2 * ‖a - starRingEnd ℂ b * c‖ ≤ 1 + ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2 := by
  have hcircle_iff :
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ‖b - c * ζ‖ ≤ ‖1 - a * ζ‖) ↔
        2 * ‖a - starRingEnd ℂ b * c‖ ≤ 1 + ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2 := by
    let w : ℂ := a - starRingEnd ℂ b * c
    have hdiff (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
        ‖1 - a * ζ‖ ^ 2 - ‖b - c * ζ‖ ^ 2 =
          (1 + ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2) - 2 * (w * ζ).re := by
      have h1 : ‖1 - a * ζ‖ ^ 2 = 1 + ‖a‖ ^ 2 - 2 * (a * ζ).re := by
        rw [norm_sub_sq_complex, norm_one, norm_mul, hζ, mul_one, one_pow, map_one, one_mul]
      have h2 : ‖b - c * ζ‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 - 2 * (starRingEnd ℂ b * c * ζ).re := by
        rw [norm_sub_sq_complex, norm_mul, hζ, mul_one, mul_assoc]
      rw [h1, h2]
      have hre : (w * ζ).re = (a * ζ).re - (starRingEnd ℂ b * c * ζ).re := by simp [w, sub_mul]
      linarith
    constructor
    · intro hcirc
      obtain ⟨ζ, hζ, hwζ⟩ := exists_norm_eq_one_mul_eq_norm w
      have hsq : 0 ≤ ‖1 - a * ζ‖ ^ 2 - ‖b - c * ζ‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hcirc ζ hζ) 2)
      rw [hdiff ζ hζ, hwζ, Complex.ofReal_re] at hsq
      linarith
    · intro hineq ζ hζ
      have hre_le : (w * ζ).re ≤ ‖w‖ := by
        calc (w * ζ).re ≤ ‖w * ζ‖ := Complex.re_le_norm (w * ζ)
          _ = ‖w‖ := by rw [norm_mul, hζ, mul_one]
      have hsq : 0 ≤ ‖1 - a * ζ‖ ^ 2 - ‖b - c * ζ‖ ^ 2 := by rw [hdiff ζ hζ]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hsq)
  rw [← hcircle_iff]
  constructor
  · exact fun hdisc ζ hζ ↦ radial_norm_le_of_unitDisc hζ hdisc
  · intro hcirc z hz
    rcases lt_or_eq_of_le ha with ha_lt | ha_eq
    · have hden : ∀ w ∈ closedBall (0 : ℂ) 1, 1 - a * w ≠ 0 := by
        intro w hw h0
        rw [mem_closedBall_zero_iff] at hw
        have hlt : ‖a * w‖ < 1 := by
          calc ‖a * w‖ = ‖a‖ * ‖w‖ := norm_mul a w
            _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
            _ < 1 := by linarith
        have heq : a * w = 1 := by linear_combination -h0
        rw [heq, norm_one] at hlt
        exact lt_irrefl 1 hlt
      let g : ℂ → ℂ := fun w ↦ (b - c * w) / (1 - a * w)
      have hdiff_cl : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
        DifferentiableOn.div (by fun_prop) (by fun_prop) hden
      have hd : DiffContOnCl ℂ g (ball (0 : ℂ) 1) := by
        refine ⟨hdiff_cl.mono ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact hdiff_cl.continuousOn
      have hfr : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖g w‖ ≤ 1 := by
        rw [frontier_ball (0 : ℂ) one_ne_zero]
        intro ζ hζ
        have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
        have hpos : 0 < ‖1 - a * ζ‖ := norm_pos_iff.mpr (hden ζ (by simp [hζ1]))
        rw [norm_div]
        exact (div_le_one hpos).mpr (hcirc ζ hζ1)
      have hgz : ‖g z‖ ≤ 1 :=
        Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfr
          (closure_ball (0 : ℂ) one_ne_zero ▸ ball_subset_closedBall hz)
      have hpos : 0 < ‖1 - a * z‖ := norm_pos_iff.mpr (hden z (ball_subset_closedBall hz))
      rw [norm_div] at hgz
      exact (div_le_one hpos).mp hgz
    · have hζ₀_norm : ‖starRingEnd ℂ a‖ = 1 := by rw [Complex.norm_conj, ha_eq]
      have haζ₀ : a * starRingEnd ℂ a = 1 := by rw [mul_conj_eq_norm_sq, ha_eq]; norm_num
      have hb0 : ‖b - c * starRingEnd ℂ a‖ ≤ 0 := by
        have h := hcirc (starRingEnd ℂ a) hζ₀_norm
        rw [haζ₀, sub_self, norm_zero] at h
        exact h
      have hbc : b = c * starRingEnd ℂ a := sub_eq_zero.mp (norm_le_zero_iff.mp hb0)
      have hc_le : ‖c‖ ≤ 1 := by
        have h := hcirc (-starRingEnd ℂ a) (by rw [norm_neg, hζ₀_norm])
        have h1 : b - c * (-starRingEnd ℂ a) = 2 * c * starRingEnd ℂ a := by rw [hbc]; ring
        have h2 : 1 - a * (-starRingEnd ℂ a) = 2 := by
          calc 1 - a * (-starRingEnd ℂ a) = 1 + a * starRingEnd ℂ a := by ring
            _ = 2 := by rw [haζ₀]; norm_num
        rw [h1, h2, norm_mul, norm_mul, hζ₀_norm, mul_one] at h
        have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2norm] at h
        linarith
      have hfac : b - c * z = (c * starRingEnd ℂ a) * (1 - a * z) := by
        rw [hbc]
        calc c * starRingEnd ℂ a - c * z
            = c * starRingEnd ℂ a - c * (starRingEnd ℂ a * a) * z := by
                rw [mul_comm (starRingEnd ℂ a) a, haζ₀, mul_one]
          _ = (c * starRingEnd ℂ a) * (1 - a * z) := by ring
      rw [hfac, norm_mul, norm_mul, hζ₀_norm, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) hc_le

/-- Polynomial characterization of the closed tetrablock $\Gamma_{E(2;2;1,1)}$:
$x \in \Gamma_{E(2;2;1,1)}$ if and only if $1 - x_0 z_1 - x_1 z_2 + x_2 z_1 z_2 \neq 0$ for all
$z_1, z_2 \in \mathbb{D}$. -/
theorem mem_closedTetrablock_iff {x : Fin 3 → ℂ} :
    x ∈ closedTetrablock ↔
      ∀ z₁ ∈ unitDisc, ∀ z₂ ∈ unitDisc,
        1 - x 0 * z₁ - x 1 * z₂ + x 2 * z₁ * z₂ ≠ 0 := by
  constructor
  · rintro ⟨A, hA, rfl⟩ z₁ hz₁ z₂ hz₂
    rw [structuredSingularValue_le_one_iff] at hA
    rw [← det_one_sub_mul_diag2]
    apply hA (Matrix.diagonal ![z₁, z₂])
    · exact ⟨![z₁, z₂], rfl⟩
    · rw [opNorm_diagonal_fin2]
      exact max_lt (mem_unitDisc_iff.mp hz₁) (mem_unitDisc_iff.mp hz₂)
  · intro hpoly
    obtain ⟨A, hAx⟩ := tetrablockMap_surjective x
    refine ⟨A, ?_, hAx.symm⟩
    rw [structuredSingularValue_le_one_iff]
    intro X hXE hXlt
    obtain ⟨z, rfl⟩ := mem_diagSubspace2_iff.mp hXE
    have hmat : Matrix.diagonal z = Matrix.diagonal ![z 0, z 1] := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hmat, opNorm_diagonal_fin2, max_lt_iff] at hXlt
    rw [hmat, det_one_sub_mul_diag2, hAx]
    exact hpoly (z 0) (mem_unitDisc_iff.mpr hXlt.1) (z 1) (mem_unitDisc_iff.mpr hXlt.2)

/-- Rational Schur-function characterization of $\Gamma_{E(2;2;1,1)}$:
$x \in \Gamma_{E(2;2;1,1)}$ if and only if $\|x_0\| \le 1$ and
$\|(x_1 - x_2 z_1) / (1 - x_0 z_1)\| \le 1$ for all $z_1 \in \mathbb{D}$. -/
theorem mem_closedTetrablock_iff_schur {x : Fin 3 → ℂ} :
    x ∈ closedTetrablock ↔
      ‖x 0‖ ≤ 1 ∧ ∀ z₁ ∈ unitDisc, ‖(x 1 - x 2 * z₁) / (1 - x 0 * z₁)‖ ≤ 1 := by
  rw [mem_closedTetrablock_iff]
  constructor
  · intro h
    have hx0 : ‖x 0‖ ≤ 1 :=
      (one_sub_mul_ne_zero_forall_unitDisc_iff (x 0)).mp fun z₁ hz₁ ↦ by
        simpa using h z₁ hz₁ 0 zero_mem_unitDisc
    refine ⟨hx0, fun z₁ hz₁ ↦ ?_⟩
    have hden : 1 - x 0 * z₁ ≠ 0 :=
      (one_sub_mul_ne_zero_forall_unitDisc_iff (x 0)).mpr hx0 z₁ hz₁
    apply (one_sub_mul_ne_zero_forall_unitDisc_iff ((x 1 - x 2 * z₁) / (1 - x 0 * z₁))).mp
    intro z₂ hz₂ hzero
    apply h z₁ hz₁ z₂ hz₂
    have h1 : (1 - x 0 * z₁) * (1 - (x 1 - x 2 * z₁) / (1 - x 0 * z₁) * z₂) =
        1 - x 0 * z₁ - x 1 * z₂ + x 2 * z₁ * z₂ := by
      field_simp [hden]; ring
    rw [← h1, hzero, mul_zero]
  · rintro ⟨hx0, hschur⟩ z₁ hz₁ z₂ hz₂
    have hden : 1 - x 0 * z₁ ≠ 0 :=
      (one_sub_mul_ne_zero_forall_unitDisc_iff (x 0)).mpr hx0 z₁ hz₁
    have hnz : 1 - (x 1 - x 2 * z₁) / (1 - x 0 * z₁) * z₂ ≠ 0 :=
      (one_sub_mul_ne_zero_forall_unitDisc_iff _).mpr (hschur z₁ hz₁) z₂ hz₂
    have h1 : (1 - x 0 * z₁) * (1 - (x 1 - x 2 * z₁) / (1 - x 0 * z₁) * z₂) =
        1 - x 0 * z₁ - x 1 * z₂ + x 2 * z₁ * z₂ := by
      field_simp [hden]; ring
    rw [← h1]
    exact mul_ne_zero hden hnz

private lemma norm_sub_conj_mul_sq_sub_norm_mul_sub_sq (x₀ x₁ x₂ : ℂ) :
    ‖x₀ - starRingEnd ℂ x₁ * x₂‖ ^ 2 - ‖x₀ * x₁ - x₂‖ ^ 2 =
      (1 - ‖x₁‖ ^ 2) * (‖x₀‖ ^ 2 - ‖x₂‖ ^ 2) := by
  rw [norm_sub_sq_complex, norm_sub_sq_complex, norm_mul, norm_mul, Complex.norm_conj]
  have hre : (starRingEnd ℂ x₀ * (starRingEnd ℂ x₁ * x₂)).re =
      (starRingEnd ℂ (x₀ * x₁) * x₂).re := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hre]; ring

private lemma awy_of_schur_pair {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hineq0 : 2 * ‖a - starRingEnd ℂ b * c‖ ≤ 1 + ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2)
    (hineq1 : 2 * ‖b - starRingEnd ℂ a * c‖ ≤ 1 + ‖b‖ ^ 2 - ‖a‖ ^ 2 - ‖c‖ ^ 2) :
    0 ≤ 1 - ‖b‖ ^ 2 - ‖a - starRingEnd ℂ b * c‖ - ‖a * b - c‖ := by
  have hmaster :
      (1 - ‖b‖ ^ 2) * (1 + ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2 - 2 * ‖a - starRingEnd ℂ b * c‖) =
        (1 - ‖b‖ ^ 2 - ‖a - starRingEnd ℂ b * c‖ - ‖a * b - c‖) *
          (1 - ‖b‖ ^ 2 - ‖a - starRingEnd ℂ b * c‖ + ‖a * b - c‖) := by
    have hid := norm_sub_conj_mul_sq_sub_norm_mul_sub_sq a b c
    linear_combination -hid
  rcases lt_or_eq_of_le hb with hb_lt | hb_eq
  · have h1b_pos : 0 < 1 - ‖b‖ ^ 2 :=
      sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hb_lt)
    have hprod_nonneg : 0 ≤
        (1 - ‖b‖ ^ 2 - ‖a - starRingEnd ℂ b * c‖ - ‖a * b - c‖) *
          (1 - ‖b‖ ^ 2 - ‖a - starRingEnd ℂ b * c‖ + ‖a * b - c‖) := by
      rw [← hmaster]
      exact mul_nonneg h1b_pos.le (by linarith)
    have htri : ‖a - starRingEnd ℂ b * c‖ ≤
        ‖a‖ * (1 - ‖b‖ ^ 2) + ‖b‖ * ‖a * b - c‖ := by
      have hdecomp : a - starRingEnd ℂ b * c =
          a * (1 - ((‖b‖ ^ 2 : ℝ) : ℂ)) + starRingEnd ℂ b * (a * b - c) := by
        have hc := conj_mul_eq_norm_sq b
        linear_combination -a * hc
      have hn1 : ‖(1 : ℂ) - ((‖b‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖b‖ ^ 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg h1b_pos.le]
      calc ‖a - starRingEnd ℂ b * c‖
          = ‖a * (1 - ((‖b‖ ^ 2 : ℝ) : ℂ)) + starRingEnd ℂ b * (a * b - c)‖ := by rw [hdecomp]
        _ ≤ ‖a * (1 - ((‖b‖ ^ 2 : ℝ) : ℂ))‖ + ‖starRingEnd ℂ b * (a * b - c)‖ := norm_add_le _ _
        _ = ‖a‖ * (1 - ‖b‖ ^ 2) + ‖b‖ * ‖a * b - c‖ := by
              rw [norm_mul, norm_mul, Complex.norm_conj, hn1]
    have hfac2_nonneg :
        0 ≤ 1 - ‖b‖ ^ 2 - ‖a - starRingEnd ℂ b * c‖ + ‖a * b - c‖ := by
      have h1 : ‖a‖ * (1 - ‖b‖ ^ 2) ≤ 1 * (1 - ‖b‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ha h1b_pos.le
      have h2 : ‖b‖ * ‖a * b - c‖ ≤ 1 * ‖a * b - c‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      linarith
    by_contra hneg
    push Not at hneg
    rcases lt_or_eq_of_le hfac2_nonneg with hfac2_pos | hfac2_zero
    · nlinarith
    · have hW0 : ‖a * b - c‖ = 0 := by
        by_contra hW_ne
        have hW_pos : 0 < ‖a * b - c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW_ne)
        have hstrict : ‖b‖ * ‖a * b - c‖ < 1 * ‖a * b - c‖ :=
          mul_lt_mul_of_pos_right hb_lt hW_pos
        have h1 : ‖a‖ * (1 - ‖b‖ ^ 2) ≤ 1 * (1 - ‖b‖ ^ 2) :=
          mul_le_mul_of_nonneg_right ha h1b_pos.le
        linarith
      linarith
  · have hζ₀ : ‖starRingEnd ℂ b‖ = 1 := by rw [Complex.norm_conj, hb_eq]
    have hbζ₀ : b * starRingEnd ℂ b = 1 := by rw [mul_conj_eq_norm_sq, hb_eq]; norm_num
    have hVW : ‖a * b - c‖ = ‖a - starRingEnd ℂ b * c‖ := by
      have hf : a * b - c = b * (a - starRingEnd ℂ b * c) := by
        calc a * b - c = a * b - (b * starRingEnd ℂ b) * c := by rw [hbζ₀, one_mul]
          _ = b * (a - starRingEnd ℂ b * c) := by ring
      rw [hf, norm_mul, hb_eq, one_mul]
    have hm1 := (mobius_bound_on_unitDisc_iff b a c hb).mpr hineq1
    have hlim := radial_norm_le_of_unitDisc hζ₀ hm1
    rw [hbζ₀, sub_self, norm_zero, mul_comm c] at hlim
    have hV0 : ‖a - starRingEnd ℂ b * c‖ = 0 := le_antisymm hlim (norm_nonneg _)
    rw [hb_eq, one_pow, sub_self, hVW, hV0]
    norm_num

/-- Exact defect-determinant characterization of the closed tetrablock $\Gamma_{E(2;2;1,1)}$:
$x \in \Gamma_{E(2;2;1,1)}$ if and only if
$0 \le 1 - \|x_0\|^2 - \|x_0 x_1 - x_2\|$, $0 \le 1 - \|x_1\|^2 - \|x_0 x_1 - x_2\|$, and
$0 \le 1 - \|x_0\|^2 - \|x_1\|^2 + \|x_2\|^2 - 2 \|x_0 x_1 - x_2\|$. -/
theorem mem_closedTetrablock_iff_psd {x : Fin 3 → ℂ} :
    x ∈ closedTetrablock ↔
      0 ≤ 1 - ‖x 0‖ ^ 2 - ‖x 0 * x 1 - x 2‖ ∧
      0 ≤ 1 - ‖x 1‖ ^ 2 - ‖x 0 * x 1 - x 2‖ ∧
      0 ≤ 1 - ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 - 2 * ‖x 0 * x 1 - x 2‖ := by
  have hschur0 : x ∈ closedTetrablock ↔
      ‖x 0‖ ≤ 1 ∧ 2 * ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ ≤
        1 + ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 - ‖x 2‖ ^ 2 := by
    rw [mem_closedTetrablock_iff_schur]
    refine and_congr_right fun hx0 ↦ ?_
    rw [← mobius_bound_on_unitDisc_iff (x 0) (x 1) (x 2) hx0]
    refine forall₂_congr fun z₁ hz₁ ↦ ?_
    have hpos : 0 < ‖1 - x 0 * z₁‖ :=
      norm_pos_iff.mpr ((one_sub_mul_ne_zero_forall_unitDisc_iff (x 0)).mpr hx0 z₁ hz₁)
    rw [norm_div, div_le_one hpos]
  let xSwap : Fin 3 → ℂ := ![x 1, x 0, x 2]
  have hswap_iff : x ∈ closedTetrablock ↔ xSwap ∈ closedTetrablock := by
    simp only [mem_closedTetrablock_iff, xSwap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor <;> (intro h z₁ hz₁ z₂ hz₂ h0; exact h z₂ hz₂ z₁ hz₁ (by linear_combination h0))
  have hschur1 : x ∈ closedTetrablock ↔
      ‖x 1‖ ≤ 1 ∧ 2 * ‖x 1 - starRingEnd ℂ (x 0) * x 2‖ ≤
        1 + ‖x 1‖ ^ 2 - ‖x 0‖ ^ 2 - ‖x 2‖ ^ 2 := by
    rw [hswap_iff, mem_closedTetrablock_iff_schur]
    simp only [xSwap, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine and_congr_right fun hx1 ↦ ?_
    rw [← mobius_bound_on_unitDisc_iff (x 1) (x 0) (x 2) hx1]
    refine forall₂_congr fun z₁ hz₁ ↦ ?_
    have hpos : 0 < ‖1 - x 1 * z₁‖ :=
      norm_pos_iff.mpr ((one_sub_mul_ne_zero_forall_unitDisc_iff (x 1)).mpr hx1 z₁ hz₁)
    change ‖(x 0 - x 2 * z₁) / (1 - x 1 * z₁)‖ ≤ 1 ↔ _
    rw [norm_div, div_le_one hpos]
  have halg (a b c : ℂ) :
      ((1 - ‖a‖ ^ 2) - ‖a * b - c‖) ^ 2 - ‖b - starRingEnd ℂ a * c‖ ^ 2 =
        (1 - ‖a‖ ^ 2) * (1 - ‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖c‖ ^ 2 - 2 * ‖a * b - c‖) := by
    have hid := norm_sub_conj_mul_sq_sub_norm_mul_sub_sq b a c
    rw [mul_comm b a] at hid
    linear_combination -hid
  constructor
  · intro hx
    obtain ⟨hx0, hineq0⟩ := hschur0.mp hx
    obtain ⟨hx1, hineq1⟩ := hschur1.mp hx
    have hawy1 := awy_of_schur_pair hx0 hx1 hineq0 hineq1
    have hawy0 := awy_of_schur_pair hx1 hx0 hineq1 hineq0
    rw [mul_comm (x 1) (x 0)] at hawy0
    have hdiag0 : 0 ≤ 1 - ‖x 0‖ ^ 2 - ‖x 0 * x 1 - x 2‖ := by
      linarith [norm_nonneg (x 1 - starRingEnd ℂ (x 0) * x 2)]
    have hdiag1 : 0 ≤ 1 - ‖x 1‖ ^ 2 - ‖x 0 * x 1 - x 2‖ := by
      linarith [norm_nonneg (x 0 - starRingEnd ℂ (x 1) * x 2)]
    have hD : 0 ≤ 1 - ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 - 2 * ‖x 0 * x 1 - x 2‖ := by
      rcases lt_or_eq_of_le hx1 with hx1_lt | hx1_eq
      · have h1b_pos : 0 < 1 - ‖x 1‖ ^ 2 :=
          sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hx1_lt)
        have hle_sq : ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ ^ 2 ≤
            (1 - ‖x 1‖ ^ 2 - ‖x 0 * x 1 - x 2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        have hprod : 0 ≤ (1 - ‖x 1‖ ^ 2) *
            (1 - ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 - 2 * ‖x 0 * x 1 - x 2‖) := by
          have hid1 := halg (x 1) (x 0) (x 2)
          rw [mul_comm (x 1) (x 0)] at hid1
          linarith
        exact nonneg_of_mul_nonneg_right hprod h1b_pos
      · have hW0 : ‖x 0 * x 1 - x 2‖ = 0 := by
          have : 1 - ‖x 1‖ ^ 2 = 0 := by rw [hx1_eq]; norm_num
          linarith [norm_nonneg (x 0 * x 1 - x 2)]
        have hx2_eq : x 2 = x 0 * x 1 := (sub_eq_zero.mp (norm_eq_zero.mp hW0)).symm
        have hx2_norm : ‖x 2‖ = ‖x 0‖ := by rw [hx2_eq, norm_mul, hx1_eq, mul_one]
        rw [hx1_eq, hx2_norm, hW0]
        linarith
    exact ⟨hdiag0, hdiag1, hD⟩
  · rintro ⟨hdiag0, hdiag1, hD⟩
    let w : ℂ := x 0 * x 1 - x 2
    obtain ⟨ζ, hζ_norm, hwζ⟩ := exists_norm_eq_one_mul_eq_norm w
    have hζ_mul : ζ * starRingEnd ℂ ζ = 1 := by rw [mul_conj_eq_norm_sq, hζ_norm]; norm_num
    have hw_eq :
        w = ((Real.sqrt ‖w‖ : ℝ) : ℂ) * (starRingEnd ℂ ζ * ((Real.sqrt ‖w‖ : ℝ) : ℂ)) := by
      have hsq : ((Real.sqrt ‖w‖ : ℝ) : ℂ) * ((Real.sqrt ‖w‖ : ℝ) : ℂ) = (‖w‖ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg w)]
      calc w = w * (ζ * starRingEnd ℂ ζ) := by rw [hζ_mul, mul_one]
        _ = (w * ζ) * starRingEnd ℂ ζ := by ring
        _ = (‖w‖ : ℂ) * starRingEnd ℂ ζ := by rw [hwζ]
        _ = ((Real.sqrt ‖w‖ : ℝ) : ℂ) * (starRingEnd ℂ ζ * ((Real.sqrt ‖w‖ : ℝ) : ℂ)) := by
            rw [← hsq]; ring
    let r : ℂ := (Real.sqrt ‖w‖ : ℝ)
    let b : ℂ := starRingEnd ℂ ζ * r
    let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => x 0
      | 0, 1 => b
      | 1, 0 => r
      | 1, 1 => x 1
    have hbr : b * r = w := by dsimp [b, r]; linear_combination -hw_eq
    have hF_map : tetrablockMap F = x := by
      ext k
      fin_cases k
      · rfl
      · rfl
      · change F.det = x 2
        rw [Matrix.det_fin_two]
        simp only [F, Matrix.of_apply, hbr]
        dsimp [w]
        ring
    have hr_norm_sq : ‖r‖ ^ 2 = ‖w‖ := by
      dsimp [r]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (norm_nonneg w)]
    have hb_norm_sq : ‖b‖ ^ 2 = ‖w‖ := by
      dsimp [b]
      rw [norm_mul, Complex.norm_conj, hζ_norm, one_mul, hr_norm_sq]
    have hF_norm : ‖F‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]
      have hv_sq : ‖v‖ ^ 2 = ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      have hFv_sq : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) F) v‖ ^ 2 =
          ‖x 0 * v.ofLp 0 + b * v.ofLp 1‖ ^ 2 + ‖r * v.ofLp 0 + x 1 * v.ofLp 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, F]
      let a₀ : ℝ := 1 - ‖x 0‖ ^ 2 - ‖w‖
      let d₀ : ℝ := 1 - ‖x 1‖ ^ 2 - ‖w‖
      let z : ℂ := -(starRingEnd ℂ (x 0) * b + starRingEnd ℂ r * x 1)
      have ha₀ : 0 ≤ a₀ := hdiag0
      have hd₀ : 0 ≤ d₀ := hdiag1
      have hdet_psd : 0 ≤ a₀ * d₀ - ‖z‖ ^ 2 := by
        have hz_sq : ‖z‖ ^ 2 =
            ‖x 0‖ ^ 2 * ‖b‖ ^ 2 + ‖r‖ ^ 2 * ‖x 1‖ ^ 2 +
              2 * (x 0 * starRingEnd ℂ b * starRingEnd ℂ r * x 1).re := by
          dsimp [z]
          rw [norm_neg, norm_add_sq_complex, norm_mul, norm_mul,
            Complex.norm_conj, Complex.norm_conj, mul_pow, mul_pow]
          have hre : (starRingEnd ℂ (starRingEnd ℂ (x 0) * b) * (starRingEnd ℂ r * x 1)).re =
              (x 0 * starRingEnd ℂ b * starRingEnd ℂ r * x 1).re := by
            simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
          have hnrm : ‖starRingEnd ℂ r * x 1‖ = ‖r‖ * ‖x 1‖ := by
            rw [norm_mul, Complex.norm_conj]
          rw [hre, hnrm, mul_pow]
        have hx2_sq : ‖x 2‖ ^ 2 = ‖x 0 * x 1 - w‖ ^ 2 := by
          have : x 2 = x 0 * x 1 - w := by dsimp [w]; ring
          rw [this]
        rw [norm_sub_sq_complex, norm_mul, mul_pow] at hx2_sq
        have hre2 : (starRingEnd ℂ (x 0 * x 1) * w).re =
            (x 0 * starRingEnd ℂ b * starRingEnd ℂ r * x 1).re := by
          rw [← hbr]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        have hid_det : a₀ * d₀ - ‖z‖ ^ 2 =
            1 - ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 - 2 * ‖w‖ := by
          dsimp [a₀, d₀]; rw [hz_sq, hb_norm_sq, hr_norm_sq, hx2_sq, hre2]; ring
        rw [hid_det]; exact hD
      have hquad : ‖v‖ ^ 2 - ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) F) v‖ ^ 2 =
          a₀ * ‖v.ofLp 0‖ ^ 2 + d₀ * ‖v.ofLp 1‖ ^ 2 +
            2 * (starRingEnd ℂ (v.ofLp 0) * z * v.ofLp 1).re := by
        rw [hv_sq, hFv_sq, norm_add_sq_complex, norm_add_sq_complex]
        simp only [norm_mul, mul_pow, hb_norm_sq, hr_norm_sq]
        have hre_z : (starRingEnd ℂ (v.ofLp 0) * z * v.ofLp 1).re =
            -(starRingEnd ℂ (x 0 * v.ofLp 0) * (b * v.ofLp 1)).re -
              (starRingEnd ℂ (r * v.ofLp 0) * (x 1 * v.ofLp 1)).re := by
          dsimp [z]; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        dsimp [a₀, d₀]; rw [hre_z]; ring
      have hnonneg : 0 ≤ ‖v‖ ^ 2 - ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) F) v‖ ^ 2 := by
        rw [hquad]
        rcases eq_or_lt_of_le ha₀ with ha₀_zero | ha₀_pos
        · have ha0_eq : a₀ = 0 := ha₀_zero.symm
          have hz0 : z = 0 := by
            have hdet' : 0 ≤ 0 * d₀ - ‖z‖ ^ 2 := ha0_eq ▸ hdet_psd
            have hle0 : ‖z‖ ^ 2 ≤ 0 := by linarith
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
          rw [ha0_eq, hz0]
          simp only [zero_mul, zero_add, mul_zero, Complex.zero_re, add_zero]
          positivity
        · have hmul_pos : 0 ≤ (a₀ * ‖v.ofLp 0‖ ^ 2 + d₀ * ‖v.ofLp 1‖ ^ 2 +
              2 * (starRingEnd ℂ (v.ofLp 0) * z * v.ofLp 1).re) * a₀ := by
            have hsq_complete :
                (a₀ * ‖v.ofLp 0‖ ^ 2 + d₀ * ‖v.ofLp 1‖ ^ 2 +
                  2 * (starRingEnd ℂ (v.ofLp 0) * z * v.ofLp 1).re) * a₀ =
                  ‖(a₀ : ℂ) * v.ofLp 0 + z * v.ofLp 1‖ ^ 2 +
                    (a₀ * d₀ - ‖z‖ ^ 2) * ‖v.ofLp 1‖ ^ 2 := by
              have hadd := norm_add_sq_complex ((a₀ : ℂ) * v.ofLp 0) (z * v.ofLp 1)
              simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀_pos.le,
                mul_pow] at hadd
              have hre_match :
                  (starRingEnd ℂ ((a₀ : ℂ) * v.ofLp 0) * (z * v.ofLp 1)).re =
                    a₀ * (starRingEnd ℂ (v.ofLp 0) * z * v.ofLp 1).re := by
                simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
              rw [hadd, hre_match]; ring
            rw [hsq_complete]
            positivity
          exact nonneg_of_mul_nonneg_left hmul_pos ha₀_pos
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hnonneg)
    exact ⟨F, (structuredSingularValue_le_opNorm diagSubspace2 F).trans hF_norm, hF_map.symm⟩

/-- Abouhajar–White–Young inequality characterization of the closed tetrablock
$\Gamma_{E(2;2;1,1)}$: $x \in \Gamma_{E(2;2;1,1)}$ if and only if $\|x_0\| \le 1$ and
$\|x_0 - \overline{x_1} x_2\| + \|x_0 x_1 - x_2\| \le 1 - \|x_1\|^2$. -/
theorem mem_closedTetrablock_iff_abouhajar {x : Fin 3 → ℂ} :
    x ∈ closedTetrablock ↔
      ‖x 0‖ ≤ 1 ∧
        ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ + ‖x 0 * x 1 - x 2‖ ≤ 1 - ‖x 1‖ ^ 2 := by
  have halg :
      ((1 - ‖x 1‖ ^ 2) - ‖x 0 * x 1 - x 2‖) ^ 2 - ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ ^ 2 =
        (1 - ‖x 1‖ ^ 2) *
          (1 - ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 - 2 * ‖x 0 * x 1 - x 2‖) := by
    have hid := norm_sub_conj_mul_sq_sub_norm_mul_sub_sq (x 0) (x 1) (x 2)
    linear_combination -hid
  rw [mem_closedTetrablock_iff_psd]
  constructor
  · rintro ⟨hdiag0, hdiag1, hD⟩
    have hx0 : ‖x 0‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith [norm_nonneg (x 0 * x 1 - x 2)])
    have hx1 : ‖x 1‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith [norm_nonneg (x 0 * x 1 - x 2)])
    refine ⟨hx0, ?_⟩
    have hsq_ge : ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ ^ 2 ≤
        (1 - ‖x 1‖ ^ 2 - ‖x 0 * x 1 - x 2‖) ^ 2 := by
      have h1 : 0 ≤ 1 - ‖x 1‖ ^ 2 := sub_nonneg.mpr ((sq_le_one_iff₀ (norm_nonneg _)).mpr hx1)
      have hprod := mul_nonneg h1 hD
      linarith
    have hle := (sq_le_sq₀ (norm_nonneg _) hdiag1).mp hsq_ge
    linarith
  · rintro ⟨hx0, hawy⟩
    have hdiag1 : 0 ≤ 1 - ‖x 1‖ ^ 2 - ‖x 0 * x 1 - x 2‖ := by
      linarith [norm_nonneg (x 0 - starRingEnd ℂ (x 1) * x 2)]
    have hx1 : ‖x 1‖ ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith [norm_nonneg (x 0 * x 1 - x 2)])
    rcases lt_or_eq_of_le hx1 with hx1_lt | hx1_eq
    · have h1b_pos : 0 < 1 - ‖x 1‖ ^ 2 :=
        sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hx1_lt)
      have hsq : ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ ^ 2 ≤
          (1 - ‖x 1‖ ^ 2 - ‖x 0 * x 1 - x 2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
      have hD : 0 ≤ 1 - ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 - 2 * ‖x 0 * x 1 - x 2‖ :=
        nonneg_of_mul_nonneg_right (by linarith) h1b_pos
      have hdiag0 : 0 ≤ 1 - ‖x 0‖ ^ 2 - ‖x 0 * x 1 - x 2‖ := by
        rcases le_or_gt ‖x 0‖ ‖x 1‖ with hle01 | hgt01
        · have hsq01 : ‖x 0‖ ^ 2 ≤ ‖x 1‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle01 2
          linarith
        · have hdecomp : x 0 * (1 - ((‖x 1‖ ^ 2 : ℝ) : ℂ)) =
              (x 0 - starRingEnd ℂ (x 1) * x 2) -
                starRingEnd ℂ (x 1) * (x 0 * x 1 - x 2) := by
            have hc := conj_mul_eq_norm_sq (x 1)
            linear_combination x 0 * hc
          have htri : ‖x 0‖ * (1 - ‖x 1‖ ^ 2) ≤
              ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ + ‖x 1‖ * ‖x 0 * x 1 - x 2‖ := by
            have hn1 : ‖(1 : ℂ) - ((‖x 1‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖x 1‖ ^ 2 := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
                Real.norm_of_nonneg h1b_pos.le]
            calc ‖x 0‖ * (1 - ‖x 1‖ ^ 2)
                = ‖x 0 * (1 - ((‖x 1‖ ^ 2 : ℝ) : ℂ))‖ := by rw [norm_mul, hn1]
              _ = ‖(x 0 - starRingEnd ℂ (x 1) * x 2) -
                    starRingEnd ℂ (x 1) * (x 0 * x 1 - x 2)‖ := by rw [hdecomp]
              _ ≤ ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ +
                    ‖starRingEnd ℂ (x 1) * (x 0 * x 1 - x 2)‖ := norm_sub_le _ _
              _ = ‖x 0 - starRingEnd ℂ (x 1) * x 2‖ + ‖x 1‖ * ‖x 0 * x 1 - x 2‖ := by
                    rw [norm_mul, Complex.norm_conj]
          have h1_pos : 0 < 1 - ‖x 1‖ := sub_pos.mpr hx1_lt
          have hW_le : ‖x 0 * x 1 - x 2‖ ≤ (1 - ‖x 0‖) * (1 + ‖x 1‖) :=
            le_of_mul_le_mul_left (by nlinarith) h1_pos
          have hstep2 : (1 - ‖x 0‖) * (1 + ‖x 1‖) ≤ (1 - ‖x 0‖) * (1 + ‖x 0‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hx0)
          nlinarith
      exact ⟨hdiag0, hdiag1, hD⟩
    · have hW0 : ‖x 0 * x 1 - x 2‖ = 0 := by
        have : 1 - ‖x 1‖ ^ 2 = 0 := by rw [hx1_eq]; norm_num
        linarith [norm_nonneg (x 0 - starRingEnd ℂ (x 1) * x 2),
          norm_nonneg (x 0 * x 1 - x 2)]
      have hx2_eq : x 2 = x 0 * x 1 := (sub_eq_zero.mp (norm_eq_zero.mp hW0)).symm
      have hx2_norm : ‖x 2‖ = ‖x 0‖ := by rw [hx2_eq, norm_mul, hx1_eq, mul_one]
      have hx0_sq : ‖x 0‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mpr hx0
      refine ⟨by linarith, hdiag1, ?_⟩
      rw [hx1_eq, hx2_norm, hW0]
      linarith

/-- Coordinates $\|x_0\| \le 1$, $\|x_1\| \le 1$, and $\|x_2\| \le 1$ hold for every point
$x \in \Gamma_{E(2;2;1,1)}$. -/
theorem norm_le_one_of_mem_closedTetrablock {x : Fin 3 → ℂ} (hx : x ∈ closedTetrablock) :
    ‖x 0‖ ≤ 1 ∧ ‖x 1‖ ≤ 1 ∧ ‖x 2‖ ≤ 1 := by
  obtain ⟨hd0, hd1, -⟩ := mem_closedTetrablock_iff_psd.mp hx
  have hx0 : ‖x 0‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith [norm_nonneg (x 0 * x 1 - x 2)])
  have hx1 : ‖x 1‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith [norm_nonneg (x 0 * x 1 - x 2)])
  have hx2 : ‖x 2‖ ≤ 1 := by
    have htri : ‖x 2‖ ≤ ‖x 0‖ * ‖x 1‖ + ‖x 0 * x 1 - x 2‖ := by
      have heq : x 0 * x 1 - (x 0 * x 1 - x 2) = x 2 := by ring
      calc ‖x 2‖ = ‖x 0 * x 1 - (x 0 * x 1 - x 2)‖ := by rw [heq]
        _ ≤ ‖x 0 * x 1‖ + ‖x 0 * x 1 - x 2‖ := norm_sub_le _ _
        _ = ‖x 0‖ * ‖x 1‖ + ‖x 0 * x 1 - x 2‖ := by rw [norm_mul]
    have hamgm : 0 ≤ (‖x 0‖ - ‖x 1‖) ^ 2 := sq_nonneg _
    linarith
  exact ⟨hx0, hx1, hx2⟩

/-- Polynomial characterization of $\Gamma_{E(3;3;1,1,1)}$:
$x \in \Gamma_{E(3;3;1,1,1)}$ if and only if
$1 - x_0 z_1 - x_1 z_2 - x_3 z_3 + x_2 z_1 z_2 + x_4 z_1 z_3 + x_5 z_2 z_3 - x_6 z_1 z_2 z_3 \neq 0$
for all $z_1, z_2, z_3 \in \mathbb{D}$. -/
theorem mem_closedGamma33_iff {x : Fin 7 → ℂ} :
    x ∈ closedGamma33 ↔
      ∀ z₁ ∈ unitDisc, ∀ z₂ ∈ unitDisc, ∀ z₃ ∈ unitDisc,
        1 - x 0 * z₁ - x 1 * z₂ - x 3 * z₃ + x 2 * z₁ * z₂ + x 4 * z₁ * z₃ +
          x 5 * z₂ * z₃ - x 6 * z₁ * z₂ * z₃ ≠ 0 := by
  have hop_diag3 (z₁ z₂ z₃ : ℂ) :
      ‖(Matrix.diagonal ![z₁, z₂, z₃] : Matrix (Fin 3) (Fin 3) ℂ)‖ =
        max ‖z₁‖ (max ‖z₂‖ ‖z₃‖) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i <;> simp
    · exact max_le (norm_le_pi_norm ![z₁, z₂, z₃] 0)
        (max_le (norm_le_pi_norm ![z₁, z₂, z₃] 1) (norm_le_pi_norm ![z₁, z₂, z₃] 2))
  constructor
  · rintro ⟨A, hA, rfl⟩ z₁ hz₁ z₂ hz₂ z₃ hz₃
    rw [structuredSingularValue_le_one_iff] at hA
    rw [← det_one_sub_mul_diag3]
    apply hA (Matrix.diagonal ![z₁, z₂, z₃])
    · exact ⟨![z₁, z₂, z₃], rfl⟩
    · rw [hop_diag3]
      exact max_lt (mem_unitDisc_iff.mp hz₁)
        (max_lt (mem_unitDisc_iff.mp hz₂) (mem_unitDisc_iff.mp hz₃))
  · intro hpoly
    obtain ⟨A, hAx⟩ := gamma33Map_surjective x
    refine ⟨A, ?_, hAx.symm⟩
    rw [structuredSingularValue_le_one_iff]
    intro X hXE hXlt
    obtain ⟨z, rfl⟩ := mem_diagSubspace3_iff.mp hXE
    have hmat : Matrix.diagonal z = Matrix.diagonal ![z 0, z 1, z 2] := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hmat, hop_diag3, max_lt_iff, max_lt_iff] at hXlt
    rw [hmat, det_one_sub_mul_diag3, hAx]
    exact hpoly (z 0) (mem_unitDisc_iff.mpr hXlt.1) (z 1) (mem_unitDisc_iff.mpr hXlt.2.1)
      (z 2) (mem_unitDisc_iff.mpr hXlt.2.2)

/-- The tetrablock rational pencil slice $\tilde{y}(x, z_2) \in \mathbb{C}^3$ of a $7$-tuple
$x \in \mathbb{C}^7$ at $z_2 \in \mathbb{D}$, given by
$\left(\frac{x_0 - z_2 x_2}{1 - x_1 z_2},\ \frac{x_3 - z_2 x_5}{1 - x_1 z_2},\
\frac{x_4 - z_2 x_6}{1 - x_1 z_2}\right)$. -/
def gamma33Pencil (x : Fin 7 → ℂ) (z₂ : ℂ) : Fin 3 → ℂ :=
  ![(x 0 - z₂ * x 2) / (1 - x 1 * z₂),
    (x 3 - z₂ * x 5) / (1 - x 1 * z₂),
    (x 4 - z₂ * x 6) / (1 - x 1 * z₂)]

theorem gamma33Pencil_def (x : Fin 7 → ℂ) (z₂ : ℂ) :
    gamma33Pencil x z₂ =
      ![(x 0 - z₂ * x 2) / (1 - x 1 * z₂),
        (x 3 - z₂ * x 5) / (1 - x 1 * z₂),
        (x 4 - z₂ * x 6) / (1 - x 1 * z₂)] := rfl

/-- Tetrablock pencil characterization of $\Gamma_{E(3;3;1,1,1)}$ (used in Section 5):
$x \in \Gamma_{E(3;3;1,1,1)}$ if and only if $\|x_1\| \le 1$ and
`gamma33Pencil x z₂ ∈ closedTetrablock` for every $z_2 \in \mathbb{D}$. -/
theorem mem_closedGamma33_iff_pencil {x : Fin 7 → ℂ} :
    x ∈ closedGamma33 ↔
      ‖x 1‖ ≤ 1 ∧ ∀ z₂ ∈ unitDisc, gamma33Pencil x z₂ ∈ closedTetrablock := by
  rw [mem_closedGamma33_iff]
  constructor
  · intro h
    have hx1 : ‖x 1‖ ≤ 1 :=
      (one_sub_mul_ne_zero_forall_unitDisc_iff (x 1)).mp fun z₂ hz₂ ↦ by
        simpa using h 0 zero_mem_unitDisc z₂ hz₂ 0 zero_mem_unitDisc
    refine ⟨hx1, fun z₂ hz₂ ↦ ?_⟩
    rw [mem_closedTetrablock_iff]
    intro z₁ hz₁ z₃ hz₃
    have hden : 1 - x 1 * z₂ ≠ 0 :=
      (one_sub_mul_ne_zero_forall_unitDisc_iff (x 1)).mpr hx1 z₂ hz₂
    intro hzero
    apply h z₁ hz₁ z₂ hz₂ z₃ hz₃
    have hid : (1 - x 1 * z₂) *
        (1 - gamma33Pencil x z₂ 0 * z₁ - gamma33Pencil x z₂ 1 * z₃ +
          gamma33Pencil x z₂ 2 * z₁ * z₃) =
        1 - x 0 * z₁ - x 1 * z₂ - x 3 * z₃ + x 2 * z₁ * z₂ + x 4 * z₁ * z₃ +
          x 5 * z₂ * z₃ - x 6 * z₁ * z₂ * z₃ := by
      simp only [gamma33Pencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hden]
      ring
    rw [← hid, hzero, mul_zero]
  · rintro ⟨hx1, hpencil⟩ z₁ hz₁ z₂ hz₂ z₃ hz₃
    have hden : 1 - x 1 * z₂ ≠ 0 :=
      (one_sub_mul_ne_zero_forall_unitDisc_iff (x 1)).mpr hx1 z₂ hz₂
    have hnz := (mem_closedTetrablock_iff.mp (hpencil z₂ hz₂)) z₁ hz₁ z₃ hz₃
    have hid : (1 - x 1 * z₂) *
        (1 - gamma33Pencil x z₂ 0 * z₁ - gamma33Pencil x z₂ 1 * z₃ +
          gamma33Pencil x z₂ 2 * z₁ * z₃) =
        1 - x 0 * z₁ - x 1 * z₂ - x 3 * z₃ + x 2 * z₁ * z₂ + x 4 * z₁ * z₃ +
          x 5 * z₂ * z₃ - x 6 * z₁ * z₂ * z₃ := by
      simp only [gamma33Pencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hden]
      ring
    rw [← hid]
    exact mul_ne_zero hden hnz

/-- Polynomial characterization of $\Gamma_{E(3;2;1,2)}$ (in the degree-ordered coordinates of
Section 5): $s \in \Gamma_{E(3;2;1,2)}$ if and only if
$(1 - s_1 z + s_3 z^2) - z_1 (s_0 - s_2 z + s_4 z^2) \neq 0$ for all $z_1, z \in \mathbb{D}$. -/
theorem mem_closedGamma32_iff {s : Fin 5 → ℂ} :
    s ∈ closedGamma32 ↔
      ∀ z₁ ∈ unitDisc, ∀ z ∈ unitDisc,
        (1 - s 1 * z + s 3 * z ^ 2) - z₁ * (s 0 - s 2 * z + s 4 * z ^ 2) ≠ 0 := by
  constructor
  · rintro ⟨A, hA, rfl⟩ z₁ hz₁ z hz
    rw [structuredSingularValue_le_one_iff] at hA
    rw [← det_one_sub_mul_blockDiag12]
    apply hA (Matrix.diagonal ![z₁, z, z])
    · exact ⟨z₁, z, rfl⟩
    · rw [opNorm_diagonal_block12]
      exact max_lt (mem_unitDisc_iff.mp hz₁) (mem_unitDisc_iff.mp hz)
  · intro hpoly
    obtain ⟨A, hAs⟩ := gamma32Map_surjective s
    refine ⟨A, ?_, hAs.symm⟩
    rw [structuredSingularValue_le_one_iff]
    intro X hXE hXlt
    obtain ⟨z₁, z, rfl⟩ := mem_blockDiagSubspace12_iff.mp hXE
    rw [opNorm_diagonal_block12, max_lt_iff] at hXlt
    rw [det_one_sub_mul_blockDiag12, hAs]
    exact hpoly z₁ (mem_unitDisc_iff.mpr hXlt.1) z (mem_unitDisc_iff.mpr hXlt.2)

/-- Rational pencil function $\Psi(s, z) = \frac{s_0 - s_2 z + s_4 z^2}{1 - s_1 z + s_3 z^2}$
associated to $s \in \mathbb{C}^5$ in Section 5. -/
def gamma32Pencil (s : Fin 5 → ℂ) (z : ℂ) : ℂ :=
  (s 0 - s 2 * z + s 4 * z ^ 2) / (1 - s 1 * z + s 3 * z ^ 2)

theorem gamma32Pencil_def (s : Fin 5 → ℂ) (z : ℂ) :
    gamma32Pencil s z = (s 0 - s 2 * z + s 4 * z ^ 2) / (1 - s 1 * z + s 3 * z ^ 2) := rfl

/-- Rational Schur-pencil characterization of $\Gamma_{E(3;2;1,2)}$:
$s \in \Gamma_{E(3;2;1,2)}$ if and only if $1 - s_1 z + s_3 z^2 \neq 0$ and
$\|\Psi(s, z)\| \le 1$ for every $z \in \mathbb{D}$. -/
theorem mem_closedGamma32_iff_pencil {s : Fin 5 → ℂ} :
    s ∈ closedGamma32 ↔
      (∀ z ∈ unitDisc, 1 - s 1 * z + s 3 * z ^ 2 ≠ 0) ∧
        (∀ z ∈ unitDisc, ‖gamma32Pencil s z‖ ≤ 1) := by
  have hid (z₁ z : ℂ) (hd : 1 - s 1 * z + s 3 * z ^ 2 ≠ 0) :
      (1 - s 1 * z + s 3 * z ^ 2) * (1 - gamma32Pencil s z * z₁) =
        (1 - s 1 * z + s 3 * z ^ 2) - z₁ * (s 0 - s 2 * z + s 4 * z ^ 2) := by
    dsimp [gamma32Pencil]
    rw [mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ hd, mul_comm _ z₁]
  rw [mem_closedGamma32_iff]
  constructor
  · intro h
    have hden : ∀ z ∈ unitDisc, 1 - s 1 * z + s 3 * z ^ 2 ≠ 0 := fun z hz ↦ by
      simpa using h 0 zero_mem_unitDisc z hz
    refine ⟨hden, fun z hz ↦ ?_⟩
    apply (one_sub_mul_ne_zero_forall_unitDisc_iff (gamma32Pencil s z)).mp
    intro z₁ hz₁ hzero
    apply h z₁ hz₁ z hz
    rw [← hid z₁ z (hden z hz), hzero, mul_zero]
  · rintro ⟨hden, hschur⟩ z₁ hz₁ z hz
    have hnz := (one_sub_mul_ne_zero_forall_unitDisc_iff (gamma32Pencil s z)).mpr
      (hschur z hz) z₁ hz₁
    rw [← hid z₁ z (hden z hz)]
    exact mul_ne_zero (hden z hz) hnz

end Papers.arxiv_2511_01648
