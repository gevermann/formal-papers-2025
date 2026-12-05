module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11955.QSeriesF1

import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Difference and Symmetry Identities (2.11) and (2.13) for $f_1$

Formalization of the difference identity (2.11) (cleared and hypergeometric forms) and symmetry
identity (2.13) of Lemma 2 (`lemma: f1`, `main.tex:918-971`) for $f_1(x_0, x_1; a; q)$ from
G. Shibukawa and S. Tsuchimi, *"A generalization of Zwegers' multivariable $\mu$-function"*
(`arXiv:2503.11955`).

## Main declarations

* `fMulti_one_sub_shift_cleared`: cleared difference identity valid for all $a \in \mathbb{C}$.
* `fMulti_one_sub_shift` (2.11): hypergeometric difference identity with
  ${}_1\phi_1(q/a; 0; q; a x_0 x_1)$.
* `fMulti_one_symm` (2.13): symmetry $f_1(x_0, x_1; a) = f_1(x_1, x_0; a)$.

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`), Section 2, Lemma 2
  (`lemma: f1`, `L918-971`, eqs. (2.11) and (2.13)).
-/

namespace Papers.arxiv_2503_11955

open Complex Filter MeasureTheory Set Topology
open scoped Real UpperHalfPlane

public section

private lemma xCoord_zero' : xCoord 0 = 1 := by
  rw [xCoord_def, mul_zero, Complex.exp_zero]

private lemma xCoord_add' (u v : ℂ) : xCoord (u + v) = xCoord u * xCoord v := by
  rw [xCoord_def, xCoord_def, xCoord_def, mul_add, Complex.exp_add]

private lemma xCoord_sub' (u v : ℂ) : xCoord (u - v) = xCoord u * (xCoord v)⁻¹ := by
  rw [xCoord_def, xCoord_def, xCoord_def, mul_sub, Complex.exp_sub, div_eq_mul_inv]

private lemma f1_sub_shift_base_q {x₀ x₁ y : ℂ} {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hθx₀ : QCalculus.qThetaSeries q x₀ ≠ 0) (hθx₁ : QCalculus.qThetaSeries q x₁ ≠ 0)
    (hθyx₀ : QCalculus.qThetaSeries q (y / x₀) ≠ 0)
    (hθx₁y : QCalculus.qThetaSeries q (x₁ * y) ≠ 0) :
    fMulti ![x₀, x₁] q q - fMulti ![x₀ * y⁻¹, x₁ * y] q q =
      (TauCeti.qPochhammerInf q q ^ 3 * QCalculus.qThetaSeries q (-y) *
          QCalculus.qThetaSeries q (-(x₁ * y / x₀))) /
        (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁ *
          QCalculus.qThetaSeries q (y / x₀) * QCalculus.qThetaSeries q (x₁ * y)) := by
  obtain ⟨τ, hqτ⟩ := exists_upperHalfPlane_cexp_eq hq hq0
  have hqτ' : qParam τ = q := by rw [qParam_def, hqτ]
  obtain ⟨u₀, hu₀⟩ := exists_cexp_eq (neg_ne_zero.mpr hx₀)
  obtain ⟨u₁, hu₁⟩ := exists_cexp_eq (neg_ne_zero.mpr hx₁)
  obtain ⟨z₀, hz₀⟩ := exists_cexp_eq hy
  have hu₀_eq : x₀ = -xCoord u₀ := by rw [xCoord_def, hu₀, neg_neg]
  have hu₁_eq : x₁ = -xCoord u₁ := by rw [xCoord_def, hu₁, neg_neg]
  have hz₀_eq : y = xCoord z₀ := by rw [xCoord_def, hz₀]
  have hu₀_notMem : u₀ ∉ τ.periodPair.lattice :=
    notMem_lattice_of_qThetaSeries_neg_xCoord (by simpa only [hqτ', ← hu₀_eq] using hθx₀)
  have hu₁_notMem : u₁ ∉ τ.periodPair.lattice :=
    notMem_lattice_of_qThetaSeries_neg_xCoord (by simpa only [hqτ', ← hu₁_eq] using hθx₁)
  have hzu₀_notMem : z₀ - u₀ ∉ τ.periodPair.lattice := by
    refine notMem_lattice_of_qThetaSeries_neg_xCoord ?_
    have heq : -xCoord (z₀ - u₀) = y / x₀ := by
      rw [xCoord_sub', ← hz₀_eq, hu₀_eq]; field_simp [hx₀, xCoord_ne_zero u₀]
    simpa only [hqτ', heq] using hθyx₀
  have hzu₁_notMem : z₀ + u₁ ∉ τ.periodPair.lattice := by
    refine notMem_lattice_of_qThetaSeries_neg_xCoord ?_
    have heq : -xCoord (z₀ + u₁) = x₁ * y := by
      rw [xCoord_add', ← hz₀_eq, hu₁_eq]; ring
    simpa only [hqτ', heq] using hθx₁y
  let L : PeriodPair := τ.periodPair
  let term : ℂ → ℤ → ℂ := fun w n ↦
    (x₁ * xCoord w) ^ (-n) * q ^ (n * (n + 1) / 2) / (1 + x₀ * (xCoord w)⁻¹ * q ^ n)
  let S : ℂ → ℂ := fun w ↦ ∑' n : ℤ, term w n
  let F₀ : ℂ → ℂ := fun w ↦
    QCalculus.qThetaSeries q (xCoord w / x₀) * QCalculus.qThetaSeries q (x₁ * xCoord w) *
      fMulti ![x₀, x₁] q q
  let P : ℂ → ℂ := fun w ↦ QCalculus.qThetaSeries q (xCoord w / x₀) * S w
  let Rhs : ℂ → ℂ := fun w ↦
    (TauCeti.qPochhammerInf q q ^ 3 * QCalculus.qThetaSeries q (-xCoord w) *
        QCalculus.qThetaSeries q (-(x₁ * xCoord w / x₀))) /
      (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁)
  let G : ℂ → ℂ := fun w ↦ by
    classical exact if w - u₀ ∈ L.lattice then 0 else F₀ w - P w - Rhs w
  have hxCoord_diff : Differentiable ℂ xCoord := by
    rw [show xCoord = fun w : ℂ ↦ cexp (2 * π * I * w) from funext xCoord_def]
    exact fun w ↦ (((hasDerivAt_id w).const_mul (2 * π * I)).cexp).differentiableAt
  have hnot_pole : ∀ w : ℂ, w - u₀ ∉ L.lattice → ∀ n : ℤ, 1 + x₀ * (xCoord w)⁻¹ * q ^ n ≠ 0 :=
    fun w hw n h0 ↦ by
      have hm := xCoord_mul_qParam_zpow_ne_one hw (-n)
      apply hm
      have hinv : xCoord w * (xCoord u₀)⁻¹ * qParam τ ^ (-n) =
          -(x₀ * (xCoord w)⁻¹ * q ^ n)⁻¹ := by
        rw [hu₀_eq, hqτ', zpow_neg]
        field_simp [xCoord_ne_zero w, xCoord_ne_zero u₀, zpow_ne_zero n hq0]
      rw [xCoord_sub', hinv,
        show x₀ * (xCoord w)⁻¹ * q ^ n = -1 from eq_neg_of_add_eq_zero_right h0]
      norm_num
  have hS_summable : ∀ w : ℂ, w - u₀ ∉ L.lattice → Summable (term w) := fun w hw ↦ by
    obtain ⟨M₀, hM₀⟩ := summable_appellSum_ball (x₀ := x₀) (x₁ := x₁) (q := q) (z₀ := w) hq hq0
      hx₀ hx₁
    obtain ⟨_, u, hu, hbu⟩ := hM₀ w (Metric.mem_ball_self one_pos)
    let s := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
    have ht1 : Summable fun n : ℤ ↦ if n ∈ s then term w n else 0 :=
      summable_of_ne_finset_zero (s := s) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
    have ht2 : Summable fun n : ℤ ↦ if n ∈ s then 0 else term w n :=
      (hu.of_nonneg_of_le (fun n ↦ by by_cases h : n ∈ s <;> simp [h]) fun n ↦ by
        by_cases h : n ∈ s
        · simp only [h, ↓reduceIte, norm_zero]
          exact le_trans (by split_ifs <;> positivity) (hbu w (Metric.mem_ball_self one_pos) n)
        · simp only [h, ↓reduceIte]
          have hb := hbu w (Metric.mem_ball_self one_pos) n
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h] at hb
          exact hb).of_norm
    exact (ht1.add ht2).congr fun n ↦ by by_cases h : n ∈ s <;> simp [h]
  have hf_eq_S : ∀ w : ℂ, w - u₀ ∉ L.lattice → w + u₁ ∉ L.lattice →
      fMulti ![x₀ * (xCoord w)⁻¹, x₁ * xCoord w] q q =
        S w / QCalculus.qThetaSeries q (x₁ * xCoord w) := fun w hw0 hw1 ↦ by
    have hθ_ne : QCalculus.qThetaSeries q (x₁ * xCoord w) ≠ 0 := by
      have heq : x₁ * xCoord w = -xCoord (w + u₁) := by rw [xCoord_add', hu₁_eq]; ring
      rw [heq, ← hqτ']; exact qThetaSeries_neg_xCoord_ne_zero hw1
    rw [fMulti_fin_one_eq, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    set P_inf := TauCeti.qPochhammerInf (-(x₀ * (xCoord w)⁻¹) * q ^ n * q) q
    have hp_ne : P_inf ≠ 0 := by
      have heq : -(x₀ * (xCoord w)⁻¹) * q ^ n * q = xCoord (u₀ - w) * qParam τ ^ (n + 1) := by
        rw [xCoord_sub', hqτ', hu₀_eq, zpow_add_one₀ hq0]; field_simp [xCoord_ne_zero w]
      dsimp only [P_inf]
      rw [heq, ← hqτ']
      exact qPochhammerInf_xCoord_mul_qParam_ne_zero (fun hm ↦ hw0 (by
        have hn := L.lattice.neg_mem hm; rwa [show -(u₀ - w) = w - u₀ by ring] at hn)) (n + 1)
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-(x₀ * (xCoord w)⁻¹) * q ^ n)
    change _ = (1 - -(x₀ * (xCoord w)⁻¹) * q ^ n) * P_inf at hshift
    have hpi : TauCeti.qPochhammerInf (-q * (x₀ * (xCoord w)⁻¹) * q ^ n) q /
          TauCeti.qPochhammerInf (-(x₀ * (xCoord w)⁻¹) * q ^ n) q =
        (1 + x₀ * (xCoord w)⁻¹ * q ^ n)⁻¹ := by
      rw [show -q * (x₀ * (xCoord w)⁻¹) * q ^ n = -(x₀ * (xCoord w)⁻¹) * q ^ n * q by ring,
        hshift, show 1 - -(x₀ * (xCoord w)⁻¹) * q ^ n = 1 + x₀ * (xCoord w)⁻¹ * q ^ n by ring]
      change P_inf / ((1 + x₀ * (xCoord w)⁻¹ * q ^ n) * P_inf) = (1 + x₀ * (xCoord w)⁻¹ * q ^ n)⁻¹
      rw [mul_comm _ P_inf, div_mul_eq_div_div, div_self hp_ne, one_div]
    rw [hpi]; dsimp only [term]; field_simp [hθ_ne, hnot_pole w hw0 n]
  have hG_zero : G 0 = 0 := by
    have h0u₀ : (0 : ℂ) - u₀ ∉ L.lattice := fun h ↦
      hu₀_notMem (by simpa using L.lattice.neg_mem h)
    have h0u₁ : (0 : ℂ) + u₁ ∉ L.lattice := by simpa using hu₁_notMem
    have hx_0 : fMulti ![x₀ * (xCoord 0)⁻¹, x₁ * xCoord 0] q q = fMulti ![x₀, x₁] q q := by
      simp [xCoord_zero']
    have hP0 : P 0 = F₀ 0 := by
      dsimp only [P, F₀]
      rw [← hx_0, hf_eq_S 0 h0u₀ h0u₁, xCoord_zero', mul_one]
      field_simp [hθx₁]
    have hR0 : Rhs 0 = 0 := by simp [Rhs, xCoord_zero', QCalculus.qThetaSeries_neg_one hq]
    simp only [G, h0u₀, ↓reduceIte, hP0, hR0, sub_self]
  have hG_u₀ : G u₀ = 0 := by simp only [G, sub_self, L.lattice.zero_mem, ↓reduceIte]
  have hG_one : Function.Periodic G 1 := fun w ↦ by
    have hmem : w + 1 - u₀ ∈ L.lattice ↔ w - u₀ ∈ L.lattice := by
      rw [show w + 1 - u₀ = (w - u₀) + 1 by ring]
      exact L.lattice.add_mem_iff_left τ.one_mem_lattice_periodPair
    have hx1 : xCoord (w + 1) = xCoord w := xCoord_add_one w
    dsimp only [G]
    by_cases hw : w - u₀ ∈ L.lattice
    · simp only [hw, hmem.mpr hw, ↓reduceIte]
    · have hw1 : w + 1 - u₀ ∉ L.lattice := mt hmem.mp hw
      simp only [hw, hw1, ↓reduceIte, F₀, P, Rhs, S, term, hx1]
  have hG_tau : ∀ w : ℂ, G (w + (τ : ℂ)) = x₀ * x₁⁻¹ * (xCoord w) ^ (-2 : ℤ) * G w := fun w ↦ by
    have hmem : w + (τ : ℂ) - u₀ ∈ L.lattice ↔ w - u₀ ∈ L.lattice := by
      rw [show w + (τ : ℂ) - u₀ = (w - u₀) + (τ : ℂ) by ring]
      exact L.lattice.add_mem_iff_left τ.coe_mem_lattice_periodPair
    dsimp only [G]
    by_cases hw : w - u₀ ∈ L.lattice
    · simp only [hw, hmem.mpr hw, ↓reduceIte, mul_zero]
    · have hwτ : w + (τ : ℂ) - u₀ ∉ L.lattice := mt hmem.mp hw
      simp only [hw, hwτ, ↓reduceIte]
      have hxτ : xCoord (w + (τ : ℂ)) = xCoord w * q := by rw [xCoord_add_tau, hqτ']
      have hxw : xCoord w ≠ 0 := xCoord_ne_zero w
      have hθ1 : QCalculus.qThetaSeries q (xCoord w / x₀) =
          (xCoord w / x₀) * QCalculus.qThetaSeries q (xCoord w * q / x₀) := by
        have h := QCalculus.qThetaSeries_mul_q hq hq0 (div_ne_zero hxw hx₀)
        rwa [show xCoord w / x₀ * q = xCoord w * q / x₀ by ring] at h
      have hθ2 : QCalculus.qThetaSeries q (x₁ * xCoord w) =
          (x₁ * xCoord w) * QCalculus.qThetaSeries q (x₁ * (xCoord w * q)) := by
        simpa [mul_assoc] using QCalculus.qThetaSeries_mul_q hq hq0 (mul_ne_zero hx₁ hxw)
      have hθ3 : QCalculus.qThetaSeries q (-xCoord w) =
          (-xCoord w) * QCalculus.qThetaSeries q (-(xCoord w * q)) := by
        simpa [neg_mul] using QCalculus.qThetaSeries_mul_q hq hq0 (neg_ne_zero.mpr hxw)
      have hθ4 : QCalculus.qThetaSeries q (-(x₁ * xCoord w / x₀)) =
          (-(x₁ * xCoord w / x₀)) * QCalculus.qThetaSeries q (-(x₁ * (xCoord w * q) / x₀)) := by
        have h := QCalculus.qThetaSeries_mul_q hq hq0
          (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hx₁ hxw) hx₀))
        rwa [show -(x₁ * xCoord w / x₀) * q = -(x₁ * (xCoord w * q) / x₀) by ring] at h
      have hS_tau : S (w + (τ : ℂ)) = x₁⁻¹ * (xCoord w)⁻¹ * S w := by
        dsimp only [S]
        rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        dsimp only [Equiv.coe_addRight, Function.comp_apply, term]
        have hxq_ne : x₁ * (xCoord w * q) ≠ 0 := mul_ne_zero hx₁ (mul_ne_zero hxw hq0)
        have hqinv : q ^ (-(n + 1)) * q ^ (n + 1) = 1 := by
          rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
        have hpow_id : (x₁ * (xCoord w * q)) ^ (-(n + 1)) =
            x₁⁻¹ * (xCoord w)⁻¹ * (x₁ * xCoord w) ^ (-n) * q ^ (-(n + 1)) := by
          conv_lhs => rw [neg_add, zpow_add₀ hxq_ne, mul_zpow, mul_zpow]
          rw [show -(n + 1) = -1 + -n by ring, zpow_add₀ hq0]
          simp only [zpow_neg_one, mul_zpow]; ring
        rw [hxτ, zpow_tri_succ q hq0 n, hpow_id,
          show x₀ * (xCoord w * q)⁻¹ * q ^ (n + 1) = x₀ * (xCoord w)⁻¹ * q ^ n by
            rw [zpow_add_one₀ hq0]; field_simp [hq0, hxw],
          show x₁⁻¹ * (xCoord w)⁻¹ * (x₁ * xCoord w) ^ (-n) * q ^ (-(n + 1)) *
              (q ^ (n + 1) * q ^ (n * (n + 1) / 2)) =
            x₁⁻¹ * (xCoord w)⁻¹ * (x₁ * xCoord w) ^ (-n) *
              (q ^ (-(n + 1)) * q ^ (n + 1)) * q ^ (n * (n + 1) / 2) by ring,
          hqinv, mul_one]
        ring
      have hF0_tau : F₀ (w + (τ : ℂ)) = x₀ * x₁⁻¹ * (xCoord w) ^ (-2 : ℤ) * F₀ w := by
        dsimp only [F₀]; rw [hxτ]
        have h_1 : QCalculus.qThetaSeries q (xCoord w * q / x₀) =
            (xCoord w / x₀)⁻¹ * QCalculus.qThetaSeries q (xCoord w / x₀) := by
          rw [hθ1]; field_simp [hxw, hx₀]
        have h_2 : QCalculus.qThetaSeries q (x₁ * (xCoord w * q)) =
            (x₁ * xCoord w)⁻¹ * QCalculus.qThetaSeries q (x₁ * xCoord w) := by
          rw [hθ2]; field_simp [hx₁, hxw]
        rw [h_1, h_2, show (xCoord w) ^ (-2 : ℤ) = ((xCoord w) ^ (2 : ℕ))⁻¹ by
          rw [zpow_neg]; norm_cast]
        field_simp [hx₀, hx₁, hxw]
      have hP_tau : P (w + (τ : ℂ)) = x₀ * x₁⁻¹ * (xCoord w) ^ (-2 : ℤ) * P w := by
        dsimp only [P]; rw [hS_tau, hxτ]
        have h_1 : QCalculus.qThetaSeries q (xCoord w * q / x₀) =
            (xCoord w / x₀)⁻¹ * QCalculus.qThetaSeries q (xCoord w / x₀) := by
          rw [hθ1]; field_simp [hxw, hx₀]
        rw [h_1, show (xCoord w) ^ (-2 : ℤ) = ((xCoord w) ^ (2 : ℕ))⁻¹ by
          rw [zpow_neg]; norm_cast]
        field_simp [hx₀, hx₁, hxw]
      have hR_tau : Rhs (w + (τ : ℂ)) = x₀ * x₁⁻¹ * (xCoord w) ^ (-2 : ℤ) * Rhs w := by
        dsimp only [Rhs]; rw [hxτ]
        have h_3 : QCalculus.qThetaSeries q (-(xCoord w * q)) =
            (-xCoord w)⁻¹ * QCalculus.qThetaSeries q (-xCoord w) := by
          rw [hθ3]; field_simp [hxw]
        have h_4 : QCalculus.qThetaSeries q (-(x₁ * (xCoord w * q) / x₀)) =
            (-(x₁ * xCoord w / x₀))⁻¹ * QCalculus.qThetaSeries q (-(x₁ * xCoord w / x₀)) := by
          rw [hθ4]; field_simp [hx₀, hx₁, hxw]
        rw [h_3, h_4, show (xCoord w) ^ (-2 : ℤ) = ((xCoord w) ^ (2 : ℕ))⁻¹ by
          rw [zpow_neg]; norm_cast]
        field_simp [hx₀, hx₁, hxw]
      rw [hF0_tau, hP_tau, hR_tau]; ring
  have hθ_comp_diff : ∀ (c : ℂ) (hc : c ≠ 0),
      Differentiable ℂ (fun w ↦ QCalculus.qThetaSeries q (c * xCoord w)) := fun c hc w ↦
    ((QCalculus.differentiableOn_qThetaSeries hq).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero hc (xCoord_ne_zero w)))).comp w
      ((hxCoord_diff w).const_mul c)
  have hF0_diff : Differentiable ℂ F₀ := by
    have h1 : Differentiable ℂ (fun w ↦ QCalculus.qThetaSeries q (xCoord w / x₀)) := by
      rw [show (fun w ↦ QCalculus.qThetaSeries q (xCoord w / x₀)) =
        fun w ↦ QCalculus.qThetaSeries q (x₀⁻¹ * xCoord w) from funext fun w ↦ by
          rw [div_eq_mul_inv, mul_comm]]
      exact hθ_comp_diff x₀⁻¹ (inv_ne_zero hx₀)
    have h2 := hθ_comp_diff x₁ hx₁
    exact (h1.mul h2).mul (differentiable_const _)
  have hRhs_diff : Differentiable ℂ Rhs := by
    have h3 : Differentiable ℂ (fun w ↦ QCalculus.qThetaSeries q (-xCoord w)) := by
      rw [show (fun w ↦ QCalculus.qThetaSeries q (-xCoord w)) =
        fun w ↦ QCalculus.qThetaSeries q ((-1 : ℂ) * xCoord w) from funext fun w ↦ by
          congr 1; ring]
      exact hθ_comp_diff (-1) (by norm_num)
    have h4 : Differentiable ℂ (fun w ↦ QCalculus.qThetaSeries q (-(x₁ * xCoord w / x₀))) := by
      rw [show (fun w ↦ QCalculus.qThetaSeries q (-(x₁ * xCoord w / x₀))) =
        fun w ↦ QCalculus.qThetaSeries q ((-(x₁ / x₀)) * xCoord w) from funext fun w ↦ by
          congr 1; ring]
      exact hθ_comp_diff (-(x₁ / x₀)) (neg_ne_zero.mpr (div_ne_zero hx₁ hx₀))
    exact (((differentiable_const _).mul h3).mul h4).div_const _
  have hS_diff_off : ∀ z : ℂ, z - u₀ ∉ L.lattice → DifferentiableAt ℂ S z := fun z hz ↦ by
    have hopen : IsOpen {w : ℂ | w - u₀ ∉ L.lattice} :=
      L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen z hz
    let r : ℝ := min δ 1
    have hr_pos : 0 < r := lt_min hδ_pos one_pos
    have hr_sub : Metric.ball z r ⊆ Metric.ball z 1 := Metric.ball_subset_ball (min_le_right _ _)
    have hr_lat : ∀ w ∈ Metric.ball z r, w - u₀ ∉ L.lattice := fun w hw ↦
      hδ_ball (Metric.ball_subset_ball (min_le_left _ _) hw)
    obtain ⟨M₀, hM₀⟩ := summable_appellSum_ball (x₀ := x₀) (x₁ := x₁) (q := q) (z₀ := z)
      hq hq0 hx₀ hx₁
    obtain ⟨_, u, hu, hbu⟩ := hM₀ z (Metric.mem_ball_self one_pos)
    let s : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
    have h_eq : ∀ w ∈ Metric.ball z r, S w =
        (∑ n ∈ s, term w n) + ∑' n : ℤ, if n ∈ s then 0 else term w n := fun w hw ↦
      tsum_eq_sum_add_tsum_ite s (term w) (hS_summable w (hr_lat w hw))
    have hterm_diff : ∀ n : ℤ, DifferentiableOn ℂ (fun w ↦ term w n) (Metric.ball z r) :=
      fun n w hw ↦
        (((((hxCoord_diff w).const_mul x₁).zpow (m := -n)
            (Or.inl (mul_ne_zero hx₁ (xCoord_ne_zero w)))).mul_const _).div
          ((differentiableAt_const 1).add
            ((((hxCoord_diff w).inv (xCoord_ne_zero w)).const_mul x₀).mul_const _))
          (hnot_pole w (hr_lat w hw) n)).differentiableWithinAt
    have hfin_diff : DifferentiableAt ℂ (fun w ↦ ∑ n ∈ s, term w n) z :=
      (DifferentiableOn.fun_sum fun n _ ↦ hterm_diff n).differentiableAt
        (Metric.ball_mem_nhds z hr_pos)
    have htail_diff : DifferentiableOn ℂ
        (fun w ↦ ∑' n : ℤ, if n ∈ s then 0 else term w n) (Metric.ball z r) :=
      Complex.differentiableOn_tsum_of_summable_norm hu (fun n ↦ by
        by_cases h : n ∈ s
        · simp only [h, ↓reduceIte]; exact differentiableOn_const 0
        · simp only [h, ↓reduceIte]; exact hterm_diff n)
        Metric.isOpen_ball (fun n w hw ↦ by
          by_cases h : n ∈ s
          · simp only [h, ↓reduceIte, norm_zero]
            exact le_trans (by split_ifs <;> positivity) (hbu w (hr_sub hw) n)
          · simp only [h, ↓reduceIte]
            have hb := hbu w (hr_sub hw) n
            rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h] at hb
            exact hb)
    have hsum_diff := hfin_diff.add (htail_diff.differentiableAt (Metric.ball_mem_nhds z hr_pos))
    exact hsum_diff.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds z hr_pos)
      fun w hw ↦ h_eq w hw)
  have hG_diff_u₀ : DifferentiableAt ℂ G u₀ := by
    have hlat_nhds : ∀ᶠ w in 𝓝[≠] u₀, w - u₀ ∉ L.lattice := by
      have hev : Tendsto (fun w : ℂ ↦ w - u₀) (𝓝[≠] u₀) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨((continuous_id.sub continuous_const).tendsto u₀ |>.mono_left
          nhdsWithin_le_nhds).trans (by simp),
          eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hw ↦ sub_ne_zero.mpr hw)⟩
      exact hev.eventually (L.eventually_notMem_lattice 0)
    have hopen0 : IsOpen (({0} : Set ℂ) ∪ L.lattice)ᶜ :=
      (isClosed_singleton.union L.isClosed_lattice).isOpen_compl
    have hu0_nhds : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ w ∈ Metric.ball u₀ δ, w ≠ u₀ → w - u₀ ∉ L.lattice := by
      have h_ne0 : ∀ᶠ w in 𝓝[≠] u₀, w - u₀ ∉ L.lattice := hlat_nhds
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ne0
      obtain ⟨δ, hδ_pos, hδ⟩ := h_ne0
      refine ⟨min δ 1, lt_min hδ_pos one_pos, min_le_right _ _, fun w hw hwu ↦
        hδ (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)) hwu⟩
    obtain ⟨δ, hδ_pos, hδ_le, hδ_lat⟩ := hu0_nhds
    obtain ⟨M₀, hM₀⟩ := summable_appellSum_ball (x₀ := x₀) (x₁ := x₁) (q := q) (z₀ := u₀)
      hq hq0 hx₀ hx₁
    obtain ⟨_, u, hu, hbu⟩ := hM₀ u₀ (Metric.mem_ball_self one_pos)
    let s : Finset ℤ := insert 0 (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ))
    have hrest_ne : ∀ n : ℤ, n ≠ 0 → 1 + x₀ * (xCoord u₀)⁻¹ * q ^ n ≠ 0 := fun n hn ↦ by
      rw [hu₀_eq, show -xCoord u₀ * (xCoord u₀)⁻¹ * q ^ n = -(q ^ n) by
        field_simp [xCoord_ne_zero u₀], ← sub_eq_add_neg, sub_ne_zero]
      intro h1
      have hqn := congrArg norm h1
      rw [norm_one, norm_zpow] at hqn
      rcases lt_trichotomy n 0 with hn0 | rfl | hn0
      · have hk : 0 < (-n).natAbs := by omega
        rw [show n = -(((-n).natAbs : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast] at hqn
        have hqn' : ‖q‖ ^ (-n).natAbs = 1 := inv_eq_one.mp hqn.symm
        have := pow_lt_one₀ (norm_nonneg q) hq hk.ne'
        linarith
      · exact hn rfl
      · have hk : 0 < n.natAbs := by omega
        rw [show n = (n.natAbs : ℤ) by omega, zpow_natCast] at hqn
        have := pow_lt_one₀ (norm_nonneg q) hq hk.ne'
        linarith
    have hterm_diff_at_u0 : ∀ n : ℤ, n ≠ 0 → DifferentiableAt ℂ (fun w ↦ term w n) u₀ :=
      fun n hn ↦ by
        refine (((hxCoord_diff u₀).const_mul x₁).zpow (m := -n) (Or.inl
          (mul_ne_zero hx₁ (xCoord_ne_zero u₀)))).mul_const _ |>.div ?_ (hrest_ne n hn)
        exact (differentiableAt_const 1).add
          ((((hxCoord_diff u₀).inv (xCoord_ne_zero u₀)).const_mul x₀).mul_const _)
    have h_small_ball : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
        ∀ w ∈ Metric.ball u₀ r, ∀ n ∈ s.erase 0, 1 + x₀ * (xCoord w)⁻¹ * q ^ n ≠ 0 := by
      have hcont : ∀ n ∈ s.erase 0, ContinuousAt (fun w ↦ 1 + x₀ * (xCoord w)⁻¹ * q ^ n) u₀ :=
        fun n _ ↦ continuousAt_const.add
          (((hxCoord_diff.continuous.continuousAt.inv₀ (xCoord_ne_zero u₀)).const_mul x₀).mul_const
            _)
      have hev : ∀ᶠ w in 𝓝 u₀, ∀ n ∈ s.erase 0, 1 + x₀ * (xCoord w)⁻¹ * q ^ n ≠ 0 := by
        refine (Filter.eventually_all_finset (s.erase 0)).mpr fun n hn ↦ ?_
        exact (hcont n hn).eventually_ne (hrest_ne n (Finset.ne_of_mem_erase hn))
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨min r δ, lt_min hr_pos hδ_pos, min_le_right _ _, fun w hw ↦
        hr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))⟩
    obtain ⟨r, hr_pos, hr_le, hr_ne⟩ := h_small_ball
    let S_rest : ℂ → ℂ := fun w ↦ ∑' n : ℤ, if n = 0 then 0 else term w n
    have hS_rest_diff : DifferentiableAt ℂ S_rest u₀ := by
      have hr_sub : Metric.ball u₀ r ⊆ Metric.ball u₀ 1 :=
        Metric.ball_subset_ball (hr_le.trans hδ_le)
      have h_eq : ∀ w ∈ Metric.ball u₀ r, S_rest w =
          (∑ n ∈ s.erase 0, term w n) +
            ∑' n : ℤ, if n ∈ s then 0 else term w n := fun w hw ↦ by
        have hsum_tail : Summable fun n : ℤ ↦ if n ∈ s then 0 else term w n :=
          (hu.of_nonneg_of_le (fun n ↦ by by_cases h : n ∈ s <;> simp [h]) fun n ↦ by
            by_cases h : n ∈ s
            · simp only [h, ↓reduceIte, norm_zero]
              exact le_trans (by split_ifs <;> positivity) (hbu w (hr_sub hw) n)
            · have hn_icc : n ∉ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) :=
                fun h1 ↦ h (Finset.mem_insert_of_mem h1)
              have hb := hbu w (hr_sub hw) n
              rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hn_icc] at hb
              simpa only [h, ↓reduceIte] using hb).of_norm
        have hsum_fin : Summable fun n : ℤ ↦ if n ∈ s.erase 0 then term w n else 0 :=
          summable_of_ne_finset_zero (s := s.erase 0) fun n hn ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h hn
        have hs1 : (∑' n : ℤ, if n ∈ s.erase 0 then term w n else 0) =
            ∑ n ∈ s.erase 0, term w n := by
          rw [tsum_eq_sum fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
          exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
        rw [← hs1, ← hsum_fin.tsum_add hsum_tail]
        refine tsum_congr fun n ↦ ?_
        by_cases hn0 : n = 0
        · subst hn0; simp [s]
        · have heq : n ∈ s.erase 0 ↔ n ∈ s := Finset.mem_erase.trans (and_iff_right hn0)
          by_cases hns : n ∈ s
          · simp [hn0, hns, heq.mpr hns]
          · simp [hn0, hns, mt heq.mp hns]
      have hfin_diff : DifferentiableAt ℂ (fun w ↦ ∑ n ∈ s.erase 0, term w n) u₀ :=
        DifferentiableAt.fun_sum fun n hn ↦ hterm_diff_at_u0 n (Finset.ne_of_mem_erase hn)
      have htail_diff : DifferentiableOn ℂ
          (fun w ↦ ∑' n : ℤ, if n ∈ s then 0 else term w n) (Metric.ball u₀ r) :=
        Complex.differentiableOn_tsum_of_summable_norm hu (fun n ↦ by
          by_cases h : n ∈ s
          · simp only [h, ↓reduceIte]; exact differentiableOn_const 0
          · simp only [h, ↓reduceIte]
            intro w hw
            have hn0 : n ≠ 0 := fun h0 ↦ h (h0 ▸ Finset.mem_insert_self 0 _)
            have hdn : 1 + x₀ * (xCoord w)⁻¹ * q ^ n ≠ 0 := by
              by_cases hw0 : w = u₀
              · subst hw0; exact hrest_ne n hn0
              · exact hnot_pole w (hδ_lat w (Metric.ball_subset_ball hr_le hw) hw0) n
            exact (((((hxCoord_diff w).const_mul x₁).zpow (m := -n) (Or.inl
              (mul_ne_zero hx₁ (xCoord_ne_zero w)))).mul_const _).div
              ((differentiableAt_const 1).add ((((hxCoord_diff w).inv
                (xCoord_ne_zero w)).const_mul x₀).mul_const _)) hdn).differentiableWithinAt)
          Metric.isOpen_ball (fun n w hw ↦ by
            by_cases h : n ∈ s
            · simp only [h, ↓reduceIte, norm_zero]
              exact le_trans (by split_ifs <;> positivity) (hbu w (hr_sub hw) n)
            · have hn_icc : n ∉ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) :=
                fun h1 ↦ h (Finset.mem_insert_of_mem h1)
              have hb := hbu w (hr_sub hw) n
              rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hn_icc] at hb
              simpa only [h, ↓reduceIte] using hb)
      exact (hfin_diff.add
        (htail_diff.differentiableAt (Metric.ball_mem_nhds u₀ hr_pos))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hr_pos) h_eq)
    have hP_rest_diff : DifferentiableAt ℂ
        (fun w ↦ QCalculus.qThetaSeries q (xCoord w / x₀) * S_rest w) u₀ := by
      have hθd : DifferentiableAt ℂ (fun w ↦ QCalculus.qThetaSeries q (xCoord w / x₀)) u₀ := by
        simpa only [div_eq_mul_inv, mul_comm (xCoord _)] using
          hθ_comp_diff x₀⁻¹ (inv_ne_zero hx₀) u₀
      exact hθd.mul hS_rest_diff
    let A0 : ℂ → ℂ := fun w ↦ cexp (2 * π * I * (w - u₀)) *
      QCalculus.qThetaSeries q (-cexp (2 * π * I * (w - u₀)))
    let B0 : ℂ → ℂ := fun w ↦ 1 - cexp (2 * π * I * (w - u₀))
    let H0 : ℂ → ℂ := fun w ↦ if w = u₀ then TauCeti.qPochhammerInf q q ^ 3
      else -QCalculus.qThetaSeries q (xCoord w / x₀) / (1 + x₀ * (xCoord w)⁻¹)
    have hA0_an : AnalyticAt ℂ A0 u₀ := by
      have hdiff : Differentiable ℂ A0 := by
        intro w
        refine ((((hasDerivAt_id w).sub_const u₀).const_mul (2 * π * I)).cexp.differentiableAt).mul
          ?_
        have hne : -cexp (2 * π * I * (w - u₀)) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
        exact ((QCalculus.differentiableOn_qThetaSeries hq).differentiableAt
          (isOpen_compl_singleton.mem_nhds hne)).comp w
          ((((hasDerivAt_id w).sub_const u₀).const_mul (2 * π * I)).cexp.neg.differentiableAt)
      exact hdiff.analyticAt u₀
    have hB0_an : AnalyticAt ℂ B0 u₀ :=
      ((differentiable_const 1).sub
        (((differentiable_id.sub_const u₀).const_mul (2 * π * I)).cexp)).analyticAt u₀
    have hdB0 : HasDerivAt B0 (-(2 * π * I)) u₀ := by
      have h1 : HasDerivAt (fun w : ℂ ↦ cexp (2 * π * I * (w - u₀))) (2 * π * I) u₀ := by
        have := ((hasDerivAt_id u₀).sub_const u₀).const_mul (2 * π * I) |>.cexp
        simpa [sub_self] using this
      have hsub := (hasDerivAt_const u₀ (1 : ℂ)).sub h1
      rw [zero_sub] at hsub
      exact hsub
    have hdA0 : HasDerivAt A0 (TauCeti.qPochhammerInf q q ^ 3 * -(2 * π * I)) u₀ := by
      have h1 : HasDerivAt (fun w : ℂ ↦ cexp (2 * π * I * (w - u₀))) (2 * π * I) u₀ := by
        simpa [sub_self] using (((hasDerivAt_id u₀).sub_const u₀).const_mul (2 * π * I)).cexp
      have h2 : HasDerivAt (fun w ↦ QCalculus.qThetaSeries q (-cexp (2 * π * I * (w - u₀))))
          (-(2 * π * I) * TauCeti.qPochhammerInf q q ^ 3) u₀ := by
        have harg : HasDerivAt (fun w ↦ -cexp (2 * π * I * (w - u₀))) (-(2 * π * I)) u₀ := by
          have hneg := ((((hasDerivAt_id u₀).sub_const u₀).const_mul (2 * π * I)).cexp).neg
          have hneg' : HasDerivAt (-fun x : ℂ ↦ cexp (2 * π * I * (x - u₀)))
              (-(2 * π * I)) u₀ := by simpa using hneg
          exact hneg'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        have hc := (QCalculus.hasDerivAt_qThetaSeries_neg_one hq).comp_of_eq u₀ harg
          (by simp [sub_self])
        rwa [mul_comm (TauCeti.qPochhammerInf q q ^ 3)] at hc
      have hm := h1.mul h2
      simp only [sub_self, mul_zero, Complex.exp_zero, QCalculus.qThetaSeries_neg_one hq,
        one_mul, zero_add] at hm
      rwa [mul_comm (-(2 * π * I))] at hm
    have hH0_diff : DifferentiableAt ℂ H0 u₀ := by
      refine TauCeti.differentiableAt_of_eventuallyEq_div hA0_an hB0_an
        (by simp [A0, sub_self, QCalculus.qThetaSeries_neg_one hq])
        (by simp [B0, sub_self]) hdA0 hdB0
        (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero])) (by simp [H0]) ?_
      filter_upwards [hlat_nhds, self_mem_nhdsWithin] with w hwl hwu
      have hdiv_eq : xCoord w / x₀ = -cexp (2 * π * I * (w - u₀)) := by
        rw [xCoord_def, hu₀_eq, xCoord_def, mul_sub, Complex.exp_sub]; ring
      have hb0_ne : B0 w ≠ 0 := fun hb0 ↦ hwl (by
        have hexp : cexp (2 * π * I * (w - u₀)) = 1 := by
          dsimp only [B0] at hb0; linear_combination -hb0
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
        have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have hwu_eq : w - u₀ = (k : ℂ) := by
          apply mul_left_cancel₀ h2pi; linear_combination hk
        rw [hwu_eq]
        simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 k)
      dsimp only [B0] at hb0_ne
      have hwu' : w ≠ u₀ := hwu
      dsimp only [H0, A0, B0]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwu', hdiv_eq]
      have hinv_eq : x₀ * (xCoord w)⁻¹ = -(cexp (2 * π * I * (w - u₀)))⁻¹ := by
        have h1 : (xCoord w / x₀)⁻¹ = (-cexp (2 * π * I * (w - u₀)))⁻¹ := congrArg Inv.inv hdiv_eq
        simpa [div_eq_mul_inv, inv_mul_eq_div, inv_neg] using h1
      have hden_eq : 1 + -(cexp (2 * π * I * (w - u₀)))⁻¹ =
          -(1 - cexp (2 * π * I * (w - u₀))) * (cexp (2 * π * I * (w - u₀)))⁻¹ := by
        field_simp [Complex.exp_ne_zero]; ring
      rw [hinv_eq, hden_eq]; field_simp [Complex.exp_ne_zero, hb0_ne]
    have hG_eq_all : ∀ᶠ w in 𝓝 u₀, G w = F₀ w + H0 w -
        QCalculus.qThetaSeries q (xCoord w / x₀) * S_rest w - Rhs w := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hδ_pos) fun w hw ↦ ?_
      by_cases hwu : w = u₀
      · have hx₀_q : xCoord u₀ / x₀ = -1 := by
          rw [hu₀_eq]; field_simp [xCoord_ne_zero u₀]
        have hθ_u0 : QCalculus.qThetaSeries q (xCoord u₀ / x₀) = 0 := by
          rw [hx₀_q, QCalculus.qThetaSeries_neg_one hq]
        have hF_u0 : F₀ u₀ = 0 := by simp [F₀, hθ_u0]
        have hR_u0 : Rhs u₀ = TauCeti.qPochhammerInf q q ^ 3 := by
          dsimp only [Rhs]
          rw [hu₀_eq,
            show -(x₁ * xCoord u₀ / -xCoord u₀) = x₁ by field_simp [xCoord_ne_zero u₀],
            show -xCoord u₀ = x₀ from hu₀_eq.symm]
          field_simp [hθx₀, hθx₁]
        rw [hwu, hG_u₀, hF_u0, hθ_u0, zero_mul, sub_zero, hR_u0]
        simp [H0]
      · have hwl : w - u₀ ∉ L.lattice := hδ_lat w hw hwu
        dsimp only [G]
        split_ifs
        have hS_split : S w = term w 0 + S_rest w := by
          dsimp only [S, S_rest]
          have hsum := hS_summable w hwl
          have h0 : Summable fun n : ℤ ↦ if n = 0 then term w n else 0 :=
            summable_of_ne_finset_zero (s := {0}) fun n hn ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hn)
          have hr : Summable fun n : ℤ ↦ if n = 0 then 0 else term w n :=
            (hsum.sub h0).congr fun n ↦ by by_cases h : n = 0 <;> simp [h]
          have heq : ∑' n : ℤ, term w n =
              (∑' n : ℤ, if n = 0 then term w n else 0) +
                ∑' n : ℤ, if n = 0 then 0 else term w n := by
            rw [← h0.tsum_add hr]
            exact tsum_congr fun n ↦ by by_cases h : n = 0 <;> simp [h]
          rw [heq, tsum_eq_single (0 : ℤ) (fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn)]
          simp only [↓reduceIte]
        have hterm0 : QCalculus.qThetaSeries q (xCoord w / x₀) * term w 0 = -H0 w := by
          dsimp only [term, H0]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwu]
          simp [div_eq_mul_inv]
        dsimp only [P]; rw [hS_split, mul_add, hterm0]; ring
    exact (((hF0_diff u₀).add hH0_diff).sub hP_rest_diff |>.sub
      (hRhs_diff u₀)).congr_of_eventuallyEq hG_eq_all
  have hm_shift : ∀ m' : ℤ, ∃ C : ℂ → ℂ, Differentiable ℂ C ∧
      ∀ v : ℂ, G (v + (m' : ℂ) * (τ : ℂ)) = C v * G v := fun m' ↦ by
    induction m' using Int.induction_on with
    | zero => exact ⟨fun _ ↦ 1, differentiable_const 1, fun v ↦ by simp⟩
    | succ a ih =>
      obtain ⟨C, hCd, hCe⟩ := ih
      refine ⟨fun v ↦ x₀ * x₁⁻¹ * xCoord (v + ((a : ℤ) : ℂ) * (τ : ℂ)) ^ (-2 : ℤ) * C v,
        fun v ↦ ((differentiableAt_const _).mul
          (((hxCoord_diff _).comp v ((differentiableAt_id).add_const _)).zpow (m := (-2 : ℤ))
            (Or.inl (xCoord_ne_zero _)))).mul (hCd v), fun v ↦ by
        rw [show v + (((a : ℤ) + 1 : ℤ) : ℂ) * (τ : ℂ) =
          (v + ((a : ℤ) : ℂ) * (τ : ℂ)) + (τ : ℂ) by push_cast; ring, hG_tau, hCe]; ring⟩
    | pred a ih =>
      obtain ⟨C, hCd, hCe⟩ := ih
      let c : ℂ → ℂ := fun v ↦ x₀⁻¹ * x₁ *
        xCoord (v + ((-(a : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ)) ^ (2 : ℕ) * C v
      refine ⟨c, ((differentiable_const _).mul
        ((hxCoord_diff.comp (differentiable_id.add (differentiable_const _))).pow 2)).mul hCd,
        fun v ↦ ?_⟩
      set w := v + ((-(a : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ)
      have hstep := hG_tau w
      rw [show w + (τ : ℂ) = v + (-(a : ℤ) : ℤ) * (τ : ℂ) by dsimp only [w]; push_cast; ring,
        hCe] at hstep
      have hinv : x₀⁻¹ * x₁ * xCoord w ^ (2 : ℕ) * (x₀ * x₁⁻¹ * xCoord w ^ (-2 : ℤ)) = 1 := by
        rw [zpow_neg]; field_simp [hx₀, hx₁, xCoord_ne_zero w]
      calc G w = (x₀⁻¹ * x₁ * xCoord w ^ (2 : ℕ) * (x₀ * x₁⁻¹ * xCoord w ^ (-2 : ℤ))) * G w := by
            rw [hinv, one_mul]
        _ = x₀⁻¹ * x₁ * xCoord w ^ (2 : ℕ) * (x₀ * x₁⁻¹ * xCoord w ^ (-2 : ℤ) * G w) := by ring
        _ = c v * G v := by rw [← hstep]; dsimp only [c, w]; ring
  have hG_diff : Differentiable ℂ G := fun z ↦ by
    by_cases hz : z - u₀ ∈ L.lattice
    · obtain ⟨m, k, hmk⟩ := PeriodPair.mem_lattice.mp hz
      simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmk
      obtain ⟨C, hCd, hCe⟩ := hm_shift m
      have hEq : ∀ w : ℂ, G w = C (w - (m : ℂ) * (τ : ℂ) - (k : ℂ)) *
          G (w - (m : ℂ) * (τ : ℂ) - (k : ℂ)) := fun w ↦ by
        have h1 := hG_one.int_mul k (w - (m : ℂ) * (τ : ℂ) - (k : ℂ) + (m : ℂ) * (τ : ℂ))
        rw [mul_one,
          show w - (m : ℂ) * (τ : ℂ) - (k : ℂ) + (m : ℂ) * (τ : ℂ) + (k : ℂ) = w by ring] at h1
        rw [← hCe, h1]
      have hzu₀ : z - (m : ℂ) * (τ : ℂ) - (k : ℂ) = u₀ := by linear_combination -hmk
      have hGu : DifferentiableAt ℂ G (z - (m : ℂ) * (τ : ℂ) - (k : ℂ)) := hzu₀ ▸ hG_diff_u₀
      have hdiff_prod : DifferentiableAt ℂ
          (fun w ↦ C (w - (m : ℂ) * (τ : ℂ) - (k : ℂ)) *
            G (w - (m : ℂ) * (τ : ℂ) - (k : ℂ))) z :=
        ((hCd _).comp z ((differentiableAt_id.sub_const _).sub_const _)).mul
          (hGu.comp z ((differentiableAt_id.sub_const _).sub_const _))
      exact hdiff_prod.congr_of_eventuallyEq (Eventually.of_forall hEq)
    · have hopen : IsOpen {w : ℂ | w - u₀ ∉ L.lattice} :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
      have hθd : DifferentiableAt ℂ (fun w ↦ QCalculus.qThetaSeries q (xCoord w / x₀)) z := by
        simpa only [div_eq_mul_inv, mul_comm (xCoord _)] using hθ_comp_diff x₀⁻¹ (inv_ne_zero hx₀) z
      refine (((hF0_diff z).sub (hθd.mul (hS_diff_off z hz))).sub
        (hRhs_diff z)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with w hw
      dsimp only [G, P]; split_ifs; rfl
  have hG_lat_zero : ∀ w : ℂ, w ∈ L.lattice ∨ w - u₀ ∈ L.lattice → G w = 0 := fun w hw ↦ by
    rcases hw with hw | hw <;> obtain ⟨m, k, hmk⟩ := PeriodPair.mem_lattice.mp hw <;>
      simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmk <;>
      obtain ⟨C, _, hCe⟩ := hm_shift m
    · have h1 := hG_one.int_mul k ((m : ℂ) * (τ : ℂ))
      rw [mul_one] at h1
      have h0 := hCe 0
      rw [zero_add, hG_zero, mul_zero] at h0
      rw [← hmk, h1, h0]
    · have h1 := hG_one.int_mul k (u₀ + (m : ℂ) * (τ : ℂ))
      rw [mul_one] at h1
      have h0 := hCe u₀
      rw [hG_u₀, mul_zero] at h0
      rw [show w = u₀ + (m : ℂ) * (τ : ℂ) + (k : ℂ) by linear_combination -hmk, h1, h0]
  have hθ_deriv_ne : ∀ w ∈ L.lattice, deriv (τ.jacobiOddTheta) w ≠ 0 := fun w hw ↦ by
    obtain ⟨m, k, hmk⟩ := PeriodPair.mem_lattice.mp hw
    simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmk
    let Cθ : ℂ → ℂ := fun v ↦ (-1 : ℂ) ^ (m + k) *
      cexp (-π * I * (m : ℂ) ^ 2 * (τ : ℂ) - 2 * π * I * (m : ℂ) * v)
    have hCθ_diff : Differentiable ℂ Cθ := fun v ↦ ((differentiableAt_const _).mul
      (((differentiableAt_const _).sub (differentiableAt_id.const_mul _)).cexp))
    have hEq : ∀ v : ℂ, τ.jacobiOddTheta (v + (m : ℂ) * (τ : ℂ) + (k : ℂ)) =
        Cθ v * τ.jacobiOddTheta v := fun v ↦ τ.jacobiOddTheta_add_int_mul_tau_add_int v m k
    have hd1 : HasDerivAt (fun v ↦ τ.jacobiOddTheta (v + (m : ℂ) * (τ : ℂ) + (k : ℂ)))
        (deriv (τ.jacobiOddTheta) w) 0 := by
      have hc := (τ.differentiable_jacobiOddTheta w).hasDerivAt.comp_of_eq (0 : ℂ)
        ((hasDerivAt_id 0).add_const ((m : ℂ) * (τ : ℂ) + (k : ℂ)))
        (by rw [id, zero_add, ← hmk, mul_one])
      rw [mul_one] at hc
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by dsimp; rw [add_assoc])
    have hd2 : HasDerivAt (fun v ↦ Cθ v * τ.jacobiOddTheta v)
        (Cθ 0 * deriv (τ.jacobiOddTheta) 0) 0 := by
      have hm := (hCθ_diff 0).hasDerivAt.mul (τ.differentiable_jacobiOddTheta 0).hasDerivAt
      simp only [τ.jacobiOddTheta_zero, mul_zero, zero_add] at hm
      exact hm
    rw [hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ hEq v))]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
      τ.deriv_jacobiOddTheta_zero_ne_zero
  let D : ℂ → ℂ := fun w ↦ τ.jacobiOddTheta w * τ.jacobiOddTheta (w - u₀)
  have hD_diff : Differentiable ℂ D := fun w ↦
    (τ.differentiable_jacobiOddTheta w).mul ((τ.differentiable_jacobiOddTheta (w - u₀)).comp w
      ((hasDerivAt_id w).sub_const u₀).differentiableAt)
  have hD_zero_iff : ∀ w : ℂ, D w = 0 ↔ w ∈ L.lattice ∨ w - u₀ ∈ L.lattice := fun w ↦ by
    simp only [D, L, mul_eq_zero, UpperHalfPlane.jacobiOddTheta_eq_zero_iff]
  have hD_deriv_ne : ∀ w : ℂ, D w = 0 → deriv D w ≠ 0 := fun w hw ↦ by
    have hd := (τ.differentiable_jacobiOddTheta w).hasDerivAt.mul
      ((τ.differentiable_jacobiOddTheta (w - u₀)).hasDerivAt.comp w
        ((hasDerivAt_id w).sub_const u₀))
    rw [show deriv D w = deriv (τ.jacobiOddTheta) w * τ.jacobiOddTheta (w - u₀) +
        τ.jacobiOddTheta w * (deriv (τ.jacobiOddTheta) (w - u₀) * 1) from hd.deriv]
    rcases (hD_zero_iff w).mp hw with h1 | h2
    · have h2 : w - u₀ ∉ L.lattice := fun hm ↦
        hu₀_notMem (by simpa using L.lattice.sub_mem h1 hm)
      rw [(τ.jacobiOddTheta_eq_zero_iff w).mpr h1, zero_mul, add_zero]
      exact mul_ne_zero (hθ_deriv_ne w h1) (mt (τ.jacobiOddTheta_eq_zero_iff _).mp h2)
    · have h1 : w ∉ L.lattice := fun hm ↦
        hu₀_notMem (by simpa using L.lattice.sub_mem hm h2)
      rw [(τ.jacobiOddTheta_eq_zero_iff (w - u₀)).mpr h2, mul_zero, zero_add, mul_one]
      exact mul_ne_zero (mt (τ.jacobiOddTheta_eq_zero_iff _).mp h1) (hθ_deriv_ne (w - u₀) h2)
  have hD_one : ∀ w : ℂ, D (w + 1) = D w := fun w ↦ by
    simp only [D, show w + 1 - u₀ = (w - u₀) + 1 by ring, UpperHalfPlane.jacobiOddTheta_add_one]
    ring
  let E_D : ℂ → ℂ := fun w ↦ cexp (-2 * π * I * (τ : ℂ) - 4 * π * I * w + 2 * π * I * u₀)
  let E_G : ℂ → ℂ := fun w ↦ x₀ * x₁⁻¹ * xCoord w ^ (-2 : ℤ)
  have hD_tau : ∀ w : ℂ, D (w + (τ : ℂ)) = E_D w * D w := fun w ↦ by
    simp only [D, show w + (τ : ℂ) - u₀ = (w - u₀) + (τ : ℂ) by ring,
      UpperHalfPlane.jacobiOddTheta_add_tau, E_D]
    have hexp : (-cexp (-π * I * (τ : ℂ) - 2 * π * I * w)) *
        (-cexp (-π * I * (τ : ℂ) - 2 * π * I * (w - u₀))) =
        cexp (-2 * π * I * (τ : ℂ) - 4 * π * I * w + 2 * π * I * u₀) := by
      rw [neg_mul_neg, ← Complex.exp_add]; congr 1; ring
    linear_combination τ.jacobiOddTheta w * τ.jacobiOddTheta (w - u₀) * hexp
  have hE_ratio : ∀ w : ℂ, E_G w = cexp (2 * π * I * ((τ : ℂ) - u₁)) * E_D w := fun w ↦ by
    dsimp only [E_G, E_D]
    rw [hu₀_eq, hu₁_eq, xCoord_def, xCoord_def, xCoord_def, inv_neg, neg_mul_neg,
      ← Complex.exp_neg, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  let Q : ℂ → ℂ := fun w ↦ if D w = 0 then deriv G w / deriv D w else G w / D w
  have hQ_one : Function.Periodic Q 1 := fun w ↦ by
    have hGd : deriv G (w + 1) = deriv G w := by
      have hd1 := (hG_diff (w + 1)).hasDerivAt.comp w ((hasDerivAt_id w).add_const 1)
      have hd2 := (hG_diff w).hasDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ hG_one v)
      simpa using hd1.unique hd2
    have hDd : deriv D (w + 1) = deriv D w := by
      have hd1 := (hD_diff (w + 1)).hasDerivAt.comp w ((hasDerivAt_id w).add_const 1)
      have hd2 := (hD_diff w).hasDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ hD_one v)
      simpa using hd1.unique hd2
    dsimp only [Q]; rw [hD_one w, hG_one w, hGd, hDd]
  have hQ_tau : ∀ w : ℂ, Q (w + (τ : ℂ)) = cexp (2 * π * I * ((τ : ℂ) - u₁)) * Q w := fun w ↦ by
    have hED_ne : E_D w ≠ 0 := Complex.exp_ne_zero _
    have hE_D_diff : Differentiable ℂ E_D := fun v ↦
      (((differentiableAt_const _).sub ((differentiableAt_id).const_mul _)).add_const _).cexp
    have hE_G_diff : Differentiable ℂ E_G := fun v ↦
      (differentiableAt_const _).mul
        ((hxCoord_diff v).zpow (m := (-2 : ℤ)) (Or.inl (xCoord_ne_zero v)))
    dsimp only [Q]
    by_cases hw : D w = 0
    · have hwτ : D (w + (τ : ℂ)) = 0 := by rw [hD_tau, hw, mul_zero]
      have hGw : G w = 0 := hG_lat_zero w ((hD_zero_iff w).mp hw)
      have hGd : deriv G (w + (τ : ℂ)) = E_G w * deriv G w := by
        have hd1 := (hG_diff (w + (τ : ℂ))).hasDerivAt.comp w
          ((hasDerivAt_id w).add_const (τ : ℂ))
        have hd2 := ((hE_G_diff w).hasDerivAt.mul (hG_diff w).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun v ↦ show G (v + (τ : ℂ)) = (E_G * G) v from hG_tau v)
        simpa [hGw] using hd1.unique hd2
      have hDd : deriv D (w + (τ : ℂ)) = E_D w * deriv D w := by
        have hd1 := (hD_diff (w + (τ : ℂ))).hasDerivAt.comp w
          ((hasDerivAt_id w).add_const (τ : ℂ))
        have hd2 := ((hE_D_diff w).hasDerivAt.mul (hD_diff w).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun v ↦ show D (v + (τ : ℂ)) = (E_D * D) v from hD_tau v)
        simpa [hw] using hd1.unique hd2
      simp only [hwτ, hw, ↓reduceIte, hGd, hDd, hE_ratio w]
      field_simp [hED_ne, hD_deriv_ne w hw]
    · have hwτ : D (w + (τ : ℂ)) ≠ 0 := by rw [hD_tau]; exact mul_ne_zero hED_ne hw
      simp only [hwτ, hw, ↓reduceIte]
      rw [hG_tau w, hD_tau w, show x₀ * x₁⁻¹ * xCoord w ^ (-2 : ℤ) = E_G w from rfl, hE_ratio w]
      field_simp [hED_ne, hw]
  have hQ_diff : Differentiable ℂ Q := fun z ↦ by
    by_cases hz : D z = 0
    · have hGz : G z = 0 := hG_lat_zero z ((hD_zero_iff z).mp hz)
      have hDb := hD_deriv_ne z hz
      have hEq : Q =ᶠ[𝓝[≠] z] fun w ↦ G w / D w := by
        have h1 : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := L.eventually_notMem_lattice z
        have h2 : ∀ᶠ w in 𝓝[≠] z, w - u₀ ∉ L.lattice := by
          have htend : Tendsto (fun w : ℂ ↦ w - u₀) (𝓝[≠] z) (𝓝[≠] (z - u₀)) :=
            tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.sub continuous_const).tendsto z).mono_left
              nhdsWithin_le_nhds, eventually_nhdsWithin_iff.mpr
              (Eventually.of_forall fun w hw hsub ↦ by
                apply hw
                rw [Set.mem_singleton_iff] at hsub ⊢
                exact sub_left_inj.mp hsub)⟩
          exact htend.eventually (L.eventually_notMem_lattice (z - u₀))
        filter_upwards [h1, h2] with w hw1 hw2
        have hDw : D w ≠ 0 := mt (hD_zero_iff w).mp (not_or.mpr ⟨hw1, hw2⟩)
        dsimp only [Q]; simp only [hDw, ↓reduceIte]
      refine TauCeti.differentiableAt_of_eventuallyEq_div (H := Q) (c := deriv G z / deriv D z)
        (hG_diff.analyticAt z) (hD_diff.analyticAt z) hGz hz ?_ (hD_diff z).hasDerivAt hDb
        (by dsimp only [Q]; simp only [hz, ↓reduceIte]) hEq
      rw [div_mul_cancel₀ _ hDb]; exact (hG_diff z).hasDerivAt
    · have hopen : IsOpen {w : ℂ | D w ≠ 0} := isOpen_ne.preimage hD_diff.continuous
      refine ((hG_diff z).div (hD_diff z) hz).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with w hw
      dsimp only [Q]; simp only [hw, ↓reduceIte]; rfl
  have hQ_eq_zero : ∀ w : ℂ, Q w = 0 := by
    let F_int : ℤ → ℂ → ℂ := fun k w ↦ Q w * cexp (-2 * π * I * (k : ℂ) * w)
    have hF_diff : ∀ k : ℤ, Differentiable ℂ (F_int k) := fun k w ↦
      (hQ_diff w).mul (((hasDerivAt_id w).const_mul (-2 * π * I * (k : ℂ))).cexp.differentiableAt)
    have hF_one : ∀ k : ℤ, ∀ w : ℂ, F_int k (w + 1) = F_int k w := fun k w ↦ by
      dsimp only [F_int]; rw [hQ_one w, mul_add, mul_one, Complex.exp_add,
        show -2 * π * I * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hF_tau : ∀ k : ℤ, ∀ w : ℂ, F_int k (w + (τ : ℂ)) =
        cexp (2 * π * I * ((1 - (k : ℂ)) * (τ : ℂ) - u₁)) * F_int k w := fun k w ↦ by
      dsimp only [F_int]; rw [hQ_tau w, mul_add, Complex.exp_add]
      have hexp : cexp (2 * π * I * ((τ : ℂ) - u₁)) * cexp (-2 * π * I * (k : ℂ) * (τ : ℂ)) =
          cexp (2 * π * I * ((1 - (k : ℂ)) * (τ : ℂ) - u₁)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (Q w * cexp (-2 * π * I * (k : ℂ) * w)) * hexp
    let I_fun : ℤ → ℝ → ℂ := fun k s ↦
      ∫ t in (0 : ℝ)..1, F_int k ((t : ℂ) + (s : ℂ) * (τ : ℂ))
    have hI_zero : ∀ k : ℤ, I_fun k 0 = 0 := fun k ↦ by
      have hI_deriv : ∀ s₀ : ℝ, HasDerivAt (I_fun k) 0 s₀ := fun s₀ ↦ by
        let G' : ℝ → ℝ → ℂ := fun s t ↦ (τ : ℂ) * deriv (F_int k) ((t : ℂ) + (s : ℂ) * (τ : ℂ))
        have hderiv_cont : Continuous (deriv (F_int k)) :=
          continuous_iff_continuousAt.mpr fun w ↦ ((hF_diff k).analyticAt w).deriv.continuousAt
        have hG'_cont : Continuous (fun p : ℝ × ℝ ↦ G' p.1 p.2) :=
          continuous_const.mul (hderiv_cont.comp
            ((Complex.continuous_ofReal.comp continuous_snd).add
              ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))
        have hcomp : IsCompact (Metric.closedBall s₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          (isCompact_closedBall s₀ 1).prod isCompact_Icc
        obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hG'_cont.continuousOn
        have h_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun (s : ℝ) (t : ℝ) ↦ F_int k ((t : ℂ) + (s : ℂ) * (τ : ℂ)))
          (F' := G') (x₀ := s₀) (s := Metric.closedBall s₀ 1) (μ := volume)
          (a := (0 : ℝ)) (b := 1) (bound := fun _ ↦ B) (Metric.closedBall_mem_nhds s₀ one_pos)
          (Eventually.of_forall fun s : ℝ ↦
            ((hF_diff k).continuous.comp
              (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable)
          (((hF_diff k).continuous.comp (Complex.continuous_ofReal.add
            continuous_const)).intervalIntegrable 0 1)
          ((hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t ht s hs ↦ by
            have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
              rw [Set.uIoc_of_le zero_le_one] at ht; exact Set.Ioc_subset_Icc_self ht
            exact hB (s, t) ⟨hs, ht'⟩)
          intervalIntegrable_const
          (Eventually.of_forall fun t _ s _ ↦ by
            have hlin : HasDerivAt (fun x : ℝ ↦ (t : ℂ) + (x : ℂ) * (τ : ℂ)) (τ : ℂ) s := by
              have h0 := (hasDerivAt_const s (t : ℂ)).add
                ((hasDerivAt_id s).ofReal_comp.mul_const (τ : ℂ))
              rw [Complex.ofReal_one, one_mul, zero_add] at h0
              exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
            have hc := ((hF_diff k ((t : ℂ) + (s : ℂ) * (τ : ℂ))).hasDerivAt).scomp s hlin
            rw [smul_eq_mul] at hc
            exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
        have hftc : ∫ t in (0 : ℝ)..1, G' s₀ t = 0 := by
          have hint0 : ∫ t in (0 : ℝ)..1, deriv (F_int k) ((t : ℂ) + (s₀ : ℂ) * (τ : ℂ)) =
              F_int k (((1 : ℝ) : ℂ) + (s₀ : ℂ) * (τ : ℂ)) -
                F_int k (((0 : ℝ) : ℂ) + (s₀ : ℂ) * (τ : ℂ)) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun t : ℝ ↦ F_int k ((t : ℂ) + (s₀ : ℂ) * (τ : ℂ))) (fun t _ ↦ ?_)
              ((hderiv_cont.comp (Complex.continuous_ofReal.add
                continuous_const)).intervalIntegrable 0 1)
            have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (s₀ : ℂ) * (τ : ℂ)) 1 t :=
              ((hasDerivAt_id t).ofReal_comp.add_const ((s₀ : ℂ) * (τ : ℂ))).congr_of_eventuallyEq
                (Eventually.of_forall fun _ ↦ rfl)
            have hc := ((hF_diff k ((t : ℂ) + (s₀ : ℂ) * (τ : ℂ))).hasDerivAt).scomp t hlin
            rw [one_smul] at hc
            exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          have h10 : F_int k (((1 : ℝ) : ℂ) + (s₀ : ℂ) * (τ : ℂ)) =
              F_int k (((0 : ℝ) : ℂ) + (s₀ : ℂ) * (τ : ℂ)) := by
            push_cast
            rw [show (1 : ℂ) + (s₀ : ℂ) * (τ : ℂ) = ((0 : ℂ) + (s₀ : ℂ) * (τ : ℂ)) + 1 by ring,
              hF_one]
          simp only [G', intervalIntegral.integral_const_mul, hint0, h10, sub_self, mul_zero]
        have hd := h_int.2; rwa [hftc] at hd
      have hconst : I_fun k 1 = I_fun k 0 :=
        is_const_of_deriv_eq_zero (fun s ↦ (hI_deriv s).differentiableAt)
          (fun s ↦ (hI_deriv s).deriv) 1 0
      have hmul : I_fun k 1 = cexp (2 * π * I * ((1 - (k : ℂ)) * (τ : ℂ) - u₁)) * I_fun k 0 := by
        dsimp only [I_fun]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        push_cast
        rw [show (t : ℂ) + (1 : ℂ) * (τ : ℂ) = ((t : ℂ) + (0 : ℂ) * (τ : ℂ)) + (τ : ℂ) by ring,
          hF_tau k]
      have hfac_ne : cexp (2 * π * I * ((1 - (k : ℂ)) * (τ : ℂ) - u₁)) - 1 ≠ 0 := by
        intro h0; apply hu₁_notMem
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0)
        have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have hu1_eq : u₁ = ((1 - k : ℤ) : ℂ) * (τ : ℂ) + ((-m : ℤ) : ℂ) := by
          apply mul_left_cancel₀ h2pi
          calc 2 * π * I * u₁
              = 2 * π * I * ((1 - (k : ℂ)) * (τ : ℂ)) -
                  2 * π * I * ((1 - (k : ℂ)) * (τ : ℂ) - u₁) := by ring
            _ = 2 * π * I * ((1 - (k : ℂ)) * (τ : ℂ)) - (m : ℂ) * (2 * π * I) := by rw [hm]
            _ = 2 * π * I * (((1 - k : ℤ) : ℂ) * (τ : ℂ) + ((-m : ℤ) : ℂ)) := by
                push_cast; ring
        exact hu1_eq ▸ UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (1 - k) (-m)
      exact mul_left_cancel₀ hfac_ne (by rw [mul_zero]; linear_combination hconst - hmul)
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have hQ_per : Function.Periodic (fun t : ℝ ↦ Q (t : ℂ)) 1 := fun t ↦ by
      simpa using hQ_one (t : ℂ)
    let Q_circle : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨hQ_per.lift,
        continuous_coinduced_dom.mpr (hQ_diff.continuous.comp Complex.continuous_ofReal)⟩
    have hQc_zero : Q_circle = 0 := by
      refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero Q_circle fun k ↦ ?_
      rw [fourierCoeff_eq_intervalIntegral Q_circle k 0]
      simp only [one_div, inv_one, one_smul, zero_add, ContinuousMap.coe_mk, Q_circle]
      have heq : (∫ t in (0 : ℝ)..1,
          @fourier (1 : ℝ) (-k) (t : AddCircle (1 : ℝ)) • hQ_per.lift (t : AddCircle (1 : ℝ))) =
          I_fun k 0 := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [smul_eq_mul, mul_comm, hQ_per.lift_coe, fourier_coe_apply]
        dsimp only [F_int]
        simp only [Complex.ofReal_one, div_one, Int.cast_neg]
        rw [show (t : ℂ) + ((0 : ℝ) : ℂ) * (τ : ℂ) = (t : ℂ) by simp]
        congr 2; ring
      rw [heq, hI_zero k]
    have hQ_real : ∀ t : ℝ, Q (t : ℂ) = 0 := fun t ↦ by
      simpa [Q_circle, hQ_per.lift_coe] using
        DFunLike.congr_fun hQc_zero (t : AddCircle (1 : ℝ))
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), Q w = 0 := by
      have ht : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
      exact ht.frequently
        (show ∃ᶠ n : ℕ in atTop, Q ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 from
          (Eventually.of_forall fun n : ℕ ↦ hQ_real (1 / ((n : ℝ) + 1))).frequently)
    exact fun w ↦ AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ ↦ hQ_diff.analyticAt z) (analyticOnNhd_const) isPreconnected_univ
      (Set.mem_univ 0) hfreq (Set.mem_univ w)
  have hG_z0 : G z₀ = 0 := by
    by_cases hzD : D z₀ = 0
    · exact hG_lat_zero z₀ ((hD_zero_iff z₀).mp hzD)
    · have h0 := hQ_eq_zero z₀
      simp only [Q, hzD, ↓reduceIte] at h0
      exact div_eq_zero_iff.mp h0 |>.resolve_right hzD
  dsimp only [G] at hG_z0
  split_ifs at hG_z0 with h
  · exact absurd h hzu₀_notMem
  have hP_z0 : P z₀ = QCalculus.qThetaSeries q (y / x₀) * QCalculus.qThetaSeries q (x₁ * y) *
      fMulti ![x₀ * y⁻¹, x₁ * y] q q := by
    have hθyx₁ : QCalculus.qThetaSeries q (y * x₁) ≠ 0 := by rwa [mul_comm]
    dsimp only [P]
    conv_rhs => rw [hz₀_eq, hf_eq_S z₀ hzu₀_notMem hzu₁_notMem, ← hz₀_eq]
    rw [← hz₀_eq]
    field_simp [hθx₁y, hθyx₁]
  have hF_z0 : F₀ z₀ = QCalculus.qThetaSeries q (y / x₀) * QCalculus.qThetaSeries q (x₁ * y) *
      fMulti ![x₀, x₁] q q := by dsimp only [F₀]; rw [← hz₀_eq]
  have hR_z0 : Rhs z₀ =
      (TauCeti.qPochhammerInf q q ^ 3 * QCalculus.qThetaSeries q (-y) *
          QCalculus.qThetaSeries q (-(x₁ * y / x₀))) /
        (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁) := by
    dsimp only [Rhs]; rw [← hz₀_eq]
  rw [hF_z0, hP_z0, hR_z0] at hG_z0
  have hdiff_eq : QCalculus.qThetaSeries q (y / x₀) * QCalculus.qThetaSeries q (x₁ * y) *
      (fMulti ![x₀, x₁] q q - fMulti ![x₀ * y⁻¹, x₁ * y] q q) =
      (TauCeti.qPochhammerInf q q ^ 3 * QCalculus.qThetaSeries q (-y) *
          QCalculus.qThetaSeries q (-(x₁ * y / x₀))) /
        (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁) := by
    linear_combination hG_z0
  have hmul := congrArg
    (· / (QCalculus.qThetaSeries q (y / x₀) * QCalculus.qThetaSeries q (x₁ * y))) hdiff_eq
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hθyx₀ hθx₁y)] at hmul
  rw [hmul]; ring

lemma qThetaSeries_ne_zero_iff_no_pole {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {x : ℂ} (hx : x ≠ 0) :
    QCalculus.qThetaSeries q x ≠ 0 ↔ ∀ k : ℤ, -x * q ^ k ≠ 1 := by
  rw [ne_eq, QCalculus.qThetaSeries_eq_zero_iff hq hq0 hx]
  constructor
  · intro hne k hk
    apply hne; refine ⟨-k, ?_⟩
    rw [zpow_neg]; field_simp [zpow_ne_zero k hq0]; linear_combination -hk
  · rintro h ⟨k, rfl⟩
    apply h (-k)
    rw [neg_neg, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]

private lemma differentiable_fMulti_one_a {x₀ x₁ q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    Differentiable ℂ fun a : ℂ ↦ fMulti ![x₀, x₁] a q := fun a₀ ↦ by
  obtain ⟨C, R, _, hR_ge, hbound⟩ :=
    exists_bound_qPochhammerInf_ratio hq hq0 hx₀ (‖a₀‖ + 1)
  have hu : Summable fun n : ℤ ↦
      C * ‖(QCalculus.qThetaSeries q x₁)⁻¹‖ *
        (R ^ n.natAbs * ‖x₁ ^ (-n) * q ^ (n * (n + 1) / 2)‖) :=
    (summable_norm_zpow_neg_mul_q_tri' hq hx₁ hR_ge).mul_left _
  have hdiffOn : DifferentiableOn ℂ (fun a : ℂ ↦ ∑' n : ℤ,
      (TauCeti.qPochhammerInf (-a * x₀ * q ^ n) q / TauCeti.qPochhammerInf (-x₀ * q ^ n) q) *
        (x₁ ^ (-n) * q ^ (n * (n + 1) / 2) / QCalculus.qThetaSeries q x₁))
      (Metric.ball a₀ 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n ↦ ?_) Metric.isOpen_ball
      (fun n a ha ↦ ?_)
    · intro a _
      have harg : DifferentiableAt ℂ (fun z : ℂ ↦ -z * x₀ * q ^ n) a := by simp [neg_mul]
      exact ((((TauCeti.differentiable_qPochhammerInf_left hq _).comp a
        harg).div_const _).mul_const _).differentiableWithinAt
    · have ha_le : ‖a‖ ≤ ‖a₀‖ + 1 := by
        have h1 : ‖a‖ - ‖a₀‖ ≤ ‖a - a₀‖ := norm_sub_norm_le a a₀
        have h2 : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
        linarith
      have hb := hbound a ha_le n
      rw [show a * -x₀ = -a * x₀ by ring] at hb
      rw [norm_mul, div_eq_mul_inv (x₁ ^ (-n) * _), norm_mul]
      calc ‖TauCeti.qPochhammerInf (-a * x₀ * q ^ n) q /
              TauCeti.qPochhammerInf (-x₀ * q ^ n) q‖ *
            (‖x₁ ^ (-n) * q ^ (n * (n + 1) / 2)‖ * ‖(QCalculus.qThetaSeries q x₁)⁻¹‖)
          ≤ C * R ^ n.natAbs *
            (‖x₁ ^ (-n) * q ^ (n * (n + 1) / 2)‖ * ‖(QCalculus.qThetaSeries q x₁)⁻¹‖) := by
            gcongr
        _ = _ := by ring
  simpa only [fMulti_fin_one_eq] using hdiffOn.differentiableAt (Metric.ball_mem_nhds a₀ one_pos)

private lemma differentiable_f1SubShiftSeries {q z : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ fun a : ℂ ↦
      ∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) * z ^ m := fun a₀ ↦ by
  obtain ⟨u, hu, hbu⟩ := exists_summable_bound_f1SubShiftTerm hq z (‖a₀‖ + 1)
  have hdiffOn : DifferentiableOn ℂ
      (fun a : ℂ ↦ ∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) * z ^ m)
      (Metric.ball a₀ 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun m a _ ↦ ?_) Metric.isOpen_ball
      (fun m a ha ↦ hbu a (by
        have h1 : ‖a‖ - ‖a₀‖ ≤ ‖a - a₀‖ := norm_sub_norm_le a a₀
        have h2 : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
        linarith) m)
    have hprod : DifferentiableAt ℂ (fun w : ℂ ↦ f1SubShiftCoeff w q m) a := by
      induction m with
      | zero => simp [differentiableAt_const]
      | succ k ih =>
        have hm := ih.mul
          ((differentiableAt_const (q ^ (2 * k + 1))).sub (differentiableAt_id.mul_const (q ^ k)))
        exact hm.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ f1SubShiftCoeff_succ w q k)
    exact ((hprod.div_const _).mul_const _).differentiableWithinAt
  exact hdiffOn.differentiableAt (Metric.ball_mem_nhds a₀ one_pos)

private lemma f1_sub_shift_rhs_qdiff {x₀ x₁ y a q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hθx₀ : QCalculus.qThetaSeries q x₀ ≠ 0) (hθx₁ : QCalculus.qThetaSeries q x₁ ≠ 0)
    (hθyx₀ : QCalculus.qThetaSeries q (y / x₀) ≠ 0) :
    let R := fun (x₀' a' : ℂ) ↦
      (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a' q *
          QCalculus.qThetaSeries q (-y) * QCalculus.qThetaSeries q (-(x₁ * y / x₀')) /
        (QCalculus.qThetaSeries q x₀' * QCalculus.qThetaSeries q x₁ *
          QCalculus.qThetaSeries q (y / x₀') * QCalculus.qThetaSeries q (x₁ * y))) *
        ∑' m : ℕ, (f1SubShiftCoeff a' q m / TauCeti.qPochhammer q q m) * (x₀' * x₁) ^ m
    (1 - a) * R x₀ (a * q) + a * R (x₀ * q) a - R x₀ a = 0 := by
  intro R
  let Θ : ℂ → ℂ := fun x₀' ↦ QCalculus.qThetaSeries q (-y) *
      QCalculus.qThetaSeries q (-(x₁ * y / x₀')) /
    (QCalculus.qThetaSeries q x₀' * QCalculus.qThetaSeries q x₁ *
      QCalculus.qThetaSeries q (y / x₀') * QCalculus.qThetaSeries q (x₁ * y))
  have hθx₀q_ne : QCalculus.qThetaSeries q (x₀ * q) ≠ 0 := by
    have h := QCalculus.qThetaSeries_mul_q hq hq0 hx₀
    intro h0; rw [h0, mul_zero] at h; exact hθx₀ h
  have hθyx₀q_ne : QCalculus.qThetaSeries q (y / (x₀ * q)) ≠ 0 := by
    have h := QCalculus.qThetaSeries_mul_q hq hq0 (div_ne_zero hy (mul_ne_zero hx₀ hq0))
    rw [show y / (x₀ * q) * q = y / x₀ by field_simp [hx₀, hq0]] at h
    intro h0; rw [h0] at h; exact mul_ne_zero (div_ne_zero hy (mul_ne_zero hx₀ hq0)) hθyx₀ h.symm
  have hΘ_shift : Θ (x₀ * q) = -x₀ * x₁ * Θ x₀ := by
    have h1 := QCalculus.qThetaSeries_mul_q hq hq0
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hx₁ hy) (mul_ne_zero hx₀ hq0)))
    rw [show -(x₁ * y / (x₀ * q)) * q = -(x₁ * y / x₀) by field_simp [hx₀, hq0]] at h1
    have h2 := QCalculus.qThetaSeries_mul_q hq hq0 hx₀
    have h3 := QCalculus.qThetaSeries_mul_q hq hq0 (div_ne_zero hy (mul_ne_zero hx₀ hq0))
    rw [show y / (x₀ * q) * q = y / x₀ by field_simp [hx₀, hq0]] at h3
    dsimp only [Θ]
    rw [h1, h3, show QCalculus.qThetaSeries q (x₀ * q) =
      x₀⁻¹ * QCalculus.qThetaSeries q x₀ by rw [h2]; field_simp [hx₀]]
    field_simp [hx₀, hq0, hy, hθx₀, hθx₁, hθyx₀, hθx₀q_ne, hθyx₀q_ne]
  have hpoch : (1 - a) * TauCeti.qPochhammerInf (a * q) q = TauCeti.qPochhammerInf a q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq a]
  let S_ser : ℂ → ℂ → ℂ := fun a' z ↦
    ∑' m : ℕ, (f1SubShiftCoeff a' q m / TauCeti.qPochhammer q q m) * z ^ m
  have hs1 := summable_f1SubShiftTerm hq (a * q) (x₀ * x₁)
  have hs2 := summable_f1SubShiftTerm hq a (x₀ * x₁)
  have hs3 := (summable_f1SubShiftTerm hq a (x₀ * q * x₁)).mul_left (a * x₀ * x₁)
  have hS_eq : S_ser (a * q) (x₀ * x₁) - S_ser a (x₀ * x₁) -
      a * x₀ * x₁ * S_ser a (x₀ * q * x₁) = 0 := by
    dsimp only [S_ser]
    rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [f1SubShiftCoeff_zero, TauCeti.qPochhammer_zero, div_one, pow_zero, one_mul]
    have hs1' : Summable fun b : ℕ ↦
        f1SubShiftCoeff (a * q) q (b + 1) / TauCeti.qPochhammer q q (b + 1) *
          (x₀ * x₁) ^ (b + 1) := hs1.comp_injective Nat.succ_injective
    have hs2' : Summable fun b : ℕ ↦
        f1SubShiftCoeff a q (b + 1) / TauCeti.qPochhammer q q (b + 1) * (x₀ * x₁) ^ (b + 1) :=
      hs2.comp_injective Nat.succ_injective
    rw [add_sub_add_left_eq_sub, ← hs1'.tsum_sub hs2', ← (hs1'.sub hs2').tsum_sub hs3]
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    have h1q : 1 - q * q ^ m ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt : ‖q * q ^ m‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg q)
          (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
      rw [h.symm, norm_one] at hlt; exact lt_irrefl _ hlt
    have hcancel : (a * q ^ m * (1 - q * q ^ m) * f1SubShiftCoeff a q m) /
        (TauCeti.qPochhammer q q m * (1 - q * q ^ m)) =
        a * q ^ m * f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m := by
      rw [mul_assoc (a * q ^ m), mul_comm (1 - q * q ^ m), ← mul_assoc,
        mul_div_mul_right _ _ h1q]
    rw [TauCeti.qPochhammer_succ q q m, pow_succ' (x₀ * x₁) m, ← sub_mul, div_sub_div_same,
      f1SubShiftCoeff_q_shift a q m,
      show 1 - q ^ (m + 1) = 1 - q * q ^ m by rw [pow_succ'], hcancel,
      show (x₀ * q * x₁) ^ m = q ^ m * (x₀ * x₁) ^ m by
        rw [show x₀ * q * x₁ = q * (x₀ * x₁) by ring, mul_pow]]
    ring
  have hR_eq : ∀ x₀' a', R x₀' a' =
      TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a' q * Θ x₀' *
        S_ser a' (x₀' * x₁) := fun x₀' a' ↦ by dsimp only [R, Θ, S_ser]; ring
  rw [hR_eq x₀ (a * q), hR_eq (x₀ * q) a, hR_eq x₀ a, hΘ_shift]
  linear_combination (TauCeti.qPochhammerInf q q ^ 2 * Θ x₀ * S_ser (a * q) (x₀ * x₁)) * hpoch +
    (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a q * Θ x₀) * hS_eq

/-- Cleared version of (2.11), valid for every `a : ℂ` (including `a = 0` and `a = q^{r+1}`). -/
theorem fMulti_one_sub_shift_cleared (x₀ x₁ y a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hθx₀ : QCalculus.qThetaSeries q x₀ ≠ 0) (hθx₁ : QCalculus.qThetaSeries q x₁ ≠ 0)
    (hθyx₀ : QCalculus.qThetaSeries q (y / x₀) ≠ 0)
    (hθx₁y : QCalculus.qThetaSeries q (x₁ * y) ≠ 0) :
    fMulti ![x₀, x₁] a q - fMulti ![x₀ * y⁻¹, x₁ * y] a q =
      (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a q *
          QCalculus.qThetaSeries q (-y) * QCalculus.qThetaSeries q (-(x₁ * y / x₀)) /
        (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁ *
          QCalculus.qThetaSeries q (y / x₀) * QCalculus.qThetaSeries q (x₁ * y))) *
        ∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) * (x₀ * x₁) ^ m := by
  let Lhs : ℂ → ℂ → ℂ := fun x₀' a' ↦ fMulti ![x₀', x₁] a' q - fMulti ![x₀' * y⁻¹, x₁ * y] a' q
  let Rhs : ℂ → ℂ → ℂ := fun x₀' a' ↦
    (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf a' q *
        QCalculus.qThetaSeries q (-y) * QCalculus.qThetaSeries q (-(x₁ * y / x₀')) /
      (QCalculus.qThetaSeries q x₀' * QCalculus.qThetaSeries q x₁ *
        QCalculus.qThetaSeries q (y / x₀') * QCalculus.qThetaSeries q (x₁ * y))) *
      ∑' m : ℕ, (f1SubShiftCoeff a' q m / TauCeti.qPochhammer q q m) * (x₀' * x₁) ^ m
  have hpow : ∀ r : ℕ, ∀ x₀' : ℂ, x₀' ≠ 0 →
      QCalculus.qThetaSeries q x₀' ≠ 0 → QCalculus.qThetaSeries q (y / x₀') ≠ 0 →
      Lhs x₀' (q ^ (r + 1)) = Rhs x₀' (q ^ (r + 1)) := by
    intro r
    induction r with
    | zero =>
      intro x₀' hx₀' hθx₀' hθyx₀'
      rw [zero_add, pow_one]
      have hbase := f1_sub_shift_base_q hq hq0 hx₀' hx₁ hy hθx₀' hθx₁ hθyx₀' hθx₁y
      have hsum : (∑' m : ℕ, (f1SubShiftCoeff q q m / TauCeti.qPochhammer q q m) * (x₀' * x₁) ^ m) =
          1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro m hm; rw [f1SubShiftCoeff_at_q q (Nat.pos_of_ne_zero hm), zero_div, zero_mul]
      dsimp only [Lhs, Rhs]; rw [hbase, hsum, mul_one]; ring
    | succ r ih =>
      intro x₀' hx₀' hθx₀' hθyx₀'
      have hx₀'_np : ∀ k : ℤ, -x₀' * q ^ k ≠ 1 :=
        (qThetaSeries_ne_zero_iff_no_pole hq hq0 hx₀').mp hθx₀'
      have hx₀'y_ne : x₀' * y⁻¹ ≠ 0 := mul_ne_zero hx₀' (inv_ne_zero hy)
      have hθx₀'y_ne : QCalculus.qThetaSeries q (x₀' * y⁻¹) ≠ 0 := by
        have hi := QCalculus.qThetaSeries_inv hq (div_ne_zero hy hx₀')
        rw [show (y / x₀')⁻¹ = x₀' * y⁻¹ by field_simp [hx₀', hy]] at hi
        intro h0; rw [h0, mul_zero] at hi; exact hθyx₀' hi
      have hx₀'y_np : ∀ k : ℤ, -(x₀' * y⁻¹) * q ^ k ≠ 1 :=
        (qThetaSeries_ne_zero_iff_no_pole hq hq0 hx₀'y_ne).mp hθx₀'y_ne
      have hL1 := fMulti_one_qdiff_4 x₀' x₁ (q ^ (r + 1)) hq hq0 hx₀'_np hx₁
      have hL2 := fMulti_one_qdiff_4 (x₀' * y⁻¹) (x₁ * y) (q ^ (r + 1)) hq hq0 hx₀'y_np
        (mul_ne_zero hx₁ hy)
      have hL_diff : (1 - q ^ (r + 1)) * Lhs x₀' (q ^ (r + 1 + 1)) +
          q ^ (r + 1) * Lhs (x₀' * q) (q ^ (r + 1)) - Lhs x₀' (q ^ (r + 1)) = 0 := by
        dsimp only [Lhs]
        rw [show q ^ (r + 1 + 1) = q ^ (r + 1) * q by rw [pow_succ],
          show x₀' * q * y⁻¹ = x₀' * y⁻¹ * q by ring]
        linear_combination hL1 - hL2
      have hR_diff := f1_sub_shift_rhs_qdiff (a := q ^ (r + 1)) hq hq0 hx₀' hx₁ hy
        hθx₀' hθx₁ hθyx₀'
      rw [show q ^ (r + 1) * q = q ^ (r + 1 + 1) by rw [← pow_succ]] at hR_diff
      have hx₀'q_ne : x₀' * q ≠ 0 := mul_ne_zero hx₀' hq0
      have hθx₀'q : QCalculus.qThetaSeries q (x₀' * q) ≠ 0 := by
        have h := QCalculus.qThetaSeries_mul_q hq hq0 hx₀'
        intro h0; rw [h0, mul_zero] at h; exact hθx₀' h
      have hθyx₀'q : QCalculus.qThetaSeries q (y / (x₀' * q)) ≠ 0 := by
        have h := QCalculus.qThetaSeries_mul_q hq hq0 (div_ne_zero hy hx₀'q_ne)
        rw [show y / (x₀' * q) * q = y / x₀' by field_simp [hx₀', hq0]] at h
        intro h0; rw [h0] at h; exact mul_ne_zero (div_ne_zero hy hx₀'q_ne) hθyx₀' h.symm
      have ih1 := ih x₀' hx₀' hθx₀' hθyx₀'
      have ih2 := ih (x₀' * q) hx₀'q_ne hθx₀'q hθyx₀'q
      have h1q : 1 - q ^ (r + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have hlt : ‖q ^ (r + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r)
        rw [h.symm, norm_one] at hlt; exact lt_irrefl _ hlt
      apply mul_left_cancel₀ h1q
      linear_combination hL_diff - hR_diff + ih1 - q ^ (r + 1) * ih2
  have hx₀_np : ∀ k : ℤ, -x₀ * q ^ k ≠ 1 := (qThetaSeries_ne_zero_iff_no_pole hq hq0 hx₀).mp hθx₀
  have hx₀y_ne : x₀ * y⁻¹ ≠ 0 := mul_ne_zero hx₀ (inv_ne_zero hy)
  have hθx₀y_ne : QCalculus.qThetaSeries q (x₀ * y⁻¹) ≠ 0 := by
    have hi := QCalculus.qThetaSeries_inv hq (div_ne_zero hy hx₀)
    rw [show (y / x₀)⁻¹ = x₀ * y⁻¹ by field_simp [hx₀, hy]] at hi
    intro h0; rw [h0, mul_zero] at hi; exact hθyx₀ hi
  have hx₀y_np : ∀ k : ℤ, -(x₀ * y⁻¹) * q ^ k ≠ 1 :=
    (qThetaSeries_ne_zero_iff_no_pole hq hq0 hx₀y_ne).mp hθx₀y_ne
  have hL_diff : Differentiable ℂ (Lhs x₀) :=
    (differentiable_fMulti_one_a hq hq0 hx₀_np hx₁).sub
      (differentiable_fMulti_one_a hq hq0 hx₀y_np (mul_ne_zero hx₁ hy))
  have hR_diff : Differentiable ℂ (Rhs x₀) := by
    dsimp only [Rhs]
    exact ((((differentiable_const _).mul (TauCeti.differentiable_qPochhammerInf_left hq)).mul_const
      _ |>.mul_const _).div_const _).mul (differentiable_f1SubShiftSeries hq)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), Lhs x₀ w = Rhs x₀ w := by
    have ht : Tendsto (fun r : ℕ ↦ q ^ (r + 1)) atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq |>.comp
        (tendsto_add_atTop_nat 1), Eventually.of_forall fun r ↦ pow_ne_zero (r + 1) hq0⟩
    exact ht.frequently
      (show ∃ᶠ r : ℕ in atTop, Lhs x₀ (q ^ (r + 1)) = Rhs x₀ (q ^ (r + 1)) from
        (Eventually.of_forall fun r ↦ hpow r x₀ hx₀ hθx₀ hθyx₀).frequently)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun z _ ↦ hL_diff.analyticAt z) (fun z _ ↦ hR_diff.analyticAt z) isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ a)

/-- Difference identity (2.11) for $f_1$:
$f_1(x_0, x_1; a) - f_1(x_0 y^{-1}, x_1 y; a) = \frac{(q)_\infty \theta_q(-a)}{(q/a)_\infty}
\frac{\theta_q(-y)\theta_q(-x_1 y / x_0)}{\theta_q(x_0)\theta_q(x_1)\theta_q(y/x_0)\theta_q(x_1 y)}
{}_1\phi_1(q/a; 0; q; a x_0 x_1)$. -/
theorem fMulti_one_sub_shift (x₀ x₁ y a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hqa : TauCeti.qPochhammerInf (q / a) q ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hy : y ≠ 0)
    (hθx₀ : QCalculus.qThetaSeries q x₀ ≠ 0) (hθx₁ : QCalculus.qThetaSeries q x₁ ≠ 0)
    (hθyx₀ : QCalculus.qThetaSeries q (y / x₀) ≠ 0)
    (hθx₁y : QCalculus.qThetaSeries q (x₁ * y) ≠ 0) :
    fMulti ![x₀, x₁] a q - fMulti ![x₀ * y⁻¹, x₁ * y] a q =
      (TauCeti.qPochhammerInf q q * QCalculus.qThetaSeries q (-a) /
          TauCeti.qPochhammerInf (q / a) q) *
        (QCalculus.qThetaSeries q (-y) * QCalculus.qThetaSeries q (-(x₁ * y / x₀)) /
          (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁ *
            QCalculus.qThetaSeries q (y / x₀) * QCalculus.qThetaSeries q (x₁ * y))) *
        QCalculus.basicHypergeom ![q / a] ![0] q (a * x₀ * x₁) := by
  rw [fMulti_one_sub_shift_cleared x₀ x₁ y a hq hq0 hx₀ hx₁ hy hθx₀ hθx₁ hθyx₀ hθx₁y]
  have hθa := QCalculus.qThetaSeries_eq_tripleProduct hq (neg_ne_zero.mpr ha)
  rw [neg_neg, show -q / -a = q / a by field_simp [ha]] at hθa
  have hser : QCalculus.basicHypergeom ![q / a] ![0] q (a * x₀ * x₁) =
      ∑' m : ℕ, (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) * (x₀ * x₁) ^ m := by
    rw [QCalculus.basicHypergeom_def]
    refine tsum_congr fun m ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one]
    rw [show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) by norm_num, zpow_one,
      ← f1SubShiftCoeff_eq_qPochhammer ha hq0 m, mul_pow, mul_pow]
    ring
  rw [hser, hθa]; field_simp [hqa]

/-- Symmetry identity (2.13): $f_1(x_0, x_1; a) = f_1(x_1, x_0; a)$. -/
theorem fMulti_one_symm (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0)
    (hθx₀ : QCalculus.qThetaSeries q x₀ ≠ 0) (hθx₁ : QCalculus.qThetaSeries q x₁ ≠ 0) :
    fMulti ![x₀, x₁] a q = fMulti ![x₁, x₀] a q := by
  have hy_inv : QCalculus.qThetaSeries q ((x₀ / x₁) / x₀) ≠ 0 := by
    rw [show (x₀ / x₁) / x₀ = x₁⁻¹ by field_simp [hx₀]]
    have h := QCalculus.qThetaSeries_inv hq hx₁
    intro h0; rw [h0, mul_zero] at h; exact hθx₁ h
  have h := fMulti_one_sub_shift_cleared x₀ x₁ (x₀ / x₁) a hq hq0 hx₀ hx₁ (div_ne_zero hx₀ hx₁)
    hθx₀ hθx₁ hy_inv (by simpa [mul_div_cancel₀ _ hx₁] using hθx₀)
  rw [show x₀ * (x₀ / x₁)⁻¹ = x₁ by field_simp [hx₀, hx₁],
    show x₁ * (x₀ / x₁) = x₀ by field_simp [hx₁],
    div_self hx₀, QCalculus.qThetaSeries_neg_one hq] at h
  simp only [mul_zero, zero_div, zero_mul] at h
  exact sub_eq_zero.mp h

end

end Papers.arxiv_2503_11955
