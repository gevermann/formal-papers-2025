module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part A", arXiv:2501.14236, https://arxiv.org/abs/2501.14236. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14236.AuxiliaryFunctions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definition of $t(s_1, s_2)$, Critical Curve $s'_2$, and Lemmas 2.1–2.4

This module constructs the piecewise-defined function $t(s_1, s_2)$ on $D$, introduces the regime
indicator `bellmanBoundaryDiff` ($\Gamma(s_1, s_2, t_0) - \Delta(s_1, s_2)$) and the critical curve
$s'_2(s_1) = H_q(\omega_p(s_1))$, establishes joint and slicewise continuity and monotonicity of
`bellmanBoundaryDiff`, and proves Lemmas 2.1, 2.2, 2.3, and 2.4 of `arXiv:2501.14236`.

## Main declarations

- `Papers.arxiv_2501_14236.bellmanGamma_one_lt_bellmanDelta`,
  `Papers.arxiv_2501_14236.strictMonoOn_bellmanGamma_t`: monotonicity of $\Gamma(s_1, s_2, \cdot)$
  on $[1, t_0(s_1, s_2)]$ and comparison at $t = 1$.
- `Papers.arxiv_2501_14236.bellmanBoundaryDiff`: the regime indicator
  $\Gamma(s_1, s_2, t_0(s_1, s_2)) - \Delta(s_1, s_2)$ (having the sign of $-t'_{s_1, s_2}(0)$).
- `Papers.arxiv_2501_14236.bellmanS2Prime`: the critical point $s'_2(s_1) = H_q(\omega_p(s_1))$.
- `Papers.arxiv_2501_14236.bellmanT`: the function $t(s_1, s_2)$ on $D$.
- `Papers.arxiv_2501_14236.lemma_2_1`: Lemma 2.1 ($\tau' = H_q(\omega_p(s_1))$ and
  $t(s_1, s'_2) = \omega_p(s_1)$).
- `Papers.arxiv_2501_14236.lemma_2_2`: Lemma 2.2 (evaluation of $F(\tau')$ and vanishing of the
  right-hand side of `\eqref{eq:2p10}` at $s_2 = s'_2$).
- `Papers.arxiv_2501_14236.lemma_2_3`: Lemma 2.3 (strict monotonicity of $A(s_2)$ on $(0, 1)$).
- `Papers.arxiv_2501_14236.lemma_2_4`: Lemma 2.4 (strict monotonicity of $F(\tau)$ on $(0, 1)$).

## Source correspondence

- `main.tex` (`arXiv:2501.14236`): Section 2,
  definition of $t(s_1, s_2)$ (lines 146–166), $s'_2 = H_q(\omega_p(s_1))$ (line 174),
  Lemma 2.1 (`\label{lem:2p1}`, lines 300–321), Lemma 2.2 (`\label{lem:2p2}`, lines 325–353),
  Lemma 2.3 (`\label{lem:2p3}`, lines 356–375), and Lemma 2.4 (`\label{lem:2p4}`, lines 385–404).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14236

open Set Filter Topology Real

/-- For `1 < q < p`, the mixed Bellman polynomial `y ↦ p * y^(q-1) - (p-1) * y^q` is strictly
decreasing on `[1, +∞)`. -/
theorem strictAntiOn_mixedBellmanPoly {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictAntiOn (fun y : ℝ ↦ p * y ^ (q - 1) - (p - 1) * y ^ q) (Ici 1) := by
  have hp : 1 < p := hq.trans hqp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) ?_ ?_
  · intro y hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    exact (((Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul p).sub
      ((Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul (p - 1))).continuousAt
        |>.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hd1 : HasDerivAt (fun x : ℝ ↦ p * x ^ (q - 1))
        (p * ((q - 1) * y ^ (q - 1 - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul p
    have hd2 : HasDerivAt (fun x : ℝ ↦ (p - 1) * x ^ q) ((p - 1) * (q * y ^ (q - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul (p - 1)
    have hd := hd1.sub hd2
    have hfun : ((fun x : ℝ ↦ p * x ^ (q - 1)) - fun x : ℝ ↦ (p - 1) * x ^ q) =
        fun x : ℝ ↦ p * x ^ (q - 1) - (p - 1) * x ^ q := by
      ext x
      rfl
    rw [hfun] at hd
    rw [hd.deriv]
    have hpow : y ^ (q - 1) = y ^ (q - 2) * y := by
      calc
        y ^ (q - 1) = y ^ ((q - 2) + 1) := by congr 1; ring
        _ = y ^ (q - 2) * y ^ (1 : ℝ) := Real.rpow_add hy0 _ _
        _ = y ^ (q - 2) * y := by rw [Real.rpow_one]
    have hsub2 : q - 1 - 1 = q - 2 := by ring
    rw [hsub2, hpow]
    have heq : p * ((q - 1) * y ^ (q - 2)) - (p - 1) * (q * (y ^ (q - 2) * y)) =
        -(y ^ (q - 2) * (q * (p - 1) * y - p * (q - 1))) := by ring
    rw [heq]
    refine neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hy0 _) ?_)
    have h1 : p * (q - 1) < q * (p - 1) := by nlinarith
    have h2 : q * (p - 1) < q * (p - 1) * y := lt_mul_of_one_lt_right (mul_pos hq0 hp1) hy
    linarith

/-- At `t = 1`, `bellmanGamma p q s₁ s₂ 1 < bellmanDelta p q s₁ s₂` for all
`(s₁, s₂) ∈ bellmanDomain p q`. -/
theorem bellmanGamma_one_lt_bellmanDelta {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanGamma p q s₁ s₂ 1 < bellmanDelta p q s₁ s₂ := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  have hdiv := bellmanDomain_s₁_div_s₂_mem_Ioo hq hqp hs
  have hΔ_pos : 0 < bellmanDelta p q s₁ s₂ := by
    rw [bellmanDelta_def]
    exact mul_pos (mul_pos hpq hs₁.1) (Real.melasAlpha_pos hq hs₂)
  set τ₁ := bellmanTau p q s₁ s₂ 1
  have hτ₁ : τ₁ ∈ Ioo 0 1 := bellmanTau_one_mem_Ioo hq hqp hs
  set y := Real.melasOmega q τ₁
  have hy : y ∈ Ioo 1 (q / (q - 1)) := Real.melasOmega_mem_Ioo hq hτ₁
  have hy0 : 0 < y := zero_lt_one.trans hy.1
  by_cases hy_ge : p / (p - 1) ≤ y
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hle : p * y ^ (q - 1) - (p - 1) * y ^ q ≤ 0 := by
      have hpow : y ^ q = y ^ (q - 1) * y := by
        calc
          y ^ q = y ^ ((q - 1) + 1) := by congr 1; ring
          _ = y ^ (q - 1) * y ^ (1 : ℝ) := Real.rpow_add hy0 _ _
          _ = y ^ (q - 1) * y := by rw [Real.rpow_one]
      rw [hpow]
      have h1 : p ≤ (p - 1) * y := (div_le_iff₀' hp1).mp hy_ge
      have h2 : p * y ^ (q - 1) - (p - 1) * (y ^ (q - 1) * y) =
          y ^ (q - 1) * (p - (p - 1) * y) := by ring
      rw [h2]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hy0.le _) (sub_nonpos.mpr h1)
    have hΓ_le : bellmanGamma p q s₁ s₂ 1 ≤ 0 := by
      rw [bellmanGamma_def]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq0.le hle)
        (bellman_den_pos hq hqp hs le_rfl).le
    exact hΓ_le.trans_lt hΔ_pos
  · push Not at hy_ge
    have hyHq : Real.melasFunc q y = τ₁ :=
      Real.melasFunc_melasOmega hq (Ioo_subset_Icc_self hτ₁)
    have hy_pow : y ^ q = y ^ (q - 1) * y := by
      calc
        y ^ q = y ^ ((q - 1) + 1) := by congr 1; ring
        _ = y ^ (q - 1) * y ^ (1 : ℝ) := Real.rpow_add hy0 _ _
        _ = y ^ (q - 1) * y := by rw [Real.rpow_one]
    have hdiff_H : p * y ^ (q - 1) - (p - 1) * y ^ q =
        τ₁ - (p - q) * y ^ (q - 1) * (y - 1) := by
      rw [← hyHq, Real.melasFunc_def, hy_pow]
      ring
    have hτ₁_lower : 1 - τ₁ < (q - 1) * y ^ (q - 1) * (y - 1) := by
      have hyq1 : 1 < y ^ (q - 1) := Real.one_lt_rpow hy.1 hq1
      rw [← hyHq, Real.melasFunc_def, hy_pow]
      nlinarith
    have hbound1 : p * y ^ (q - 1) - (p - 1) * y ^ q <
        ((p - 1) * τ₁ - (p - q)) / (q - 1) := by
      rw [hdiff_H]
      have hmul : (q - 1) * (τ₁ - (p - q) * y ^ (q - 1) * (y - 1)) <
          (p - 1) * τ₁ - (p - q) := by
        nlinarith
      exact (lt_div_iff₀' hq1).mpr hmul
    have hΓ_lt1 : bellmanGamma p q s₁ s₂ 1 <
        q * (((p - 1) * τ₁ - (p - q)) / (q - 1)) * (1 - s₁ / s₂) := by
      rw [bellmanGamma_def]
      simp only [Real.one_rpow]
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hbound1 hq0)
        (sub_pos.mpr hdiv.2)
    have hΓ_lt2 : q * (((p - 1) * τ₁ - (p - q)) / (q - 1)) * (1 - s₁ / s₂) <
        (q * (p - q) / (q - 1)) * ((1 - s₂) / s₂) * s₁ := by
      have hden_ne : 1 - s₁ / s₂ ≠ 0 := (sub_pos.mpr hdiv.2).ne'
      have hs₂_ne : s₂ ≠ 0 := hs₂.1.ne'
      have hs₂_sub_s₁ : s₂ - s₁ ≠ 0 := by
        have hlt := (div_lt_one hs₂.1).mp hdiv.2
        linarith
      have hid : q * (((p - 1) * τ₁ - (p - q)) / (q - 1)) * (1 - s₁ / s₂) =
          (q * (p - q) / (q - 1)) * ((1 - s₂) / s₂) * s₁ -
            (q * (p - q) / (p * (q - 1))) * (1 - s₁) := by
        dsimp only [τ₁]
        rw [bellmanTau_def]
        simp only [Real.one_rpow]
        field_simp [hp0.ne', hq1.ne', hden_ne, hs₂_ne, hs₂_sub_s₁]
        ring
      rw [hid]
      have hpos_sub : 0 < (q * (p - q) / (p * (q - 1))) * (1 - s₁) :=
        mul_pos (div_pos (mul_pos hq0 hpq) (mul_pos hp0 hq1)) (sub_pos.mpr hs₁.2)
      linarith
    set x := Real.melasOmega q s₂
    have hx : x ∈ Ioo 1 (q / (q - 1)) := Real.melasOmega_mem_Ioo hq hs₂
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hxHq : Real.melasFunc q x = s₂ :=
      Real.melasFunc_melasOmega hq (Ioo_subset_Icc_self hs₂)
    have hx_pow : x ^ q = x ^ (q - 1) * x := by
      calc
        x ^ q = x ^ ((q - 1) + 1) := by congr 1; ring
        _ = x ^ (q - 1) * x ^ (1 : ℝ) := Real.rpow_add hx0 _ _
        _ = x ^ (q - 1) * x := by rw [Real.rpow_one]
    have hx_den : 0 < q - (q - 1) * x := by
      have : (q - 1) * x < q := (lt_div_iff₀' hq1).mp hx.2
      linarith
    have hxq1 : 1 < x ^ (q - 1) := Real.one_lt_rpow hx.1 hq1
    have hα_gt : (q / (q - 1)) * ((1 - s₂) / s₂) < Real.melasAlpha q s₂ := by
      rw [Real.melasAlpha_def]
      change (q / (q - 1)) * ((1 - s₂) / s₂) < x ^ q / s₂ - 1
      rw [← hxHq, Real.melasFunc_def, hx_pow]
      have hx_rpow_ne : (x ^ (q - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      have hs₂_eq : q * x ^ (q - 1) - (q - 1) * (x ^ (q - 1) * x) =
          x ^ (q - 1) * (q - (q - 1) * x) := by ring
      rw [hs₂_eq]
      have hpos_den : 0 < (q - 1) * (x ^ (q - 1) * (q - (q - 1) * x)) :=
        mul_pos hq1 (mul_pos (Real.rpow_pos_of_pos hx0 _) hx_den)
      refine lt_of_mul_lt_mul_right ?_ hpos_den.le
      have hmul_lhs :
          q / (q - 1) * ((1 - x ^ (q - 1) * (q - (q - 1) * x)) /
            (x ^ (q - 1) * (q - (q - 1) * x))) *
          ((q - 1) * (x ^ (q - 1) * (q - (q - 1) * x))) =
          q * (1 - x ^ (q - 1) * (q - (q - 1) * x)) := by
        field_simp [hq1.ne', hx_rpow_ne, hx_den.ne']
      have hmul_rhs :
          (x ^ (q - 1) * x / (x ^ (q - 1) * (q - (q - 1) * x)) - 1) *
            ((q - 1) * (x ^ (q - 1) * (q - (q - 1) * x))) =
          (q - 1) * (x ^ (q - 1) * x - x ^ (q - 1) * (q - (q - 1) * x)) := by
        field_simp [hx_rpow_ne, hx_den.ne']
      rw [hmul_lhs, hmul_rhs]
      have hdiff_alg :
          (q - 1) * (x ^ (q - 1) * x - x ^ (q - 1) * (q - (q - 1) * x)) -
            q * (1 - x ^ (q - 1) * (q - (q - 1) * x)) =
          q * (x ^ (q - 1) - 1) := by ring
      linarith [mul_pos hq0 (sub_pos.mpr hxq1)]
    have hΓ_lt3 : (q * (p - q) / (q - 1)) * ((1 - s₂) / s₂) * s₁ < bellmanDelta p q s₁ s₂ := by
      rw [bellmanDelta_def]
      have hmul : (p - q) * s₁ * ((q / (q - 1)) * ((1 - s₂) / s₂)) <
          (p - q) * s₁ * Real.melasAlpha q s₂ :=
        mul_lt_mul_of_pos_left hα_gt (mul_pos hpq hs₁.1)
      have heq : (q * (p - q) / (q - 1)) * ((1 - s₂) / s₂) * s₁ =
          (p - q) * s₁ * ((q / (q - 1)) * ((1 - s₂) / s₂)) := by ring
      rwa [heq]
    exact hΓ_lt1.trans (hΓ_lt2.trans hΓ_lt3)

/-- Strict monotonicity of `t ↦ bellmanGamma p q s₁ s₂ t` on `[1, bellmanT0 p q s₁ s₂]`
whenever the endpoint value at `t₂` is nonnegative. -/
theorem bellmanGamma_lt_of_lt {p q s₁ s₂ t₁ t₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q)
    (ht₁ : t₁ ∈ Icc 1 (bellmanT0 p q s₁ s₂)) (ht₂ : t₂ ∈ Icc 1 (bellmanT0 p q s₁ s₂))
    (hlt : t₁ < t₂) (hΓ₂ : 0 ≤ bellmanGamma p q s₁ s₂ t₂) :
    bellmanGamma p q s₁ s₂ t₁ < bellmanGamma p q s₁ s₂ t₂ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hτ_mono := strictMonoOn_bellmanTau_t hq hqp hs
  have hτ₁_mem : bellmanTau p q s₁ s₂ t₁ ∈ Icc 0 1 := by
    refine ⟨(bellmanTau_one_mem_Ioo hq hqp hs).1.le.trans
      (hτ_mono.monotoneOn le_rfl ht₁.1 ht₁.1), ?_⟩
    rw [← bellmanTau_bellmanT0 hq hqp hs]
    exact hτ_mono.monotoneOn ht₁.1 (le_trans ht₁.1 ht₁.2) ht₁.2
  have hτ₂_mem : bellmanTau p q s₁ s₂ t₂ ∈ Icc 0 1 := by
    refine ⟨(bellmanTau_one_mem_Ioo hq hqp hs).1.le.trans
      (hτ_mono.monotoneOn le_rfl ht₂.1 ht₂.1), ?_⟩
    rw [← bellmanTau_bellmanT0 hq hqp hs]
    exact hτ_mono.monotoneOn ht₂.1 (le_trans ht₂.1 ht₂.2) ht₂.2
  have hτ_lt : bellmanTau p q s₁ s₂ t₁ < bellmanTau p q s₁ s₂ t₂ :=
    hτ_mono ht₁.1 ht₂.1 hlt
  have hw_lt : Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) <
      Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) :=
    Real.strictAntiOn_melasOmega hq hτ₁_mem hτ₂_mem hτ_lt
  have hw₂_ge : 1 ≤ Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) :=
    Real.one_le_melasOmega hq hτ₂_mem
  have hw₁_ge : 1 ≤ Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) :=
    Real.one_le_melasOmega hq hτ₁_mem
  have hψ_lt := strictAntiOn_mixedBellmanPoly hq hqp hw₂_ge hw₁_ge hw_lt
  have hden₁_pos : 0 < t₁ ^ (p - q) - s₁ / s₂ := bellman_den_pos hq hqp hs ht₁.1
  have hden₂_pos : 0 < t₂ ^ (p - q) - s₁ / s₂ := bellman_den_pos hq hqp hs ht₂.1
  have hden_lt : t₁ ^ (p - q) - s₁ / s₂ < t₂ ^ (p - q) - s₁ / s₂ := by
    have ht₁0 : 0 < t₁ := zero_lt_one.trans_le ht₁.1
    exact sub_lt_sub_right (Real.rpow_lt_rpow ht₁0.le hlt hpq) _
  have hqψ₂_nonneg : 0 ≤ q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ (q - 1) -
      (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ q) := by
    rw [bellmanGamma_def] at hΓ₂
    exact nonneg_of_mul_nonneg_left hΓ₂ hden₂_pos
  rw [bellmanGamma_def, bellmanGamma_def]
  have hqψ_lt : q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ (q - 1) -
      (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ q) <
      q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ (q - 1) -
      (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ q) :=
    mul_lt_mul_of_pos_left hψ_lt hq0
  calc
    q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ (q - 1) -
        (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ q) *
        (t₁ ^ (p - q) - s₁ / s₂)
      < q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ q) *
          (t₁ ^ (p - q) - s₁ / s₂) :=
        mul_lt_mul_of_pos_right hqψ_lt hden₁_pos
    _ ≤ q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) ^ q) *
          (t₂ ^ (p - q) - s₁ / s₂) :=
        mul_le_mul_of_nonneg_left hden_lt.le hqψ₂_nonneg

/-- Strict monotonicity of `bellmanGamma p q s₁ s₂` on the nonnegative subset of
`[1, bellmanT0 p q s₁ s₂]`. -/
theorem strictMonoOn_bellmanGamma_t {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    StrictMonoOn (bellmanGamma p q s₁ s₂)
      {t ∈ Icc 1 (bellmanT0 p q s₁ s₂) | 0 ≤ bellmanGamma p q s₁ s₂ t} :=
  fun _ ht₁ _ ht₂ hlt ↦ bellmanGamma_lt_of_lt hq hqp hs ht₁.1 ht₂.1 hlt ht₂.2

/-- Upward positivity propagation for `bellmanGamma p q s₁ s₂` on `[1, bellmanT0 p q s₁ s₂]`. -/
theorem bellmanGamma_pos_of_gt {p q s₁ s₂ t₁ t₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q)
    (ht₁ : t₁ ∈ Icc 1 (bellmanT0 p q s₁ s₂)) (ht₂ : t₂ ∈ Icc 1 (bellmanT0 p q s₁ s₂))
    (hlt : t₁ < t₂) (hΓ₁ : 0 < bellmanGamma p q s₁ s₂ t₁) :
    0 < bellmanGamma p q s₁ s₂ t₂ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hτ_mono := strictMonoOn_bellmanTau_t hq hqp hs
  have hτ₁_mem : bellmanTau p q s₁ s₂ t₁ ∈ Icc 0 1 := by
    refine ⟨(bellmanTau_one_mem_Ioo hq hqp hs).1.le.trans
      (hτ_mono.monotoneOn le_rfl ht₁.1 ht₁.1), ?_⟩
    rw [← bellmanTau_bellmanT0 hq hqp hs]
    exact hτ_mono.monotoneOn ht₁.1 (le_trans ht₁.1 ht₁.2) ht₁.2
  have hτ₂_mem : bellmanTau p q s₁ s₂ t₂ ∈ Icc 0 1 := by
    refine ⟨(bellmanTau_one_mem_Ioo hq hqp hs).1.le.trans
      (hτ_mono.monotoneOn le_rfl ht₂.1 ht₂.1), ?_⟩
    rw [← bellmanTau_bellmanT0 hq hqp hs]
    exact hτ_mono.monotoneOn ht₂.1 (le_trans ht₂.1 ht₂.2) ht₂.2
  have hw_lt : Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) <
      Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) :=
    Real.strictAntiOn_melasOmega hq hτ₁_mem hτ₂_mem (hτ_mono ht₁.1 ht₂.1 hlt)
  have hw₁_ge : 1 ≤ Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) :=
    Real.one_le_melasOmega hq hτ₁_mem
  have hw₂_ge : 1 ≤ Real.melasOmega q (bellmanTau p q s₁ s₂ t₂) :=
    Real.one_le_melasOmega hq hτ₂_mem
  have hden₁_pos : 0 < t₁ ^ (p - q) - s₁ / s₂ := bellman_den_pos hq hqp hs ht₁.1
  have hden₂_pos : 0 < t₂ ^ (p - q) - s₁ / s₂ := bellman_den_pos hq hqp hs ht₂.1
  rw [bellmanGamma_def] at hΓ₁ ⊢
  have hψ₁_pos : 0 < p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ (q - 1) -
      (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ q := by
    have hqψ₁ : 0 < q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ (q - 1) -
        (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t₁) ^ q) :=
      pos_of_mul_pos_left hΓ₁ hden₁_pos.le
    exact pos_of_mul_pos_right hqψ₁ hq0.le
  have hψ₂_pos := hψ₁_pos.trans (strictAntiOn_mixedBellmanPoly hq hqp hw₂_ge hw₁_ge hw_lt)
  exact mul_pos (mul_pos hq0 hψ₂_pos) hden₂_pos

/-- The regime indicator `Γ(s₁, s₂, t₀(s₁, s₂)) - Δ(s₁, s₂)`, which is nonnegative in the
interior regime and negative in the boundary regime. -/
noncomputable def bellmanBoundaryDiff (p q s₁ s₂ : ℝ) : ℝ :=
  bellmanGamma p q s₁ s₂ (bellmanT0 p q s₁ s₂) - bellmanDelta p q s₁ s₂

/-- Definitional expansion of `bellmanBoundaryDiff`. -/
theorem bellmanBoundaryDiff_def (p q s₁ s₂ : ℝ) :
    bellmanBoundaryDiff p q s₁ s₂ =
      bellmanGamma p q s₁ s₂ (bellmanT0 p q s₁ s₂) - bellmanDelta p q s₁ s₂ := by rfl

/-- Explicit formula for `bellmanBoundaryDiff` on `bellmanDomain p q`. -/
theorem bellmanBoundaryDiff_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanBoundaryDiff p q s₁ s₂ =
      q * (bellmanT0 p q s₁ s₂ ^ (p - q) - s₁ / s₂) -
        (p - q) * s₁ * (Real.melasOmega q s₂ ^ q / s₂ - 1) := by
  rw [bellmanBoundaryDiff_def, bellmanGamma_bellmanT0 hq hqp hs, bellmanDelta_def,
    Real.melasAlpha_def]

/-- Strict monotonicity of `s₂ ↦ bellmanBoundaryDiff p q s₁ s₂` on
`[s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem strictMonoOn_bellmanBoundaryDiff {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    StrictMonoOn (bellmanBoundaryDiff p q s₁) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have ht₀_mono : StrictMonoOn (bellmanT0 p q s₁) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) := by
    intro a ha b hb hlt
    have haD : (s₁, a) ∈ bellmanDomain p q :=
      (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, ha.1, ha.2⟩
    have hbD : (s₁, b) ∈ bellmanDomain p q :=
      (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hb.1, hb.2⟩
    have ha_pos : 0 < a := (Real.rpow_pos_of_pos hs₁.1 _).trans_le ha.1
    have hψ_lt : bellmanT0Psi p q (bellmanT0 p q s₁ a) <
        bellmanT0Psi p q (bellmanT0 p q s₁ b) := by
      rw [bellmanT0Psi_def, bellmanT0Psi_def,
        bellmanT0_spec hq hqp haD, bellmanT0_spec hq hqp hbD]
      have hdiv_lt : s₁ / b < s₁ / a := div_lt_div_of_pos_left hs₁.1 ha_pos hlt
      have hmul_lt : (p / (p - q)) * (s₁ / b) < (p / (p - q)) * (s₁ / a) :=
        mul_lt_mul_of_pos_left hdiv_lt (div_pos (zero_lt_one.trans (hq.trans hqp)) hpq)
      linarith
    by_contra! hle
    have := (strictMonoOn_bellmanT0Psi hq hqp).monotoneOn
      (bellmanT0_gt_one hq hqp hbD).le (bellmanT0_gt_one hq hqp haD).le hle
    linarith
  intro a ha b hb hlt
  have haD : (s₁, a) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, ha.1, ha.2⟩
  have hbD : (s₁, b) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hb.1, hb.2⟩
  have ha_pos : 0 < a := (Real.rpow_pos_of_pos hs₁.1 _).trans_le ha.1
  have hb_pos : 0 < b := ha_pos.trans hlt
  rw [bellmanBoundaryDiff_eq hq hqp haD, bellmanBoundaryDiff_eq hq hqp hbD,
    ← Real.melasAlpha_def, ← Real.melasAlpha_def]
  have ht₀_lt : bellmanT0 p q s₁ a < bellmanT0 p q s₁ b := ht₀_mono ha hb hlt
  have ht₀_pow_lt : bellmanT0 p q s₁ a ^ (p - q) < bellmanT0 p q s₁ b ^ (p - q) :=
    Real.rpow_lt_rpow (zero_lt_one.trans (bellmanT0_gt_one hq hqp haD)).le ht₀_lt hpq
  have hdiv_lt : s₁ / b < s₁ / a := div_lt_div_of_pos_left hs₁.1 ha_pos hlt
  have hα_lt : Real.melasAlpha q b < Real.melasAlpha q a :=
    Real.strictAntiOn_melasAlpha hq ⟨ha_pos, ha.2.le⟩ ⟨hb_pos, hb.2.le⟩ hlt
  have hΔ_lt : (p - q) * s₁ * Real.melasAlpha q b < (p - q) * s₁ * Real.melasAlpha q a :=
    mul_lt_mul_of_pos_left hα_lt (mul_pos hpq hs₁.1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  nlinarith

/-- Joint continuity of `(s₁, s₂) ↦ bellmanBoundaryDiff p q s₁ s₂` on `bellmanDomain p q`. -/
theorem continuousOn_bellmanBoundaryDiff_domain {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ContinuousOn (fun s : ℝ × ℝ ↦ bellmanBoundaryDiff p q s.1 s.2) (bellmanDomain p q) := by
  have heq : EqOn (fun s : ℝ × ℝ ↦ bellmanBoundaryDiff p q s.1 s.2)
      (fun s : ℝ × ℝ ↦ q * (bellmanT0 p q s.1 s.2 ^ (p - q) - s.1 / s.2) -
        (p - q) * s.1 * (Real.melasOmega q s.2 ^ q / s.2 - 1))
      (bellmanDomain p q) := fun _ hs ↦ bellmanBoundaryDiff_eq hq hqp hs
  refine ContinuousOn.congr ?_ heq
  have hcont_t₀ := continuousOn_bellmanT0 hq hqp
  have hcont_w : ContinuousOn (fun s : ℝ × ℝ ↦ Real.melasOmega q s.2) (bellmanDomain p q) :=
    (Real.continuousOn_melasOmega hq).comp continuousOn_snd
      fun _ hs ↦ Ioo_subset_Icc_self (bellmanDomain_s₂_mem_Ioo hq hqp hs)
  refine ContinuousOn.sub ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact hcont_t₀.rpow_const
        fun s hs ↦ Or.inl (zero_lt_one.trans (bellmanT0_gt_one hq hqp hs)).ne'
    · exact continuousOn_fst.div continuousOn_snd
        fun s hs ↦ (bellmanDomain_s₂_mem_Ioo hq hqp hs).1.ne'
  · refine (continuousOn_const.mul continuousOn_fst).mul (ContinuousOn.sub ?_ continuousOn_const)
    refine (hcont_w.rpow_const fun s hs ↦ ?_).div continuousOn_snd
      fun s hs ↦ (bellmanDomain_s₂_mem_Ioo hq hqp hs).1.ne'
    exact Or.inl (zero_lt_one.trans_le
      (Real.one_le_melasOmega hq (Ioo_subset_Icc_self (bellmanDomain_s₂_mem_Ioo hq hqp hs)))).ne'

/-- Slice continuity of `s₂ ↦ bellmanBoundaryDiff p q s₁ s₂` on
`[s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem continuousOn_bellmanBoundaryDiff {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    ContinuousOn (bellmanBoundaryDiff p q s₁) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) := by
  have hmaps : MapsTo (fun s₂ : ℝ ↦ (s₁, s₂)) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
      (bellmanDomain p q) := fun s₂ hs₂ ↦
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  exact (continuousOn_bellmanBoundaryDiff_domain hq hqp).comp
    (continuousOn_const.prodMk continuousOn_id) hmaps

/-- The critical turning point `s'₂(s₁) = H_q(ω_p(s₁))`. -/
noncomputable def bellmanS2Prime (p q s₁ : ℝ) : ℝ :=
  Real.melasFunc q (Real.melasOmega p s₁)

/-- Definitional expansion of `bellmanS2Prime`. -/
theorem bellmanS2Prime_def (p q s₁ : ℝ) :
    bellmanS2Prime p q s₁ = Real.melasFunc q (Real.melasOmega p s₁) := by rfl

/-- Exponent lower bound `s₁ ^ ((q - 1) / (p - 1)) < bellmanS2Prime p q s₁`. -/
theorem rpow_lt_bellmanS2Prime {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    s₁ ^ ((q - 1) / (p - 1)) < bellmanS2Prime p q s₁ := by
  rw [bellmanS2Prime_def]
  exact rpow_lt_melasFunc_melasOmega hq hqp hs₁

/-- The critical point `(s₁, bellmanS2Prime p q s₁)` lies in `bellmanDomain p q`. -/
theorem bellmanS2Prime_mem_bellmanDomain {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) :
    (s₁, bellmanS2Prime p q s₁) ∈ bellmanDomain p q := by
  have hp : 1 < p := hq.trans hqp
  have hw := Real.melasOmega_mem_Ioo hp hs₁
  have hdiv_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)]
    nlinarith
  have hs'₂_lt : bellmanS2Prime p q s₁ < 1 := by
    rw [bellmanS2Prime_def]
    exact ((bijOn_melasFunc_Ioo hq).mapsTo ⟨hw.1, hw.2.trans hdiv_lt⟩).2
  exact (mem_bellmanDomain_iff hq hqp).mpr
    ⟨hs₁.1, hs₁.2, (rpow_lt_bellmanS2Prime hq hqp hs₁).le, hs'₂_lt⟩

/-- Open unit-interval membership `bellmanS2Prime p q s₁ ∈ Ioo 0 1`. -/
theorem bellmanS2Prime_mem_Ioo {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    bellmanS2Prime p q s₁ ∈ Ioo 0 1 :=
  bellmanDomain_s₂_mem_Ioo hq hqp (bellmanS2Prime_mem_bellmanDomain hq hqp hs₁)

/-- The piecewise-defined constant `t(s₁, s₂)`: the unique solution in `[1, t₀(s₁, s₂)]` of
`Γ(s₁, s₂, t) = Δ(s₁, s₂)` when `0 ≤ bellmanBoundaryDiff p q s₁ s₂`, and `t₀(s₁, s₂)` otherwise. -/
noncomputable def bellmanT (p q s₁ s₂ : ℝ) : ℝ :=
  if 0 ≤ bellmanBoundaryDiff p q s₁ s₂ then
    Function.invFunOn (bellmanGamma p q s₁ s₂) (Icc 1 (bellmanT0 p q s₁ s₂))
      (bellmanDelta p q s₁ s₂)
  else
    bellmanT0 p q s₁ s₂

/-- Definitional expansion of `bellmanT`. -/
theorem bellmanT_def (p q s₁ s₂ : ℝ) :
    bellmanT p q s₁ s₂ =
      if 0 ≤ bellmanBoundaryDiff p q s₁ s₂ then
        Function.invFunOn (bellmanGamma p q s₁ s₂) (Icc 1 (bellmanT0 p q s₁ s₂))
          (bellmanDelta p q s₁ s₂)
      else
        bellmanT0 p q s₁ s₂ := by rfl

/-- Boundary-branch formula: `bellmanT p q s₁ s₂ = bellmanT0 p q s₁ s₂` whenever
`¬ 0 ≤ bellmanBoundaryDiff p q s₁ s₂`. -/
theorem bellmanT_eq_bellmanT0 {p q s₁ s₂ : ℝ} (hreg : ¬ 0 ≤ bellmanBoundaryDiff p q s₁ s₂) :
    bellmanT p q s₁ s₂ = bellmanT0 p q s₁ s₂ := by
  rw [bellmanT_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hreg h)]

/-- Existence of a solution `t ∈ [1, bellmanT0 p q s₁ s₂]` to `Γ = Δ` when
`0 ≤ bellmanBoundaryDiff p q s₁ s₂`. -/
theorem exists_bellmanT_interior {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂) :
    ∃ t ∈ Icc 1 (bellmanT0 p q s₁ s₂),
      bellmanGamma p q s₁ s₂ t = bellmanDelta p q s₁ s₂ := by
  have ht₀ := bellmanT0_gt_one hq hqp hs
  have hcont_τ : ContinuousOn (bellmanTau p q s₁ s₂) (Icc 1 (bellmanT0 p q s₁ s₂)) := fun t ht ↦
    (hasDerivAt_bellmanTau_t hq hqp hs ht.1).continuousAt.continuousWithinAt
  have hτ_maps : MapsTo (bellmanTau p q s₁ s₂) (Icc 1 (bellmanT0 p q s₁ s₂)) (Icc 0 1) := by
    intro t ht
    have hmono := strictMonoOn_bellmanTau_t hq hqp hs
    refine ⟨(bellmanTau_one_mem_Ioo hq hqp hs).1.le.trans
      (hmono.monotoneOn le_rfl ht.1 ht.1), ?_⟩
    rw [← bellmanTau_bellmanT0 hq hqp hs]
    exact hmono.monotoneOn ht.1 ht₀.le ht.2
  have hcont_w : ContinuousOn (fun t ↦ Real.melasOmega q (bellmanTau p q s₁ s₂ t))
      (Icc 1 (bellmanT0 p q s₁ s₂)) :=
    (Real.continuousOn_melasOmega hq).comp hcont_τ hτ_maps
  have hcont_Γ : ContinuousOn (bellmanGamma p q s₁ s₂) (Icc 1 (bellmanT0 p q s₁ s₂)) := by
    have hfn : bellmanGamma p q s₁ s₂ = fun t ↦
        q * (p * Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ t) ^ q) *
          (t ^ (p - q) - s₁ / s₂) := by
      ext t
      exact bellmanGamma_def p q s₁ s₂ t
    rw [hfn]
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.mul (ContinuousOn.rpow_const hcont_w
          fun t ht ↦ Or.inl (zero_lt_one.trans_le (Real.one_le_melasOmega hq (hτ_maps ht))).ne')
      · exact continuousOn_const.mul (ContinuousOn.rpow_const hcont_w
          fun t ht ↦ Or.inl (zero_lt_one.trans_le (Real.one_le_melasOmega hq (hτ_maps ht))).ne')
    · exact (ContinuousOn.rpow_const continuousOn_id
        fun t (ht : t ∈ Icc _ _) ↦ Or.inl (zero_lt_one.trans_le ht.1).ne').sub
        continuousOn_const
  have hlow : bellmanGamma p q s₁ s₂ 1 ≤ bellmanDelta p q s₁ s₂ :=
    (bellmanGamma_one_lt_bellmanDelta hq hqp hs).le
  have hhigh : bellmanDelta p q s₁ s₂ ≤ bellmanGamma p q s₁ s₂ (bellmanT0 p q s₁ s₂) := by
    rw [bellmanBoundaryDiff_def] at hreg
    exact sub_nonneg.mp hreg
  exact intermediate_value_Icc ht₀.le hcont_Γ ⟨hlow, hhigh⟩

/-- Defining properties of `bellmanT p q s₁ s₂` in the interior regime
`0 ≤ bellmanBoundaryDiff p q s₁ s₂`. -/
theorem bellmanT_eq_of_interior {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂) :
    bellmanT p q s₁ s₂ ∈ Icc 1 (bellmanT0 p q s₁ s₂) ∧
      bellmanGamma p q s₁ s₂ (bellmanT p q s₁ s₂) = bellmanDelta p q s₁ s₂ := by
  rw [bellmanT_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hreg)]
  have hex := exists_bellmanT_interior hq hqp hs hreg
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- Uniqueness of solutions `u ∈ [1, bellmanT0 p q s₁ s₂]` to `Γ = Δ`. -/
theorem bellmanT_unique_of_interior {p q s₁ s₂ u : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂)
    (hu : u ∈ Icc 1 (bellmanT0 p q s₁ s₂))
    (heq : bellmanGamma p q s₁ s₂ u = bellmanDelta p q s₁ s₂) :
    u = bellmanT p q s₁ s₂ := by
  obtain ⟨ht_mem, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hs hreg
  have hΔ_pos : 0 < bellmanDelta p q s₁ s₂ := by
    rw [bellmanDelta_def]
    exact mul_pos (mul_pos (sub_pos.mpr hqp) (bellmanDomain_s₁_mem_Ioo hq hqp hs).1)
      (Real.melasAlpha_pos hq (bellmanDomain_s₂_mem_Ioo hq hqp hs))
  exact (strictMonoOn_bellmanGamma_t hq hqp hs).injOn
    ⟨hu, heq ▸ hΔ_pos.le⟩ ⟨ht_mem, ht_eq ▸ hΔ_pos.le⟩ (heq.trans ht_eq.symm)

/-- On the threshold `bellmanBoundaryDiff p q s₁ s₂ = 0`,
`bellmanT p q s₁ s₂ = bellmanT0 p q s₁ s₂`. -/
theorem bellmanT_eq_bellmanT0_of_eq {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hzero : bellmanBoundaryDiff p q s₁ s₂ = 0) :
    bellmanT p q s₁ s₂ = bellmanT0 p q s₁ s₂ := by
  have ht₀_gt := bellmanT0_gt_one hq hqp hs
  rw [bellmanBoundaryDiff_def] at hzero
  exact (bellmanT_unique_of_interior hq hqp hs (by rw [bellmanBoundaryDiff_def, hzero])
    ⟨ht₀_gt.le, le_rfl⟩ (sub_eq_zero.mp hzero)).symm

/-- Strict lower bound `1 < bellmanT p q s₁ s₂` for all `(s₁, s₂) ∈ bellmanDomain p q`. -/
theorem bellmanT_gt_one {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    1 < bellmanT p q s₁ s₂ := by
  by_cases hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂
  · obtain ⟨ht_mem, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hs hreg
    refine lt_of_le_of_ne ht_mem.1 ?_
    rintro heq
    rw [← heq] at ht_eq
    linarith [bellmanGamma_one_lt_bellmanDelta hq hqp hs]
  · rw [bellmanT_eq_bellmanT0 hreg]
    exact bellmanT0_gt_one hq hqp hs

/-- Upper bound `bellmanT p q s₁ s₂ ≤ bellmanT0 p q s₁ s₂` for all
`(s₁, s₂) ∈ bellmanDomain p q`. -/
theorem bellmanT_le_bellmanT0 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanT p q s₁ s₂ ≤ bellmanT0 p q s₁ s₂ := by
  by_cases hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂
  · exact (bellmanT_eq_of_interior hq hqp hs hreg).1.2
  · rw [bellmanT_eq_bellmanT0 hreg]

/-- Strict upper bound `bellmanT p q s₁ s₂ < bellmanT0 p q s₁ s₂` in the strict interior regime
`0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem bellmanT_lt_bellmanT0 {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hreg : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    bellmanT p q s₁ s₂ < bellmanT0 p q s₁ s₂ := by
  refine lt_of_le_of_ne (bellmanT_le_bellmanT0 hq hqp hs) ?_
  rintro heq
  obtain ⟨_, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hs hreg.le
  rw [heq] at ht_eq
  rw [bellmanBoundaryDiff_def, ht_eq, sub_self] at hreg
  exact lt_irrefl 0 hreg

/-- Open unit-interval membership `bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂) ∈ Ioo 0 1` in the
strict interior regime `0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem bellmanTau_bellmanT_mem_Ioo {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hreg : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂) ∈ Ioo 0 1 := by
  have ht_gt : 1 < bellmanT p q s₁ s₂ := bellmanT_gt_one hq hqp hs
  have ht_lt : bellmanT p q s₁ s₂ < bellmanT0 p q s₁ s₂ := bellmanT_lt_bellmanT0 hq hqp hs hreg
  have hmono := strictMonoOn_bellmanTau_t hq hqp hs
  refine ⟨(bellmanTau_one_mem_Ioo hq hqp hs).1.trans (hmono le_rfl ht_gt.le ht_gt), ?_⟩
  rw [← bellmanTau_bellmanT0 hq hqp hs]
  exact hmono ht_gt.le (bellmanT0_gt_one hq hqp hs).le ht_lt

/-- At `s₂ = s'₂ = H_q(ω_p(s₁))`, we have `t(s₁, s'₂) = ω_p(s₁)`,
`τ(s₁, s'₂, t(s₁, s'₂)) = s'₂`, `ω_p(s₁) < t₀(s₁, s'₂)`, and `0 < bellmanBoundaryDiff p q s₁ s'₂`.
-/
theorem lemma_2_1 {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    let s'₂ := bellmanS2Prime p q s₁
    bellmanTau p q s₁ s'₂ (Real.melasOmega p s₁) = s'₂ ∧
      bellmanGamma p q s₁ s'₂ (Real.melasOmega p s₁) = bellmanDelta p q s₁ s'₂ ∧
      Real.melasOmega p s₁ < bellmanT0 p q s₁ s'₂ ∧
      0 < bellmanBoundaryDiff p q s₁ s'₂ ∧
      bellmanT p q s₁ s'₂ = Real.melasOmega p s₁ ∧
      bellmanTau p q s₁ s'₂ (bellmanT p q s₁ s'₂) = s'₂ := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  intro s'₂
  set lam := Real.melasOmega p s₁
  have hlam : lam ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hs₁
  have hlam0 : 0 < lam := zero_lt_one.trans hlam.1
  have hdiv_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hp) hq1]
    nlinarith
  have hlam_q : lam ∈ Ioo 1 (q / (q - 1)) := ⟨hlam.1, hlam.2.trans hdiv_lt⟩
  have hsD : (s₁, s'₂) ∈ bellmanDomain p q := bellmanS2Prime_mem_bellmanDomain hq hqp hs₁
  have hs'₂_mem : s'₂ ∈ Ioo 0 1 := bellmanS2Prime_mem_Ioo hq hqp hs₁
  have hs'₂_ne : s'₂ ≠ 0 := hs'₂_mem.1.ne'
  have hs₁_eq : s₁ = Real.melasFunc p lam :=
    (Real.melasFunc_melasOmega hp (Ioo_subset_Icc_self hs₁)).symm
  have hs'₂_eq : s'₂ = Real.melasFunc q lam := bellmanS2Prime_def p q s₁
  have hlam_p : lam ^ p = lam ^ (p - 1) * lam := by
    calc
      lam ^ p = lam ^ ((p - 1) + 1) := by congr 1; ring
      _ = lam ^ (p - 1) * lam ^ (1 : ℝ) := Real.rpow_add hlam0 _ _
      _ = lam ^ (p - 1) * lam := by rw [Real.rpow_one]
  have hlam_qpow : lam ^ q = lam ^ (q - 1) * lam := by
    calc
      lam ^ q = lam ^ ((q - 1) + 1) := by congr 1; ring
      _ = lam ^ (q - 1) * lam ^ (1 : ℝ) := Real.rpow_add hlam0 _ _
      _ = lam ^ (q - 1) * lam := by rw [Real.rpow_one]
  have hlam_pq : lam ^ (p - 1) = lam ^ (p - q) * lam ^ (q - 1) := by
    rw [← Real.rpow_add hlam0]
    congr 1
    ring
  have hlam_sub1 : lam - 1 ≠ 0 := (sub_pos.mpr hlam.1).ne'
  have hlam_q1_ne : (lam ^ (q - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
  have hlam_pq_ne : (lam ^ (p - q) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
  have hq_lin_ne : q - (q - 1) * lam ≠ 0 := by
    have : (q - 1) * lam < q := (lt_div_iff₀' hq1).mp hlam_q.2
    linarith
  have htau_eq : bellmanTau p q s₁ s'₂ lam = s'₂ := by
    have hs₁_fac : s₁ = lam ^ (p - q) * lam ^ (q - 1) * (p - (p - 1) * lam) := by
      rw [hs₁_eq, Real.melasFunc_def, hlam_p, hlam_pq]
      ring
    have hs'₂_fac : s'₂ = lam ^ (q - 1) * (q - (q - 1) * lam) := by
      rw [hs'₂_eq, Real.melasFunc_def, hlam_qpow]
      ring
    have hdiv_fac : s₁ / s'₂ = lam ^ (p - q) * (p - (p - 1) * lam) / (q - (q - 1) * lam) := by
      rw [hs₁_fac, hs'₂_fac]
      field_simp [hlam_q1_ne, hq_lin_ne]
    have hden_fac : lam ^ (p - q) - s₁ / s'₂ =
        lam ^ (p - q) * (p - q) * (lam - 1) / (q - (q - 1) * lam) := by
      rw [hdiv_fac, sub_div' hq_lin_ne]
      congr 1
      ring
    have hnum_fac : lam ^ p - s₁ = p * lam ^ (p - q) * lam ^ (q - 1) * (lam - 1) := by
      rw [hs₁_fac, hlam_p, hlam_pq]
      ring
    rw [bellmanTau_def, hnum_fac, hden_fac, hs'₂_fac]
    field_simp [hp0.ne', hpq.ne', hlam_sub1, hq_lin_ne, hlam_pq_ne]
  have hΓ_eq_Δ : bellmanGamma p q s₁ s'₂ lam = bellmanDelta p q s₁ s'₂ := by
    rw [bellmanGamma_def, htau_eq, bellmanDelta_def, Real.melasAlpha_def]
    have hw_eq : Real.melasOmega q s'₂ = lam := by
      rw [hs'₂_eq]
      exact Real.melasOmega_melasFunc hq ⟨hlam_q.1.le, hlam_q.2.le⟩
    rw [hw_eq, hs₁_eq, hs'₂_eq, Real.melasFunc_def, Real.melasFunc_def,
      hlam_p, hlam_qpow, hlam_pq]
    field_simp [hlam_q1_ne, hq_lin_ne]
    ring
  have hlam_lt_t₀ : lam < bellmanT0 p q s₁ s'₂ := by
    have hψ_lt : bellmanT0Psi p q lam < bellmanT0Psi p q (bellmanT0 p q s₁ s'₂) := by
      rw [bellmanT0Psi_def, bellmanT0Psi_def, bellmanT0_spec hq hqp hsD]
      have hden_pos : 0 < lam ^ (p - q) - s₁ / s'₂ := bellman_den_pos hq hqp hsD hlam.1.le
      have hden_s2_ne : lam ^ (p - q) * s'₂ - s₁ ≠ 0 := by
        intro h0
        apply hden_pos.ne'
        rw [sub_eq_zero, eq_comm, div_eq_iff hs'₂_ne]
        linarith
      have hsub_id : (p - q) * (lam ^ p - s₁) = p * s'₂ * (lam ^ (p - q) - s₁ / s'₂) := by
        have h1 : ((p - q) / p) * ((lam ^ p - s₁) / (lam ^ (p - q) - s₁ / s'₂)) = s'₂ := by
          rw [← bellmanTau_def]
          exact htau_eq
        calc
          (p - q) * (lam ^ p - s₁)
            = p * (lam ^ (p - q) - s₁ / s'₂) *
                (((p - q) / p) * ((lam ^ p - s₁) / (lam ^ (p - q) - s₁ / s'₂))) := by
              field_simp [hp0.ne', hden_pos.ne', hden_s2_ne]
          _ = p * (lam ^ (p - q) - s₁ / s'₂) * s'₂ := by rw [h1]
          _ = p * s'₂ * (lam ^ (p - q) - s₁ / s'₂) := by ring
      have hdiff_psi : (p - q) * ((lam ^ p - (p / (p - q)) * lam ^ (p - q)) -
          (s₁ - (p / (p - q)) * (s₁ / s'₂))) =
          p * (lam ^ (p - q) - s₁ / s'₂) * (s'₂ - 1) := by
        calc
          (p - q) * ((lam ^ p - (p / (p - q)) * lam ^ (p - q)) -
              (s₁ - (p / (p - q)) * (s₁ / s'₂)))
            = (p - q) * (lam ^ p - s₁) - p * (lam ^ (p - q) - s₁ / s'₂) := by
              field_simp [hpq.ne']
              ring
          _ = p * s'₂ * (lam ^ (p - q) - s₁ / s'₂) - p * (lam ^ (p - q) - s₁ / s'₂) := by
              rw [hsub_id]
          _ = p * (lam ^ (p - q) - s₁ / s'₂) * (s'₂ - 1) := by ring
      have hneg : p * (lam ^ (p - q) - s₁ / s'₂) * (s'₂ - 1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hp0 hden_pos) (sub_neg.mpr hs'₂_mem.2)
      have hmul_neg : (p - q) * ((lam ^ p - (p / (p - q)) * lam ^ (p - q)) -
          (s₁ - (p / (p - q)) * (s₁ / s'₂))) < 0 := hdiff_psi.trans_lt hneg
      have hsub_neg : (lam ^ p - (p / (p - q)) * lam ^ (p - q)) -
          (s₁ - (p / (p - q)) * (s₁ / s'₂)) < 0 := by
        nlinarith
      linarith
    by_contra! hle
    have := (strictMonoOn_bellmanT0Psi hq hqp).monotoneOn
      (bellmanT0_gt_one hq hqp hsD).le hlam.1.le hle
    linarith
  have hΓ_t₀_pos : 0 < bellmanGamma p q s₁ s'₂ (bellmanT0 p q s₁ s'₂) := by
    rw [bellmanGamma_bellmanT0 hq hqp hsD]
    exact mul_pos (zero_lt_one.trans hq)
      (bellman_den_pos hq hqp hsD (bellmanT0_gt_one hq hqp hsD).le)
  have hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s'₂ := by
    rw [bellmanBoundaryDiff_def, ← hΓ_eq_Δ, sub_pos]
    exact bellmanGamma_lt_of_lt hq hqp hsD ⟨hlam.1.le, hlam_lt_t₀.le⟩
      ⟨(bellmanT0_gt_one hq hqp hsD).le, le_rfl⟩ hlam_lt_t₀ hΓ_t₀_pos.le
  have ht_eq : bellmanT p q s₁ s'₂ = lam :=
    (bellmanT_unique_of_interior hq hqp hsD hreg_pos.le ⟨hlam.1.le, hlam_lt_t₀.le⟩ hΓ_eq_Δ).symm
  refine ⟨htau_eq, hΓ_eq_Δ, hlam_lt_t₀, hreg_pos, ht_eq, ?_⟩
  rw [ht_eq, htau_eq]

/-- At `s₂ = s'₂ = H_q(ω_p(s₁))`, `bellmanF p q τ' = (p - q) * bellmanA q s'₂` and the
right-hand side of the implicit derivative identity vanishes. -/
theorem lemma_2_2 {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    let s'₂ := bellmanS2Prime p q s₁
    let τ' := bellmanTau p q s₁ s'₂ (bellmanT p q s₁ s'₂)
    bellmanF p q τ' = (p - q) * bellmanA q s'₂ ∧
      (s₁ / s'₂ ^ 2) * bellmanF p q τ' -
        (p - q) * (s₁ / s'₂) *
          (Real.melasOmega q s'₂ / ((q - 1) * (Real.melasOmega q s'₂ - 1)) +
            Real.melasOmega q s'₂ ^ q / s'₂) = 0 := by
  have hp : 1 < p := hq.trans hqp
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  intro s'₂ τ'
  obtain ⟨_, _, _, _, _, hτ'_eq⟩ := lemma_2_1 hq hqp hs₁
  set lam := Real.melasOmega p s₁
  have hlam : lam ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hs₁
  have hlam0 : 0 < lam := zero_lt_one.trans hlam.1
  have hdiv_lt : p / (p - 1) < q / (q - 1) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hp) hq1]
    nlinarith
  have hlam_q : lam ∈ Ioo 1 (q / (q - 1)) := ⟨hlam.1, hlam.2.trans hdiv_lt⟩
  have hs'₂_mem : s'₂ ∈ Ioo 0 1 := bellmanS2Prime_mem_Ioo hq hqp hs₁
  have hs'₂_ne : s'₂ ≠ 0 := hs'₂_mem.1.ne'
  have hw_eq : Real.melasOmega q s'₂ = lam := by
    dsimp only [s'₂]
    rw [bellmanS2Prime_def]
    exact Real.melasOmega_melasFunc hq ⟨hlam_q.1.le, hlam_q.2.le⟩
  have hlam_sub1 : lam - 1 ≠ 0 := (sub_pos.mpr hlam.1).ne'
  have h1_sub_lam : 1 - lam ≠ 0 := (sub_neg.mpr hlam.1).ne
  have hlam_qpow : lam ^ q = lam ^ (q - 1) * lam := by
    calc
      lam ^ q = lam ^ ((q - 1) + 1) := by congr 1; ring
      _ = lam ^ (q - 1) * lam ^ (1 : ℝ) := Real.rpow_add hlam0 _ _
      _ = lam ^ (q - 1) * lam := by rw [Real.rpow_one]
  have hlam_rpow_ne : (lam ^ (q - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
  have hq_lin_ne : q - (q - 1) * lam ≠ 0 := by
    have : (q - 1) * lam < q := (lt_div_iff₀' hq1).mp hlam_q.2
    linarith
  have hF_eq : bellmanF p q τ' = (p - q) * bellmanA q s'₂ := by
    have hτ'_val : τ' = s'₂ := hτ'_eq
    rw [hτ'_val, bellmanF_def, bellmanA_def, hw_eq]
    have hs'₂_def : s'₂ = q * lam ^ (q - 1) - (q - 1) * lam ^ q := by
      dsimp only [s'₂]
      rw [bellmanS2Prime_def, Real.melasFunc_def]
    rw [hs'₂_def, hlam_qpow]
    field_simp [hq1.ne', hlam_sub1, h1_sub_lam, hlam_rpow_ne, hq_lin_ne]
    ring
  refine ⟨hF_eq, ?_⟩
  rw [hF_eq, bellmanA_def]
  field_simp [hs'₂_ne]
  ring

/-- Strict monotonicity of `bellmanA q` on `(0, 1)` for `1 < q`. -/
theorem lemma_2_3 {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (bellmanA q) (Ioo 0 1) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let A₁ : ℝ → ℝ := fun γ ↦ γ ^ q / ((q - 1) * (γ - 1))
  have hA₁_anti : StrictAntiOn A₁ (Ioo 1 (q / (q - 1))) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 1 (q / (q - 1))) ?_ ?_
    · intro γ hγ
      have hγ0 : 0 < γ := zero_lt_one.trans hγ.1
      have hden : (q - 1) * (γ - 1) ≠ 0 := (mul_pos hq1 (sub_pos.mpr hγ.1)).ne'
      exact ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hγ0.ne')).div
        (((hasDerivAt_id γ).sub (hasDerivAt_const γ 1)).const_mul (q - 1))
        hden).continuousAt.continuousWithinAt
    · intro γ hγ
      rw [interior_Ioo] at hγ
      have hγ0 : 0 < γ := zero_lt_one.trans hγ.1
      have hden : (q - 1) * (γ - 1) ≠ 0 := (mul_pos hq1 (sub_pos.mpr hγ.1)).ne'
      have hd : HasDerivAt A₁
          ((q * γ ^ (q - 1) * ((q - 1) * (γ - 1)) - γ ^ q * ((q - 1) * (1 - 0))) /
            ((q - 1) * (γ - 1)) ^ 2) γ :=
        (Real.hasDerivAt_rpow_const (p := q) (Or.inl hγ0.ne')).div
          (((hasDerivAt_id γ).sub (hasDerivAt_const γ 1)).const_mul (q - 1)) hden
      rw [hd.deriv]
      have hpow : γ ^ q = γ ^ (q - 1) * γ := by
        calc
          γ ^ q = γ ^ ((q - 1) + 1) := by congr 1; ring
          _ = γ ^ (q - 1) * γ ^ (1 : ℝ) := Real.rpow_add hγ0 _ _
          _ = γ ^ (q - 1) * γ := by rw [Real.rpow_one]
      have hnum_eq : q * γ ^ (q - 1) * ((q - 1) * (γ - 1)) - γ ^ q * ((q - 1) * (1 - 0)) =
          (q - 1) * γ ^ (q - 1) * ((q - 1) * γ - q) := by
        rw [hpow]
        ring
      rw [hnum_eq]
      have hlt : (q - 1) * γ < q := (lt_div_iff₀' hq1).mp hγ.2
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos hq1 (Real.rpow_pos_of_pos hγ0 _)) (sub_neg.mpr hlt))
        (sq_pos_of_ne_zero hden)
  intro s₁ hs₁ s₂ hs₂ hlt
  have hw₁ := Real.melasOmega_mem_Ioo hq hs₁
  have hw₂ := Real.melasOmega_mem_Ioo hq hs₂
  have hw_lt : Real.melasOmega q s₂ < Real.melasOmega q s₁ :=
    Real.strictAntiOn_melasOmega hq (Ioo_subset_Icc_self hs₁) (Ioo_subset_Icc_self hs₂) hlt
  have hA_eq : ∀ s ∈ Ioo 0 1, bellmanA q s = A₁ (Real.melasOmega q s) := by
    intro s hs
    have hw := Real.melasOmega_mem_Ioo hq hs
    set w := Real.melasOmega q s
    have hw0 : 0 < w := zero_lt_one.trans hw.1
    have hs_eq : s = Real.melasFunc q w :=
      (Real.melasFunc_melasOmega hq (Ioo_subset_Icc_self hs)).symm
    have hpow : w ^ q = w ^ (q - 1) * w := by
      calc
        w ^ q = w ^ ((q - 1) + 1) := by congr 1; ring
        _ = w ^ (q - 1) * w ^ (1 : ℝ) := Real.rpow_add hw0 _ _
        _ = w ^ (q - 1) * w := by rw [Real.rpow_one]
    rw [bellmanA_def]
    dsimp only [A₁]
    change s * (w / ((q - 1) * (w - 1)) + w ^ q / s) = w ^ q / ((q - 1) * (w - 1))
    rw [hs_eq, Real.melasFunc_def, hpow]
    have hrpow_ne : (w ^ (q - 1) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
    have hsub_ne : w - 1 ≠ 0 := (sub_pos.mpr hw.1).ne'
    have hq_lin_ne : q - (q - 1) * w ≠ 0 := by
      have : (q - 1) * w < q := (lt_div_iff₀' hq1).mp hw.2
      linarith
    field_simp [hq1.ne', hrpow_ne, hsub_ne, hq_lin_ne]
    ring
  rw [hA_eq s₁ hs₁, hA_eq s₂ hs₂]
  exact hA₁_anti hw₂ hw₁ hw_lt

/-- Strict monotonicity of `bellmanF p q` on `(0, 1)` for `1 < q < p`. -/
theorem lemma_2_4 {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    StrictMonoOn (bellmanF p q) (Ioo 0 1) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  let F₁ : ℝ → ℝ := fun γ ↦
    (Real.melasFunc q γ / (1 - γ)) * (p - (q * (p - 1) / (q - 1)) * γ) -
      q * (p * γ ^ (q - 1) - (p - 1) * γ ^ q)
  have hF₁_anti : StrictAntiOn F₁ (Ioo 1 (q / (q - 1))) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 1 (q / (q - 1))) ?_ ?_
    · intro γ hγ
      have hγ0 : 0 < γ := zero_lt_one.trans hγ.1
      have h1γ : 1 - γ ≠ 0 := (sub_neg.mpr hγ.1).ne
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.sub ?_ ?_
      · refine ContinuousAt.mul ?_ ?_
        · exact (Real.hasDerivAt_melasFunc q hγ0).continuousAt.div
            ((hasDerivAt_const γ 1).sub (hasDerivAt_id γ)).continuousAt h1γ
        · exact ((hasDerivAt_const γ p).sub
            ((hasDerivAt_id γ).const_mul (q * (p - 1) / (q - 1)))).continuousAt
      · exact continuousAt_const.mul
          (((Real.hasDerivAt_rpow_const (Or.inl hγ0.ne')).const_mul p).sub
            ((Real.hasDerivAt_rpow_const (Or.inl hγ0.ne')).const_mul (p - 1))).continuousAt
    · intro γ hγ
      rw [interior_Ioo] at hγ
      have hγ0 : 0 < γ := zero_lt_one.trans hγ.1
      have h1γ : 1 - γ ≠ 0 := (sub_neg.mpr hγ.1).ne
      have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ.1).ne'
      have hd_u : HasDerivAt (fun x ↦ Real.melasFunc q x / (1 - x))
          ((q * (q - 1) * γ ^ (q - 2) * (1 - γ) * (1 - γ) -
              Real.melasFunc q γ * (0 - 1)) / (1 - γ) ^ 2) γ :=
        (Real.hasDerivAt_melasFunc q hγ0).div ((hasDerivAt_const γ 1).sub (hasDerivAt_id γ)) h1γ
      have hd_v : HasDerivAt (fun x ↦ p - (q * (p - 1) / (q - 1)) * x)
          (0 - (q * (p - 1) / (q - 1)) * 1) γ :=
        (hasDerivAt_const γ p).sub ((hasDerivAt_id γ).const_mul (q * (p - 1) / (q - 1)))
      have hd_w1 : HasDerivAt (fun x : ℝ ↦ p * x ^ (q - 1))
          (p * ((q - 1) * γ ^ (q - 1 - 1))) γ :=
        (Real.hasDerivAt_rpow_const (Or.inl hγ0.ne')).const_mul p
      have hd_w2 : HasDerivAt (fun x : ℝ ↦ (p - 1) * x ^ q) ((p - 1) * (q * γ ^ (q - 1))) γ :=
        (Real.hasDerivAt_rpow_const (Or.inl hγ0.ne')).const_mul (p - 1)
      have hd := (hd_u.mul hd_v).sub ((hd_w1.sub hd_w2).const_mul q)
      have hF₁_eq :
          ((fun x ↦ Real.melasFunc q x / (1 - x)) *
              (fun x ↦ p - (q * (p - 1) / (q - 1)) * x) -
            fun y ↦ q * (((fun x : ℝ ↦ p * x ^ (q - 1)) -
              fun x : ℝ ↦ (p - 1) * x ^ q) y)) = F₁ := by
        ext x
        rfl
      rw [hF₁_eq] at hd
      rw [hd.deriv]
      have hpow1 : γ ^ (q - 1) = γ ^ (q - 2) * γ := by
        calc
          γ ^ (q - 1) = γ ^ ((q - 2) + 1) := by congr 1; ring
          _ = γ ^ (q - 2) * γ ^ (1 : ℝ) := Real.rpow_add hγ0 _ _
          _ = γ ^ (q - 2) * γ := by rw [Real.rpow_one]
      have hpowq : γ ^ q = γ ^ (q - 2) * γ ^ 2 := by
        calc
          γ ^ q = γ ^ ((q - 2) + 2) := by congr 1; ring
          _ = γ ^ (q - 2) * γ ^ (2 : ℝ) := Real.rpow_add hγ0 _ _
          _ = γ ^ (q - 2) * γ ^ 2 := by norm_cast
      have hsub2 : q - 1 - 1 = q - 2 := by ring
      have hH_eq : Real.melasFunc q γ = γ ^ (q - 2) * (q * γ - (q - 1) * γ ^ 2) := by
        rw [Real.melasFunc_def, hpow1, hpowq]
        ring
      have hγ_rpow_ne : (γ ^ (q - 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hγ0 _).ne'
      rw [hsub2, hH_eq, hpow1]
      have hsimpl :
          ((q * (q - 1) * γ ^ (q - 2) * (1 - γ) * (1 - γ) -
              γ ^ (q - 2) * (q * γ - (q - 1) * γ ^ 2) * (0 - 1)) / (1 - γ) ^ 2) *
            (p - (q * (p - 1) / (q - 1)) * γ) +
          (γ ^ (q - 2) * (q * γ - (q - 1) * γ ^ 2) / (1 - γ)) *
            (0 - (q * (p - 1) / (q - 1)) * 1) -
          q * (p * ((q - 1) * γ ^ (q - 2)) - (p - 1) * (q * (γ ^ (q - 2) * γ))) =
          -(γ ^ (q - 2) * (q * γ - (q - 1) * γ ^ 2) * (p - q) /
            ((q - 1) * (γ - 1) ^ 2)) := by
        field_simp [hq1.ne', h1γ, hγ1, hγ_rpow_ne]
        ring
      rw [hsimpl]
      have hH_pos : 0 < γ ^ (q - 2) * (q * γ - (q - 1) * γ ^ 2) := by
        rw [← hH_eq]
        exact melasFunc_pos_of_mem_Ico hq ⟨hγ.1.le, hγ.2⟩
      exact neg_neg_of_pos
        (div_pos (mul_pos hH_pos hpq) (mul_pos hq1 (sq_pos_of_ne_zero hγ1)))
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hw₁ := Real.melasOmega_mem_Ioo hq hτ₁
  have hw₂ := Real.melasOmega_mem_Ioo hq hτ₂
  have hw_lt : Real.melasOmega q τ₂ < Real.melasOmega q τ₁ :=
    Real.strictAntiOn_melasOmega hq (Ioo_subset_Icc_self hτ₁) (Ioo_subset_Icc_self hτ₂) hlt
  have hF_eq : ∀ τ ∈ Ioo 0 1, bellmanF p q τ = F₁ (Real.melasOmega q τ) := by
    intro τ hτ
    dsimp only [F₁]
    rw [bellmanF_def, Real.melasFunc_melasOmega hq (Ioo_subset_Icc_self hτ)]
  rw [hF_eq τ₁ hτ₁, hF_eq τ₂ hτ₂]
  exact hF₁_anti hw₂ hw₁ hw_lt

end Papers.arxiv_2501_14236
