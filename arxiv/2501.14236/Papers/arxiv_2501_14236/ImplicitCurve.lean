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

public import Papers.arxiv_2501_14236.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chain-Rule Identities, Global Bound $t \le \omega_p(s_1)$, and Implicit Differentiability

This module establishes the chain-rule differentiation identities `\eqref{eq:2p5}`–`\eqref{eq:2p11}`
for $\tau$, $\omega_q(\tau)$, $\Gamma$, and $\Gamma - \Delta$ along a differentiable curve
$u(s_2)$, proves the global upper bound $t(s_1, s_2) \le \omega_p(s_1)$ across the domain $D$, and
applies the implicit function theorem on the strict interior regime
`0 < bellmanBoundaryDiff p q s₁ s₂` to obtain differentiability and `\eqref{eq:2p10}` on both
open intervals and right-sided neighborhoods at the lower boundary $s_1^{(q-1)/(p-1)}$.

## Main declarations

- `Papers.arxiv_2501_14236.hasDerivAt_bellmanTau_s2`,
  `Papers.arxiv_2501_14236.hasDerivAt_melasOmega_bellmanTau_s2`,
  `Papers.arxiv_2501_14236.hasDerivAt_bellmanGamma_s2_expanded`,
  `Papers.arxiv_2501_14236.hasDerivAt_bellmanGamma_s2`,
  `Papers.arxiv_2501_14236.bellmanDelta1_eq_neg_bellmanF`,
  `Papers.arxiv_2501_14236.hasDerivAt_bellmanGamma_sub_bellmanDelta_s2`: chain-rule
  differentiation formulas `\eqref{eq:2p5}`–`\eqref{eq:2p11}` along a curve $u$.
- `Papers.arxiv_2501_14236.bellmanTau_lt_bellmanS2Prime_of_gt`,
  `Papers.arxiv_2501_14236.bellmanS2Prime_lt_bellmanTau_of_lt`,
  `Papers.arxiv_2501_14236.strictMonoOn_bellmanT0_s2`,
  `Papers.arxiv_2501_14236.bellmanT_le_melasOmega`: global upper bound
  $t(s_1, s_2) \le \omega_p(s_1)$ on $D$.
- `Papers.arxiv_2501_14236.hasDerivWithinAt_bellmanT_Ici_of_pos`,
  `Papers.arxiv_2501_14236.differentiableWithinAt_bellmanT_Ici_of_pos`,
  `Papers.arxiv_2501_14236.derivWithin_bellmanT_mul_delta1_eq_of_pos`,
  `Papers.arxiv_2501_14236.hasDerivAt_bellmanT_s2_of_pos`,
  `Papers.arxiv_2501_14236.differentiableAt_bellmanT_s2_of_pos`,
  `Papers.arxiv_2501_14236.deriv_bellmanT_mul_delta1_eq_of_pos`: implicit differentiability of
  $s_2 \mapsto t(s_1, s_2)$ and identity `\eqref{eq:2p10}` on the strict interior regime.

## Source correspondence

- `main.tex` (`arXiv:2501.14236`): Section 2,
  equations `\eqref{eq:2p5}`–`\eqref{eq:2p11}` (lines 212–267) and global upper bound
  $t(s_1, s_2) \le \omega_p(s_1)$ (line 406).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14236

open Set Filter Topology Real

/-! ### Chain-Rule Derivative Identities -/

/-- Chain-rule derivative of `y ↦ bellmanTau p q s₁ y (u y)` along a differentiable curve `u`. -/
theorem hasDerivAt_bellmanTau_s2 {p q s₁ s₂ du : ℝ} {u : ℝ → ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hu : HasDerivAt u du s₂) (hu1 : 1 ≤ u s₂) :
    HasDerivAt (fun y ↦ bellmanTau p q s₁ y (u y))
      (((p - q) / p) *
        ((p * u s₂ ^ (p - 1) * du * (u s₂ ^ (p - q) - s₁ / s₂) -
            (u s₂ ^ p - s₁) * ((p - q) * u s₂ ^ (p - q - 1) * du + s₁ / s₂ ^ 2)) /
          (u s₂ ^ (p - q) - s₁ / s₂) ^ 2)) s₂ := by
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  have ht0 : 0 < u s₂ := zero_lt_one.trans_le hu1
  have hden : u s₂ ^ (p - q) - s₁ / s₂ ≠ 0 := (bellman_den_pos hq hqp hs hu1).ne'
  have hd_num : HasDerivAt (fun y ↦ u y ^ p - s₁) (p * u s₂ ^ (p - 1) * du - 0) s₂ := by
    have h1 := (hu.rpow_const (p := p) (Or.inl ht0.ne')).sub (hasDerivAt_const s₂ s₁)
    have hfun : ((fun y ↦ u y ^ p) - fun _ ↦ s₁) = fun y ↦ u y ^ p - s₁ := by
      ext y
      rfl
    rw [hfun] at h1
    convert h1 using 1
    ring
  have hd_div_s₂ : HasDerivAt (fun y : ℝ ↦ s₁ / y) (-(s₁ / s₂ ^ 2)) s₂ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ s₁ * y⁻¹) (s₁ * (-(s₂ ^ 2)⁻¹)) s₂ :=
      (hasDerivAt_inv hs₂.1.ne').const_mul s₁
    have hfun : (fun y : ℝ ↦ s₁ * y⁻¹) = fun y : ℝ ↦ s₁ / y := by
      ext y
      rw [div_eq_mul_inv]
    rw [hfun] at h1
    convert h1 using 1
    ring
  have hd_den : HasDerivAt (fun y ↦ u y ^ (p - q) - s₁ / y)
      ((p - q) * u s₂ ^ (p - q - 1) * du - (-(s₁ / s₂ ^ 2))) s₂ := by
    have h1 := (hu.rpow_const (p := p - q) (Or.inl ht0.ne')).sub hd_div_s₂
    have hfun : ((fun y ↦ u y ^ (p - q)) - fun y ↦ s₁ / y) =
        fun y ↦ u y ^ (p - q) - s₁ / y := by
      ext y
      rfl
    rw [hfun] at h1
    convert h1 using 1
    ring
  have hd := (hd_num.div hd_den hden).const_mul ((p - q) / p)
  convert hd using 1
  · ext y
    exact bellmanTau_def p q s₁ y (u y)
  · ring

/-- Chain-rule derivative of `y ↦ Real.melasOmega q (bellmanTau p q s₁ y (u y))` along a
differentiable curve `u`. -/
theorem hasDerivAt_melasOmega_bellmanTau_s2 {p q s₁ s₂ du : ℝ} {u : ℝ → ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) (hu : HasDerivAt u du s₂)
    (hu1 : 1 ≤ u s₂) (hτ : bellmanTau p q s₁ s₂ (u s₂) ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ Real.melasOmega q (bellmanTau p q s₁ y (u y)))
      ((1 / (q * (q - 1) * Real.melasOmega q (bellmanTau p q s₁ s₂ (u s₂)) ^ (q - 2) *
          (1 - Real.melasOmega q (bellmanTau p q s₁ s₂ (u s₂))))) *
        (((p - q) / p) *
          ((p * u s₂ ^ (p - 1) * du * (u s₂ ^ (p - q) - s₁ / s₂) -
              (u s₂ ^ p - s₁) * ((p - q) * u s₂ ^ (p - q - 1) * du + s₁ / s₂ ^ 2)) /
            (u s₂ ^ (p - q) - s₁ / s₂) ^ 2))) s₂ := by
  have h1 := (hasDerivAt_melasOmega_eq_div hq hτ).comp s₂
    (hasDerivAt_bellmanTau_s2 hq hqp hs hu hu1)
  exact h1

/-- Expanded chain-rule derivative of `y ↦ bellmanGamma p q s₁ y (u y)` along a differentiable
curve `u`. -/
theorem hasDerivAt_bellmanGamma_s2_expanded {p q s₁ s₂ du : ℝ} {u : ℝ → ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) (hu : HasDerivAt u du s₂)
    (hu1 : 1 ≤ u s₂) (hτ : bellmanTau p q s₁ s₂ (u s₂) ∈ Ioo 0 1) :
    let t := u s₂
    let w := Real.melasOmega q (bellmanTau p q s₁ s₂ t)
    let dw :=
      (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) *
        (((p - q) / p) *
          ((p * t ^ (p - 1) * du * (t ^ (p - q) - s₁ / s₂) -
              (t ^ p - s₁) * ((p - q) * t ^ (p - q - 1) * du + s₁ / s₂ ^ 2)) /
            (t ^ (p - q) - s₁ / s₂) ^ 2))
    HasDerivAt (fun y ↦ bellmanGamma p q s₁ y (u y))
      (q * (p * ((q - 1) * w ^ (q - 2) * dw) - (p - 1) * (q * w ^ (q - 1) * dw)) *
          (t ^ (p - q) - s₁ / s₂) +
        q * (p * w ^ (q - 1) - (p - 1) * w ^ q) *
          ((p - q) * t ^ (p - q - 1) * du + s₁ / s₂ ^ 2)) s₂ := by
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  set t := u s₂
  have ht0 : 0 < t := zero_lt_one.trans_le hu1
  set w := Real.melasOmega q (bellmanTau p q s₁ s₂ t)
  have hw : w ∈ Ioo 1 (q / (q - 1)) := Real.melasOmega_mem_Ioo hq hτ
  have hw0 : 0 < w := zero_lt_one.trans hw.1
  have hd_w := hasDerivAt_melasOmega_bellmanTau_s2 hq hqp hs hu hu1 hτ
  set dw :=
    (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) *
      (((p - q) / p) *
        ((p * t ^ (p - 1) * du * (t ^ (p - q) - s₁ / s₂) -
            (t ^ p - s₁) * ((p - q) * t ^ (p - q - 1) * du + s₁ / s₂ ^ 2)) /
          (t ^ (p - q) - s₁ / s₂) ^ 2))
  have hd_w_poly :
      HasDerivAt
        (fun y ↦ p * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ q)
        (p * ((q - 1) * w ^ (q - 2) * dw) - (p - 1) * (q * w ^ (q - 1) * dw)) s₂ := by
    have h1 := ((hd_w.rpow_const (p := q - 1) (Or.inl hw0.ne')).const_mul p).sub
      ((hd_w.rpow_const (p := q) (Or.inl hw0.ne')).const_mul (p - 1))
    have hfun :
        ((fun y ↦ p * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ (q - 1)) -
          fun y ↦ (p - 1) * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ q) =
        fun y ↦ p * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ q := by
      ext y
      rfl
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    change p * (dw * (q - 1) * w ^ (q - 1 - 1)) - (p - 1) * (dw * q * w ^ (q - 1)) =
      p * ((q - 1) * w ^ (q - 2) * dw) - (p - 1) * (q * w ^ (q - 1) * dw)
    have hsub2 : q - 1 - 1 = q - 2 := by ring
    rw [hsub2]
    ring
  have hd_div_s₂ : HasDerivAt (fun y : ℝ ↦ s₁ / y) (-(s₁ / s₂ ^ 2)) s₂ := by
    have h1 : HasDerivAt (fun y : ℝ ↦ s₁ * y⁻¹) (s₁ * (-(s₂ ^ 2)⁻¹)) s₂ :=
      (hasDerivAt_inv hs₂.1.ne').const_mul s₁
    have hfun : (fun y : ℝ ↦ s₁ * y⁻¹) = fun y : ℝ ↦ s₁ / y := by
      ext y
      rw [div_eq_mul_inv]
    rw [hfun] at h1
    convert h1 using 1
    ring
  have hd_den : HasDerivAt (fun y ↦ u y ^ (p - q) - s₁ / y)
      ((p - q) * t ^ (p - q - 1) * du - (-(s₁ / s₂ ^ 2))) s₂ := by
    have h1 := (hu.rpow_const (p := p - q) (Or.inl ht0.ne')).sub hd_div_s₂
    have hfun : ((fun y ↦ u y ^ (p - q)) - fun y ↦ s₁ / y) =
        fun y ↦ u y ^ (p - q) - s₁ / y := by
      ext y
      rfl
    rw [hfun] at h1
    convert h1 using 1
    ring
  have hprod := (hd_w_poly.const_mul q).mul hd_den
  have hfun :
      ((fun y ↦ q * (p * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ (q - 1) -
          (p - 1) * Real.melasOmega q (bellmanTau p q s₁ y (u y)) ^ q)) *
        fun y ↦ u y ^ (p - q) - s₁ / y) =
      fun y ↦ bellmanGamma p q s₁ y (u y) := by
    ext y
    rw [bellmanGamma_def]
    rfl
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  ring

/-- Simplified chain-rule derivative of `y ↦ bellmanGamma p q s₁ y (u y)` along a differentiable
curve `u`, expressed in terms of `bellmanF`. -/
theorem hasDerivAt_bellmanGamma_s2 {p q s₁ s₂ du : ℝ} {u : ℝ → ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hu : HasDerivAt u du s₂) (hu1 : 1 ≤ u s₂)
    (hτ : bellmanTau p q s₁ s₂ (u s₂) ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ bellmanGamma p q s₁ y (u y))
      (du * (-(p - q) * u s₂ ^ (p - q - 1) * bellmanF p q (bellmanTau p q s₁ s₂ (u s₂)) +
          (p - q) * u s₂ ^ (p - 1) *
            (1 / (1 - Real.melasOmega q (bellmanTau p q s₁ s₂ (u s₂)))) *
            (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ s₂ (u s₂)))) -
        (s₁ / s₂ ^ 2) * bellmanF p q (bellmanTau p q s₁ s₂ (u s₂))) s₂ := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let t := u s₂
  have hden_pos : 0 < t ^ (p - q) - s₁ / s₂ := bellman_den_pos hq hqp hs hu1
  have hden : t ^ (p - q) - s₁ / s₂ ≠ 0 := hden_pos.ne'
  let τ := bellmanTau p q s₁ s₂ t
  let w := Real.melasOmega q τ
  have hw : w ∈ Ioo 1 (q / (q - 1)) := Real.melasOmega_mem_Ioo hq hτ
  have hw0 : 0 < w := zero_lt_one.trans hw.1
  have h1_sub_w : 1 - w ≠ 0 := (sub_neg.mpr hw.1).ne
  have hw_rpow_ne : (w ^ (q - 2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
  have hw_pow : w ^ (q - 1) = w ^ (q - 2) * w := by
    calc
      w ^ (q - 1) = w ^ ((q - 2) + 1) := by congr 1; ring
      _ = w ^ (q - 2) * w ^ (1 : ℝ) := Real.rpow_add hw0 _ _
      _ = w ^ (q - 2) * w := by rw [Real.rpow_one]
  let dτ := ((p - q) / p) *
    ((p * t ^ (p - 1) * du * (t ^ (p - q) - s₁ / s₂) -
        (t ^ p - s₁) * ((p - q) * t ^ (p - q - 1) * du + s₁ / s₂ ^ 2)) /
      (t ^ (p - q) - s₁ / s₂) ^ 2)
  let dw := (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) * dτ
  have hdτ_mul : dτ * (t ^ (p - q) - s₁ / s₂) =
      (p - q) * t ^ (p - 1) * du -
        τ * ((p - q) * t ^ (p - q - 1) * du + s₁ / s₂ ^ 2) := by
    dsimp only [dτ, τ]
    rw [bellmanTau_def]
    generalize t ^ (p - q) - s₁ / s₂ = D at hden ⊢
    field_simp [hp0.ne', hden]
  have hω_mul :
      q * (p * ((q - 1) * w ^ (q - 2) * dw) - (p - 1) * (q * w ^ (q - 1) * dw)) =
        ((p - (q * (p - 1) / (q - 1)) * w) / (1 - w)) * dτ := by
    dsimp only [dw]
    rw [hw_pow]
    field_simp [hq0.ne', hq1.ne', h1_sub_w, hw_rpow_ne]
  have hΓ_term1 :
      q * (p * ((q - 1) * w ^ (q - 2) * dw) - (p - 1) * (q * w ^ (q - 1) * dw)) *
          (t ^ (p - q) - s₁ / s₂) =
        ((p - (q * (p - 1) / (q - 1)) * w) / (1 - w)) *
          ((p - q) * t ^ (p - 1) * du -
            τ * ((p - q) * t ^ (p - q - 1) * du + s₁ / s₂ ^ 2)) := by
    rw [hω_mul, mul_assoc, hdτ_mul]
  dsimp only [w, τ, t] at hΓ_term1 h1_sub_w
  refine (hasDerivAt_bellmanGamma_s2_expanded hq hqp hs hu hu1 hτ).congr_deriv ?_
  rw [hΓ_term1, bellmanF_def]
  field_simp [h1_sub_w]
  ring

/-- Algebraic identity expressing `bellmanDelta1` in terms of `bellmanF`. -/
theorem bellmanDelta1_eq_neg_bellmanF {p q s₁ s₂ t : ℝ} (hq : 1 < q)
    (hτ : bellmanTau p q s₁ s₂ t ∈ Ioo 0 1) :
    bellmanDelta1 p q s₁ s₂ t =
      -bellmanF p q (bellmanTau p q s₁ s₂ t) +
        t ^ q * (1 / (1 - Real.melasOmega q (bellmanTau p q s₁ s₂ t))) *
          (p - (q * (p - 1) / (q - 1)) * Real.melasOmega q (bellmanTau p q s₁ s₂ t)) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set τ := bellmanTau p q s₁ s₂ t
  set w := Real.melasOmega q τ
  have hw : w ∈ Ioo 1 (q / (q - 1)) := Real.melasOmega_mem_Ioo hq hτ
  have hw0 : 0 < w := zero_lt_one.trans hw.1
  have hw_sub1 : w - 1 ≠ 0 := (sub_pos.mpr hw.1).ne'
  have h1_sub_w : 1 - w ≠ 0 := (sub_neg.mpr hw.1).ne
  have hw_pow : w ^ q = w ^ (q - 1) * w := by
    calc
      w ^ q = w ^ ((q - 1) + 1) := by congr 1; ring
      _ = w ^ (q - 1) * w ^ (1 : ℝ) := Real.rpow_add hw0 _ _
      _ = w ^ (q - 1) * w := by rw [Real.rpow_one]
  rw [bellmanDelta1_def, bellmanF_def]
  change q * (p - (p - 1) * w) * w ^ (q - 1) +
      (p - (q * (p - 1) / (q - 1)) * w) * ((τ - t ^ q) / (w - 1)) =
    -((τ / (1 - w)) * (p - (q * (p - 1) / (q - 1)) * w) -
        q * (p * w ^ (q - 1) - (p - 1) * w ^ q)) +
      t ^ q * (1 / (1 - w)) * (p - (q * (p - 1) / (q - 1)) * w)
  rw [hw_pow]
  field_simp [hq1.ne', hw_sub1, h1_sub_w]
  ring

/-- Chain-rule derivative of `y ↦ bellmanGamma p q s₁ y (u y) - bellmanDelta p q s₁ y` along a
differentiable curve `u`. -/
theorem hasDerivAt_bellmanGamma_sub_bellmanDelta_s2 {p q s₁ s₂ du : ℝ} {u : ℝ → ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) (hu : HasDerivAt u du s₂)
    (hu1 : 1 ≤ u s₂) (hτ : bellmanTau p q s₁ s₂ (u s₂) ∈ Ioo 0 1) :
    HasDerivAt (fun y ↦ bellmanGamma p q s₁ y (u y) - bellmanDelta p q s₁ y)
      (du * ((p - q) * u s₂ ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ (u s₂)) -
        (s₁ / s₂ ^ 2) * (bellmanF p q (bellmanTau p q s₁ s₂ (u s₂)) -
          (p - q) * bellmanA q s₂)) s₂ := by
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  have ht0 : 0 < u s₂ := zero_lt_one.trans_le hu1
  have hd_Γ := hasDerivAt_bellmanGamma_s2 hq hqp hs hu hu1 hτ
  have hd_Δ : HasDerivAt (fun y ↦ bellmanDelta p q s₁ y)
      ((p - q) * s₁ * ((1 / s₂) * (-(Real.melasOmega q s₂ /
          ((q - 1) * (Real.melasOmega q s₂ - 1))) - Real.melasOmega q s₂ ^ q / s₂))) s₂ := by
    have h1 := (hasDerivAt_melasAlpha hq hs₂).const_mul ((p - q) * s₁)
    have hfun : (fun y ↦ (p - q) * s₁ * Real.melasAlpha q y) =
        fun y ↦ bellmanDelta p q s₁ y := by
      ext y
      rw [bellmanDelta_def]
    rwa [hfun] at h1
  refine (hd_Γ.sub hd_Δ).congr_deriv ?_
  have ht_pow : u s₂ ^ (p - 1) = u s₂ ^ (p - q - 1) * u s₂ ^ q := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  rw [bellmanDelta1_eq_neg_bellmanF hq hτ, bellmanA_def, ht_pow]
  field_simp [hs₂.1.ne']
  ring

/-! ### Global Upper Bound $t(s_1, s_2) \le \omega_p(s_1)$ -/

/-- For `s₂ > s'₂(s₁)`, evaluating `bellmanTau` at `Real.melasOmega p s₁` falls strictly below
`s'₂(s₁)`. -/
theorem bellmanTau_lt_bellmanS2Prime_of_gt {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hgt : bellmanS2Prime p q s₁ < s₂) :
    bellmanTau p q s₁ s₂ (Real.melasOmega p s₁) < bellmanS2Prime p q s₁ := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  set s'₂ := bellmanS2Prime p q s₁
  set lam := Real.melasOmega p s₁
  have hlam : lam ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hs₁
  have hs'₂D := bellmanS2Prime_mem_bellmanDomain hq hqp hs₁
  have hs'₂_pos : 0 < s'₂ := (bellmanDomain_s₂_mem_Ioo hq hqp hs'₂D).1
  obtain ⟨hτ'_eq, _, _, _, _, _⟩ := lemma_2_1 hq hqp hs₁
  have hs'₂_tau : s'₂ = bellmanTau p q s₁ s'₂ lam := hτ'_eq.symm
  conv_rhs => rw [hs'₂_tau]
  rw [bellmanTau_def, bellmanTau_def]
  have hnum_pos : 0 < lam ^ p - s₁ := by
    have : 1 < lam ^ p := Real.one_lt_rpow hlam.1 hp0
    linarith [hs₁.2]
  have hden'_pos : 0 < lam ^ (p - q) - s₁ / s'₂ :=
    bellman_den_pos hq hqp hs'₂D hlam.1.le
  have hden_gt : lam ^ (p - q) - s₁ / s'₂ < lam ^ (p - q) - s₁ / s₂ :=
    sub_lt_sub_left (div_lt_div_of_pos_left hs₁.1 hs'₂_pos hgt) _
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_left hnum_pos hden'_pos hden_gt) (div_pos hpq hp0)

/-- For `s₂ < s'₂(s₁)`, evaluating `bellmanTau` at `Real.melasOmega p s₁` strictly exceeds
`s'₂(s₁)`. -/
theorem bellmanS2Prime_lt_bellmanTau_of_lt {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) (hlt : s₂ < bellmanS2Prime p q s₁) :
    bellmanS2Prime p q s₁ < bellmanTau p q s₁ s₂ (Real.melasOmega p s₁) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  set s'₂ := bellmanS2Prime p q s₁
  set lam := Real.melasOmega p s₁
  have hlam : lam ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hs₁
  obtain ⟨hτ'_eq, _, _, _, _, _⟩ := lemma_2_1 hq hqp hs₁
  have hs'₂_tau : s'₂ = bellmanTau p q s₁ s'₂ lam := hτ'_eq.symm
  conv_lhs => rw [hs'₂_tau]
  rw [bellmanTau_def, bellmanTau_def]
  have hnum_pos : 0 < lam ^ p - s₁ := by
    have : 1 < lam ^ p := Real.one_lt_rpow hlam.1 hp0
    linarith [hs₁.2]
  have hden_pos : 0 < lam ^ (p - q) - s₁ / s₂ := bellman_den_pos hq hqp hs hlam.1.le
  have hden_lt : lam ^ (p - q) - s₁ / s₂ < lam ^ (p - q) - s₁ / s'₂ :=
    sub_lt_sub_left (div_lt_div_of_pos_left hs₁.1 hs₂.1 hlt) _
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_left hnum_pos hden_pos hden_lt) (div_pos hpq hp0)

/-- Strict monotonicity of `s₂ ↦ bellmanT0 p q s₁ s₂` on `[s₁ ^ ((q - 1) / (p - 1)), 1)`. -/
theorem strictMonoOn_bellmanT0_s2 {p q s₁ : ℝ} (hq : 1 < q) (hqp : q < p) (hs₁ : s₁ ∈ Ioo 0 1) :
    StrictMonoOn (bellmanT0 p q s₁) (Ico (s₁ ^ ((q - 1) / (p - 1))) 1) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  intro a ha b hb hlt
  have haD : (s₁, a) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, ha.1, ha.2⟩
  have hbD : (s₁, b) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hb.1, hb.2⟩
  have ha_pos : 0 < a := (Real.rpow_pos_of_pos hs₁.1 _).trans_le ha.1
  have hψ_lt : bellmanT0Psi p q (bellmanT0 p q s₁ a) <
      bellmanT0Psi p q (bellmanT0 p q s₁ b) := by
    rw [bellmanT0Psi_def, bellmanT0Psi_def, bellmanT0_spec hq hqp haD, bellmanT0_spec hq hqp hbD]
    have hdiv_lt : s₁ / b < s₁ / a := div_lt_div_of_pos_left hs₁.1 ha_pos hlt
    have hmul_lt : (p / (p - q)) * (s₁ / b) < (p / (p - q)) * (s₁ / a) :=
      mul_lt_mul_of_pos_left hdiv_lt (div_pos (zero_lt_one.trans (hq.trans hqp)) hpq)
    linarith
  by_contra! hle
  have := (strictMonoOn_bellmanT0Psi hq hqp).monotoneOn
    (bellmanT0_gt_one hq hqp hbD).le (bellmanT0_gt_one hq hqp haD).le hle
  linarith

private lemma bellmanGamma_melasOmega_gt_bellmanDelta_of_ne {p q s₁ s₂ : ℝ} (hq : 1 < q)
    (hqp : q < p) (hs : (s₁, s₂) ∈ bellmanDomain p q) (hne : s₂ ≠ bellmanS2Prime p q s₁)
    (hlam_lt : Real.melasOmega p s₁ < bellmanT0 p q s₁ s₂) :
    bellmanDelta p q s₁ s₂ < bellmanGamma p q s₁ s₂ (Real.melasOmega p s₁) := by
  have hp : 1 < p := hq.trans hqp
  have hpq : 0 < p - q := sub_pos.mpr hqp
  obtain ⟨hs₁0, hs₁1, hrpow_le, hs₂1⟩ := (mem_bellmanDomain_iff hq hqp).mp hs
  have hs₁ : s₁ ∈ Ioo 0 1 := ⟨hs₁0, hs₁1⟩
  set s'₂ := bellmanS2Prime p q s₁
  set lam := Real.melasOmega p s₁
  have hlam : lam ∈ Ioo 1 (p / (p - 1)) := Real.melasOmega_mem_Ioo hp hs₁
  have hs'₂D := bellmanS2Prime_mem_bellmanDomain hq hqp hs₁
  obtain ⟨_, _, _, hs'₂1⟩ := (mem_bellmanDomain_iff hq hqp).mp hs'₂D
  have hs'₂_Ioo : s'₂ ∈ Ioo 0 1 := bellmanDomain_s₂_mem_Ioo hq hqp hs'₂D
  obtain ⟨_, hΓ'_eq_Δ', _, _, _, hτ'_eq⟩ := lemma_2_1 hq hqp hs₁
  obtain ⟨hF'_eq, _⟩ := lemma_2_2 hq hqp hs₁
  rw [hτ'_eq] at hF'_eq
  let g : ℝ → ℝ := fun y ↦ bellmanGamma p q s₁ y lam - bellmanDelta p q s₁ y
  have hg_s'₂ : g s'₂ = 0 := sub_eq_zero.mpr hΓ'_eq_Δ'
  have hg_hasDeriv : ∀ y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1, lam < bellmanT0 p q s₁ y →
      HasDerivAt g
        (-(s₁ / y ^ 2) * (bellmanF p q (bellmanTau p q s₁ y lam) - (p - q) * bellmanA q y)) y := by
    intro y hy hty
    have hyD : (s₁, y) ∈ bellmanDomain p q :=
      (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁0, hs₁1, hy.1, hy.2⟩
    have hτ_mem : bellmanTau p q s₁ y lam ∈ Ioo 0 1 := by
      have hmono := strictMonoOn_bellmanTau_t hq hqp hyD
      refine ⟨(bellmanTau_one_mem_Ioo hq hqp hyD).1.trans (hmono le_rfl hlam.1.le hlam.1), ?_⟩
      rw [← bellmanTau_bellmanT0 hq hqp hyD]
      exact hmono hlam.1.le (bellmanT0_gt_one hq hqp hyD).le hty
    have hd := hasDerivAt_bellmanGamma_sub_bellmanDelta_s2 hq hqp hyD
      (hasDerivAt_const y lam) hlam.1.le hτ_mem
    convert hd using 1
    ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn g (Icc s₂ s'₂) := by
      intro y hy
      have hy_Ico : y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
        ⟨hrpow_le.trans hy.1, hy.2.trans_lt hs'₂1⟩
      have hty : lam < bellmanT0 p q s₁ y := by
        rcases eq_or_lt_of_le hy.1 with rfl | hlt_y
        · exact hlam_lt
        · exact hlam_lt.trans (strictMonoOn_bellmanT0_s2 hq hqp hs₁ ⟨hrpow_le, hs₂1⟩ hy_Ico hlt_y)
      exact (hg_hasDeriv y hy_Ico hty).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn g (Icc s₂ s'₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc s₂ s'₂) hcont ?_
      intro y hy
      rw [interior_Icc] at hy
      have hy_Ico : y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
        ⟨hrpow_le.trans hy.1.le, hy.2.trans hs'₂1⟩
      have hyD : (s₁, y) ∈ bellmanDomain p q :=
        (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁0, hs₁1, hy_Ico.1, hy_Ico.2⟩
      have hy_pos : 0 < y := (bellmanDomain_s₂_mem_Ioo hq hqp hyD).1
      have hty : lam < bellmanT0 p q s₁ y :=
        hlam_lt.trans (strictMonoOn_bellmanT0_s2 hq hqp hs₁ ⟨hrpow_le, hs₂1⟩ hy_Ico hy.1)
      rw [(hg_hasDeriv y hy_Ico hty).deriv]
      have hτ_lt1 : bellmanTau p q s₁ y lam < 1 := by
        rw [← bellmanTau_bellmanT0 hq hqp hyD]
        exact strictMonoOn_bellmanTau_t hq hqp hyD hlam.1.le
          (bellmanT0_gt_one hq hqp hyD).le hty
      have hτ_gt : s'₂ < bellmanTau p q s₁ y lam :=
        bellmanS2Prime_lt_bellmanTau_of_lt hq hqp hyD hy.2
      have hF_gt : bellmanF p q s'₂ < bellmanF p q (bellmanTau p q s₁ y lam) :=
        lemma_2_4 hq hqp hs'₂_Ioo ⟨hs'₂_Ioo.1.trans hτ_gt, hτ_lt1⟩ hτ_gt
      have hA_lt : (p - q) * bellmanA q y < (p - q) * bellmanA q s'₂ :=
        mul_lt_mul_of_pos_left (lemma_2_3 hq ⟨hy_pos, hy_Ico.2⟩ hs'₂_Ioo hy.2) hpq
      refine mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hs₁0 (sq_pos_of_pos hy_pos))) ?_
      linarith [hF'_eq]
    have hg_pos : 0 < g s₂ := hg_s'₂ ▸ hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    exact sub_pos.mp hg_pos
  · have hcont : ContinuousOn g (Icc s'₂ s₂) := by
      intro y hy
      have hy_Ico : y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
        ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).le.trans hy.1, hy.2.trans_lt hs₂1⟩
      have hty : lam < bellmanT0 p q s₁ y := by
        rcases eq_or_lt_of_le hy.1 with rfl | hlt_y
        · exact (lemma_2_1 hq hqp hs₁).2.2.1
        · exact (lemma_2_1 hq hqp hs₁).2.2.1.trans
            (strictMonoOn_bellmanT0_s2 hq hqp hs₁
              ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).le, hs'₂1⟩ hy_Ico hlt_y)
      exact (hg_hasDeriv y hy_Ico hty).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn g (Icc s'₂ s₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc s'₂ s₂) hcont ?_
      intro y hy
      rw [interior_Icc] at hy
      have hy_Ico : y ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 :=
        ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).le.trans hy.1.le, hy.2.trans hs₂1⟩
      have hyD : (s₁, y) ∈ bellmanDomain p q :=
        (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁0, hs₁1, hy_Ico.1, hy_Ico.2⟩
      have hy_pos : 0 < y := (bellmanDomain_s₂_mem_Ioo hq hqp hyD).1
      have hty : lam < bellmanT0 p q s₁ y :=
        (lemma_2_1 hq hqp hs₁).2.2.1.trans
          (strictMonoOn_bellmanT0_s2 hq hqp hs₁
            ⟨(rpow_lt_bellmanS2Prime hq hqp hs₁).le, hs'₂1⟩ hy_Ico hy.1)
      rw [(hg_hasDeriv y hy_Ico hty).deriv]
      have hτ_pos : 0 < bellmanTau p q s₁ y lam :=
        (bellmanTau_one_mem_Ioo hq hqp hyD).1.trans
          (strictMonoOn_bellmanTau_t hq hqp hyD le_rfl hlam.1.le hlam.1)
      have hτ_lt : bellmanTau p q s₁ y lam < s'₂ :=
        bellmanTau_lt_bellmanS2Prime_of_gt hq hqp hyD hy.1
      have hF_lt : bellmanF p q (bellmanTau p q s₁ y lam) < bellmanF p q s'₂ :=
        lemma_2_4 hq hqp ⟨hτ_pos, hτ_lt.trans hs'₂_Ioo.2⟩ hs'₂_Ioo hτ_lt
      have hA_gt : (p - q) * bellmanA q s'₂ < (p - q) * bellmanA q y :=
        mul_lt_mul_of_pos_left (lemma_2_3 hq hs'₂_Ioo ⟨hy_pos, hy_Ico.2⟩ hy.1) hpq
      have hneg1 : -(s₁ / y ^ 2) < 0 := neg_neg_of_pos (div_pos hs₁0 (sq_pos_of_pos hy_pos))
      have hneg2 : bellmanF p q (bellmanTau p q s₁ y lam) - (p - q) * bellmanA q y < 0 := by
        linarith [hF'_eq]
      exact mul_pos_of_neg_of_neg hneg1 hneg2
    have hg_pos : 0 < g s₂ := hg_s'₂ ▸ hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
    exact sub_pos.mp hg_pos

/-- Global upper bound `bellmanT p q s₁ s₂ ≤ Real.melasOmega p s₁` for all
`(s₁, s₂) ∈ bellmanDomain p q`. -/
theorem bellmanT_le_melasOmega {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs : (s₁, s₂) ∈ bellmanDomain p q) :
    bellmanT p q s₁ s₂ ≤ Real.melasOmega p s₁ := by
  have hp : 1 < p := hq.trans hqp
  have hs₁ := bellmanDomain_s₁_mem_Ioo hq hqp hs
  have hs₂ := bellmanDomain_s₂_mem_Ioo hq hqp hs
  by_cases heq : s₂ = bellmanS2Prime p q s₁
  · subst heq
    exact (lemma_2_1 hq hqp hs₁).2.2.2.2.1.le
  · by_cases hlam_lt : Real.melasOmega p s₁ < bellmanT0 p q s₁ s₂
    · have hΓ_gt := bellmanGamma_melasOmega_gt_bellmanDelta_of_ne hq hqp hs heq hlam_lt
      have hlam := Real.melasOmega_mem_Ioo hp hs₁
      have hΔ_pos : 0 < bellmanDelta p q s₁ s₂ := by
        rw [bellmanDelta_def]
        exact mul_pos (mul_pos (sub_pos.mpr hqp) hs₁.1) (Real.melasAlpha_pos hq hs₂)
      have hΓ_t₀_gt : bellmanGamma p q s₁ s₂ (Real.melasOmega p s₁) <
          bellmanGamma p q s₁ s₂ (bellmanT0 p q s₁ s₂) := by
        have hΓ_t₀_pos : 0 < bellmanGamma p q s₁ s₂ (bellmanT0 p q s₁ s₂) := by
          rw [bellmanGamma_bellmanT0 hq hqp hs]
          exact mul_pos (zero_lt_one.trans hq)
            (bellman_den_pos hq hqp hs (bellmanT0_gt_one hq hqp hs).le)
        exact bellmanGamma_lt_of_lt hq hqp hs ⟨hlam.1.le, hlam_lt.le⟩
          ⟨(bellmanT0_gt_one hq hqp hs).le, le_rfl⟩ hlam_lt hΓ_t₀_pos.le
      have hreg : 0 ≤ bellmanBoundaryDiff p q s₁ s₂ := by
        rw [bellmanBoundaryDiff_def]
        linarith
      obtain ⟨ht_mem, ht_eq⟩ := bellmanT_eq_of_interior hq hqp hs hreg
      by_contra! hgt
      have hmono := (strictMonoOn_bellmanGamma_t hq hqp hs).monotoneOn
        ⟨⟨hlam.1.le, hlam_lt.le⟩, (hΔ_pos.trans hΓ_gt).le⟩
        ⟨ht_mem, ht_eq ▸ hΔ_pos.le⟩ hgt.le
      linarith
    · push Not at hlam_lt
      exact (bellmanT_le_bellmanT0 hq hqp hs).trans hlam_lt

/-! ### Implicit Function Theorem on the Strict Interior Regime -/

private lemma isInvertible_real_clm {g : ℝ →L[ℝ] ℝ} (hg : g 1 ≠ 0) : g.IsInvertible := by
  refine ⟨{
    toFun := fun x ↦ g 1 * x
    invFun := fun y ↦ y / g 1
    left_inv := fun x ↦ mul_div_cancel_left₀ x hg
    right_inv := fun y ↦ mul_div_cancel₀ y hg
    map_add' := fun x y ↦ mul_add _ _ _
    map_smul' := fun c x ↦ by
      simp only [smul_eq_mul, RingHom.id_apply]
      ring
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_id.div_const _
  }, ?_⟩
  ext
  simp

private lemma exists_implicit_bellmanT_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    ∃ ψ : ℝ → ℝ, DifferentiableAt ℝ ψ s₂ ∧ ψ s₂ = bellmanT p q s₁ s₂ ∧
      (∀ᶠ y in 𝓝 s₂, bellmanGamma p q s₁ y (ψ y) - bellmanDelta p q s₁ y = 0) ∧
      (bellmanT p q s₁ =ᶠ[𝓝[Ici s₂] s₂] ψ) ∧
      (s₁ ^ ((q - 1) / (p - 1)) < s₂ → bellmanT p q s₁ =ᶠ[𝓝 s₂] ψ) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hs₂_pos : 0 < s₂ := (Real.rpow_pos_of_pos hs₁.1 _).trans_le hs₂.1
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  set t₀ := bellmanT p q s₁ s₂
  obtain ⟨ht₀_mem, ht₀_eq⟩ := bellmanT_eq_of_interior hq hqp hsD hreg_pos.le
  have ht₀_gt1 : 1 < t₀ := bellmanT_gt_one hq hqp hsD
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt1
  have ht₀_lt : t₀ < bellmanT0 p q s₁ s₂ := bellmanT_lt_bellmanT0 hq hqp hsD hreg_pos
  have hτ_mem : bellmanTau p q s₁ s₂ t₀ ∈ Ioo 0 1 :=
    bellmanTau_bellmanT_mem_Ioo hq hqp hsD hreg_pos
  have hΔ₁_pos : 0 < bellmanDelta1 p q s₁ s₂ t₀ :=
    bellmanDelta1_pos hq hqp hsD ht₀_mem.1 hτ_mem ht₀_eq
  let Φ : ℝ × ℝ → ℝ := fun z ↦ bellmanGamma p q s₁ z.1 z.2 - bellmanDelta p q s₁ z.1
  set u₀ : ℝ × ℝ := (s₂, t₀)
  have hf1 : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u₀ :=
    hasStrictFDerivAt_fst
  have hf2 : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) u₀ :=
    hasStrictFDerivAt_snd
  have hden_ne : t₀ ^ (p - q) - s₁ / s₂ ≠ 0 := (bellman_den_pos hq hqp hsD ht₀_mem.1).ne'
  have hd_s₁_div : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ s₁ / z.1)
      ((-(s₁ / s₂ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) u₀ := by
    have hinv : HasStrictDerivAt (fun x : ℝ ↦ s₁ / x) (-(s₁ / s₂ ^ 2)) s₂ := by
      have h1 := (hasStrictDerivAt_inv hs₂_pos.ne').const_mul s₁
      convert h1 using 1
      · ext x
        rw [div_eq_mul_inv]
      · field_simp [hs₂_pos.ne']
    exact hinv.comp_hasStrictFDerivAt u₀ hf1
  have hd_num : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ p - s₁)
      ((p * t₀ ^ (p - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u₀ := by
    have hrp := (Real.hasStrictDerivAt_rpow_const (p := p) (Or.inl ht₀_pos.ne'))
      |>.comp_hasStrictFDerivAt u₀ hf2
    simpa using hrp.sub_const s₁
  have hd_den : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ (p - q) - s₁ / z.1)
      (((p - q) * t₀ ^ (p - q - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (-(s₁ / s₂ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) u₀ := by
    have hrp := (Real.hasStrictDerivAt_rpow_const (p := p - q) (Or.inl ht₀_pos.ne'))
      |>.comp_hasStrictFDerivAt u₀ hf2
    have hsub := hrp.sub hd_s₁_div
    have hfun : ((fun x : ℝ ↦ x ^ (p - q)) ∘ fun z : ℝ × ℝ ↦ z.2) -
        (fun z : ℝ × ℝ ↦ s₁ / z.1) = fun z : ℝ × ℝ ↦ z.2 ^ (p - q) - s₁ / z.1 := by
      ext z
      rfl
    rwa [hfun] at hsub
  obtain ⟨_, hd_τ⟩ :
      ∃ f'τ : (ℝ × ℝ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun z : ℝ × ℝ ↦ bellmanTau p q s₁ z.1 z.2) f'τ u₀ := by
    have hd_den_inv := (hasStrictDerivAt_inv hden_ne).comp_hasStrictFDerivAt u₀ hd_den
    have hq_div := (hd_num.mul hd_den_inv).const_smul ((p - q) / p)
    have hfun : ((p - q) / p) • ((fun z : ℝ × ℝ ↦ z.2 ^ p - s₁) *
        (Inv.inv ∘ fun z : ℝ × ℝ ↦ z.2 ^ (p - q) - s₁ / z.1)) =
        fun z : ℝ × ℝ ↦ bellmanTau p q s₁ z.1 z.2 := by
      ext z
      simp [bellmanTau_def, div_eq_mul_inv]
    rw [hfun] at hq_div
    exact ⟨_, hq_div⟩
  set τ₀ := bellmanTau p q s₁ s₂ t₀
  set w₀ := Real.melasOmega q τ₀
  have hw₀_pos : 0 < w₀ := zero_lt_one.trans (Real.melasOmega_mem_Ioo hq hτ_mem).1
  have hd_w := (hasStrictDerivAt_melasOmega hq hτ_mem).comp_hasStrictFDerivAt u₀ hd_τ
  obtain ⟨_, hd_w_poly⟩ : ∃ f'p : (ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun z : ℝ × ℝ ↦ p * Real.melasOmega q (bellmanTau p q s₁ z.1 z.2) ^ (q - 1) -
        (p - 1) * Real.melasOmega q (bellmanTau p q s₁ z.1 z.2) ^ q) f'p u₀ := by
    have hd1 := ((Real.hasStrictDerivAt_rpow_const (p := q - 1)
      (Or.inl hw₀_pos.ne')).comp_hasStrictFDerivAt u₀ hd_w).const_smul p
    have hd2 := ((Real.hasStrictDerivAt_rpow_const (p := q)
      (Or.inl hw₀_pos.ne')).comp_hasStrictFDerivAt u₀ hd_w).const_smul (p - 1)
    exact ⟨_, hd1.sub hd2⟩
  obtain ⟨_, hd_Γ⟩ :
      ∃ f'Γ : (ℝ × ℝ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun z : ℝ × ℝ ↦ bellmanGamma p q s₁ z.1 z.2) f'Γ u₀ := by
    have hprod := (hd_w_poly.const_smul q).mul hd_den
    have hfun :
        ((q • fun z : ℝ × ℝ ↦ p * Real.melasOmega q (bellmanTau p q s₁ z.1 z.2) ^ (q - 1) -
            (p - 1) * Real.melasOmega q (bellmanTau p q s₁ z.1 z.2) ^ q) *
          fun z : ℝ × ℝ ↦ z.2 ^ (p - q) - s₁ / z.1) =
        fun z : ℝ × ℝ ↦ bellmanGamma p q s₁ z.1 z.2 := by
      ext z
      simp [bellmanGamma_def]
    rw [hfun] at hprod
    exact ⟨_, hprod⟩
  have hd_α := (hasStrictDerivAt_melasAlpha hq ⟨hs₂_pos, hs₂.2⟩).comp_hasStrictFDerivAt u₀ hf1
  obtain ⟨_, hd_Δ⟩ :
      ∃ f'Δ : (ℝ × ℝ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun z : ℝ × ℝ ↦ bellmanDelta p q s₁ z.1) f'Δ u₀ := by
    have h1 := hd_α.const_smul ((p - q) * s₁)
    have hfun : (((p - q) * s₁) • (Real.melasAlpha q ∘ fun z : ℝ × ℝ ↦ z.1)) =
        fun z : ℝ × ℝ ↦ bellmanDelta p q s₁ z.1 := by
      ext z
      simp [bellmanDelta_def]
    rw [hfun] at h1
    exact ⟨_, h1⟩
  obtain ⟨f'u, dfu⟩ : ∃ f'u, HasStrictFDerivAt Φ f'u u₀ := ⟨_, hd_Γ.sub hd_Δ⟩
  have h_inr_val : (f'u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      (p - q) * t₀ ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t₀ := by
    have hc0 : HasDerivAt (fun y : ℝ ↦ Φ (y, t₀)) (f'u (1, 0)) s₂ := by
      have h1 := dfu.hasFDerivAt.comp s₂
        ((hasDerivAt_id s₂).hasFDerivAt.prodMk (hasDerivAt_const s₂ t₀).hasFDerivAt)
      refine h1.hasDerivAt.congr_deriv ?_
      simp [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply]
    have hu1' : HasDerivAt (fun y : ℝ ↦ t₀ + (y - s₂)) 1 s₂ :=
      ((hasDerivAt_id s₂).sub_const s₂).const_add t₀
    have hc1 : HasDerivAt (fun y : ℝ ↦ Φ (y, t₀ + (y - s₂))) (f'u (1, 1)) s₂ := by
      have h_dfu : HasFDerivAt Φ f'u (id s₂, t₀ + (s₂ - s₂)) := by
        simpa [u₀] using dfu.hasFDerivAt
      have h1 := h_dfu.comp s₂
        ((hasDerivAt_id s₂).hasFDerivAt.prodMk hu1'.hasFDerivAt)
      refine h1.hasDerivAt.congr_deriv ?_
      simp [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply]
    have hd0 := hasDerivAt_bellmanGamma_sub_bellmanDelta_s2 hq hqp hsD
      (hasDerivAt_const s₂ t₀) ht₀_mem.1 hτ_mem
    have hu1_at : t₀ + (s₂ - s₂) = t₀ := by ring
    have hd1 := hasDerivAt_bellmanGamma_sub_bellmanDelta_s2 hq hqp hsD hu1'
      (by rw [hu1_at]; exact ht₀_mem.1)
      (by rw [hu1_at]; exact hτ_mem)
    rw [hu1_at] at hd1
    have heq0 : f'u (1, 0) =
        0 * ((p - q) * t₀ ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t₀) -
          (s₁ / s₂ ^ 2) * (bellmanF p q τ₀ - (p - q) * bellmanA q s₂) :=
      hc0.unique hd0
    have heq1 : f'u (1, 1) =
        1 * ((p - q) * t₀ ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t₀) -
          (s₁ / s₂ ^ 2) * (bellmanF p q τ₀ - (p - q) * bellmanA q s₂) :=
      hc1.unique hd1
    have hsplit : f'u (1, 1) = f'u (1, 0) + f'u (0, 1) := by
      rw [← map_add]
      congr 1
      ext <;> norm_num
    change f'u (0, 1) = (p - q) * t₀ ^ (p - q - 1) * bellmanDelta1 p q s₁ s₂ t₀
    linarith
  have h_inr_ne : (f'u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 ≠ 0 := by
    rw [h_inr_val]
    exact (mul_pos (mul_pos hpq (Real.rpow_pos_of_pos ht₀_pos _)) hΔ₁_pos).ne'
  have if₂u := isInvertible_real_clm h_inr_ne
  set ψ := dfu.implicitFunctionOfProdDomain if₂u
  have hψ_diff : DifferentiableAt ℝ ψ s₂ :=
    (dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).differentiableAt
  have hψ_tendsto : Tendsto ψ (𝓝 s₂) (𝓝 t₀) :=
    dfu.tendsto_implicitFunctionOfProdDomain if₂u
  have hψ_apply : ∀ᶠ y in 𝓝 s₂, Φ (y, ψ y) = Φ u₀ :=
    dfu.eventually_apply_implicitFunctionOfProdDomain if₂u
  have hΦ_u₀ : Φ u₀ = 0 := sub_eq_zero.mpr ht₀_eq
  have hψ_zero : ∀ᶠ y in 𝓝 s₂, bellmanGamma p q s₁ y (ψ y) - bellmanDelta p q s₁ y = 0 := by
    filter_upwards [hψ_apply] with y hy
    simpa only [Φ, hΦ_u₀] using hy
  have hIco_mem_within : Ico (s₁ ^ ((q - 1) / (p - 1))) 1 ∈ 𝓝[Ici s₂] s₂ := by
    refine mem_of_superset (inter_mem_nhdsWithin (Ici s₂) (Iio_mem_nhds hs₂.2)) ?_
    intro y hy
    exact ⟨hs₂.1.trans hy.1, hy.2⟩
  have hev_within : bellmanT p q s₁ =ᶠ[𝓝[Ici s₂] s₂] ψ := by
    have hcont_t₀ : ContinuousWithinAt (bellmanT0 p q s₁) (Ici s₂) s₂ :=
      (continuousOn_bellmanT0_s2 hq hqp hs₁ s₂ hs₂).mono_of_mem_nhdsWithin hIco_mem_within
    have hcont_diff : ContinuousWithinAt (bellmanBoundaryDiff p q s₁) (Ici s₂) s₂ :=
      (continuousOn_bellmanBoundaryDiff hq hqp hs₁ s₂ hs₂).mono_of_mem_nhdsWithin hIco_mem_within
    have h2 : ∀ᶠ y in 𝓝[Ici s₂] s₂, 0 < bellmanBoundaryDiff p q s₁ y :=
      hcont_diff.eventually (Ioi_mem_nhds hreg_pos)
    have h3 : ∀ᶠ y in 𝓝[Ici s₂] s₂, 1 < ψ y :=
      (hψ_tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds ht₀_gt1)
    have h4 : ∀ᶠ y in 𝓝[Ici s₂] s₂, ψ y < bellmanT0 p q s₁ y := by
      have hsub : Tendsto (fun y ↦ bellmanT0 p q s₁ y - ψ y) (𝓝[Ici s₂] s₂)
          (𝓝 (bellmanT0 p q s₁ s₂ - t₀)) :=
        hcont_t₀.tendsto.sub (hψ_tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [hsub.eventually (Ioi_mem_nhds (sub_pos.mpr ht₀_lt))] with y hy
      linarith
    filter_upwards [hIco_mem_within, h2, h3, h4,
      hψ_zero.filter_mono nhdsWithin_le_nhds] with y hy_Ico hy_reg hy_gt1 hy_lt_t₀ hy_Φ
    have hyD : (s₁, y) ∈ bellmanDomain p q :=
      (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hy_Ico.1, hy_Ico.2⟩
    exact (bellmanT_unique_of_interior hq hqp hyD hy_reg.le ⟨hy_gt1.le, hy_lt_t₀.le⟩
      (sub_eq_zero.mp hy_Φ)).symm
  have hψ_val : ψ s₂ = t₀ := (hev_within.self_of_nhdsWithin (mem_Ici.mpr le_rfl)).symm
  refine ⟨ψ, hψ_diff, hψ_val, hψ_zero, hev_within, fun hlt ↦ ?_⟩
  have hIoo_mem : Ioo (s₁ ^ ((q - 1) / (p - 1))) 1 ∈ 𝓝 s₂ := Ioo_mem_nhds hlt hs₂.2
  have hIco_mem : Ico (s₁ ^ ((q - 1) / (p - 1))) 1 ∈ 𝓝 s₂ :=
    mem_of_superset hIoo_mem Ioo_subset_Ico_self
  have hcont_t₀ : ContinuousAt (bellmanT0 p q s₁) s₂ :=
    (continuousOn_bellmanT0_s2 hq hqp hs₁).continuousAt hIco_mem
  have hcont_diff : ContinuousAt (bellmanBoundaryDiff p q s₁) s₂ :=
    (continuousOn_bellmanBoundaryDiff hq hqp hs₁).continuousAt hIco_mem
  have h2 : ∀ᶠ y in 𝓝 s₂, 0 < bellmanBoundaryDiff p q s₁ y :=
    hcont_diff.eventually (Ioi_mem_nhds hreg_pos)
  have h3 : ∀ᶠ y in 𝓝 s₂, 1 < ψ y := hψ_tendsto.eventually (Ioi_mem_nhds ht₀_gt1)
  have h4 : ∀ᶠ y in 𝓝 s₂, ψ y < bellmanT0 p q s₁ y := by
    have hsub : Tendsto (fun y ↦ bellmanT0 p q s₁ y - ψ y) (𝓝 s₂)
        (𝓝 (bellmanT0 p q s₁ s₂ - t₀)) := hcont_t₀.tendsto.sub hψ_tendsto
    filter_upwards [hsub.eventually (Ioi_mem_nhds (sub_pos.mpr ht₀_lt))] with y hy
    linarith
  filter_upwards [hIoo_mem, h2, h3, h4, hψ_zero] with y hy_Ioo hy_reg hy_gt1 hy_lt_t₀ hy_Φ
  have hyD : (s₁, y) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hy_Ioo.1.le, hy_Ioo.2⟩
  exact (bellmanT_unique_of_interior hq hqp hyD hy_reg.le ⟨hy_gt1.le, hy_lt_t₀.le⟩
    (sub_eq_zero.mp hy_Φ)).symm

private lemma deriv_implicit_bellmanT_eq {p q s₁ s₂ : ℝ} {ψ : ℝ → ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) (hψ_diff : DifferentiableAt ℝ ψ s₂)
    (hψ_val : ψ s₂ = bellmanT p q s₁ s₂)
    (hψ_zero : ∀ᶠ y in 𝓝 s₂, bellmanGamma p q s₁ y (ψ y) - bellmanDelta p q s₁ y = 0) :
    deriv ψ s₂ =
      ((s₁ / s₂ ^ 2) *
          (bellmanF p q (bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂)) -
            (p - q) * bellmanA q s₂)) /
        ((p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
          bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂)) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  have ht_gt1 : 1 < bellmanT p q s₁ s₂ := bellmanT_gt_one hq hqp hsD
  have ht_ge1 : 1 ≤ bellmanT p q s₁ s₂ := ht_gt1.le
  have ht_pos : 0 < bellmanT p q s₁ s₂ := zero_lt_one.trans ht_gt1
  have hτ_mem : bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂) ∈ Ioo 0 1 :=
    bellmanTau_bellmanT_mem_Ioo hq hqp hsD hreg_pos
  have hΔ₁_pos : 0 < bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂) :=
    bellmanDelta1_pos hq hqp hsD ht_ge1 hτ_mem
      (bellmanT_eq_of_interior hq hqp hsD hreg_pos.le).2
  have hfac_ne : (p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
      bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂) ≠ 0 :=
    (mul_pos (mul_pos hpq (Real.rpow_pos_of_pos ht_pos _)) hΔ₁_pos).ne'
  have hd_curve := hasDerivAt_bellmanGamma_sub_bellmanDelta_s2 hq hqp hsD
    hψ_diff.hasDerivAt (by rw [hψ_val]; exact ht_ge1) (by rw [hψ_val]; exact hτ_mem)
  rw [hψ_val] at hd_curve
  have hd_zero :
      HasDerivAt (fun y ↦ bellmanGamma p q s₁ y (ψ y) - bellmanDelta p q s₁ y) 0 s₂ :=
    (hasDerivAt_const s₂ (0 : ℝ)).congr_of_eventuallyEq hψ_zero
  have hmul_eq : deriv ψ s₂ *
      ((p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
        bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂)) =
      (s₁ / s₂ ^ 2) *
        (bellmanF p q (bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂)) -
          (p - q) * bellmanA q s₂) :=
    sub_eq_zero.mp (hd_curve.unique hd_zero)
  exact eq_div_of_mul_eq hfac_ne hmul_eq

/-- Right-sided derivative of `bellmanT p q s₁` on `Ici s₂` at any point
`s₂ ∈ [s₁ ^ ((q - 1) / (p - 1)), 1)` in the strict interior regime
`0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem hasDerivWithinAt_bellmanT_Ici_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    HasDerivWithinAt (bellmanT p q s₁)
      (((s₁ / s₂ ^ 2) *
          (bellmanF p q (bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂)) -
            (p - q) * bellmanA q s₂)) /
        ((p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
          bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂))) (Ici s₂) s₂ := by
  obtain ⟨ψ, hψ_diff, hψ_val, hψ_zero, hev_within, _⟩ :=
    exists_implicit_bellmanT_of_pos hq hqp hs₁ hs₂ hreg_pos
  have hd_val := deriv_implicit_bellmanT_eq hq hqp hs₁ hs₂ hreg_pos hψ_diff hψ_val hψ_zero
  rw [← hd_val]
  exact hψ_diff.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hev_within hψ_val.symm

/-- Right-sided differentiability of `bellmanT p q s₁` on `Ici s₂` in the strict interior regime
`0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem differentiableWithinAt_bellmanT_Ici_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    DifferentiableWithinAt ℝ (bellmanT p q s₁) (Ici s₂) s₂ :=
  (hasDerivWithinAt_bellmanT_Ici_of_pos hq hqp hs₁ hs₂ hreg_pos).differentiableWithinAt

/-- Right-sided implicit differentiation identity `\eqref{eq:2p10}` on `Ici s₂` for
`s₂ ∈ [s₁ ^ ((q - 1) / (p - 1)), 1)` in the strict interior regime
`0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem derivWithin_bellmanT_mul_delta1_eq_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    derivWithin (bellmanT p q s₁) (Ici s₂) s₂ *
        ((p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
          bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂)) =
      (s₁ / s₂ ^ 2) *
        (bellmanF p q (bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂)) -
          (p - q) * bellmanA q s₂) := by
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hsD : (s₁, s₂) ∈ bellmanDomain p q :=
    (mem_bellmanDomain_iff hq hqp).mpr ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
  have ht_gt1 : 1 < bellmanT p q s₁ s₂ := bellmanT_gt_one hq hqp hsD
  have hτ_mem : bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂) ∈ Ioo 0 1 :=
    bellmanTau_bellmanT_mem_Ioo hq hqp hsD hreg_pos
  have hΔ₁_pos : 0 < bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂) :=
    bellmanDelta1_pos hq hqp hsD ht_gt1.le hτ_mem
      (bellmanT_eq_of_interior hq hqp hsD hreg_pos.le).2
  have hfac_ne : (p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
      bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂) ≠ 0 :=
    (mul_pos (mul_pos hpq (Real.rpow_pos_of_pos (zero_lt_one.trans ht_gt1) _)) hΔ₁_pos).ne'
  rw [(hasDerivWithinAt_bellmanT_Ici_of_pos hq hqp hs₁ hs₂ hreg_pos).derivWithin
    (uniqueDiffWithinAt_Ici s₂)]
  exact div_mul_cancel₀ _ hfac_ne

/-- Derivative of `s₂ ↦ bellmanT p q s₁ s₂` on `(s₁ ^ ((q - 1) / (p - 1)), 1)` in the strict
interior regime `0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem hasDerivAt_bellmanT_s2_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    HasDerivAt (bellmanT p q s₁)
      (((s₁ / s₂ ^ 2) *
          (bellmanF p q (bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂)) -
            (p - q) * bellmanA q s₂)) /
        ((p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
          bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂))) s₂ := by
  have hs₂_Ico : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 := ⟨hs₂.1.le, hs₂.2⟩
  obtain ⟨ψ, hψ_diff, hψ_val, hψ_zero, _, hev_nhds⟩ :=
    exists_implicit_bellmanT_of_pos hq hqp hs₁ hs₂_Ico hreg_pos
  have hd_val := deriv_implicit_bellmanT_eq hq hqp hs₁ hs₂_Ico hreg_pos hψ_diff hψ_val hψ_zero
  rw [← hd_val]
  exact hψ_diff.hasDerivAt.congr_of_eventuallyEq (hev_nhds hs₂.1)

/-- Differentiability of `s₂ ↦ bellmanT p q s₁ s₂` on `(s₁ ^ ((q - 1) / (p - 1)), 1)` in the
strict interior regime `0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem differentiableAt_bellmanT_s2_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    DifferentiableAt ℝ (bellmanT p q s₁) s₂ :=
  (hasDerivAt_bellmanT_s2_of_pos hq hqp hs₁ hs₂ hreg_pos).differentiableAt

/-- Implicit differentiation identity for `deriv (bellmanT p q s₁) s₂` on
`(s₁ ^ ((q - 1) / (p - 1)), 1)` in the strict interior regime
`0 < bellmanBoundaryDiff p q s₁ s₂`. -/
theorem deriv_bellmanT_mul_delta1_eq_of_pos {p q s₁ s₂ : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₁ : s₁ ∈ Ioo 0 1) (hs₂ : s₂ ∈ Ioo (s₁ ^ ((q - 1) / (p - 1))) 1)
    (hreg_pos : 0 < bellmanBoundaryDiff p q s₁ s₂) :
    deriv (bellmanT p q s₁) s₂ *
        ((p - q) * bellmanT p q s₁ s₂ ^ (p - q - 1) *
          bellmanDelta1 p q s₁ s₂ (bellmanT p q s₁ s₂)) =
      (s₁ / s₂ ^ 2) *
        (bellmanF p q (bellmanTau p q s₁ s₂ (bellmanT p q s₁ s₂)) -
          (p - q) * bellmanA q s₂) := by
  have hs₂_Ico : s₂ ∈ Ico (s₁ ^ ((q - 1) / (p - 1))) 1 := ⟨hs₂.1.le, hs₂.2⟩
  rw [(hasDerivAt_bellmanT_s2_of_pos hq hqp hs₁ hs₂ hreg_pos).deriv,
    ← (hasDerivWithinAt_bellmanT_Ici_of_pos hq hqp hs₁ hs₂_Ico hreg_pos).derivWithin
      (uniqueDiffWithinAt_Ici s₂)]
  exact derivWithin_bellmanT_mul_delta1_eq_of_pos hq hqp hs₁ hs₂_Ico hreg_pos

end Papers.arxiv_2501_14236
