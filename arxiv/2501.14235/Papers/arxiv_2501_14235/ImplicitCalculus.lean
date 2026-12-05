module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, "On a constant
   related to the Bellman function of three integral variables of the dyadic maximal operator:
   Part B", arXiv:2501.14235v1, https://arxiv.org/abs/2501.14235. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14235.ImplicitSolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Implicit Calculus: Continuity, Coefficients $\delta$ and $\gamma$, and Derivatives

This module establishes the continuity of `tBellman` and `bellmanTau` with respect to $s_1$ on
`InImplicitDomain`, defines the implicit-differentiation coefficients `deltaCoeff` ($\delta$) and
`gammaCoeff` ($\gamma$), proves positivity $\delta(s_1, s_2) > 0$, and derives the implicit
derivatives $\partial t / \partial s_1 = t \gamma / \delta$ and $\partial \tau / \partial s_1$.

## Main declarations

* `deltaCoeff`, `gammaCoeff`: the implicit differentiation coefficients $\delta(s_1, s_2)$ and
  $\gamma(s_1, s_2)$ from `eq:3p5` and `eq:3p6`.
* `deltaCoeff_pos`: strict positivity $\delta(s_1, s_2) > 0$ on `InImplicitDomain`.
* `gammaCoeff_eq_add`: equivalent form of $\gamma(s_1, s_2)$ from `eq:3p12`.
* `continuousAt_tBellman_s1`, `continuousOn_tBellman_s1`, `continuousAt_bellmanTau_s1`,
  `continuousAt_gammaCoeff_s1`: continuity with respect to $s_1$ on `InImplicitDomain`.
* `hasDerivAt_tBellman_s1`, `hasDerivAt_bellmanTau_s1`: the implicit differentiation formulas
  `eq:3p4` and `eq:3p3`.

## Source correspondence

Corresponds to Section 2 (`sec:3`, equations `eq:3p3`, `eq:3p4`, `eq:3p5`, `eq:3p6`, and `eq:3p12`,
lines 163–249 and 277–278) of `main.tex` (`arXiv:2501.14235v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_14235

/-! ### Auxiliary coefficients $\delta$ and $\gamma$ -/

/-- Implicit-differentiation denominator coefficient
$\delta(s_1, s_2) = \frac{1}{p(q-1)} \frac{(p-1)q \omega_q(\tau) - p(q-1)}{\omega_q(\tau) - 1}
\lambda(t) + (p - q) s_1 \alpha(s_2)$. -/
noncomputable def deltaCoeff (p q s₁ s₂ : ℝ) : ℝ :=
  let t := tBellman p q s₁ s₂
  let w := melasOmega q (bellmanTau p q s₁ s₂)
  (1 / (p * (q - 1))) * (((p - 1) * q * w - p * (q - 1)) / (w - 1)) *
    bellmanLambda p q s₁ s₂ t + (p - q) * s₁ * bellmanAlpha q s₂

/-- Definitional formula for `deltaCoeff`. -/
theorem deltaCoeff_def (p q s₁ s₂ : ℝ) :
    deltaCoeff p q s₁ s₂ =
      (1 / (p * (q - 1))) *
        (((p - 1) * q * melasOmega q (bellmanTau p q s₁ s₂) - p * (q - 1)) /
          (melasOmega q (bellmanTau p q s₁ s₂) - 1)) *
        bellmanLambda p q s₁ s₂ (tBellman p q s₁ s₂) + (p - q) * s₁ * bellmanAlpha q s₂ := by
  rfl

/-- Implicit-differentiation numerator coefficient
$\gamma(s_1, s_2) = \alpha(s_2) - \frac{1}{p(q-1)}
\frac{(p-1)q \omega_q(\tau) - p(q-1)}{\omega_q(\tau) - 1} (t^q / s_2 - 1)$. -/
noncomputable def gammaCoeff (p q s₁ s₂ : ℝ) : ℝ :=
  let t := tBellman p q s₁ s₂
  let w := melasOmega q (bellmanTau p q s₁ s₂)
  bellmanAlpha q s₂ -
    (1 / (p * (q - 1))) * (((p - 1) * q * w - p * (q - 1)) / (w - 1)) * (t ^ q / s₂ - 1)

/-- Definitional formula for `gammaCoeff`. -/
theorem gammaCoeff_def (p q s₁ s₂ : ℝ) :
    gammaCoeff p q s₁ s₂ =
      bellmanAlpha q s₂ -
        (1 / (p * (q - 1))) *
          (((p - 1) * q * melasOmega q (bellmanTau p q s₁ s₂) - p * (q - 1)) /
            (melasOmega q (bellmanTau p q s₁ s₂) - 1)) *
          ((tBellman p q s₁ s₂) ^ q / s₂ - 1) := by
  rfl

private lemma coeff_ratio_eq_add {p q w : ℝ} (hw : w ≠ 1) :
    ((p - 1) * q * w - p * (q - 1)) / (w - 1) = (p - 1) * q + (p - q) / (w - 1) := by
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  field_simp
  ring

/-- Equivalent decomposed form of `gammaCoeff` on `InImplicitDomain`. -/
theorem gammaCoeff_eq_add {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    gammaCoeff p q s₁ s₂ =
      bellmanAlpha q s₂ -
        (1 / (p * (q - 1))) * ((p - 1) * q + (p - q) / (melasOmega q (bellmanTau p q s₁ s₂) - 1)) *
          ((tBellman p q s₁ s₂) ^ q / s₂ - 1) := by
  obtain ⟨hq, hqp, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hτ_ioo : bellmanTau p q s₁ s₂ ∈ Set.Ioo 0 1 := by
    have hmem := bellmanTau_mem_Ioo h
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hmem.1, hmem.2⟩
  have hw1 : 1 < melasOmega q (bellmanTau p q s₁ s₂) := one_lt_melasOmega hq hτ_ioo
  rw [gammaCoeff_def, coeff_ratio_eq_add hw1.ne']

/-- Positivity $\delta(s_1, s_2) > 0$ on `InImplicitDomain`. -/
theorem deltaCoeff_pos {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    0 < deltaCoeff p q s₁ s₂ := by
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hp0 : 0 < p := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have hτ_ioo : bellmanTau p q s₁ s₂ ∈ Set.Ioo 0 1 := by
    have hmem := bellmanTau_mem_Ioo h
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hmem.1, hmem.2⟩
  have hw1 : 1 < melasOmega q (bellmanTau p q s₁ s₂) := one_lt_melasOmega hq hτ_ioo
  have hnum : 0 < (p - 1) * q * melasOmega q (bellmanTau p q s₁ s₂) - p * (q - 1) := by
    have hid : (p - 1) * q * melasOmega q (bellmanTau p q s₁ s₂) - p * (q - 1) =
        (p - 1) * q * (melasOmega q (bellmanTau p q s₁ s₂) - 1) + (p - q) := by ring
    rw [hid]
    have hp1q : 0 < (p - 1) * q := by nlinarith
    have hw_sub : 0 < melasOmega q (bellmanTau p q s₁ s₂) - 1 := sub_pos.mpr hw1
    positivity
  have hden : 0 < melasOmega q (bellmanTau p q s₁ s₂) - 1 := sub_pos.mpr hw1
  have hlam : 0 < bellmanLambda p q s₁ s₂ (tBellman p q s₁ s₂) :=
    bellmanLambda_pos h.inHalfDomain (one_lt_tBellman h).le
  have hα : 0 < bellmanAlpha q s₂ := bellmanAlpha_pos hq ⟨hs₂0, hs₂1⟩
  rw [deltaCoeff_def]
  positivity

/-! ### Continuity of $t(s_1, s_2)$, $\tau(s_1, s_2)$, and $\gamma(s_1, s_2)$ in $s_1$ -/

private lemma inImplicitDomain_nhds_s1 {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    {u | InImplicitDomain p q u s₂} ∈ nhds s₁ := by
  obtain ⟨hq, hqp, hs₂0, hs₂1, hs₁0, hs₁min⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  refine Filter.mem_of_superset (Ioo_mem_nhds hs₁0 hs₁min) ?_
  intro u hu
  exact (inImplicitDomain_iff p q u s₂).mpr ⟨hq, hqp, hs₂0, hs₂1, hu.1, hu.2⟩

private lemma inHalfDomain_nhds_s1 {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    {u | InHalfDomain p q u s₂} ∈ nhds s₁ :=
  Filter.mem_of_superset (inImplicitDomain_nhds_s1 h) fun _ hu ↦ hu.inHalfDomain

private lemma continuousAt_bellmanImplicitLHS_s1 {p q s₁ s₂ t : ℝ}
    (h : InImplicitDomain p q s₁ s₂) (ht : t ∈ Set.Ioo 1 (bellmanTMax p q s₁ s₂)) :
    ContinuousAt (fun u ↦ bellmanImplicitLHS p q u s₂ t) s₁ := by
  obtain ⟨hq, hqp, hs₂0, _, _, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hhalf := h.inHalfDomain
  have hfun : (fun u ↦ bellmanImplicitLHS p q u s₂ t) = fun u ↦
      q * (p * (melasOmega q (bellmanTauVal p q u s₂ t)) ^ (q - 1) -
        (p - 1) * (melasOmega q (bellmanTauVal p q u s₂ t)) ^ q) *
        (t ^ (p - q) - u / s₂) :=
    funext fun u ↦ bellmanImplicitLHS_def p q u s₂ t
  rw [hfun]
  have hτ_cont : ContinuousAt (fun u ↦ bellmanTauVal p q u s₂ t) s₁ := by
    have hτ_fun : (fun u ↦ bellmanTauVal p q u s₂ t) = fun u ↦
        ((p - q) / p) * ((t ^ p - u) / (t ^ (p - q) - u / s₂)) :=
      funext fun u ↦ bellmanTauVal_def p q u s₂ t
    rw [hτ_fun]
    refine ContinuousAt.const_mul ?_ ((p - q) / p)
    refine ContinuousAt.div (continuousAt_const.sub continuousAt_id)
      (continuousAt_const.sub (continuousAt_id.div_const s₂)) ?_
    exact (t_rpow_sub_s1_div_s2_pos hhalf ht.1.le).ne'
  have hτ_ioo : bellmanTauVal p q s₁ s₂ t ∈ Set.Ioo 0 1 :=
    bellmanTauVal_mem_Ioo_of_mem_Ico hhalf ⟨ht.1.le, ht.2⟩
  have hω_base : ContinuousAt (melasOmega q) (bellmanTauVal p q s₁ s₂ t) :=
    (continuousOn_melasOmega hq).continuousAt (Icc_mem_nhds hτ_ioo.1 hτ_ioo.2)
  have hω_cont : ContinuousAt (fun u ↦ melasOmega q (bellmanTauVal p q u s₂ t)) s₁ :=
    hω_base.comp (f := fun u ↦ bellmanTauVal p q u s₂ t) hτ_cont
  have hpow1 : ContinuousAt (fun u ↦ (melasOmega q (bellmanTauVal p q u s₂ t)) ^ (q - 1)) s₁ :=
    (ContinuousAt.rpow_const hω_cont (Or.inr (by linarith)))
  have hpow2 : ContinuousAt (fun u ↦ (melasOmega q (bellmanTauVal p q u s₂ t)) ^ q) s₁ :=
    (ContinuousAt.rpow_const hω_cont (Or.inr (by linarith)))
  have hden : ContinuousAt (fun u ↦ t ^ (p - q) - u / s₂) s₁ :=
    continuousAt_const.sub (continuousAt_id.div_const s₂)
  exact (((hpow1.const_mul p).sub (hpow2.const_mul (p - 1))).const_mul q).mul hden

private lemma continuousAt_bellmanImplicitRHS_s1 (p q s₁ s₂ : ℝ) :
    ContinuousAt (fun u ↦ bellmanImplicitRHS p q u s₂) s₁ := by
  have hfun : (fun u ↦ bellmanImplicitRHS p q u s₂) =
      fun u ↦ (p - q) * u * bellmanAlpha q s₂ :=
    funext fun u ↦ bellmanImplicitRHS_def p q u s₂
  rw [hfun]
  exact ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)

/-- Continuity of $s_1 \mapsto t(s_1, s_2)$ at any point of `InImplicitDomain`. -/
theorem continuousAt_tBellman_s1 {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    ContinuousAt (fun u ↦ tBellman p q u s₂) s₁ := by
  obtain ⟨hq, hqp, hs₂0, hs₂1, _, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  rw [Metric.continuousAt_iff]
  intro ε hε
  let t₀ := tBellman p q s₁ s₂
  have ht₀_ioo : t₀ ∈ Set.Ioo 1 (bellmanTMax p q s₁ s₂) := (tBellman_spec h).1
  let η : ℝ := min (ε / 2) (min ((t₀ - 1) / 2) ((bellmanTMax p q s₁ s₂ - t₀) / 2))
  have hη : 0 < η := lt_min (half_pos hε) (lt_min (half_pos (sub_pos.mpr ht₀_ioo.1))
    (half_pos (sub_pos.mpr ht₀_ioo.2)))
  let t₁ := t₀ - η
  let t₂ := t₀ + η
  have ht₁_ioo : t₁ ∈ Set.Ioo 1 (bellmanTMax p q s₁ s₂) := by
    have hη_le1 : η ≤ (t₀ - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_le2 : η ≤ (bellmanTMax p q s₁ s₂ - t₀) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have ht₂_ioo : t₂ ∈ Set.Ioo 1 (bellmanTMax p q s₁ s₂) := by
    have hη_le1 : η ≤ (t₀ - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_le2 : η ≤ (bellmanTMax p q s₁ s₂ - t₀) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hlhs_lt : bellmanImplicitLHS p q s₁ s₂ t₁ < bellmanImplicitRHS p q s₁ s₂ :=
    (tBellman_gt_iff_lhs_lt_rhs h ⟨ht₁_ioo.1.le, ht₁_ioo.2.le⟩).mp (by dsimp [t₁]; linarith)
  have hrhs_lt : bellmanImplicitRHS p q s₁ s₂ < bellmanImplicitLHS p q s₁ s₂ t₂ :=
    (tBellman_lt_iff_rhs_lt_lhs h ⟨ht₂_ioo.1.le, ht₂_ioo.2.le⟩).mp (by dsimp [t₂]; linarith)
  have htmax_cont : ContinuousAt (fun u ↦ bellmanTMax p q u s₂) s₁ :=
    (continuousOn_bellmanTMax_s1 hq hqp hs₂0 hs₂1).continuousAt (inHalfDomain_nhds_s1 h)
  have hev_dom : ∀ᶠ u in nhds s₁, InImplicitDomain p q u s₂ := inImplicitDomain_nhds_s1 h
  have hev_tmax : ∀ᶠ u in nhds s₁, t₂ < bellmanTMax p q u s₂ :=
    htmax_cont.eventually (Ioi_mem_nhds ht₂_ioo.2)
  have hev_lt : ∀ᶠ u in nhds s₁,
      bellmanImplicitLHS p q u s₂ t₁ < bellmanImplicitRHS p q u s₂ := by
    have hc := (continuousAt_bellmanImplicitLHS_s1 h ht₁_ioo).sub
      (continuousAt_bellmanImplicitRHS_s1 p q s₁ s₂)
    exact (hc.eventually (Iio_mem_nhds (sub_neg.mpr hlhs_lt))).mono fun u hu ↦ sub_neg.mp hu
  have hev_gt : ∀ᶠ u in nhds s₁,
      bellmanImplicitRHS p q u s₂ < bellmanImplicitLHS p q u s₂ t₂ := by
    have hc := (continuousAt_bellmanImplicitRHS_s1 p q s₁ s₂).sub
      (continuousAt_bellmanImplicitLHS_s1 h ht₂_ioo)
    exact (hc.eventually (Iio_mem_nhds (sub_neg.mpr hrhs_lt))).mono fun u hu ↦ sub_neg.mp hu
  have hall : ∀ᶠ u in nhds s₁,
      InImplicitDomain p q u s₂ ∧ t₂ < bellmanTMax p q u s₂ ∧
        bellmanImplicitLHS p q u s₂ t₁ < bellmanImplicitRHS p q u s₂ ∧
        bellmanImplicitRHS p q u s₂ < bellmanImplicitLHS p q u s₂ t₂ :=
    hev_dom.and (hev_tmax.and (hev_lt.and hev_gt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ, hδ, fun {u} hu_dist ↦ ?_⟩
  obtain ⟨hu_dom, hu_tmax, hu_lt, hu_gt⟩ := hball hu_dist
  have ht₁_mem : t₁ ∈ Set.Icc 1 (bellmanTMax p q u s₂) :=
    ⟨ht₁_ioo.1.le, (by linarith : t₁ ≤ t₂).trans hu_tmax.le⟩
  have ht₂_mem : t₂ ∈ Set.Icc 1 (bellmanTMax p q u s₂) :=
    ⟨ht₂_ioo.1.le, hu_tmax.le⟩
  have h1 : t₁ < tBellman p q u s₂ := (tBellman_gt_iff_lhs_lt_rhs hu_dom ht₁_mem).mpr hu_lt
  have h2 : tBellman p q u s₂ < t₂ := (tBellman_lt_iff_rhs_lt_lhs hu_dom ht₂_mem).mpr hu_gt
  have hη_le : η ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [t₁, t₂] at h1 h2 <;> linarith

/-- Continuity of $s_1 \mapsto t(s_1, s_2)$ on `{s₁ | InImplicitDomain p q s₁ s₂}`. -/
theorem continuousOn_tBellman_s1 (p q s₂ : ℝ) :
    ContinuousOn (fun s₁ ↦ tBellman p q s₁ s₂) {s₁ | InImplicitDomain p q s₁ s₂} :=
  fun _ hs₁ ↦ (continuousAt_tBellman_s1 hs₁).continuousWithinAt

/-- Continuity of $s_1 \mapsto \tau(s_1, s_2)$ at any point of `InImplicitDomain`. -/
theorem continuousAt_bellmanTau_s1 {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    ContinuousAt (fun u ↦ bellmanTau p q u s₂) s₁ := by
  obtain ⟨_, hqp, hs₂0, _, _, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hhalf := h.inHalfDomain
  have ht₀1 : 1 < tBellman p q s₁ s₂ := one_lt_tBellman h
  have ht₀_pos : 0 < tBellman p q s₁ s₂ := lt_trans zero_lt_one ht₀1
  have ht_cont := continuousAt_tBellman_s1 h
  have hfun : (fun u ↦ bellmanTau p q u s₂) = fun u ↦
      ((p - q) / p) * (((tBellman p q u s₂) ^ p - u) /
        ((tBellman p q u s₂) ^ (p - q) - u / s₂)) :=
    funext fun u ↦ by rw [bellmanTau_def, bellmanTauVal_def]
  rw [hfun]
  have hp1 : ContinuousAt (fun u ↦ (tBellman p q u s₂) ^ p) s₁ :=
    ht_cont.rpow_const (Or.inl ht₀_pos.ne')
  have hp2 : ContinuousAt (fun u ↦ (tBellman p q u s₂) ^ (p - q)) s₁ :=
    ht_cont.rpow_const (Or.inl ht₀_pos.ne')
  have hden_ne : (tBellman p q s₁ s₂) ^ (p - q) - s₁ / s₂ ≠ 0 :=
    (t_rpow_sub_s1_div_s2_pos hhalf ht₀1.le).ne'
  exact ((hp1.sub continuousAt_id).div (hp2.sub (continuousAt_id.div_const s₂)) hden_ne).const_mul
    ((p - q) / p)

/-- Continuity of $s_1 \mapsto \gamma(s_1, s_2)$ at any point of `InImplicitDomain`. -/
theorem continuousAt_gammaCoeff_s1 {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    ContinuousAt (fun u ↦ gammaCoeff p q u s₂) s₁ := by
  obtain ⟨hq, hqp, hs₂0, _, _, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hfun : (fun u ↦ gammaCoeff p q u s₂) = fun u ↦
      bellmanAlpha q s₂ -
        (1 / (p * (q - 1))) *
          (((p - 1) * q * melasOmega q (bellmanTau p q u s₂) - p * (q - 1)) /
            (melasOmega q (bellmanTau p q u s₂) - 1)) *
          ((tBellman p q u s₂) ^ q / s₂ - 1) :=
    funext fun u ↦ gammaCoeff_def p q u s₂
  rw [hfun]
  have hτ_ioo : bellmanTau p q s₁ s₂ ∈ Set.Ioo 0 1 := by
    have hmem := bellmanTau_mem_Ioo h
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hmem.1, hmem.2⟩
  have hω_base : ContinuousAt (melasOmega q) (bellmanTau p q s₁ s₂) :=
    (continuousOn_melasOmega hq).continuousAt (Icc_mem_nhds hτ_ioo.1 hτ_ioo.2)
  have hω_cont : ContinuousAt (fun u ↦ melasOmega q (bellmanTau p q u s₂)) s₁ :=
    hω_base.comp (f := fun u ↦ bellmanTau p q u s₂) (continuousAt_bellmanTau_s1 h)
  have hw_sub_ne : melasOmega q (bellmanTau p q s₁ s₂) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_melasOmega hq hτ_ioo)).ne'
  have hratio_cont : ContinuousAt
      (fun u ↦ ((p - 1) * q * melasOmega q (bellmanTau p q u s₂) - p * (q - 1)) /
        (melasOmega q (bellmanTau p q u s₂) - 1)) s₁ :=
    (((hω_cont.const_mul ((p - 1) * q)).sub continuousAt_const).div
      (hω_cont.sub continuousAt_const) hw_sub_ne)
  have ht_pos : 0 < tBellman p q s₁ s₂ := lt_trans zero_lt_one (one_lt_tBellman h)
  have htq_cont : ContinuousAt (fun u ↦ (tBellman p q u s₂) ^ q / s₂ - 1) s₁ :=
    (((continuousAt_tBellman_s1 h).rpow_const (Or.inl ht_pos.ne')).div_const s₂).sub
      continuousAt_const
  exact continuousAt_const.sub ((hratio_cont.const_mul (1 / (p * (q - 1)))).mul htq_cont)

/-! ### Implicit differentiation formulas -/

private lemma hasDerivAt_of_implicit_fderiv {Φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {u₀ a b : ℝ}
    (hb : b ≠ 0) (hcont : ContinuousAt f u₀) (heq : ∀ᶠ u in nhds u₀, Φ (u, f u) = 0)
    (hΦ : HasFDerivAt Φ
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, f u₀)) :
    HasDerivAt f (-a / b) u₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  let K : ℝ := (|a| + |b| / 2) / (|b| / 2)
  have hK : 0 < K := div_pos (add_pos_of_nonneg_of_pos (abs_nonneg a) (half_pos hb_pos))
    (half_pos hb_pos)
  let η : ℝ := min (|b| / 2) (c * |b| / (1 + K))
  have hη : 0 < η := lt_min (half_pos hb_pos) (div_pos (mul_pos hc hb_pos) (by linarith))
  have hlittle := Asymptotics.isLittleO_iff.mp hΦ.isLittleO hη
  have hcomp_cont : ContinuousAt (fun u ↦ (u, f u)) u₀ := continuousAt_id.prodMk hcont
  have hev_little : ∀ᶠ u in nhds u₀,
      ‖Φ (u, f u) - Φ (u₀, f u₀) -
        (a * (u - u₀) + b * (f u - f u₀))‖ ≤ η * ‖(u, f u) - (u₀, f u₀)‖ :=
    (hcomp_cont.eventually hlittle).mono fun u hu ↦ by
      simpa [smul_eq_mul] using hu
  have hΦ₀ : Φ (u₀, f u₀) = 0 := heq.self_of_nhds
  refine (heq.and hev_little).mono fun u hu ↦ ?_
  obtain ⟨hΦu, hbound⟩ := hu
  have hnorm : ‖(u, f u) - (u₀, f u₀)‖ ≤ |u - u₀| + |f u - f u₀| := by
    rw [Prod.sub_def, Prod.norm_def]
    exact max_le (by linarith [abs_nonneg (f u - f u₀), Real.norm_eq_abs (u - u₀)])
      (by linarith [abs_nonneg (u - u₀), Real.norm_eq_abs (f u - f u₀)])
  have hlin_le : |a * (u - u₀) + b * (f u - f u₀)| ≤ η * (|u - u₀| + |f u - f u₀|) := by
    have h1 : ‖Φ (u, f u) - Φ (u₀, f u₀) - (a * (u - u₀) + b * (f u - f u₀))‖ =
        |a * (u - u₀) + b * (f u - f u₀)| := by
      rw [hΦu, hΦ₀, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs]
    rw [← h1]
    exact hbound.trans (mul_le_mul_of_nonneg_left hnorm hη.le)
  have hη_le1 : η ≤ |b| / 2 := min_le_left _ _
  have hη_le2 : η ≤ c * |b| / (1 + K) := min_le_right _ _
  have htri : |b| * |f u - f u₀| - |a| * |u - u₀| ≤ |a * (u - u₀) + b * (f u - f u₀)| := by
    have h1 : |b * (f u - f u₀)| - |a * (u - u₀)| ≤ |b * (f u - f u₀) + a * (u - u₀)| := by
      have hsub := abs_sub_abs_le_abs_sub (b * (f u - f u₀)) (-(a * (u - u₀)))
      simpa [sub_neg_eq_add, abs_neg] using hsub
    simpa only [abs_mul, add_comm (a * (u - u₀))] using h1
  have hfv_le : |f u - f u₀| ≤ K * |u - u₀| := by
    have hmul1 : η * |f u - f u₀| ≤ (|b| / 2) * |f u - f u₀| :=
      mul_le_mul_of_nonneg_right hη_le1 (abs_nonneg _)
    have hmul2 : η * |u - u₀| ≤ (|b| / 2) * |u - u₀| :=
      mul_le_mul_of_nonneg_right hη_le1 (abs_nonneg _)
    have h2 : (|b| / 2) * |f u - f u₀| ≤ (|a| + |b| / 2) * |u - u₀| := by
      linarith
    rw [← le_div_iff₀' (half_pos hb_pos)] at h2
    calc
      |f u - f u₀| ≤ ((|a| + |b| / 2) * |u - u₀|) / (|b| / 2) := h2
      _ = K * |u - u₀| := by dsimp [K]; ring
  have hdiff_id : |b| * |f u - f u₀ - (u - u₀) • (-a / b)| =
      |a * (u - u₀) + b * (f u - f u₀)| := by
    rw [← abs_mul]
    congr 1
    rw [smul_eq_mul]
    field_simp [hb]
    ring
  have hres : |b| * |f u - f u₀ - (u - u₀) • (-a / b)| ≤ η * (1 + K) * |u - u₀| := by
    rw [hdiff_id]
    calc
      |a * (u - u₀) + b * (f u - f u₀)| ≤ η * (|u - u₀| + |f u - f u₀|) := hlin_le
      _ ≤ η * (|u - u₀| + K * |u - u₀|) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hfv_le _) hη.le
      _ = η * (1 + K) * |u - u₀| := by ring
  have hηK : η * (1 + K) ≤ c * |b| := by
    have h1 : 0 < 1 + K := by linarith
    exact (le_div_iff₀ h1).mp hη_le2
  have hfinal : |b| * ‖f u - f u₀ - (u - u₀) • (-a / b)‖ ≤ (c * |b|) * ‖u - u₀‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hres.trans (mul_le_mul_of_nonneg_right hηK (abs_nonneg _))
  rw [show (c * |b|) * ‖u - u₀‖ = |b| * (c * ‖u - u₀‖) by ring] at hfinal
  exact le_of_mul_le_mul_left hfinal hb_pos

private lemma hasFDerivAt_bellmanTauVal {p q s₁ s₂ t : ℝ} (hq : 1 < q) (hqp : q < p)
    (hs₂ : 0 < s₂) (ht : 1 < t) (hden : 0 < t ^ (p - q) - s₁ / s₂) :
    let dτ₁ := ((p - q) / p) * (t ^ p / s₂ - t ^ (p - q)) / (t ^ (p - q) - s₁ / s₂) ^ 2
    let dτ₂ := ((p - q) / p) * t ^ (p - q - 1) * bellmanLambda p q s₁ s₂ t /
      (t ^ (p - q) - s₁ / s₂) ^ 2
    HasFDerivAt (fun x : ℝ × ℝ ↦ bellmanTauVal p q x.1 s₂ x.2)
      (dτ₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + dτ₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s₁, t) := by
  intro dτ₁ dτ₂
  have hp0 : p ≠ 0 := by linarith
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne'
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hfst : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s₁, t) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s₁, t) :=
    hasFDerivAt_snd
  have htp : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ p)
      ((p * t ^ (p - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s₁, t) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    exact h1.comp_hasFDerivAt (s₁, t) hsnd
  have htpq : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ (p - q))
      (((p - q) * t ^ (p - q - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s₁, t) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (p - q)) ((p - q) * t ^ (p - q - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    exact h1.comp_hasFDerivAt (s₁, t) hsnd
  have hnum : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ p - x.1)
      ((p * t ^ (p - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
      (s₁, t) :=
    htp.sub hfst
  have hdiv_u : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 / s₂)
      ((s₂⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s₁, t) := by
    convert hfst.const_mul (s₂⁻¹) using 1
    ext x
    simp [div_eq_inv_mul]
  have hden_f : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ (p - q) - x.1 / s₂)
      (((p - q) * t ^ (p - q - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (s₂⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s₁, t) :=
    htpq.sub hdiv_u
  have hinv_f := (hasDerivAt_inv hden.ne').comp_hasFDerivAt (s₁, t) hden_f
  have hq_f := (hnum.mul hinv_f).const_mul ((p - q) / p)
  have hfun : (fun x : ℝ × ℝ ↦ bellmanTauVal p q x.1 s₂ x.2) =
      fun x : ℝ × ℝ ↦ ((p - q) / p) * ((x.2 ^ p - x.1) / (x.2 ^ (p - q) - x.1 / s₂)) :=
    funext fun x ↦ bellmanTauVal_def p q x.1 s₂ x.2
  rw [hfun]
  convert hq_f using 1
  · ext x
    simp [Function.comp_def, div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    rintro ⟨dx, dy⟩
    have hpow1 : t ^ (p - 1) = t ^ (p - q - 1) * t ^ q := by
      rw [← Real.rpow_add ht0]
      ring_nf
    have hpow2 : t ^ q * t ^ (p - q) = t ^ p := by
      rw [← Real.rpow_add ht0]
      ring_nf
    have hden_ne : t ^ (p - q) - s₁ / s₂ ≠ 0 := hden.ne'
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    dsimp [dτ₁, dτ₂]
    rw [bellmanLambda_def, hpow1]
    field_simp
    congr 1
    linear_combination -p * s₂ * t ^ (p - q - 1) * dy * hpow2

/-- Implicit derivative $\partial t / \partial s_1 = t \gamma(s_1, s_2) / \delta(s_1, s_2)$ on
`InImplicitDomain`. -/
theorem hasDerivAt_tBellman_s1 {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    HasDerivAt (fun u ↦ tBellman p q u s₂)
      (tBellman p q s₁ s₂ * gammaCoeff p q s₁ s₂ / deltaCoeff p q s₁ s₂) s₁ := by
  obtain ⟨hq, hqp, hs₂0, hs₂1, _, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have hhalf := h.inHalfDomain
  let t₀ := tBellman p q s₁ s₂
  have ht₀_ioo : t₀ ∈ Set.Ioo 1 (bellmanTMax p q s₁ s₂) := (tBellman_spec h).1
  have ht₀1 : 1 < t₀ := ht₀_ioo.1
  have ht₀_pos : 0 < t₀ := lt_trans zero_lt_one ht₀1
  have hden : 0 < t₀ ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos hhalf ht₀1.le
  have hτ_ioo : bellmanTau p q s₁ s₂ ∈ Set.Ioo 0 1 := by
    have hmem := bellmanTau_mem_Ioo h
    exact ⟨(melasH_endpoint_mem_Ioo hq hqp).1.trans hmem.1, hmem.2⟩
  let w := melasOmega q (bellmanTau p q s₁ s₂)
  have hw_ioo : w ∈ Set.Ioo 1 (q / (q - 1)) := melasOmega_mem_Ioo hq hτ_ioo
  have hw0 : 0 < w := lt_trans zero_lt_one hw_ioo.1
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpq : 0 < p - q := sub_pos.mpr hqp
  let Φ : ℝ × ℝ → ℝ := fun x ↦ bellmanImplicitLHS p q x.1 s₂ x.2 - bellmanImplicitRHS p q x.1 s₂
  let g : ℝ → ℝ := fun v ↦ p * v ^ (q - 1) - (p - 1) * v ^ q
  have hg_deriv : HasDerivAt g (w ^ (q - 2) * (p * (q - 1) - (p - 1) * q * w)) w := by
    have h1 : HasDerivAt (fun v : ℝ ↦ v ^ (q - 1)) ((q - 1) * w ^ (q - 1 - 1)) w :=
      Real.hasDerivAt_rpow_const (Or.inl hw0.ne')
    have h2 : HasDerivAt (fun v : ℝ ↦ v ^ q) (q * w ^ (q - 1)) w :=
      Real.hasDerivAt_rpow_const (Or.inr hq.le)
    have hpow : w ^ (q - 1) = w ^ (q - 2) * w := by
      conv_lhs => rw [show q - 1 = (q - 2) + 1 by ring]
      rw [Real.rpow_add hw0, Real.rpow_one]
    convert (h1.const_mul p).sub (h2.const_mul (p - 1)) using 1
    rw [show q - 1 - 1 = q - 2 by ring, hpow]
    ring
  have hω_deriv : HasDerivAt (melasOmega q)
      (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) (bellmanTau p q s₁ s₂) :=
    hasDerivAt_melasOmega hq hτ_ioo
  have hgω_deriv : HasDerivAt (fun τ ↦ g (melasOmega q τ))
      ((1 / (q * (q - 1))) * (((p - 1) * q * w - p * (q - 1)) / (w - 1)))
      (bellmanTauVal p q s₁ s₂ t₀) := by
    have hcomp := hg_deriv.comp (bellmanTau p q s₁ s₂) hω_deriv
    rw [bellmanTau_def] at hcomp
    have hd_eq :
        ((1 / (q * (q - 1))) * (((p - 1) * q * w - p * (q - 1)) / (w - 1))) =
          (w ^ (q - 2) * (p * (q - 1) - (p - 1) * q * w)) *
            (1 / (q * (q - 1) * w ^ (q - 2) * (1 - w))) := by
      have hw_ne : w ≠ 0 := hw0.ne'
      have h1w_ne : 1 - w ≠ 0 := (sub_neg.mpr hw_ioo.1).ne
      have hw1_ne : w - 1 ≠ 0 := (sub_pos.mpr hw_ioo.1).ne'
      have hpow_ne : w ^ (q - 2) ≠ 0 := (Real.rpow_pos_of_pos hw0 _).ne'
      have hq0_ne : q ≠ 0 := hq0.ne'
      have hq1_ne : q - 1 ≠ 0 := hq1.ne'
      field_simp
      ring
    rw [hd_eq]
    exact hcomp
  have hτ_fderiv := hasFDerivAt_bellmanTauVal hq hqp hs₂0 ht₀1 hden
  have hgω_fderiv := hgω_deriv.comp_hasFDerivAt (s₁, t₀) hτ_fderiv
  have hfst : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s₁, t₀) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s₁, t₀) :=
    hasFDerivAt_snd
  have hdiv_u : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 / s₂)
      ((s₂⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s₁, t₀) := by
    convert hfst.const_mul (s₂⁻¹) using 1
    ext x
    simp [div_eq_inv_mul]
  have htpq_fderiv : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ (p - q))
      (((p - q) * t₀ ^ (p - q - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s₁, t₀) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (p - q)) ((p - q) * t₀ ^ (p - q - 1)) t₀ :=
      Real.hasDerivAt_rpow_const (Or.inl ht₀_pos.ne')
    exact h1.comp_hasFDerivAt (s₁, t₀) hsnd
  have hdiff_fderiv : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 ^ (p - q) - x.1 / s₂)
      (((p - q) * t₀ ^ (p - q - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (s₂⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s₁, t₀) :=
    htpq_fderiv.sub hdiv_u
  have hrhs_fderiv : HasFDerivAt (fun x : ℝ × ℝ ↦ bellmanImplicitRHS p q x.1 s₂)
      (((p - q) * bellmanAlpha q s₂) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s₁, t₀) := by
    have hfun : (fun x : ℝ × ℝ ↦ bellmanImplicitRHS p q x.1 s₂) =
        fun x ↦ ((p - q) * bellmanAlpha q s₂) * x.1 :=
      funext fun x ↦ by rw [bellmanImplicitRHS_def]; ring
    rw [hfun]
    exact hfst.const_mul ((p - q) * bellmanAlpha q s₂)
  have hlhs_fderiv := ((hgω_fderiv.const_mul q).mul hdiff_fderiv).sub hrhs_fderiv
  let c₀ : ℝ := (p - q) / (t₀ ^ (p - q) - s₁ / s₂)
  let a : ℝ := -(c₀ * t₀ ^ (p - q) * gammaCoeff p q s₁ s₂)
  let b : ℝ := c₀ * t₀ ^ (p - q - 1) * deltaCoeff p q s₁ s₂
  have hΦ_eq : Φ = fun x ↦
      q * g (melasOmega q (bellmanTauVal p q x.1 s₂ x.2)) * (x.2 ^ (p - q) - x.1 / s₂) -
        bellmanImplicitRHS p q x.1 s₂ := by
    ext x
    dsimp [Φ, g]
    rw [bellmanImplicitLHS_def]
  have heq_tBellman : bellmanImplicitEq p q s₁ s₂ t₀ := bellmanImplicitEq_tBellman h
  rw [bellmanImplicitEq_iff, bellmanImplicitLHS_def, bellmanImplicitRHS_def] at heq_tBellman
  have hΦ_fderiv : HasFDerivAt Φ
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (s₁, t₀) := by
    rw [hΦ_eq]
    convert hlhs_fderiv using 1
    · ext ⟨dx, dy⟩
      rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨dx, dy⟩
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      dsimp only [Function.comp_def]
      have hgw_eval : g (melasOmega q (bellmanTauVal p q s₁ s₂ t₀)) =
          ((p - q) * s₁ * bellmanAlpha q s₂) / (q * (t₀ ^ (p - q) - s₁ / s₂)) := by
        rw [eq_div_iff (mul_ne_zero hq0.ne' hden.ne')]
        dsimp [g]
        linarith [heq_tBellman]
      rw [hgw_eval]
      change _ = _
      have hp_ne : p ≠ 0 := hp0.ne'
      have hq_ne : q ≠ 0 := hq0.ne'
      have hq1_ne : q - 1 ≠ 0 := hq1.ne'
      have hs₂_ne : s₂ ≠ 0 := hs₂0.ne'
      have hden_ne : t₀ ^ (p - q) - s₁ / s₂ ≠ 0 := hden.ne'
      have hden2 : t₀ ^ (p - q) * s₂ - s₁ ≠ 0 :=
        (sub_pos.mpr ((div_lt_iff₀ hs₂0).mp (sub_pos.mp hden))).ne'
      have hw1_ne : w - 1 ≠ 0 := (sub_pos.mpr hw_ioo.1).ne'
      have ht0_pow : t₀ ^ (p - q) = t₀ ^ (p - q - 1) * t₀ := by
        conv_lhs => rw [show p - q = (p - q - 1) + 1 by ring]
        rw [Real.rpow_add ht₀_pos, Real.rpow_one]
      have htp1 : t₀ ^ (p - q) * t₀ ^ q = t₀ ^ p := by
        rw [← Real.rpow_add ht₀_pos]
        ring_nf
      have ht₀_eq : tBellman p q s₁ s₂ = t₀ := rfl
      have hw_eq : melasOmega q (bellmanTau p q s₁ s₂) = w := rfl
      have ha_eq :
          a = q * (((p - q) * s₁ * bellmanAlpha q s₂) / (q * (t₀ ^ (p - q) - s₁ / s₂))) *
                (-s₂⁻¹) +
              (t₀ ^ (p - q) - s₁ / s₂) *
                (q * (1 / (q * (q - 1)) * (((p - 1) * q * w - p * (q - 1)) / (w - 1)) *
                  ((p - q) / p * (t₀ ^ p / s₂ - t₀ ^ (p - q)) /
                    (t₀ ^ (p - q) - s₁ / s₂) ^ 2))) -
              (p - q) * bellmanAlpha q s₂ := by
        dsimp [a, c₀]
        rw [gammaCoeff_def, ht₀_eq, hw_eq, ← htp1]
        field_simp
        ring
      have hb_eq :
          b = q * (((p - q) * s₁ * bellmanAlpha q s₂) / (q * (t₀ ^ (p - q) - s₁ / s₂))) *
                ((p - q) * t₀ ^ (p - q - 1)) +
              (t₀ ^ (p - q) - s₁ / s₂) *
                (q * (1 / (q * (q - 1)) * (((p - 1) * q * w - p * (q - 1)) / (w - 1)) *
                  ((p - q) / p * t₀ ^ (p - q - 1) * bellmanLambda p q s₁ s₂ t₀ /
                    (t₀ ^ (p - q) - s₁ / s₂) ^ 2))) := by
        dsimp [b, c₀]
        rw [deltaCoeff_def, ht₀_eq, hw_eq]
        field_simp
        ring
      rw [ha_eq, hb_eq]
      ring
  have hb_ne : b ≠ 0 := by
    have hc₀_pos : 0 < c₀ := div_pos hpq hden
    have hδ_pos : 0 < deltaCoeff p q s₁ s₂ := deltaCoeff_pos h
    exact (mul_pos (mul_pos hc₀_pos (Real.rpow_pos_of_pos ht₀_pos _)) hδ_pos).ne'
  have hev_eq : ∀ᶠ u in nhds s₁, Φ (u, tBellman p q u s₂) = 0 := by
    refine Filter.eventually_of_mem (inImplicitDomain_nhds_s1 h) fun u hu ↦ ?_
    dsimp [Φ]
    exact sub_eq_zero.mpr ((bellmanImplicitEq_iff _ _ _ _ _).mp (bellmanImplicitEq_tBellman hu))
  have hres := hasDerivAt_of_implicit_fderiv hb_ne (continuousAt_tBellman_s1 h) hev_eq hΦ_fderiv
  have hderiv_eq : -a / b = t₀ * gammaCoeff p q s₁ s₂ / deltaCoeff p q s₁ s₂ := by
    dsimp [a, b]
    have hc₀_ne : c₀ ≠ 0 := (div_pos hpq hden).ne'
    have hpow_ne : t₀ ^ (p - q - 1) ≠ 0 := (Real.rpow_pos_of_pos ht₀_pos _).ne'
    have hδ_ne : deltaCoeff p q s₁ s₂ ≠ 0 := (deltaCoeff_pos h).ne'
    have ht0_pow : t₀ ^ (p - q) = t₀ ^ (p - q - 1) * t₀ := by
      conv_lhs => rw [show p - q = (p - q - 1) + 1 by ring]
      rw [Real.rpow_add ht₀_pos, Real.rpow_one]
    rw [ht0_pow]
    field_simp
  rwa [hderiv_eq] at hres

/-- Implicit derivative $\partial \tau / \partial s_1$ at `tBellman p q s₁ s₂` on
`InImplicitDomain` (`eq:3p3`). -/
theorem hasDerivAt_bellmanTau_s1 {p q s₁ s₂ : ℝ} (h : InImplicitDomain p q s₁ s₂) :
    let t := tBellman p q s₁ s₂
    let dt := t * gammaCoeff p q s₁ s₂ / deltaCoeff p q s₁ s₂
    HasDerivAt (fun u ↦ bellmanTau p q u s₂)
      (((p - q) / p) / (t ^ (p - q) - s₁ / s₂) ^ 2 *
        (dt * t ^ (p - q - 1) * bellmanLambda p q s₁ s₂ t + (t ^ p / s₂ - t ^ (p - q)))) s₁ := by
  intro t dt
  obtain ⟨hq, hqp, hs₂0, _, _, _⟩ := (inImplicitDomain_iff p q s₁ s₂).mp h
  have ht1 : 1 < t := one_lt_tBellman h
  have hden : 0 < t ^ (p - q) - s₁ / s₂ := t_rpow_sub_s1_div_s2_pos h.inHalfDomain ht1.le
  have ht_deriv : HasDerivAt (fun u ↦ tBellman p q u s₂) dt s₁ := hasDerivAt_tBellman_s1 h
  have hpair : HasDerivAt (fun u ↦ (u, tBellman p q u s₂)) (1, dt) s₁ :=
    (hasDerivAt_id s₁).prodMk ht_deriv
  have hτ_fderiv := hasFDerivAt_bellmanTauVal hq hqp hs₂0 ht1 hden
  have hcomp := hτ_fderiv.comp_hasDerivAt s₁ hpair
  have hfun : (fun u ↦ bellmanTauVal p q u s₂ (tBellman p q u s₂)) =
      fun u ↦ bellmanTau p q u s₂ :=
    funext fun u ↦ (bellmanTau_def p q u s₂).symm
  change HasDerivAt (fun u ↦ bellmanTauVal p q u s₂ (tBellman p q u s₂)) _ s₁ at hcomp
  rw [hfun] at hcomp
  convert hcomp using 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

end Papers.arxiv_2501_14235

end
