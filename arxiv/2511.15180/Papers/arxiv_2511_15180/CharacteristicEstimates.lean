module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geng Chen, Faris A. El-Katri, Yanbo Hu, and
   Yannan Shen, "Singularity formation for the supersonic inward wave of compressible Euler
   equations with radial symmetry", arXiv:2511.15180 (2025; staged TeX gamma3_Nov12.tex),
   https://arxiv.org/abs/2511.15180. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15180.InvariantRegion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward `1`-Characteristic Estimates for the Invariant Region

This module formalizes the backward `1`-characteristic contradiction and transport estimates
(`\eqref{3.10}`–`\eqref{3.18}` and `\eqref{a4}`) used in the proof of Lemma 3.1
from Section 3 of `arXiv:2511.15180` (`gamma3_Nov12.tex`):

1. **Upper velocity bound (`\eqref{3.12}`)**: $u(r^*, t^*) < -\overline{u}$.
2. **Lower velocity bound (`\eqref{3.13}`)**: $-(\underline{u} + \overline{h}) < u(r^*, t^*)$.
3. **Upper sound-speed bound (`\eqref{3.15}`)**: $h(r^*, t^*) < \overline{h}$.
4. **Exponential lower sound-speed bound (`\eqref{3.16}`)**: $e^{-1}\underline{h} < h(r^*, t^*)$.
5. **Monotone `2`-characteristic speed bound (`\eqref{3.17}`–`\eqref{3.18}`)**:
   $c_2(r^*, t^*) < -\frac{1}{2}\overline{u}$.
6. **Monotone weighted negative gradient bound (`\eqref{a4}`)**:
   $\tilde{\beta}(r^*, t^*) < -\overline{\beta}$.

## Main declarations

- `Papers.arxiv_2511_15180.continuousOn_comp_curve`
- `Papers.arxiv_2511_15180.char1_exit_contradictions`

## Source correspondence

- `arXiv:2511.15180` (`gamma3_Nov12.tex`), Section 3, Proof of Lemma 3.1 steps (1),
  (2), (3), and (5):
  - `\eqref{3.10}`–`\eqref{3.13}`: `char1_exit_u_upper`, `char1_exit_u_lower`.
  - `\eqref{3.14}`–`\eqref{3.16}`: `char1_exit_h_upper`, `char1_exit_h_lower`.
  - `\eqref{3.17}`–`\eqref{3.18}`: `char1_exit_c2_upper`, `char1_exit_beta_upper`.
  - Combined `1`-characteristic contradiction bundle: `char1_exit_contradictions`.

## Formalization Notes

- See `Papers/arxiv_2511_15180/InvariantRegion.lean` and `README.md#formalization-notes` for
  the $\gamma > 3$ weight exponent in `\eqref{3.2}` and the $(e^{-1}\underline{h})$ lower bound
  factor in `\eqref{3.4}`/`\eqref{3.5}`/`\eqref{3.13}`/`\eqref{3.16}`.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

open Filter Metric Set Topology

/-- Continuity of `τ ↦ f (γ τ) τ` along a differentiable curve `γ` inside `S`. -/
theorem continuousOn_comp_curve {f : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {S : Set (ℝ × ℝ)} {tStar : ℝ}
    (hf : ContinuousOn (Function.uncurry f) S)
    (hγ : ∀ s ∈ Set.Icc 0 tStar, DifferentiableAt ℝ γ s)
    (hmem : ∀ s ∈ Set.Icc 0 tStar, (γ s, s) ∈ S) :
    ContinuousOn (fun τ ↦ f (γ τ) τ) (Set.Icc 0 tStar) :=
  hf.comp (fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt.prodMk continuousWithinAt_id)
    (fun s hs ↦ hmem s hs)

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hnonneg : ∀ s ∈ Set.Ioo a b, 0 ≤ f' s) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hderiv s hs).deriv]
      exact hnonneg s hs)

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt f (f' s) s)
    (hnonpos : ∀ s ∈ Set.Ioo a b, f' s ≤ 0) :
    AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hderiv s hs).deriv]
      exact hnonpos s hs)

/-! ### 1. Individual Estimates Along the Backward `1`-Characteristic -/

private lemma char1_exit_u_upper
    {m : ℕ} {γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₁c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hhLo : 0 < hBarLo) (hh_u : hBarHi < (1 / 2) * uBarHi)
    (hu : uBarHi < uBarLo) (htStar_pos : 0 < tStar)
    (hr₁c_end : r₁c tStar = rStar) (hr₁c_ode : IsCharCurve1On h u r₁c (Set.Icc 0 tStar))
    (hr₁c_U : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ U)
    (hr₁c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁c s)
    (hr₁c_before : ∀ s ∈ Set.Ico 0 tStar,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s))
    (hP_cl : InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u
      (rStar, tStar)) :
    u rStar tStar < -uBarHi := by
  by_contra hnot
  have hu_eq : u (r₁c tStar) tStar = -uBarHi := by
    rw [hr₁c_end]
    exact le_antisymm hP_cl.2.1 (not_lt.1 hnot)
  have hu_deriv : ∀ s ∈ Set.Ioc 0 tStar,
      HasDerivAt (fun τ ↦ u (r₁c τ) τ)
        (charDeriv1 (u (r₁c s) s) (h (r₁c s) s)
          (partialT u (r₁c s) s) (partialR u (r₁c s) s)) s := fun s hs ↦
    hasDerivAt_c1_comp_char1 hU (hsol.2.1.of_le one_le_two) (hr₁c_U s (Set.Ioc_subset_Icc_self hs))
      (hr₁c_ode s (Set.Ioc_subset_Icc_self hs))
  have hge0 := deriv_nonneg_at_upper_exit htStar_pos hu_deriv
    (fun s hs ↦ (hr₁c_before s hs).2.1) hu_eq
  rw [hr₁c_end] at hge0
  have htStar_Icc : tStar ∈ Set.Icc 0 tStar := ⟨htStar_pos.le, le_rfl⟩
  have hh_pos : 0 < h rStar tStar :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hP_cl.2.2.1
  have hhHi_pos : 0 < hBarHi := hh_pos.trans_le hP_cl.2.2.2.1
  have huHi_pos : 0 < uBarHi := by linarith
  obtain ⟨hc2_neg, huc2_ge1, huc2_le2⟩ :=
    ratio_u_div_c2_bounds hP_cl.2.1 huHi_pos hh_pos (hP_cl.2.2.2.1.trans_lt hh_u)
  have hpU_star : (rStar, tStar) ∈ U := by
    rw [← hr₁c_end]
    exact hr₁c_U tStar htStar_Icc
  obtain ⟨_, _, _, _, _, _, _, hmom0⟩ := hsol.2.2 (rStar, tStar) hpU_star
  dsimp only at hmom0
  rw [charDeriv1_u_eq_weighted (m := m) (r := rStar) (by linarith) hh_pos hmom0] at hge0
  have hpow_h : h rStar tStar ^ weightExponent γ ≤ hBarHi ^ weightExponent γ :=
    rpow_weight_le hγ hh_pos hP_cl.2.2.2.1
  have hr_ge : r₀ ≤ rStar := hr₁c_end ▸ hr₁c_r tStar htStar_Icc
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hterm_le :
      ((m : ℝ) * u rStar tStar * h rStar tStar /
        (rStar * charSpeed2 (u rStar tStar) (h rStar tStar))) *
        h rStar tStar ^ weightExponent γ ≤
      (2 * (m : ℝ) * hBarHi / r₀) * hBarHi ^ weightExponent γ := by
    have hsplit :
        (m : ℝ) * u rStar tStar * h rStar tStar /
          (rStar * charSpeed2 (u rStar tStar) (h rStar tStar)) =
        (m : ℝ) * (u rStar tStar / charSpeed2 (u rStar tStar) (h rStar tStar)) *
          (h rStar tStar / rStar) := by
      field_simp [hr₀.ne', (hr₀.trans_le hr_ge).ne', hc2_neg.ne]
    rw [hsplit]
    have h1 : (m : ℝ) * (u rStar tStar / charSpeed2 (u rStar tStar) (h rStar tStar)) *
        (h rStar tStar / rStar) ≤ (m : ℝ) * 2 * (hBarHi / r₀) := by
      have hu_c2_nonneg : 0 ≤ u rStar tStar / charSpeed2 (u rStar tStar) (h rStar tStar) :=
        zero_le_one.trans huc2_ge1
      have hhr_le : h rStar tStar / rStar ≤ hBarHi / r₀ :=
        div_le_div₀ (hh_pos.trans_le hP_cl.2.2.2.1).le hP_cl.2.2.2.1 hr₀ hr_ge
      gcongr
    convert mul_le_mul h1 hpow_h (Real.rpow_pos_of_pos hh_pos _).le (by positivity) using 1
    ring
  have hα_ge := hP_cl.2.2.2.2.2.1
  rw [alphaLowerStar_def] at hα_ge
  have hdiff_pos :
      0 < weightedAlpha γ (h rStar tStar)
        (gradAlpha m γ rStar (h rStar tStar) (u rStar tStar)
          (partialR h rStar tStar) (partialR u rStar tStar)) -
        ((m : ℝ) * u rStar tStar * h rStar tStar /
          (rStar * charSpeed2 (u rStar tStar) (h rStar tStar))) *
          h rStar tStar ^ weightExponent γ := by
    have huLo_pos : 0 < uBarLo := huHi_pos.trans hu
    have hgap : 0 < (2 * (m : ℝ) * uBarLo / r₀) * hBarHi ^ weightExponent γ := by
      have : 0 < hBarHi ^ weightExponent γ := Real.rpow_pos_of_pos hhHi_pos _
      positivity
    have hsplit_α : (2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ =
        (2 * (m : ℝ) * uBarLo / r₀) * hBarHi ^ weightExponent γ +
          (2 * (m : ℝ) * hBarHi / r₀) * hBarHi ^ weightExponent γ := by ring
    change _ ≤ weightedAlphaAt m γ h u rStar tStar at hα_ge
    change 0 < weightedAlphaAt m γ h u rStar tStar - _
    linarith
  have hpow_mu : 0 < h rStar tStar ^ dualWeightExponent γ := Real.rpow_pos_of_pos hh_pos _
  nlinarith [hpow_mu]

private lemma char1_exit_u_lower
    {m : ℕ} {γ r₀ r₁ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi T rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₁c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hhLo : 0 < hBarLo) (hh : hBarLo < hBarHi)
    (hh_u : hBarHi < (1 / 2) * uBarHi) (hu : uBarHi < uBarLo) (hα : 0 < αBarHi)
    (htStar_pos : 0 < tStar) (htStar_T : tStar ≤ T)
    (hT : T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi)
    (hr₁c_end : r₁c tStar = rStar) (hr₁c_ode : IsCharCurve1On h u r₁c (Set.Icc 0 tStar))
    (hr₁c_U : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ U)
    (hr₁c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁c s)
    (hu₀ : -uBarLo < u (r₁c 0) 0)
    (hr₁c_cl : ∀ s ∈ Set.Icc 0 tStar,
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s)) :
    -(uBarLo + hBarHi) < u rStar tStar := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ_pos : 0 < γ - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hhHi_pos : 0 < hBarHi := hhLo.trans hh
  have huHi_pos : 0 < uBarHi := by linarith
  have hαs_pos : 0 < alphaUpperStar γ hBarLo hBarHi αBarHi :=
    alphaUpperStar_pos hhLo hhHi_pos hα
  let K : ℝ := hBarHi ^ dualWeightExponent γ * alphaUpperStar γ hBarLo hBarHi αBarHi
  have hcont : ContinuousOn (fun τ ↦ u (r₁c τ) τ + K * τ) (Set.Icc 0 tStar) :=
    (continuousOn_comp_curve hsol.2.1.continuousOn (fun s hs ↦ (hr₁c_ode s hs).differentiableAt)
      hr₁c_U).add (continuousOn_const.mul continuousOn_id)
  have hderiv : ∀ s ∈ Set.Ioo 0 tStar,
      HasDerivAt (fun τ ↦ u (r₁c τ) τ + K * τ)
        (charDeriv1 (u (r₁c s) s) (h (r₁c s) s)
          (partialT u (r₁c s) s) (partialR u (r₁c s) s) + K) s := fun s hs ↦
    (hasDerivAt_c1_comp_char1 hU (hsol.2.1.of_le one_le_two) (hr₁c_U s (Set.Ioo_subset_Icc_self hs))
      (hr₁c_ode s (Set.Ioo_subset_Icc_self hs))).add
      (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul K)
  have hmono : MonotoneOn (fun τ ↦ u (r₁c τ) τ + K * τ) (Set.Icc 0 tStar) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg hcont hderiv fun s hs ↦ ?_
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hcl := hr₁c_cl s hsIcc
    have hh_pos : 0 < h (r₁c s) s :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hcl.2.2.1
    have hc2_neg : charSpeed2 (u (r₁c s) s) (h (r₁c s) s) < 0 :=
      hcl.2.2.2.2.1.trans_lt (by linarith)
    obtain ⟨_, _, _, _, _, _, _, hmom0⟩ := hsol.2.2 (r₁c s, s) (hr₁c_U s hsIcc)
    dsimp only at hmom0
    rw [charDeriv1_u_eq_weighted (m := m) (r := r₁c s) (by linarith) hh_pos hmom0]
    have hterm_pos :
        0 < ((m : ℝ) * u (r₁c s) s * h (r₁c s) s /
          (r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s))) *
          h (r₁c s) s ^ weightExponent γ := by
      have hnum_neg : (m : ℝ) * u (r₁c s) s * h (r₁c s) s < 0 := by
        have hu_neg : u (r₁c s) s < 0 := hcl.2.1.trans_lt (by linarith)
        nlinarith [mul_pos hm_pos hh_pos]
      have hden_neg : r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s) < 0 :=
        mul_neg_of_pos_of_neg (hr₀.trans_le (hr₁c_r s hsIcc)) hc2_neg
      have hpow_pos : 0 < h (r₁c s) s ^ weightExponent γ := Real.rpow_pos_of_pos hh_pos _
      exact mul_pos (div_pos_of_neg_of_neg hnum_neg hden_neg) hpow_pos
    have hprod_le :
        h (r₁c s) s ^ dualWeightExponent γ *
          weightedAlpha γ (h (r₁c s) s)
            (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
              (partialR h (r₁c s) s) (partialR u (r₁c s) s)) ≤ K :=
      mul_le_mul (rpow_dualWeight_le hγ hh_pos hcl.2.2.2.1) hcl.2.2.2.2.2.2.1
        ((alphaLowerStar_pos hm hr₀ hhHi_pos (huHi_pos.trans hu)).le.trans hcl.2.2.2.2.2.1)
        (Real.rpow_pos_of_pos hhHi_pos _).le
    have hA_pos : 0 < h (r₁c s) s ^ dualWeightExponent γ := Real.rpow_pos_of_pos hh_pos _
    have hsub_le : weightedAlpha γ (h (r₁c s) s)
        (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
          (partialR h (r₁c s) s) (partialR u (r₁c s) s)) -
        ((m : ℝ) * u (r₁c s) s * h (r₁c s) s /
          (r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s))) *
          h (r₁c s) s ^ weightExponent γ ≤
        weightedAlpha γ (h (r₁c s) s)
          (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
            (partialR h (r₁c s) s) (partialR u (r₁c s) s)) := by linarith
    have hmul_le := mul_le_mul_of_nonneg_left hsub_le hA_pos.le
    dsimp only [K] at hprod_le ⊢
    linarith
  have hle := hmono ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
  simp only [mul_zero, add_zero, hr₁c_end] at hle
  have hT_bnd := (le_maxExistenceTimeBounds hγ hhLo hhHi_pos (huHi_pos.trans hu) hα hT).2
  have hK_split : K = hBarHi * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
      alphaUpperStar γ hBarLo hBarHi αBarHi) *
      (hBarHi ^ (-weightExponent γ) / (Real.exp (-1) * hBarLo) ^ (-weightExponent γ)) := by
    have hmu_eq : dualWeightExponent γ = 1 + (-weightExponent γ) := by
      rw [dualWeightExponent_def, weightExponent_def]; field_simp [hγ1]; ring
    have hden_ne : (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hhLo) _).ne'
    dsimp only [K]
    rw [hmu_eq, Real.rpow_add hhHi_pos, Real.rpow_one]
    field_simp [hden_ne]
  have hratio_le1 :
      hBarHi ^ (-weightExponent γ) / (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) ≤ 1 := by
    have hbase : 0 < Real.exp (-1) * hBarLo := mul_pos (Real.exp_pos _) hhLo
    have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hle_base : Real.exp (-1) * hBarLo ≤ hBarHi := by nlinarith
    exact (div_le_one (Real.rpow_pos_of_pos hbase _)).2 (rpow_neg_weight_le hγ hbase hle_base)
  have hKT_le : K * tStar ≤ hBarHi := by
    have hK_nonneg : 0 ≤ K := by
      dsimp only [K]
      have : 0 < hBarHi ^ dualWeightExponent γ := Real.rpow_pos_of_pos hhHi_pos _
      positivity
    have hKt_le_KT : K * tStar ≤ K * T := mul_le_mul_of_nonneg_left htStar_T hK_nonneg
    have h2_le1 : (2 : ℝ) / (γ - 1) ≤ 1 := (div_le_one hγ_pos).2 (by linarith)
    have hK_le : K ≤ hBarHi * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
        alphaUpperStar γ hBarLo hBarHi αBarHi) := by
      rw [hK_split]
      have hfac_nonneg : 0 ≤ hBarHi * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
          alphaUpperStar γ hBarLo hBarHi αBarHi) := by
        have : 0 < (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) :=
          Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hhLo) _
        positivity
      nlinarith
    have hT0 : 0 ≤ T := htStar_pos.le.trans htStar_T
    calc
      K * tStar ≤ K * T := hKt_le_KT
      _ ≤ hBarHi * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
            alphaUpperStar γ hBarLo hBarHi αBarHi) * T :=
          mul_le_mul_of_nonneg_right hK_le hT0
      _ = hBarHi * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
            alphaUpperStar γ hBarLo hBarHi αBarHi * T) := by ring
      _ ≤ hBarHi * (2 / (γ - 1)) :=
          mul_le_mul_of_nonneg_left hT_bnd hhHi_pos.le
      _ ≤ hBarHi * 1 := mul_le_mul_of_nonneg_left h2_le1 hhHi_pos.le
      _ = hBarHi := mul_one _
  linarith

private lemma char1_exit_h_upper
    {m : ℕ} {γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₁c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hhLo : 0 < hBarLo) (hh_u : hBarHi < (1 / 2) * uBarHi)
    (hu : uBarHi < uBarLo) (htStar_pos : 0 < tStar)
    (hr₁c_end : r₁c tStar = rStar) (hr₁c_ode : IsCharCurve1On h u r₁c (Set.Icc 0 tStar))
    (hr₁c_U : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ U)
    (hr₁c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁c s)
    (hr₁c_before : ∀ s ∈ Set.Ico 0 tStar,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s))
    (hu_low_star : -(uBarLo + hBarHi) < u rStar tStar)
    (hP_cl : InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u
      (rStar, tStar)) :
    h rStar tStar < hBarHi := by
  by_contra hnot
  have hh_eq : h (r₁c tStar) tStar = hBarHi := by
    rw [hr₁c_end]
    exact le_antisymm hP_cl.2.2.2.1 (not_lt.1 hnot)
  have hh_deriv : ∀ s ∈ Set.Ioc 0 tStar,
      HasDerivAt (fun τ ↦ h (r₁c τ) τ)
        (charDeriv1 (u (r₁c s) s) (h (r₁c s) s)
          (partialT h (r₁c s) s) (partialR h (r₁c s) s)) s := fun s hs ↦
    hasDerivAt_c1_comp_char1 hU (hsol.1.of_le one_le_two) (hr₁c_U s (Set.Ioc_subset_Icc_self hs))
      (hr₁c_ode s (Set.Ioc_subset_Icc_self hs))
  have hge0 := deriv_nonneg_at_upper_exit htStar_pos hh_deriv
    (fun s hs ↦ (hr₁c_before s hs).2.2.2.1) hh_eq
  rw [hr₁c_end] at hge0
  have htStar_Icc : tStar ∈ Set.Icc 0 tStar := ⟨htStar_pos.le, le_rfl⟩
  have hh_pos : 0 < h rStar tStar :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hP_cl.2.2.1
  have hhHi_pos : 0 < hBarHi := hh_pos.trans_le hP_cl.2.2.2.1
  have huHi_pos : 0 < uBarHi := by linarith
  obtain ⟨hc2_neg, _, huc2_le2⟩ :=
    ratio_u_div_c2_bounds hP_cl.2.1 huHi_pos hh_pos (hP_cl.2.2.2.1.trans_lt hh_u)
  have hpU_star : (rStar, tStar) ∈ U := by
    rw [← hr₁c_end]
    exact hr₁c_U tStar htStar_Icc
  obtain ⟨_, _, _, _, _, _, hmass0, _⟩ := hsol.2.2 (rStar, tStar) hpU_star
  dsimp only at hmass0
  have hr_ge : r₀ ≤ rStar := hr₁c_end ▸ hr₁c_r tStar htStar_Icc
  rw [charDeriv1_h_eq_weighted (m := m) (by linarith) (hr₀.trans_le hr_ge).ne' hh_pos
    hc2_neg.ne hmass0] at hge0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hpow_hi : 0 < hBarHi ^ weightExponent γ := Real.rpow_pos_of_pos hhHi_pos _
  have hu_neg : u rStar tStar < 0 := hP_cl.2.1.trans_lt (by linarith)
  have huc2_gt : -2 * (uBarLo + hBarHi) < u rStar tStar ^ 2 /
      charSpeed2 (u rStar tStar) (h rStar tStar) := by
    have h1 : u rStar tStar ^ 2 / charSpeed2 (u rStar tStar) (h rStar tStar) =
        (u rStar tStar / charSpeed2 (u rStar tStar) (h rStar tStar)) * u rStar tStar := by ring
    rw [h1]
    have h2 : 2 * u rStar tStar ≤
        (u rStar tStar / charSpeed2 (u rStar tStar) (h rStar tStar)) * u rStar tStar :=
      mul_le_mul_of_nonpos_right huc2_le2 hu_neg.le
    linarith
  have hh_val : h rStar tStar = hBarHi := hr₁c_end ▸ hh_eq
  have hterm_gt :
      -alphaLowerStar m γ r₀ hBarHi uBarLo <
      ((m : ℝ) * u rStar tStar ^ 2 /
        (rStar * charSpeed2 (u rStar tStar) (h rStar tStar))) *
        h rStar tStar ^ weightExponent γ := by
    rw [alphaLowerStar_def]
    have hsplit :
        (m : ℝ) * u rStar tStar ^ 2 /
          (rStar * charSpeed2 (u rStar tStar) (h rStar tStar)) =
        ((m : ℝ) / rStar) * (u rStar tStar ^ 2 /
          charSpeed2 (u rStar tStar) (h rStar tStar)) := by ring
    rw [hsplit]
    conv_rhs => arg 2; rw [hh_val]
    have hmr_pos : 0 < (m : ℝ) / rStar := div_pos hm_pos (hr₀.trans_le hr_ge)
    have hmr_le : (m : ℝ) / rStar ≤ (m : ℝ) / r₀ :=
      div_le_div_of_nonneg_left hm_pos.le hr₀ hr_ge
    have hstep1 : -((2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ) ≤
        ((m : ℝ) / rStar) * (-2 * (uBarLo + hBarHi)) * hBarHi ^ weightExponent γ := by
      have hneg : ((m : ℝ) / r₀) * (-2 * (uBarLo + hBarHi)) ≤
          ((m : ℝ) / rStar) * (-2 * (uBarLo + hBarHi)) :=
        mul_le_mul_of_nonpos_right hmr_le (by linarith)
      convert mul_le_mul_of_nonneg_right hneg hpow_hi.le using 1
      ring
    have hstep2 :
        ((m : ℝ) / rStar) * (-2 * (uBarLo + hBarHi)) * hBarHi ^ weightExponent γ <
        ((m : ℝ) / rStar) * (u rStar tStar ^ 2 /
          charSpeed2 (u rStar tStar) (h rStar tStar)) * hBarHi ^ weightExponent γ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left huc2_gt hmr_pos) hpow_hi
    linarith
  have hα_ge : alphaLowerStar m γ r₀ hBarHi uBarLo ≤
      weightedAlpha γ (h rStar tStar)
        (gradAlpha m γ rStar (h rStar tStar) (u rStar tStar)
          (partialR h rStar tStar) (partialR u rStar tStar)) := hP_cl.2.2.2.2.2.1
  have hγ_pos : 0 < (γ - 1) / 2 := by linarith
  have hpow_mu : 0 < h rStar tStar ^ dualWeightExponent γ := Real.rpow_pos_of_pos hh_pos _
  dsimp only at hge0
  nlinarith [mul_pos hγ_pos hpow_mu]

private lemma char1_exit_h_lower
    {m : ℕ} {γ r₀ r₁ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi T rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₁c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hhLo : 0 < hBarLo) (hh : hBarLo < hBarHi)
    (huHi_pos : 0 < uBarHi) (hu : uBarHi < uBarLo) (hα : 0 < αBarHi)
    (htStar_pos : 0 < tStar) (htStar_T : tStar ≤ T)
    (hT : T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi)
    (hr₁c_end : r₁c tStar = rStar) (hr₁c_ode : IsCharCurve1On h u r₁c (Set.Icc 0 tStar))
    (hr₁c_U : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ U)
    (hr₁c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁c s)
    (hh₀ : hBarLo < h (r₁c 0) 0)
    (hr₁c_cl : ∀ s ∈ Set.Icc 0 tStar,
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s)) :
    Real.exp (-1) * hBarLo < h rStar tStar := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ_pos : 0 < (γ - 1) / 2 := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hhHi_pos : 0 < hBarHi := hhLo.trans hh
  have hbase : 0 < Real.exp (-1) * hBarLo := mul_pos (Real.exp_pos _) hhLo
  have hαs_pos : 0 < alphaUpperStar γ hBarLo hBarHi αBarHi :=
    alphaUpperStar_pos hhLo hhHi_pos hα
  let C : ℝ := ((γ - 1) / 2) * (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
    alphaUpperStar γ hBarLo hBarHi αBarHi
  have hcont : ContinuousOn (fun τ ↦ h (r₁c τ) τ) (Set.Icc 0 tStar) :=
    continuousOn_comp_curve hsol.1.continuousOn (fun s hs ↦ (hr₁c_ode s hs).differentiableAt) hr₁c_U
  have hderiv : ∀ s ∈ Set.Ioo 0 tStar,
      HasDerivAt (fun τ ↦ h (r₁c τ) τ)
        (charDeriv1 (u (r₁c s) s) (h (r₁c s) s)
          (partialT h (r₁c s) s) (partialR h (r₁c s) s)) s := fun s hs ↦
    hasDerivAt_c1_comp_char1 hU (hsol.1.of_le one_le_two) (hr₁c_U s (Set.Ioo_subset_Icc_self hs))
      (hr₁c_ode s (Set.Ioo_subset_Icc_self hs))
  have hbound : ∀ s ∈ Set.Ioo 0 tStar,
      -C * h (r₁c s) s ≤
        charDeriv1 (u (r₁c s) s) (h (r₁c s) s)
          (partialT h (r₁c s) s) (partialR h (r₁c s) s) := by
    intro s hs
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hcl := hr₁c_cl s hsIcc
    have hh_pos : 0 < h (r₁c s) s := lt_of_lt_of_le hbase hcl.2.2.1
    have hc2_neg : charSpeed2 (u (r₁c s) s) (h (r₁c s) s) < 0 :=
      hcl.2.2.2.2.1.trans_lt (by linarith)
    obtain ⟨_, _, _, _, _, _, hmass0, _⟩ := hsol.2.2 (r₁c s, s) (hr₁c_U s hsIcc)
    dsimp only at hmass0
    rw [charDeriv1_h_eq_weighted (m := m) (by linarith) (hr₀.trans_le (hr₁c_r s hsIcc)).ne' hh_pos
      hc2_neg.ne hmass0]
    have hterm_nonpos :
        ((m : ℝ) * u (r₁c s) s ^ 2 /
          (r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s))) *
          h (r₁c s) s ^ weightExponent γ ≤ 0 := by
      have hnum_nonneg : 0 ≤ (m : ℝ) * u (r₁c s) s ^ 2 := by positivity
      have hden_neg : r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s) < 0 :=
        mul_neg_of_pos_of_neg (hr₀.trans_le (hr₁c_r s hsIcc)) hc2_neg
      have hpow_nonneg : 0 ≤ h (r₁c s) s ^ weightExponent γ :=
        (Real.rpow_pos_of_pos hh_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hnum_nonneg hden_neg.le)
        hpow_nonneg
    have hα_le : weightedAlpha γ (h (r₁c s) s)
        (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
          (partialR h (r₁c s) s) (partialR u (r₁c s) s)) ≤
        alphaUpperStar γ hBarLo hBarHi αBarHi := hcl.2.2.2.2.2.2.1
    have hmu_eq : dualWeightExponent γ = 1 + (-weightExponent γ) := by
      rw [dualWeightExponent_def, weightExponent_def]
      field_simp [hγ1]
      ring
    have hpow_mu : h (r₁c s) s ^ dualWeightExponent γ =
        h (r₁c s) s * h (r₁c s) s ^ (-weightExponent γ) := by
      rw [hmu_eq, Real.rpow_add hh_pos, Real.rpow_one]
    have h1_le : ((γ - 1) / 2) * (h (r₁c s) s * h (r₁c s) s ^ (-weightExponent γ)) ≤
        ((γ - 1) / 2) * (h (r₁c s) s * (Real.exp (-1) * hBarLo) ^ (-weightExponent γ)) := by
      have : 0 ≤ h (r₁c s) s ^ (-weightExponent γ) := (Real.rpow_pos_of_pos hh_pos _).le
      have : h (r₁c s) s ^ (-weightExponent γ) ≤ (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) :=
        rpow_neg_weight_le hγ hbase hcl.2.2.1
      gcongr
    have hα_nonneg : 0 ≤ weightedAlpha γ (h (r₁c s) s)
        (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
          (partialR h (r₁c s) s) (partialR u (r₁c s) s)) :=
      (alphaLowerStar_pos hm hr₀ hhHi_pos (huHi_pos.trans hu)).le.trans hcl.2.2.2.2.2.1
    have hprod_le :
        ((γ - 1) / 2) * (h (r₁c s) s * h (r₁c s) s ^ (-weightExponent γ)) *
          weightedAlpha γ (h (r₁c s) s)
            (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
              (partialR h (r₁c s) s) (partialR u (r₁c s) s)) ≤ C * h (r₁c s) s := by
      have h1_nonneg : 0 ≤ ((γ - 1) / 2) * (h (r₁c s) s * h (r₁c s) s ^ (-weightExponent γ)) := by
        have : 0 ≤ h (r₁c s) s ^ (-weightExponent γ) := (Real.rpow_pos_of_pos hh_pos _).le
        positivity
      have hstep := mul_le_mul h1_le hcl.2.2.2.2.2.2.1 hα_nonneg
        (by
          have : 0 < (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) := Real.rpow_pos_of_pos hbase _
          positivity)
      exact hstep.trans_eq (by dsimp [C]; ring)
    have hterm2_nonneg :
        0 ≤ -((γ - 1) / 2) * (h (r₁c s) s * h (r₁c s) s ^ (-weightExponent γ)) *
          (((m : ℝ) * u (r₁c s) s ^ 2 /
            (r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s))) *
            h (r₁c s) s ^ weightExponent γ) := by
      have h1 : 0 ≤ ((γ - 1) / 2) * (h (r₁c s) s * h (r₁c s) s ^ (-weightExponent γ)) := by
        have : 0 ≤ h (r₁c s) s ^ (-weightExponent γ) := (Real.rpow_pos_of_pos hh_pos _).le
        positivity
      nlinarith
    rw [hpow_mu]
    linarith
  have hlb := lower_bound_of_log_deriv_ge htStar_pos.le hcont hderiv hbound
  rw [hr₁c_end] at hlb
  have hT_bnd := (le_maxExistenceTimeBounds hγ hhLo hhHi_pos (huHi_pos.trans hu) hα hT).2
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    have : 0 < (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) := Real.rpow_pos_of_pos hbase _
    positivity
  have hCt_le1 : C * tStar ≤ 1 := by
    have hT0 : 0 ≤ T := htStar_pos.le.trans htStar_T
    calc
      C * tStar ≤ C * T := mul_le_mul_of_nonneg_left htStar_T hC_nonneg
      _ = ((γ - 1) / 2) * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
            alphaUpperStar γ hBarLo hBarHi αBarHi * T) := by dsimp [C]; ring
      _ ≤ ((γ - 1) / 2) * (2 / (γ - 1)) := mul_le_mul_of_nonneg_left hT_bnd hγ_pos.le
      _ = 1 := by field_simp [hγ1]
  have hexp_le : Real.exp (-1) ≤ Real.exp (-C * tStar) :=
    Real.exp_le_exp.2 (by linarith)
  calc
    Real.exp (-1) * hBarLo < Real.exp (-1) * h (r₁c 0) 0 :=
      mul_lt_mul_of_pos_left hh₀ (Real.exp_pos _)
    _ ≤ Real.exp (-C * tStar) * h (r₁c 0) 0 :=
      mul_le_mul_of_nonneg_right hexp_le (hhLo.trans hh₀).le
    _ = h (r₁c 0) 0 * Real.exp (-C * tStar) := mul_comm _ _
    _ ≤ h rStar tStar := hlb

private lemma char1_exit_c2_upper
    {m : ℕ} {γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₁c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hhLo : 0 < hBarLo) (hh_u : hBarHi < (1 / 2) * uBarHi)
    (huHi_pos : 0 < uBarHi) (hu : uBarHi < uBarLo) (htStar_pos : 0 < tStar)
    (hr₁c_end : r₁c tStar = rStar) (hr₁c_ode : IsCharCurve1On h u r₁c (Set.Icc 0 tStar))
    (hr₁c_U : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ U)
    (hr₁c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁c s)
    (hc2₀ : charSpeed2 (u (r₁c 0) 0) (h (r₁c 0) 0) < -(1 / 2) * uBarHi)
    (hr₁c_cl : ∀ s ∈ Set.Icc 0 tStar,
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s)) :
    charSpeed2 (u rStar tStar) (h rStar tStar) < -(1 / 2) * uBarHi := by
  have hγ_add_pos : 0 < γ + 1 := by linarith
  have hγ_sub_pos : 0 < γ - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let f : ℝ → ℝ → ℝ := fun x s ↦ charSpeed2 (u x s) (h x s)
  have hf_c2 : ContDiffOn ℝ 2 (Function.uncurry f) U := hsol.2.1.add hsol.1
  have hcont : ContinuousOn (fun τ ↦ f (r₁c τ) τ) (Set.Icc 0 tStar) :=
    continuousOn_comp_curve hf_c2.continuousOn (fun s hs ↦ (hr₁c_ode s hs).differentiableAt) hr₁c_U
  have hderiv : ∀ s ∈ Set.Ioo 0 tStar,
      HasDerivAt (fun τ ↦ f (r₁c τ) τ)
        (charDeriv1 (u (r₁c s) s) (h (r₁c s) s)
          (partialT f (r₁c s) s) (partialR f (r₁c s) s)) s := fun s hs ↦
    hasDerivAt_c1_comp_char1 hU (hf_c2.of_le one_le_two) (hr₁c_U s (Set.Ioo_subset_Icc_self hs))
      (hr₁c_ode s (Set.Ioo_subset_Icc_self hs))
  have hanti : AntitoneOn (fun τ ↦ f (r₁c τ) τ) (Set.Icc 0 tStar) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos hcont hderiv fun s hs ↦ ?_
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hcl := hr₁c_cl s hsIcc
    have hh_pos : 0 < h (r₁c s) s :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hcl.2.2.1
    have hhHi_pos : 0 < hBarHi := hh_pos.trans_le hcl.2.2.2.1
    obtain ⟨hc2_neg, huc2_ge1, huc2_le2⟩ :=
      ratio_u_div_c2_bounds hcl.2.1 huHi_pos hh_pos (hcl.2.2.2.1.trans_lt hh_u)
    obtain ⟨_, _, _, _, _, _, hmass0, hmom0⟩ := hsol.2.2 (r₁c s, s) (hr₁c_U s hsIcc)
    dsimp only at hmass0 hmom0
    have hfr : partialR f (r₁c s) s = partialR u (r₁c s) s + partialR h (r₁c s) s := by
      rw [partialR_def, partialR_def, partialR_def]
      exact ((hasDerivAt_partials_of_contDiffOn hU (hsol.2.1.of_le one_le_two)
        (hr₁c_U s hsIcc)).1.add
        (hasDerivAt_partials_of_contDiffOn hU (hsol.1.of_le one_le_two)
          (hr₁c_U s hsIcc)).1).deriv
    have hft : partialT f (r₁c s) s = partialT u (r₁c s) s + partialT h (r₁c s) s := by
      rw [partialT_def, partialT_def, partialT_def]
      exact ((hasDerivAt_partials_of_contDiffOn hU (hsol.2.1.of_le one_le_two)
        (hr₁c_U s hsIcc)).2.1.add
        (hasDerivAt_partials_of_contDiffOn hU (hsol.1.of_le one_le_two)
          (hr₁c_U s hsIcc)).2.1).deriv
    rw [hft, hfr, charDeriv1_charSpeed2_eq_weighted (m := m) (γ := γ) (by linarith) (by linarith)
      (hr₀.trans_le (hr₁c_r s hsIcc)).ne' hh_pos hc2_neg.ne hmass0 hmom0]
    dsimp only
    have hQ_nonpos :
        ((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1) ≤ 0 := by
      have hu_neg : u (r₁c s) s < 0 := hcl.2.1.trans_lt (by linarith)
      have hnum_neg : (γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s < 0 := by nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum_neg.le hγ_add_pos.le
    have hQ_ge : -((uBarLo + hBarHi)) ≤
        ((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1) := by
      rw [le_div_iff₀ hγ_add_pos]
      have h1 : -(γ - 1) * (uBarLo + hBarHi) ≤ (γ - 1) * u (r₁c s) s := by nlinarith [hcl.1]
      have h2 : -2 * hBarHi ≤ -2 * h (r₁c s) s := by linarith [hcl.2.2.2.1]
      nlinarith
    have hpow_le : h (r₁c s) s ^ weightExponent γ ≤ hBarHi ^ weightExponent γ :=
      rpow_weight_le hγ hh_pos hcl.2.2.2.1
    have hmr_le : (m : ℝ) / r₁c s ≤ (m : ℝ) / r₀ :=
      div_le_div_of_nonneg_left hm_pos.le hr₀ (hr₁c_r s hsIcc)
    have hterm_ge :
        -alphaLowerStar m γ r₀ hBarHi uBarLo ≤
        ((m : ℝ) * u (r₁c s) s * ((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) /
          ((γ + 1) * r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s))) *
          h (r₁c s) s ^ weightExponent γ := by
      rw [alphaLowerStar_def]
      have hsplit :
          (m : ℝ) * u (r₁c s) s * ((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) /
            ((γ + 1) * r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) =
          ((m : ℝ) / r₁c s) * (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
            (((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1)) := by
        field_simp [hγ_add_pos.ne', (hr₀.trans_le (hr₁c_r s hsIcc)).ne', hc2_neg.ne]
      rw [hsplit]
      have huc2_nonneg : 0 ≤ u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s) :=
        zero_le_one.trans huc2_ge1
      have hmr_pos : 0 < (m : ℝ) / r₁c s := div_pos hm_pos (hr₀.trans_le (hr₁c_r s hsIcc))
      have h1 : ((m : ℝ) / r₁c s) * (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) ≤
          ((m : ℝ) / r₀) * 2 := by gcongr
      have h2 : ((m : ℝ) / r₀) * 2 * (-(uBarLo + hBarHi)) ≤
          ((m : ℝ) / r₁c s) * (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
            (((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1)) := by
        have ha_nonneg : 0 ≤ ((m : ℝ) / r₁c s) *
            (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) :=
          mul_nonneg hmr_pos.le huc2_nonneg
        calc
          ((m : ℝ) / r₀) * 2 * (-(uBarLo + hBarHi))
              ≤ ((m : ℝ) / r₁c s) *
                  (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
                  (-(uBarLo + hBarHi)) :=
                mul_le_mul_of_nonpos_right h1 (by linarith)
          _ ≤ ((m : ℝ) / r₁c s) *
                (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
                (((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1)) :=
              mul_le_mul_of_nonneg_left hQ_ge ha_nonneg
      have h3 : ((m : ℝ) / r₀) * 2 * (-(uBarLo + hBarHi)) * hBarHi ^ weightExponent γ ≤
          ((m : ℝ) / r₁c s) * (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
            (((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1)) *
            h (r₁c s) s ^ weightExponent γ := by
        have hpow_hi_pos : 0 < hBarHi ^ weightExponent γ := Real.rpow_pos_of_pos hhHi_pos _
        have hb_nonpos :
            ((m : ℝ) / r₁c s) * (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
              (((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hmr_pos.le huc2_nonneg) hQ_nonpos
        calc
          ((m : ℝ) / r₀) * 2 * (-(uBarLo + hBarHi)) * hBarHi ^ weightExponent γ
              ≤ ((m : ℝ) / r₁c s) *
                  (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
                  (((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1)) *
                  hBarHi ^ weightExponent γ :=
                mul_le_mul_of_nonneg_right h2 hpow_hi_pos.le
          _ ≤ ((m : ℝ) / r₁c s) *
                (u (r₁c s) s / charSpeed2 (u (r₁c s) s) (h (r₁c s) s)) *
                (((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) / (γ + 1)) *
                h (r₁c s) s ^ weightExponent γ :=
              mul_le_mul_of_nonpos_left hpow_le hb_nonpos
      have heq_lhs : -((2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ) =
          ((m : ℝ) / r₀) * 2 * (-(uBarLo + hBarHi)) * hBarHi ^ weightExponent γ := by ring
      linarith
    have hα_ge : alphaLowerStar m γ r₀ hBarHi uBarLo ≤
        weightedAlpha γ (h (r₁c s) s)
          (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
            (partialR h (r₁c s) s) (partialR u (r₁c s) s)) := hcl.2.2.2.2.2.1
    have hpow_mu : 0 < h (r₁c s) s ^ dualWeightExponent γ := Real.rpow_pos_of_pos hh_pos _
    have hsum_nonneg : 0 ≤ weightedAlpha γ (h (r₁c s) s)
        (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
          (partialR h (r₁c s) s) (partialR u (r₁c s) s)) +
        ((m : ℝ) * u (r₁c s) s * ((γ - 1) * u (r₁c s) s - 2 * h (r₁c s) s) /
          ((γ + 1) * r₁c s * charSpeed2 (u (r₁c s) s) (h (r₁c s) s))) *
          h (r₁c s) s ^ weightExponent γ := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow_mu.le) hsum_nonneg
  have hle := hanti ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
  dsimp only [f] at hle
  rw [hr₁c_end] at hle
  exact hle.trans_lt hc2₀

private lemma char1_exit_beta_upper
    {m : ℕ} {γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₁c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hhLo : 0 < hBarLo) (hh_u : hBarHi < (1 / 2) * uBarHi)
    (huHi_pos : 0 < uBarHi) (hu : uBarHi < uBarLo) (hβ_pos : 0 < βBarHi) (htStar_pos : 0 < tStar)
    (hr₁c_end : r₁c tStar = rStar) (hr₁c_ode : IsCharCurve1On h u r₁c (Set.Icc 0 tStar))
    (hr₁c_U : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ U)
    (hr₁c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁c s)
    (hβ₀ : weightedBetaAt m γ h u (r₁c 0) 0 < -βBarHi)
    (hr₁c_cl : ∀ s ∈ Set.Icc 0 tStar,
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s)) :
    weightedBetaAt m γ h u rStar tStar < -βBarHi := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨hU₀_open, _, hβt_c1, _⟩ := nondegLocus_properties (m := m) (γ := γ) hU hsol
  have hr₁c_U₀ : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ NondegLocus U h u := fun s hs ↦ by
    have hcl := hr₁c_cl s hs
    exact mem_nondegLocus_of_bounds (hr₁c_U s hs) hhLo huHi_pos hcl.2.1 hcl.2.2.1 hcl.2.2.2.2.1
  have hcont : ContinuousOn (fun τ ↦ weightedBetaAt m γ h u (r₁c τ) τ) (Set.Icc 0 tStar) :=
    continuousOn_comp_curve hβt_c1.continuousOn (fun s hs ↦ (hr₁c_ode s hs).differentiableAt)
      hr₁c_U₀
  have hderiv : ∀ s ∈ Set.Ioo 0 tStar,
      HasDerivAt (fun τ ↦ weightedBetaAt m γ h u (r₁c τ) τ)
        (charDeriv1 (u (r₁c s) s) (h (r₁c s) s)
          (partialT (weightedBetaAt m γ h u) (r₁c s) s)
          (partialR (weightedBetaAt m γ h u) (r₁c s) s)) s := fun s hs ↦
    hasDerivAt_c1_comp_char1 hU₀_open hβt_c1 (hr₁c_U₀ s (Set.Ioo_subset_Icc_self hs))
      (hr₁c_ode s (Set.Ioo_subset_Icc_self hs))
  have hanti : AntitoneOn (fun τ ↦ weightedBetaAt m γ h u (r₁c τ) τ) (Set.Icc 0 tStar) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos hcont hderiv fun s hs ↦ ?_
    have hsIcc := Set.Ioo_subset_Icc_self hs
    have hcl := hr₁c_cl s hsIcc
    have hpt := hr₁c_U₀ s hsIcc
    have hβ_eq := charDeriv1_weightedBeta_eq hU hsol (by linarith) hpt.1 hpt.2.2.1 hpt.2.2.2
    change charDeriv1 (u (r₁c s) s) (h (r₁c s) s) (partialT (weightedBetaAt m γ h u) (r₁c s) s)
      (partialR (weightedBetaAt m γ h u) (r₁c s) s) = _ at hβ_eq
    rw [hβ_eq]
    have hh_pos : 0 < h (r₁c s) s := hpt.2.1
    have hc2_neg : charSpeed2 (u (r₁c s) s) (h (r₁c s) s) < 0 :=
      hcl.2.2.2.2.1.trans_lt (by linarith)
    have hc1_neg : charSpeed1 (u (r₁c s) s) (h (r₁c s) s) < 0 := by
      rw [charSpeed1_def]
      linarith [hcl.2.1, hh_pos]
    have hr_pos : 0 < r₁c s := hr₀.trans_le (hr₁c_r s hsIcc)
    have hα_pos : 0 < weightedAlpha γ (h (r₁c s) s)
        (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
          (partialR h (r₁c s) s) (partialR u (r₁c s) s)) :=
      (alphaLowerStar_pos hm hr₀ (hh_pos.trans_le hcl.2.2.2.1)
        (huHi_pos.trans hu)).trans_le hcl.2.2.2.2.2.1
    have hβ_neg : weightedBeta γ (h (r₁c s) s)
        (gradBeta m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
          (partialR h (r₁c s) s) (partialR u (r₁c s) s)) < 0 :=
      hcl.2.2.2.2.2.2.2.trans_lt (by linarith)
    have ht1 : -((γ + 1) / 4) * h (r₁c s) s ^ (-weightExponent γ) *
        (weightedBeta γ (h (r₁c s) s)
          (gradBeta m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
            (partialR h (r₁c s) s) (partialR u (r₁c s) s))) ^ 2 ≤ 0 := by
      have hpow : 0 < h (r₁c s) s ^ (-weightExponent γ) := Real.rpow_pos_of_pos hh_pos _
      have hsq : 0 ≤ (weightedBeta γ (h (r₁c s) s)
          (gradBeta m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
            (partialR h (r₁c s) s) (partialR u (r₁c s) s))) ^ 2 := sq_nonneg _
      have hc : -((γ + 1) / 4) ≤ 0 := by linarith
      nlinarith [mul_nonneg hpow.le hsq]
    have ht2 :
        (m : ℝ) * charSpeed2 (u (r₁c s) s) (h (r₁c s) s) /
            (2 * r₁c s * charSpeed1 (u (r₁c s) s) (h (r₁c s) s) ^ 2) *
          ((γ - 1) / 2 * u (r₁c s) s ^ 2 - h (r₁c s) s ^ 2) *
          weightedAlpha γ (h (r₁c s) s)
            (gradAlpha m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
              (partialR h (r₁c s) s) (partialR u (r₁c s) s)) ≤ 0 := by
      have hfrac : (m : ℝ) * charSpeed2 (u (r₁c s) s) (h (r₁c s) s) /
          (2 * r₁c s * charSpeed1 (u (r₁c s) s) (h (r₁c s) s) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm_pos.le hc2_neg.le)
          (by positivity)
      have hquad : 0 ≤ (γ - 1) / 2 * u (r₁c s) s ^ 2 - h (r₁c s) s ^ 2 := by
        have hu_gt_h : h (r₁c s) s < -u (r₁c s) s := by linarith [hcl.2.1, hcl.2.2.2.1]
        have hsq_ge : h (r₁c s) s ^ 2 ≤ u (r₁c s) s ^ 2 := by nlinarith
        have hγ_ge1 : 1 ≤ (γ - 1) / 2 := by linarith
        nlinarith [sq_nonneg (u (r₁c s) s)]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfrac hquad)
        hα_pos.le
    have ht3 :
        -((m : ℝ) * ((γ - 3) * u (r₁c s) s ^ 2 + (u (r₁c s) s + h (r₁c s) s) ^ 2) /
            (2 * r₁c s * charSpeed1 (u (r₁c s) s) (h (r₁c s) s)) *
          weightedBeta γ (h (r₁c s) s)
            (gradBeta m γ (r₁c s) (h (r₁c s) s) (u (r₁c s) s)
              (partialR h (r₁c s) s) (partialR u (r₁c s) s))) ≤ 0 := by
      have hnum : 0 ≤ (m : ℝ) * ((γ - 3) * u (r₁c s) s ^ 2 +
          (u (r₁c s) s + h (r₁c s) s) ^ 2) := by
        have h1 : 0 ≤ (γ - 3) * u (r₁c s) s ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have h2 : 0 ≤ (u (r₁c s) s + h (r₁c s) s) ^ 2 := sq_nonneg _
        positivity
      have hden : 2 * r₁c s * charSpeed1 (u (r₁c s) s) (h (r₁c s) s) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hc1_neg
      have hdiv : (m : ℝ) * ((γ - 3) * u (r₁c s) s ^ 2 +
          (u (r₁c s) s + h (r₁c s) s) ^ 2) /
          (2 * r₁c s * charSpeed1 (u (r₁c s) s) (h (r₁c s) s)) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hnum hden.le
      nlinarith
    linarith
  have hle := hanti ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
  dsimp only at hle
  rw [hr₁c_end] at hle
  exact hle.trans_lt hβ₀

/-! ### 2. Combined Backward `1`-Characteristic Contradiction Bundle -/

/-- Combined backward `1`-characteristic bounds at a first-exit point `(rStar, tStar) ∈ Ω_T`:
all six `1`-characteristic invariant-region inequalities hold strictly at `(rStar, tStar)`. -/
theorem char1_exit_contradictions
    {m : ℕ} {γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hinit : IsSupersonicInwardInitialData
      m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hT : T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi)
    (hrBar₁_curve : IsCharCurve2On h u rBar₁ (Set.Icc 0 T))
    (hrBar₂_curve : IsCharCurve1On h u rBar₂ (Set.Icc 0 T))
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hpStar : (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T)
    (htStar_pos : 0 < tStar)
    (hbefore : ∀ p ∈ charLensOmega rBar₁ rBar₂ T, p.2 < tStar →
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p)
    (hclosure_slice : ∀ r ∈ Set.Icc (rBar₁ tStar) (rBar₂ tStar),
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r, tStar)) :
    -(uBarLo + hBarHi) < u rStar tStar ∧ u rStar tStar < -uBarHi ∧
      Real.exp (-1) * hBarLo < h rStar tStar ∧ h rStar tStar < hBarHi ∧
      charSpeed2 (u rStar tStar) (h rStar tStar) < -(1 / 2) * uBarHi ∧
      weightedBetaAt m γ h u rStar tStar < -βBarHi := by
  have ⟨hm, hγ, hr₀, _, _, hhLo, hh, hh_u, hu, hαLo_pos, hα, hβ_pos, _, _,
    hinit_hu, hinit_ab⟩ := hinit
  have hSub_tStar : Set.Icc 0 tStar ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans hpStar.2.1⟩
  have hOmega_sub : charLensOmega rBar₁ rBar₂ tStar ⊆ charLensOmega rBar₁ rBar₂ T :=
    fun p hp ↦ ⟨hp.1, hp.2.1.trans hpStar.2.1, hp.2.2.1, hp.2.2.2⟩
  have hh_pos_Ω : ∀ p ∈ charLensOmega rBar₁ rBar₂ tStar, 0 < h p.1 p.2 := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.1 with hlt | heq
    · exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) (hbefore p (hOmega_sub hp) hlt).2.2.1.le
    · have hcl := hclosure_slice p.1 ⟨heq ▸ hp.2.2.1, heq ▸ hp.2.2.2⟩
      rw [← heq] at hcl
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hcl.2.2.1
  obtain ⟨r₁c, hr₁c_end, hr₁c_ode, hr₁c_mem', hr₁c_zero⟩ :=
    exists_char1_in_charLensOmega (T := tStar) (tStar := tStar) hU (hOmega_sub.trans hOmegaU)
      (hsol.1.of_le one_le_two) (hsol.2.1.of_le one_le_two)
      (fun t ht ↦ hrBar₁_curve t (hSub_tStar ht))
      (fun t ht ↦ hrBar₂_curve t (hSub_tStar ht))
      (fun t ht ↦ hord t (hSub_tStar ht))
      hh_pos_Ω ⟨htStar_pos.le, le_rfl, hpStar.2.2.1, hpStar.2.2.2⟩
  have hr₁c_mem : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ charLensOmega rBar₁ rBar₂ T :=
    fun s hs ↦ hOmega_sub (hr₁c_mem' s hs)
  have hr₁c_U : ∀ s ∈ Set.Icc 0 tStar, (r₁c s, s) ∈ U := fun s hs ↦ hOmegaU (hr₁c_mem s hs)
  have hr₁c_cl : ∀ s ∈ Set.Icc 0 tStar,
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hbefore (r₁c s, s) (hr₁c_mem s hs) hlt).toClosure
    · rw [heq]
      exact hclosure_slice (r₁c tStar)
        ⟨heq ▸ (hr₁c_mem s hs).2.2.1, heq ▸ (hr₁c_mem s hs).2.2.2⟩
  have hr₁c_before : ∀ s ∈ Set.Ico 0 tStar,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₁c s, s) :=
    fun s hs ↦ hbefore (r₁c s, s) (hr₁c_mem s ⟨hs.1, hs.2.le⟩) hs.2
  have hr₁c_zero_Icc : r₁c 0 ∈ Set.Icc r₁ r₂ := by
    rw [← hrBar₁₀, ← hrBar₂₀]
    exact hr₁c_zero
  have hhHi_pos : 0 < hBarHi := hhLo.trans hh
  have huHi_pos : 0 < uBarHi := by linarith
  have hr₁c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁c s :=
    char1_radial_lower_bound hr₁c_ode hr₁c_zero_Icc.1 htStar_pos.le
      ((le_maxExistenceTimeBounds hγ hhLo hhHi_pos (huHi_pos.trans hu)
        (hαLo_pos.trans hα) hT).1.trans (by
          have : 0 ≤ uBarLo + 2 * hBarHi := by linarith
          nlinarith [hpStar.2.1]))
      (fun s hs ↦ (hr₁c_cl s hs).1)
      (fun s hs ↦ (hr₁c_cl s hs).2.1.trans (by linarith))
      (fun s hs ↦ (mul_pos (Real.exp_pos _) hhLo).le.trans (hr₁c_cl s hs).2.2.1)
      (fun s hs ↦ (hr₁c_cl s hs).2.2.2.1)
  have hP_cl := hclosure_slice rStar ⟨hpStar.2.2.1, hpStar.2.2.2⟩
  obtain ⟨hh₀_gt, _, hu₀_gt, _⟩ := hinit_hu (r₁c 0) hr₁c_zero_Icc
  obtain ⟨_, _, hβ₀_lt⟩ := hinit_ab (r₁c 0) hr₁c_zero_Icc
  have hc2₀ : charSpeed2 (u (r₁c 0) 0) (h (r₁c 0) 0) < -(1 / 2) * uBarHi :=
    (inInvariantRegion_at_zero hinit hrBar₁₀ hrBar₂₀
      (hr₁c_mem 0 ⟨le_rfl, htStar_pos.le⟩)).2.2.2.2.1
  have hu_low_star : -(uBarLo + hBarHi) < u rStar tStar :=
    char1_exit_u_lower hU hsol hm hγ hr₀ hhLo hh hh_u hu (hαLo_pos.trans hα)
      htStar_pos hpStar.2.1 hT hr₁c_end hr₁c_ode hr₁c_U hr₁c_r hu₀_gt hr₁c_cl
  exact ⟨hu_low_star,
    char1_exit_u_upper hU hsol hm hγ hr₀ hhLo hh_u hu htStar_pos hr₁c_end hr₁c_ode hr₁c_U
      hr₁c_r hr₁c_before hP_cl,
    char1_exit_h_lower hU hsol hm hγ hr₀ hhLo hh huHi_pos hu (hαLo_pos.trans hα)
      htStar_pos hpStar.2.1 hT hr₁c_end hr₁c_ode hr₁c_U hr₁c_r hh₀_gt hr₁c_cl,
    char1_exit_h_upper hU hsol hm hγ hr₀ hhLo hh_u hu htStar_pos hr₁c_end hr₁c_ode hr₁c_U
      hr₁c_r hr₁c_before hu_low_star hP_cl,
    char1_exit_c2_upper hU hsol hm hγ hr₀ hhLo hh_u huHi_pos hu htStar_pos hr₁c_end hr₁c_ode
      hr₁c_U hr₁c_r hc2₀ hr₁c_cl,
    char1_exit_beta_upper hU hsol hm hγ hr₀ hhLo hh_u huHi_pos hu hβ_pos htStar_pos hr₁c_end
      hr₁c_ode hr₁c_U hr₁c_r hβ₀_lt hr₁c_cl⟩

end

end

end Papers.arxiv_2511_15180
