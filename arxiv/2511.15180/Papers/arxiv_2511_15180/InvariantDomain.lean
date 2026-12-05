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

public import Papers.arxiv_2511_15180.CharacteristicEstimates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the Invariant-Region Theorem (Lemma 3.1)

This module completes the backward `2`-characteristic estimates and the contradiction proof of
Lemma 3.1 (`\label{lem1}`, `\eqref{3.8}`) from Section 3 of `arXiv:2511.15180`
(`gamma3_Nov12.tex`):

1. **Estimates along the backward `2`-characteristic $r_2(t)$ (`\eqref{3.19}`–`\eqref{3.25}`)**:
   - Lower weighted positive gradient bound $\alpha_* < \tilde{\alpha}(r^*, t^*)$
     (`char2_exit_alpha_lower`, `\eqref{3.21}`),
   - Dual-weighted transport upper bound $\tilde{\alpha}(r^*, t^*) < \alpha^*$
     (`char2_exit_alpha_upper`, `\eqref{3.22}`–`\eqref{3.25}`).
2. **Invariant-region theorem (`invariantRegion_on_charLensOmega`, Lemma 3.1 `\label{lem1}`)**:
   Every point $(r, t) \in \Omega_T$ satisfies the strict invariant-region bounds `\eqref{3.8}`.

## Main declarations

- `Papers.arxiv_2511_15180.invariantRegion_on_charLensOmega`

## Source correspondence

- `arXiv:2511.15180` (`gamma3_Nov12.tex`), Section 3:
  - `\eqref{3.19}`–`\eqref{3.25}`: `char2_exit_alpha_lower`, `char2_exit_alpha_upper`,
    `char2_exit_contradictions`.
  - Lemma 3.1 (`\label{lem1}`, `\eqref{3.8}`): `invariantRegion_on_charLensOmega`.

## Formalization Notes

- See `Papers/arxiv_2511_15180/InvariantRegion.lean` and `README.md#formalization-notes` for
  the $\gamma > 3$ weight exponent in `\eqref{3.2}`, the $(e^{-1}\underline{h})$ lower bound
  factor in `\eqref{3.4}`/`\eqref{3.5}`, the $2 m \overline{u}$ denominator in `\eqref{3.4}` /
  `\eqref{3.21}`, and the $\gamma > 3$ condition
  $\overline{h} \le \frac{1}{3(\gamma-1)}\overline{u}$ in `\eqref{3.23}`.
- `README.md#formalization-notes` for full details and counterexamples.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

open Filter Metric Set Topology

/-! ### 1. Estimates Along the Backward `2`-Characteristic -/

private lemma char2_exit_alpha_lower
    {m : ℕ} {γ r₀ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₂c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hr₀₂ : r₀ < r₂) (hhLo : 0 < hBarLo)
    (hh_u : hBarHi < (1 / 2) * uBarHi) (huHi_pos : 0 < uBarHi) (hu : uBarHi < uBarLo)
    (hβ_pos : 0 < βBarHi)
    (hαLo : alphaLowerStar m γ r₀ hBarHi uBarLo ≤ αBarLo)
    (hβ_thr : betaThresholdLower m γ r₂ hBarLo uBarHi αBarLo < βBarHi)
    (htStar_pos : 0 < tStar) (hr₂c_end : r₂c tStar = rStar)
    (hr₂c_ode : IsCharCurve2On h u r₂c (Set.Icc 0 tStar))
    (hr₂c_U : ∀ s ∈ Set.Icc 0 tStar, (r₂c s, s) ∈ U)
    (hr₂c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₂c s ∧ r₂c s ≤ r₂)
    (hr₂c_before : ∀ s ∈ Set.Ico 0 tStar,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₂c s, s))
    (hP_cl : InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u
      (rStar, tStar)) :
    alphaLowerStar m γ r₀ hBarHi uBarLo < weightedAlphaAt m γ h u rStar tStar := by
  by_contra hnot
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hbase : 0 < Real.exp (-1) * hBarLo := mul_pos (Real.exp_pos _) hhLo
  obtain ⟨hU₀_open, hαt_c1, _, _⟩ := nondegLocus_properties (m := m) (γ := γ) hU hsol
  have hr₂c_U₀ : ∀ s ∈ Set.Icc 0 tStar, (r₂c s, s) ∈ NondegLocus U h u := fun s hs ↦ by
    have hcl := if hlt : s < tStar then (hr₂c_before s ⟨hs.1, hlt⟩).toClosure
      else (le_antisymm hs.2 (le_of_not_gt hlt)) ▸ (hr₂c_end ▸ hP_cl)
    exact mem_nondegLocus_of_bounds (hr₂c_U s hs) hhLo huHi_pos hcl.2.1 hcl.2.2.1 hcl.2.2.2.2.1
  have hα_eq : weightedAlphaAt m γ h u (r₂c tStar) tStar =
      alphaLowerStar m γ r₀ hBarHi uBarLo := by
    rw [hr₂c_end]
    exact le_antisymm (not_lt.1 hnot) hP_cl.2.2.2.2.2.1
  have hα_deriv : ∀ s ∈ Set.Ioc 0 tStar,
      HasDerivAt (fun τ ↦ weightedAlphaAt m γ h u (r₂c τ) τ)
        (charDeriv2 (u (r₂c s) s) (h (r₂c s) s)
          (partialT (weightedAlphaAt m γ h u) (r₂c s) s)
          (partialR (weightedAlphaAt m γ h u) (r₂c s) s)) s := fun s hs ↦
    hasDerivAt_c1_comp_char2 hU₀_open hαt_c1 (hr₂c_U₀ s (Set.Ioc_subset_Icc_self hs))
      (hr₂c_ode s (Set.Ioc_subset_Icc_self hs))
  have hle0 := deriv_nonpos_at_lower_exit htStar_pos hα_deriv
    (fun s hs ↦ (hr₂c_before s hs).2.2.2.2.2.1) hα_eq
  rw [hr₂c_end] at hle0
  have htStar_Icc : tStar ∈ Set.Icc 0 tStar := ⟨htStar_pos.le, le_rfl⟩
  have hptStar := hr₂c_U₀ tStar htStar_Icc
  rw [hr₂c_end] at hptStar
  have hd_α := charDeriv2_weightedAlpha_eq hU hsol (by linarith)
    hptStar.1 hptStar.2.2.1 hptStar.2.2.2
  change charDeriv2 (u rStar tStar) (h rStar tStar) (partialT (weightedAlphaAt m γ h u) rStar tStar)
    (partialR (weightedAlphaAt m γ h u) rStar tStar) = _ at hd_α
  rw [hd_α] at hle0
  have hh_pos : 0 < h rStar tStar := hptStar.2.1
  have hhHi_pos : 0 < hBarHi := hh_pos.trans_le hP_cl.2.2.2.1
  have hc2_neg : charSpeed2 (u rStar tStar) (h rStar tStar) < 0 :=
    hP_cl.2.2.2.2.1.trans_lt (by linarith)
  have hc1_neg : charSpeed1 (u rStar tStar) (h rStar tStar) < 0 := by
    rw [charSpeed1_def]
    linarith [hP_cl.2.1, hh_pos]
  have hr_bounds : r₀ ≤ rStar ∧ rStar ≤ r₂ := hr₂c_end ▸ hr₂c_r tStar htStar_Icc
  have hr_pos : 0 < rStar := hr₀.trans_le hr_bounds.1
  have hαs_pos : 0 < alphaLowerStar m γ r₀ hBarHi uBarLo :=
    alphaLowerStar_pos hm hr₀ hhHi_pos (huHi_pos.trans hu)
  have ht3_pos :
      0 < -((m : ℝ) * ((γ - 3) * u rStar tStar ^ 2 +
            (u rStar tStar - h rStar tStar) ^ 2) /
          (2 * rStar * charSpeed2 (u rStar tStar) (h rStar tStar)) *
        weightedAlpha γ (h rStar tStar)
          (gradAlpha m γ rStar (h rStar tStar) (u rStar tStar)
            (partialR h rStar tStar) (partialR u rStar tStar))) := by
    have hnum_pos : 0 < (m : ℝ) * ((γ - 3) * u rStar tStar ^ 2 +
        (u rStar tStar - h rStar tStar) ^ 2) := by
      have h1 : 0 ≤ (γ - 3) * u rStar tStar ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 < (u rStar tStar - h rStar tStar) ^ 2 :=
        sq_pos_of_ne_zero (by linarith [hP_cl.2.1, hh_pos])
      positivity
    have hden_neg : 2 * rStar * charSpeed2 (u rStar tStar) (h rStar tStar) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hc2_neg
    have hα_val : weightedAlpha γ (h rStar tStar)
        (gradAlpha m γ rStar (h rStar tStar) (u rStar tStar)
          (partialR h rStar tStar) (partialR u rStar tStar)) =
        alphaLowerStar m γ r₀ hBarHi uBarLo := by
      change weightedAlphaAt m γ h u rStar tStar = _
      rw [← hr₂c_end, hα_eq]
    rw [hα_val]
    have hdiv_neg : (m : ℝ) * ((γ - 3) * u rStar tStar ^ 2 +
        (u rStar tStar - h rStar tStar) ^ 2) /
        (2 * rStar * charSpeed2 (u rStar tStar) (h rStar tStar)) < 0 :=
      div_neg_of_pos_of_neg hnum_pos hden_neg
    nlinarith
  have ht1_ge :
      -((γ + 1) / 4) * (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
          alphaLowerStar m γ r₀ hBarHi uBarLo ^ 2 ≤
      -((γ + 1) / 4) * h rStar tStar ^ (-weightExponent γ) *
        (weightedAlpha γ (h rStar tStar)
          (gradAlpha m γ rStar (h rStar tStar) (u rStar tStar)
            (partialR h rStar tStar) (partialR u rStar tStar))) ^ 2 := by
    have hpow_le := rpow_neg_weight_le hγ hbase hP_cl.2.2.1
    have hα_val : weightedAlpha γ (h rStar tStar)
        (gradAlpha m γ rStar (h rStar tStar) (u rStar tStar)
          (partialR h rStar tStar) (partialR u rStar tStar)) =
        alphaLowerStar m γ r₀ hBarHi uBarLo := by
      change weightedAlphaAt m γ h u rStar tStar = _
      rw [← hr₂c_end, hα_eq]
    rw [hα_val]
    have hsq : 0 ≤ alphaLowerStar m γ r₀ hBarHi uBarLo ^ 2 := sq_nonneg _
    have hγc : 0 ≤ (γ + 1) / 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hγc) hsq]
  have ht2_ge :
      ((m : ℝ) * uBarHi / (2 * r₂)) * βBarHi ≤
      (m : ℝ) * charSpeed1 (u rStar tStar) (h rStar tStar) /
          (2 * rStar * charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2) *
        ((γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2) *
        weightedBeta γ (h rStar tStar)
          (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
            (partialR h rStar tStar) (partialR u rStar tStar)) := by
    have hquad_ge : u rStar tStar ^ 2 - h rStar tStar ^ 2 ≤
        (γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2 := by
      have hγ_ge1 : 1 ≤ (γ - 1) / 2 := by linarith
      nlinarith [sq_nonneg (u rStar tStar)]
    have hc1_le_c2 : charSpeed1 (u rStar tStar) (h rStar tStar) ≤
        charSpeed2 (u rStar tStar) (h rStar tStar) := by
      rw [charSpeed1_def, charSpeed2_def]
      linarith
    have hfac_le :
        charSpeed1 (u rStar tStar) (h rStar tStar) /
          charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2 *
          ((γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2) ≤ -uBarHi := by
      have hstep1 :
          charSpeed1 (u rStar tStar) (h rStar tStar) /
            charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2 *
            ((γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2) ≤
          charSpeed1 (u rStar tStar) (h rStar tStar) /
            charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2 *
            (u rStar tStar ^ 2 - h rStar tStar ^ 2) :=
        mul_le_mul_of_nonpos_left hquad_ge
          (div_nonpos_of_nonpos_of_nonneg hc1_neg.le (sq_nonneg _))
      have hid :
          charSpeed1 (u rStar tStar) (h rStar tStar) /
            charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2 *
            (u rStar tStar ^ 2 - h rStar tStar ^ 2) =
          (charSpeed1 (u rStar tStar) (h rStar tStar) /
            charSpeed2 (u rStar tStar) (h rStar tStar)) *
            charSpeed1 (u rStar tStar) (h rStar tStar) := by
        rw [charSpeed1_def, charSpeed2_def]
        rw [charSpeed2_def] at hc2_neg
        field_simp [hc2_neg.ne]
        ring
      have hratio_ge1 : 1 ≤ charSpeed1 (u rStar tStar) (h rStar tStar) /
          charSpeed2 (u rStar tStar) (h rStar tStar) :=
        (one_le_div_of_neg hc2_neg).2 hc1_le_c2
      have hstep2 :
          (charSpeed1 (u rStar tStar) (h rStar tStar) /
            charSpeed2 (u rStar tStar) (h rStar tStar)) *
            charSpeed1 (u rStar tStar) (h rStar tStar) ≤
          1 * charSpeed1 (u rStar tStar) (h rStar tStar) :=
        mul_le_mul_of_nonpos_right hratio_ge1 hc1_neg.le
      rw [hid, charSpeed1_def] at hstep1
      rw [charSpeed1_def, one_mul] at hstep2
      rw [charSpeed1_def]
      linarith [hP_cl.2.1, hh_pos]
    have hβ_le : weightedBeta γ (h rStar tStar)
        (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
          (partialR h rStar tStar) (partialR u rStar tStar)) ≤ -βBarHi := hP_cl.2.2.2.2.2.2.2
    have hmr_ge : (m : ℝ) / (2 * r₂) ≤ (m : ℝ) / (2 * rStar) :=
      div_le_div_of_nonneg_left hm_pos.le (by positivity) (by linarith [hr_bounds.2])
    have hmr_pos : 0 < (m : ℝ) / (2 * rStar) := by positivity
    have hprod1 : uBarHi * βBarHi ≤
        (charSpeed1 (u rStar tStar) (h rStar tStar) /
          charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2 *
          ((γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2)) *
        weightedBeta γ (h rStar tStar)
          (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
            (partialR h rStar tStar) (partialR u rStar tStar)) := by
      have ha : (-uBarHi) * (-βBarHi) ≤
          (-uBarHi) * weightedBeta γ (h rStar tStar)
            (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
              (partialR h rStar tStar) (partialR u rStar tStar)) :=
        mul_le_mul_of_nonpos_left hβ_le (by linarith)
      have hb : (-uBarHi) * weightedBeta γ (h rStar tStar)
            (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
              (partialR h rStar tStar) (partialR u rStar tStar)) ≤
          (charSpeed1 (u rStar tStar) (h rStar tStar) /
            charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2 *
            ((γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2)) *
          weightedBeta γ (h rStar tStar)
            (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
              (partialR h rStar tStar) (partialR u rStar tStar)) :=
        mul_le_mul_of_nonpos_right hfac_le (by linarith)
      linarith
    have hsplit :
        (m : ℝ) * charSpeed1 (u rStar tStar) (h rStar tStar) /
            (2 * rStar * charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2) *
          ((γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2) *
          weightedBeta γ (h rStar tStar)
            (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
              (partialR h rStar tStar) (partialR u rStar tStar)) =
        ((m : ℝ) / (2 * rStar)) *
          ((charSpeed1 (u rStar tStar) (h rStar tStar) /
            charSpeed2 (u rStar tStar) (h rStar tStar) ^ 2 *
            ((γ - 1) / 2 * u rStar tStar ^ 2 - h rStar tStar ^ 2)) *
          weightedBeta γ (h rStar tStar)
            (gradBeta m γ rStar (h rStar tStar) (u rStar tStar)
              (partialR h rStar tStar) (partialR u rStar tStar))) := by ring
    rw [hsplit]
    have h1 := mul_le_mul hmr_ge hprod1 (by positivity) hmr_pos.le
    have h2 : ((m : ℝ) * uBarHi / (2 * r₂)) * βBarHi =
        ((m : ℝ) / (2 * r₂)) * (uBarHi * βBarHi) := by ring
    linarith
  have hthr_gap :
      ((γ + 1) / 4) * (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
          alphaLowerStar m γ r₀ hBarHi uBarLo ^ 2 <
        ((m : ℝ) * uBarHi / (2 * r₂)) * βBarHi := by
    have hthr_mul :
        ((γ + 1) / 4) * (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) * αBarLo ^ 2 =
        ((m : ℝ) * uBarHi / (2 * r₂)) *
          betaThresholdLower m γ r₂ hBarLo uBarHi αBarLo := by
      rw [betaThresholdLower_def]
      field_simp [hm_pos.ne', huHi_pos.ne', (hr₀.trans hr₀₂).ne']
      ring
    have hα_sq : alphaLowerStar m γ r₀ hBarHi uBarLo ^ 2 ≤ αBarLo ^ 2 :=
      pow_le_pow_left₀ hαs_pos.le hαLo 2
    have hpow_pos : 0 < (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) :=
      Real.rpow_pos_of_pos hbase _
    have hstep1 :
        ((γ + 1) / 4) * (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
            alphaLowerStar m γ r₀ hBarHi uBarLo ^ 2 ≤
          ((γ + 1) / 4) * (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) * αBarLo ^ 2 := by
      gcongr
    have hstep2 :
        ((m : ℝ) * uBarHi / (2 * r₂)) *
            betaThresholdLower m γ r₂ hBarLo uBarHi αBarLo <
          ((m : ℝ) * uBarHi / (2 * r₂)) * βBarHi := by
      have : 0 < (m : ℝ) * uBarHi / (2 * r₂) :=
        div_pos (mul_pos hm_pos huHi_pos) (mul_pos two_pos (hr₀.trans hr₀₂))
      gcongr
    linarith
  linarith

private lemma char2_exit_alpha_upper
    {m : ℕ} {γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {r₂c : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hm : 0 < m) (hγ : 3 ≤ γ) (hr₀ : 0 < r₀) (hhLo : 0 < hBarLo) (hh : hBarLo < hBarHi)
    (hh_u : hBarHi < (1 / 2) * uBarHi)
    (hγ_sup : γ = 3 ∨ hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi)
    (hu : uBarHi < uBarLo) (hβ_pos : 0 < βBarHi)
    (htStar_pos : 0 < tStar)
    (hr₂c_end : r₂c tStar = rStar) (hr₂c_ode : IsCharCurve2On h u r₂c (Set.Icc 0 tStar))
    (hr₂c_U : ∀ s ∈ Set.Icc 0 tStar, (r₂c s, s) ∈ U)
    (hr₂c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₂c s)
    (hh₀ : hBarLo < h (r₂c 0) 0) (hα₀ : weightedAlphaAt m γ h u (r₂c 0) 0 < αBarHi)
    (hr₂c_cl : ∀ s ∈ Set.Icc 0 tStar,
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₂c s, s)) :
    weightedAlphaAt m γ h u rStar tStar < alphaUpperStar γ hBarLo hBarHi αBarHi := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hhHi_pos : 0 < hBarHi := hhLo.trans hh
  have huHi_pos : 0 < uBarHi := by linarith
  have hbase : 0 < Real.exp (-1) * hBarLo := mul_pos (Real.exp_pos _) hhLo
  obtain ⟨hU₀_open, _, _, hq_c1⟩ := nondegLocus_properties (m := m) (γ := γ) hU hsol
  have hr₂c_U₀ : ∀ s ∈ Set.Icc 0 tStar, (r₂c s, s) ∈ NondegLocus U h u := fun s hs ↦ by
    have hcl := hr₂c_cl s hs
    exact mem_nondegLocus_of_bounds (hr₂c_U s hs) hhLo huHi_pos hcl.2.1 hcl.2.2.1 hcl.2.2.2.2.1
  have hcont : ContinuousOn (fun τ ↦ dualWeightedAlphaAt m γ h u (r₂c τ) τ) (Set.Icc 0 tStar) :=
    continuousOn_comp_curve hq_c1.continuousOn (fun s hs ↦ (hr₂c_ode s hs).differentiableAt)
      hr₂c_U₀
  have hderiv : ∀ s ∈ Set.Ioo 0 tStar,
      HasDerivAt (fun τ ↦ dualWeightedAlphaAt m γ h u (r₂c τ) τ)
        (charDeriv2 (u (r₂c s) s) (h (r₂c s) s)
          (partialT (dualWeightedAlphaAt m γ h u) (r₂c s) s)
          (partialR (dualWeightedAlphaAt m γ h u) (r₂c s) s)) s := fun s hs ↦
    hasDerivAt_c1_comp_char2 hU₀_open hq_c1 (hr₂c_U₀ s (Set.Ioo_subset_Icc_self hs))
      (hr₂c_ode s (Set.Ioo_subset_Icc_self hs))
  have hanti : AntitoneOn (fun τ ↦ dualWeightedAlphaAt m γ h u (r₂c τ) τ) (Set.Icc 0 tStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 tStar) hcont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s hs).deriv]
      have hsIcc := Set.Ioo_subset_Icc_self hs
      have hcl := hr₂c_cl s hsIcc
      have hpt := hr₂c_U₀ s hsIcc
      have hd_q := charDeriv2_dualWeightedAlpha_eq hU hsol (by linarith) hpt.1 hpt.2.2.1 hpt.2.2.2
      change charDeriv2 (u (r₂c s) s) (h (r₂c s) s)
        (partialT (dualWeightedAlphaAt m γ h u) (r₂c s) s)
        (partialR (dualWeightedAlphaAt m γ h u) (r₂c s) s) = _ at hd_q
      rw [hd_q]
      have hh_pos : 0 < h (r₂c s) s := hpt.2.1
      have hr_pos : 0 < r₂c s := hr₀.trans_le (hr₂c_r s hsIcc)
      have hc2_neg : charSpeed2 (u (r₂c s) s) (h (r₂c s) s) < 0 :=
        hcl.2.2.2.2.1.trans_lt (by linarith)
      have hc1_neg : charSpeed1 (u (r₂c s) s) (h (r₂c s) s) < 0 := by
        rw [charSpeed1_def]
        linarith [hcl.2.1, hh_pos]
      have hαs_pos : 0 < alphaLowerStar m γ r₀ hBarHi uBarLo :=
        alphaLowerStar_pos hm hr₀ hhHi_pos (huHi_pos.trans hu)
      have hα_pos : 0 < weightedAlpha γ (h (r₂c s) s)
          (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
            (partialR h (r₂c s) s) (partialR u (r₂c s) s)) :=
        hαs_pos.trans_le hcl.2.2.2.2.2.1
      have hpow_neg_mu : 0 < h (r₂c s) s ^ (-dualWeightExponent γ) :=
        Real.rpow_pos_of_pos hh_pos _
      have hterm2_nonpos :
          (m : ℝ) * u (r₂c s) s ^ 2 *
              (charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 + (γ - 3) * h (r₂c s) s ^ 2) /
            (r₂c s * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) *
              charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) *
            (h (r₂c s) s ^ (-dualWeightExponent γ) *
              weightedAlpha γ (h (r₂c s) s)
                (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                  (partialR h (r₂c s) s) (partialR u (r₂c s) s))) ≤ 0 := by
        have hnum : 0 ≤ (m : ℝ) * u (r₂c s) s ^ 2 *
            (charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 + (γ - 3) * h (r₂c s) s ^ 2) := by
          have : 0 ≤ (γ - 3) * h (r₂c s) s ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          positivity
        have hden : r₂c s * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) *
            charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr_pos hc1_neg)
            (sq_pos_of_ne_zero hc2_neg.ne)
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hnum hden.le)
          (mul_nonneg hpow_neg_mu.le hα_pos.le)
      have hpart1 :
          ((γ + 1) / 2) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) ≤
          (γ + 1) / 4 * h (r₂c s) s ^ (-weightExponent γ) *
            weightedAlpha γ (h (r₂c s) s)
              (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                (partialR h (r₂c s) s) (partialR u (r₂c s) s)) := by
        have hpow_ge : hBarHi ^ (-weightExponent γ) ≤ h (r₂c s) s ^ (-weightExponent γ) :=
          rpow_neg_weight_le hγ hh_pos hcl.2.2.2.1
        have hα_ge : (2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ ≤
            weightedAlpha γ (h (r₂c s) s)
              (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                (partialR h (r₂c s) s) (partialR u (r₂c s) s)) := hcl.2.2.2.2.2.1
        have hpow_hi_pos : 0 < hBarHi ^ (-weightExponent γ) := Real.rpow_pos_of_pos hhHi_pos _
        have hpow_hi_nonneg : 0 ≤ hBarHi ^ weightExponent γ :=
          (Real.rpow_pos_of_pos hhHi_pos _).le
        have hcoeff_nonneg : 0 ≤ 2 * (m : ℝ) * (uBarLo + hBarHi) / r₀ :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) hr₀.le
        have h1 : hBarHi ^ (-weightExponent γ) *
              ((2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ) ≤
            h (r₂c s) s ^ (-weightExponent γ) *
              weightedAlpha γ (h (r₂c s) s)
                (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                  (partialR h (r₂c s) s) (partialR u (r₂c s) s)) :=
          mul_le_mul hpow_ge hα_ge (mul_nonneg hcoeff_nonneg hpow_hi_nonneg)
            (Real.rpow_pos_of_pos hh_pos _).le
        have hcancel : hBarHi ^ (-weightExponent γ) * hBarHi ^ weightExponent γ = 1 := by
          rw [← Real.rpow_add hhHi_pos, neg_add_cancel, Real.rpow_zero]
        have h2 : ((γ + 1) / 4) * (hBarHi ^ (-weightExponent γ) *
              ((2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ)) ≤
            ((γ + 1) / 4) * (h (r₂c s) s ^ (-weightExponent γ) *
              weightedAlpha γ (h (r₂c s) s)
                (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                  (partialR h (r₂c s) s) (partialR u (r₂c s) s))) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have heq_l : ((γ + 1) / 2) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) =
            ((γ + 1) / 4) * (hBarHi ^ (-weightExponent γ) *
              ((2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ)) := by
          calc
            ((γ + 1) / 2) * ((m : ℝ) * (uBarLo + hBarHi) / r₀)
                = ((γ + 1) / 4) * ((2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * 1) := by ring
            _ = ((γ + 1) / 4) * ((2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) *
                  (hBarHi ^ (-weightExponent γ) * hBarHi ^ weightExponent γ)) := by rw [hcancel]
            _ = _ := by ring
        linarith
      have hbrace_nonneg :
          0 ≤ (γ + 1) / 4 * h (r₂c s) s ^ (-weightExponent γ) *
              weightedAlpha γ (h (r₂c s) s)
                (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                  (partialR h (r₂c s) s) (partialR u (r₂c s) s)) +
            (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
              (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) *
              ((γ - 1) / 2 * u (r₂c s) s ^ 2 - h (r₂c s) s ^ 2) := by
        rcases hγ_sup with rfl | hγ_small
        · have hid :
              (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) *
                (((3 : ℝ) - 1) / 2 * u (r₂c s) s ^ 2 - h (r₂c s) s ^ 2) =
              ((m : ℝ) / (2 * r₂c s)) *
                (charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                  charSpeed2 (u (r₂c s) s) (h (r₂c s) s)) *
                charSpeed1 (u (r₂c s) s) (h (r₂c s) s) := by
            rw [charSpeed1_def, charSpeed2_def]
            rw [charSpeed2_def] at hc2_neg
            field_simp [hr_pos.ne', hc2_neg.ne]
            ring
          have hratio_le3 : charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
              charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ≤ 3 := by
            rw [div_le_iff_of_neg hc2_neg, charSpeed1_def, charSpeed2_def]
            linarith [hcl.2.1, hcl.2.2.2.1]
          have hc1_ge : -(uBarLo + 2 * hBarHi) ≤ charSpeed1 (u (r₂c s) s) (h (r₂c s) s) := by
            rw [charSpeed1_def]; linarith [hcl.1, hcl.2.2.2.1]
          have hmr_le : (m : ℝ) / (2 * r₂c s) ≤ (m : ℝ) / (2 * r₀) :=
            div_le_div_of_nonneg_left hm_pos.le (by positivity) (by linarith [hr₂c_r s hsIcc])
          have hratio_nonneg : 0 ≤ charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
              charSpeed2 (u (r₂c s) s) (h (r₂c s) s) :=
            div_nonneg_of_nonpos hc1_neg.le hc2_neg.le
          have ha_nonneg : 0 ≤ ((m : ℝ) / (2 * r₂c s)) *
              (charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                charSpeed2 (u (r₂c s) s) (h (r₂c s) s)) := by positivity
          have h1 : ((m : ℝ) / (2 * r₂c s)) *
              (charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                charSpeed2 (u (r₂c s) s) (h (r₂c s) s)) ≤ ((m : ℝ) / (2 * r₀)) * 3 :=
            mul_le_mul hmr_le hratio_le3 hratio_nonneg (by positivity)
          have h2a := mul_le_mul_of_nonpos_right h1 (by linarith : -(uBarLo + 2 * hBarHi) ≤ 0)
          have h2b := mul_le_mul_of_nonneg_left hc1_ge ha_nonneg
          have h3 : -(3 * (m : ℝ) * (uBarLo + 2 * hBarHi) / (2 * r₀)) =
              ((m : ℝ) / (2 * r₀)) * 3 * (-(uBarLo + 2 * hBarHi)) := by ring
          have hgap_pos : 0 < ((3 + 1) / 2) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) -
              3 * (m : ℝ) * (uBarLo + 2 * hBarHi) / (2 * r₀) := by
            have hnum_pos : 0 < (m : ℝ) * (uBarLo - 2 * hBarHi) := mul_pos hm_pos (by linarith)
            have hdiff_eq : ((3 + 1) / 2) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) -
                3 * (m : ℝ) * (uBarLo + 2 * hBarHi) / (2 * r₀) =
                (m : ℝ) * (uBarLo - 2 * hBarHi) / (2 * r₀) := by ring
            rw [hdiff_eq]; positivity
          linarith
        · have h6 : 6 * hBarHi ≤ uBarHi := by
            have hden : (0 : ℝ) < 3 * (γ - 1) := by linarith
            have hdiv_le : hBarHi ≤ uBarHi / (3 * (γ - 1)) := by
              calc
                hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi := hγ_small
                _ = uBarHi / (3 * (γ - 1)) := by ring
            have hmul : (3 * (γ - 1)) * hBarHi ≤ uBarHi := (le_div_iff₀' hden).1 hdiv_le
            have h6_le : 6 * hBarHi ≤ (3 * (γ - 1)) * hBarHi :=
              mul_le_mul_of_nonneg_right (by linarith) hhHi_pos.le
            linarith
          have hh6u : 6 * h (r₂c s) s ≤ -u (r₂c s) s := by linarith [hcl.2.1, hcl.2.2.2.1]
          have hu_neg : u (r₂c s) s < 0 := hcl.2.1.trans_lt (by linarith)
          have hu_sq_pos : 0 < u (r₂c s) s ^ 2 := sq_pos_of_ne_zero hu_neg.ne
          have hc2_bound : charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ≤ (5 / 6) * u (r₂c s) s := by
            rw [charSpeed2_def]; linarith
          have hc2_sq : (25 / 36) * u (r₂c s) s ^ 2 ≤
              charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 := by
            have hsq : ((5 / 6) * u (r₂c s) s) ^ 2 ≤ charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 :=
              sq_le_sq.2 (by
                rw [abs_of_nonpos (by linarith : (5 / 6) * u (r₂c s) s ≤ 0),
                  abs_of_nonpos hc2_neg.le]
                linarith)
            linarith [show ((5 / 6) * u (r₂c s) s) ^ 2 = (25 / 36) * u (r₂c s) s ^ 2 by ring]
          have hc2_sq_pos : 0 < charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 :=
            sq_pos_of_ne_zero hc2_neg.ne
          have hquad_le : (γ - 1) / 2 * u (r₂c s) s ^ 2 - h (r₂c s) s ^ 2 ≤
              (γ - 1) / 2 * u (r₂c s) s ^ 2 := by linarith [sq_nonneg (h (r₂c s) s)]
          have hc1_ge : -(uBarLo + 2 * hBarHi) ≤ charSpeed1 (u (r₂c s) s) (h (r₂c s) s) := by
            rw [charSpeed1_def]; linarith [hcl.1, hcl.2.2.2.1]
          have hpart2 :
              -(9 * (γ - 1) / 25) * ((m : ℝ) * (uBarLo + 2 * hBarHi) / r₀) ≤
              (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) *
                ((γ - 1) / 2 * u (r₂c s) s ^ 2 - h (r₂c s) s ^ 2) := by
            have hden_pos : 0 < 2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 :=
              mul_pos (by positivity) hc2_sq_pos
            have hden0_pos : 0 < 2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2) :=
              mul_pos (by positivity) (mul_pos (by norm_num) hu_sq_pos)
            have hden_ge : 2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2) ≤
                2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2 :=
              mul_le_mul (by linarith [hr₂c_r s hsIcc]) hc2_sq
                (mul_nonneg (by norm_num) hu_sq_pos.le) (by positivity)
            have hfrac_ge : (m : ℝ) * (-(uBarLo + 2 * hBarHi)) /
                  (2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2)) ≤
                (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                  (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) := by
              rw [div_le_div_iff₀ hden0_pos hden_pos]
              have hnum_le : (m : ℝ) * (-(uBarLo + 2 * hBarHi)) ≤
                  (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) :=
                mul_le_mul_of_nonneg_left hc1_ge hm_pos.le
              have h1 : (m : ℝ) * (-(uBarLo + 2 * hBarHi)) *
                    (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) ≤
                  (m : ℝ) * (-(uBarLo + 2 * hBarHi)) *
                    (2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2)) :=
                mul_le_mul_of_nonpos_left hden_ge
                  (mul_nonpos_of_nonneg_of_nonpos hm_pos.le (by linarith))
              have h2 : (m : ℝ) * (-(uBarLo + 2 * hBarHi)) *
                    (2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2)) ≤
                  (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) *
                    (2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2)) :=
                mul_le_mul_of_nonneg_right hnum_le hden0_pos.le
              linarith
            have hstep1 :
                (m : ℝ) * (-(uBarLo + 2 * hBarHi)) /
                    (2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2)) *
                  ((γ - 1) / 2 * u (r₂c s) s ^ 2) ≤
                (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                  (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) *
                  ((γ - 1) / 2 * u (r₂c s) s ^ 2) :=
              mul_le_mul_of_nonneg_right hfrac_ge (mul_nonneg (by linarith) hu_sq_pos.le)
            have hstep2 :
                (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                  (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) *
                  ((γ - 1) / 2 * u (r₂c s) s ^ 2) ≤
                (m : ℝ) * charSpeed1 (u (r₂c s) s) (h (r₂c s) s) /
                  (2 * r₂c s * charSpeed2 (u (r₂c s) s) (h (r₂c s) s) ^ 2) *
                  ((γ - 1) / 2 * u (r₂c s) s ^ 2 - h (r₂c s) s ^ 2) :=
              mul_le_mul_of_nonpos_left hquad_le
                (div_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos hm_pos.le hc1_neg.le) hden_pos.le)
            have hid_l : -(9 * (γ - 1) / 25) * ((m : ℝ) * (uBarLo + 2 * hBarHi) / r₀) =
                (m : ℝ) * (-(uBarLo + 2 * hBarHi)) /
                  (2 * r₀ * ((25 / 36) * u (r₂c s) s ^ 2)) *
                  ((γ - 1) / 2 * u (r₂c s) s ^ 2) := by
              field_simp [hr₀.ne', hu_neg.ne]
              ring
            linarith
          have hub_le : uBarLo + 2 * hBarHi ≤ (4 / 3) * (uBarLo + hBarHi) := by linarith
          have hpos_m : 0 ≤ (m : ℝ) * (uBarLo + hBarHi) / r₀ :=
            div_nonneg (mul_nonneg hm_pos.le (by linarith)) hr₀.le
          have hpos_m' : 0 ≤ ((γ + 1) / 2) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) :=
            mul_nonneg (by linarith) hpos_m
          have hstep_c1 :
              (9 * (γ - 1) / 25) * ((m : ℝ) * (uBarLo + 2 * hBarHi) / r₀) ≤
              (12 * (γ - 1) / 25) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) := by
            calc
              (9 * (γ - 1) / 25) * ((m : ℝ) * (uBarLo + 2 * hBarHi) / r₀)
                  ≤ (9 * (γ - 1) / 25) * ((m : ℝ) * ((4 / 3) * (uBarLo + hBarHi)) / r₀) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hub_le hm_pos.le)
                        hr₀.le)
                      (by linarith)
              _ = (12 * (γ - 1) / 25) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) := by ring
          have hstep_c2 :
              (12 * (γ - 1) / 25) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) ≤
              ((γ + 1) / 2) * ((m : ℝ) * (uBarLo + hBarHi) / r₀) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos_m
          linarith
      have hdiff_neg :
          weightedBeta γ (h (r₂c s) s)
              (gradBeta m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                (partialR h (r₂c s) s) (partialR u (r₂c s) s)) -
            weightedAlpha γ (h (r₂c s) s)
              (gradAlpha m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
                (partialR h (r₂c s) s) (partialR u (r₂c s) s)) ≤ 0 := by
        have hβ_le : weightedBeta γ (h (r₂c s) s)
            (gradBeta m γ (r₂c s) (h (r₂c s) s) (u (r₂c s) s)
              (partialR h (r₂c s) s) (partialR u (r₂c s) s)) ≤ -βBarHi := hcl.2.2.2.2.2.2.2
        linarith [hβ_le, hα_pos]
      have hterm1_nonpos := mul_nonpos_of_nonneg_of_nonpos hbrace_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpow_neg_mu.le hdiff_neg)
      linarith
  have hle := hanti ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
  dsimp only at hle
  rw [hr₂c_end, dualWeightedAlphaAt_def, dualWeightedAlphaAt_def] at hle
  have hh_star_pos : 0 < h rStar tStar :=
    lt_of_lt_of_le hbase (hr₂c_end ▸ (hr₂c_cl tStar ⟨htStar_pos.le, le_rfl⟩).2.2.1)
  have hh_star_le : h rStar tStar ≤ hBarHi :=
    hr₂c_end ▸ (hr₂c_cl tStar ⟨htStar_pos.le, le_rfl⟩).2.2.2.1
  have hh_zero_pos : 0 < h (r₂c 0) 0 := hhLo.trans hh₀
  have hmul_star :
      weightedAlphaAt m γ h u rStar tStar ≤
        (h rStar tStar / h (r₂c 0) 0) ^ dualWeightExponent γ *
          weightedAlphaAt m γ h u (r₂c 0) 0 := by
    have hpow_pos : 0 < h rStar tStar ^ dualWeightExponent γ :=
      Real.rpow_pos_of_pos hh_star_pos _
    have hpow_inv : h rStar tStar ^ dualWeightExponent γ *
        h rStar tStar ^ (-dualWeightExponent γ) = 1 := by
      rw [← Real.rpow_add hh_star_pos, add_neg_cancel, Real.rpow_zero]
    have hdiv_rpow : (h rStar tStar / h (r₂c 0) 0) ^ dualWeightExponent γ =
        h rStar tStar ^ dualWeightExponent γ * h (r₂c 0) 0 ^ (-dualWeightExponent γ) := by
      rw [Real.div_rpow hh_star_pos.le hh_zero_pos.le,
        Real.rpow_neg hh_zero_pos.le, div_eq_mul_inv]
    calc
      weightedAlphaAt m γ h u rStar tStar
          = h rStar tStar ^ dualWeightExponent γ *
              (h rStar tStar ^ (-dualWeightExponent γ) * weightedAlphaAt m γ h u rStar tStar) := by
            rw [← mul_assoc, hpow_inv, one_mul]
      _ ≤ h rStar tStar ^ dualWeightExponent γ *
            (h (r₂c 0) 0 ^ (-dualWeightExponent γ) * weightedAlphaAt m γ h u (r₂c 0) 0) :=
          mul_le_mul_of_nonneg_left hle hpow_pos.le
      _ = (h rStar tStar / h (r₂c 0) 0) ^ dualWeightExponent γ *
            weightedAlphaAt m γ h u (r₂c 0) 0 := by
          rw [hdiv_rpow]
          ring
  have hratio_lt : (h rStar tStar / h (r₂c 0) 0) ^ dualWeightExponent γ <
      (hBarHi / hBarLo) ^ dualWeightExponent γ := by
    have hratio_lt1 : h rStar tStar / h (r₂c 0) 0 < hBarHi / hBarLo := by
      have h1 : h rStar tStar / h (r₂c 0) 0 ≤ hBarHi / h (r₂c 0) 0 :=
        div_le_div_of_nonneg_right hh_star_le hh_zero_pos.le
      have h2 : hBarHi / h (r₂c 0) 0 < hBarHi / hBarLo :=
        div_lt_div_of_pos_left hhHi_pos hhLo hh₀
      linarith
    exact Real.rpow_lt_rpow (div_nonneg hh_star_pos.le hh_zero_pos.le) hratio_lt1
      (dualWeightExponent_pos hγ)
  have hα₀_pos : 0 < weightedAlphaAt m γ h u (r₂c 0) 0 :=
    (alphaLowerStar_pos hm hr₀ hhHi_pos (huHi_pos.trans hu)).trans_le
      (hr₂c_cl 0 ⟨le_rfl, htStar_pos.le⟩).2.2.2.2.2.1
  rw [alphaUpperStar_def]
  have hratio_pos : 0 < (h rStar tStar / h (r₂c 0) 0) ^ dualWeightExponent γ :=
    Real.rpow_pos_of_pos (div_pos hh_star_pos hh_zero_pos) _
  calc
    weightedAlphaAt m γ h u rStar tStar
        ≤ (h rStar tStar / h (r₂c 0) 0) ^ dualWeightExponent γ *
            weightedAlphaAt m γ h u (r₂c 0) 0 := hmul_star
    _ < (hBarHi / hBarLo) ^ dualWeightExponent γ * αBarHi :=
        mul_lt_mul'' hratio_lt hα₀ hratio_pos.le hα₀_pos.le

private lemma char2_exit_contradictions
    {m : ℕ} {γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T rStar tStar : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hinit : IsSupersonicInwardInitialData
      m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hγ_sup : γ = 3 ∨ hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi)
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
    alphaLowerStar m γ r₀ hBarHi uBarLo < weightedAlphaAt m γ h u rStar tStar ∧
      weightedAlphaAt m γ h u rStar tStar < alphaUpperStar γ hBarLo hBarHi αBarHi := by
  obtain ⟨hm, hγ, hr₀, hr₀₁, hr₁₂, hhLo, hh, hh_u, hu, hαLo_pos, hα, hβ_pos, hαLo, hβ_thr,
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
  obtain ⟨r₂c, hr₂c_end, hr₂c_ode, hr₂c_mem', hr₂c_zero⟩ :=
    exists_char2_in_charLensOmega (T := tStar) (tStar := tStar) hU (hOmega_sub.trans hOmegaU)
      (hsol.1.of_le one_le_two) (hsol.2.1.of_le one_le_two)
      (fun t ht ↦ hrBar₁_curve t (hSub_tStar ht))
      (fun t ht ↦ hrBar₂_curve t (hSub_tStar ht))
      (fun t ht ↦ hord t (hSub_tStar ht))
      hh_pos_Ω ⟨htStar_pos.le, le_rfl, hpStar.2.2.1, hpStar.2.2.2⟩
  have hr₂c_mem : ∀ s ∈ Set.Icc 0 tStar, (r₂c s, s) ∈ charLensOmega rBar₁ rBar₂ T :=
    fun s hs ↦ hOmega_sub (hr₂c_mem' s hs)
  have hr₂c_U : ∀ s ∈ Set.Icc 0 tStar, (r₂c s, s) ∈ U := fun s hs ↦ hOmegaU (hr₂c_mem s hs)
  have hr₂c_cl : ∀ s ∈ Set.Icc 0 tStar,
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₂c s, s) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hbefore (r₂c s, s) (hr₂c_mem s hs) hlt).toClosure
    · rw [heq]
      exact hclosure_slice (r₂c tStar)
        ⟨heq ▸ (hr₂c_mem s hs).2.2.1, heq ▸ (hr₂c_mem s hs).2.2.2⟩
  have hr₂c_before : ∀ s ∈ Set.Ico 0 tStar,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r₂c s, s) :=
    fun s hs ↦ hbefore (r₂c s, s) (hr₂c_mem s ⟨hs.1, hs.2.le⟩) hs.2
  have hr₂c_zero_Icc : r₂c 0 ∈ Set.Icc r₁ r₂ := by
    rw [← hrBar₁₀, ← hrBar₂₀]
    exact hr₂c_zero
  have hhHi_pos : 0 < hBarHi := hhLo.trans hh
  have huHi_pos : 0 < uBarHi := by linarith
  have hrBar₂_anti : AntitoneOn rBar₂ (Set.Icc 0 tStar) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 tStar)
      (fun s hs ↦ (hrBar₂_curve s (hSub_tStar hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hd := hrBar₂_curve s (hSub_tStar (Set.Ioo_subset_Icc_self hs))
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hsIcc := Set.Ioo_subset_Icc_self hs
        rw [(hrBar₂_curve s (hSub_tStar hsIcc)).deriv]
        have hcl2 := (hbefore (rBar₂ s, s)
          ⟨hsIcc.1, hsIcc.2.trans hpStar.2.1, hord s (hSub_tStar hsIcc), le_rfl⟩ hs.2).toClosure
        have hh2_pos : 0 < h (rBar₂ s) s :=
          lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hcl2.2.2.1
        linarith [hcl2.2.1])
  have hrBar₁_lower : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ rBar₁ s := by
    have hsum_nonneg : 0 ≤ uBarLo + 2 * hBarHi := by linarith
    have hderiv1 : ∀ s ∈ Set.Ioo 0 tStar,
        HasDerivAt (fun τ ↦ rBar₁ τ + (uBarLo + 2 * hBarHi) * τ)
          (u (rBar₁ s) s + h (rBar₁ s) s + (uBarLo + 2 * hBarHi)) s := fun s hs ↦
      (hrBar₁_curve s (hSub_tStar (Set.Ioo_subset_Icc_self hs))).add
        (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul (uBarLo + 2 * hBarHi))
    have hmono1 : MonotoneOn (fun τ ↦ rBar₁ τ + (uBarLo + 2 * hBarHi) * τ) (Set.Icc 0 tStar) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar)
        (fun s hs ↦ ((hrBar₁_curve s (hSub_tStar hs)).continuousAt.continuousWithinAt).add
          (continuousWithinAt_const.mul continuousWithinAt_id))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hderiv1 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hderiv1 s hs).deriv]
          have hsIcc := Set.Ioo_subset_Icc_self hs
          have hcl1 := (hbefore (rBar₁ s, s)
            ⟨hsIcc.1, hsIcc.2.trans hpStar.2.1, le_rfl, hord s (hSub_tStar hsIcc)⟩ hs.2).toClosure
          have hh1_pos : 0 < h (rBar₁ s) s :=
            lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hcl1.2.2.1
          linarith [hcl1.1])
    have hT_r := (le_maxExistenceTimeBounds hγ hhLo hhHi_pos (huHi_pos.trans hu)
      (hαLo_pos.trans hα) hT).1
    intro s hs
    have hle := hmono1 ⟨le_rfl, htStar_pos.le⟩ hs hs.1
    simp only [mul_zero, add_zero, hrBar₁₀] at hle
    have hst : (uBarLo + 2 * hBarHi) * s ≤ (uBarLo + 2 * hBarHi) * T :=
      mul_le_mul_of_nonneg_left (hs.2.trans hpStar.2.1) hsum_nonneg
    linarith
  have hr₂c_r : ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₂c s ∧ r₂c s ≤ r₂ := fun s hs ↦
    ⟨(hrBar₁_lower s hs).trans (hr₂c_mem' s hs).2.2.1,
      (hr₂c_mem' s hs).2.2.2.trans (by
        have := hrBar₂_anti ⟨le_rfl, htStar_pos.le⟩ hs hs.1
        rwa [hrBar₂₀] at this)⟩
  have hP_cl := hclosure_slice rStar ⟨hpStar.2.2.1, hpStar.2.2.2⟩
  obtain ⟨hh₀_gt, _, _, _⟩ := hinit_hu (r₂c 0) hr₂c_zero_Icc
  obtain ⟨_, hα₀_lt, _⟩ := hinit_ab (r₂c 0) hr₂c_zero_Icc
  exact ⟨char2_exit_alpha_lower hU hsol hm hγ hr₀ (hr₀₁.trans hr₁₂) hhLo hh_u huHi_pos hu hβ_pos
      hαLo hβ_thr htStar_pos hr₂c_end hr₂c_ode hr₂c_U hr₂c_r hr₂c_before hP_cl,
    char2_exit_alpha_upper hU hsol hm hγ hr₀ hhLo hh hh_u hγ_sup hu hβ_pos
      htStar_pos hr₂c_end hr₂c_ode hr₂c_U (fun s hs ↦ (hr₂c_r s hs).1) hh₀_gt hα₀_lt hr₂c_cl⟩

/-! ### 2. Main Invariant-Region Theorem (Lemma 3.1) -/

/-- **Invariant-region theorem (Lemma 3.1, `\eqref{3.8}`)**:
For $\gamma \ge 3$ and any `C²` smooth radial compressible Euler solution $(h, u)$ on an open
neighborhood $U$ of the characteristic lens $\Omega_T$ ($0 \le T \le \widetilde{T}$, with
$\bar{r}_1(t) \le \bar{r}_2(t)$ on $[0, T]$) satisfying the supersonic inward initial-data
conditions on $[r_1, r_2]$ (together with `hγ_sup`, which holds automatically when $\gamma = 3$
and provides the weakly-sonic bound $\overline{h} \le \frac{1}{3(\gamma - 1)}\overline{u}$
required by `\eqref{3.23}` when $\gamma > 3$), every point $(r, t) \in \Omega_T$ lies strictly
inside the invariant region:
$-(\underline{u} + \overline{h}) < u(r, t) < -\overline{u}$,
$e^{-1}\underline{h} < h(r, t) < \overline{h}$,
$c_2(r, t) < -\frac{1}{2}\overline{u}$,
$\alpha_* < \tilde{\alpha}(r, t) < \alpha^*$, and
$\tilde{\beta}(r, t) < -\overline{\beta}$. -/
theorem invariantRegion_on_charLensOmega
    {m : ℕ} {γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hinit : IsSupersonicInwardInitialData
      m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hγ_sup : γ = 3 ∨ hBarHi ≤ (1 / (3 * (γ - 1))) * uBarHi)
    (hT0 : 0 ≤ T)
    (hT : T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi)
    (hrBar₁_curve : IsCharCurve2On h u rBar₁ (Set.Icc 0 T))
    (hrBar₂_curve : IsCharCurve1On h u rBar₂ (Set.Icc 0 T))
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U) :
    ∀ p ∈ charLensOmega rBar₁ rBar₂ T,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p := by
  by_contra hnot
  obtain ⟨rStar, tStar, hpStar, htStar_pos, hbefore, hclosure_slice, hnot_pt⟩ :=
    exists_first_exit_in_charLensOmega hU hsol hinit hT0
      (fun t ht ↦ (hrBar₁_curve t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hrBar₂_curve t ht).continuousAt.continuousWithinAt)
      hrBar₁₀ hrBar₂₀ hord hOmegaU hnot
  obtain ⟨h1, h2, h3, h4, h5, h8⟩ :=
    char1_exit_contradictions hU hsol hinit hT hrBar₁_curve hrBar₂_curve hrBar₁₀ hrBar₂₀
      hord hOmegaU hpStar htStar_pos hbefore hclosure_slice
  obtain ⟨h6, h7⟩ :=
    char2_exit_contradictions hU hsol hinit hγ_sup hT hrBar₁_curve hrBar₂_curve hrBar₁₀ hrBar₂₀
      hord hOmegaU hpStar htStar_pos hbefore hclosure_slice
  exact hnot_pt ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end

end

end Papers.arxiv_2511_15180
