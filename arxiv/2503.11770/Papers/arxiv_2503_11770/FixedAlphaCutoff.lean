module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11770.CutoffBounds

/-!
# High-Dimensional Cutoff Phenomenon Along Fixed Scaling Exponent $\alpha$

Formalization of Theorem `\label{th:main}` and Section `\label{sec:initialdata}` (for fixed
$\alpha \in (0, 1/2) \cup (1/2, \infty)$ and polynomial initial ball radius $r\,d^\theta$) of
Djalil Chafaï, Max Fathi, and Nikita Simonov, *On the cutoff phenomenon for fast diffusion and
porous medium equations* (`arXiv:2503.11770`), proved under standard Lean axioms.
-/

@[expose] public section

public noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Asymptotic helpers along logarithmic times $t_d = c \log d$ -/

private lemma fpScaleA_log_eq {α : ℝ} (c : ℝ) {d : ℕ} (hα : 0 < α) (hd : 2 ≤ d) :
    let u := (d : ℝ) ^ (-c / α)
    fpScaleA α (c * Real.log (d : ℝ)) = (1 - u) ^ α := by
  intro u
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
  rw [fpScaleA_of_ne hα.ne']
  congr 2
  rw [show -(c * Real.log (d : ℝ)) / α = Real.log (d : ℝ) * (-c / α) by ring,
    Real.exp_mul, Real.exp_log hd_pos]

private lemma tendsto_dim_rpow_neg_div_atTop {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-c / α)) atTop (𝓝 0) := by
  have hexp : 0 < c / α := div_pos hc hα
  exact ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).congr
    (fun d ↦ by simp [neg_div])

private lemma tendsto_fixedAlphaSecondMoment_div_dim {α : ℝ}
    (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) :
    Tendsto (fun d : ℕ ↦ fixedAlphaSecondMoment d α / (d : ℝ)) atTop
      (𝓝 ((2 * Real.pi * Real.exp 1) ^ (2 * α - 1))) := by
  rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
  · have hlim := tendsto_pmeSecondMomentFormula_div_dim hα0 hα_lt
    have heq : 1 / (2 * Real.pi * Real.exp 1) ^ (1 - 2 * α) =
        (2 * Real.pi * Real.exp 1) ^ (2 * α - 1) := by
      rw [one_div, ← Real.rpow_neg (by positivity), neg_sub]
    rw [heq] at hlim
    refine hlim.congr fun d ↦ ?_
    rw [fixedAlphaSecondMoment_of_lt d hα_lt]
  · refine (tendsto_fdeSecondMomentFormula_div_dim hα_gt).congr fun d ↦ ?_
    rw [fixedAlphaSecondMoment_of_gt d hα_gt]

private lemma tendsto_fixedAlphaMassPow {α : ℝ} (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) :
    Tendsto (fun d : ℕ ↦ fixedAlphaMassPow d α) atTop
      (𝓝 ((2 * Real.pi * Real.exp 1) ^ (2 * α - 1))) := by
  rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
  · have hlim := tendsto_pmeMassPowFormula hα0 hα_lt
    have heq : 1 / (2 * Real.pi * Real.exp 1) ^ (1 - 2 * α) =
        (2 * Real.pi * Real.exp 1) ^ (2 * α - 1) := by
      rw [one_div, ← Real.rpow_neg (by positivity), neg_sub]
    rw [heq] at hlim
    refine hlim.congr fun d ↦ ?_
    rw [fixedAlphaMassPow_of_lt d hα_lt]
  · refine (tendsto_fdeMassPowFormula hα_gt).congr fun d ↦ ?_
    rw [fixedAlphaMassPow_of_gt d hα_gt]

private lemma isBigO_fixedAlphaSecondMoment_sub_dim_mul {α : ℝ}
    (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) :
    (fun d : ℕ ↦ fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
  · refine (isBigO_pmeSecondMomentFormula_sub_dim_mul hα0 hα_lt).congr' ?_ EventuallyEq.rfl
    filter_upwards with d
    rw [fixedAlphaSecondMoment_of_lt d hα_lt, fixedAlphaMassPow_of_lt d hα_lt]
  · refine (isBigO_fdeSecondMomentFormula_sub_dim_mul hα_gt).congr' ?_ EventuallyEq.rfl
    filter_upwards with d
    rw [fixedAlphaSecondMoment_of_gt d hα_gt, fixedAlphaMassPow_of_gt d hα_gt]

private lemma tendsto_dim_mul_rpow_sq_mul {α c : ℝ} {f : ℕ → ℝ} {L : ℝ}
    (hα : 0 < α) (hc : α / 2 < c) (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * f d) atTop (𝓝 0) := by
  have hexp_pos : 0 < 2 * c / α - 1 := by
    have : 1 < 2 * c / α := by rw [one_lt_div hα]; linarith
    linarith
  have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (1 - 2 * c / α)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).congr
      (fun d ↦ by simp [neg_sub])
  simpa only [zero_mul] using (hpow.mul hf).congr' (by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [← Real.rpow_natCast ((d : ℝ) ^ (-c / α)) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
    congr 1
    nth_rw 2 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]
    congr 1; ring)

private lemma tendsto_dim_mul_rpow_sq_atTop {α c : ℝ} {f : ℕ → ℝ} {L : ℝ}
    (hα : 0 < α) (hc : c < α / 2) (hL : 0 < L) (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * f d) atTop atTop := by
  have hexp_pos : 0 < 1 - 2 * c / α := by
    have : 2 * c / α < 1 := by rw [div_lt_one hα]; linarith
    linarith
  have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (1 - 2 * c / α)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hhalf : ∀ᶠ d : ℕ in atTop, L / 2 < f d := hf.eventually (Ioi_mem_nhds (half_lt_self hL))
  refine tendsto_atTop_mono' atTop ?_ (hpow.atTop_mul_const (half_pos hL))
  filter_upwards [eventually_ge_atTop 1, hhalf] with d hd hfd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrew : (d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 = (d : ℝ) ^ (1 - 2 * c / α) := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ (-c / α)) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]
    congr 1; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hfd.le (Real.rpow_nonneg hd_pos.le _)

/-! ### Main cutoff theorems for fixed $\alpha \in (0, 1/2) \cup (1/2, \infty)$
(`\label{th:main}` and Section `\label{sec:initialdata}`) -/

/-- High-dimensional cutoff phenomenon along fixed $\alpha \in (0, 1/2) \cup (1/2, \infty)$
with initial ball radius $r\,d^\theta$ ($\theta > 0$) and critical time
$t_d = \max(\alpha / 2, \theta)\log d$ (Section `\label{sec:initialdata}`, line 286). -/
theorem cutoff_generalRadiusExponent_fixedAlpha {α r θ : ℝ}
    (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hr : 0 < r) (hθ : 0 < θ) :
    let m : ℕ → ℝ := fun d ↦ barenblattExponentOfAlpha d α
    let C : ℕ → ℝ := fun d ↦ barenblattNormalizedC d (m d)
    let R : ℕ → ℝ := fun d ↦ r * (d : ℝ) ^ θ
    let tCrit : ℕ → ℝ := fun d ↦ max (α / 2) θ * Real.log (d : ℝ)
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d (m d) (C d))
          (fpSolutionMeasure d (m d) (C d) ((1 - ε) * tCrit d) x₀)}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 - ε) * tCrit d) x₀)
          (fpEquilibrium d (m d) (C d))}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 - ε) * tCrit d) x₀)})
        atTop atTop) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d (m d) (C d))
          (fpSolutionMeasure d (m d) (C d) ((1 + ε) * tCrit d) x₀)}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 + ε) * tCrit d) x₀)
          (fpEquilibrium d (m d) (C d))}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 + ε) * tCrit d) x₀)})
        atTop (𝓝 0)) := by
  intro m C R tCrit
  have h2α : 2 * α - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hα_ne (by linarith)
  have hκ : 0 < (2 * Real.pi * Real.exp 1) ^ (2 * α - 1) := by positivity
  have hm2_lim := tendsto_fixedAlphaSecondMoment_div_dim hα0 hα_ne
  have hmm_lim := tendsto_fixedAlphaMassPow hα0 hα_ne
  have hdiff_O1 := isBigO_fixedAlphaSecondMoment_sub_dim_mul hα0 hα_ne
  let d₀ : ℕ := max 3 (Nat.ceil (4 * α) + 1)
  have hd_cond : ∀ d : ℕ, d₀ ≤ d → 3 ≤ d ∧ 4 * α - 2 < (d : ℝ) := by
    intro d hd
    have h1 : 3 ≤ d := le_trans (le_max_left _ _) hd
    have h2 : Nat.ceil (4 * α) + 1 ≤ d := le_trans (le_max_right _ _) hd
    have h3 : (Nat.ceil (4 * α) + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
    exact ⟨h1, by linarith [Nat.le_ceil (4 * α)]⟩
  have hα_term_upper : ∀ c : ℝ, 0 < c → ∀ᶠ d : ℕ in atTop,
      let u := (d : ℝ) ^ (-c / α)
      let t := c * Real.log (d : ℝ)
      (fpScaleA α t - 1) ^ 2 * fixedAlphaSecondMoment d α ≤
        (α * max 1 ((1 / 2 : ℝ) ^ (α - 1))) ^ 2 *
          ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) ∧
      (α * (d : ℝ) / (2 * α - 1)) * (1 - (fpScaleA α t) ^ ((2 * α - 1) / α)) *
          fixedAlphaMassPow d α +
        (((fpScaleA α t) ^ 2 - 1) / 2) * fixedAlphaSecondMoment d α ≤
        (α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2))) *
          ((d : ℝ) * u ^ 2 * fixedAlphaMassPow d α) +
        (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
          (((1 - u) ^ (2 * α) - 1) / 2) ∧
      (fpScaleA α t) ^ 2 * (1 - (fpScaleA α t) ^ (-1 / α)) ^ 2 *
          fixedAlphaSecondMoment d α ≤
        max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
          ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) := by
    intro c hc
    have hu_lim := tendsto_dim_rpow_neg_div_atTop hα0 hc
    filter_upwards [eventually_ge_atTop d₀,
      hu_lim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with d hd hu_le
    obtain ⟨hd3, hdα⟩ := hd_cond d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    set u := (d : ℝ) ^ (-c / α)
    have hu0 : 0 < u := Real.rpow_pos_of_pos hd_pos _
    have h1u_pos : 0 < 1 - u := by linarith
    have h1u_ge : 1 / 2 ≤ 1 - u := by linarith
    have ha_eq : fpScaleA α (c * Real.log (d : ℝ)) = (1 - u) ^ α :=
      fpScaleA_log_eq c hα0 (by omega)
    have hm2_nn : 0 ≤ fixedAlphaSecondMoment d α :=
      (fixedAlphaSecondMoment_pos (by omega) hα0 hα_ne hdα).le
    have hmm_nn : 0 ≤ fixedAlphaMassPow d α :=
      (fixedAlphaMassPow_pos (by omega) hα0 hα_ne hdα).le
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨hlow, hup⟩ := one_sub_rpow_bounds hu0 hu_le hα0
      have hnonneg : 0 ≤ 1 - (1 - u) ^ α := le_trans (by positivity) hlow
      have hsq : (fpScaleA α (c * Real.log (d : ℝ)) - 1) ^ 2 ≤
          (α * max 1 ((1 / 2 : ℝ) ^ (α - 1)) * u) ^ 2 := by
        rw [ha_eq, show ((1 - u) ^ α - 1) ^ 2 = (1 - (1 - u) ^ α) ^ 2 by ring]
        exact sq_le_sq.mpr
          (by rw [abs_of_nonneg hnonneg, abs_of_nonneg (by positivity)]; exact hup)
      calc
        (fpScaleA α (c * Real.log (d : ℝ)) - 1) ^ 2 * fixedAlphaSecondMoment d α ≤
            (α * max 1 ((1 / 2 : ℝ) ^ (α - 1)) * u) ^ 2 * fixedAlphaSecondMoment d α :=
          mul_le_mul_of_nonneg_right hsq hm2_nn
        _ = (α * max 1 ((1 / 2 : ℝ) ^ (α - 1))) ^ 2 *
              ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) := by
          field_simp [hd_pos.ne']
    · have ha_p1 : (fpScaleA α (c * Real.log (d : ℝ))) ^ ((2 * α - 1) / α) =
          (1 - u) ^ (2 * α - 1) := by
        rw [ha_eq, ← Real.rpow_mul h1u_pos.le,
          show α * ((2 * α - 1) / α) = 2 * α - 1 by field_simp [hα0.ne']]
      have ha_p2 : (fpScaleA α (c * Real.log (d : ℝ))) ^ 2 = (1 - u) ^ (2 * α) := by
        rw [ha_eq, ← Real.rpow_natCast ((1 - u) ^ α) 2, ← Real.rpow_mul h1u_pos.le, Nat.cast_ofNat,
          show α * 2 = 2 * α by ring]
      rw [ha_p1, ha_p2]
      have hsplit : (α * (d : ℝ) / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) *
            fixedAlphaMassPow d α +
          (((1 - u) ^ (2 * α) - 1) / 2) * fixedAlphaSecondMoment d α =
          (d : ℝ) * fixedAlphaMassPow d α *
            ((α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2) +
          (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
            (((1 - u) ^ (2 * α) - 1) / 2) := by ring
      rw [hsplit]
      have hg_up := (entropy_cancellation_bounds hu0 hu_le hα0 h2α).2
      have h1 : (d : ℝ) * fixedAlphaMassPow d α *
            ((α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2) ≤
          (α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2))) * ((d : ℝ) * u ^ 2 * fixedAlphaMassPow d α) := by
        calc
          (d : ℝ) * fixedAlphaMassPow d α *
              ((α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2) ≤
            (d : ℝ) * fixedAlphaMassPow d α * (α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2) :=
              mul_le_mul_of_nonneg_left hg_up (by positivity)
          _ = (α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2))) *
                ((d : ℝ) * u ^ 2 * fixedAlphaMassPow d α) := by
              ring
      linarith
    · have ha_neg : (fpScaleA α (c * Real.log (d : ℝ))) ^ (-1 / α) = (1 - u) ^ (-1 : ℝ) := by
        rw [ha_eq, ← Real.rpow_mul h1u_pos.le,
          show α * (-1 / α) = -1 by field_simp [hα0.ne']]
      have ha_p2 : (fpScaleA α (c * Real.log (d : ℝ))) ^ 2 = (1 - u) ^ (2 * α) := by
        rw [ha_eq, ← Real.rpow_natCast ((1 - u) ^ α) 2, ← Real.rpow_mul h1u_pos.le, Nat.cast_ofNat,
          show α * 2 = 2 * α by ring]
      rw [ha_p2, ha_neg, Real.rpow_neg_one]
      have hfactor : (1 - u) ^ (2 * α) * (1 - (1 - u)⁻¹) ^ 2 = (1 - u) ^ (2 * α - 2) * u ^ 2 := by
        have hsub : 1 - (1 - u)⁻¹ = -u * (1 - u)⁻¹ := by field_simp [h1u_pos.ne']; ring
        have hp : (1 - u) ^ (2 * α) = (1 - u) ^ (2 * α - 2) * (1 - u) ^ (2 : ℝ) := by
          rw [← Real.rpow_add h1u_pos]; congr 1; ring
        rw [hsub, hp, Real.rpow_two]
        field_simp [h1u_pos.ne']
      rw [hfactor]
      have hpow_le : (1 - u) ^ (2 * α - 2) ≤ max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) := by
        rcases le_or_gt 0 (2 * α - 2) with he | he
        · exact le_trans (Real.rpow_le_one h1u_pos.le (by linarith) he) (le_max_left _ _)
        · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h1u_ge he.le) (le_max_right _ _)
      calc
        (1 - u) ^ (2 * α - 2) * u ^ 2 * fixedAlphaSecondMoment d α ≤
            max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2 * fixedAlphaSecondMoment d α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg u)) hm2_nn
        _ = max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
              ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) := by
          field_simp [hd_pos.ne']
  have hα_term_lower : ∀ c : ℝ, 0 < c → ∀ᶠ d : ℕ in atTop,
      let u := (d : ℝ) ^ (-c / α)
      let t := c * Real.log (d : ℝ)
      (α * min 1 ((1 / 2 : ℝ) ^ (α - 1))) ^ 2 *
          ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) ≤
        (fpScaleA α t - 1) ^ 2 * fixedAlphaSecondMoment d α ∧
      (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
          ((d : ℝ) * u ^ 2 * fixedAlphaMassPow d α) +
        (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
          (((1 - u) ^ (2 * α) - 1) / 2) ≤
        (α * (d : ℝ) / (2 * α - 1)) * (1 - (fpScaleA α t) ^ ((2 * α - 1) / α)) *
          fixedAlphaMassPow d α +
        (((fpScaleA α t) ^ 2 - 1) / 2) * fixedAlphaSecondMoment d α ∧
      min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
          ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) ≤
        (fpScaleA α t) ^ 2 * (1 - (fpScaleA α t) ^ (-1 / α)) ^ 2 *
          fixedAlphaSecondMoment d α := by
    intro c hc
    have hu_lim := tendsto_dim_rpow_neg_div_atTop hα0 hc
    filter_upwards [eventually_ge_atTop d₀,
      hu_lim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with d hd hu_le
    obtain ⟨hd3, hdα⟩ := hd_cond d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    set u := (d : ℝ) ^ (-c / α)
    have hu0 : 0 < u := Real.rpow_pos_of_pos hd_pos _
    have h1u_pos : 0 < 1 - u := by linarith
    have h1u_ge : 1 / 2 ≤ 1 - u := by linarith
    have ha_eq : fpScaleA α (c * Real.log (d : ℝ)) = (1 - u) ^ α :=
      fpScaleA_log_eq c hα0 (by omega)
    have hm2_nn : 0 ≤ fixedAlphaSecondMoment d α :=
      (fixedAlphaSecondMoment_pos (by omega) hα0 hα_ne hdα).le
    have hmm_nn : 0 ≤ fixedAlphaMassPow d α :=
      (fixedAlphaMassPow_pos (by omega) hα0 hα_ne hdα).le
    refine ⟨?_, ?_, ?_⟩
    · have hlow := (one_sub_rpow_bounds hu0 hu_le hα0).1
      have hnonneg : 0 ≤ 1 - (1 - u) ^ α := le_trans (by positivity) hlow
      have hsq : (α * min 1 ((1 / 2 : ℝ) ^ (α - 1)) * u) ^ 2 ≤
          (fpScaleA α (c * Real.log (d : ℝ)) - 1) ^ 2 := by
        rw [ha_eq, show ((1 - u) ^ α - 1) ^ 2 = (1 - (1 - u) ^ α) ^ 2 by ring]
        exact sq_le_sq.mpr
          (by rw [abs_of_nonneg (by positivity), abs_of_nonneg hnonneg]; exact hlow)
      calc
        (α * min 1 ((1 / 2 : ℝ) ^ (α - 1))) ^ 2 *
              ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) =
            (α * min 1 ((1 / 2 : ℝ) ^ (α - 1)) * u) ^ 2 * fixedAlphaSecondMoment d α := by
          field_simp [hd_pos.ne']
        _ ≤ (fpScaleA α (c * Real.log (d : ℝ)) - 1) ^ 2 * fixedAlphaSecondMoment d α :=
          mul_le_mul_of_nonneg_right hsq hm2_nn
    · have ha_p1 : (fpScaleA α (c * Real.log (d : ℝ))) ^ ((2 * α - 1) / α) =
          (1 - u) ^ (2 * α - 1) := by
        rw [ha_eq, ← Real.rpow_mul h1u_pos.le,
          show α * ((2 * α - 1) / α) = 2 * α - 1 by field_simp [hα0.ne']]
      have ha_p2 : (fpScaleA α (c * Real.log (d : ℝ))) ^ 2 = (1 - u) ^ (2 * α) := by
        rw [ha_eq, ← Real.rpow_natCast ((1 - u) ^ α) 2, ← Real.rpow_mul h1u_pos.le, Nat.cast_ofNat,
          show α * 2 = 2 * α by ring]
      rw [ha_p1, ha_p2]
      have hsplit : (α * (d : ℝ) / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) *
            fixedAlphaMassPow d α +
          (((1 - u) ^ (2 * α) - 1) / 2) * fixedAlphaSecondMoment d α =
          (d : ℝ) * fixedAlphaMassPow d α *
            ((α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2) +
          (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
            (((1 - u) ^ (2 * α) - 1) / 2) := by ring
      rw [hsplit]
      have hg_low := entropy_cancellation_lower hu0 hu_le hα0 h2α
      have h1 : (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
            ((d : ℝ) * u ^ 2 * fixedAlphaMassPow d α) ≤
          (d : ℝ) * fixedAlphaMassPow d α *
            ((α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2) := by
        calc
          (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
              ((d : ℝ) * u ^ 2 * fixedAlphaMassPow d α) =
            (d : ℝ) * fixedAlphaMassPow d α *
              ((α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2) := by ring
          _ ≤ (d : ℝ) * fixedAlphaMassPow d α *
              ((α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2) :=
            mul_le_mul_of_nonneg_left hg_low (by positivity)
      linarith
    · have ha_neg : (fpScaleA α (c * Real.log (d : ℝ))) ^ (-1 / α) = (1 - u) ^ (-1 : ℝ) := by
        rw [ha_eq, ← Real.rpow_mul h1u_pos.le,
          show α * (-1 / α) = -1 by field_simp [hα0.ne']]
      have ha_p2 : (fpScaleA α (c * Real.log (d : ℝ))) ^ 2 = (1 - u) ^ (2 * α) := by
        rw [ha_eq, ← Real.rpow_natCast ((1 - u) ^ α) 2, ← Real.rpow_mul h1u_pos.le, Nat.cast_ofNat,
          show α * 2 = 2 * α by ring]
      rw [ha_p2, ha_neg, Real.rpow_neg_one]
      have hfactor : (1 - u) ^ (2 * α) * (1 - (1 - u)⁻¹) ^ 2 = (1 - u) ^ (2 * α - 2) * u ^ 2 := by
        have hsub : 1 - (1 - u)⁻¹ = -u * (1 - u)⁻¹ := by field_simp [h1u_pos.ne']; ring
        have hp : (1 - u) ^ (2 * α) = (1 - u) ^ (2 * α - 2) * (1 - u) ^ (2 : ℝ) := by
          rw [← Real.rpow_add h1u_pos]; congr 1; ring
        rw [hsub, hp, Real.rpow_two]
        field_simp [h1u_pos.ne']
      rw [hfactor]
      have hpow_ge : min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) ≤ (1 - u) ^ (2 * α - 2) := by
        rcases le_or_gt 0 (2 * α - 2) with he | he
        · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow (by norm_num) h1u_ge he)
        · exact le_trans (min_le_left _ _)
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1u_pos (by linarith) he.le)
      calc
        min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
              ((d : ℝ) * u ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) =
            min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2 * fixedAlphaSecondMoment d α := by
          field_simp [hd_pos.ne']
        _ ≤ (1 - u) ^ (2 * α - 2) * u ^ 2 * fixedAlphaSecondMoment d α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_ge (sq_nonneg u)) hm2_nn
  have hrem_zero : ∀ c : ℝ, 0 < c →
      Tendsto (fun d : ℕ ↦ (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
        ((((1 - (d : ℝ) ^ (-c / α)) ^ (2 * α) - 1) / 2))) atTop (𝓝 0) := by
    intro c hc
    have hu_lim := tendsto_dim_rpow_neg_div_atTop hα0 hc
    have h1u_lim : Tendsto (fun d : ℕ ↦ (((1 - (d : ℝ) ^ (-c / α)) ^ (2 * α) - 1) / 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) - (d : ℝ) ^ (-c / α)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hu_lim
      rw [sub_zero] at h1
      have h2 := ((Real.continuousAt_rpow_const 1 (2 * α)
        (Or.inl one_ne_zero)).tendsto.comp h1).sub_const 1 |>.div_const 2
      simpa using h2
    have hmul := hdiff_O1.mul
      (Asymptotics.isBigO_refl (fun d : ℕ ↦ (((1 - (d : ℝ) ^ (-c / α)) ^ (2 * α) - 1) / 2)) atTop)
    exact hmul.trans_tendsto (by simpa using h1u_lim)
  refine ⟨?_, ?_⟩
  · intro ε hε0 hε1
    set c := (1 - ε) * max (α / 2) θ
    have hc : 0 < c := mul_pos (sub_pos.mpr hε1) (lt_max_of_lt_left (half_pos hα0))
    have ht_eq : ∀ d : ℕ, (1 - ε) * tCrit d = c * Real.log (d : ℝ) := fun d ↦ by
      dsimp only [c, tCrit]; ring
    have hlow_ev := hα_term_lower c hc
    have hrem_ev := hrem_zero c hc
    have hmain_sub : Tendsto (fun d : ℕ ↦
          (α * min 1 ((1 / 2 : ℝ) ^ (α - 1))) ^ 2 *
            ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) +
          (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ)))) atTop atTop ∧
        Tendsto (fun d : ℕ ↦
          (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
            ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * fixedAlphaMassPow d α) +
          (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
            ((((1 - (d : ℝ) ^ (-c / α)) ^ (2 * α) - 1) / 2)) +
          (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2) atTop atTop ∧
        Tendsto (fun d : ℕ ↦
          (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))) +
          min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
            ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))))
          atTop atTop := by
      rcases le_or_gt θ (α / 2) with hθ_le | hθ_gt
      · have hc_lt : c < α / 2 := by
          dsimp only [c]; rw [max_eq_left hθ_le]; nlinarith
        have h1 := (tendsto_dim_mul_rpow_sq_atTop hα0 hc_lt hκ hm2_lim).const_mul_atTop
          (sq_pos_of_pos (by positivity : 0 < α * min 1 ((1 / 2 : ℝ) ^ (α - 1))))
        have h2 := ((tendsto_dim_mul_rpow_sq_atTop hα0 hc_lt hκ hmm_lim).const_mul_atTop
          (by positivity : 0 < (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)))).atTop_add hrem_ev
        have h3 := (tendsto_dim_mul_rpow_sq_atTop hα0 hc_lt hκ hm2_lim).const_mul_atTop
          (by positivity : 0 < min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)))
        refine ⟨tendsto_atTop_mono' atTop (Eventually.of_forall fun d ↦
            le_add_of_nonneg_right (by positivity)) h1,
          tendsto_atTop_mono' atTop (Eventually.of_forall fun d ↦
            le_add_of_nonneg_right (by positivity)) h2,
          tendsto_atTop_mono' atTop (Eventually.of_forall fun d ↦
            le_add_of_nonneg_left (by positivity)) h3⟩
      · have hc_lt : c < θ := by
          dsimp only [c]; rw [max_eq_right hθ_gt.le]; nlinarith
        have hr1 : Tendsto (fun d : ℕ ↦ (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))))
            atTop atTop := tendsto_radius_decay_atTop hr hc_lt
        have hr2 : Tendsto (fun d : ℕ ↦ (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2)
            atTop atTop :=
          (hr1.atTop_div_const two_pos).congr fun d ↦ by ring
        refine ⟨tendsto_atTop_mono' atTop ?_ hr1,
          tendsto_atTop_mono' atTop ?_ (hr2.atTop_add hrem_ev),
          tendsto_atTop_mono' atTop ?_ hr1⟩
        · filter_upwards [eventually_ge_atTop d₀] with d hd
          obtain ⟨hd3, hdα⟩ := hd_cond d hd
          have hm2_nn : 0 ≤ fixedAlphaSecondMoment d α / (d : ℝ) :=
            div_nonneg (fixedAlphaSecondMoment_pos (by omega) hα0 hα_ne hdα).le (Nat.cast_nonneg d)
          have hpos : 0 ≤ (α * min 1 ((1 / 2 : ℝ) ^ (α - 1))) ^ 2 *
              ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) := by
            positivity
          linarith
        · filter_upwards [eventually_ge_atTop d₀] with d hd
          obtain ⟨hd3, hdα⟩ := hd_cond d hd
          have hmm_nn : 0 ≤ fixedAlphaMassPow d α :=
            (fixedAlphaMassPow_pos (by omega) hα0 hα_ne hdα).le
          have hpos : 0 ≤ (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
              ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * fixedAlphaMassPow d α) := by
            positivity
          linarith
        · filter_upwards [eventually_ge_atTop d₀] with d hd
          obtain ⟨hd3, hdα⟩ := hd_cond d hd
          have hm2_nn : 0 ≤ fixedAlphaSecondMoment d α / (d : ℝ) :=
            div_nonneg (fixedAlphaSecondMoment_pos (by omega) hα0 hα_ne hdα).le (Nat.cast_nonneg d)
          have hpos : 0 ≤ min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
              ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ))) := by
            positivity
          linarith
    obtain ⟨hsub1, hsub2, hsub3⟩ := hmain_sub
    refine ⟨tendsto_atTop_mono' atTop ?_ hsub1,
      tendsto_atTop_mono' atTop ?_ hsub2,
      tendsto_atTop_mono' atTop ?_ hsub3⟩
    · filter_upwards [eventually_ge_atTop d₀, hlow_ev] with d hd ⟨hw_low, _, _⟩
      obtain ⟨hd3, hdα⟩ := hd_cond d hd
      have ht_pos : 0 < (1 - ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_wassersteinSq_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity),
        ht_eq]
      linarith
    · filter_upwards [eventually_ge_atTop d₀, hlow_ev] with d hd ⟨_, hh_low, _⟩
      obtain ⟨hd3, hdα⟩ := hd_cond d hd
      have ht_pos : 0 < (1 - ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_tsallisRelEntropy_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity),
        ht_eq]
      linarith
    · filter_upwards [eventually_ge_atTop d₀, hlow_ev] with d hd ⟨_, _, hi_low⟩
      obtain ⟨hd3, hdα⟩ := hd_cond d hd
      have ht_pos : 0 < (1 - ε) * tCrit d := by
        rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
      rw [sSup_relFisherInfo_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity),
        ht_eq]
      linarith
  · intro ε hε
    set c := (1 + ε) * max (α / 2) θ
    have hc : 0 < c := mul_pos (by linarith) (lt_max_of_lt_left (half_pos hα0))
    have hc_gt_α : α / 2 < c := by
      have h1 : α / 2 ≤ max (α / 2) θ := le_max_left _ _
      dsimp only [c]; nlinarith
    have hc_gt_θ : θ < c := by
      have h1 : θ ≤ max (α / 2) θ := le_max_right _ _
      dsimp only [c]; nlinarith
    have ht_eq : ∀ d : ℕ, (1 + ε) * tCrit d = c * Real.log (d : ℝ) := fun d ↦ by
      dsimp only [c, tCrit]; ring
    have hup_ev := hα_term_upper c hc
    have hrem_ev := hrem_zero c hc
    have hr_zero : Tendsto (fun d : ℕ ↦ (R d) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))))
        atTop (𝓝 0) := tendsto_radius_decay_zero hc_gt_θ
    have hr2_zero : Tendsto (fun d : ℕ ↦ (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2)
        atTop (𝓝 0) := by
      simpa only [zero_div] using (hr_zero.div_const 2).congr fun d ↦ by ring
    have hq1 : Tendsto (fun d : ℕ ↦
          (d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * (fixedAlphaSecondMoment d α / (d : ℝ)))
        atTop (𝓝 0) :=
      tendsto_dim_mul_rpow_sq_mul hα0 hc_gt_α hm2_lim
    have hq2 : Tendsto (fun d : ℕ ↦
          (d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * fixedAlphaMassPow d α)
        atTop (𝓝 0) :=
      tendsto_dim_mul_rpow_sq_mul hα0 hc_gt_α hmm_lim
    refine ⟨?_, ?_, ?_⟩
    · refine squeeze_zero' ?_ ?_ (by
        simpa using (hq1.const_mul ((α * max 1 ((1 / 2 : ℝ) ^ (α - 1))) ^ 2)).add hr_zero)
      · filter_upwards [eventually_ge_atTop d₀] with d hd
        obtain ⟨hd3, hdα⟩ := hd_cond d hd
        have ht_pos : 0 < (1 + ε) * tCrit d := by
          rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
        rw [sSup_wassersteinSq_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity)]
        have hm2_nn : 0 ≤ fixedAlphaSecondMoment d α :=
          (fixedAlphaSecondMoment_pos (by omega) hα0 hα_ne hdα).le
        positivity
      · filter_upwards [eventually_ge_atTop d₀, hup_ev] with d hd ⟨hw_up, _, _⟩
        obtain ⟨hd3, hdα⟩ := hd_cond d hd
        have ht_pos : 0 < (1 + ε) * tCrit d := by
          rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
        rw [sSup_wassersteinSq_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity),
          ht_eq, neg_mul]
        linarith
    · have hh_low_lim : Tendsto (fun d : ℕ ↦
          (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) *
            ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * fixedAlphaMassPow d α) +
          (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
            ((((1 - (d : ℝ) ^ (-c / α)) ^ (2 * α) - 1) / 2)) +
          (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2) atTop (𝓝 0) := by
        simpa using ((hq2.const_mul ((α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)))).add hrem_ev).add
          hr2_zero
      have hh_up_lim : Tendsto (fun d : ℕ ↦
          (α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2))) *
            ((d : ℝ) * ((d : ℝ) ^ (-c / α)) ^ 2 * fixedAlphaMassPow d α) +
          (fixedAlphaSecondMoment d α - (d : ℝ) * fixedAlphaMassPow d α) *
            ((((1 - (d : ℝ) ^ (-c / α)) ^ (2 * α) - 1) / 2)) +
          (Real.exp (-2 * (c * Real.log (d : ℝ))) * (R d) ^ 2) / 2) atTop (𝓝 0) := by
        simpa using ((hq2.const_mul (α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)))).add hrem_ev).add
          hr2_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh_low_lim hh_up_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop d₀, hα_term_lower c hc] with d hd ⟨_, hh_low, _⟩
        obtain ⟨hd3, hdα⟩ := hd_cond d hd
        have ht_pos : 0 < (1 + ε) * tCrit d := by
          rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
        rw [sSup_tsallisRelEntropy_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity),
          ht_eq]
        linarith
      · filter_upwards [eventually_ge_atTop d₀, hup_ev] with d hd ⟨_, hh_up, _⟩
        obtain ⟨hd3, hdα⟩ := hd_cond d hd
        have ht_pos : 0 < (1 + ε) * tCrit d := by
          rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
        rw [sSup_tsallisRelEntropy_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity),
          ht_eq]
        linarith
    · refine squeeze_zero' ?_ ?_ (by
        simpa using hr_zero.add (hq1.const_mul (max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)))))
      · filter_upwards [eventually_ge_atTop d₀] with d hd
        obtain ⟨hd3, hdα⟩ := hd_cond d hd
        have ht_pos : 0 < (1 + ε) * tCrit d := by
          rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
        rw [sSup_relFisherInfo_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity)]
        have hm2_nn : 0 ≤ fixedAlphaSecondMoment d α :=
          (fixedAlphaSecondMoment_pos (by omega) hα0 hα_ne hdα).le
        positivity
      · filter_upwards [eventually_ge_atTop d₀, hup_ev] with d hd ⟨_, _, hi_up⟩
        obtain ⟨hd3, hdα⟩ := hd_cond d hd
        have ht_pos : 0 < (1 + ε) * tCrit d := by
          rw [ht_eq]; exact mul_pos hc (Real.log_pos (by exact_mod_cast (show 1 < d by omega)))
        rw [sSup_relFisherInfo_fpSolution_fixedAlpha hd3 hα0 hα_ne hdα ht_pos (by positivity),
          ht_eq, neg_mul]
        linarith

/-- Main cutoff theorem (`\label{th:main}`, Theorem 1.1): for fixed
$\alpha \in (0, 1/2) \cup (1/2, \infty)$, $r > 0$, and $m = \frac{(d - 2)\alpha + 1}{d\alpha}$,
the Fokker–Planck evolution started at $x_0$ with $\|x_0\| \le r\sqrt{d}$ exhibits a cutoff at
$t_d = \frac{\max(1, \alpha)}{2}\log d$ with respect to $W_2^2$, $\mathrm{H}_m$, and
$\mathrm{I}_m$. -/
theorem cutoff_fixedAlpha {α r : ℝ} (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hr : 0 < r) :
    let m : ℕ → ℝ := fun d ↦ barenblattExponentOfAlpha d α
    let C : ℕ → ℝ := fun d ↦ barenblattNormalizedC d (m d)
    let R : ℕ → ℝ := fun d ↦ r * Real.sqrt (d : ℝ)
    let tCrit : ℕ → ℝ := fun d ↦ (max 1 α / 2) * Real.log (d : ℝ)
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d (m d) (C d))
          (fpSolutionMeasure d (m d) (C d) ((1 - ε) * tCrit d) x₀)}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 - ε) * tCrit d) x₀)
          (fpEquilibrium d (m d) (C d))}) atTop atTop ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 - ε) * tCrit d) x₀)})
        atTop atTop) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = wassersteinSq (fpEquilibriumMeasure d (m d) (C d))
          (fpSolutionMeasure d (m d) (C d) ((1 + ε) * tCrit d) x₀)}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = tsallisRelEntropy d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 + ε) * tCrit d) x₀)
          (fpEquilibrium d (m d) (C d))}) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦ sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R d ∧
        y = relFisherInfo d (m d)
          (fpSolution d (m d) (fpSolutionConst d (m d) (C d)) ((1 + ε) * tCrit d) x₀)})
        atTop (𝓝 0)) := by
  have hgen := cutoff_generalRadiusExponent_fixedAlpha hα0 hα_ne hr (by norm_num : (0 : ℝ) < 1 / 2)
  have hR : ∀ d : ℕ, r * (d : ℝ) ^ (1 / 2 : ℝ) = r * Real.sqrt (d : ℝ) := fun d ↦ by
    rw [Real.sqrt_eq_rpow]
  have ht : ∀ d : ℕ, max (α / 2) (1 / 2 : ℝ) * Real.log (d : ℝ) =
      (max 1 α / 2) * Real.log (d : ℝ) := fun d ↦ by
    congr 1
    rcases le_or_gt 1 α with h1 | h1
    · rw [max_eq_right h1, max_eq_left (by linarith)]
    · rw [max_eq_left h1.le, max_eq_right (by linarith)]
  simpa only [hR, ht] using hgen


end Papers.arxiv_2503_11770
end
