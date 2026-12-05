module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Tze-Yang Poon, "Online
   3-Taxi on General Metrics", arXiv:2510.25861, https://arxiv.org/abs/2510.25861. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25861.Potential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic

/-!
# Online Movement Analysis (`Corollary 3.5` and `Claim 3.3`)

This module formalizes Corollary `cor:passiveMovingAwayMatching` (`main.tex:365-372`),
Claim `claim:onlineMovement` (`main.tex:345-350`, proof `main.tex:379-397`), and the full
movement-phase inequality `(5)` (`main.tex:328-341`) from Section 3.3.1 of Christian Coester
and Tze-Yang Poon, *Online 3-Taxi on General Metrics* (`arXiv:2510.25861`).

## Main results

- `antitone_of_locally_right_le`: a continuous function on `[a, b]` that is locally
  non-increasing to the right at every `t ∈ [a, b)` satisfies `F b ≤ F a`.
- `passiveMovingAway_pairCost2_le`, `passiveMovingAway_pairCost3_le`,
  `cor_passiveMovingAwayMatching2_deriv_le`, `cor_passiveMovingAwayMatching3_deriv_le`:
  **Corollary `cor:passiveMovingAwayMatching`** (`main.tex:365-367`) in both derivative-free
  finite-increment form and rate-of-change (`HasDerivAt`) form.
- `claim_onlineMovement`: **Claim `claim:onlineMovement`** (`main.tex:345-350`): when the
  offline algorithm moves a passive taxi, `COST_t + ΔΦ_t^on ≤ 0`.
- `movementCondition_le`: equation `(5)` (`main.tex:328-330`) covering both active and passive
  offline moves.
-/

public section

namespace Papers.arxiv_2510_25861

universe u

/-! ### Real-Analysis Principle for Locally Right-Decreasing Continuous Functions -/

/-- If `F : ℝ → ℝ` is continuous on `[a, b]` and at every `t ∈ [a, b)` there is `ε > 0` such
that `F s ≤ F t` for all `s ∈ [t, min b (t + ε)]`, then `F b ≤ F a`. -/
theorem antitone_of_locally_right_le {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (hloc : ∀ t ∈ Set.Ico a b, ∃ ε > 0, ∀ s ∈ Set.Icc t (min b (t + ε)), F s ≤ F t) :
    F b ≤ F a := by
  let S : Set ℝ := { t | t ∈ Set.Icc a b ∧ F t ≤ F a }
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, le_rfl⟩
  have hne : S.Nonempty := ⟨a, haS⟩
  have hbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  set t₀ := sSup S
  have hat₀ : a ≤ t₀ := le_csSup hbdd haS
  have ht₀b : t₀ ≤ b := csSup_le hne (fun _ ht ↦ ht.1.2)
  have hFt₀ : F t₀ ≤ F a := by
    by_contra hgt
    push Not at hgt
    have hc : ContinuousWithinAt F (Set.Icc a b) t₀ := hcont t₀ ⟨hat₀, ht₀b⟩
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδpos, hδ⟩ := hc (F t₀ - F a) (by linarith)
    have hlt : t₀ - δ < sSup S := by linarith
    obtain ⟨x, hxS, hxd⟩ := exists_lt_of_lt_csSup hne hlt
    have hxt₀ : x ≤ t₀ := le_csSup hbdd hxS
    have hdist : dist x t₀ < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hFx := hδ hxS.1 hdist
    rw [Real.dist_eq] at hFx
    have habs : F t₀ - F x < F t₀ - F a := by
      have := (abs_lt.1 hFx).1
      linarith
    linarith [hxS.2]
  by_contra hnb
  have ht₀_lt : t₀ < b := by
    rcases lt_or_eq_of_le ht₀b with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hFt₀; exact hnb hFt₀
  obtain ⟨ε, hεpos, hε⟩ := hloc t₀ ⟨hat₀, ht₀_lt⟩
  set s := min b (t₀ + ε)
  have ht₀s : t₀ < s := lt_min ht₀_lt (by linarith)
  have hsIcc : s ∈ Set.Icc a b := ⟨le_trans hat₀ (le_of_lt ht₀s), min_le_left _ _⟩
  have hFs : F s ≤ F a := le_trans (hε s ⟨le_of_lt ht₀s, le_rfl⟩) hFt₀
  have hs_le : s ≤ t₀ := le_csSup hbdd ⟨hsIcc, hFs⟩
  linarith

/-! ### Phase I Distance, Pair-Cost, and `Σ` Increment Lemmas -/

private theorem phaseITraj_step_dists {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (he : IsTripodCenter st.x₂ st.x₃ r e) {t s : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ phaseIDur p st r e) :
    let st_t := phaseITraj p st r e t
    let st_s := phaseITraj p st r e s
    let c₂ := passiveSpeed p (dist st.x₂ e) st.ℓ₂
    let c₃ := passiveSpeed p (dist st.x₃ e) st.ℓ₃
    dist st_t.x₁ st_s.x₁ = p.a * (s - t) ∧
    dist st_t.x₂ st_s.x₂ = c₂ * (s - t) ∧
    dist st_t.x₃ st_s.x₃ = c₃ * (s - t) ∧
    dist st_s.x₂ st_s.x₃ = dist st_t.x₂ st_t.x₃ - dist st_t.x₂ st_s.x₂ - dist st_t.x₃ st_s.x₃ := by
  have hs0 : 0 ≤ s := le_trans ht0 hts
  have ht : t ≤ phaseIDur p st r e := le_trans hts hs
  have ha_s : p.a * s ≤ dist st.x₁ r :=
    le_trans (mul_le_mul_of_nonneg_left hs (le_of_lt p.ha_pos)) (phaseIDur_mul_a_le p st r e)
  have ha_t : p.a * t ≤ dist st.x₁ r :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt p.ha_pos)) (phaseIDur_mul_a_le p st r e)
  have hc2 := passiveSpeed_pos p (dist st.x₂ e) st.ℓ₂
  have hc3 := passiveSpeed_pos p (dist st.x₃ e) st.ℓ₃
  have hc2_s : passiveSpeed p (dist st.x₂ e) st.ℓ₂ * s ≤ dist st.x₂ e :=
    le_trans (mul_le_mul_of_nonneg_left hs (le_of_lt hc2)) (phaseIDur_mul_c₂_le p st r e)
  have hc2_t : passiveSpeed p (dist st.x₂ e) st.ℓ₂ * t ≤ dist st.x₂ e :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt hc2)) (phaseIDur_mul_c₂_le p st r e)
  have hc3_s : passiveSpeed p (dist st.x₃ e) st.ℓ₃ * s ≤ dist st.x₃ e :=
    le_trans (mul_le_mul_of_nonneg_left hs (le_of_lt hc3)) (phaseIDur_mul_c₃_le p st r e)
  have hc3_t : passiveSpeed p (dist st.x₃ e) st.ℓ₃ * t ≤ dist st.x₃ e :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt hc3)) (phaseIDur_mul_c₃_le p st r e)
  have h1 : dist (phaseITraj p st r e t).x₁ (phaseITraj p st r e s).x₁ = p.a * (s - t) := by
    rw [phaseITraj_x₁, phaseITraj_x₁, dist_moveToward_moveToward _ _
      ⟨mul_nonneg (le_of_lt p.ha_pos) ht0, ha_t⟩ ⟨mul_nonneg (le_of_lt p.ha_pos) hs0, ha_s⟩,
      abs_sub_comm, abs_of_nonneg (by nlinarith [p.ha_pos])]
    ring
  have h2 : dist (phaseITraj p st r e t).x₂ (phaseITraj p st r e s).x₂ =
      passiveSpeed p (dist st.x₂ e) st.ℓ₂ * (s - t) := by
    rw [phaseITraj_x₂, phaseITraj_x₂, dist_moveToward_moveToward _ _
      ⟨mul_nonneg (le_of_lt hc2) ht0, hc2_t⟩ ⟨mul_nonneg (le_of_lt hc2) hs0, hc2_s⟩,
      abs_sub_comm, abs_of_nonneg (by nlinarith)]
    ring
  have h3 : dist (phaseITraj p st r e t).x₃ (phaseITraj p st r e s).x₃ =
      passiveSpeed p (dist st.x₃ e) st.ℓ₃ * (s - t) := by
    rw [phaseITraj_x₃, phaseITraj_x₃, dist_moveToward_moveToward _ _
      ⟨mul_nonneg (le_of_lt hc3) ht0, hc3_t⟩ ⟨mul_nonneg (le_of_lt hc3) hs0, hc3_s⟩,
      abs_sub_comm, abs_of_nonneg (by nlinarith)]
    ring
  obtain ⟨_, hd2t, hd3t, _, _, _, het⟩ := phaseITraj_dists p he ht0 ht
  obtain ⟨_, hd2s, hd3s, _, _, _, hes⟩ := phaseITraj_dists p he hs0 hs
  refine ⟨h1, h2, h3, ?_⟩
  rw [hes.dist_xy, het.dist_xy, hd2s, hd3s, hd2t, hd3t, h2, h3]
  ring

/-! ### Corollary `cor:passiveMovingAwayMatching` (`main.tex:365-372`) -/

/-- Finite-increment form of **Corollary `cor:passiveMovingAwayMatching`** for passive taxi `x₂`
(`main.tex:365-367`): in Phase I, whenever `x₃` is matched to `r` at time `s` (equivalently
`arm x₂(s) x₃(s) y ≤ d(x₂(s), e)`), `x₂`'s matching contribution increases over `[t, s]` by at
most `c₂ * (1 - ψ) * (s - t)`. -/
theorem passiveMovingAway_pairCost2_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    {st : TrackerState E} {r e y : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd2 : 0 < dist st.x₂ e) {t s : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ phaseIDur p st r e)
    (hmatch : arm (phaseITraj p st r e s).x₂ (phaseITraj p st r e s).x₃ y ≤
      dist (phaseITraj p st r e s).x₂ e) :
    let st_t := phaseITraj p st r e t
    let st_s := phaseITraj p st r e s
    let c₂ := passiveSpeed p (dist st.x₂ e) st.ℓ₂
    pairCost ψ st_s.x₂ st_s.x₃ st_s.ℓ₂ y - pairCost ψ st_t.x₂ st_t.x₃ st_t.ℓ₂ y ≤
      c₂ * (1 - ψ) * (s - t) := by
  dsimp only
  set st_t := phaseITraj p st r e t
  set st_s := phaseITraj p st r e s
  set c₂ := passiveSpeed p (dist st.x₂ e) st.ℓ₂
  have hs0 : 0 ≤ s := le_trans ht0 hts
  have ht : t ≤ phaseIDur p st r e := le_trans hts hs
  obtain ⟨_, hd2_ts, _, hshort⟩ := phaseITraj_step_dists p he ht0 hts hs
  have hdist_y : dist st_s.x₂ y - dist st_t.x₂ y ≤ c₂ * (s - t) := by
    have htri := dist_triangle st_s.x₂ st_t.x₂ y
    rw [dist_comm st_s.x₂ st_t.x₂] at htri
    linarith
  have harm_dec : arm st_s.x₂ st_s.x₃ y ≤ arm st_t.x₂ st_t.x₃ y :=
    arm_nonincreasing_toward_each_other hshort
  have hmax_dec : max 0 (arm st_s.x₂ st_s.x₃ y - st_s.ℓ₂) ≤
      max 0 (arm st_t.x₂ st_t.x₃ y - st_t.ℓ₂) := by
    by_cases hlt : st.ℓ₂ < dist st.x₂ e
    · have hv2 : intervalRate p (dist st.x₂ e) st.ℓ₂ = 0 := intervalRate_of_lt p hlt
      have hℓt : st_t.ℓ₂ = st.ℓ₂ := by simp [st_t, hv2]
      have hℓs : st_s.ℓ₂ = st.ℓ₂ := by simp [st_s, hv2]
      rw [hℓt, hℓs]
      exact max_le_max_left 0 (by linarith)
    · push Not at hlt
      obtain ⟨_, hd2s, _, _, _, _, _⟩ := phaseITraj_dists p he hs0 hs
      have hct : c₂ * s ≤ dist st.x₂ e :=
        le_trans (mul_le_mul_of_nonneg_left hs (le_of_lt (passiveSpeed_pos _ _ _)))
          (phaseIDur_mul_c₂_le p st r e)
      obtain ⟨_, _, h2_eq, h2_gt⟩ := phaseITraj_interval_rel hd2 hv.ℓ₂_nonneg hct
        (fun hne ↦ le_trans hs (phaseIDur_le_gap₂ p st r e hne))
      have hd_le_ℓ : dist st_s.x₂ e ≤ st_s.ℓ₂ := by
        rw [hd2s, phaseITraj_ℓ₂]
        rcases eq_or_lt_of_le hlt with heq | hgt
        · linarith [h2_eq heq.symm]
        · exact (h2_gt hgt).1
      rw [max_eq_left (by linarith)]
      exact le_max_left _ _
  rw [pairCost_eq, pairCost_eq]
  nlinarith

/-- Finite-increment form of **Corollary `cor:passiveMovingAwayMatching`** for passive taxi `x₃`
(`main.tex:365-367`): in Phase I, whenever `x₂` is matched to `r` at time `s` (equivalently
`arm x₃(s) x₂(s) y ≤ d(x₃(s), e)`), `x₃`'s matching contribution increases over `[t, s]` by at
most `c₃ * (1 - ψ) * (s - t)`. -/
theorem passiveMovingAway_pairCost3_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    {st : TrackerState E} {r e y : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd3 : 0 < dist st.x₃ e) {t s : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ phaseIDur p st r e)
    (hmatch : arm (phaseITraj p st r e s).x₃ (phaseITraj p st r e s).x₂ y ≤
      dist (phaseITraj p st r e s).x₃ e) :
    let st_t := phaseITraj p st r e t
    let st_s := phaseITraj p st r e s
    let c₃ := passiveSpeed p (dist st.x₃ e) st.ℓ₃
    pairCost ψ st_s.x₃ st_s.x₂ st_s.ℓ₃ y - pairCost ψ st_t.x₃ st_t.x₂ st_t.ℓ₃ y ≤
      c₃ * (1 - ψ) * (s - t) := by
  dsimp only
  set st_t := phaseITraj p st r e t
  set st_s := phaseITraj p st r e s
  set c₃ := passiveSpeed p (dist st.x₃ e) st.ℓ₃
  have hs0 : 0 ≤ s := le_trans ht0 hts
  have ht : t ≤ phaseIDur p st r e := le_trans hts hs
  obtain ⟨_, _, hd3_ts, hshort⟩ := phaseITraj_step_dists p he ht0 hts hs
  have hdist_y : dist st_s.x₃ y - dist st_t.x₃ y ≤ c₃ * (s - t) := by
    have htri := dist_triangle st_s.x₃ st_t.x₃ y
    rw [dist_comm st_s.x₃ st_t.x₃] at htri
    linarith
  have hshort' : dist st_s.x₃ st_s.x₂ =
      dist st_t.x₃ st_t.x₂ - dist st_t.x₃ st_s.x₃ - dist st_t.x₂ st_s.x₂ := by
    rw [dist_comm st_s.x₃ st_s.x₂, dist_comm st_t.x₃ st_t.x₂]
    linarith
  have harm_dec : arm st_s.x₃ st_s.x₂ y ≤ arm st_t.x₃ st_t.x₂ y :=
    arm_nonincreasing_toward_each_other hshort'
  have hmax_dec : max 0 (arm st_s.x₃ st_s.x₂ y - st_s.ℓ₃) ≤
      max 0 (arm st_t.x₃ st_t.x₂ y - st_t.ℓ₃) := by
    by_cases hlt : st.ℓ₃ < dist st.x₃ e
    · have hv3 : intervalRate p (dist st.x₃ e) st.ℓ₃ = 0 := intervalRate_of_lt p hlt
      have hℓt : st_t.ℓ₃ = st.ℓ₃ := by simp [st_t, hv3]
      have hℓs : st_s.ℓ₃ = st.ℓ₃ := by simp [st_s, hv3]
      rw [hℓt, hℓs]
      exact max_le_max_left 0 (by linarith)
    · push Not at hlt
      obtain ⟨_, _, hd3s, _, _, _, _⟩ := phaseITraj_dists p he hs0 hs
      have hct : c₃ * s ≤ dist st.x₃ e :=
        le_trans (mul_le_mul_of_nonneg_left hs (le_of_lt (passiveSpeed_pos _ _ _)))
          (phaseIDur_mul_c₃_le p st r e)
      obtain ⟨_, _, h3_eq, h3_gt⟩ := phaseITraj_interval_rel hd3 hv.ℓ₃_nonneg hct
        (fun hne ↦ le_trans hs (phaseIDur_le_gap₃ p st r e hne))
      have hd_le_ℓ : dist st_s.x₃ e ≤ st_s.ℓ₃ := by
        rw [hd3s, phaseITraj_ℓ₃]
        rcases eq_or_lt_of_le hlt with heq | hgt
        · linarith [h3_eq heq.symm]
        · exact (h3_gt hgt).1
      rw [max_eq_left (by linarith)]
      exact le_max_left _ _
  rw [pairCost_eq, pairCost_eq]
  nlinarith

/-- Rate-of-change (`HasDerivAt`) form of **Corollary `cor:passiveMovingAwayMatching`**
(`main.tex:365-367`): if `x₂`'s matching contribution has derivative `d'` at `t ∈ [0, τ)` while
`x₃` stays matched to `r` on `[t, t + ε]`, then `d' ≤ c₂ * (1 - ψ)`. -/
theorem cor_passiveMovingAwayMatching2_deriv_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : SpeedParams) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    {st : TrackerState E} {r e y : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd2 : 0 < dist st.x₂ e) {t d' ε : ℝ}
    (ht0 : 0 ≤ t) (hε : 0 < ε) (htε : t + ε ≤ phaseIDur p st r e)
    (hmatch : ∀ s ∈ Set.Icc t (t + ε),
      arm (phaseITraj p st r e s).x₂ (phaseITraj p st r e s).x₃ y ≤
        dist (phaseITraj p st r e s).x₂ e)
    (hderiv : HasDerivAt
      (fun u ↦ pairCost ψ (phaseITraj p st r e u).x₂ (phaseITraj p st r e u).x₃
        (phaseITraj p st r e u).ℓ₂ y) d' t) :
    d' ≤ passiveSpeed p (dist st.x₂ e) st.ℓ₂ * (1 - ψ) := by
  set c₂ := passiveSpeed p (dist st.x₂ e) st.ℓ₂
  set g : ℝ → ℝ := fun u ↦ pairCost ψ (phaseITraj p st r e u).x₂
    (phaseITraj p st r e u).x₃ (phaseITraj p st r e u).ℓ₂ y
  by_contra hgt
  push Not at hgt
  have hsl : Filter.Tendsto (fun h : ℝ ↦ (g (t + h) - g t) / h) (nhdsWithin 0 (Set.Ioi 0))
      (nhds d') := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono t (fun x (hx : x ∈ Set.Ioi t) ↦ ne_of_gt hx))
    have hcomp : Filter.Tendsto (fun h : ℝ ↦ t + h) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin t (Set.Ioi t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun h : ℝ ↦ t + h) := continuous_const.add continuous_id
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact lt_add_of_pos_right t hh
    have h2 := h1.comp hcomp
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [slope_def_field, add_sub_cancel_left]
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (g (t + h) - g t) / h ≤ c₂ * (1 - ψ) := by
    have hmem : Set.Ioo 0 ε ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hε
    filter_upwards [hmem] with h ⟨hh0, hhε⟩
    have hbd := passiveMovingAway_pairCost2_le p hψ0 hψ1 hv he hd2 ht0 (by linarith)
      (by linarith) (hmatch (t + h) ⟨by linarith, by linarith⟩)
    rw [div_le_iff₀ hh0]
    simpa [g, c₂, add_sub_cancel_left] using hbd
  have hle := le_of_tendsto hsl hev
  linarith

/-- Symmetric `HasDerivAt` form of **Corollary `cor:passiveMovingAwayMatching`** for `x₃`. -/
theorem cor_passiveMovingAwayMatching3_deriv_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : SpeedParams) {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    {st : TrackerState E} {r e y : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd3 : 0 < dist st.x₃ e) {t d' ε : ℝ}
    (ht0 : 0 ≤ t) (hε : 0 < ε) (htε : t + ε ≤ phaseIDur p st r e)
    (hmatch : ∀ s ∈ Set.Icc t (t + ε),
      arm (phaseITraj p st r e s).x₃ (phaseITraj p st r e s).x₂ y ≤
        dist (phaseITraj p st r e s).x₃ e)
    (hderiv : HasDerivAt
      (fun u ↦ pairCost ψ (phaseITraj p st r e u).x₃ (phaseITraj p st r e u).x₂
        (phaseITraj p st r e u).ℓ₃ y) d' t) :
    d' ≤ passiveSpeed p (dist st.x₃ e) st.ℓ₃ * (1 - ψ) := by
  set c₃ := passiveSpeed p (dist st.x₃ e) st.ℓ₃
  set g : ℝ → ℝ := fun u ↦ pairCost ψ (phaseITraj p st r e u).x₃
    (phaseITraj p st r e u).x₂ (phaseITraj p st r e u).ℓ₃ y
  by_contra hgt
  push Not at hgt
  have hsl : Filter.Tendsto (fun h : ℝ ↦ (g (t + h) - g t) / h) (nhdsWithin 0 (Set.Ioi 0))
      (nhds d') := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono t (fun x (hx : x ∈ Set.Ioi t) ↦ ne_of_gt hx))
    have hcomp : Filter.Tendsto (fun h : ℝ ↦ t + h) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin t (Set.Ioi t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun h : ℝ ↦ t + h) := continuous_const.add continuous_id
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact lt_add_of_pos_right t hh
    have h2 := h1.comp hcomp
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [slope_def_field, add_sub_cancel_left]
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (g (t + h) - g t) / h ≤ c₃ * (1 - ψ) := by
    have hmem : Set.Ioo 0 ε ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hε
    filter_upwards [hmem] with h ⟨hh0, hhε⟩
    have hbd := passiveMovingAway_pairCost3_le p hψ0 hψ1 hv he hd3 ht0 (by linarith)
      (by linarith) (hmatch (t + h) ⟨by linarith, by linarith⟩)
    rw [div_le_iff₀ hh0]
    simpa [g, c₃, add_sub_cancel_left] using hbd
  have hle := le_of_tendsto hsl hev
  linarith

/-! ### Exact Phase I Change for the Passive Taxi Matched to `r` and for `Σ` -/

private theorem phaseITraj_matched_pairCost2 {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : SpeedParams) (ψ : ℝ) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd2 : 0 < dist st.x₂ e) {t s : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ phaseIDur p st r e) :
    let st_t := phaseITraj p st r e t
    let st_s := phaseITraj p st r e s
    (st.ℓ₂ < dist st.x₂ e →
      pairCost ψ st_s.x₂ st_s.x₃ st_s.ℓ₂ r - pairCost ψ st_t.x₂ st_t.x₃ st_t.ℓ₂ r = -(s - t)) ∧
    (dist st.x₂ e ≤ st.ℓ₂ →
      pairCost ψ st_s.x₂ st_s.x₃ st_s.ℓ₂ r - pairCost ψ st_t.x₂ st_t.x₃ st_t.ℓ₂ r =
        -(1 + p.b) * (1 - ψ) * (s - t)) := by
  dsimp only
  set st_t := phaseITraj p st r e t
  set st_s := phaseITraj p st r e s
  have hs0 : 0 ≤ s := le_trans ht0 hts
  have ht : t ≤ phaseIDur p st r e := le_trans hts hs
  obtain ⟨_, hd2t, _, _, _, _, het⟩ := phaseITraj_dists p he ht0 ht
  obtain ⟨_, hd2s, _, _, _, _, hes⟩ := phaseITraj_dists p he hs0 hs
  have harm_t : arm st_t.x₂ st_t.x₃ r = dist st_t.x₂ e :=
    ((isTripodCenter_iff_arm _ _ _ _).1 het).1.symm
  have harm_s : arm st_s.x₂ st_s.x₃ r = dist st_s.x₂ e :=
    ((isTripodCenter_iff_arm _ _ _ _).1 hes).1.symm
  have hdr_t : dist st_t.x₂ r = dist st_t.x₂ e + dist e r := het.dist_xz
  have hdr_s : dist st_s.x₂ r = dist st_s.x₂ e + dist e r := hes.dist_xz
  have hct_t : passiveSpeed p (dist st.x₂ e) st.ℓ₂ * t ≤ dist st.x₂ e :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt (passiveSpeed_pos _ _ _)))
      (phaseIDur_mul_c₂_le p st r e)
  have hct_s : passiveSpeed p (dist st.x₂ e) st.ℓ₂ * s ≤ dist st.x₂ e :=
    le_trans (mul_le_mul_of_nonneg_left hs (le_of_lt (passiveSpeed_pos _ _ _)))
      (phaseIDur_mul_c₂_le p st r e)
  obtain ⟨_, h2t_lt, h2t_eq, h2t_gt⟩ := phaseITraj_interval_rel hd2 hv.ℓ₂_nonneg hct_t
    (fun hne ↦ le_trans ht (phaseIDur_le_gap₂ p st r e hne))
  obtain ⟨_, h2s_lt, h2s_eq, h2s_gt⟩ := phaseITraj_interval_rel hd2 hv.ℓ₂_nonneg hct_s
    (fun hne ↦ le_trans hs (phaseIDur_le_gap₂ p st r e hne))
  constructor
  · intro hlt
    have hc : passiveSpeed p (dist st.x₂ e) st.ℓ₂ = 1 := passiveSpeed_of_lt p hlt
    have hvt : st_t.ℓ₂ = st.ℓ₂ := by simp [st_t, intervalRate_of_lt p hlt]
    have hvs : st_s.ℓ₂ = st.ℓ₂ := by simp [st_s, intervalRate_of_lt p hlt]
    have hle_t : st_t.ℓ₂ ≤ dist st_t.x₂ e := by rw [hd2t, phaseITraj_ℓ₂]; exact (h2t_lt hlt).2.1
    have hle_s : st_s.ℓ₂ ≤ dist st_s.x₂ e := by rw [hd2s, phaseITraj_ℓ₂]; exact (h2s_lt hlt).2.1
    rw [pairCost_eq, pairCost_eq, harm_t, harm_s, hdr_t, hdr_s,
      max_eq_right (by linarith), max_eq_right (by linarith), hvt, hvs, hd2t, hd2s, hc]
    ring
  · intro hge
    have hc : passiveSpeed p (dist st.x₂ e) st.ℓ₂ = 1 + p.b := passiveSpeed_of_le p hge hd2
    have hle_t : dist st_t.x₂ e ≤ st_t.ℓ₂ := by
      rw [hd2t, phaseITraj_ℓ₂]
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith [h2t_eq heq.symm]
      · exact (h2t_gt hgt).1
    have hle_s : dist st_s.x₂ e ≤ st_s.ℓ₂ := by
      rw [hd2s, phaseITraj_ℓ₂]
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith [h2s_eq heq.symm]
      · exact (h2s_gt hgt).1
    rw [pairCost_eq, pairCost_eq, harm_t, harm_s, hdr_t, hdr_s,
      max_eq_left (by linarith), max_eq_left (by linarith), hd2t, hd2s, hc]
    ring

private theorem phaseITraj_matched_pairCost3 {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : SpeedParams) (ψ : ℝ) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd3 : 0 < dist st.x₃ e) {t s : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ phaseIDur p st r e) :
    let st_t := phaseITraj p st r e t
    let st_s := phaseITraj p st r e s
    (st.ℓ₃ < dist st.x₃ e →
      pairCost ψ st_s.x₃ st_s.x₂ st_s.ℓ₃ r - pairCost ψ st_t.x₃ st_t.x₂ st_t.ℓ₃ r = -(s - t)) ∧
    (dist st.x₃ e ≤ st.ℓ₃ →
      pairCost ψ st_s.x₃ st_s.x₂ st_s.ℓ₃ r - pairCost ψ st_t.x₃ st_t.x₂ st_t.ℓ₃ r =
        -(1 + p.b) * (1 - ψ) * (s - t)) := by
  dsimp only
  set st_t := phaseITraj p st r e t
  set st_s := phaseITraj p st r e s
  have hs0 : 0 ≤ s := le_trans ht0 hts
  have ht : t ≤ phaseIDur p st r e := le_trans hts hs
  obtain ⟨_, _, hd3t, _, _, _, het⟩ := phaseITraj_dists p he ht0 ht
  obtain ⟨_, _, hd3s, _, _, _, hes⟩ := phaseITraj_dists p he hs0 hs
  have harm_t : arm st_t.x₃ st_t.x₂ r = dist st_t.x₃ e :=
    ((isTripodCenter_iff_arm _ _ _ _).1 het).2.1.symm
  have harm_s : arm st_s.x₃ st_s.x₂ r = dist st_s.x₃ e :=
    ((isTripodCenter_iff_arm _ _ _ _).1 hes).2.1.symm
  have hdr_t : dist st_t.x₃ r = dist st_t.x₃ e + dist e r := het.dist_yz
  have hdr_s : dist st_s.x₃ r = dist st_s.x₃ e + dist e r := hes.dist_yz
  have hct_t : passiveSpeed p (dist st.x₃ e) st.ℓ₃ * t ≤ dist st.x₃ e :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt (passiveSpeed_pos _ _ _)))
      (phaseIDur_mul_c₃_le p st r e)
  have hct_s : passiveSpeed p (dist st.x₃ e) st.ℓ₃ * s ≤ dist st.x₃ e :=
    le_trans (mul_le_mul_of_nonneg_left hs (le_of_lt (passiveSpeed_pos _ _ _)))
      (phaseIDur_mul_c₃_le p st r e)
  obtain ⟨_, h3t_lt, h3t_eq, h3t_gt⟩ := phaseITraj_interval_rel hd3 hv.ℓ₃_nonneg hct_t
    (fun hne ↦ le_trans ht (phaseIDur_le_gap₃ p st r e hne))
  obtain ⟨_, h3s_lt, h3s_eq, h3s_gt⟩ := phaseITraj_interval_rel hd3 hv.ℓ₃_nonneg hct_s
    (fun hne ↦ le_trans hs (phaseIDur_le_gap₃ p st r e hne))
  constructor
  · intro hlt
    have hc : passiveSpeed p (dist st.x₃ e) st.ℓ₃ = 1 := passiveSpeed_of_lt p hlt
    have hvt : st_t.ℓ₃ = st.ℓ₃ := by simp [st_t, intervalRate_of_lt p hlt]
    have hvs : st_s.ℓ₃ = st.ℓ₃ := by simp [st_s, intervalRate_of_lt p hlt]
    have hle_t : st_t.ℓ₃ ≤ dist st_t.x₃ e := by rw [hd3t, phaseITraj_ℓ₃]; exact (h3t_lt hlt).2.1
    have hle_s : st_s.ℓ₃ ≤ dist st_s.x₃ e := by rw [hd3s, phaseITraj_ℓ₃]; exact (h3s_lt hlt).2.1
    rw [pairCost_eq, pairCost_eq, harm_t, harm_s, hdr_t, hdr_s,
      max_eq_right (by linarith), max_eq_right (by linarith), hvt, hvs, hd3t, hd3s, hc]
    ring
  · intro hge
    have hc : passiveSpeed p (dist st.x₃ e) st.ℓ₃ = 1 + p.b := passiveSpeed_of_le p hge hd3
    have hle_t : dist st_t.x₃ e ≤ st_t.ℓ₃ := by
      rw [hd3t, phaseITraj_ℓ₃]
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith [h3t_eq heq.symm]
      · exact (h3t_gt hgt).1
    have hle_s : dist st_s.x₃ e ≤ st_s.ℓ₃ := by
      rw [hd3s, phaseITraj_ℓ₃]
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith [h3s_eq heq.symm]
      · exact (h3s_gt hgt).1
    rw [pairCost_eq, pairCost_eq, harm_t, harm_s, hdr_t, hdr_s,
      max_eq_left (by linarith), max_eq_left (by linarith), hd3t, hd3s, hc]
    ring

private theorem phaseITraj_sigma_sub_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd2 : 0 < dist st.x₂ e) (hd3 : 0 < dist st.x₃ e)
    {t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ phaseIDur p st r e) :
    sigmaPotential (phaseITraj p st r e s) - sigmaPotential (phaseITraj p st r e t) ≤
      2 * (s - t) := by
  have hs0 : 0 ≤ s := le_trans ht0 hts
  have ht : t ≤ phaseIDur p st r e := le_trans hts hs
  obtain ⟨_, hd2t, hd3t, _, _, _, het⟩ := phaseITraj_dists p he ht0 ht
  obtain ⟨_, hd2s, hd3s, _, _, _, hes⟩ := phaseITraj_dists p he hs0 hs
  have hv_le : ∀ d ℓ : ℝ, 0 < d →
      intervalRate p d ℓ ≤ 0 ∧ -(passiveSpeed p d ℓ + intervalRate p d ℓ) ≥ -1 := by
    intro d ℓ hd
    rcases lt_trichotomy ℓ d with h | h | h
    · rw [intervalRate_of_lt p h, passiveSpeed_of_lt p h]; constructor <;> linarith
    · rw [intervalRate_of_eq p h, passiveSpeed_of_le p (le_of_eq h.symm) hd]
      constructor <;> linarith [p.hb_pos]
    · rw [intervalRate_of_gt p h, passiveSpeed_of_le p (le_of_lt h) hd]
      constructor <;> linarith [p.hb_pos]
  obtain ⟨hv2_np, hq2⟩ := hv_le (dist st.x₂ e) st.ℓ₂ hd2
  obtain ⟨hv3_np, hq3⟩ := hv_le (dist st.x₃ e) st.ℓ₃ hd3
  have hℓ2_dec : (phaseITraj p st r e s).ℓ₂ ≤ (phaseITraj p st r e t).ℓ₂ := by
    rw [phaseITraj_ℓ₂, phaseITraj_ℓ₂]; nlinarith
  have hℓ3_dec : (phaseITraj p st r e s).ℓ₃ ≤ (phaseITraj p st r e t).ℓ₃ := by
    rw [phaseITraj_ℓ₃, phaseITraj_ℓ₃]; nlinarith
  have hmin_dec : min (phaseITraj p st r e s).ℓ₂ (phaseITraj p st r e s).ℓ₃ ≤
      min (phaseITraj p st r e t).ℓ₂ (phaseITraj p st r e t).ℓ₃ := min_le_min hℓ2_dec hℓ3_dec
  have hgap : (dist (phaseITraj p st r e s).x₂ (phaseITraj p st r e s).x₃ -
      (phaseITraj p st r e s).ℓ₂ - (phaseITraj p st r e s).ℓ₃) -
      (dist (phaseITraj p st r e t).x₂ (phaseITraj p st r e t).x₃ -
      (phaseITraj p st r e t).ℓ₂ - (phaseITraj p st r e t).ℓ₃) ≥ -2 * (s - t) := by
    rw [hes.dist_xy, het.dist_xy, hd2s, hd3s, hd2t, hd3t,
      phaseITraj_ℓ₂, phaseITraj_ℓ₂, phaseITraj_ℓ₃, phaseITraj_ℓ₃]
    nlinarith
  rw [sigmaPotential_eq, sigmaPotential_eq]
  apply sub_le_iff_le_add.2
  set arg := min (phaseITraj p st r e t).ℓ₂ (phaseITraj p st r e t).ℓ₃ -
      (dist (phaseITraj p st r e t).x₂ (phaseITraj p st r e t).x₃ -
        (phaseITraj p st r e t).ℓ₂ - (phaseITraj p st r e t).ℓ₃)
  exact max_le (by linarith [le_max_left 0 arg]) (by linarith [le_max_right 0 arg])

private theorem phaseITraj_sigma_sub_eq_of_eq {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : SpeedParams) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hd2 : 0 < dist st.x₂ e) (hd3 : 0 < dist st.x₃ e)
    (heq2 : st.ℓ₂ = dist st.x₂ e) (heq3 : st.ℓ₃ = dist st.x₃ e)
    {t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ phaseIDur p st r e) :
    sigmaPotential (phaseITraj p st r e s) - sigmaPotential (phaseITraj p st r e t) =
      -(1 + p.b) * (s - t) := by
  have hs0 : 0 ≤ s := le_trans ht0 hts
  have ht : t ≤ phaseIDur p st r e := le_trans hts hs
  have hv_t := phaseITraj_valid p hv he ht0 ht
  have hv_s := phaseITraj_valid p hv he hs0 hs
  obtain ⟨_, hd2t, hd3t, _, _, _, het⟩ := phaseITraj_dists p he ht0 ht
  obtain ⟨_, hd2s, hd3s, _, _, _, hes⟩ := phaseITraj_dists p he hs0 hs
  have hc2 : passiveSpeed p (dist st.x₂ e) st.ℓ₂ = 1 + p.b :=
    passiveSpeed_of_le p (le_of_eq heq2.symm) hd2
  have hc3 : passiveSpeed p (dist st.x₃ e) st.ℓ₃ = 1 + p.b :=
    passiveSpeed_of_le p (le_of_eq heq3.symm) hd3
  have hv2 : intervalRate p (dist st.x₂ e) st.ℓ₂ = -(1 + p.b) := intervalRate_of_eq p heq2
  have hv3 : intervalRate p (dist st.x₃ e) st.ℓ₃ = -(1 + p.b) := intervalRate_of_eq p heq3
  have hℓ2t : (phaseITraj p st r e t).ℓ₂ = dist st.x₂ e - (1 + p.b) * t := by
    rw [phaseITraj_ℓ₂, hv2, heq2]; ring
  have hℓ3t : (phaseITraj p st r e t).ℓ₃ = dist st.x₃ e - (1 + p.b) * t := by
    rw [phaseITraj_ℓ₃, hv3, heq3]; ring
  have hℓ2s : (phaseITraj p st r e s).ℓ₂ = dist st.x₂ e - (1 + p.b) * s := by
    rw [phaseITraj_ℓ₂, hv2, heq2]; ring
  have hℓ3s : (phaseITraj p st r e s).ℓ₃ = dist st.x₃ e - (1 + p.b) * s := by
    rw [phaseITraj_ℓ₃, hv3, heq3]; ring
  have hgapt : dist (phaseITraj p st r e t).x₂ (phaseITraj p st r e t).x₃ -
      (phaseITraj p st r e t).ℓ₂ - (phaseITraj p st r e t).ℓ₃ = 0 := by
    rw [het.dist_xy, hd2t, hd3t, hc2, hc3, hℓ2t, hℓ3t]; ring
  have hgaps : dist (phaseITraj p st r e s).x₂ (phaseITraj p st r e s).x₃ -
      (phaseITraj p st r e s).ℓ₂ - (phaseITraj p st r e s).ℓ₃ = 0 := by
    rw [hes.dist_xy, hd2s, hd3s, hc2, hc3, hℓ2s, hℓ3s]; ring
  rw [sigmaPotential_eq, sigmaPotential_eq, hgaps, hgapt, sub_zero, sub_zero,
    max_eq_right (le_min hv_s.ℓ₂_nonneg hv_s.ℓ₃_nonneg),
    max_eq_right (le_min hv_t.ℓ₂_nonneg hv_t.ℓ₃_nonneg),
    hℓ2s, hℓ3s, hℓ2t, hℓ3t,
    min_sub_sub_right (dist st.x₂ e) (dist st.x₃ e) ((1 + p.b) * s),
    min_sub_sub_right (dist st.x₂ e) (dist st.x₃ e) ((1 + p.b) * t)]
  ring

/-! ### Claim `claim:onlineMovement` (`main.tex:345-350`, `379-397`) -/

private theorem phaseI_rate_combine (p : AnalysisParams) {dᵢ dⱼ ℓᵢ ℓⱼ Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hdᵢ : 0 < dᵢ) (hdⱼ : 0 < dⱼ)
    (hsum : ℓᵢ + ℓⱼ ≤ dᵢ + dⱼ)
    {dM dSig : ℝ}
    (hSig_gen : dSig ≤ 2 * Δ)
    (hSig_eq : ℓᵢ = dᵢ → ℓⱼ = dⱼ → dSig = -(1 + p.speed.b) * Δ)
    (hM_lt : ℓᵢ < dᵢ →
      dM ≤ (p.speed.a - 1 + passiveSpeed p.speed dⱼ ℓⱼ * (1 - p.ψ)) * Δ)
    (hM_ge : dᵢ ≤ ℓᵢ →
      dM ≤ (p.speed.a - (1 + p.speed.b) * (1 - p.ψ) +
        passiveSpeed p.speed dⱼ ℓⱼ * (1 - p.ψ)) * Δ) :
    (p.speed.a + passiveSpeed p.speed dᵢ ℓᵢ + passiveSpeed p.speed dⱼ ℓⱼ) * Δ +
      p.α * dM + p.β * dSig ≤ 0 := by
  have hα := le_of_lt p.α_pos
  have hβ := le_of_lt p.β_pos
  have hψ1 : 0 ≤ 1 - p.ψ := by linarith [p.hψ_lt]
  have hcj_le : passiveSpeed p.speed dⱼ ℓⱼ ≤ 1 + p.speed.b := passiveSpeed_le _ _ _
  by_cases h1 : ℓᵢ < dᵢ
  · have hci : passiveSpeed p.speed dᵢ ℓᵢ = 1 := passiveSpeed_of_lt p.speed h1
    have hM := hM_lt h1
    rw [hci]
    have hcoeff : (p.speed.a + 1 + passiveSpeed p.speed dⱼ ℓⱼ) +
        p.α * (p.speed.a - 1 + passiveSpeed p.speed dⱼ ℓⱼ * (1 - p.ψ)) + p.β * 2 ≤ 0 := by
      have h1' := p.h_ineq1
      have hcj_mul : passiveSpeed p.speed dⱼ ℓⱼ * (1 - p.ψ) ≤ (1 + p.speed.b) * (1 - p.ψ) :=
        mul_le_mul_of_nonneg_right hcj_le hψ1
      nlinarith
    nlinarith
  · push Not at h1
    have hci : passiveSpeed p.speed dᵢ ℓᵢ = 1 + p.speed.b := passiveSpeed_of_le p.speed h1 hdᵢ
    have hM := hM_ge h1
    rw [hci]
    by_cases h2 : ℓⱼ < dⱼ
    · have hcj : passiveSpeed p.speed dⱼ ℓⱼ = 1 := passiveSpeed_of_lt p.speed h2
      rw [hcj] at hM ⊢
      have hcoeff : (p.speed.a + (1 + p.speed.b) + 1) +
          p.α * (p.speed.a - (1 + p.speed.b) * (1 - p.ψ) + 1 * (1 - p.ψ)) + p.β * 2 ≤ 0 := by
        linarith [p.h_ineq2]
      nlinarith
    · push Not at h2
      have heq_i : ℓᵢ = dᵢ := by linarith
      have heq_j : ℓⱼ = dⱼ := by linarith
      have hcj : passiveSpeed p.speed dⱼ ℓⱼ = 1 + p.speed.b := passiveSpeed_of_le p.speed h2 hdⱼ
      have hSig := hSig_eq heq_i heq_j
      rw [hcj] at hM ⊢
      have hcoeff : (p.speed.a + (1 + p.speed.b) + (1 + p.speed.b)) +
          p.α * (p.speed.a - (1 + p.speed.b) * (1 - p.ψ) + (1 + p.speed.b) * (1 - p.ψ)) -
          p.β * (1 + p.speed.b) ≤ 0 := by
        linarith [p.h_ineq3]
      nlinarith

private theorem continuous_pairCost {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) {xᵢ xⱼ : ℝ → E} {ℓᵢ : ℝ → ℝ} (y : E)
    (hxᵢ : Continuous xᵢ) (hxⱼ : Continuous xⱼ) (hℓᵢ : Continuous ℓᵢ) :
    Continuous (fun t ↦ pairCost ψ (xᵢ t) (xⱼ t) (ℓᵢ t) y) := by
  have hfun : (fun t ↦ pairCost ψ (xᵢ t) (xⱼ t) (ℓᵢ t) y) =
      fun t ↦ (1 - ψ) * dist (xᵢ t) y + ψ * max 0 (arm (xᵢ t) (xⱼ t) y - ℓᵢ t) := by
    ext t; exact pairCost_eq _ _ _ _ _
  rw [hfun]
  have harm : Continuous (fun t ↦ arm (xᵢ t) (xⱼ t) y) := by
    have ha : (fun t ↦ arm (xᵢ t) (xⱼ t) y) =
        fun t ↦ (dist (xᵢ t) (xⱼ t) + dist (xᵢ t) y - dist (xⱼ t) y) / 2 := by
      ext t; exact arm_eq _ _ _
    rw [ha]
    exact (((hxᵢ.dist hxⱼ).add (hxᵢ.dist continuous_const)).sub
      (hxⱼ.dist continuous_const)).div_const 2
  exact (continuous_const.mul (hxᵢ.dist continuous_const)).add
    (continuous_const.mul (continuous_const.max (harm.sub hℓᵢ)))

private theorem phaseIStep_passive_offline_aux {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : AnalysisParams) {st : TrackerState E} {r e y₁ yOther : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e) :
    let y : TaxiTriple E := ⟨y₁, yOther, r⟩
    phaseIStepCost p.speed st r e +
      potential p (phaseIStep p.speed st r e) y - potential p st y ≤ 0 := by
  dsimp only
  set y : TaxiTriple E := ⟨y₁, yOther, r⟩
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · have hdur : phaseIDur p.speed st r e = 0 := phaseIDur_eq_zero_of p.speed st r e hstop
    rw [phaseIStepCost_eq, phaseIStep_eq, hdur, mul_zero, phaseITraj_zero, zero_add, sub_self]
  · push Not at hstop
    rcases hstop with ⟨_, hd2_ne, hd3_ne⟩
    have hd2 : 0 < dist st.x₂ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd2_ne)
    have hd3 : 0 < dist st.x₃ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd3_ne)
    set τ := phaseIDur p.speed st r e
    have hτ0 : 0 ≤ τ := phaseIDur_nonneg p.speed st r e
    set c₂ := passiveSpeed p.speed (dist st.x₂ e) st.ℓ₂
    set c₃ := passiveSpeed p.speed (dist st.x₃ e) st.ℓ₃
    set F : ℝ → ℝ := fun t ↦
      (p.speed.a + c₂ + c₃) * t + potential p (phaseITraj p.speed st r e t) y
    have hx1c : Continuous (fun t ↦ (phaseITraj p.speed st r e t).x₁) := by
      simp_rw [phaseITraj_x₁]
      exact (continuous_moveToward st.x₁ r).comp (continuous_const.mul continuous_id)
    have hx2c : Continuous (fun t ↦ (phaseITraj p.speed st r e t).x₂) := by
      simp_rw [phaseITraj_x₂]
      exact (continuous_moveToward st.x₂ e).comp (continuous_const.mul continuous_id)
    have hx3c : Continuous (fun t ↦ (phaseITraj p.speed st r e t).x₃) := by
      simp_rw [phaseITraj_x₃]
      exact (continuous_moveToward st.x₃ e).comp (continuous_const.mul continuous_id)
    have hℓ2c : Continuous (fun t ↦ (phaseITraj p.speed st r e t).ℓ₂) := by
      simp_rw [phaseITraj_ℓ₂]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hℓ3c : Continuous (fun t ↦ (phaseITraj p.speed st r e t).ℓ₃) := by
      simp_rw [phaseITraj_ℓ₃]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hFcont : Continuous F := by
      have hM : Continuous (fun t ↦ matchingPotential p.ψ (phaseITraj p.speed st r e t) y) := by
        simp_rw [matchingPotential_eq]
        have hmc : ∀ a b : E, Continuous (fun t ↦ matchingCost p.ψ (phaseITraj p.speed st r e t)
            y.x₁ a b) := fun a b ↦ by
          simp_rw [matchingCost_eq]
          exact ((hx1c.dist continuous_const).add
            (continuous_pairCost p.ψ a hx2c hx3c hℓ2c)).add
            (continuous_pairCost p.ψ b hx3c hx2c hℓ3c)
        exact (hmc y.x₂ y.x₃).min (hmc y.x₃ y.x₂)
      have hSig : Continuous (fun t ↦ sigmaPotential (phaseITraj p.speed st r e t)) := by
        simp_rw [sigmaPotential_eq]
        exact continuous_const.max
          ((hℓ2c.min hℓ3c).sub (((hx2c.dist hx3c).sub hℓ2c).sub hℓ3c))
      change Continuous (fun t ↦ (p.speed.a + c₂ + c₃) * t +
        potential p (phaseITraj p.speed st r e t) y)
      simp_rw [potential_eq]
      exact (continuous_const.mul continuous_id).add
        ((continuous_const.mul hM).add (continuous_const.mul hSig))
    set δ : ℝ → ℝ := fun t ↦
      arm (phaseITraj p.speed st r e t).x₂ (phaseITraj p.speed st r e t).x₃ yOther -
        dist (phaseITraj p.speed st r e t).x₂ e
    have hδcont : Continuous δ := by
      change Continuous (fun t ↦ arm (phaseITraj p.speed st r e t).x₂
          (phaseITraj p.speed st r e t).x₃ yOther - dist (phaseITraj p.speed st r e t).x₂ e)
      simp_rw [arm_eq]
      exact ((((hx2c.dist hx3c).add (hx2c.dist continuous_const)).sub
        (hx3c.dist continuous_const)).div_const 2).sub (hx2c.dist continuous_const)
    -- Helper: if `δ t ≤ 0` and `δ s ≤ 0` with `0 ≤ t ≤ s ≤ τ`, then `F s ≤ F t`.
    have hcaseA : ∀ {t s : ℝ}, 0 ≤ t → t ≤ s → s ≤ τ → δ t ≤ 0 → δ s ≤ 0 → F s ≤ F t := by
      intro t s ht0 hts hs hδt hδs
      set st_t := phaseITraj p.speed st r e t
      set st_s := phaseITraj p.speed st r e s
      have ht : t ≤ τ := le_trans hts hs
      have hs0 : 0 ≤ s := le_trans ht0 hts
      obtain ⟨_, _, _, _, _, _, het⟩ := phaseITraj_dists p.speed he ht0 ht
      obtain ⟨hd1_ts, _, _, _⟩ := phaseITraj_step_dists p.speed he ht0 hts hs
      have hharm_t : arm st_t.x₂ st_t.x₃ r = dist st_t.x₂ e :=
        ((isTripodCenter_iff_arm _ _ _ _).1 het).1.symm
      have hopt_t : matchingCost p.ψ st_t y₁ yOther r ≤ matchingCost p.ψ st_t y₁ r yOther := by
        rw [matchingCost_eq, matchingCost_eq]
        have hle := (branchingPointOrder_iff_arm p.hψ_pos p.hψ_lt st_t.x₂ st_t.x₃
          st_t.ℓ₂ st_t.ℓ₃ r yOther).2 (by rw [hharm_t]; linarith [hδt])
        linarith
      have hMt : matchingPotential p.ψ st_t y = matchingCost p.ψ st_t y₁ yOther r := by
        rw [matchingPotential_eq]; exact min_eq_left hopt_t
      have hMs : matchingPotential p.ψ st_s y ≤ matchingCost p.ψ st_s y₁ yOther r := by
        rw [matchingPotential_eq]; exact min_le_left _ _
      have hdx1 : dist st_s.x₁ y₁ - dist st_t.x₁ y₁ ≤ p.speed.a * (s - t) := by
        have htri := dist_triangle st_s.x₁ st_t.x₁ y₁
        rw [dist_comm st_s.x₁ st_t.x₁] at htri
        linarith
      have hpair2 := passiveMovingAway_pairCost2_le p.speed (le_of_lt p.hψ_pos) (le_of_lt p.hψ_lt)
        hv he hd2 ht0 hts hs (by linarith [hδs])
      obtain ⟨hpair3_lt, hpair3_ge⟩ := phaseITraj_matched_pairCost3 p.speed p.ψ hv he hd3 ht0 hts hs
      have hcomb := phaseI_rate_combine p (dᵢ := dist st.x₃ e) (dⱼ := dist st.x₂ e)
        (ℓᵢ := st.ℓ₃) (ℓⱼ := st.ℓ₂) (Δ := s - t) (by linarith) hd3 hd2
        (by linarith [hv.sum_le, he.dist_xy])
        (dM := matchingPotential p.ψ st_s y - matchingPotential p.ψ st_t y)
        (dSig := sigmaPotential st_s - sigmaPotential st_t)
        (phaseITraj_sigma_sub_le p.speed he hd2 hd3 ht0 hts hs)
        (fun h3 h2 ↦ phaseITraj_sigma_sub_eq_of_eq p.speed hv he hd2 hd3 h2 h3 ht0 hts hs)
        (fun hlt ↦ by
          have h3 := hpair3_lt hlt
          rw [hMt]
          simp only [matchingCost_eq] at hMs ⊢
          linarith)
        (fun hge ↦ by
          have h3 := hpair3_ge hge
          rw [hMt]
          simp only [matchingCost_eq] at hMs ⊢
          linarith)
      change (p.speed.a + c₂ + c₃) * s + potential p st_s y ≤
        (p.speed.a + c₂ + c₃) * t + potential p st_t y
      rw [potential_eq, potential_eq]
      linarith
    -- Symmetric helper: if `0 ≤ δ t` and `0 ≤ δ s` with `0 ≤ t ≤ s ≤ τ`, then `F s ≤ F t`.
    have hcaseB : ∀ {t s : ℝ}, 0 ≤ t → t ≤ s → s ≤ τ → 0 ≤ δ t → 0 ≤ δ s → F s ≤ F t := by
      intro t s ht0 hts hs hδt hδs
      set st_t := phaseITraj p.speed st r e t
      set st_s := phaseITraj p.speed st r e s
      have ht : t ≤ τ := le_trans hts hs
      have hs0 : 0 ≤ s := le_trans ht0 hts
      obtain ⟨_, _, _, _, _, _, het⟩ := phaseITraj_dists p.speed he ht0 ht
      obtain ⟨_, _, _, _, _, _, hes⟩ := phaseITraj_dists p.speed he hs0 hs
      obtain ⟨hd1_ts, _, _, _⟩ := phaseITraj_step_dists p.speed he ht0 hts hs
      have hharm_t : arm st_t.x₂ st_t.x₃ r = dist st_t.x₂ e :=
        ((isTripodCenter_iff_arm _ _ _ _).1 het).1.symm
      have hopt_t : matchingCost p.ψ st_t y₁ r yOther ≤ matchingCost p.ψ st_t y₁ yOther r := by
        rw [matchingCost_eq, matchingCost_eq]
        have hle := (branchingPointOrder_iff_arm p.hψ_pos p.hψ_lt st_t.x₂ st_t.x₃
          st_t.ℓ₂ st_t.ℓ₃ yOther r).2 (by rw [hharm_t]; linarith [hδt])
        linarith
      have hMt : matchingPotential p.ψ st_t y = matchingCost p.ψ st_t y₁ r yOther := by
        rw [matchingPotential_eq]; exact min_eq_right hopt_t
      have hMs : matchingPotential p.ψ st_s y ≤ matchingCost p.ψ st_s y₁ r yOther := by
        rw [matchingPotential_eq]; exact min_le_right _ _
      have hdx1 : dist st_s.x₁ y₁ - dist st_t.x₁ y₁ ≤ p.speed.a * (s - t) := by
        have htri := dist_triangle st_s.x₁ st_t.x₁ y₁
        rw [dist_comm st_s.x₁ st_t.x₁] at htri
        linarith
      have hmatch3 : arm st_s.x₃ st_s.x₂ yOther ≤ dist st_s.x₃ e := by
        have hsum_arm : arm st_s.x₂ st_s.x₃ yOther + arm st_s.x₃ st_s.x₂ yOther =
            dist st_s.x₂ st_s.x₃ := arm_add_arm_eq_dist st_s.x₂ st_s.x₃ yOther
        linarith [hes.dist_xy, hδs]
      have hpair3 := passiveMovingAway_pairCost3_le p.speed (le_of_lt p.hψ_pos) (le_of_lt p.hψ_lt)
        hv he hd3 ht0 hts hs hmatch3
      obtain ⟨hpair2_lt, hpair2_ge⟩ := phaseITraj_matched_pairCost2 p.speed p.ψ hv he hd2 ht0 hts hs
      have hcomb := phaseI_rate_combine p (dᵢ := dist st.x₂ e) (dⱼ := dist st.x₃ e)
        (ℓᵢ := st.ℓ₂) (ℓⱼ := st.ℓ₃) (Δ := s - t) (by linarith) hd2 hd3
        (by linarith [hv.sum_le, he.dist_xy])
        (dM := matchingPotential p.ψ st_s y - matchingPotential p.ψ st_t y)
        (dSig := sigmaPotential st_s - sigmaPotential st_t)
        (phaseITraj_sigma_sub_le p.speed he hd2 hd3 ht0 hts hs)
        (fun h2 h3 ↦ phaseITraj_sigma_sub_eq_of_eq p.speed hv he hd2 hd3 h2 h3 ht0 hts hs)
        (fun hlt ↦ by
          have h2 := hpair2_lt hlt
          rw [hMt]
          simp only [matchingCost_eq] at hMs ⊢
          linarith)
        (fun hge ↦ by
          have h2 := hpair2_ge hge
          rw [hMt]
          simp only [matchingCost_eq] at hMs ⊢
          linarith)
      change (p.speed.a + c₂ + c₃) * s + potential p st_s y ≤
        (p.speed.a + c₂ + c₃) * t + potential p st_t y
      rw [potential_eq, potential_eq]
      linarith
    have hF_le : F τ ≤ F 0 := by
      refine antitone_of_locally_right_le hτ0 hFcont.continuousOn (fun t ⟨ht0, htτ⟩ ↦ ?_)
      rcases lt_trichotomy (δ t) 0 with hneg | hzero | hpos
      · have hopen : IsOpen { u | δ u < 0 } := isOpen_lt hδcont continuous_const
        obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 hopen t hneg
        refine ⟨ε / 2, by linarith, fun s ⟨hts, hsmax⟩ ↦ ?_⟩
        have hsτ : s ≤ τ := le_trans hsmax (min_le_left _ _)
        have hdist : dist s t < ε := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [le_trans hsmax (min_le_right _ _)]
        have hδs : δ s < 0 := hball hdist
        exact hcaseA ht0 hts hsτ (le_of_lt hneg) (le_of_lt hδs)
      · refine ⟨τ - t, by linarith, fun s ⟨hts, hsmax⟩ ↦ ?_⟩
        have hsτ : s ≤ τ := le_trans hsmax (min_le_left _ _)
        rcases le_total (δ s) 0 with hδs | hδs
        · exact hcaseA ht0 hts hsτ (le_of_eq hzero) hδs
        · exact hcaseB ht0 hts hsτ (le_of_eq hzero.symm) hδs
      · have hopen : IsOpen { u | 0 < δ u } := isOpen_lt continuous_const hδcont
        obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 hopen t hpos
        refine ⟨ε / 2, by linarith, fun s ⟨hts, hsmax⟩ ↦ ?_⟩
        have hsτ : s ≤ τ := le_trans hsmax (min_le_left _ _)
        have hdist : dist s t < ε := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [le_trans hsmax (min_le_right _ _)]
        have hδs : 0 < δ s := hball hdist
        exact hcaseB ht0 hts hsτ (le_of_lt hpos) (le_of_lt hδs)
    rw [phaseIStepCost_eq, phaseIStep_eq]
    have hF0 : F 0 = potential p st y := by simp [F, phaseITraj_zero]
    linarith

/-- Single Phase I segment satisfies `stepCost + ΔΦ ≤ 0` when a passive offline taxi is at `r`. -/
theorem phaseIStep_passive_offline_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : AnalysisParams) {st : TrackerState E} {r e : E} {y : TaxiTriple E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hy : y.x₂ = r ∨ y.x₃ = r) :
    phaseIStepCost p.speed st r e +
      potential p (phaseIStep p.speed st r e) y - potential p st y ≤ 0 := by
  rcases y with ⟨y₁, y₂, y₃⟩
  dsimp only at hy
  rcases hy with rfl | rfl
  · have hsym : ∀ s : TrackerState E,
        potential p s ⟨y₁, y₂, y₃⟩ = potential p s ⟨y₁, y₃, y₂⟩ := fun s ↦ by
      rw [potential_eq, potential_eq, matchingPotential_symm_passive]
    rw [hsym, hsym]
    exact phaseIStep_passive_offline_aux p hv he
  · exact phaseIStep_passive_offline_aux p hv he

/-- Phase II satisfies `stepCost + ΔΦ ≤ 0` when `x₂ = e` is the single unobstructed passive taxi
and a passive offline taxi is at `r`. -/
private theorem phaseIITraj2_passive_offline_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : AnalysisParams) {st : TrackerState E} {r y₁ yOther : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r st.x₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ phaseIIDur2 p.speed st r) :
    let y : TaxiTriple E := ⟨y₁, r, yOther⟩
    let st' := phaseIITraj2 p.speed st r t
    (p.speed.a + 1) * t + potential p st' y - potential p st y ≤ 0 := by
  dsimp only
  set y : TaxiTriple E := ⟨y₁, r, yOther⟩
  set st' := phaseIITraj2 p.speed st r t
  obtain ⟨_, he', _, hd2r', hd23', hx1d, hx2d⟩ := phaseIITraj2_valid p.speed hv he ht0 ht
  have harm0 : arm st.x₂ st.x₃ r = 0 := by
    have h := ((isTripodCenter_iff_arm _ _ _ _).1 he).1
    rw [dist_self] at h
    exact h.symm
  have harm1 : arm st'.x₂ st'.x₃ r = 0 := by
    have h := ((isTripodCenter_iff_arm _ _ _ _).1 he').1
    rw [dist_self] at h
    exact h.symm
  have hopt0 : matchingCost p.ψ st y₁ r yOther ≤ matchingCost p.ψ st y₁ yOther r := by
    rw [matchingCost_eq, matchingCost_eq]
    have hle := (branchingPointOrder_iff_arm p.hψ_pos p.hψ_lt st.x₂ st.x₃
      st.ℓ₂ st.ℓ₃ yOther r).2 (by rw [harm0]; exact arm_nonneg _ _ _)
    linarith
  have hM0 : matchingPotential p.ψ st y = matchingCost p.ψ st y₁ r yOther := by
    rw [matchingPotential_eq]; exact min_eq_left hopt0
  have hM1 : matchingPotential p.ψ st' y ≤ matchingCost p.ψ st' y₁ r yOther := by
    rw [matchingPotential_eq]; exact min_le_left _ _
  have hdx1 : dist st'.x₁ y₁ - dist st.x₁ y₁ ≤ p.speed.a * t := by
    have htri := dist_triangle st'.x₁ st.x₁ y₁
    rw [dist_comm st'.x₁ st.x₁] at htri
    linarith
  have hpair2 : pairCost p.ψ st'.x₂ st'.x₃ st'.ℓ₂ r - pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ r =
      -(1 - p.ψ) * t := by
    rw [pairCost_eq, pairCost_eq, harm1, harm0, phaseIITraj2_ℓ₂,
      max_eq_left (by linarith [hv.ℓ₂_nonneg]), hd2r']
    ring
  have harm3_inc : arm st.x₃ st'.x₂ yOther - arm st.x₃ st.x₂ yOther ≤ t := by
    rw [arm_eq, arm_eq]
    have htri := dist_triangle st.x₂ st'.x₂ yOther
    have hd23'' : dist st'.x₂ st.x₃ = dist st.x₂ st.x₃ + t := by
      simpa [st', phaseIITraj2_x₃] using hd23'
    rw [dist_comm st.x₃ st'.x₂, dist_comm st.x₃ st.x₂]
    linarith
  have hpair3 : pairCost p.ψ st'.x₃ st'.x₂ st'.ℓ₃ yOther -
      pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ yOther ≤ p.ψ * t := by
    rw [pairCost_eq, pairCost_eq, phaseIITraj2_x₃, phaseIITraj2_ℓ₃]
    have hmax : max 0 (arm st.x₃ st'.x₂ yOther - st.ℓ₃) -
        max 0 (arm st.x₃ st.x₂ yOther - st.ℓ₃) ≤ t := by
      apply sub_le_iff_le_add.2
      exact max_le (by linarith [le_max_left 0 (arm st.x₃ st.x₂ yOther - st.ℓ₃)])
        (by linarith [le_max_right 0 (arm st.x₃ st.x₂ yOther - st.ℓ₃)])
    have hψ := le_of_lt p.hψ_pos
    nlinarith
  have hSig : sigmaPotential st' ≤ sigmaPotential st := by
    rw [sigmaPotential_eq, sigmaPotential_eq, phaseIITraj2_ℓ₂, phaseIITraj2_ℓ₃, hd23']
    exact max_le_max_left 0 (by linarith)
  have hMdiff : matchingPotential p.ψ st' y - matchingPotential p.ψ st y ≤
      (p.speed.a - (1 - 2 * p.ψ)) * t := by
    rw [hM0]
    simp only [matchingCost_eq] at hM1 ⊢
    linarith
  rw [potential_eq, potential_eq]
  have hα := le_of_lt p.α_pos
  have hβ := le_of_lt p.β_pos
  nlinarith [p.h_ineq4]

/-- Symmetric Phase II bound when `x₃ = e` is the single unobstructed passive taxi. -/
private theorem phaseIITraj3_passive_offline_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : AnalysisParams) {st : TrackerState E} {r y₁ yOther : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r st.x₃)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ phaseIIDur3 p.speed st r) :
    let y : TaxiTriple E := ⟨y₁, yOther, r⟩
    let st' := phaseIITraj3 p.speed st r t
    (p.speed.a + 1) * t + potential p st' y - potential p st y ≤ 0 := by
  dsimp only
  set y : TaxiTriple E := ⟨y₁, yOther, r⟩
  set st' := phaseIITraj3 p.speed st r t
  obtain ⟨_, he', _, hd3r', hd23', hx1d, hx3d⟩ := phaseIITraj3_valid p.speed hv he ht0 ht
  have harm0 : arm st.x₃ st.x₂ r = 0 := by
    have h := ((isTripodCenter_iff_arm _ _ _ _).1 he).2.1
    rw [dist_self] at h
    exact h.symm
  have harm1 : arm st'.x₃ st'.x₂ r = 0 := by
    have h := ((isTripodCenter_iff_arm _ _ _ _).1 he').2.1
    rw [dist_self] at h
    exact h.symm
  have hopt0 : matchingCost p.ψ st y₁ yOther r ≤ matchingCost p.ψ st y₁ r yOther := by
    rw [matchingCost_eq, matchingCost_eq]
    have hle := (branchingPointOrder_iff_arm p.hψ_pos p.hψ_lt st.x₂ st.x₃
      st.ℓ₂ st.ℓ₃ r yOther).2 (by
        have h1 : arm st.x₂ st.x₃ r = dist st.x₂ st.x₃ := by
          linarith [arm_add_arm_eq_dist st.x₂ st.x₃ r, harm0]
        rw [h1]; exact arm_le_dist_left _ _ _)
    linarith
  have hM0 : matchingPotential p.ψ st y = matchingCost p.ψ st y₁ yOther r := by
    rw [matchingPotential_eq]; exact min_eq_left hopt0
  have hM1 : matchingPotential p.ψ st' y ≤ matchingCost p.ψ st' y₁ yOther r := by
    rw [matchingPotential_eq]; exact min_le_left _ _
  have hdx1 : dist st'.x₁ y₁ - dist st.x₁ y₁ ≤ p.speed.a * t := by
    have htri := dist_triangle st'.x₁ st.x₁ y₁
    rw [dist_comm st'.x₁ st.x₁] at htri
    linarith
  have hpair3 : pairCost p.ψ st'.x₃ st'.x₂ st'.ℓ₃ r - pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ r =
      -(1 - p.ψ) * t := by
    rw [pairCost_eq, pairCost_eq, harm1, harm0, phaseIITraj3_ℓ₃,
      max_eq_left (by linarith [hv.ℓ₃_nonneg]), hd3r']
    ring
  have harm2_inc : arm st.x₂ st'.x₃ yOther - arm st.x₂ st.x₃ yOther ≤ t := by
    rw [arm_eq, arm_eq]
    have htri := dist_triangle st.x₃ st'.x₃ yOther
    have hd23'' : dist st.x₂ st'.x₃ = dist st.x₂ st.x₃ + t := by
      simpa [st', phaseIITraj3_x₂] using hd23'
    linarith
  have hpair2 : pairCost p.ψ st'.x₂ st'.x₃ st'.ℓ₂ yOther -
      pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ yOther ≤ p.ψ * t := by
    rw [pairCost_eq, pairCost_eq, phaseIITraj3_x₂, phaseIITraj3_ℓ₂]
    have hmax : max 0 (arm st.x₂ st'.x₃ yOther - st.ℓ₂) -
        max 0 (arm st.x₂ st.x₃ yOther - st.ℓ₂) ≤ t := by
      apply sub_le_iff_le_add.2
      exact max_le (by linarith [le_max_left 0 (arm st.x₂ st.x₃ yOther - st.ℓ₂)])
        (by linarith [le_max_right 0 (arm st.x₂ st.x₃ yOther - st.ℓ₂)])
    have hψ := le_of_lt p.hψ_pos
    nlinarith
  have hSig : sigmaPotential st' ≤ sigmaPotential st := by
    rw [sigmaPotential_eq, sigmaPotential_eq, phaseIITraj3_ℓ₂, phaseIITraj3_ℓ₃, hd23']
    exact max_le_max_left 0 (by linarith)
  have hMdiff : matchingPotential p.ψ st' y - matchingPotential p.ψ st y ≤
      (p.speed.a - (1 - 2 * p.ψ)) * t := by
    rw [hM0]
    simp only [matchingCost_eq] at hM1 ⊢
    linarith
  rw [potential_eq, potential_eq]
  have hα := le_of_lt p.α_pos
  have hβ := le_of_lt p.β_pos
  nlinarith [p.h_ineq4]

/-- **Claim `claim:onlineMovement`** (`main.tex:345-350`): if the offline algorithm moves a
passive taxi (so a passive offline taxi is located at `r`), then during the online movement
phase `COST_t + ΔΦ_t^on ≤ 0`. -/
theorem claim_onlineMovement {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : AnalysisParams) {st : TrackerState E} {r e : E} {y : TaxiTriple E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hy : y.x₂ = r ∨ y.x₃ = r) :
    let res := movePhaseWith p.speed st r e
    res.2.2 + potential p res.1 y - potential p st y ≤ 0 := by
  dsimp only
  set st₁ := phaseIStep p.speed st r e
  set st₂ := phaseIStep p.speed st₁ r e
  set st₃ := phaseIStep p.speed st₂ r e
  have hv₁ := phaseIStep_valid p.speed hv he
  have he₁ := phaseIStep_isTripodCenter p.speed he
  have hv₂ := phaseIStep_valid p.speed hv₁ he₁
  have he₂ := phaseIStep_isTripodCenter p.speed he₁
  have hv₃ := phaseIStep_valid p.speed hv₂ he₂
  have he₃ := phaseIStep_isTripodCenter p.speed he₂
  have h1 := phaseIStep_passive_offline_le p hv he hy
  have h2 := phaseIStep_passive_offline_le p hv₁ he₁ hy
  have h3 := phaseIStep_passive_offline_le p hv₂ he₂ hy
  have hstop₃ := phaseIStep_three_stop p.speed hv he
  dsimp only at hstop₃
  have h4 : (phaseIIStep p.speed st₃ r e).2.2 +
      potential p (phaseIIStep p.speed st₃ r e).1 y - potential p st₃ y ≤ 0 := by
    by_cases h1r : dist st₃.x₁ r = 0
    · rw [phaseIIStep_of_x₁ p.speed st₃ r e h1r]; simp
    · by_cases h2e : dist st₃.x₂ e = 0
      · rw [phaseIIStep_of_x₂ p.speed st₃ r e h1r h2e]
        have hx2e : st₃.x₂ = e := dist_eq_zero.1 h2e
        have he₃' : IsTripodCenter st₃.x₂ st₃.x₃ r st₃.x₂ := hx2e ▸ he₃
        rcases y with ⟨y₁, y₂, y₃⟩
        dsimp only at hy
        rcases hy with rfl | rfl
        · exact phaseIITraj2_passive_offline_le p hv₃ he₃' (phaseIIDur2_nonneg p.speed st₃ y₂)
            le_rfl
        · have hsym : ∀ s : TrackerState E,
              potential p s ⟨y₁, y₂, y₃⟩ = potential p s ⟨y₁, y₃, y₂⟩ := fun s ↦ by
            rw [potential_eq, potential_eq, matchingPotential_symm_passive]
          rw [hsym, hsym]
          exact phaseIITraj2_passive_offline_le p hv₃ he₃' (phaseIIDur2_nonneg p.speed st₃ y₃)
            le_rfl
      · rw [phaseIIStep_of_x₃ p.speed st₃ r e h1r h2e]
        have h3e : dist st₃.x₃ e = 0 := by
          rcases hstop₃ with h | h | h
          · exact (h1r h).elim
          · exact (h2e h).elim
          · exact h
        have hx3e : st₃.x₃ = e := dist_eq_zero.1 h3e
        have he₃' : IsTripodCenter st₃.x₂ st₃.x₃ r st₃.x₃ := hx3e ▸ he₃
        rcases y with ⟨y₁, y₂, y₃⟩
        dsimp only at hy
        rcases hy with rfl | rfl
        · have hsym : ∀ s : TrackerState E,
              potential p s ⟨y₁, y₂, y₃⟩ = potential p s ⟨y₁, y₃, y₂⟩ := fun s ↦ by
            rw [potential_eq, potential_eq, matchingPotential_symm_passive]
          rw [hsym, hsym]
          exact phaseIITraj3_passive_offline_le p hv₃ he₃' (phaseIIDur3_nonneg p.speed st₃ y₂)
            le_rfl
        · exact phaseIITraj3_passive_offline_le p hv₃ he₃' (phaseIIDur3_nonneg p.speed st₃ y₃)
            le_rfl
  rw [movePhaseWith_eq]
  dsimp only
  linarith

/-! ### Active-Offline-Moved Upper Bound and Movement Condition `(5)` (`main.tex:328-341`) -/

private theorem phaseIStep_general_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : AnalysisParams) {st : TrackerState E} {r e : E} (y : TaxiTriple E)
    (he : IsTripodCenter st.x₂ st.x₃ r e) :
    let τ := phaseIDur p.speed st r e
    phaseIStepCost p.speed st r e +
      potential p (phaseIStep p.speed st r e) y - potential p st y ≤
      ((p.speed.a + 2 * (1 + p.speed.b)) +
        p.α * (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) + 2 * p.β) * τ := by
  dsimp only
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · have hdur : phaseIDur p.speed st r e = 0 := phaseIDur_eq_zero_of p.speed st r e hstop
    rw [phaseIStepCost_eq, phaseIStep_eq, hdur, mul_zero, mul_zero, phaseITraj_zero,
      zero_add, sub_self]
  · push Not at hstop
    rcases hstop with ⟨_, hd2_ne, hd3_ne⟩
    have hd2 : 0 < dist st.x₂ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd2_ne)
    have hd3 : 0 < dist st.x₃ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd3_ne)
    set τ := phaseIDur p.speed st r e
    set st' := phaseIStep p.speed st r e
    have hτ0 : 0 ≤ τ := phaseIDur_nonneg p.speed st r e
    obtain ⟨hd1, hd2', hd3', hshort⟩ := phaseITraj_step_dists p.speed he le_rfl hτ0 le_rfl
    rw [phaseITraj_zero, ← phaseIStep_eq] at hd1 hd2' hd3' hshort
    rw [sub_zero] at hd1 hd2' hd3'
    have hc2_le : passiveSpeed p.speed (dist st.x₂ e) st.ℓ₂ ≤ 1 + p.speed.b :=
      passiveSpeed_le _ _ _
    have hc3_le : passiveSpeed p.speed (dist st.x₃ e) st.ℓ₃ ≤ 1 + p.speed.b :=
      passiveSpeed_le _ _ _
    have hcost : phaseIStepCost p.speed st r e ≤ (p.speed.a + 2 * (1 + p.speed.b)) * τ := by
      rw [phaseIStepCost_eq]; nlinarith
    have hSig : sigmaPotential st' - sigmaPotential st ≤ 2 * τ := by
      have h := phaseITraj_sigma_sub_le p.speed he hd2 hd3 le_rfl hτ0 le_rfl
      simpa [st', phaseIStep_eq, phaseITraj_zero] using h
    have hrate_ge : ∀ d ℓ : ℝ, -(2 + p.speed.b) ≤ intervalRate p.speed d ℓ := by
      intro d ℓ
      rcases lt_trichotomy ℓ d with h | h | h
      · rw [intervalRate_of_lt p.speed h]; linarith [p.speed.hb_pos]
      · rw [intervalRate_of_eq p.speed h]; linarith [p.speed.hb_pos]
      · rw [intervalRate_of_gt p.speed h]
    have hpair2_inc : ∀ z : E,
        pairCost p.ψ st'.x₂ st'.x₃ st'.ℓ₂ z - pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ z ≤
          (1 + p.speed.b + p.ψ) * τ := by
      intro z
      have hdz : dist st'.x₂ z - dist st.x₂ z ≤ (1 + p.speed.b) * τ := by
        have htri := dist_triangle st'.x₂ st.x₂ z
        rw [dist_comm st'.x₂ st.x₂] at htri
        nlinarith
      have harm : arm st'.x₂ st'.x₃ z ≤ arm st.x₂ st.x₃ z :=
        arm_nonincreasing_toward_each_other hshort
      have hℓ : st.ℓ₂ - st'.ℓ₂ ≤ (2 + p.speed.b) * τ := by
        rw [show st'.ℓ₂ = st.ℓ₂ + intervalRate p.speed (dist st.x₂ e) st.ℓ₂ * τ by
          rw [show st' = phaseITraj p.speed st r e τ from phaseIStep_eq _ _ _ _, phaseITraj_ℓ₂]]
        nlinarith [hrate_ge (dist st.x₂ e) st.ℓ₂]
      have hmax : max 0 (arm st'.x₂ st'.x₃ z - st'.ℓ₂) -
          max 0 (arm st.x₂ st.x₃ z - st.ℓ₂) ≤ (2 + p.speed.b) * τ := by
        apply sub_le_iff_le_add.2
        exact max_le (by nlinarith [p.speed.hb_pos, le_max_left 0 (arm st.x₂ st.x₃ z - st.ℓ₂)])
          (by linarith [le_max_right 0 (arm st.x₂ st.x₃ z - st.ℓ₂)])
      rw [pairCost_eq, pairCost_eq]
      nlinarith [p.hψ_pos, p.hψ_lt]
    have hpair3_inc : ∀ z : E,
        pairCost p.ψ st'.x₃ st'.x₂ st'.ℓ₃ z - pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ z ≤
          (1 + p.speed.b + p.ψ) * τ := by
      intro z
      have hdz : dist st'.x₃ z - dist st.x₃ z ≤ (1 + p.speed.b) * τ := by
        have htri := dist_triangle st'.x₃ st.x₃ z
        rw [dist_comm st'.x₃ st.x₃] at htri
        nlinarith
      have hshort' : dist st'.x₃ st'.x₂ =
          dist st.x₃ st.x₂ - dist st.x₃ st'.x₃ - dist st.x₂ st'.x₂ := by
        rw [dist_comm st'.x₃ st'.x₂, dist_comm st.x₃ st.x₂]; linarith
      have harm : arm st'.x₃ st'.x₂ z ≤ arm st.x₃ st.x₂ z :=
        arm_nonincreasing_toward_each_other hshort'
      have hℓ : st.ℓ₃ - st'.ℓ₃ ≤ (2 + p.speed.b) * τ := by
        rw [show st'.ℓ₃ = st.ℓ₃ + intervalRate p.speed (dist st.x₃ e) st.ℓ₃ * τ by
          rw [show st' = phaseITraj p.speed st r e τ from phaseIStep_eq _ _ _ _, phaseITraj_ℓ₃]]
        nlinarith [hrate_ge (dist st.x₃ e) st.ℓ₃]
      have hmax : max 0 (arm st'.x₃ st'.x₂ z - st'.ℓ₃) -
          max 0 (arm st.x₃ st.x₂ z - st.ℓ₃) ≤ (2 + p.speed.b) * τ := by
        apply sub_le_iff_le_add.2
        exact max_le (by nlinarith [p.speed.hb_pos, le_max_left 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
          (by linarith [le_max_right 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
      rw [pairCost_eq, pairCost_eq]
      nlinarith [p.hψ_pos, p.hψ_lt]
    have hdx1 : dist st'.x₁ y.x₁ - dist st.x₁ y.x₁ ≤ p.speed.a * τ := by
      have htri := dist_triangle st'.x₁ st.x₁ y.x₁
      rw [dist_comm st'.x₁ st.x₁] at htri
      linarith
    have hM : matchingPotential p.ψ st' y - matchingPotential p.ψ st y ≤
        (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) * τ := by
      rw [matchingPotential_eq, matchingPotential_eq]
      rcases min_cases (matchingCost p.ψ st y.x₁ y.x₂ y.x₃) (matchingCost p.ψ st y.x₁ y.x₃ y.x₂)
        with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]
        have hle := min_le_left (matchingCost p.ψ st' y.x₁ y.x₂ y.x₃)
          (matchingCost p.ψ st' y.x₁ y.x₃ y.x₂)
        simp only [matchingCost_eq] at hle ⊢
        linarith [hpair2_inc y.x₂, hpair3_inc y.x₃]
      · rw [hm]
        have hle := min_le_right (matchingCost p.ψ st' y.x₁ y.x₂ y.x₃)
          (matchingCost p.ψ st' y.x₁ y.x₃ y.x₂)
        simp only [matchingCost_eq] at hle ⊢
        linarith [hpair2_inc y.x₃, hpair3_inc y.x₂]
    rw [potential_eq, potential_eq]
    have hα := le_of_lt p.α_pos
    have hβ := le_of_lt p.β_pos
    nlinarith

private theorem phaseIIStep_general_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : AnalysisParams) {st : TrackerState E} {r e : E} (y : TaxiTriple E)
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e)
    (hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0) :
    let res := phaseIIStep p.speed st r e
    res.2.2 + potential p res.1 y - potential p st y ≤
      ((p.speed.a + 2 * (1 + p.speed.b)) +
        p.α * (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) + 2 * p.β) * res.2.1 := by
  dsimp only
  have hα := le_of_lt p.α_pos
  have hβ := le_of_lt p.β_pos
  by_cases h1r : dist st.x₁ r = 0
  · rw [phaseIIStep_of_x₁ p.speed st r e h1r]; simp
  · by_cases h2e : dist st.x₂ e = 0
    · rw [phaseIIStep_of_x₂ p.speed st r e h1r h2e]
      set τ := phaseIIDur2 p.speed st r
      set st' := phaseIITraj2 p.speed st r τ
      have hτ0 : 0 ≤ τ := phaseIIDur2_nonneg p.speed st r
      have hx2e : st.x₂ = e := dist_eq_zero.1 h2e
      have he' : IsTripodCenter st.x₂ st.x₃ r st.x₂ := hx2e ▸ he
      obtain ⟨_, _, _, _, hd23', hx1d, hx2d⟩ := phaseIITraj2_valid p.speed hv he' hτ0 le_rfl
      have hd23'' : dist st'.x₂ st.x₃ = dist st.x₂ st.x₃ + τ := by
        simpa [st', phaseIITraj2_x₃] using hd23'
      have hpair2_inc : ∀ z : E,
          pairCost p.ψ st'.x₂ st'.x₃ st'.ℓ₂ z - pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ z ≤ τ := by
        intro z
        have hdz : dist st'.x₂ z - dist st.x₂ z ≤ τ := by
          have htri := dist_triangle st'.x₂ st.x₂ z
          rw [dist_comm st'.x₂ st.x₂] at htri; linarith
        have harm : arm st'.x₂ st'.x₃ z - arm st.x₂ st.x₃ z ≤ τ := by
          rw [arm_eq, arm_eq, phaseIITraj2_x₃]; linarith
        have hmax : max 0 (arm st'.x₂ st'.x₃ z - st.ℓ₂) -
            max 0 (arm st.x₂ st.x₃ z - st.ℓ₂) ≤ τ := by
          apply sub_le_iff_le_add.2
          exact max_le (by linarith [le_max_left 0 (arm st.x₂ st.x₃ z - st.ℓ₂)])
            (by linarith [le_max_right 0 (arm st.x₂ st.x₃ z - st.ℓ₂)])
        rw [pairCost_eq, pairCost_eq, phaseIITraj2_ℓ₂]
        nlinarith [p.hψ_pos, p.hψ_lt]
      have hpair3_inc : ∀ z : E,
          pairCost p.ψ st'.x₃ st'.x₂ st'.ℓ₃ z - pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ z ≤ p.ψ * τ := by
        intro z
        have harm : arm st.x₃ st'.x₂ z - arm st.x₃ st.x₂ z ≤ τ := by
          rw [arm_eq, arm_eq]
          have htri := dist_triangle st.x₂ st'.x₂ z
          rw [dist_comm st.x₃ st'.x₂, dist_comm st.x₃ st.x₂]; linarith
        have hmax : max 0 (arm st.x₃ st'.x₂ z - st.ℓ₃) -
            max 0 (arm st.x₃ st.x₂ z - st.ℓ₃) ≤ τ := by
          apply sub_le_iff_le_add.2
          exact max_le (by linarith [le_max_left 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
            (by linarith [le_max_right 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
        rw [pairCost_eq, pairCost_eq, phaseIITraj2_x₃, phaseIITraj2_ℓ₃]
        nlinarith [p.hψ_pos]
      have hdx1 : dist st'.x₁ y.x₁ - dist st.x₁ y.x₁ ≤ p.speed.a * τ := by
        have htri := dist_triangle st'.x₁ st.x₁ y.x₁
        rw [dist_comm st'.x₁ st.x₁] at htri; linarith
      have hM : matchingPotential p.ψ st' y - matchingPotential p.ψ st y ≤
          (p.speed.a + 1 + p.ψ) * τ := by
        rw [matchingPotential_eq, matchingPotential_eq]
        rcases min_cases (matchingCost p.ψ st y.x₁ y.x₂ y.x₃) (matchingCost p.ψ st y.x₁ y.x₃ y.x₂)
          with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]
          have hle := min_le_left (matchingCost p.ψ st' y.x₁ y.x₂ y.x₃)
            (matchingCost p.ψ st' y.x₁ y.x₃ y.x₂)
          simp only [matchingCost_eq] at hle ⊢
          linarith [hpair2_inc y.x₂, hpair3_inc y.x₃]
        · rw [hm]
          have hle := min_le_right (matchingCost p.ψ st' y.x₁ y.x₂ y.x₃)
            (matchingCost p.ψ st' y.x₁ y.x₃ y.x₂)
          simp only [matchingCost_eq] at hle ⊢
          linarith [hpair2_inc y.x₃, hpair3_inc y.x₂]
      have hSig : sigmaPotential st' ≤ sigmaPotential st := by
        rw [sigmaPotential_eq, sigmaPotential_eq, phaseIITraj2_ℓ₂, phaseIITraj2_ℓ₃, hd23']
        exact max_le_max_left 0 (by linarith)
      dsimp only
      rw [potential_eq, potential_eq]
      have h1 : (p.speed.a + 1) * τ ≤ (p.speed.a + 2 * (1 + p.speed.b)) * τ := by
        nlinarith [p.speed.hb_pos]
      have h2 : p.α * (matchingPotential p.ψ st' y - matchingPotential p.ψ st y) ≤
          p.α * ((p.speed.a + 2 * (1 + p.speed.b + p.ψ)) * τ) := by
        apply mul_le_mul_of_nonneg_left _ hα
        nlinarith [p.speed.hb_pos, p.hψ_pos]
      have h3 : p.β * (sigmaPotential st' - sigmaPotential st) ≤ 2 * p.β * τ := by nlinarith
      linarith
    · rw [phaseIIStep_of_x₃ p.speed st r e h1r h2e]
      set τ := phaseIIDur3 p.speed st r
      set st' := phaseIITraj3 p.speed st r τ
      have hτ0 : 0 ≤ τ := phaseIIDur3_nonneg p.speed st r
      have h3e : dist st.x₃ e = 0 := by
        rcases hstop with h | h | h
        · exact (h1r h).elim
        · exact (h2e h).elim
        · exact h
      have hx3e : st.x₃ = e := dist_eq_zero.1 h3e
      have he' : IsTripodCenter st.x₂ st.x₃ r st.x₃ := hx3e ▸ he
      obtain ⟨_, _, _, _, hd23', hx1d, hx3d⟩ := phaseIITraj3_valid p.speed hv he' hτ0 le_rfl
      have hd23'' : dist st.x₂ st'.x₃ = dist st.x₂ st.x₃ + τ := by
        simpa [st', phaseIITraj3_x₂] using hd23'
      have hpair3_inc : ∀ z : E,
          pairCost p.ψ st'.x₃ st'.x₂ st'.ℓ₃ z - pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ z ≤ τ := by
        intro z
        have hdz : dist st'.x₃ z - dist st.x₃ z ≤ τ := by
          have htri := dist_triangle st'.x₃ st.x₃ z
          rw [dist_comm st'.x₃ st.x₃] at htri; linarith
        have harm : arm st'.x₃ st'.x₂ z - arm st.x₃ st.x₂ z ≤ τ := by
          rw [arm_eq, arm_eq, phaseIITraj3_x₂, dist_comm st'.x₃ st.x₂, dist_comm st.x₃ st.x₂]
          linarith
        have hmax : max 0 (arm st'.x₃ st'.x₂ z - st.ℓ₃) -
            max 0 (arm st.x₃ st.x₂ z - st.ℓ₃) ≤ τ := by
          apply sub_le_iff_le_add.2
          exact max_le (by linarith [le_max_left 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
            (by linarith [le_max_right 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
        rw [pairCost_eq, pairCost_eq, phaseIITraj3_ℓ₃]
        nlinarith [p.hψ_pos, p.hψ_lt]
      have hpair2_inc : ∀ z : E,
          pairCost p.ψ st'.x₂ st'.x₃ st'.ℓ₂ z - pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ z ≤ p.ψ * τ := by
        intro z
        have harm : arm st.x₂ st'.x₃ z - arm st.x₂ st.x₃ z ≤ τ := by
          rw [arm_eq, arm_eq]
          have htri := dist_triangle st.x₃ st'.x₃ z
          linarith
        have hmax : max 0 (arm st.x₂ st'.x₃ z - st.ℓ₂) -
            max 0 (arm st.x₂ st.x₃ z - st.ℓ₂) ≤ τ := by
          apply sub_le_iff_le_add.2
          exact max_le (by linarith [le_max_left 0 (arm st.x₂ st.x₃ z - st.ℓ₂)])
            (by linarith [le_max_right 0 (arm st.x₂ st.x₃ z - st.ℓ₂)])
        rw [pairCost_eq, pairCost_eq, phaseIITraj3_x₂, phaseIITraj3_ℓ₂]
        nlinarith [p.hψ_pos]
      have hdx1 : dist st'.x₁ y.x₁ - dist st.x₁ y.x₁ ≤ p.speed.a * τ := by
        have htri := dist_triangle st'.x₁ st.x₁ y.x₁
        rw [dist_comm st'.x₁ st.x₁] at htri; linarith
      have hM : matchingPotential p.ψ st' y - matchingPotential p.ψ st y ≤
          (p.speed.a + 1 + p.ψ) * τ := by
        rw [matchingPotential_eq, matchingPotential_eq]
        rcases min_cases (matchingCost p.ψ st y.x₁ y.x₂ y.x₃) (matchingCost p.ψ st y.x₁ y.x₃ y.x₂)
          with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]
          have hle := min_le_left (matchingCost p.ψ st' y.x₁ y.x₂ y.x₃)
            (matchingCost p.ψ st' y.x₁ y.x₃ y.x₂)
          simp only [matchingCost_eq] at hle ⊢
          linarith [hpair2_inc y.x₂, hpair3_inc y.x₃]
        · rw [hm]
          have hle := min_le_right (matchingCost p.ψ st' y.x₁ y.x₂ y.x₃)
            (matchingCost p.ψ st' y.x₁ y.x₃ y.x₂)
          simp only [matchingCost_eq] at hle ⊢
          linarith [hpair2_inc y.x₃, hpair3_inc y.x₂]
      have hSig : sigmaPotential st' ≤ sigmaPotential st := by
        rw [sigmaPotential_eq, sigmaPotential_eq, phaseIITraj3_ℓ₂, phaseIITraj3_ℓ₃, hd23']
        exact max_le_max_left 0 (by linarith)
      dsimp only
      rw [potential_eq, potential_eq]
      have h1 : (p.speed.a + 1) * τ ≤ (p.speed.a + 2 * (1 + p.speed.b)) * τ := by
        nlinarith [p.speed.hb_pos]
      have h2 : p.α * (matchingPotential p.ψ st' y - matchingPotential p.ψ st y) ≤
          p.α * ((p.speed.a + 2 * (1 + p.speed.b + p.ψ)) * τ) := by
        apply mul_le_mul_of_nonneg_left _ hα
        nlinarith [p.speed.hb_pos, p.hψ_pos]
      have h3 : p.β * (sigmaPotential st' - sigmaPotential st) ≤ 2 * p.β * τ := by nlinarith
      linarith

/-- Combined movement-phase inequality `(5)` (`main.tex:328-341`): for any lazy offline move
`i : TaxiIdx` (assuming `st.x₁ = y.x₁`), `COST_t + ΔΦ_t^off + ΔΦ_t^on ≤ (κ - α ψ) * OPT_t`. -/
theorem movementCondition_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : AnalysisParams) {st : TrackerState E} {r e : E} {y : TaxiTriple E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e) (hact : st.x₁ = y.x₁)
    (i : TaxiIdx) :
    let yOff := y.moveOne i r
    let res := movePhaseWith p.speed st r e
    res.2.2 + potential p res.1 yOff - potential p st y ≤
      (p.kappa - p.α * p.ψ) * dist (y.get i) r := by
  dsimp only
  set yOff := y.moveOne i r
  set res := movePhaseWith p.speed st r e
  have hoff := offlineMovement_moveOne_le p st y i r
  cases i
  · -- Active offline taxi moves (`main.tex:341`)
    set st₁ := phaseIStep p.speed st r e
    set st₂ := phaseIStep p.speed st₁ r e
    set st₃ := phaseIStep p.speed st₂ r e
    have hv₁ := phaseIStep_valid p.speed hv he
    have he₁ := phaseIStep_isTripodCenter p.speed he
    have hv₂ := phaseIStep_valid p.speed hv₁ he₁
    have he₂ := phaseIStep_isTripodCenter p.speed he₁
    have hv₃ := phaseIStep_valid p.speed hv₂ he₂
    have he₃ := phaseIStep_isTripodCenter p.speed he₂
    have hstop₃ := phaseIStep_three_stop p.speed hv he
    dsimp only at hstop₃
    have h1 := phaseIStep_general_le p yOff he
    have h2 := phaseIStep_general_le p yOff he₁
    have h3 := phaseIStep_general_le p yOff he₂
    have h4 := phaseIIStep_general_le p yOff hv₃ he₃ hstop₃
    set K := (p.speed.a + 2 * (1 + p.speed.b)) +
      p.α * (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) + 2 * p.β
    have hK_nn : 0 ≤ K := by
      have hα := p.α_pos; have hβ := p.β_pos; have ha := p.speed.ha_pos
      have hb := p.speed.hb_pos; have hψ := p.hψ_pos
      positivity
    have hon : res.2.2 + potential p res.1 yOff - potential p st yOff ≤ K * res.2.1 := by
      have heq := movePhaseWith_eq p.speed st r e
      change res.2.2 + potential p res.1 yOff - potential p st yOff ≤ K * res.2.1
      rw [show res = movePhaseWith p.speed st r e from rfl, heq]
      dsimp only
      linarith
    have hspec := movePhaseWith_spec p.speed hv he
    have hT_le : res.2.1 ≤ dist (y.get .active) r / p.speed.a := by
      rw [TaxiTriple.get_active, ← hact, le_div_iff₀ p.speed.ha_pos]
      have hd_nn : 0 ≤ dist res.1.x₁ r := dist_nonneg
      linarith [hspec.2.2.2.1]
    have hKT : K * res.2.1 ≤ (K / p.speed.a) * dist (y.get .active) r := by
      calc K * res.2.1 ≤ K * (dist (y.get .active) r / p.speed.a) :=
            mul_le_mul_of_nonneg_left hT_le hK_nn
        _ = (K / p.speed.a) * dist (y.get .active) r := by ring
    rw [AnalysisParams.kappa_eq]
    linarith
  · -- Passive offline taxi `y₂` moves (`Claim claim:onlineMovement`)
    have hy_r : yOff.x₂ = r ∨ yOff.x₃ = r := Or.inl (by simp [yOff])
    have hon := claim_onlineMovement p hv he hy_r
    have hextra : 0 ≤ (p.kappa - p.α * p.ψ - p.α) * dist (y.get .passive2) r := by
      apply mul_nonneg _ dist_nonneg
      rw [AnalysisParams.kappa_eq]
      have hα := p.α_pos; have hβ := p.β_pos; have ha := p.speed.ha_pos
      have hb := p.speed.hb_pos; have hψ := p.hψ_pos
      have hdiv : 0 ≤ ((p.speed.a + 2 * (1 + p.speed.b)) +
          p.α * (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) + 2 * p.β) / p.speed.a := by positivity
      linarith
    linarith
  · -- Passive offline taxi `y₃` moves (`Claim claim:onlineMovement`)
    have hy_r : yOff.x₂ = r ∨ yOff.x₃ = r := Or.inr (by simp [yOff])
    have hon := claim_onlineMovement p hv he hy_r
    have hextra : 0 ≤ (p.kappa - p.α * p.ψ - p.α) * dist (y.get .passive3) r := by
      apply mul_nonneg _ dist_nonneg
      rw [AnalysisParams.kappa_eq]
      have hα := p.α_pos; have hβ := p.β_pos; have ha := p.speed.ha_pos
      have hb := p.speed.hb_pos; have hψ := p.hψ_pos
      have hdiv : 0 ≤ ((p.speed.a + 2 * (1 + p.speed.b)) +
          p.α * (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) + 2 * p.β) / p.speed.a := by positivity
      linarith
    linarith

end Papers.arxiv_2510_25861
