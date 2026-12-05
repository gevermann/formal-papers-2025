module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
   Carletti, Dibakar Ghosh, "A Two-Dimensional Swarmalator Model with Higher-Order
   Interactions", arXiv:2504.16599, https://arxiv.org/abs/2504.16599, DOI:
   https://doi.org/10.1137/24m1707912. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16599.ContinuumOA

/-!
# Nonidentical Collective Branches and Bifurcation Thresholds for 2D Swarmalators

Ott–Antonsen fixed-point profiles, 3D Lorentzian self-consistency equations, rational higher-order
branch reductions, forward and backward transition boundaries, and errata / hypothesis-sharpness
counterexamples for the sync, thin phase wave, and thick phase wave states of nonidentical 2D
swarmalators (Section 4 and Appendix B of Anwar–Sar–Carletti–Ghosh, `arXiv:2504.16599`).

## Main declarations

- **Sync state**: `Papers.arxiv_2504_16599.syncOAAlphaX`..`syncOABetaY`, `norm_syncOA_eq_one`,
  `isOAFixedPoint_syncOA`, `continuityFourierResidual_syncOA_eq_zero`,
  `syncOA_unscaled_erratum_counterexample`, `syncOA_unlocked_wing_counterexample`,
  `integral_star_syncOAAlphaX_lorentzian3DMeasure`..
  `integral_star_syncOABetaY_standardLorentzian3DMeasure`, `IsNonidenticalSyncOrderParam`,
  `not_isNonidenticalSyncOrderParam_of_le_two`, `sync_branches_le_two_erratum_counterexample`,
  `syncBranchRadicandMinus`..`syncBackwardK1`, `syncBranch_two_coexist_iff`,
  `existsUnique_isNonidenticalSyncOrderParam_of_forward`,
  `isNonidenticalSyncOrderParam_k2_zero_iff`,
  `not_exists_two_isNonidenticalSyncOrderParam_of_le_crit`,
  `not_exists_isNonidenticalSyncOrderParam_of_lt_backward`.
- **Thin phase wave**: `Papers.arxiv_2504_16599.thinWaveOAAlphaX`, `thinWaveOAAlphaY`,
  `oaVelAlphaX_thinWaveOA_eq_zero`, `oaVelAlphaY_thinWaveOA_eq_zero`,
  `integral_star_thinWaveOAAlphaX_standardLorentzian3DMeasure`,
  `integral_star_thinWaveOAAlphaX_repulsive`,
  `thinWaveOA_repulsive_integral_erratum_counterexample`, `IsNonidenticalThinWaveOrderParam`,
  `not_isNonidenticalThinWaveOrderParam_of_le_four`,
  `thinWave_branches_le_four_erratum_counterexample`, `thinWaveOADiscriminant`..
  `thinWaveBackwardK1`, `thinWave_forward_poly_eq_zero_iff`, `thinWaveBranch_two_coexist_iff`,
  `existsUnique_isNonidenticalThinWaveOrderParam_of_forward`,
  `isNonidenticalThinWaveOrderParam_k2_zero_iff`,
  `not_exists_two_isNonidenticalThinWaveOrderParam_of_le_crit`,
  `not_exists_isNonidenticalThinWaveOrderParam_of_lt_backward`.
- **Thick phase wave**: `Papers.arxiv_2504_16599.thickWaveOAAlphaX`,
  `oaVelAlphaX_thickWaveOA_eq_zero`, `integral_star_thickWaveOAAlphaX_standardLorentzian3DMeasure`,
  `IsNonidenticalThickWaveOrderParam`, `thickWaveBranchRadicandMinus`..`thickWaveBackwardK1`,
  `thickWaveBranch_two_coexist_iff`, `existsUnique_isNonidenticalThickWaveOrderParam_of_forward`,
  `isNonidenticalThickWaveOrderParam_k2_zero_iff`,
  `isNonidenticalThickWaveOrderParam_at_forward_of_crit_lt`,
  `not_exists_two_isNonidenticalThickWaveOrderParam_of_le_crit`,
  `not_exists_isNonidenticalThickWaveOrderParam_of_lt_backward`.

## Source correspondence

- Section 4 Eqs. (14)–(16), Eq. (17), Eq. (18), and Appendix
  `\label{ni_states}`: `syncOAAlphaX`..`syncBackwardK1`, `thinWaveOAAlphaX`..`thinWaveBackwardK1`,
  `thickWaveOAAlphaX`..`thickWaveBackwardK1`, and their coexistence / uniqueness theorems.

## Formalization Notes

- Section 4 Eqs. (14)–(15) omit the factor $S$ in the denominators, and only locked swarmalators
  sit at OA fixed points (`syncOA_unscaled_erratum_counterexample`,
  `syncOA_unlocked_wing_counterexample`).
- Section 4 `\label{sync_branches}` and Eq. (17) omit $J > 2$ (sync) and $J > 4$ (thin wave)
  (`not_isNonidenticalSyncOrderParam_of_le_two`, `sync_branches_le_two_erratum_counterexample`,
  `not_isNonidenticalThinWaveOrderParam_of_le_four`,
  `thinWave_branches_le_four_erratum_counterexample`).
- For the thin phase wave 3D Lorentzian integral, $K_1 + K_2 S^2 < 0$ yields width
  $4/(J + 2 K_1 + 2 K_2 S^2)$ rather than $2/J + 2/(J + 2 K_1 + 2 K_2 S^2)$
  (`thinWaveOA_repulsive_integral_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics MeasureTheory ProbabilityTheory
open scoped NNReal

section Helpers

private lemma star_sub_self_eq_neg_two_I_im (z : ℂ) : star z - z = -2 * Complex.I * (z.im : ℂ) := by
  apply Complex.ext; · simp
  · simp; ring
private lemma star_ofReal_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
private lemma ottAntonsenRoot_ne_zero (z : ℝ) : Dynamics.ottAntonsenRoot z ≠ 0 := fun h0 ↦ by
  have hq := Dynamics.ottAntonsenRoot_quadratic z; rw [h0] at hq; norm_num at hq
private lemma lorentzianOrderMap_lt_one_of_pos {γ : ℝ} (hγ : 0 < γ) :
    Dynamics.lorentzianOrderMap γ < 1 :=
  (Dynamics.strictAnti_lorentzianOrderMap hγ).trans_eq Dynamics.lorentzianOrderMap_zero
private lemma abs_neg_one_div_pos {d : ℝ} (hd : 0 < d) : |-1 / d| = 1 / d := by
  rw [neg_div, abs_neg, abs_of_pos (div_pos one_pos hd)]

private lemma integral_ottAntonsen_lor3D_of_eq (Δu Δv Δw : ℝ≥0) {f : ℝ × ℝ × ℝ → ℝ}
    {a b d γ : ℝ} (hf : ∀ p : ℝ × ℝ × ℝ, f p = a * p.1 + b * p.2.1 + d * p.2.2)
    (hγ : |a| * (Δu : ℝ) + |b| * (Δv : ℝ) + |d| * (Δw : ℝ) = γ) :
    ∫ p, star (Dynamics.ottAntonsenRoot (f p)) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap γ : ℂ) := by
  simp_rw [hf]; rw [integral_star_ottAntonsenRoot_linear_lorentzian3DMeasure, hγ]

private abbrev SqRatSpec (P : ℝ → Prop) (α β p₀ c K₁ K₂ : ℝ) : Prop :=
  ∀ S, P S ↔ 0 < S ∧ 0 < (p₀ + c * K₁) + (c * K₂) * S ^ 2 ∧
    S ^ 2 = α - β / ((p₀ + c * K₁) + (c * K₂) * S ^ 2)

private lemma sqRational_backward_lt_forward {α β p₀ c critK2 K₂ forwK1 backK1 : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hcrit : β / α ^ 2 = c * critK2)
    (hforw : β / α = p₀ + c * forwK1)
    (hback : -α * (c * K₂) + 2 * Real.sqrt ((c * K₂) * β) = p₀ + c * backK1)
    (hK₂ : critK2 < K₂) : backK1 < forwK1 := by
  set q := c * K₂
  have hq : β / α ^ 2 < q := hcrit ▸ mul_lt_mul_of_pos_left hK₂ hc
  have hq_pos : 0 < q := lt_trans (div_pos hβ (sq_pos_of_pos hα)) hq
  have hroot_gt : β / α < Real.sqrt (q * β) := by
    rw [← Real.sqrt_sq (div_pos hβ hα).le]
    exact Real.sqrt_lt_sqrt (by positivity) (by
      calc (β / α) ^ 2 = β / α ^ 2 * β := by ring
        _ < q * β := mul_lt_mul_of_pos_right hq hβ)
  have hdiff : β / α - (-α * q + 2 * Real.sqrt (q * β)) =
      (α / β) * (Real.sqrt (q * β) - β / α) ^ 2 := by
    have hsq : Real.sqrt (q * β) ^ 2 = q * β := Real.sq_sqrt (by positivity)
    have hsq' : Real.sqrt (β * q) ^ 2 = β * q := Real.sq_sqrt (by positivity)
    field_simp [hα.ne', hβ.ne']; nlinarith
  have hpos : 0 < c * (forwK1 - backK1) := by
    linarith [mul_pos (div_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hroot_gt.ne'))]
  exact sub_pos.mp (pos_of_mul_pos_right hpos hc.le)

private lemma sqRational_backward_eq_forward_crit {α β p₀ c critK2 forwK1 backK1 : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hcrit : β / α ^ 2 = c * critK2)
    (hforw : β / α = p₀ + c * forwK1)
    (hback : -α * (c * critK2) + 2 * Real.sqrt ((c * critK2) * β) = p₀ + c * backK1) :
    backK1 = forwK1 := by
  have heq : -α * (β / α ^ 2) + 2 * Real.sqrt ((β / α ^ 2) * β) = β / α := by
    rw [show (β / α ^ 2) * β = (β / α) ^ 2 by ring, Real.sqrt_sq (div_pos hβ hα).le]
    field_simp [hα.ne']; ring
  rw [hcrit, hback, hforw] at heq; exact mul_left_cancel₀ hc.ne' (by linarith)

private lemma sqRational_two_coexist_iff {P : ℝ → Prop}
    {α β p₀ c critK2 K₁ K₂ forwK1 backK1 : ℝ} (sMin sPl : ℝ)
    (hP : SqRatSpec P α β p₀ c K₁ K₂) (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hcrit : β / α ^ 2 = c * critK2) (hforw : β / α = p₀ + c * forwK1)
    (hback : -α * (c * K₂) + 2 * Real.sqrt ((c * K₂) * β) = p₀ + c * backK1) (hK₂ : critK2 < K₂)
    (hMin : sMin = Real.sqrt (Dynamics.rationalSelfConsistentRootMinus α β (p₀ + c * K₁) (c * K₂)))
    (hPl : sPl = Real.sqrt (Dynamics.rationalSelfConsistentRootPlus α β (p₀ + c * K₁) (c * K₂))) :
    ((0 < sMin ∧ sMin < sPl ∧ P sMin ∧ P sPl) ↔ (backK1 < K₁ ∧ K₁ < forwK1)) ∧
    (backK1 < K₁ → K₁ < forwK1 → ∀ S : ℝ, P S → S = sMin ∨ S = sPl) := by
  set p := p₀ + c * K₁; set q := c * K₂
  have hq : β / α ^ 2 < q := hcrit ▸ mul_lt_mul_of_pos_left hK₂ hc
  have hq_pos : 0 < q := lt_trans (div_pos hβ (sq_pos_of_pos hα)) hq
  set rMin := Dynamics.rationalSelfConsistentRootMinus α β p q
  set rPl := Dynamics.rationalSelfConsistentRootPlus α β p q
  have hwin : (-α * q + 2 * Real.sqrt (q * β) < p ∧ p < β / α) ↔ (backK1 < K₁ ∧ K₁ < forwK1) := by
    rw [hback, hforw]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨sub_pos.mp (pos_of_mul_pos_right (by linarith) hc.le),
        sub_pos.mp (pos_of_mul_pos_right (by linarith) hc.le)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨⟨fun ⟨hmp, hlt, _, hPp⟩ ↦ ?_, fun hk ↦ ?_⟩, fun _ _ S hPS ↦ ?_⟩
  · rw [hMin] at hmp hlt; rw [hPl] at hlt hPp
    have hr_min : 0 < rMin := Real.sqrt_pos.mp hmp
    have hr_pl : 0 < rPl := Real.sqrt_pos.mp (lt_trans hmp hlt)
    have hr_lt : rMin < rPl := by
      have := mul_self_lt_mul_self hmp.le hlt
      rwa [← sq, ← sq, Real.sq_sqrt hr_min.le, Real.sq_sqrt hr_pl.le] at this
    obtain ⟨_, hp_pos, heq⟩ := (hP _).mp hPp; rw [Real.sq_sqrt hr_pl.le] at hp_pos heq
    exact hwin.mp ((Dynamics.rationalSelfConsistent_two_branch_iff hα hβ hq).mp
      ⟨hr_min, hr_lt, ((Dynamics.rationalSelfConsistent_iff_factored hβ).mp
        ⟨hr_pl, hp_pos, heq⟩).2.1⟩)
  · obtain ⟨hp₁, hp₂⟩ := hwin.mpr hk
    obtain ⟨hr_min, hr_lt, _⟩ :=
      (Dynamics.rationalSelfConsistent_two_branch_iff hα hβ hq).mpr ⟨hp₁, hp₂⟩
    obtain ⟨hsol_min, hsol_plus⟩ := Dynamics.rationalSelfConsistent_of_two_branch hα hβ hq hp₁ hp₂
    have hr_pl : 0 < rPl := lt_trans hr_min hr_lt
    rw [hMin, hPl]
    exact ⟨Real.sqrt_pos.mpr hr_min, Real.sqrt_lt_sqrt hr_min.le hr_lt,
      (hP _).mpr (by rw [Real.sq_sqrt hr_min.le]; exact ⟨Real.sqrt_pos.mpr hr_min, hsol_min.2⟩),
      (hP _).mpr (by rw [Real.sq_sqrt hr_pl.le]; exact ⟨Real.sqrt_pos.mpr hr_pl, hsol_plus.2⟩)⟩
  · obtain ⟨hSpos, hp_pos, heq⟩ := (hP S).mp hPS
    rcases Dynamics.eq_rootMinus_or_rootPlus_of_quadratic hq_pos.ne'
      ((Dynamics.rationalSelfConsistent_iff_quadratic hβ).mp ⟨sq_pos_of_pos hSpos, hp_pos, heq⟩).2.2
      with h1 | h2
    · left; rw [hMin]; dsimp only [rMin]; rw [← h1, Real.sqrt_sq hSpos.le]
    · right; rw [hPl]; dsimp only [rPl]; rw [← h2, Real.sqrt_sq hSpos.le]

private lemma sqRational_existsUnique_of_forward {P : ℝ → Prop}
    {α β p₀ c K₁ K₂ forwK1 : ℝ} (sPl : ℝ) (hP : SqRatSpec P α β p₀ c K₁ K₂)
    (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hforw : β / α = p₀ + c * forwK1)
    (hK₂ : 0 < K₂) (hK₁ : forwK1 < K₁)
    (hPl : sPl = Real.sqrt (Dynamics.rationalSelfConsistentRootPlus α β (p₀ + c * K₁) (c * K₂))) :
    P sPl ∧ ∃! S : ℝ, P S := by
  have hp : β / α < p₀ + c * K₁ := by rw [hforw]; nlinarith
  have hq : 0 < c * K₂ := mul_pos hc hK₂
  have hsol := Dynamics.rationalSelfConsistent_rootPlus_of_div_lt hα hβ hq hp
  have hPs : P sPl := (hP _).mpr (by
    rw [hPl, Real.sq_sqrt hsol.1.le]; exact ⟨Real.sqrt_pos.mpr hsol.1, hsol.2⟩)
  refine ⟨hPs, sPl, hPs, fun S hPS ↦ ?_⟩
  obtain ⟨hSpos, hp_pos, heq⟩ := (hP S).mp hPS
  rw [hPl, ← Dynamics.eq_rationalSelfConsistentRootPlus_of_div_lt hα hβ hq hp
    ⟨sq_pos_of_pos hSpos, hp_pos, heq⟩, Real.sqrt_sq hSpos.le]

private lemma sqRational_q_zero_iff {α β p S : ℝ} (hβ : 0 < β) :
    (0 < S ∧ 0 < p ∧ S ^ 2 = α - β / p) ↔ (0 < α ∧ β / α < p ∧ S = Real.sqrt (α - β / p)) := by
  refine ⟨fun ⟨hS, hp, hsq⟩ ↦ ?_, fun ⟨hα, hp_gt, hS⟩ ↦ ?_⟩
  · have hrad : 0 < α - β / p := hsq ▸ sq_pos_of_pos hS
    have hα : 0 < α := by linarith [div_pos hβ hp]
    have hbp : β < α * p := by linarith [(div_lt_iff₀ hp).mp (show β / p < α by linarith)]
    exact ⟨hα, (div_lt_iff₀ hα).mpr (by linarith), by rw [← hsq, Real.sqrt_sq hS.le]⟩
  · subst hS; have hp : 0 < p := lt_trans (div_pos hβ hα) hp_gt
    have hrad : 0 < α - β / p := sub_pos.mpr ((div_lt_iff₀ hp).mpr
      (by linarith [(div_lt_iff₀ hα).mp hp_gt]))
    exact ⟨Real.sqrt_pos.mpr hrad, hp, Real.sq_sqrt hrad.le⟩

private lemma sqRational_not_two_of_le_crit {P : ℝ → Prop} {α β p₀ c critK2 K₁ K₂ : ℝ}
    (hP : SqRatSpec P α β p₀ c K₁ K₂) (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hcrit : β / α ^ 2 = c * critK2) (hK₂_pos : 0 < K₂) (hK₂ : K₂ ≤ critK2) :
    ¬ ∃ S₁ S₂ : ℝ, S₁ ≠ S₂ ∧ P S₁ ∧ P S₂ := by
  rintro ⟨S₁, S₂, hne, h1, h2⟩
  obtain ⟨hS₁, hp₁, heq₁⟩ := (hP S₁).mp h1; obtain ⟨hS₂, hp₂, heq₂⟩ := (hP S₂).mp h2
  have hsq_ne : S₁ ^ 2 ≠ S₂ ^ 2 := fun hsq ↦ hne (by nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq])
  exact Dynamics.not_exists_two_rationalSelfConsistent_of_le_div_sq hα hβ (mul_pos hc hK₂_pos)
    (hcrit ▸ mul_le_mul_of_nonneg_left hK₂ hc.le)
    ⟨S₁ ^ 2, S₂ ^ 2, hsq_ne, ⟨sq_pos_of_pos hS₁, hp₁, heq₁⟩, ⟨sq_pos_of_pos hS₂, hp₂, heq₂⟩⟩

private lemma sqRational_not_exists_of_lt_backward {P : ℝ → Prop} {α β p₀ c K₁ K₂ backK1 : ℝ}
    (hP : SqRatSpec P α β p₀ c K₁ K₂) (hβ : 0 < β) (hc : 0 < c)
    (hback : -α * (c * K₂) + 2 * Real.sqrt ((c * K₂) * β) = p₀ + c * backK1)
    (hK₂ : 0 < K₂) (hK₁ : K₁ < backK1) : ¬ ∃ S : ℝ, P S := fun ⟨S, hPS⟩ ↦ by
  obtain ⟨hS, hp_pos, heq⟩ := (hP S).mp hPS
  exact Dynamics.not_rationalSelfConsistent_of_lt_saddleNode hβ (mul_pos hc hK₂)
    (by rw [hback]; nlinarith) ⟨sq_pos_of_pos hS, hp_pos, heq⟩

end Helpers

/-! ### 1. Nonidentical Sync State -/

section SyncState

/-- Sync-state Ott–Antonsen amplitude $\alpha_x(u, w)$ with restored $S$ denominator scaling. -/
noncomputable def syncOAAlphaX (J K₁ K₂ S u w : ℝ) : ℂ :=
  Dynamics.ottAntonsenRoot (u / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S))
/-- Sync-state Ott–Antonsen amplitude $\beta_x(u, w)$ with restored $S$ denominator scaling. -/
noncomputable def syncOABetaX (J K₁ K₂ S u w : ℝ) : ℂ :=
  Dynamics.ottAntonsenRoot (u / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S))
/-- Sync-state Ott–Antonsen amplitude $\alpha_y(v, w)$ with restored $S$ denominator scaling. -/
noncomputable def syncOAAlphaY (J K₁ K₂ S v w : ℝ) : ℂ :=
  Dynamics.ottAntonsenRoot (v / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S))
/-- Sync-state Ott–Antonsen amplitude $\beta_y(v, w)$ with restored $S$ denominator scaling. -/
noncomputable def syncOABetaY (J K₁ K₂ S v w : ℝ) : ℂ :=
  Dynamics.ottAntonsenRoot (v / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S))
theorem syncOAAlphaX_def (J K₁ K₂ S u w : ℝ) : syncOAAlphaX J K₁ K₂ S u w =
    Dynamics.ottAntonsenRoot (u / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)) := rfl
theorem syncOABetaX_def (J K₁ K₂ S u w : ℝ) : syncOABetaX J K₁ K₂ S u w =
    Dynamics.ottAntonsenRoot (u / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)) := rfl
theorem syncOAAlphaY_def (J K₁ K₂ S v w : ℝ) : syncOAAlphaY J K₁ K₂ S v w =
    Dynamics.ottAntonsenRoot (v / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)) := rfl
theorem syncOABetaY_def (J K₁ K₂ S v w : ℝ) : syncOABetaY J K₁ K₂ S v w =
    Dynamics.ottAntonsenRoot (v / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)) := rfl

private lemma oaVelAlphaX_ofReal_sq (J K₁ K₂ uPlus S : ℝ) (αx βx αy βy : ℂ) :
    oaVelAlphaX J K₁ K₂ uPlus (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
      (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2) αx βx αy βy =
      -Complex.I * (uPlus : ℂ) * αx +
        ((((J + K₁ + K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) / 2) * (1 - αx ^ 2) -
        Complex.I * αx * ((((J - K₁ - K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * (βx.im : ℂ) +
          (((K₁ + K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * ((αy.im : ℂ) - (βy.im : ℂ))) := by
  rw [oaVelAlphaX_def, oaCouplingHPlus_ofReal_sq, oaCouplingHMinus_ofReal_sq,
    oaCouplingG_ofReal_sq, star_ofReal_eq, star_ofReal_eq, star_ofReal_eq]
  linear_combination
    (αx / 2) * (((J - K₁ - K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * star_sub_self_eq_neg_two_I_im βx +
    (αx / 2) * (((K₁ + K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * star_sub_self_eq_neg_two_I_im αy -
    (αx / 2) * (((K₁ + K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * star_sub_self_eq_neg_two_I_im βy

private lemma syncOAAlphaX_neg_w (J K₁ K₂ S u w : ℝ) :
    syncOAAlphaX J K₁ K₂ S u (-w) = syncOABetaX J K₁ K₂ S u w := by
  rw [syncOAAlphaX_def, syncOABetaX_def, neg_div, ← sub_eq_add_neg]
private lemma syncOABetaX_neg_w (J K₁ K₂ S u w : ℝ) :
    syncOABetaX J K₁ K₂ S u (-w) = syncOAAlphaX J K₁ K₂ S u w := by
  rw [syncOABetaX_def, syncOAAlphaX_def, neg_div, sub_neg_eq_add]
private lemma syncOAAlphaY_neg_w (J K₁ K₂ S v w : ℝ) :
    syncOAAlphaY J K₁ K₂ S v (-w) = syncOABetaY J K₁ K₂ S v w := syncOAAlphaX_neg_w J K₁ K₂ S v w
private lemma syncOABetaY_neg_w (J K₁ K₂ S v w : ℝ) :
    syncOABetaY J K₁ K₂ S v (-w) = syncOAAlphaY J K₁ K₂ S v w := syncOABetaX_neg_w J K₁ K₂ S v w

private lemma oaVelAlphaX_syncOA_locked {J K₁ K₂ S u v w : ℝ}
    (hJ : 0 < J) (hS : 0 < S) (hK : 0 < K₁ + K₂ * S ^ 2)
    (hbm : |u / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
    (hyp : |v / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
    (hym : |v / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1) :
    oaVelAlphaX J K₁ K₂ (u + w) (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
      (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
      (syncOAAlphaX J K₁ K₂ S u w) (syncOABetaX J K₁ K₂ S u w)
      (syncOAAlphaY J K₁ K₂ S v w) (syncOABetaY J K₁ K₂ S v w) = 0 := by
  set K := K₁ + K₂ * S ^ 2; set M := ((J + K) / 2) * S
  have hM : M ≠ 0 := mul_ne_zero (by linarith) hS.ne'
  set ax := u / (J * S) + w / (2 * K * S)
  have hric := Dynamics.ottAntonsenRoot_riccati (ν := M * ax) (M := M) hM
  rw [mul_div_cancel_left₀ ax hM] at hric
  rw [oaVelAlphaX_ofReal_sq, syncOAAlphaX_def,
    show (syncOABetaX J K₁ K₂ S u w).im = -(u / (J * S) - w / (2 * K * S)) from
      Dynamics.im_ottAntonsenRoot_of_abs_le_one hbm,
    show (syncOAAlphaY J K₁ K₂ S v w).im = -(v / (J * S) + w / (2 * K * S)) from
      Dynamics.im_ottAntonsenRoot_of_abs_le_one hyp,
    show (syncOABetaY J K₁ K₂ S v w).im = -(v / (J * S) - w / (2 * K * S)) from
      Dynamics.im_ottAntonsenRoot_of_abs_le_one hym]
  have hKne : K₁ + K₂ * S ^ 2 ≠ 0 := hK.ne'
  have hfreq : M * ax = u + w - ((J - K₁ - K₂ * S ^ 2) / 2 * S) * (u / (J * S) - w / (2 * K * S)) -
      ((K₁ + K₂ * S ^ 2) / 2 * S) *
        ((v / (J * S) + w / (2 * K * S)) - (v / (J * S) - w / (2 * K * S))) := by
    dsimp [M, ax, K]; field_simp [hJ.ne', hS.ne', hKne]; ring
  change -Complex.I * ((u + w : ℝ) : ℂ) * Dynamics.ottAntonsenRoot ax + _ - _ = 0
  rw [show ((J + K₁ + K₂ * S ^ 2) / 2 * S : ℝ) = M by dsimp [M, K]; ring]
  rw [hfreq] at hric; push_cast at hric ⊢; linear_combination hric

private lemma oaVelBetaX_sync_eq (J K₁ K₂ uMinus : ℝ) (w1 w2 αx βx αy βy : ℂ) :
    oaVelBetaX J K₁ K₂ uMinus w1 w2 w1 w2 w1 w2 w1 w2 αx βx αy βy =
      oaVelAlphaX J K₁ K₂ uMinus w1 w2 w1 w2 w1 w2 w1 w2 βx αx βy αy := by
  rw [oaVelBetaX_def, oaVelAlphaX_def]; ring
private lemma oaVelAlphaY_sync_eq (J K₁ K₂ vPlus : ℝ) (w1 w2 αx βx αy βy : ℂ) :
    oaVelAlphaY J K₁ K₂ vPlus w1 w2 w1 w2 w1 w2 w1 w2 αx βx αy βy =
      oaVelAlphaX J K₁ K₂ vPlus w1 w2 w1 w2 w1 w2 w1 w2 αy βy αx βx := by
  rw [oaVelAlphaY_def, oaVelAlphaX_def]
private lemma oaVelBetaY_sync_eq (J K₁ K₂ vMinus : ℝ) (w1 w2 αx βx αy βy : ℂ) :
    oaVelBetaY J K₁ K₂ vMinus w1 w2 w1 w2 w1 w2 w1 w2 αx βx αy βy =
      oaVelAlphaX J K₁ K₂ vMinus w1 w2 w1 w2 w1 w2 w1 w2 βy αy βx αx := by
  rw [oaVelBetaY_def, oaVelAlphaX_def]; ring

/-- On the locked detuning core, all four sync Ott–Antonsen amplitudes lie on the unit circle. -/
theorem norm_syncOA_eq_one {J K₁ K₂ S u v w : ℝ}
    (hxp : |u / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
    (hxm : |u / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
    (hyp : |v / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
    (hym : |v / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1) :
    ‖syncOAAlphaX J K₁ K₂ S u w‖ = 1 ∧ ‖syncOABetaX J K₁ K₂ S u w‖ = 1 ∧
      ‖syncOAAlphaY J K₁ K₂ S v w‖ = 1 ∧ ‖syncOABetaY J K₁ K₂ S v w‖ = 1 :=
  ⟨Dynamics.norm_ottAntonsenRoot_of_abs_le_one hxp,
    Dynamics.norm_ottAntonsenRoot_of_abs_le_one hxm,
    Dynamics.norm_ottAntonsenRoot_of_abs_le_one hyp,
    Dynamics.norm_ottAntonsenRoot_of_abs_le_one hym⟩

section SyncLockedCore
variable {J K₁ K₂ S u v w : ℝ} (hJ : 0 < J) (hS : 0 < S) (hK : 0 < K₁ + K₂ * S ^ 2)
  (hxp : |u / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
  (hxm : |u / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
  (hyp : |v / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
  (hym : |v / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1)
include hJ hS hK hxp hxm hyp hym

/-- On the locked core, `(syncOAAlphaX, syncOABetaX, syncOAAlphaY, syncOABetaY)` is an exact
simultaneous fixed point of all four OA amplitude equations under $(S, S^2)$. -/
theorem isOAFixedPoint_syncOA :
    IsOAFixedPoint J K₁ K₂ (u + w) (u - w) (v + w) (v - w)
      (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
      (syncOAAlphaX J K₁ K₂ S u w) (syncOABetaX J K₁ K₂ S u w)
      (syncOAAlphaY J K₁ K₂ S v w) (syncOABetaY J K₁ K₂ S v w) := by
  rw [isOAFixedPoint_iff, oaVelBetaX_sync_eq, oaVelAlphaY_sync_eq, oaVelBetaY_sync_eq]
  have hxp' : |u / (J * S) - -w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1 := by
    simpa [neg_div, sub_neg_eq_add] using hxp
  have hxm' : |u / (J * S) + -w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1 := by
    simpa [neg_div, ← sub_eq_add_neg] using hxm
  have hyp' : |v / (J * S) - -w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1 := by
    simpa [neg_div, sub_neg_eq_add] using hyp
  have hym' : |v / (J * S) + -w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1 := by
    simpa [neg_div, ← sub_eq_add_neg] using hym
  refine ⟨oaVelAlphaX_syncOA_locked hJ hS hK hxm hyp hym, ?_,
    oaVelAlphaX_syncOA_locked hJ hS hK hym hxp hxm, ?_⟩
  · have h := oaVelAlphaX_syncOA_locked hJ hS hK hxp' hym' hyp'
    rwa [← sub_eq_add_neg, syncOAAlphaX_neg_w, syncOABetaX_neg_w, syncOAAlphaY_neg_w,
      syncOABetaY_neg_w] at h
  · have h := oaVelAlphaX_syncOA_locked hJ hS hK hyp' hxm' hxp'
    rwa [← sub_eq_add_neg, syncOAAlphaX_neg_w, syncOABetaX_neg_w, syncOAAlphaY_neg_w,
      syncOABetaY_neg_w] at h

/-- On the locked core, the stationary sync Ott–Antonsen ansatz satisfies exact continuity closure
(`continuityFourierResidual = 0`) for every harmonic $(n, m, l, p) \in \mathbb{N}^4$. -/
theorem continuityFourierResidual_syncOA_eq_zero (n m l p : ℕ) :
    continuityFourierResidual J K₁ K₂ (u + w) (u - w) (v + w) (v - w)
      (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
      (syncOAAlphaX J K₁ K₂ S u w) (syncOABetaX J K₁ K₂ S u w)
      (syncOAAlphaY J K₁ K₂ S v w) (syncOABetaY J K₁ K₂ S v w) 0 0 0 0 n m l p = 0 := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := norm_syncOA_eq_one hxp hxm hyp hym
  obtain ⟨hv1, hv2, hv3, hv4⟩ := (isOAFixedPoint_iff ..).mp
    (isOAFixedPoint_syncOA hJ hS hK hxp hxm hyp hym)
  have hres := continuityFourierResidual_eq_zero_of_unit_torus (J := J) (K₁ := K₁) (K₂ := K₂)
    (uPlus := u + w) (uMinus := u - w) (vPlus := v + w) (vMinus := v - w)
    (w1p := (S : ℂ)) (w2p := (S : ℂ) ^ 2) (w1m := (S : ℂ)) (w2m := (S : ℂ) ^ 2)
    (z1p := (S : ℂ)) (z2p := (S : ℂ) ^ 2) (z1m := (S : ℂ)) (z2m := (S : ℂ) ^ 2)
    hn1 hn2 hn3 hn4 n m l p
  rwa [hv1, hv2, hv3, hv4] at hres

end SyncLockedCore

/-- Erratum counterexample for the omitted $S$ denominator factor: at $(20, 2, 0, 1/2)$ and
$(u, w) = (1, 0)$, the unscaled profile fails $\dot{\alpha}_x = 0$ and Lorentzian closure. -/
theorem syncOA_unscaled_erratum_counterexample :
    let J : ℝ := 20; let K₁ : ℝ := 2; let K₂ : ℝ := 0; let S : ℝ := 1 / 2
    let u : ℝ := 1; let w : ℝ := 0
    let αUnscaled := Dynamics.ottAntonsenRoot (u / J + w / (2 * (K₁ + K₂ * S ^ 2)))
    |u / J + w / (2 * (K₁ + K₂ * S ^ 2))| ≤ 1 ∧
      oaVelAlphaX J K₁ K₂ (u + w) (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
        (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2) αUnscaled αUnscaled 1 1 ≠ 0 ∧
      Dynamics.lorentzianOrderMap (1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) ≠ S := by
  dsimp only; refine ⟨by norm_num, fun hzero ↦ ?_, ?_⟩
  · set α0 := Dynamics.ottAntonsenRoot (1 / 20 : ℝ)
    rw [show (1 : ℝ) / 20 + 0 / (2 * (2 + 0 * (1 / 2) ^ 2)) = 1 / 20 by norm_num] at hzero
    change oaVelAlphaX 20 2 0 (1 + 0) ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) : ℂ) ^ 2)
      ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) : ℂ) ^ 2) ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) : ℂ) ^ 2)
      ((1 / 2 : ℝ) : ℂ) (((1 / 2 : ℝ) : ℂ) ^ 2) α0 α0 1 1 = 0 at hzero
    have h1sq : 1 - α0 ^ 2 = 2 * Complex.I * ((1 / 20 : ℝ) : ℂ) * α0 := by
      linear_combination -Dynamics.ottAntonsenRoot_quadratic (1 / 20 : ℝ)
    rw [oaVelAlphaX_ofReal_sq, h1sq,
      Dynamics.im_ottAntonsenRoot_of_abs_le_one (by norm_num : |(1 / 20 : ℝ)| ≤ 1),
      Complex.one_im] at hzero
    have hfac : (-1 / 2 : ℂ) * Complex.I * α0 = 0 := by push_cast at hzero; linear_combination hzero
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (ottAntonsenRoot_ne_zero _) hfac
  · rw [Dynamics.lorentzianOrderMap_def]; intro heq
    have h1 : Real.sqrt (1 + (1 / (20 : ℝ) + 1 / (2 * (2 + 0 * (1 / 2) ^ 2))) ^ 2) = 4 / 5 := by
      linarith
    have hsq : Real.sqrt (1 + (1 / (20 : ℝ) + 1 / (2 * (2 + 0 * (1 / 2) ^ 2))) ^ 2) ^ 2 =
        (4 / 5 : ℝ) ^ 2 := by rw [h1]
    rw [Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-- Unlocked-wing counterexample: at $(J, K_1, K_2, S) = (1, 1, 0, 1)$ and $(u, v, w) = (0, 2, 1)$,
locked $x$-modes ($u \pm w / 2 \in [-1, 1]$) with unlocked $y$-modes make `oaVelAlphaX ≠ 0`. -/
theorem syncOA_unlocked_wing_counterexample :
    let J : ℝ := 1; let K₁ : ℝ := 1; let K₂ : ℝ := 0; let S : ℝ := 1
    let u : ℝ := 0; let v : ℝ := 2; let w : ℝ := 1
    |u / (J * S) + w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1 ∧
      |u / (J * S) - w / (2 * (K₁ + K₂ * S ^ 2) * S)| ≤ 1 ∧
      oaVelAlphaX J K₁ K₂ (u + w) (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
        (S : ℂ) ((S : ℂ) ^ 2) (S : ℂ) ((S : ℂ) ^ 2)
        (syncOAAlphaX J K₁ K₂ S u w) (syncOABetaX J K₁ K₂ S u w)
        (syncOAAlphaY J K₁ K₂ S v w) (syncOABetaY J K₁ K₂ S v w) ≠ 0 := by
  dsimp only; refine ⟨by norm_num, by norm_num, fun hzero ↦ ?_⟩
  set α0 := Dynamics.ottAntonsenRoot (1 / 2 : ℝ)
  have hαx : syncOAAlphaX 1 1 0 1 0 1 = α0 := by rw [syncOAAlphaX_def]; congr 1; norm_num
  have hay : (syncOAAlphaY 1 1 0 1 2 1).im = -(5 / 2 - Real.sqrt ((5 / 2 : ℝ) ^ 2 - 1)) := by
    rw [syncOAAlphaY_def, show (2 : ℝ) / (1 * 1) + 1 / (2 * (1 + 0 * 1 ^ 2) * 1) = 5 / 2 by
      norm_num, Dynamics.im_ottAntonsenRoot_of_one_lt (by norm_num)]
  have hby : (syncOABetaY 1 1 0 1 2 1).im = -(3 / 2 - Real.sqrt ((3 / 2 : ℝ) ^ 2 - 1)) := by
    rw [syncOABetaY_def, show (2 : ℝ) / (1 * 1) - 1 / (2 * (1 + 0 * 1 ^ 2) * 1) = 3 / 2 by
      norm_num, Dynamics.im_ottAntonsenRoot_of_one_lt (by norm_num)]
  have h1sq : 1 - α0 ^ 2 = 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) * α0 := by
    linear_combination -Dynamics.ottAntonsenRoot_quadratic (1 / 2 : ℝ)
  rw [oaVelAlphaX_ofReal_sq, hαx, h1sq, hay, hby] at hzero
  set δ : ℝ := (Real.sqrt ((5 / 2 : ℝ) ^ 2 - 1) - Real.sqrt ((3 / 2 : ℝ) ^ 2 - 1)) / 2
  have hfac : -Complex.I * α0 * (δ : ℂ) = 0 := by push_cast [δ] at hzero ⊢; linear_combination hzero
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith [Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 / 2 : ℝ) ^ 2 - 1 < (5 / 2) ^ 2 - 1)]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (ottAntonsenRoot_ne_zero _))
    (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hfac

section SyncIntegrals
variable {J K₁ K₂ S : ℝ} (hJ : 0 < J) (hS : 0 < S) (hK : 0 < K₁ + K₂ * S ^ 2)
include hJ hS hK

/-- Exact 3D Lorentzian expectation of $\overline{\alpha_x(u, w)}$ under arbitrary half-widths. -/
theorem integral_star_syncOAAlphaX_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) :
    ∫ p, star (syncOAAlphaX J K₁ K₂ S p.1 p.2.2) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap
        ((Δu : ℝ) / (J * S) + (Δw : ℝ) / (2 * (K₁ + K₂ * S ^ 2) * S)) : ℂ) :=
  integral_ottAntonsen_lor3D_of_eq Δu Δv Δw (a := 1 / (J * S)) (b := 0)
    (d := 1 / (2 * (K₁ + K₂ * S ^ 2) * S)) (fun _ ↦ by ring)
    (by rw [abs_of_pos (by positivity), abs_zero, abs_of_pos (by positivity)]; ring)
/-- Exact 3D Lorentzian expectation of $\overline{\beta_x(u, w)}$ under arbitrary half-widths. -/
theorem integral_star_syncOABetaX_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) :
    ∫ p, star (syncOABetaX J K₁ K₂ S p.1 p.2.2) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap
        ((Δu : ℝ) / (J * S) + (Δw : ℝ) / (2 * (K₁ + K₂ * S ^ 2) * S)) : ℂ) :=
  integral_ottAntonsen_lor3D_of_eq Δu Δv Δw (a := 1 / (J * S)) (b := 0)
    (d := -1 / (2 * (K₁ + K₂ * S ^ 2) * S)) (fun _ ↦ by ring)
    (by rw [abs_of_pos (by positivity), abs_zero, abs_neg_one_div_pos (by positivity)]; ring)
/-- Exact 3D Lorentzian expectation of $\overline{\alpha_y(v, w)}$ under arbitrary half-widths. -/
theorem integral_star_syncOAAlphaY_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) :
    ∫ p, star (syncOAAlphaY J K₁ K₂ S p.2.1 p.2.2) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap
        ((Δv : ℝ) / (J * S) + (Δw : ℝ) / (2 * (K₁ + K₂ * S ^ 2) * S)) : ℂ) :=
  integral_ottAntonsen_lor3D_of_eq Δu Δv Δw (a := 0) (b := 1 / (J * S))
    (d := 1 / (2 * (K₁ + K₂ * S ^ 2) * S)) (fun _ ↦ by ring)
    (by rw [abs_zero, abs_of_pos (by positivity), abs_of_pos (by positivity)]; ring)
/-- Exact 3D Lorentzian expectation of $\overline{\beta_y(v, w)}$ under arbitrary half-widths. -/
theorem integral_star_syncOABetaY_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) :
    ∫ p, star (syncOABetaY J K₁ K₂ S p.2.1 p.2.2) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap
        ((Δv : ℝ) / (J * S) + (Δw : ℝ) / (2 * (K₁ + K₂ * S ^ 2) * S)) : ℂ) :=
  integral_ottAntonsen_lor3D_of_eq Δu Δv Δw (a := 0) (b := 1 / (J * S))
    (d := -1 / (2 * (K₁ + K₂ * S ^ 2) * S)) (fun _ ↦ by ring)
    (by rw [abs_zero, abs_of_pos (by positivity), abs_neg_one_div_pos (by positivity)]; ring)
/-- Unit-width 3D Lorentzian expectation of $\overline{\alpha_x(u, w)}$ in the sync state. -/
theorem integral_star_syncOAAlphaX_standardLorentzian3DMeasure :
    ∫ p, star (syncOAAlphaX J K₁ K₂ S p.1 p.2.2) ∂standardLorentzian3DMeasure =
      (Dynamics.lorentzianOrderMap ((1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) / S) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_syncOAAlphaX_lorentzian3DMeasure hJ hS hK]
  congr 2; push_cast; field_simp [hJ.ne', hS.ne', hK.ne']
/-- Unit-width 3D Lorentzian expectation of $\overline{\beta_x(u, w)}$ in the sync state. -/
theorem integral_star_syncOABetaX_standardLorentzian3DMeasure :
    ∫ p, star (syncOABetaX J K₁ K₂ S p.1 p.2.2) ∂standardLorentzian3DMeasure =
      (Dynamics.lorentzianOrderMap ((1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) / S) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_syncOABetaX_lorentzian3DMeasure hJ hS hK]
  congr 2; push_cast; field_simp [hJ.ne', hS.ne', hK.ne']
/-- Unit-width 3D Lorentzian expectation of $\overline{\alpha_y(v, w)}$ in the sync state. -/
theorem integral_star_syncOAAlphaY_standardLorentzian3DMeasure :
    ∫ p, star (syncOAAlphaY J K₁ K₂ S p.2.1 p.2.2) ∂standardLorentzian3DMeasure =
      (Dynamics.lorentzianOrderMap ((1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) / S) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_syncOAAlphaY_lorentzian3DMeasure hJ hS hK]
  congr 2; push_cast; field_simp [hJ.ne', hS.ne', hK.ne']
/-- Unit-width 3D Lorentzian expectation of $\overline{\beta_y(v, w)}$ in the sync state. -/
theorem integral_star_syncOABetaY_standardLorentzian3DMeasure :
    ∫ p, star (syncOABetaY J K₁ K₂ S p.2.1 p.2.2) ∂standardLorentzian3DMeasure =
      (Dynamics.lorentzianOrderMap ((1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) / S) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_syncOABetaY_lorentzian3DMeasure hJ hS hK]
  congr 2; push_cast; field_simp [hJ.ne', hS.ne', hK.ne']

end SyncIntegrals

/-- Self-consistent order-parameter predicate for the nonidentical sync state. -/
def IsNonidenticalSyncOrderParam (J K₁ K₂ S : ℝ) : Prop :=
  0 < J ∧ 0 < S ∧ 0 < K₁ + K₂ * S ^ 2 ∧
    S = Dynamics.lorentzianOrderMap ((1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) / S)
@[simp, grind =] theorem isNonidenticalSyncOrderParam_iff (J K₁ K₂ S : ℝ) :
    IsNonidenticalSyncOrderParam J K₁ K₂ S ↔
      0 < J ∧ 0 < S ∧ 0 < K₁ + K₂ * S ^ 2 ∧
        S = Dynamics.lorentzianOrderMap ((1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) / S) := Iff.rfl
/-- Every nonidentical sync solution satisfies $0 < S < 1$ and realizes `IsSyncOrderParams`. -/
theorem IsNonidenticalSyncOrderParam.lt_one_and_orderParams {J K₁ K₂ S : ℝ}
    (h : IsNonidenticalSyncOrderParam J K₁ K₂ S) : S < 1 ∧ IsSyncOrderParams S S S S := by
  rcases h with ⟨hJ, hS, hK, hEq⟩
  exact ⟨hEq ▸ lorentzianOrderMap_lt_one_of_pos (by positivity), hS, rfl, rfl, rfl⟩
/-- Equivalent rational self-consistency equation $S^2 = (1 - 2 / J) - 1 / (K_1 + K_2 S^2)$. -/
theorem isNonidenticalSyncOrderParam_iff_rational (J K₁ K₂ S : ℝ) :
    IsNonidenticalSyncOrderParam J K₁ K₂ S ↔
      0 < J ∧ 0 < S ∧ 0 < K₁ + K₂ * S ^ 2 ∧ S ^ 2 = (1 - 2 / J) - 1 / (K₁ + K₂ * S ^ 2) := by
  rw [isNonidenticalSyncOrderParam_iff]
  refine and_congr_right fun hJ ↦ and_congr_right fun hS ↦ and_congr_right fun hK ↦ ?_
  rw [Dynamics.eq_lorentzianOrderMap_div_iff hS (by positivity),
    show 1 - 2 * (1 / J + 1 / (2 * (K₁ + K₂ * S ^ 2))) = (1 - 2 / J) - 1 / (K₁ + K₂ * S ^ 2) by
      field_simp [hJ.ne', hK.ne']; ring]
/-- Cleared quartic characterization (quadratic in $S^2$) for `IsNonidenticalSyncOrderParam`. -/
theorem isNonidenticalSyncOrderParam_iff_quartic (J K₁ K₂ S : ℝ) :
    IsNonidenticalSyncOrderParam J K₁ K₂ S ↔
      0 < J ∧ 0 < S ∧ S ^ 2 < 1 - 2 / J ∧
        K₂ * (S ^ 2) ^ 2 + (K₁ - (1 - 2 / J) * K₂) * S ^ 2 + (1 - (1 - 2 / J) * K₁) = 0 := by
  rw [isNonidenticalSyncOrderParam_iff_rational]
  refine and_congr_right fun _ ↦ and_congr_right fun hS ↦ ?_
  have hq := Dynamics.rationalSelfConsistent_iff_quadratic (x := S ^ 2) (α := 1 - 2 / J)
    (β := 1) (p := K₁) (q := K₂) one_pos
  exact ⟨fun ⟨hK, heq⟩ ↦ (hq.mp ⟨sq_pos_of_pos hS, hK, heq⟩).2,
    fun ⟨hlt, hpol⟩ ↦ (hq.mpr ⟨sq_pos_of_pos hS, hlt, hpol⟩).2⟩
/-- Positive and negative witnesses showing `IsNonidenticalSyncOrderParam` is nontrivial. -/
theorem exists_isNonidenticalSyncOrderParam_and_not :
    (∃ S : ℝ, IsNonidenticalSyncOrderParam 4 4 0 S) ∧
      (∃ S : ℝ, ¬ IsNonidenticalSyncOrderParam 4 4 0 S) :=
  ⟨⟨1 / 2, by rw [isNonidenticalSyncOrderParam_iff_rational]; norm_num⟩,
    ⟨0, fun h ↦ by linarith [h.2.1]⟩⟩
/-- **Omitted $2 < J$ threshold**: for $J \le 2$, no nonidentical sync branch exists. -/
theorem not_isNonidenticalSyncOrderParam_of_le_two {J K₁ K₂ S : ℝ} (hJ : J ≤ 2) :
    ¬ IsNonidenticalSyncOrderParam J K₁ K₂ S := by
  rw [isNonidenticalSyncOrderParam_iff_quartic]; rintro ⟨hJpos, hS, hlt, _⟩
  linarith [(one_le_div hJpos).mpr hJ, sq_pos_of_pos hS]
/-- Erratum counterexample: for $0 < J < 2$ and $K_2 \ge J^2 / (J - 2)^2$, no $K_1 \in \mathbb{R}$
yields two distinct positive roots in $S^2$. -/
theorem sync_branches_le_two_erratum_counterexample {J K₁ K₂ : ℝ}
    (hJ₀ : 0 < J) (hJ₂ : J < 2) (hK₂ : J ^ 2 / (J - 2) ^ 2 ≤ K₂) :
    ¬ ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ ≠ x₂ ∧
      K₂ * x₁ ^ 2 + (K₁ - (1 - 2 / J) * K₂) * x₁ + (1 - (1 - 2 / J) * K₁) = 0 ∧
      K₂ * x₂ ^ 2 + (K₁ - (1 - 2 / J) * K₂) * x₂ + (1 - (1 - 2 / J) * K₁) = 0 := by
  have hβ : (1 : ℝ) / (1 - 2 / J) ^ 2 = J ^ 2 / (J - 2) ^ 2 := by
    field_simp [hJ₀.ne', sub_ne_zero.mpr hJ₂.ne]
  exact Dynamics.not_exists_two_pos_roots_quadratic_of_neg
    (sub_neg.mpr ((one_lt_div hJ₀).mpr hJ₂)) one_pos (hβ ▸ hK₂)

/-- Outer radicand of the unstable (`-`) nonidentical sync branch. -/
noncomputable def syncBranchRadicandMinus (J K₁ K₂ : ℝ) : ℝ :=
  ((-Real.sqrt (((J * K₁ + (J - 2) * K₂) ^ 2) / J ^ 2 - 4 * K₂) - K₁ + K₂) / (2 * K₂)) - 1 / J
/-- Outer radicand of the stable (`+`) nonidentical sync branch. -/
noncomputable def syncBranchRadicandPlus (J K₁ K₂ : ℝ) : ℝ :=
  ((Real.sqrt (((J * K₁ + (J - 2) * K₂) ^ 2) / J ^ 2 - 4 * K₂) - K₁ + K₂) / (2 * K₂)) - 1 / J
/-- Unstable (`-`) nonidentical sync order-parameter branch $S_-$. -/
noncomputable def syncBranchMinus (J K₁ K₂ : ℝ) : ℝ := Real.sqrt (syncBranchRadicandMinus J K₁ K₂)
/-- Stable (`+`) nonidentical sync order-parameter branch $S_+$. -/
noncomputable def syncBranchPlus (J K₁ K₂ : ℝ) : ℝ := Real.sqrt (syncBranchRadicandPlus J K₁ K₂)
/-- Critical triadic coupling $K_2^c = J^2 / (J - 2)^2$ for sync bistability. -/
noncomputable def syncCritK2 (J : ℝ) : ℝ := J ^ 2 / (J - 2) ^ 2
/-- Forward bifurcation threshold $K_1^f = J / (J - 2)$ of the nonidentical sync state. -/
noncomputable def syncForwardK1 (J : ℝ) : ℝ := J / (J - 2)
/-- Backward saddle-node threshold $K_1^b = (2 / J - 1) K_2 + 2\sqrt{K_2}$ of the sync state. -/
noncomputable def syncBackwardK1 (J K₂ : ℝ) : ℝ := (2 / J - 1) * K₂ + 2 * Real.sqrt K₂
theorem syncBranchRadicandMinus_def (J K₁ K₂ : ℝ) : syncBranchRadicandMinus J K₁ K₂ =
    ((-Real.sqrt (((J * K₁ + (J - 2) * K₂) ^ 2) / J ^ 2 - 4 * K₂) - K₁ + K₂) / (2 * K₂)) -
      1 / J := rfl
theorem syncBranchRadicandPlus_def (J K₁ K₂ : ℝ) : syncBranchRadicandPlus J K₁ K₂ =
    ((Real.sqrt (((J * K₁ + (J - 2) * K₂) ^ 2) / J ^ 2 - 4 * K₂) - K₁ + K₂) / (2 * K₂)) -
      1 / J := rfl
theorem syncBranchMinus_def (J K₁ K₂ : ℝ) :
    syncBranchMinus J K₁ K₂ = Real.sqrt (syncBranchRadicandMinus J K₁ K₂) := rfl
theorem syncBranchPlus_def (J K₁ K₂ : ℝ) :
    syncBranchPlus J K₁ K₂ = Real.sqrt (syncBranchRadicandPlus J K₁ K₂) := rfl
theorem syncCritK2_def (J : ℝ) : syncCritK2 J = J ^ 2 / (J - 2) ^ 2 := rfl
theorem syncForwardK1_def (J : ℝ) : syncForwardK1 J = J / (J - 2) := rfl
theorem syncBackwardK1_def (J K₂ : ℝ) :
    syncBackwardK1 J K₂ = (2 / J - 1) * K₂ + 2 * Real.sqrt K₂ := rfl

/-- Exact bridge from `syncBranchRadicandMinus` to `Dynamics.rationalSelfConsistentRootMinus`. -/
theorem syncBranchRadicandMinus_eq_rationalRoot {J K₁ K₂ : ℝ} (hJ : J ≠ 0) (hK₂ : K₂ ≠ 0) :
    syncBranchRadicandMinus J K₁ K₂ =
      Dynamics.rationalSelfConsistentRootMinus (1 - 2 / J) 1 K₁ K₂ := by
  rw [syncBranchRadicandMinus_def, Dynamics.rationalSelfConsistentRootMinus_def,
    show ((J * K₁ + (J - 2) * K₂) ^ 2) / J ^ 2 - 4 * K₂ =
      (K₁ + (1 - 2 / J) * K₂) ^ 2 - 4 * K₂ * 1 by field_simp [hJ]]
  field_simp [hJ, hK₂]; ring
/-- Exact bridge from `syncBranchRadicandPlus` to `Dynamics.rationalSelfConsistentRootPlus`. -/
theorem syncBranchRadicandPlus_eq_rationalRoot {J K₁ K₂ : ℝ} (hJ : J ≠ 0) (hK₂ : K₂ ≠ 0) :
    syncBranchRadicandPlus J K₁ K₂ =
      Dynamics.rationalSelfConsistentRootPlus (1 - 2 / J) 1 K₁ K₂ := by
  rw [syncBranchRadicandPlus_def, Dynamics.rationalSelfConsistentRootPlus_def,
    show ((J * K₁ + (J - 2) * K₂) ^ 2) / J ^ 2 - 4 * K₂ =
      (K₁ + (1 - 2 / J) * K₂) ^ 2 - 4 * K₂ * 1 by field_simp [hJ]]
  field_simp [hJ, hK₂]; ring

private lemma sync_alpha_identities {J : ℝ} (hJ : 2 < J) :
    0 < 1 - 2 / J ∧ (1 : ℝ) / (1 - 2 / J) ^ 2 = 1 * syncCritK2 J ∧
      (1 : ℝ) / (1 - 2 / J) = 0 + 1 * syncForwardK1 J := by
  have hJm2 : 0 < J - 2 := sub_pos.mpr hJ; have hJpos : 0 < J := by linarith
  refine ⟨by rw [sub_pos, div_lt_one hJpos]; exact hJ, ?_, ?_⟩
  · rw [syncCritK2_def, one_mul]; field_simp [hJpos.ne', hJm2.ne']
  · rw [syncForwardK1_def, zero_add, one_mul]; field_simp [hJpos.ne', hJm2.ne']
private lemma sync_back_ident (J K₂ : ℝ) :
    -(1 - 2 / J) * (1 * K₂) + 2 * Real.sqrt ((1 * K₂) * 1) = 0 + 1 * syncBackwardK1 J K₂ := by
  rw [syncBackwardK1_def, one_mul, mul_one, zero_add, one_mul]; ring
private lemma sync_sqRational_iff {J K₁ K₂ : ℝ} (hJ : 0 < J) :
    SqRatSpec (IsNonidenticalSyncOrderParam J K₁ K₂) (1 - 2 / J) 1 0 1 K₁ K₂ := fun S ↦ by
  rw [isNonidenticalSyncOrderParam_iff_rational]; simp [and_iff_right hJ]

/-- Above $K_2^c$ (for $J > 2$), the backward sync threshold lies strictly below $K_1^f$. -/
theorem syncBackwardK1_lt_syncForwardK1 {J K₂ : ℝ} (hJ : 2 < J) (hK₂ : syncCritK2 J < K₂) :
    syncBackwardK1 J K₂ < syncForwardK1 J :=
  let ⟨hα, hcrit, hforw⟩ := sync_alpha_identities hJ
  sqRational_backward_lt_forward hα one_pos one_pos hcrit hforw (sync_back_ident J K₂) hK₂
/-- At $K_2 = K_2^c$ (for $J > 2$), the backward and forward sync thresholds coincide. -/
theorem syncBackwardK1_eq_syncForwardK1_crit {J : ℝ} (hJ : 2 < J) :
    syncBackwardK1 J (syncCritK2 J) = syncForwardK1 J :=
  let ⟨hα, hcrit, hforw⟩ := sync_alpha_identities hJ
  sqRational_backward_eq_forward_crit hα one_pos one_pos hcrit hforw (sync_back_ident J _)
/-- **Sharp sync two-branch coexistence**: for $J > 2$ and $K_2 > K_2^c$, both branches are
strictly ordered positive solutions iff $K_1 \in (K_1^b, K_1^f)$, exhausting all solutions. -/
theorem syncBranch_two_coexist_iff {J K₁ K₂ : ℝ} (hJ : 2 < J) (hK₂ : syncCritK2 J < K₂) :
    ((0 < syncBranchMinus J K₁ K₂ ∧ syncBranchMinus J K₁ K₂ < syncBranchPlus J K₁ K₂ ∧
        IsNonidenticalSyncOrderParam J K₁ K₂ (syncBranchMinus J K₁ K₂) ∧
        IsNonidenticalSyncOrderParam J K₁ K₂ (syncBranchPlus J K₁ K₂)) ↔
      (syncBackwardK1 J K₂ < K₁ ∧ K₁ < syncForwardK1 J)) ∧
    (syncBackwardK1 J K₂ < K₁ → K₁ < syncForwardK1 J → ∀ S : ℝ,
      IsNonidenticalSyncOrderParam J K₁ K₂ S →
        S = syncBranchMinus J K₁ K₂ ∨ S = syncBranchPlus J K₁ K₂) := by
  have hJpos : 0 < J := by linarith
  have hK₂_pos : 0 < K₂ := lt_trans (by rw [syncCritK2_def]; positivity) hK₂
  obtain ⟨hα, hcrit, hforw⟩ := sync_alpha_identities hJ
  exact sqRational_two_coexist_iff (syncBranchMinus J K₁ K₂) (syncBranchPlus J K₁ K₂)
    (sync_sqRational_iff hJpos) hα one_pos one_pos hcrit hforw (sync_back_ident J K₂) hK₂
    (by simp [syncBranchMinus_def, syncBranchRadicandMinus_eq_rationalRoot hJpos.ne' hK₂_pos.ne'])
    (by simp [syncBranchPlus_def, syncBranchRadicandPlus_eq_rationalRoot hJpos.ne' hK₂_pos.ne'])
/-- **Supercritical sync existence and uniqueness**: for $J > 2$, $K_2 > 0$, and $K_1 > K_1^f$,
`syncBranchPlus J K₁ K₂` is the unique solution. -/
theorem existsUnique_isNonidenticalSyncOrderParam_of_forward {J K₁ K₂ : ℝ}
    (hJ : 2 < J) (hK₂ : 0 < K₂) (hK₁ : syncForwardK1 J < K₁) :
    IsNonidenticalSyncOrderParam J K₁ K₂ (syncBranchPlus J K₁ K₂) ∧
      ∃! S : ℝ, IsNonidenticalSyncOrderParam J K₁ K₂ S := by
  have hJpos : 0 < J := by linarith
  obtain ⟨hα, _, hforw⟩ := sync_alpha_identities hJ
  exact sqRational_existsUnique_of_forward (syncBranchPlus J K₁ K₂) (sync_sqRational_iff hJpos)
    hα one_pos one_pos hforw hK₂ hK₁
    (by simp [syncBranchPlus_def, syncBranchRadicandPlus_eq_rationalRoot hJpos.ne' hK₂.ne'])
/-- Pairwise ($K_2 = 0$) nonidentical sync branch characterization. -/
theorem isNonidenticalSyncOrderParam_k2_zero_iff (J K₁ S : ℝ) :
    IsNonidenticalSyncOrderParam J K₁ 0 S ↔
      2 < J ∧ syncForwardK1 J < K₁ ∧ S = Real.sqrt (1 - 2 / J - 1 / K₁) := by
  rw [isNonidenticalSyncOrderParam_iff_rational]; simp only [zero_mul, add_zero]
  refine ⟨fun ⟨hJ, hS, hK₁, hsq⟩ ↦ ?_, fun ⟨h2J, hK₁, hS_eq⟩ ↦ ?_⟩
  · obtain ⟨hα, hp, hS_eq⟩ := (sqRational_q_zero_iff one_pos).mp ⟨hS, hK₁, hsq⟩
    have h2J : 2 < J := by rwa [sub_pos, div_lt_one hJ] at hα
    exact ⟨h2J, by linarith [(sync_alpha_identities h2J).2.2], hS_eq⟩
  · obtain ⟨hα, _, hforw⟩ := sync_alpha_identities h2J
    exact ⟨by linarith, (sqRational_q_zero_iff one_pos).mpr ⟨hα, by linarith, hS_eq⟩⟩
/-- **Smooth sync transition below $K_2^c$**: when $J > 2$ and $0 < K_2 \le K_2^c$, no $K_1$
admits two distinct sync branches $S_1 \neq S_2$. -/
theorem not_exists_two_isNonidenticalSyncOrderParam_of_le_crit {J K₁ K₂ : ℝ}
    (hJ : 2 < J) (hK₂_pos : 0 < K₂) (hK₂ : K₂ ≤ syncCritK2 J) :
    ¬ ∃ S₁ S₂ : ℝ, S₁ ≠ S₂ ∧
      IsNonidenticalSyncOrderParam J K₁ K₂ S₁ ∧ IsNonidenticalSyncOrderParam J K₁ K₂ S₂ :=
  let ⟨hα, hcrit, _⟩ := sync_alpha_identities hJ
  sqRational_not_two_of_le_crit (sync_sqRational_iff (by linarith)) hα one_pos one_pos hcrit
    hK₂_pos hK₂
/-- **Sub-threshold sync nonexistence**: when $K_2 > 0$ and $K_1 < K_1^b$, no sync branch exists. -/
theorem not_exists_isNonidenticalSyncOrderParam_of_lt_backward {J K₁ K₂ : ℝ}
    (hK₂ : 0 < K₂) (hK₁ : K₁ < syncBackwardK1 J K₂) :
    ¬ ∃ S : ℝ, IsNonidenticalSyncOrderParam J K₁ K₂ S := fun ⟨S, hS⟩ ↦
  sqRational_not_exists_of_lt_backward (sync_sqRational_iff hS.1) one_pos one_pos
    (sync_back_ident J K₂) hK₂ hK₁ ⟨S, hS⟩

end SyncState

/-! ### 2. Nonidentical Thin Phase Wave State -/

section ThinWaveState

/-- Thin phase-wave Ott–Antonsen amplitude $\alpha_x(u, v, w)$ for $(S, 0, S, 0)$. -/
noncomputable def thinWaveOAAlphaX (J K₁ K₂ S u v w : ℝ) : ℂ :=
  Dynamics.ottAntonsenRoot (((1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) + 1 / J) * u +
    (1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) - 1 / J) * v +
    (2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) * w) / S)
/-- Thin phase-wave Ott–Antonsen amplitude $\alpha_y(u, v, w)$ swapping $u$ and $v$. -/
noncomputable def thinWaveOAAlphaY (J K₁ K₂ S u v w : ℝ) : ℂ :=
  Dynamics.ottAntonsenRoot (((1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) + 1 / J) * v +
    (1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) - 1 / J) * u +
    (2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) * w) / S)
theorem thinWaveOAAlphaX_def (J K₁ K₂ S u v w : ℝ) : thinWaveOAAlphaX J K₁ K₂ S u v w =
    Dynamics.ottAntonsenRoot (((1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) + 1 / J) * u +
      (1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) - 1 / J) * v +
      (2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) * w) / S) := rfl
theorem thinWaveOAAlphaY_def (J K₁ K₂ S u v w : ℝ) : thinWaveOAAlphaY J K₁ K₂ S u v w =
    Dynamics.ottAntonsenRoot (((1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) + 1 / J) * v +
      (1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) - 1 / J) * u +
      (2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) * w) / S) := rfl

/-- When the $y_+$ thin-wave detuning is locked, $\dot{\alpha}_x = 0$ at $(S, S^2, 0, 0, S, S^2, 0,
0)$ for **all** $(\beta_x, \beta_y) \in \mathbb{C}^2$. -/
theorem oaVelAlphaX_thinWaveOA_eq_zero {J K₁ K₂ S u v w : ℝ}
    (hJ : 0 < J) (hS : 0 < S) (hD : 0 < J + 2 * K₁ + 2 * K₂ * S ^ 2)
    (hy : |((1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) + 1 / J) * v +
      (1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) - 1 / J) * u +
      (2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) * w) / S| ≤ 1) (βx βy : ℂ) :
    oaVelAlphaX J K₁ K₂ (u + w) (S : ℂ) ((S : ℂ) ^ 2) 0 0 (S : ℂ) ((S : ℂ) ^ 2) 0 0
      (thinWaveOAAlphaX J K₁ K₂ S u v w) βx (thinWaveOAAlphaY J K₁ K₂ S u v w) βy = 0 := by
  set D := J + 2 * K₁ + 2 * K₂ * S ^ 2; set M := ((J + K₁ + K₂ * S ^ 2) / 2) * S
  have hM : M ≠ 0 := mul_ne_zero (by linarith) hS.ne'
  set ax := ((1 / D + 1 / J) * u + (1 / D - 1 / J) * v + (2 / D) * w) / S
  set ay := ((1 / D + 1 / J) * v + (1 / D - 1 / J) * u + (2 / D) * w) / S
  have hric := Dynamics.ottAntonsenRoot_riccati (ν := M * ax) (M := M) hM
  rw [mul_div_cancel_left₀ ax hM] at hric
  have hay_im : (thinWaveOAAlphaY J K₁ K₂ S u v w).im = -ay :=
    Dynamics.im_ottAntonsenRoot_of_abs_le_one hy
  have hfreq : M * ax = u + w - ((K₁ + K₂ * S ^ 2) / 2 * S) * ay := by
    dsimp only [M, ax, ay]; field_simp [hJ.ne', hS.ne', hD.ne']; dsimp only [D]; ring
  simp only [oaVelAlphaX_def, oaCouplingHPlus_ofReal_sq, oaCouplingHMinus_zero_left,
    oaCouplingG_ofReal_sq, oaCouplingG_zero_left, star_zero, zero_mul, sub_zero, add_zero, mul_zero,
    star_ofReal_eq]
  have hsub : (((K₁ + K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * star (thinWaveOAAlphaY J K₁ K₂ S u v w) -
      (((K₁ + K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * thinWaveOAAlphaY J K₁ K₂ S u v w =
      (((K₁ + K₂ * S ^ 2) / 2 * S : ℝ) : ℂ) * (-2 * Complex.I * (-ay : ℂ)) := by
    rw [← mul_sub, star_sub_self_eq_neg_two_I_im, hay_im, Complex.ofReal_neg]
  rw [hsub, thinWaveOAAlphaX_def]
  change -Complex.I * ((u + w : ℝ) : ℂ) * Dynamics.ottAntonsenRoot ax +
    1 / 2 * ((M : ℂ) - (M : ℂ) * Dynamics.ottAntonsenRoot ax ^ 2) + _ = 0
  rw [hfreq] at hric; push_cast at hric ⊢; linear_combination hric
/-- When the $x_+$ thin-wave detuning is locked, $\dot{\alpha}_y = 0$ at $(S, S^2, 0, 0, S, S^2, 0,
0)$ for **all** $(\beta_x, \beta_y) \in \mathbb{C}^2$. -/
theorem oaVelAlphaY_thinWaveOA_eq_zero {J K₁ K₂ S u v w : ℝ}
    (hJ : 0 < J) (hS : 0 < S) (hD : 0 < J + 2 * K₁ + 2 * K₂ * S ^ 2)
    (hx : |((1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) + 1 / J) * u +
      (1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) - 1 / J) * v +
      (2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) * w) / S| ≤ 1) (βx βy : ℂ) :
    oaVelAlphaY J K₁ K₂ (v + w) (S : ℂ) ((S : ℂ) ^ 2) 0 0 (S : ℂ) ((S : ℂ) ^ 2) 0 0
      (thinWaveOAAlphaX J K₁ K₂ S u v w) βx (thinWaveOAAlphaY J K₁ K₂ S u v w) βy = 0 := by
  have heq : oaVelAlphaY J K₁ K₂ (v + w) (S : ℂ) ((S : ℂ) ^ 2) 0 0 (S : ℂ) ((S : ℂ) ^ 2) 0 0
      (thinWaveOAAlphaX J K₁ K₂ S u v w) βx (thinWaveOAAlphaY J K₁ K₂ S u v w) βy =
    oaVelAlphaX J K₁ K₂ (v + w) (S : ℂ) ((S : ℂ) ^ 2) 0 0 (S : ℂ) ((S : ℂ) ^ 2) 0 0
      (thinWaveOAAlphaX J K₁ K₂ S v u w) βy (thinWaveOAAlphaY J K₁ K₂ S v u w) βx := by
    rw [oaVelAlphaY_def, oaVelAlphaX_def]; rfl
  rw [heq]; exact oaVelAlphaX_thinWaveOA_eq_zero hJ hS hD hx βy βx

/-- Exact 3D Lorentzian expectation of $\overline{\alpha_x(u, v, w)}$ in the thin phase wave. -/
theorem integral_star_thinWaveOAAlphaX_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (J K₁ K₂ S : ℝ) :
    ∫ p, star (thinWaveOAAlphaX J K₁ K₂ S p.1 p.2.1 p.2.2) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap
        (|(1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) + 1 / J) / S| * Δu +
          |(1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) - 1 / J) / S| * Δv +
          |(2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) / S| * Δw) : ℂ) :=
  integral_ottAntonsen_lor3D_of_eq Δu Δv Δw (fun _ ↦ by ring) rfl
/-- Unit-width 3D Lorentzian expectation of $\overline{\alpha_x}$ when $K_1 + K_2 S^2 \ge 0$. -/
theorem integral_star_thinWaveOAAlphaX_standardLorentzian3DMeasure
    {J K₁ K₂ S : ℝ} (hJ : 0 < J) (hS : 0 < S) (hK : 0 ≤ K₁ + K₂ * S ^ 2) :
    ∫ p, star (thinWaveOAAlphaX J K₁ K₂ S p.1 p.2.1 p.2.2) ∂standardLorentzian3DMeasure =
      (Dynamics.lorentzianOrderMap ((2 / J + 2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) / S) : ℂ) := by
  have hD : 0 < J + 2 * K₁ + 2 * K₂ * S ^ 2 := by linarith
  have hle : 1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) ≤ 1 / J := one_div_le_one_div_of_le hJ (by linarith)
  rw [standardLorentzian3DMeasure_def, integral_star_thinWaveOAAlphaX_lorentzian3DMeasure]
  congr 2; push_cast
  rw [abs_of_pos (by positivity),
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le),
    abs_of_pos (by positivity)]; ring
/-- Unit-width 3D Lorentzian expectation of $\overline{\alpha_x}$ when $K_1 + K_2 S^2 < 0$. -/
theorem integral_star_thinWaveOAAlphaX_repulsive
    {J K₁ K₂ S : ℝ} (hJ : 0 < J) (hS : 0 < S) (hD : 0 < J + 2 * K₁ + 2 * K₂ * S ^ 2)
    (hK : K₁ + K₂ * S ^ 2 < 0) :
    ∫ p, star (thinWaveOAAlphaX J K₁ K₂ S p.1 p.2.1 p.2.2) ∂standardLorentzian3DMeasure =
      (Dynamics.lorentzianOrderMap ((4 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) / S) : ℂ) := by
  have hlt : 1 / J < 1 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) := one_div_lt_one_div_of_lt hD (by linarith)
  rw [standardLorentzian3DMeasure_def, integral_star_thinWaveOAAlphaX_lorentzian3DMeasure]
  congr 2; push_cast
  rw [abs_of_pos (by positivity), abs_of_pos (div_pos (by linarith) hS),
    abs_of_pos (by positivity)]; ring
/-- Erratum counterexample for the thin-wave integral when $K_1 + K_2 S^2 < 0$: at
$(20, -6, 0, 1)$, the integral equals $\mathcal{L}(1/2) \neq \mathcal{L}(7/20)$. -/
theorem thinWaveOA_repulsive_integral_erratum_counterexample :
    let J : ℝ := 20; let K₁ : ℝ := -6; let K₂ : ℝ := 0; let S : ℝ := 1
    0 < J + 2 * K₁ + 2 * K₂ * S ^ 2 ∧ K₁ + K₂ * S ^ 2 < 0 ∧
      ∫ p, star (thinWaveOAAlphaX J K₁ K₂ S p.1 p.2.1 p.2.2) ∂standardLorentzian3DMeasure =
        (Dynamics.lorentzianOrderMap (1 / 2) : ℂ) ∧
      ∫ p, star (thinWaveOAAlphaX J K₁ K₂ S p.1 p.2.1 p.2.2) ∂standardLorentzian3DMeasure ≠
        (Dynamics.lorentzianOrderMap ((2 / J + 2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) / S) : ℂ) := by
  dsimp only
  have hint := integral_star_thinWaveOAAlphaX_repulsive
    (J := 20) (K₁ := -6) (K₂ := 0) (S := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (4 / (20 + 2 * (-6 : ℝ) + 2 * 0 * 1 ^ 2)) / 1 = 1 / 2 by norm_num] at hint
  refine ⟨by norm_num, by norm_num, hint, ?_⟩
  rw [hint, show (2 / (20 : ℝ) + 2 / (20 + 2 * (-6) + 2 * 0 * 1 ^ 2)) / 1 = 7 / 20 by norm_num]
  intro heq; linarith [Dynamics.strictAnti_lorentzianOrderMap (by norm_num : (7 / 20 : ℝ) < 1 / 2),
    Complex.ofReal_inj.mp heq]

/-- Self-consistent order-parameter predicate for the nonidentical thin phase wave state. -/
def IsNonidenticalThinWaveOrderParam (J K₁ K₂ S : ℝ) : Prop :=
  0 < J ∧ 0 < S ∧ 0 < J + 2 * K₁ + 2 * K₂ * S ^ 2 ∧
    S = Dynamics.lorentzianOrderMap ((2 / J + 2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) / S)
@[simp, grind =] theorem isNonidenticalThinWaveOrderParam_iff (J K₁ K₂ S : ℝ) :
    IsNonidenticalThinWaveOrderParam J K₁ K₂ S ↔
      0 < J ∧ 0 < S ∧ 0 < J + 2 * K₁ + 2 * K₂ * S ^ 2 ∧
        S = Dynamics.lorentzianOrderMap ((2 / J + 2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) / S) := Iff.rfl
/-- Every nonidentical thin phase-wave solution satisfies $0 < S < 1$ and realizes
`IsThinPhaseWaveOrderParams S 0 S 0`. -/
theorem IsNonidenticalThinWaveOrderParam.lt_one_and_orderParams {J K₁ K₂ S : ℝ}
    (h : IsNonidenticalThinWaveOrderParam J K₁ K₂ S) :
    S < 1 ∧ IsThinPhaseWaveOrderParams S 0 S 0 := by
  rcases h with ⟨hJ, hS, hD, hEq⟩
  exact ⟨hEq ▸ lorentzianOrderMap_lt_one_of_pos (by positivity),
    S, hS, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
/-- Equivalent rational equation $S^2 = (1 - 4 / J) - 4 / (J + 2 K_1 + 2 K_2 S^2)$. -/
theorem isNonidenticalThinWaveOrderParam_iff_rational (J K₁ K₂ S : ℝ) :
    IsNonidenticalThinWaveOrderParam J K₁ K₂ S ↔
      0 < J ∧ 0 < S ∧ 0 < J + 2 * K₁ + 2 * K₂ * S ^ 2 ∧
        S ^ 2 = (1 - 4 / J) - 4 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) := by
  rw [isNonidenticalThinWaveOrderParam_iff]
  refine and_congr_right fun hJ ↦ and_congr_right fun hS ↦ and_congr_right fun hD ↦ ?_
  rw [Dynamics.eq_lorentzianOrderMap_div_iff hS (by positivity),
    show 1 - 2 * (2 / J + 2 / (J + 2 * K₁ + 2 * K₂ * S ^ 2)) =
      (1 - 4 / J) - 4 / (J + 2 * K₁ + 2 * K₂ * S ^ 2) by field_simp [hJ.ne', hD.ne']; ring]
/-- Positive and negative witnesses showing `IsNonidenticalThinWaveOrderParam` is nontrivial. -/
theorem exists_isNonidenticalThinWaveOrderParam_and_not :
    (∃ S : ℝ, IsNonidenticalThinWaveOrderParam 8 4 0 S) ∧
      (∃ S : ℝ, ¬ IsNonidenticalThinWaveOrderParam 8 4 0 S) :=
  ⟨⟨1 / 2, by rw [isNonidenticalThinWaveOrderParam_iff_rational]; norm_num⟩,
    ⟨0, fun h ↦ by linarith [h.2.1]⟩⟩
/-- **Omitted $4 < J$ threshold**: for $J \le 4$, no nonidentical thin phase-wave branch exists. -/
theorem not_isNonidenticalThinWaveOrderParam_of_le_four {J K₁ K₂ S : ℝ} (hJ : J ≤ 4) :
    ¬ IsNonidenticalThinWaveOrderParam J K₁ K₂ S := by
  rw [isNonidenticalThinWaveOrderParam_iff_rational]; rintro ⟨hJpos, hS, hD, heq⟩
  linarith [(one_le_div hJpos).mpr hJ, div_pos (by norm_num : (0 : ℝ) < 4) hD, sq_pos_of_pos hS]

/-- Erratum counterexample: for $0 < J < 4$ and $K_2 \ge 2 J^2 / (J - 4)^2$, no $K_1 \in \mathbb{R}$
yields two distinct positive roots in $S^2$. -/
theorem thinWave_branches_le_four_erratum_counterexample {J K₁ K₂ : ℝ}
    (hJ₀ : 0 < J) (hJ₄ : J < 4) (hK₂ : 2 * J ^ 2 / (J - 4) ^ 2 ≤ K₂) :
    ¬ ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ ≠ x₂ ∧
      (2 * K₂) * x₁ ^ 2 + (J + 2 * K₁ - (1 - 4 / J) * (2 * K₂)) * x₁ +
        (4 - (1 - 4 / J) * (J + 2 * K₁)) = 0 ∧
      (2 * K₂) * x₂ ^ 2 + (J + 2 * K₁ - (1 - 4 / J) * (2 * K₂)) * x₂ +
        (4 - (1 - 4 / J) * (J + 2 * K₁)) = 0 := by
  have heq : (4 : ℝ) / (1 - 4 / J) ^ 2 = 2 * (2 * J ^ 2 / (J - 4) ^ 2) := by
    field_simp [hJ₀.ne', sub_ne_zero.mpr hJ₄.ne]; ring
  exact Dynamics.not_exists_two_pos_roots_quadratic_of_neg
    (sub_neg.mpr ((one_lt_div hJ₀).mpr hJ₄)) (by norm_num) (by linarith)

/-- Discriminant polynomial $A$ of the nonidentical thin phase-wave order-parameter equation. -/
noncomputable def thinWaveOADiscriminant (J K₁ K₂ : ℝ) : ℝ :=
  4 * (J - 4) ^ 2 * K₂ ^ 2 / J ^ 2 + 8 * (J - 4) * K₁ * K₂ / J + (J + 2 * K₁) ^ 2 +
    4 * (J - 12) * K₂
/-- Squared-amplitude radicand ($S_-^2$) of the unstable (`-`) thin phase-wave branch. -/
noncomputable def thinWaveBranchRadicandMinus (J K₁ K₂ : ℝ) : ℝ :=
  ((-Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2) / 4
/-- Squared-amplitude radicand ($S_+^2$) of the stable (`+`) thin phase-wave branch. -/
noncomputable def thinWaveBranchRadicandPlus (J K₁ K₂ : ℝ) : ℝ :=
  ((Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2) / 4
/-- Unstable (`-`) nonidentical thin phase-wave branch $S_-$. -/
noncomputable def thinWaveBranchMinus (J K₁ K₂ : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt ((-Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2)
/-- Stable (`+`) nonidentical thin phase-wave branch $S_+$. -/
noncomputable def thinWaveBranchPlus (J K₁ K₂ : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt ((Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2)
/-- Critical triadic coupling $K_2^c = 2 J^2 / (J - 4)^2$ for thin phase-wave bistability. -/
noncomputable def thinWaveCritK2 (J : ℝ) : ℝ := 2 * J ^ 2 / (J - 4) ^ 2
/-- Forward bifurcation threshold $K_1^f = J (8 - J) / (2 (J - 4))$ of the thin phase wave. -/
noncomputable def thinWaveForwardK1 (J : ℝ) : ℝ := J * (8 - J) / (2 * (J - 4))
/-- Backward saddle-node threshold $K_1^b = 4 K_2 / J - J / 2 - K_2 + 2\sqrt{2 K_2}$. -/
noncomputable def thinWaveBackwardK1 (J K₂ : ℝ) : ℝ :=
  4 * K₂ / J - J / 2 - K₂ + 2 * Real.sqrt (2 * K₂)
theorem thinWaveOADiscriminant_def (J K₁ K₂ : ℝ) : thinWaveOADiscriminant J K₁ K₂ =
    4 * (J - 4) ^ 2 * K₂ ^ 2 / J ^ 2 + 8 * (J - 4) * K₁ * K₂ / J + (J + 2 * K₁) ^ 2 +
      4 * (J - 12) * K₂ := rfl
theorem thinWaveBranchRadicandMinus_def (J K₁ K₂ : ℝ) : thinWaveBranchRadicandMinus J K₁ K₂ =
    ((-Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2) / 4 := rfl
theorem thinWaveBranchRadicandPlus_def (J K₁ K₂ : ℝ) : thinWaveBranchRadicandPlus J K₁ K₂ =
    ((Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2) / 4 := rfl
theorem thinWaveBranchMinus_def (J K₁ K₂ : ℝ) : thinWaveBranchMinus J K₁ K₂ = (1 / 2) *
    Real.sqrt ((-Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2) := rfl
theorem thinWaveBranchPlus_def (J K₁ K₂ : ℝ) : thinWaveBranchPlus J K₁ K₂ = (1 / 2) *
    Real.sqrt ((Real.sqrt (thinWaveOADiscriminant J K₁ K₂) - J - 2 * K₁) / K₂ - 8 / J + 2) := rfl
theorem thinWaveCritK2_def (J : ℝ) : thinWaveCritK2 J = 2 * J ^ 2 / (J - 4) ^ 2 := rfl
theorem thinWaveForwardK1_def (J : ℝ) : thinWaveForwardK1 J = J * (8 - J) / (2 * (J - 4)) := rfl
theorem thinWaveBackwardK1_def (J K₂ : ℝ) :
    thinWaveBackwardK1 J K₂ = 4 * K₂ / J - J / 2 - K₂ + 2 * Real.sqrt (2 * K₂) := rfl

private lemma half_mul_sqrt_eq_sqrt_div_four (x : ℝ) :
    (1 / 2) * Real.sqrt x = Real.sqrt (x / 4) := by
  by_cases hx : 0 ≤ x
  · rw [Real.sqrt_div hx 4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.sqrt_eq_zero_of_nonpos (by linarith),
      mul_zero]

/-- For $J \neq 4$, $J^2 + 2 J K_1 - 8 J - 8 K_1 = 0 \iff K_1 = \mathrm{thinWaveForwardK1}(J)$. -/
theorem thinWave_forward_poly_eq_zero_iff {J K₁ : ℝ} (hJ : J ≠ 4) :
    J ^ 2 + 2 * J * K₁ - 8 * J - 8 * K₁ = 0 ↔ K₁ = thinWaveForwardK1 J := by
  rw [thinWaveForwardK1_def, eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hJ))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Exact bridge from `thinWaveBranchRadicandMinus` to `Dynamics.rationalSelfConsistentRootMinus`.
-/
theorem thinWaveBranchRadicandMinus_eq_rationalRoot {J K₁ K₂ : ℝ} (hJ : J ≠ 0) (hK₂ : K₂ ≠ 0) :
    thinWaveBranchRadicandMinus J K₁ K₂ =
      Dynamics.rationalSelfConsistentRootMinus (1 - 4 / J) 4 (J + 2 * K₁) (2 * K₂) := by
  rw [thinWaveBranchRadicandMinus_def, Dynamics.rationalSelfConsistentRootMinus_def,
    thinWaveOADiscriminant_def, show 4 * (J - 4) ^ 2 * K₂ ^ 2 / J ^ 2 + 8 * (J - 4) * K₁ * K₂ / J +
      (J + 2 * K₁) ^ 2 + 4 * (J - 12) * K₂ =
      (J + 2 * K₁ + (1 - 4 / J) * (2 * K₂)) ^ 2 - 4 * (2 * K₂) * 4 by field_simp [hJ]; ring]
  field_simp [hJ, hK₂]; ring
/-- Exact bridge from `thinWaveBranchRadicandPlus` to `Dynamics.rationalSelfConsistentRootPlus`. -/
theorem thinWaveBranchRadicandPlus_eq_rationalRoot {J K₁ K₂ : ℝ} (hJ : J ≠ 0) (hK₂ : K₂ ≠ 0) :
    thinWaveBranchRadicandPlus J K₁ K₂ =
      Dynamics.rationalSelfConsistentRootPlus (1 - 4 / J) 4 (J + 2 * K₁) (2 * K₂) := by
  rw [thinWaveBranchRadicandPlus_def, Dynamics.rationalSelfConsistentRootPlus_def,
    thinWaveOADiscriminant_def, show 4 * (J - 4) ^ 2 * K₂ ^ 2 / J ^ 2 + 8 * (J - 4) * K₁ * K₂ / J +
      (J + 2 * K₁) ^ 2 + 4 * (J - 12) * K₂ =
      (J + 2 * K₁ + (1 - 4 / J) * (2 * K₂)) ^ 2 - 4 * (2 * K₂) * 4 by field_simp [hJ]; ring]
  field_simp [hJ, hK₂]; ring

private lemma thinWave_alpha_identities {J : ℝ} (hJ : 4 < J) :
    0 < 1 - 4 / J ∧ (4 : ℝ) / (1 - 4 / J) ^ 2 = 2 * thinWaveCritK2 J ∧
      (4 : ℝ) / (1 - 4 / J) = J + 2 * thinWaveForwardK1 J := by
  have hJm4 : 0 < J - 4 := sub_pos.mpr hJ; have hJpos : 0 < J := by linarith
  refine ⟨by rw [sub_pos, div_lt_one hJpos]; exact hJ, ?_, ?_⟩
  · rw [thinWaveCritK2_def]; field_simp [hJpos.ne', hJm4.ne']; ring
  · rw [thinWaveForwardK1_def]; field_simp [hJpos.ne', hJm4.ne']; ring
private lemma thinWave_backward_ident (J K₂ : ℝ) :
    -(1 - 4 / J) * (2 * K₂) + 2 * Real.sqrt ((2 * K₂) * 4) = J + 2 * thinWaveBackwardK1 J K₂ := by
  rw [show (2 * K₂) * 4 = (2 * K₂) * 2 ^ 2 by ring, Real.sqrt_mul' _ (by positivity),
    Real.sqrt_sq (by norm_num), thinWaveBackwardK1_def]; ring
private lemma thinWave_sqRational_iff {J K₁ K₂ : ℝ} (hJ : 0 < J) :
    SqRatSpec (IsNonidenticalThinWaveOrderParam J K₁ K₂) (1 - 4 / J) 4 J 2 K₁ K₂ := fun S ↦ by
  rw [isNonidenticalThinWaveOrderParam_iff_rational]
  simp only [add_assoc, mul_assoc]; exact and_iff_right hJ

/-- Above $K_2^c$ (for $J > 4$), the backward thin-wave threshold lies strictly below $K_1^f$. -/
theorem thinWaveBackwardK1_lt_thinWaveForwardK1 {J K₂ : ℝ}
    (hJ : 4 < J) (hK₂ : thinWaveCritK2 J < K₂) : thinWaveBackwardK1 J K₂ < thinWaveForwardK1 J :=
  let ⟨hα, hcrit, hforw⟩ := thinWave_alpha_identities hJ
  sqRational_backward_lt_forward hα (by norm_num) two_pos hcrit hforw
    (thinWave_backward_ident J K₂) hK₂
/-- At $K_2 = K_2^c$ (for $J > 4$), the backward and forward thin-wave thresholds coincide. -/
theorem thinWaveBackwardK1_eq_thinWaveForwardK1_crit {J : ℝ} (hJ : 4 < J) :
    thinWaveBackwardK1 J (thinWaveCritK2 J) = thinWaveForwardK1 J :=
  let ⟨hα, hcrit, hforw⟩ := thinWave_alpha_identities hJ
  sqRational_backward_eq_forward_crit hα (by norm_num) two_pos hcrit hforw
    (thinWave_backward_ident J _)
/-- **Sharp thin phase-wave two-branch coexistence**: for $J > 4$ and $K_2 > K_2^c$, both branches
are strictly ordered positive solutions iff $K_1 \in (K_1^b, K_1^f)$, exhausting all solutions. -/
theorem thinWaveBranch_two_coexist_iff {J K₁ K₂ : ℝ} (hJ : 4 < J) (hK₂ : thinWaveCritK2 J < K₂) :
    ((0 < thinWaveBranchMinus J K₁ K₂ ∧ thinWaveBranchMinus J K₁ K₂ < thinWaveBranchPlus J K₁ K₂ ∧
        IsNonidenticalThinWaveOrderParam J K₁ K₂ (thinWaveBranchMinus J K₁ K₂) ∧
        IsNonidenticalThinWaveOrderParam J K₁ K₂ (thinWaveBranchPlus J K₁ K₂)) ↔
      (thinWaveBackwardK1 J K₂ < K₁ ∧ K₁ < thinWaveForwardK1 J)) ∧
    (thinWaveBackwardK1 J K₂ < K₁ → K₁ < thinWaveForwardK1 J → ∀ S : ℝ,
      IsNonidenticalThinWaveOrderParam J K₁ K₂ S →
        S = thinWaveBranchMinus J K₁ K₂ ∨ S = thinWaveBranchPlus J K₁ K₂) := by
  have hJpos : 0 < J := by linarith
  have hK₂_pos : 0 < K₂ := lt_trans (by rw [thinWaveCritK2_def]; positivity) hK₂
  obtain ⟨hα, hcrit, hforw⟩ := thinWave_alpha_identities hJ
  exact sqRational_two_coexist_iff (thinWaveBranchMinus J K₁ K₂) (thinWaveBranchPlus J K₁ K₂)
    (thinWave_sqRational_iff hJpos) hα (by norm_num) two_pos hcrit hforw
    (thinWave_backward_ident J K₂) hK₂
    (by rw [thinWaveBranchMinus_def, half_mul_sqrt_eq_sqrt_div_four,
          ← thinWaveBranchRadicandMinus_def,
          thinWaveBranchRadicandMinus_eq_rationalRoot hJpos.ne' hK₂_pos.ne'])
    (by rw [thinWaveBranchPlus_def, half_mul_sqrt_eq_sqrt_div_four,
          ← thinWaveBranchRadicandPlus_def,
          thinWaveBranchRadicandPlus_eq_rationalRoot hJpos.ne' hK₂_pos.ne'])
/-- **Supercritical thin phase-wave existence and uniqueness**: for $J > 4$, $K_2 > 0$, and
$K_1 > K_1^f$, `thinWaveBranchPlus J K₁ K₂` is the unique solution. -/
theorem existsUnique_isNonidenticalThinWaveOrderParam_of_forward {J K₁ K₂ : ℝ}
    (hJ : 4 < J) (hK₂ : 0 < K₂) (hK₁ : thinWaveForwardK1 J < K₁) :
    IsNonidenticalThinWaveOrderParam J K₁ K₂ (thinWaveBranchPlus J K₁ K₂) ∧
      ∃! S : ℝ, IsNonidenticalThinWaveOrderParam J K₁ K₂ S := by
  have hJpos : 0 < J := by linarith
  obtain ⟨hα, _, hforw⟩ := thinWave_alpha_identities hJ
  exact sqRational_existsUnique_of_forward (thinWaveBranchPlus J K₁ K₂)
    (thinWave_sqRational_iff hJpos) hα (by norm_num) two_pos hforw hK₂ hK₁
    (by rw [thinWaveBranchPlus_def, half_mul_sqrt_eq_sqrt_div_four,
          ← thinWaveBranchRadicandPlus_def,
          thinWaveBranchRadicandPlus_eq_rationalRoot hJpos.ne' hK₂.ne'])
/-- Pairwise ($K_2 = 0$) nonidentical thin phase-wave branch characterization. -/
theorem isNonidenticalThinWaveOrderParam_k2_zero_iff (J K₁ S : ℝ) :
    IsNonidenticalThinWaveOrderParam J K₁ 0 S ↔
      4 < J ∧ thinWaveForwardK1 J < K₁ ∧ S = Real.sqrt (1 - 4 / J - 4 / (J + 2 * K₁)) := by
  rw [isNonidenticalThinWaveOrderParam_iff_rational]; simp only [mul_zero, zero_mul, add_zero]
  refine ⟨fun ⟨hJ, hS, hD, hsq⟩ ↦ ?_, fun ⟨h4J, hK₁, hS_eq⟩ ↦ ?_⟩
  · obtain ⟨hα, hp, hS_eq⟩ := (sqRational_q_zero_iff (by norm_num : (0 : ℝ) < 4)).mp ⟨hS, hD, hsq⟩
    have h4J : 4 < J := by rwa [sub_pos, div_lt_one hJ] at hα
    exact ⟨h4J, by linarith [(thinWave_alpha_identities h4J).2.2], hS_eq⟩
  · obtain ⟨hα, _, hforw⟩ := thinWave_alpha_identities h4J
    exact ⟨by linarith, (sqRational_q_zero_iff (by norm_num : (0 : ℝ) < 4)).mpr
      ⟨hα, by linarith, hS_eq⟩⟩
/-- **Smooth thin-wave transition below $K_2^c$**: when $J > 4$ and $0 < K_2 \le K_2^c$, no $K_1$
admits two distinct thin-wave branches $S_1 \neq S_2$. -/
theorem not_exists_two_isNonidenticalThinWaveOrderParam_of_le_crit {J K₁ K₂ : ℝ}
    (hJ : 4 < J) (hK₂_pos : 0 < K₂) (hK₂ : K₂ ≤ thinWaveCritK2 J) :
    ¬ ∃ S₁ S₂ : ℝ, S₁ ≠ S₂ ∧
      IsNonidenticalThinWaveOrderParam J K₁ K₂ S₁ ∧
        IsNonidenticalThinWaveOrderParam J K₁ K₂ S₂ :=
  let ⟨hα, hcrit, _⟩ := thinWave_alpha_identities hJ
  sqRational_not_two_of_le_crit (thinWave_sqRational_iff (by linarith)) hα
    (by norm_num) two_pos hcrit hK₂_pos hK₂
/-- Sub-threshold thin-wave nonexistence: when $K_2 > 0$ and $K_1 < K_1^b$, no branch exists. -/
theorem not_exists_isNonidenticalThinWaveOrderParam_of_lt_backward {J K₁ K₂ : ℝ}
    (hK₂ : 0 < K₂) (hK₁ : K₁ < thinWaveBackwardK1 J K₂) :
    ¬ ∃ S : ℝ, IsNonidenticalThinWaveOrderParam J K₁ K₂ S := fun ⟨S, hS⟩ ↦
  sqRational_not_exists_of_lt_backward (thinWave_sqRational_iff hS.1)
    (by norm_num) two_pos (thinWave_backward_ident J K₂) hK₂ hK₁ ⟨S, hS⟩

end ThinWaveState

/-! ### 3. Nonidentical Thick Phase Wave State -/

section ThickWaveState

/-- Thick phase-wave Ott–Antonsen amplitude $\alpha_x(u, w)$ for $(S, 0, 0, 0)$. -/
noncomputable def thickWaveOAAlphaX (J K₁ K₂ S u w : ℝ) : ℂ :=
  Dynamics.ottAntonsenRoot ((u + w) / (((J + K₁ + K₂ * S ^ 2) / 2) * S))
theorem thickWaveOAAlphaX_def (J K₁ K₂ S u w : ℝ) : thickWaveOAAlphaX J K₁ K₂ S u w =
    Dynamics.ottAntonsenRoot ((u + w) / (((J + K₁ + K₂ * S ^ 2) / 2) * S)) := rfl

/-- **Unconditional thick phase-wave OA equilibrium**: for **all** $(u, w) \in \mathbb{R}^2$ (locked
and unlocked) and **all** $(\beta_x, \alpha_y, \beta_y) \in \mathbb{C}^3$, whenever $S > 0$ and
$J + K_1 + K_2 S^2 > 0$, `oaVelAlphaX` vanishes identically on `thickWaveOAAlphaX`. -/
theorem oaVelAlphaX_thickWaveOA_eq_zero {J K₁ K₂ S : ℝ}
    (hS : 0 < S) (hD : 0 < J + K₁ + K₂ * S ^ 2) (u w : ℝ) (βx αy βy : ℂ) :
    oaVelAlphaX J K₁ K₂ (u + w) (S : ℂ) ((S : ℂ) ^ 2) 0 0 0 0 0 0
      (thickWaveOAAlphaX J K₁ K₂ S u w) βx αy βy = 0 := by
  set M := ((J + K₁ + K₂ * S ^ 2) / 2) * S
  have hM : M ≠ 0 := mul_ne_zero (by linarith) hS.ne'
  have hric := Dynamics.ottAntonsenRoot_riccati (ν := u + w) (M := M) hM
  simp only [oaVelAlphaX_def, oaCouplingHPlus_ofReal_sq, oaCouplingHMinus_zero_left,
    oaCouplingG_zero_left, star_zero, zero_mul, sub_zero, add_zero, mul_zero, star_ofReal_eq,
    thickWaveOAAlphaX_def]
  change -Complex.I * ((u + w : ℝ) : ℂ) * Dynamics.ottAntonsenRoot ((u + w) / M) +
    1 / 2 * ((M : ℂ) - (M : ℂ) * Dynamics.ottAntonsenRoot ((u + w) / M) ^ 2) = 0
  linear_combination hric

/-- Exact 3D Lorentzian expectation of $\overline{\alpha_x(u, w)}$ in the thick phase wave. -/
theorem integral_star_thickWaveOAAlphaX_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0)
    {J K₁ K₂ S : ℝ} (hS : 0 < S) (hD : 0 < J + K₁ + K₂ * S ^ 2) :
    ∫ p, star (thickWaveOAAlphaX J K₁ K₂ S p.1 p.2.2) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap
        ((2 * ((Δu : ℝ) + (Δw : ℝ))) / ((J + K₁ + K₂ * S ^ 2) * S)) : ℂ) :=
  integral_ottAntonsen_lor3D_of_eq Δu Δv Δw (a := 2 / ((J + K₁ + K₂ * S ^ 2) * S)) (b := 0)
    (d := 2 / ((J + K₁ + K₂ * S ^ 2) * S)) (fun _ ↦ by field_simp [hD.ne', hS.ne']; ring)
    (by rw [abs_of_pos (div_pos two_pos (mul_pos hD hS)), abs_zero]; ring)
/-- Unit-width 3D Lorentzian expectation of $\overline{\alpha_x(u, w)}$ in the thick phase wave. -/
theorem integral_star_thickWaveOAAlphaX_standardLorentzian3DMeasure
    {J K₁ K₂ S : ℝ} (hS : 0 < S) (hD : 0 < J + K₁ + K₂ * S ^ 2) :
    ∫ p, star (thickWaveOAAlphaX J K₁ K₂ S p.1 p.2.2) ∂standardLorentzian3DMeasure =
      (Dynamics.lorentzianOrderMap (4 / ((J + K₁ + K₂ * S ^ 2) * S)) : ℂ) := by
  rw [standardLorentzian3DMeasure_def,
    integral_star_thickWaveOAAlphaX_lorentzian3DMeasure _ _ _ hS hD]
  congr 2; push_cast; norm_num

/-- Self-consistent order-parameter predicate for the nonidentical thick phase wave state. -/
def IsNonidenticalThickWaveOrderParam (J K₁ K₂ S : ℝ) : Prop :=
  0 < S ∧ 0 < J + K₁ + K₂ * S ^ 2 ∧
    S = Dynamics.lorentzianOrderMap (4 / ((J + K₁ + K₂ * S ^ 2) * S))
@[simp, grind =] theorem isNonidenticalThickWaveOrderParam_iff (J K₁ K₂ S : ℝ) :
    IsNonidenticalThickWaveOrderParam J K₁ K₂ S ↔
      0 < S ∧ 0 < J + K₁ + K₂ * S ^ 2 ∧
        S = Dynamics.lorentzianOrderMap (4 / ((J + K₁ + K₂ * S ^ 2) * S)) := Iff.rfl
/-- Every nonidentical thick phase-wave solution satisfies $0 < S < 1$ and realizes
`IsThickPhaseWaveOrderParams S 0 0 0`. -/
theorem IsNonidenticalThickWaveOrderParam.lt_one_and_orderParams {J K₁ K₂ S : ℝ}
    (h : IsNonidenticalThickWaveOrderParam J K₁ K₂ S) :
    S < 1 ∧ IsThickPhaseWaveOrderParams S 0 0 0 := by
  rcases h with ⟨hS, hD, hEq⟩
  exact ⟨hEq ▸ lorentzianOrderMap_lt_one_of_pos (by positivity), S, hS, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
/-- Equivalent rational equation $S^2 = 1 - 8 / (J + K_1 + K_2 S^2)$. -/
theorem isNonidenticalThickWaveOrderParam_iff_rational (J K₁ K₂ S : ℝ) :
    IsNonidenticalThickWaveOrderParam J K₁ K₂ S ↔
      0 < S ∧ 0 < J + K₁ + K₂ * S ^ 2 ∧ S ^ 2 = 1 - 8 / (J + K₁ + K₂ * S ^ 2) := by
  rw [isNonidenticalThickWaveOrderParam_iff]
  refine and_congr_right fun hS ↦ and_congr_right fun hD ↦ ?_
  rw [show 4 / ((J + K₁ + K₂ * S ^ 2) * S) = (4 / (J + K₁ + K₂ * S ^ 2)) / S from (div_div ..).symm,
    Dynamics.eq_lorentzianOrderMap_div_iff hS (by positivity),
    show 1 - 2 * (4 / (J + K₁ + K₂ * S ^ 2)) = 1 - 8 / (J + K₁ + K₂ * S ^ 2) by ring]
/-- Positive and negative witnesses showing `IsNonidenticalThickWaveOrderParam` is nontrivial. -/
theorem exists_isNonidenticalThickWaveOrderParam_and_not :
    (∃ S : ℝ, IsNonidenticalThickWaveOrderParam 0 (32 / 3) 0 S) ∧
      (∃ S : ℝ, ¬ IsNonidenticalThickWaveOrderParam 0 (32 / 3) 0 S) :=
  ⟨⟨1 / 2, by rw [isNonidenticalThickWaveOrderParam_iff_rational]; norm_num⟩,
    ⟨0, fun h ↦ by linarith [h.1]⟩⟩

/-- Outer radicand of the unstable (`-`) thick phase-wave branch. -/
noncomputable def thickWaveBranchRadicandMinus (J K₁ K₂ : ℝ) : ℝ :=
  (-Real.sqrt ((J + K₁ + K₂) ^ 2 - 32 * K₂) - J - K₁ + K₂) / (2 * K₂)
/-- Outer radicand of the stable (`+`) thick phase-wave branch. -/
noncomputable def thickWaveBranchRadicandPlus (J K₁ K₂ : ℝ) : ℝ :=
  (Real.sqrt ((J + K₁ + K₂) ^ 2 - 32 * K₂) - J - K₁ + K₂) / (2 * K₂)
/-- Unstable (`-`) nonidentical thick phase-wave branch $S_-$. -/
noncomputable def thickWaveBranchMinus (J K₁ K₂ : ℝ) : ℝ :=
  Real.sqrt (thickWaveBranchRadicandMinus J K₁ K₂)
/-- Stable (`+`) nonidentical thick phase-wave branch $S_+$. -/
noncomputable def thickWaveBranchPlus (J K₁ K₂ : ℝ) : ℝ :=
  Real.sqrt (thickWaveBranchRadicandPlus J K₁ K₂)
/-- Critical triadic coupling $K_2^c = 8$ for thick phase-wave bistability. -/
def thickWaveCritK2 : ℝ := 8
/-- Forward bifurcation threshold $K_1^f = 8 - J$ ($J + K_1 = 8$) of the thick phase wave. -/
def thickWaveForwardK1 (J : ℝ) : ℝ := 8 - J
/-- Backward saddle-node threshold $K_1^b = -J - K_2 + 4\sqrt{2 K_2}$ of the thick phase wave. -/
noncomputable def thickWaveBackwardK1 (J K₂ : ℝ) : ℝ := -J - K₂ + 4 * Real.sqrt (2 * K₂)
theorem thickWaveBranchRadicandMinus_def (J K₁ K₂ : ℝ) : thickWaveBranchRadicandMinus J K₁ K₂ =
    (-Real.sqrt ((J + K₁ + K₂) ^ 2 - 32 * K₂) - J - K₁ + K₂) / (2 * K₂) := rfl
theorem thickWaveBranchRadicandPlus_def (J K₁ K₂ : ℝ) : thickWaveBranchRadicandPlus J K₁ K₂ =
    (Real.sqrt ((J + K₁ + K₂) ^ 2 - 32 * K₂) - J - K₁ + K₂) / (2 * K₂) := rfl
theorem thickWaveBranchMinus_def (J K₁ K₂ : ℝ) :
    thickWaveBranchMinus J K₁ K₂ = Real.sqrt (thickWaveBranchRadicandMinus J K₁ K₂) := rfl
theorem thickWaveBranchPlus_def (J K₁ K₂ : ℝ) :
    thickWaveBranchPlus J K₁ K₂ = Real.sqrt (thickWaveBranchRadicandPlus J K₁ K₂) := rfl
theorem thickWaveCritK2_def : thickWaveCritK2 = 8 := rfl
theorem thickWaveForwardK1_def (J : ℝ) : thickWaveForwardK1 J = 8 - J := rfl
theorem thickWaveBackwardK1_def (J K₂ : ℝ) :
    thickWaveBackwardK1 J K₂ = -J - K₂ + 4 * Real.sqrt (2 * K₂) := rfl

/-- Exact bridge from `thickWaveBranchRadicandMinus` to `Dynamics.rationalSelfConsistentRootMinus`.
-/
theorem thickWaveBranchRadicandMinus_eq_rationalRoot (J K₁ K₂ : ℝ) :
    thickWaveBranchRadicandMinus J K₁ K₂ =
      Dynamics.rationalSelfConsistentRootMinus 1 8 (J + K₁) K₂ := by
  rw [thickWaveBranchRadicandMinus_def, Dynamics.rationalSelfConsistentRootMinus_def,
    show (J + K₁ + K₂) ^ 2 - 32 * K₂ = ((J + K₁) + 1 * K₂) ^ 2 - 4 * K₂ * 8 by ring]; ring
/-- Exact bridge from `thickWaveBranchRadicandPlus` to `Dynamics.rationalSelfConsistentRootPlus`. -/
theorem thickWaveBranchRadicandPlus_eq_rationalRoot (J K₁ K₂ : ℝ) :
    thickWaveBranchRadicandPlus J K₁ K₂ =
      Dynamics.rationalSelfConsistentRootPlus 1 8 (J + K₁) K₂ := by
  rw [thickWaveBranchRadicandPlus_def, Dynamics.rationalSelfConsistentRootPlus_def,
    show (J + K₁ + K₂) ^ 2 - 32 * K₂ = ((J + K₁) + 1 * K₂) ^ 2 - 4 * K₂ * 8 by ring]; ring

private lemma thickWave_crit_ident : (8 : ℝ) / 1 ^ 2 = 1 * thickWaveCritK2 := by
  rw [thickWaveCritK2_def]; norm_num
private lemma thickWave_forw_ident (J : ℝ) : (8 : ℝ) / 1 = J + 1 * thickWaveForwardK1 J := by
  rw [thickWaveForwardK1_def]; ring
private lemma thickWave_backward_ident (J K₂ : ℝ) :
    -(1 : ℝ) * (1 * K₂) + 2 * Real.sqrt ((1 * K₂) * 8) = J + 1 * thickWaveBackwardK1 J K₂ := by
  rw [one_mul, show K₂ * 8 = (2 * K₂) * 2 ^ 2 by ring, Real.sqrt_mul' _ (by positivity),
    Real.sqrt_sq (by norm_num), thickWaveBackwardK1_def]; ring
private lemma thickWave_sqRational_iff (J K₁ K₂ : ℝ) :
    SqRatSpec (IsNonidenticalThickWaveOrderParam J K₁ K₂) 1 8 J 1 K₁ K₂ := fun S ↦ by
  simpa using isNonidenticalThickWaveOrderParam_iff_rational J K₁ K₂ S

/-- Above $K_2^c = 8$, the backward thick-wave threshold lies strictly below $K_1^f = 8 - J$. -/
theorem thickWaveBackwardK1_lt_thickWaveForwardK1 (J : ℝ) {K₂ : ℝ} (hK₂ : thickWaveCritK2 < K₂) :
    thickWaveBackwardK1 J K₂ < thickWaveForwardK1 J :=
  sqRational_backward_lt_forward one_pos (by norm_num) one_pos thickWave_crit_ident
    (thickWave_forw_ident J) (thickWave_backward_ident J K₂) hK₂
/-- At $K_2 = 8$, the backward and forward thick-wave thresholds coincide. -/
theorem thickWaveBackwardK1_eq_thickWaveForwardK1_crit (J : ℝ) :
    thickWaveBackwardK1 J thickWaveCritK2 = thickWaveForwardK1 J :=
  sqRational_backward_eq_forward_crit one_pos (by norm_num) one_pos thickWave_crit_ident
    (thickWave_forw_ident J) (thickWave_backward_ident J _)
/-- **Sharp thick phase-wave two-branch coexistence**: for all $J \in \mathbb{R}$ and $K_2 > 8$,
both branches are strictly ordered positive solutions iff $K_1 \in (K_1^b, 8 - J)$, exhausting all.
-/
theorem thickWaveBranch_two_coexist_iff (J K₁ : ℝ) {K₂ : ℝ} (hK₂ : thickWaveCritK2 < K₂) :
    ((0 < thickWaveBranchMinus J K₁ K₂ ∧
        thickWaveBranchMinus J K₁ K₂ < thickWaveBranchPlus J K₁ K₂ ∧
        IsNonidenticalThickWaveOrderParam J K₁ K₂ (thickWaveBranchMinus J K₁ K₂) ∧
        IsNonidenticalThickWaveOrderParam J K₁ K₂ (thickWaveBranchPlus J K₁ K₂)) ↔
      (thickWaveBackwardK1 J K₂ < K₁ ∧ K₁ < thickWaveForwardK1 J)) ∧
    (thickWaveBackwardK1 J K₂ < K₁ → K₁ < thickWaveForwardK1 J → ∀ S : ℝ,
      IsNonidenticalThickWaveOrderParam J K₁ K₂ S →
        S = thickWaveBranchMinus J K₁ K₂ ∨ S = thickWaveBranchPlus J K₁ K₂) :=
  sqRational_two_coexist_iff (thickWaveBranchMinus J K₁ K₂) (thickWaveBranchPlus J K₁ K₂)
    (thickWave_sqRational_iff J K₁ K₂) one_pos (by norm_num) one_pos thickWave_crit_ident
    (thickWave_forw_ident J) (thickWave_backward_ident J K₂) hK₂
    (by simp [thickWaveBranchMinus_def, thickWaveBranchRadicandMinus_eq_rationalRoot])
    (by simp [thickWaveBranchPlus_def, thickWaveBranchRadicandPlus_eq_rationalRoot])
/-- **Supercritical thick phase-wave existence and uniqueness**: for all $J \in \mathbb{R}$,
$K_2 > 0$, and $K_1 > 8 - J$, `thickWaveBranchPlus J K₁ K₂` is the unique solution. -/
theorem existsUnique_isNonidenticalThickWaveOrderParam_of_forward (J : ℝ) {K₁ K₂ : ℝ}
    (hK₂ : 0 < K₂) (hK₁ : thickWaveForwardK1 J < K₁) :
    IsNonidenticalThickWaveOrderParam J K₁ K₂ (thickWaveBranchPlus J K₁ K₂) ∧
      ∃! S : ℝ, IsNonidenticalThickWaveOrderParam J K₁ K₂ S :=
  sqRational_existsUnique_of_forward (thickWaveBranchPlus J K₁ K₂)
    (thickWave_sqRational_iff J K₁ K₂) one_pos (by norm_num) one_pos (thickWave_forw_ident J)
    hK₂ hK₁ (by simp [thickWaveBranchPlus_def, thickWaveBranchRadicandPlus_eq_rationalRoot])
/-- Pairwise ($K_2 = 0$) nonidentical thick phase-wave branch formula:
$S = \sqrt{1 - 8 / (J + K_1)}$ iff $K_1 > 8 - J$. -/
theorem isNonidenticalThickWaveOrderParam_k2_zero_iff (J K₁ S : ℝ) :
    IsNonidenticalThickWaveOrderParam J K₁ 0 S ↔
      thickWaveForwardK1 J < K₁ ∧ S = Real.sqrt (1 - 8 / (J + K₁)) := by
  rw [isNonidenticalThickWaveOrderParam_iff_rational, thickWaveForwardK1_def]
  simp only [zero_mul, add_zero]
  exact (sqRational_q_zero_iff (by norm_num : (0 : ℝ) < 8)).trans
    ⟨fun ⟨_, hp, hS⟩ ↦ ⟨by linarith, hS⟩, fun ⟨hp, hS⟩ ↦ ⟨one_pos, by linarith, hS⟩⟩
/-- **Persistence at the forward threshold when $K_2 > 8$** (e.g. $(J, K_1, K_2) = (15, -7, 10)$):
at $K_1 = 8 - J$, $S_+ = \sqrt{1 - 8 / K_2} > 0$ solves `IsNonidenticalThickWaveOrderParam`. -/
theorem isNonidenticalThickWaveOrderParam_at_forward_of_crit_lt (J : ℝ) {K₂ : ℝ}
    (hK₂ : thickWaveCritK2 < K₂) :
    thickWaveBranchPlus J (thickWaveForwardK1 J) K₂ = Real.sqrt (1 - 8 / K₂) ∧
      IsNonidenticalThickWaveOrderParam J (thickWaveForwardK1 J) K₂
        (thickWaveBranchPlus J (thickWaveForwardK1 J) K₂) := by
  rw [thickWaveCritK2_def] at hK₂; have hK₂_pos : 0 < K₂ := by linarith
  have hrad_eq : thickWaveBranchRadicandPlus J (thickWaveForwardK1 J) K₂ = 1 - 8 / K₂ := by
    rw [thickWaveBranchRadicandPlus_def, thickWaveForwardK1_def,
      show (J + (8 - J) + K₂) ^ 2 - 32 * K₂ = (K₂ - 8) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    field_simp [hK₂_pos.ne']; ring
  have hS_eq : thickWaveBranchPlus J (thickWaveForwardK1 J) K₂ = Real.sqrt (1 - 8 / K₂) := by
    rw [thickWaveBranchPlus_def, hrad_eq]
  have hpos : 0 < 1 - 8 / K₂ := sub_pos.mpr ((div_lt_one hK₂_pos).mpr hK₂)
  refine ⟨hS_eq, ?_⟩
  rw [isNonidenticalThickWaveOrderParam_iff_rational, hS_eq, Real.sq_sqrt hpos.le,
    thickWaveForwardK1_def, show J + (8 - J) + K₂ * (1 - 8 / K₂) = K₂ by
      field_simp [hK₂_pos.ne']; ring]
  exact ⟨Real.sqrt_pos.mpr hpos, hK₂_pos, rfl⟩
/-- **Smooth thick-wave transition below $K_2^c = 8$**: when $0 < K_2 \le 8$, no $(J, K_1)$ admits
two distinct thick phase-wave branches $S_1 \neq S_2$. -/
theorem not_exists_two_isNonidenticalThickWaveOrderParam_of_le_crit (J K₁ : ℝ) {K₂ : ℝ}
    (hK₂_pos : 0 < K₂) (hK₂ : K₂ ≤ thickWaveCritK2) :
    ¬ ∃ S₁ S₂ : ℝ, S₁ ≠ S₂ ∧
      IsNonidenticalThickWaveOrderParam J K₁ K₂ S₁ ∧
        IsNonidenticalThickWaveOrderParam J K₁ K₂ S₂ :=
  sqRational_not_two_of_le_crit (thickWave_sqRational_iff J K₁ K₂) one_pos
    (by norm_num) one_pos thickWave_crit_ident hK₂_pos hK₂
/-- Sub-threshold thick-wave nonexistence: when $K_2 > 0$ and $K_1 < K_1^b$, no branch exists. -/
theorem not_exists_isNonidenticalThickWaveOrderParam_of_lt_backward (J : ℝ) {K₁ K₂ : ℝ}
    (hK₂ : 0 < K₂) (hK₁ : K₁ < thickWaveBackwardK1 J K₂) :
    ¬ ∃ S : ℝ, IsNonidenticalThickWaveOrderParam J K₁ K₂ S :=
  sqRational_not_exists_of_lt_backward (thickWave_sqRational_iff J K₁ K₂) (by norm_num) one_pos
    (thickWave_backward_ident J K₂) hK₂ hK₁

end ThickWaveState

end Papers.arxiv_2504_16599
