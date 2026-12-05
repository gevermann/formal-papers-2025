module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Mustapha Serhani, Nadia
   Raissi, "Dynamic Decision Modeling for Viable Short and Long Term Production Policies: An HJB
   Approach", arXiv:2509.12205 (2025-09-15), https://arxiv.org/abs/2509.12205. Original paper
   copyright (c) 2025 Achraf Bouhmady, Mustapha Serhani, and Nadia Raissi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.ObstacleHJB
public import Papers.arxiv_2509_12205.LongTermCaptureBasin

import PaperLib.Analysis.Viscosity.ObstacleComparison
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Long-Term Capture Value DPP, Regularity, Obstacle HJB (`HJB2`), and Table 2 Witness

Formalizes the dynamic programming, regularity, obstacle HJB characterization, and Table 2
equilibrium witness for Phase 2 of Section 5.1 (`main.tex` lines 816–838, 1042–1056) of
Bouhmady–Serhani–Raissi (continuing `Papers/arxiv_2509_12205/LongTermCaptureBasin.lean`):

1. **Dynamic programming and regularity (`main.tex:816–831`)**:
   `longTermCaptureValue_dpp`, spatial/temporal Lipschitz bounds
   (`abs_longTermCaptureValue_sub_space_le`, `abs_longTermCaptureValue_sub_time_le`,
   `abs_longTermCaptureValue_sub_time_abs_le`), local Lipschitz continuity on
   `Icc 0 t₁ ×ˢ closedBall 0 R` (`lipschitzOnWith_longTermCaptureValue_prod`), joint continuity
   (`continuousOn_longTermCaptureValue`), and linear growth (`abs_longTermCaptureValue_le_growth`).
2. **Obstacle HJB (`HJB2`, `main.tex:818–831`)**:
   viscosity subsolution, supersolution, solution, and comparison uniqueness
   (`longTermCaptureValue_isEvolutiveObstacleHJSubsolutionOn`,
   `longTermCaptureValue_isEvolutiveObstacleHJSupersolutionOn`,
   `longTermCaptureValue_isEvolutiveObstacleHJSolutionOn`, `longTermCaptureValue_unique`).
3. **Table 2 non-vacuity (`table2_longTermCapture_nonvacuous`)**: explicit equilibrium witness
   `!₂[279 / 275, 30, 217 / 55]` under constant control `(259 / 2, 36)` and `sbar = 40`.

## Main declarations

* `longTermCaptureValue_dpp`.
* `abs_longTermCaptureValue_sub_space_le`, `abs_longTermCaptureValue_sub_time_le`,
  `abs_longTermCaptureValue_sub_time_abs_le`, `lipschitzOnWith_longTermCaptureValue_prod`,
  `continuousOn_longTermCaptureValue`, `abs_longTermCaptureValue_le_growth`.
* `longTermCaptureValue_isEvolutiveObstacleHJSubsolutionOn`,
  `longTermCaptureValue_isEvolutiveObstacleHJSupersolutionOn`,
  `longTermCaptureValue_isEvolutiveObstacleHJSolutionOn`, `longTermCaptureValue_unique`.
* `table2_longTermCapture_nonvacuous`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Section 5.1 Phase 2 (`lines 816–838`) and Section 6.2 Table 2 (`lines 1042–1056`).

## Formalization notes

None in this module (the Section 5.1 Hamiltonian discrepancy witnesses live in
`Papers/arxiv_2509_12205/Hamiltonians.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12205

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

/-! ### 1. Shared Helper Lemmas -/

section Helpers

private lemma abs_max_sub_max_le {a b c d C : ℝ} (h1 : |a - c| ≤ C) (h2 : |b - d| ≤ C) :
    |max a b - max c d| ≤ C := by
  obtain ⟨_, _⟩ := abs_sub_le_iff.mp h1
  obtain ⟨_, _⟩ := abs_sub_le_iff.mp h2
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hle : max a b ≤ max c d + C :=
      max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
    linarith
  · have hle : max c d ≤ max a b + C :=
      max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    linarith

private lemma abs_csInf_range_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ} {C : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ a, |f a - g a| ≤ C) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ C := by
  have hle : ∀ {u v : α → ℝ}, BddBelow (Set.range u) → (∀ a, u a ≤ v a + C) →
      sInf (Set.range u) - sInf (Set.range v) ≤ C := fun {u v} hu huv ↦ by
    have hinf : sInf (Set.range u) - C ≤ sInf (Set.range v) := by
      refine le_csInf (Set.range_nonempty v) ?_
      rintro _ ⟨a, rfl⟩
      have h1 : sInf (Set.range u) ≤ u a := csInf_le hu ⟨a, rfl⟩
      linarith [huv a]
    linarith
  refine abs_sub_le_iff.mpr ⟨hle hf fun a ↦ ?_, hle hg fun a ↦ ?_⟩
  · linarith [(abs_sub_le_iff.mp (h a)).1]
  · linarith [(abs_sub_le_iff.mp (h a)).2]

private lemma nonempty_admissibleLongTermControl {P : ProductionParameters} {sbar : ℝ}
    (hp : P.pMin ≤ P.pMax) (hs : 0 ≤ sbar) :
    Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
  ⟨⟨fun _ ↦ (P.pMin, 0), isBoxControl_const ⟨⟨le_rfl, hp⟩, ⟨le_rfl, hs⟩⟩⟩⟩

private lemma longTermTraj_const_eq_of_field_eq_zero {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar : ℝ} {ω₀ : ℝ × ℝ} (hω₀ : ω₀ ∈ longTermControlBox P sbar)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : longTermField P U y ω₀ = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    longTermTraj P hP U sbar 0 s hs (fun _ ↦ ω₀)
        ((isBoxControl_const hω₀).on_Icc le_rfl) y s = y := by
  have heq := eqOn_longTermTraj P hP U sbar 0 s hs (fun _ ↦ ω₀)
    ((isBoxControl_const hω₀).on_Icc le_rfl) (y := y) (x := fun _ ↦ y)
    continuousOn_const fun r _ ↦ by
      simp only [hy, intervalIntegral.integral_zero, add_zero]
  exact (heq ⟨hs, le_rfl⟩).symm

end Helpers

/-! ### 2. Dynamic Programming and Regularity for `longTermCaptureValue` -/

section DPPAndRegularity

/-- Dynamic Programming Principle for `longTermCaptureValue`. -/
theorem longTermCaptureValue_dpp {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ) (L : LongTermConstraints)
    (t₁ t h : ℝ) (ht0 : 0 ≤ t) (hh : 0 ≤ h) (ht1 : t + h ≤ t₁)
    (y : EuclideanSpace ℝ (Fin 3)) :
    longTermCaptureValue P hP U sbar L t₁ t y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
        max (longTermCaptureValue P hP U sbar L t₁ (t + h)
              (longTermTraj P hP U sbar t (t + h) (le_add_of_nonneg_right hh)
                ω.1 (ω.2.on_Icc ht0) y (t + h)))
          (sSup (longTermConstraintPenalty L ∘
            longTermTraj P hP U sbar t (t + h) (le_add_of_nonneg_right hh)
              ω.1 (ω.2.on_Icc ht0) y '' Icc t (t + h)))) := by
  have ht_le_t1 : t ≤ t₁ := (le_add_of_nonneg_right hh).trans ht1
  have hth_nn : 0 ≤ t + h := add_nonneg ht0 hh
  have hth_le : t ≤ t + h := le_add_of_nonneg_right hh
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  let D : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} → ℝ := fun ω ↦
    max (longTermCaptureValue P hP U sbar L t₁ (t + h)
          (longTermTraj P hP U sbar t (t + h) hth_le ω.1 (ω.2.on_Icc ht0) y (t + h)))
      (sSup (longTermConstraintPenalty L ∘
        longTermTraj P hP U sbar t (t + h) hth_le ω.1 (ω.2.on_Icc ht0) y '' Icc t (t + h)))
  have hD_bdd : BddBelow (Set.range D) := by
    refine ⟨longTermConstraintPenalty L y, ?_⟩
    rintro _ ⟨ω, rfl⟩
    exact le_max_of_le_right (le_csSup (bddAbove_longTermConstraint_image hP U sbar L t (t + h)
      hth_le (ω.2.on_Icc ht0) y) ⟨t, ⟨le_rfl, hth_le⟩, by simp [longTermTraj_initial]⟩)
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω₁, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let x₁ := longTermTraj P hP U sbar t (t + h) hth_le ω₁.1 (ω₁.2.on_Icc ht0) y
    let z := x₁ (t + h)
    have hlt_z' : sInf (Set.range fun ω :
          {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
          max (longTermViabTargetPenalty P hP U sbar L
                (longTermTraj P hP U sbar (t + h) t₁ ht1 ω.1 (ω.2.on_Icc hth_nn) z t₁))
            (sSup (longTermConstraintPenalty L ∘
              longTermTraj P hP U sbar (t + h) t₁ ht1 ω.1 (ω.2.on_Icc hth_nn) z ''
                Icc (t + h) t₁))) <
        longTermCaptureValue P hP U sbar L t₁ (t + h) z + ε := by
      rw [← longTermCaptureValue_of_mem_Icc hth_nn ht1]; exact lt_add_of_pos_right _ hε
    obtain ⟨_, ⟨ω₂, rfl⟩, hω₂_lt⟩ := (csInf_lt_iff
      (bddBelow_longTermCaptureValue_range hP U sbar L t₁ (t + h) hth_nn ht1 z)
      ⟨_, ω₀, rfl⟩).mp hlt_z'
    let ω_glued : ℝ → ℝ × ℝ := fun s ↦ if s < t + h then ω₁.1 s else ω₂.1 s
    have hωg := isBoxControl_piecewise (t + h) ω₁.2 ω₂.2
    have hpw := longTermTraj_piecewise P hP U sbar t (t + h) t₁ hth_le ht1
      (ω₁.2.on_Icc ht0) (ω₂.2.on_Icc hth_nn) y
    have hpw_congr : EqOn (longTermTraj P hP U sbar t t₁ ht_le_t1 ω_glued (hωg.on_Icc ht0) y)
        (longTermTraj P hP U sbar t t₁ (hth_le.trans ht1) ω_glued
          ((ω₁.2.on_Icc ht0).piecewise (ω₂.2.on_Icc hth_nn)) y) (Icc t t₁) :=
      longTermTraj_congr_control P hP U sbar t t₁ ht_le_t1 (hωg.on_Icc ht0)
        ((ω₁.2.on_Icc ht0).piecewise (ω₂.2.on_Icc hth_nn)) EventuallyEq.rfl y
    let x_g := longTermTraj P hP U sbar t t₁ ht_le_t1 ω_glued (hωg.on_Icc ht0) y
    let x₂ := longTermTraj P hP U sbar (t + h) t₁ ht1 ω₂.1 (ω₂.2.on_Icc hth_nn) z
    have hv_le_D : longTermCaptureValue P hP U sbar L t₁ (t + h) z ≤ D ω₁ := le_max_left _ _
    have hv₀_le : longTermViabTargetPenalty P hP U sbar L (x_g t₁) ≤ D ω₁ + ε := by
      dsimp only [x_g]
      rw [(hpw_congr ⟨ht_le_t1, le_rfl⟩).trans (hpw.2 ⟨ht1, le_rfl⟩)]
      exact ((le_max_left _ _).trans hω₂_lt.le).trans (add_le_add hv_le_D le_rfl)
    have hg_le : sSup (longTermConstraintPenalty L ∘ x_g '' Icc t t₁) ≤ D ω₁ + ε := by
      refine csSup_le ⟨longTermConstraintPenalty L (x_g t), t, ⟨le_rfl, ht_le_t1⟩, rfl⟩ ?_
      rintro _ ⟨s, hs_mem, rfl⟩
      rcases le_or_gt s (t + h) with hs1 | hs2
      · dsimp only [x_g]
        rw [Function.comp_apply, (hpw_congr hs_mem).trans (hpw.1 ⟨hs_mem.1, hs1⟩)]
        exact ((le_csSup (bddAbove_longTermConstraint_image hP U sbar L t (t + h) hth_le
          (ω₁.2.on_Icc ht0) y) ⟨s, ⟨hs_mem.1, hs1⟩, rfl⟩).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right hε.le)
      · dsimp only [x_g]
        rw [Function.comp_apply, (hpw_congr hs_mem).trans (hpw.2 ⟨hs2.le, hs_mem.2⟩)]
        exact ((le_csSup (bddAbove_longTermConstraint_image hP U sbar L (t + h) t₁ ht1
          (ω₂.2.on_Icc hth_nn) z) ⟨s, ⟨hs2.le, hs_mem.2⟩, rfl⟩).trans
          (le_max_right _ _)).trans (hω₂_lt.le.trans (add_le_add hv_le_D le_rfl))
    rw [longTermCaptureValue_of_mem_Icc ht0 ht_le_t1]
    exact (csInf_le (bddBelow_longTermCaptureValue_range hP U sbar L t₁ t ht0 ht_le_t1 y)
      ⟨⟨ω_glued, hωg⟩, rfl⟩).trans (max_le hv₀_le hg_le)
  · rw [longTermCaptureValue_of_mem_Icc ht0 ht_le_t1]
    refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    let x_full := longTermTraj P hP U sbar t t₁ ht_le_t1 ω.1 (ω.2.on_Icc ht0) y
    let x_left := longTermTraj P hP U sbar t (t + h) hth_le ω.1 (ω.2.on_Icc ht0) y
    have hrest : EqOn x_left x_full (Icc t (t + h)) := fun s hs_mem ↦
      (longTermTraj_congr_control P hP U sbar t (t + h) hth_le
        ((ω.2.on_Icc ht0).mono_Icc le_rfl ht1)
          (ω.2.on_Icc ht0) EventuallyEq.rfl y hs_mem).symm.trans
        (longTermTraj_restrict P hP U sbar t (t + h) t₁ hth_le ht1 ω.1 (ω.2.on_Icc ht0) y hs_mem)
    have hconcat : EqOn (longTermTraj P hP U sbar (t + h) t₁ ht1 ω.1 (ω.2.on_Icc hth_nn)
        (x_full (t + h))) x_full (Icc (t + h) t₁) := fun s hs_mem ↦
      (longTermTraj_congr_control P hP U sbar (t + h) t₁ ht1
        ((ω.2.on_Icc ht0).mono_Icc hth_le le_rfl) (ω.2.on_Icc hth_nn) EventuallyEq.rfl
        (x_full (t + h)) hs_mem).symm.trans
        (longTermTraj_concat P hP U sbar t (t + h) t₁ t₁ hth_le ht1 le_rfl ω.1
          (ω.2.on_Icc ht0) y hs_mem)
    have hv_le : longTermCaptureValue P hP U sbar L t₁ (t + h) (x_left (t + h)) ≤
        max (longTermViabTargetPenalty P hP U sbar L (x_full t₁))
          (sSup (longTermConstraintPenalty L ∘ x_full '' Icc t t₁)) := by
      rw [hrest ⟨hth_le, le_rfl⟩, longTermCaptureValue_of_mem_Icc hth_nn ht1]
      refine (csInf_le (bddBelow_longTermCaptureValue_range hP U sbar L t₁ (t + h) hth_nn ht1
        (x_full (t + h))) ⟨ω, rfl⟩).trans ?_
      dsimp only
      rw [hconcat ⟨ht1, le_rfl⟩]
      refine max_le (le_max_left _ _) (le_max_of_le_right ?_)
      refine csSup_le ⟨longTermConstraintPenalty L (x_full (t + h)),
          t + h, ⟨le_rfl, ht1⟩, by simp [longTermTraj_initial]⟩ ?_
      rintro _ ⟨s, hs_mem, rfl⟩
      rw [Function.comp_apply, hconcat hs_mem]
      exact le_csSup (bddAbove_longTermConstraint_image hP U sbar L t t₁ ht_le_t1
        (ω.2.on_Icc ht0) y) ⟨s, ⟨hth_le.trans hs_mem.1, hs_mem.2⟩, rfl⟩
    have hg_le : sSup (longTermConstraintPenalty L ∘ x_left '' Icc t (t + h)) ≤
        max (longTermViabTargetPenalty P hP U sbar L (x_full t₁))
          (sSup (longTermConstraintPenalty L ∘ x_full '' Icc t t₁)) := by
      refine le_max_of_le_right (csSup_le ⟨longTermConstraintPenalty L (x_left t),
        t, ⟨le_rfl, hth_le⟩, rfl⟩ ?_)
      rintro _ ⟨s, hs_mem, rfl⟩
      rw [Function.comp_apply, hrest hs_mem]
      exact le_csSup (bddAbove_longTermConstraint_image hP U sbar L t t₁ ht_le_t1
        (ω.2.on_Icc ht0) y) ⟨s, ⟨hs_mem.1, hs_mem.2.trans ht1⟩, rfl⟩
    exact (csInf_le hD_bdd ⟨ω, rfl⟩).trans (max_le hv_le hg_le)

/-- Spatial Lipschitz estimate for `longTermCaptureValue P hP U sbar L t₁ t` on `ℝ³`. -/
theorem abs_longTermCaptureValue_sub_space_le {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) {t₁ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t₁)
    (y y' : EuclideanSpace ℝ (Fin 3)) :
    |longTermCaptureValue P hP U sbar L t₁ t y -
        longTermCaptureValue P hP U sbar L t₁ t y'| ≤
      Real.exp (longTermFieldLip P U * (t₁ - t)) * ‖y - y'‖ := by
  have hpt : 0 < L.prodTargetMin := hp_min.trans_le hL.2.1
  have hqt : 0 < L.qualTargetMin := hq_min.trans_le hL.2.2.2.2.2.1
  have hit : 0 < L.invTargetMin := hi_min.trans_le hL.2.2.2.2.2.2.2.2.2.1
  rw [longTermCaptureValue_of_mem_Icc ht0 ht1, longTermCaptureValue_of_mem_Icc ht0 ht1]
  have hne := nonempty_admissibleLongTermControl hp hs
  refine abs_csInf_range_sub_le
    (bddBelow_longTermCaptureValue_range hP U sbar L t₁ t ht0 ht1 y)
    (bddBelow_longTermCaptureValue_range hP U sbar L t₁ t ht0 ht1 y') fun ω ↦ ?_
  let x := longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y
  let x' := longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) y'
  have hv0 : |longTermViabTargetPenalty P hP U sbar L (x t₁) -
      longTermViabTargetPenalty P hP U sbar L (x' t₁)| ≤
      Real.exp (longTermFieldLip P U * (t₁ - t)) * ‖y - y'‖ := by
    have h1 := (lipschitzWith_longTermViabTargetPenalty hP hp hs U hL hpt hqt hit).dist_le_mul
      (x t₁) (x' t₁)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
    exact h1.trans (norm_longTermTraj_sub_le P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0)
      y y' t₁ ⟨ht1, le_rfl⟩)
  have hsup_le : ∀ z z',
      sSup (longTermConstraintPenalty L ∘
        longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) z '' Icc t t₁) -
      sSup (longTermConstraintPenalty L ∘
        longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) z' '' Icc t t₁) ≤
        Real.exp (longTermFieldLip P U * (t₁ - t)) * ‖z - z'‖ := fun z z' ↦ by
    let xz := longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) z
    let xz' := longTermTraj P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0) z'
    have hle : sSup (longTermConstraintPenalty L ∘ xz '' Icc t t₁) ≤
        sSup (longTermConstraintPenalty L ∘ xz' '' Icc t t₁) +
          Real.exp (longTermFieldLip P U * (t₁ - t)) * ‖z - z'‖ := by
      refine csSup_le ⟨longTermConstraintPenalty L (xz t), t, ⟨le_rfl, ht1⟩, rfl⟩ ?_
      rintro _ ⟨s, hs_mem, rfl⟩
      have hg := (lipschitzWith_longTermConstraintPenalty hp_min hq_min hi_min).dist_le_mul
        (xz s) (xz' s)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hg
      have htraj := norm_longTermTraj_sub_le P hP U sbar t t₁ ht1 ω.1 (ω.2.on_Icc ht0)
        z z' s hs_mem
      have hexp : Real.exp (longTermFieldLip P U * (s - t)) ≤
          Real.exp (longTermFieldLip P U * (t₁ - t)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs_mem.2 t)
          (longTermFieldLip_nonneg P U))
      have hsup_mem := le_csSup (bddAbove_longTermConstraint_image hP U sbar L t t₁ ht1
        (ω.2.on_Icc ht0) z') ⟨s, hs_mem, rfl⟩
      have hdiff := (abs_sub_le_iff.mp hg).1
      have hmul := mul_le_mul_of_nonneg_right hexp (norm_nonneg (z - z'))
      dsimp only [Function.comp_apply] at hsup_mem ⊢; linarith
    linarith
  refine abs_max_sub_max_le hv0 (abs_sub_le_iff.mpr ⟨hsup_le y y', ?_⟩)
  simpa only [norm_sub_rev] using hsup_le y' y

/-- Forward temporal Lipschitz estimate for `longTermCaptureValue`. -/
theorem abs_longTermCaptureValue_sub_time_le {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) {t₁ t₀ t₂ : ℝ}
    (ht₀0 : 0 ≤ t₀) (ht₀₂ : t₀ ≤ t₂) (ht₂₁ : t₂ ≤ t₁) (y : EuclideanSpace ℝ (Fin 3)) :
    |longTermCaptureValue P hP U sbar L t₁ t₀ y -
        longTermCaptureValue P hP U sbar L t₁ t₂ y| ≤
      (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
        Real.exp (longTermFieldLip P U * t₁) * (t₂ - t₀) := by
  let h := t₂ - t₀
  have hh : 0 ≤ h := sub_nonneg.mpr ht₀₂
  have ht₀h_eq : t₀ + h = t₂ := add_sub_cancel t₀ t₂
  rw [longTermCaptureValue_dpp hP hp hs U L t₁ t₀ h ht₀0 hh (by linarith)]
  have hne := nonempty_admissibleLongTermControl hp hs
  let C := (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
    Real.exp (longTermFieldLip P U * t₁) * (t₂ - t₀)
  have hF_bd : ∀ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω},
      |max (longTermCaptureValue P hP U sbar L t₁ (t₀ + h)
            (longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
              ω.1 (ω.2.on_Icc ht₀0) y (t₀ + h)))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
            ω.1 (ω.2.on_Icc ht₀0) y '' Icc t₀ (t₀ + h))) -
        longTermCaptureValue P hP U sbar L t₁ t₂ y| ≤ C := fun ω ↦ by
    let x := longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
      ω.1 (ω.2.on_Icc ht₀0) y
    have hv_max : longTermCaptureValue P hP U sbar L t₁ t₂ y =
        max (longTermCaptureValue P hP U sbar L t₁ t₂ y) (longTermConstraintPenalty L y) :=
      (max_eq_left (longTermConstraintPenalty_le_longTermCaptureValue hP hp hs U L
        (ht₀0.trans ht₀₂) ht₂₁ y)).symm
    have hCf_nn : 0 ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖ :=
      add_nonneg (longTermFieldBound_nonneg P U sbar)
        (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg y))
    have hval : |longTermCaptureValue P hP U sbar L t₁ (t₀ + h) (x (t₀ + h)) -
        longTermCaptureValue P hP U sbar L t₁ t₂ y| ≤ C := by
      rw [ht₀h_eq]
      have hsp := abs_longTermCaptureValue_sub_space_le hP hp hs U hL hp_min hq_min hi_min
        (ht₀0.trans ht₀₂) ht₂₁ (x t₂) y
      have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar t₀ (t₀ + h)
        (le_add_of_nonneg_right hh) ω.1 (ω.2.on_Icc ht₀0) y (t₀ + h)
        ⟨le_add_of_nonneg_right hh, le_rfl⟩
      have hx_eq : x t₂ = longTermTraj P hP U sbar t₀ (t₀ + h)
          (le_add_of_nonneg_right hh) ω.1 (ω.2.on_Icc ht₀0) y (t₀ + h) :=
        congrArg x ht₀h_eq.symm
      have hdisp' : ‖x t₂ - y‖ ≤ (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
          Real.exp (longTermFieldLip P U * (t₂ - t₀)) * (t₂ - t₀) := by
        rw [hx_eq]
        simpa only [show t₀ + h - t₀ = t₂ - t₀ by linarith] using hdisp
      refine hsp.trans ?_
      calc Real.exp (longTermFieldLip P U * (t₁ - t₂)) * ‖x t₂ - y‖
        _ ≤ Real.exp (longTermFieldLip P U * (t₁ - t₂)) *
              ((longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
                Real.exp (longTermFieldLip P U * (t₂ - t₀)) * (t₂ - t₀)) :=
            mul_le_mul_of_nonneg_left hdisp' (Real.exp_nonneg _)
        _ = (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
              Real.exp (longTermFieldLip P U * (t₁ - t₀)) * (t₂ - t₀) := by
            have he : Real.exp (longTermFieldLip P U * (t₁ - t₂)) *
                Real.exp (longTermFieldLip P U * (t₂ - t₀)) =
                Real.exp (longTermFieldLip P U * (t₁ - t₀)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (longTermFieldLip P U * (t₁ - t₂)) *
                  ((longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
                    Real.exp (longTermFieldLip P U * (t₂ - t₀)) * (t₂ - t₀))
              _ = (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
                    (Real.exp (longTermFieldLip P U * (t₁ - t₂)) *
                      Real.exp (longTermFieldLip P U * (t₂ - t₀))) * (t₂ - t₀) := by ring
              _ = _ := by rw [he]
        _ ≤ C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self t₁ ht₀0)
              (longTermFieldLip_nonneg P U))) hCf_nn) hh
    have hsup : |sSup (longTermConstraintPenalty L ∘ x '' Icc t₀ (t₀ + h)) -
        longTermConstraintPenalty L y| ≤ C := by
      have hg_bd : ∀ s ∈ Icc t₀ (t₀ + h), |longTermConstraintPenalty L (x s) -
          longTermConstraintPenalty L y| ≤ C := fun s hs_mem ↦ by
        have hg := (lipschitzWith_longTermConstraintPenalty hp_min hq_min hi_min).dist_le_mul
          (x s) y
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hg
        have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar t₀ (t₀ + h)
          (le_add_of_nonneg_right hh) ω.1 (ω.2.on_Icc ht₀0) y s hs_mem
        have hexp : Real.exp (longTermFieldLip P U * (s - t₀)) ≤
            Real.exp (longTermFieldLip P U * t₁) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by linarith [hs_mem.2, ht₂₁, ht₀0]) (longTermFieldLip_nonneg P U))
        have hstep : (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
            Real.exp (longTermFieldLip P U * (s - t₀)) * (s - t₀) ≤ C :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hCf_nn) (by linarith [hs_mem.2])
            (sub_nonneg.mpr hs_mem.1) (mul_nonneg hCf_nn (Real.exp_nonneg _))
        exact hg.trans (hdisp.trans hstep)
      have hlo : longTermConstraintPenalty L y ≤
          sSup (longTermConstraintPenalty L ∘ x '' Icc t₀ (t₀ + h)) :=
        le_csSup (bddAbove_longTermConstraint_image hP U sbar L t₀ (t₀ + h)
          (le_add_of_nonneg_right hh) (ω.2.on_Icc ht₀0) y)
          ⟨t₀, ⟨le_rfl, le_add_of_nonneg_right hh⟩, by simp [x]⟩
      have hhi : sSup (longTermConstraintPenalty L ∘ x '' Icc t₀ (t₀ + h)) ≤
          longTermConstraintPenalty L y + C := by
        refine csSup_le ⟨longTermConstraintPenalty L (x t₀),
          t₀, ⟨le_rfl, le_add_of_nonneg_right hh⟩, rfl⟩ ?_
        rintro _ ⟨s, hs_mem, rfl⟩
        dsimp only [Function.comp_apply]
        linarith [(abs_sub_le_iff.mp (hg_bd s hs_mem)).1]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [hv_max]; exact abs_max_sub_max_le hval hsup
  have hBdd : BddBelow (Set.range fun ω :
      {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermCaptureValue P hP U sbar L t₁ (t₀ + h)
            (longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
              ω.1 (ω.2.on_Icc ht₀0) y (t₀ + h)))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
            ω.1 (ω.2.on_Icc ht₀0) y '' Icc t₀ (t₀ + h)))) :=
    ⟨longTermCaptureValue P hP U sbar L t₁ t₂ y - C, by
      rintro _ ⟨ω, rfl⟩; linarith [(abs_sub_le_iff.mp (hF_bd ω)).2]⟩
  have hres := abs_csInf_range_sub_le hBdd ⟨longTermCaptureValue P hP U sbar L t₁ t₂ y, by
    rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hF_bd
  rwa [Set.range_const, csInf_singleton] at hres

/-- Symmetric temporal Lipschitz estimate for `longTermCaptureValue` on `Icc 0 t₁`. -/
theorem abs_longTermCaptureValue_sub_time_abs_le {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) {t₁ t₀ t₂ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 t₁) (ht₂ : t₂ ∈ Icc 0 t₁) (y : EuclideanSpace ℝ (Fin 3)) :
    |longTermCaptureValue P hP U sbar L t₁ t₀ y -
        longTermCaptureValue P hP U sbar L t₁ t₂ y| ≤
      (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
        Real.exp (longTermFieldLip P U * t₁) * |t₀ - t₂| := by
  rcases le_total t₀ t₂ with h12 | h21
  · rw [abs_sub_comm t₀ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact abs_longTermCaptureValue_sub_time_le hP hp hs U hL hp_min hq_min hi_min
      ht₀.1 h12 ht₂.2 y
  · rw [abs_of_nonneg (sub_nonneg.mpr h21),
      abs_sub_comm (longTermCaptureValue P hP U sbar L t₁ t₀ y)]
    exact abs_longTermCaptureValue_sub_time_le hP hp hs U hL hp_min hq_min hi_min
      ht₂.1 h21 ht₀.2 y

/-- Local Lipschitz continuity of `Function.uncurry (longTermCaptureValue ...)` on
`Icc 0 t₁ ×ˢ Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_longTermCaptureValue_prod {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) (t₁ R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Function.uncurry (longTermCaptureValue P hP U sbar L t₁))
      (Icc 0 t₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) := by
  let Lip := longTermFieldLip P U
  let Cf := longTermFieldBound P U sbar
  let M := (1 + (Cf + Lip * max R 0)) * Real.exp (Lip * t₁)
  have hM_nn : 0 ≤ M := by
    have := longTermFieldBound_nonneg P U sbar
    have := longTermFieldLip_nonneg P U
    have := le_max_right R 0
    positivity
  refine ⟨Real.toNNReal M, LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [Real.coe_toNNReal M hM_nn, Real.dist_eq, Function.uncurry_apply_pair,
    Function.uncurry_apply_pair]
  have hy₂_bd : ‖p₂.2‖ ≤ max R 0 := by
    have h := hp₂.2; rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left R 0)
  have hsp : |longTermCaptureValue P hP U sbar L t₁ p₁.1 p₁.2 -
      longTermCaptureValue P hP U sbar L t₁ p₁.1 p₂.2| ≤ Real.exp (Lip * t₁) * dist p₁ p₂ :=
    (abs_longTermCaptureValue_sub_space_le hP hp hs U hL hp_min hq_min hi_min
      hp₁.1.1 hp₁.1.2 p₁.2 p₂.2).trans (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self t₁ hp₁.1.1)
        (longTermFieldLip_nonneg P U)))
      (by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _)
      (norm_nonneg _) (Real.exp_nonneg _))
  have htm : |longTermCaptureValue P hP U sbar L t₁ p₁.1 p₂.2 -
      longTermCaptureValue P hP U sbar L t₁ p₂.1 p₂.2| ≤
      (Cf + Lip * max R 0) * Real.exp (Lip * t₁) * dist p₁ p₂ := by
    have h1 := abs_longTermCaptureValue_sub_time_abs_le hP hp hs U hL hp_min hq_min hi_min
      hp₁.1 hp₂.1 p₂.2
    have hcf : Cf + Lip * ‖p₂.2‖ ≤ Cf + Lip * max R 0 :=
      add_le_add (le_refl Cf) (mul_le_mul_of_nonneg_left hy₂_bd (longTermFieldLip_nonneg P U))
    have hCf_nn : 0 ≤ Cf + Lip * max R 0 := add_nonneg (longTermFieldBound_nonneg P U sbar)
      (mul_nonneg (longTermFieldLip_nonneg P U) (le_max_right R 0))
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hcf (Real.exp_nonneg _))
      (by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _)
      (abs_nonneg _) (mul_nonneg hCf_nn (Real.exp_nonneg _)))
  calc |longTermCaptureValue P hP U sbar L t₁ p₁.1 p₁.2 -
        longTermCaptureValue P hP U sbar L t₁ p₂.1 p₂.2|
    _ ≤ |longTermCaptureValue P hP U sbar L t₁ p₁.1 p₁.2 -
          longTermCaptureValue P hP U sbar L t₁ p₁.1 p₂.2| +
        |longTermCaptureValue P hP U sbar L t₁ p₁.1 p₂.2 -
          longTermCaptureValue P hP U sbar L t₁ p₂.1 p₂.2| := abs_sub_le _ _ _
    _ ≤ Real.exp (Lip * t₁) * dist p₁ p₂ +
          (Cf + Lip * max R 0) * Real.exp (Lip * t₁) * dist p₁ p₂ := add_le_add hsp htm
    _ = M * dist p₁ p₂ := by dsimp only [M]; ring

/-- Joint continuity of `Function.uncurry (longTermCaptureValue P hP U sbar L t₁)` on
`Icc 0 t₁ ×ˢ Set.univ`. -/
theorem continuousOn_longTermCaptureValue {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) (t₁ : ℝ) :
    ContinuousOn (Function.uncurry (longTermCaptureValue P hP U sbar L t₁))
      (Icc 0 t₁ ×ˢ Set.univ) := by
  intro p hp_mem
  obtain ⟨K, hK⟩ := lipschitzOnWith_longTermCaptureValue_prod hP hp hs U hL hp_min hq_min hi_min
    t₁ (‖p.2‖ + 1)
  have hcont : ContinuousWithinAt (Function.uncurry (longTermCaptureValue P hP U sbar L t₁))
      (Icc 0 t₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖p.2‖ + 1)) p :=
    hK.continuousOn.continuousWithinAt ⟨hp_mem.1, by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  have hnhds : Icc 0 t₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖p.2‖ + 1) ∈
      𝓝[Icc 0 t₁ ×ˢ Set.univ] p := by
    have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖p.2‖ + 1) ∈ 𝓝 p.2 :=
      Metric.closedBall_mem_nhds_of_mem (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (‖p.2‖ + 1), ?_, ?_⟩
    · rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem hball
    · rintro q ⟨⟨_, hq2⟩, ⟨hq1, _⟩⟩
      exact ⟨hq1, hq2⟩
  exact hcont.mono_of_mem_nhdsWithin hnhds

/-- Linear spatial growth bound for `longTermCaptureValue` uniformly over `t ∈ Icc 0 t₁`. -/
theorem abs_longTermCaptureValue_le_growth {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    (L : LongTermConstraints) (t₁ : ℝ) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 t₁, ∀ y : EuclideanSpace ℝ (Fin 3),
      |longTermCaptureValue P hP U sbar L t₁ t y| ≤ M * (1 + ‖y‖) := by
  have hne := nonempty_admissibleLongTermControl hp hs
  obtain ⟨ω₀⟩ := hne
  let Tpos := max t₁ 0
  let C₀ := max |longTermViabTargetPenalty P hP U sbar L 0| |longTermConstraintPenalty L 0| +
    longTermFieldBound P U sbar * Real.exp (longTermFieldLip P U * Tpos) * Tpos
  let C₁ := 1 + longTermFieldLip P U * Real.exp (longTermFieldLip P U * Tpos) * Tpos
  refine ⟨max C₀ C₁, fun t ht y ↦ ?_⟩
  have hexp : Real.exp (longTermFieldLip P U * (t₁ - t)) ≤
      Real.exp (longTermFieldLip P U * Tpos) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((sub_le_self t₁ ht.1).trans (le_max_left t₁ 0)) (longTermFieldLip_nonneg P U))
  have hTle : t₁ - t ≤ Tpos := (sub_le_self t₁ ht.1).trans (le_max_left t₁ 0)
  have hC_nn : 0 ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖ :=
    add_nonneg (longTermFieldBound_nonneg P U sbar)
      (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg y))
  have hR_le : (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
      Real.exp (longTermFieldLip P U * (t₁ - t)) * (t₁ - t) ≤
      (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
        Real.exp (longTermFieldLip P U * Tpos) * Tpos :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp hC_nn) hTle (sub_nonneg.mpr ht.2)
      (mul_nonneg hC_nn (Real.exp_nonneg _))
  let B := C₀ + C₁ * ‖y‖
  have hcost_bd : ∀ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω},
      |max (longTermViabTargetPenalty P hP U sbar L
              (longTermTraj P hP U sbar t t₁ ht.2 ω.1 (ω.2.on_Icc ht.1) y t₁))
          (sSup (longTermConstraintPenalty L ∘
            longTermTraj P hP U sbar t t₁ ht.2 ω.1 (ω.2.on_Icc ht.1) y '' Icc t t₁))| ≤ B :=
      fun ω ↦ by
    have h := abs_longTermCaptureCost_le hP U sbar L t t₁ ht.1 ht.2 ω y
    have heq : max |longTermViabTargetPenalty P hP U sbar L 0| |longTermConstraintPenalty L 0| +
        (‖y‖ + (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
          Real.exp (longTermFieldLip P U * Tpos) * Tpos) = B := by
      dsimp only [B, C₀, C₁]; ring
    linarith
  rw [longTermCaptureValue_of_mem_Icc ht.1 ht.2]
  have hv_le : sInf (Set.range fun ω :
      {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermViabTargetPenalty P hP U sbar L
            (longTermTraj P hP U sbar t t₁ ht.2 ω.1 (ω.2.on_Icc ht.1) y t₁))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t t₁ ht.2 ω.1 (ω.2.on_Icc ht.1) y '' Icc t t₁))) ≤ B :=
    (csInf_le (bddBelow_longTermCaptureValue_range hP U sbar L t₁ t ht.1 ht.2 y)
      ⟨ω₀, rfl⟩).trans (abs_le.mp (hcost_bd ω₀)).2
  have hv_ge : -B ≤ sInf (Set.range fun ω :
      {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermViabTargetPenalty P hP U sbar L
            (longTermTraj P hP U sbar t t₁ ht.2 ω.1 (ω.2.on_Icc ht.1) y t₁))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t t₁ ht.2 ω.1 (ω.2.on_Icc ht.1) y '' Icc t t₁))) :=
    le_csInf ⟨_, ω₀, rfl⟩ (by rintro _ ⟨ω, rfl⟩; exact (abs_le.mp (hcost_bd ω)).1)
  have hB_le : B ≤ max C₀ C₁ * (1 + ‖y‖) := by
    have := le_max_left C₀ C₁; have := le_max_right C₀ C₁; have := norm_nonneg y; nlinarith
  exact (abs_le.mpr ⟨hv_ge, hv_le⟩).trans hB_le

end DPPAndRegularity

/-! ### 3. Viscosity Solution and Uniqueness for `HJB2` (`main.tex:818–831`) -/

section EvolutiveHJB

private lemma hasFDerivAt_uncurry_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    HasFDerivAt (Function.uncurry φ)
      ((deriv (fun t ↦ φ t x₀) t₀ • ContinuousLinearMap.fst ℝ ℝ E) +
        (innerSL ℝ (gradient (φ t₀) x₀)).comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t₀, x₀) := by
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  set L := fderiv ℝ (Function.uncurry φ) (t₀, x₀)
  have hL : HasFDerivAt (Function.uncurry φ) L (t₀, x₀) := hφ_diff.hasFDerivAt
  have hdt : deriv (fun t ↦ φ t x₀) t₀ = L (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hL.comp_hasDerivAt t₀ hline).deriv
  have hgx : innerSL ℝ (gradient (φ t₀) x₀) =
      L.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) := by
    have hcomp : HasFDerivAt (φ t₀)
        (L.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) x₀ :=
      hL.comp x₀ ((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀))
    have hgrad := hcomp.differentiableAt.hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hgrad
    exact hgrad.unique hcomp
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    smul_eq_mul, hdt, innerSL_apply_apply]
  have hsplit : p = p.1 • (1, (0 : E)) + (0, p.2) := by ext <;> simp
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, smul_eq_mul]
  have h2 : L (0, p.2) = ⟪gradient (φ t₀) x₀, p.2⟫_ℝ := by
    have := congrArg (fun f : E →L[ℝ] ℝ ↦ f p.2) hgx
    simpa using this.symm
  rw [h2]
  change p.1 * L (1, 0) + ⟪gradient (φ t₀) x₀, p.2⟫_ℝ =
    L (1, 0) * p.1 + ⟪gradient (φ t₀) x₀, p.2⟫_ℝ
  ring

private lemma exists_fderiv_bound_evo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t y, max |t - t₀| ‖y - x₀‖ < δ →
      |φ t y - φ t₀ x₀ -
        (deriv (fun s ↦ φ s x₀) t₀ * (t - t₀) + inner ℝ (gradient (φ t₀) x₀) (y - x₀))| ≤
          ε * max |t - t₀| ‖y - x₀‖ := by
  have hfd := hasFDerivAt_uncurry_split hφ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hfd.isLittleO) hε)
  refine ⟨δ, hδ_pos, fun t y hty ↦ ?_⟩
  have hpt := hδ (show (t, y) ∈ Metric.ball (t₀, x₀) δ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact hty)
  simp only [Function.uncurry_apply_pair, add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul,
    innerSL_apply_apply, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Prod.norm_def] at hpt
  exact hpt

private lemma longTermTraj_disp_le_M {P : ProductionParameters} (hP : P.Nonneg) (U sbar : ℝ)
    {t₁ t₀ h : ℝ} (ht₀ : 0 ≤ t₀) (hh : 0 ≤ h) (ht₀h : t₀ + h ≤ t₁)
    {ω : ℝ → ℝ × ℝ} (hω : IsAdmissibleLongTermControl P sbar ω) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let M := max 1 ((longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖) *
      Real.exp (longTermFieldLip P U * t₁))
    ∀ s ∈ Icc t₀ (t₀ + h),
      ‖longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
        ω (hω.on_Icc ht₀) x₀ s - x₀‖ ≤ M * h := by
  intro M s hs
  have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar t₀ (t₀ + h)
    (le_add_of_nonneg_right hh) ω (hω.on_Icc ht₀) x₀ s hs
  have hexp : Real.exp (longTermFieldLip P U * (s - t₀)) ≤ Real.exp (longTermFieldLip P U * t₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2, ht₀, ht₀h])
      (longTermFieldLip_nonneg P U))
  have hcf_nn : 0 ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖ :=
    add_nonneg (longTermFieldBound_nonneg P U sbar)
      (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg x₀))
  have hC_nn : 0 ≤ (longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖) *
      Real.exp (longTermFieldLip P U * t₁) := mul_nonneg hcf_nn (Real.exp_nonneg _)
  have h1 : ‖longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
      ω (hω.on_Icc ht₀) x₀ s - x₀‖ ≤
      ((longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖) *
        Real.exp (longTermFieldLip P U * t₁)) * h := by
    calc ‖longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh)
          ω (hω.on_Icc ht₀) x₀ s - x₀‖
      _ ≤ (longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖) *
            Real.exp (longTermFieldLip P U * (s - t₀)) * (s - t₀) := hdisp
      _ ≤ (longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖) *
            Real.exp (longTermFieldLip P U * t₁) * (s - t₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hcf_nn) (sub_nonneg.mpr hs.1)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC_nn
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)

private lemma evo_step_h_ball {E : Type*} [NormedAddCommGroup E] {t₀ : ℝ} {x₀ y : E}
    {M h r : ℝ} (hM : 1 ≤ M) (hh : 0 < h) (hMh : M * h ≤ M * (r / (2 * M))) (hy : ‖y - x₀‖ ≤
      M * h) :
    (t₀ + h, y) ∈ Metric.ball (t₀, x₀) r := by
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
    abs_of_pos hh]
  have hh1 : h ≤ M * h := le_mul_of_one_le_left hh.le hM
  have hr2 : M * (r / (2 * M)) = r / 2 := by
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    field_simp
  have hr_pos : 0 < r := by linarith [hh.le, hh1, hMh, hr2]
  exact max_lt (by linarith) (by linarith)

/-- Viscosity subsolution property of `longTermCaptureValue` for `HJB2` (`main.tex:818–823`). -/
theorem longTermCaptureValue_isEvolutiveObstacleHJSubsolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (_hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) {t₁ : ℝ} (_ht₁ : 0 < t₁) :
    HamiltonJacobi.IsEvolutiveObstacleHJSubsolutionOn (longTermHamiltonian P U sbar)
      (longTermConstraintPenalty L) (Ioo 0 t₁) Set.univ
      (longTermCaptureValue P hP U sbar L t₁) := by
  rw [HamiltonJacobi.isEvolutiveObstacleHJSubsolutionOn_iff]
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff,
    nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht.1, ht.2.1⟩)] at ht
  rcases ht with ⟨ht₀, _, hvφ, hle⟩
  by_cases hobst : longTermCaptureValue P hP U sbar L t₁ t₀ x₀ ≤ longTermConstraintPenalty L x₀
  · exact min_le_of_right_le (sub_nonpos.mpr hobst)
  · push Not at hobst
    refine min_le_of_left_le ?_
    rw [longTermHamiltonian_def]
    have hsup_le : sSup ((fun ω ↦ -inner ℝ (longTermField P U x₀ ω) (gradient (φ t₀) x₀)) ''
        longTermControlBox P sbar) ≤ deriv (fun t ↦ φ t x₀) t₀ := by
      refine csSup_le ((nonempty_longTermControlBox hp hs).image _) ?_
      rintro _ ⟨ω₀, hω₀, rfl⟩
      dsimp only
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let ω : ℝ → ℝ × ℝ := fun _ ↦ ω₀
      have hω : IsAdmissibleLongTermControl P sbar ω := isBoxControl_const hω₀
      let M := max 1 ((longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖) *
        Real.exp (longTermFieldLip P U * t₁))
      have hM_ge1 : 1 ≤ M := le_max_left _ _
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        exists_fderiv_bound_evo hφ (div_pos hε (by positivity : 0 < 3 * M))
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp hle
      obtain ⟨δg, hδg_pos, hδg⟩ := Metric.continuousAt_iff.mp
        ((continuous_longTermConstraintPenalty hp_min hq_min hi_min).continuousAt (x := x₀)) _
        (half_pos (sub_pos.mpr hobst))
      have hfc_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ longTermField P U z ω₀) :=
        (continuous_longTermField P U).comp (continuous_id.prodMk continuous_const)
      have hgrad_pos : 0 < ‖gradient (φ t₀) x₀‖ + 1 := by positivity
      obtain ⟨δf, hδf_pos, hδf⟩ := Metric.continuousAt_iff.mp (hfc_cont.continuousAt (x := x₀))
        (ε / (3 * (‖gradient (φ t₀) x₀‖ + 1))) (by positivity)
      let h : ℝ := min ((t₁ - t₀) / 2)
        (min (δ₁ / (2 * M)) (min (r₀ / (2 * M)) (min (δg / (2 * M)) (δf / (2 * M)))))
      have hh_pos : 0 < h := lt_min (half_pos (sub_pos.mpr ht₀.2))
        (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
      have ht₀h_lt : t₀ + h < t₁ := by
        have := min_le_left ((t₁ - t₀) / 2)
          (min (δ₁ / (2 * M)) (min (r₀ / (2 * M)) (min (δg / (2 * M)) (δf / (2 * M)))))
        linarith [ht₀.2]
      let x := longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
        ω (hω.on_Icc ht₀.1.le) x₀
      have hx_Mh := longTermTraj_disp_le_M hP U sbar ht₀.1.le hh_pos.le ht₀h_lt.le hω x₀
      have hsup_lt : sSup (longTermConstraintPenalty L ∘ x '' Icc t₀ (t₀ + h)) <
          longTermCaptureValue P hP U sbar L t₁ t₀ x₀ := by
        have hmem_bd : ∀ s ∈ Icc t₀ (t₀ + h), longTermConstraintPenalty L (x s) ≤
            (longTermCaptureValue P hP U sbar L t₁ t₀ x₀ +
              longTermConstraintPenalty L x₀) / 2 := fun s hs_mem ↦ by
          have hh_dg : h ≤ δg / (2 * M) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _)))
          have hdist : dist (x s) x₀ < δg := by
            rw [dist_eq_norm]
            have hM_mul : M * h ≤ δg / 2 := by
              calc M * h ≤ M * (δg / (2 * M)) := mul_le_mul_of_nonneg_left hh_dg hM_pos.le
                _ = δg / 2 := by field_simp
            linarith [hx_Mh s hs_mem, hδg_pos]
          linarith [(abs_lt.mp (hδg hdist)).2]
        have hsup_bd : sSup (longTermConstraintPenalty L ∘ x '' Icc t₀ (t₀ + h)) ≤
            (longTermCaptureValue P hP U sbar L t₁ t₀ x₀ +
              longTermConstraintPenalty L x₀) / 2 :=
          csSup_le ⟨longTermConstraintPenalty L (x t₀), t₀, ⟨le_rfl, by linarith⟩, rfl⟩
            (by rintro _ ⟨s, hs_mem, rfl⟩; exact hmem_bd s hs_mem)
        linarith
      have hdpp := longTermCaptureValue_dpp hP hp hs U L t₁ t₀ h ht₀.1.le hh_pos.le ht₀h_lt.le x₀
      have hv_le_max : longTermCaptureValue P hP U sbar L t₁ t₀ x₀ ≤
          max (longTermCaptureValue P hP U sbar L t₁ (t₀ + h) (x (t₀ + h)))
            (sSup (longTermConstraintPenalty L ∘ x '' Icc t₀ (t₀ + h))) := by
        rw [hdpp]
        refine csInf_le ⟨longTermConstraintPenalty L x₀, ?_⟩ ⟨⟨ω, hω⟩, rfl⟩
        rintro _ ⟨ω', rfl⟩
        exact le_max_of_le_right (le_csSup (bddAbove_longTermConstraint_image hP U sbar L
          t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le) (ω'.2.on_Icc ht₀.1.le) x₀)
          ⟨t₀, ⟨le_rfl, le_add_of_nonneg_right hh_pos.le⟩, by simp [longTermTraj_initial]⟩)
      have hv_le_vh : longTermCaptureValue P hP U sbar L t₁ t₀ x₀ ≤
          longTermCaptureValue P hP U sbar L t₁ (t₀ + h) (x (t₀ + h)) := by
        rcases le_max_iff.mp hv_le_max with h1 | h2
        · exact h1
        · exact absurd h2 (not_le_of_gt hsup_lt)
      have hball_r0 := evo_step_h_ball (t₀ := t₀) hM_ge1 hh_pos
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _))) hM_pos.le)
        (hx_Mh (t₀ + h) ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
      have hφ_ge : φ t₀ x₀ ≤ φ (t₀ + h) (x (t₀ + h)) := by
        have : longTermCaptureValue P hP U sbar L t₁ (t₀ + h) (x (t₀ + h)) ≤
            φ (t₀ + h) (x (t₀ + h)) := hr₀ hball_r0
        linarith
      have hball_d1 := evo_step_h_ball (t₀ := t₀) hM_ge1 hh_pos
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hM_pos.le)
        (hx_Mh (t₀ + h) ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hball_d1
      have hfd := (abs_le.mp (hδ₁ (t₀ + h) (x (t₀ + h)) hball_d1)).2
      rw [add_sub_cancel_left] at hfd
      have hmax_le_Mh : max |h| ‖x (t₀ + h) - x₀‖ ≤ M * h := by
        rw [abs_of_pos hh_pos]
        exact max_le (le_mul_of_one_le_left hh_pos.le hM_ge1)
          (hx_Mh (t₀ + h) ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
      have hint_x : x (t₀ + h) - x₀ = ∫ r in t₀..(t₀ + h), longTermField P U (x r) ω₀ :=
        sub_eq_of_eq_add' (longTermTraj_eq_add_intervalIntegral P hP U sbar t₀ (t₀ + h)
          (le_add_of_nonneg_right hh_pos.le) ω (hω.on_Icc ht₀.1.le) x₀ (t₀ + h)
          ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
      have hint_field : IntervalIntegrable (fun r ↦ longTermField P U (x r) ω₀)
          volume t₀ (t₀ + h) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hh_pos.le)).mpr
          ((hfc_cont.comp_continuousOn (continuousOn_longTermTraj P hP U sbar t₀ (t₀ + h)
            (le_add_of_nonneg_right hh_pos.le) ω (hω.on_Icc ht₀.1.le) x₀)).integrableOn_Icc)
      have hgrad_int : inner ℝ (gradient (φ t₀) x₀) (x (t₀ + h) - x₀) =
          ∫ r in t₀..(t₀ + h), inner ℝ (gradient (φ t₀) x₀) (longTermField P U (x r) ω₀) := by
        have hlin : (innerSL ℝ (gradient (φ t₀) x₀)) (x (t₀ + h) - x₀) =
            ∫ r in t₀..(t₀ + h),
              (innerSL ℝ (gradient (φ t₀) x₀)) (longTermField P U (x r) ω₀) := by
          rw [hint_x, ← (innerSL ℝ (gradient (φ t₀) x₀)).intervalIntegral_comp_comm hint_field]
        simpa only [innerSL_apply_apply] using hlin
      have hinner_bd : ∀ r ∈ Icc t₀ (t₀ + h),
          inner ℝ (gradient (φ t₀) x₀) (longTermField P U (x r) ω₀) ≤
            inner ℝ (gradient (φ t₀) x₀) (longTermField P U x₀ ω₀) + ε / 3 := fun r hr ↦ by
        have hh_df : h ≤ δf / (2 * M) := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))
        have hdist : dist (x r) x₀ < δf := by
          rw [dist_eq_norm]
          have hM_mul : M * h ≤ δf / 2 := by
            calc M * h ≤ M * (δf / (2 * M)) := mul_le_mul_of_nonneg_left hh_df hM_pos.le
              _ = δf / 2 := by field_simp
          linarith [hx_Mh r hr, hδf_pos]
        have hfnorm : ‖longTermField P U (x r) ω₀ - longTermField P U x₀ ω₀‖ <
            ε / (3 * (‖gradient (φ t₀) x₀‖ + 1)) := by
          simpa only [dist_eq_norm] using hδf hdist
        have hcs := real_inner_le_norm (gradient (φ t₀) x₀)
          (longTermField P U (x r) ω₀ - longTermField P U x₀ ω₀)
        have hmul : ‖gradient (φ t₀) x₀‖ *
            ‖longTermField P U (x r) ω₀ - longTermField P U x₀ ω₀‖ ≤ ε / 3 :=
          calc ‖gradient (φ t₀) x₀‖ * ‖longTermField P U (x r) ω₀ - longTermField P U x₀ ω₀‖
            _ ≤ (‖gradient (φ t₀) x₀‖ + 1) * (ε / (3 * (‖gradient (φ t₀) x₀‖ + 1))) :=
                mul_le_mul (by linarith) hfnorm.le (norm_nonneg _) (by positivity)
            _ = ε / 3 := by field_simp
        rw [inner_sub_right] at hcs; linarith
      have hint_mono : inner ℝ (gradient (φ t₀) x₀) (x (t₀ + h) - x₀) ≤
          h * (inner ℝ (gradient (φ t₀) x₀) (longTermField P U x₀ ω₀) + ε / 3) := by
        rw [hgrad_int]
        have hle_int := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh_pos.le)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le
            (le_add_of_nonneg_right hh_pos.le)).mpr
            ((innerSL ℝ (gradient (φ t₀) x₀)).integrable_comp
              ((intervalIntegrable_iff_integrableOn_Icc_of_le
                (le_add_of_nonneg_right hh_pos.le)).mp hint_field)))
          intervalIntegrable_const hinner_bd
        simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
          innerSL_apply_apply] at hle_int
        linarith
      have herr_bd : (ε / (3 * M)) * max |h| ‖x (t₀ + h) - x₀‖ ≤ (ε / 3) * h :=
        (mul_le_mul_of_nonneg_left hmax_le_Mh (by positivity)).trans_eq (by field_simp)
      have hmul_sum : 0 ≤ h * (deriv (fun s ↦ φ s x₀) t₀ +
          inner ℝ (gradient (φ t₀) x₀) (longTermField P U x₀ ω₀) + (2 * ε / 3)) := by
        linarith [hfd, hint_mono, herr_bd, hφ_ge]
      have hsum_nn := nonneg_of_mul_nonneg_right hmul_sum hh_pos
      rw [real_inner_comm] at hsum_nn; linarith
    linarith

/-- Viscosity supersolution property of `longTermCaptureValue` for `HJB2`
(`main.tex:818–823`). -/
theorem longTermCaptureValue_isEvolutiveObstacleHJSupersolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (_hL : L.Valid) (_hp_min : 0 < L.prodMin)
    (_hq_min : 0 < L.qualMin) (_hi_min : 0 < L.invMin) {t₁ : ℝ} (_ht₁ : 0 < t₁) :
    HamiltonJacobi.IsEvolutiveObstacleHJSupersolutionOn (longTermHamiltonian P U sbar)
      (longTermConstraintPenalty L) (Ioo 0 t₁) Set.univ
      (longTermCaptureValue P hP U sbar L t₁) := by
  rw [HamiltonJacobi.isEvolutiveObstacleHJSupersolutionOn_iff]
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff,
    nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht.1, ht.2.1⟩)] at ht
  rcases ht with ⟨ht₀, _, hvφ, hle⟩
  refine le_min ?_ (sub_nonneg.mpr (longTermConstraintPenalty_le_longTermCaptureValue hP hp hs U L
    ht₀.1.le ht₀.2.le x₀))
  rw [neg_add_eq_sub, sub_nonneg]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let M := max 1 ((longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖) *
    Real.exp (longTermFieldLip P U * t₁))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_fderiv_bound_evo hφ (div_pos hε (by positivity : 0 < 3 * M))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp hle
  let Lip := longTermFieldLip P U
  let G := ‖gradient (φ t₀) x₀‖
  have hL_denom : 0 < 3 * (Lip * G * M + 1) := by
    have := longTermFieldLip_nonneg P U; positivity
  let h : ℝ := min ((t₁ - t₀) / 2)
    (min (δ₁ / (2 * M)) (min (r₀ / (2 * M)) (ε / (3 * (Lip * G * M + 1)))))
  have hh_pos : 0 < h := lt_min (half_pos (sub_pos.mpr ht₀.2))
    (lt_min (by positivity) (lt_min (by positivity) (div_pos hε hL_denom)))
  have ht₀h_lt : t₀ + h < t₁ := by
    have := min_le_left ((t₁ - t₀) / 2)
      (min (δ₁ / (2 * M)) (min (r₀ / (2 * M)) (ε / (3 * (Lip * G * M + 1)))))
    linarith [ht₀.2]
  have hdpp := longTermCaptureValue_dpp hP hp hs U L t₁ t₀ h ht₀.1.le hh_pos.le ht₀h_lt.le x₀
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  have hBdd_dpp : BddBelow (Set.range fun ω :
      {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermCaptureValue P hP U sbar L t₁ (t₀ + h)
            (longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
              ω.1 (ω.2.on_Icc ht₀.1.le) x₀ (t₀ + h)))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
            ω.1 (ω.2.on_Icc ht₀.1.le) x₀ '' Icc t₀ (t₀ + h)))) := by
    refine ⟨longTermConstraintPenalty L x₀, ?_⟩
    rintro _ ⟨ω, rfl⟩
    exact le_max_of_le_right (le_csSup (bddAbove_longTermConstraint_image hP U sbar L t₀ (t₀ + h)
      (le_add_of_nonneg_right hh_pos.le) (ω.2.on_Icc ht₀.1.le) x₀)
      ⟨t₀, ⟨le_rfl, le_add_of_nonneg_right hh_pos.le⟩, by simp [longTermTraj_initial]⟩)
  have hlt_dpp : sInf (Set.range fun ω :
      {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (longTermCaptureValue P hP U sbar L t₁ (t₀ + h)
            (longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
              ω.1 (ω.2.on_Icc ht₀.1.le) x₀ (t₀ + h)))
        (sSup (longTermConstraintPenalty L ∘
          longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
            ω.1 (ω.2.on_Icc ht₀.1.le) x₀ '' Icc t₀ (t₀ + h)))) <
      longTermCaptureValue P hP U sbar L t₁ t₀ x₀ + (ε / 3) * h := by
    rw [← hdpp]; exact lt_add_of_pos_right _ (mul_pos (by positivity) hh_pos)
  obtain ⟨_, ⟨ω, rfl⟩, hω_lt⟩ := (csInf_lt_iff hBdd_dpp ⟨_, ω₀, rfl⟩).mp hlt_dpp
  let x := longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
    ω.1 (ω.2.on_Icc ht₀.1.le) x₀
  have hv_lt : longTermCaptureValue P hP U sbar L t₁ (t₀ + h) (x (t₀ + h)) <
      longTermCaptureValue P hP U sbar L t₁ t₀ x₀ + (ε / 3) * h := (le_max_left _ _).trans_lt hω_lt
  have hx_Mh := longTermTraj_disp_le_M hP U sbar ht₀.1.le hh_pos.le ht₀h_lt.le ω.2 x₀
  have hball_r0 := evo_step_h_ball (t₀ := t₀) hM_ge1 hh_pos
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))) hM_pos.le)
    (hx_Mh (t₀ + h) ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
  have hφ_le : φ (t₀ + h) (x (t₀ + h)) - φ t₀ x₀ ≤ (ε / 3) * h := by
    have : φ (t₀ + h) (x (t₀ + h)) ≤
        longTermCaptureValue P hP U sbar L t₁ (t₀ + h) (x (t₀ + h)) := hr₀ hball_r0
    linarith
  have hball_d1 := evo_step_h_ball (t₀ := t₀) hM_ge1 hh_pos
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hM_pos.le)
    (hx_Mh (t₀ + h) ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hball_d1
  have hfd := (abs_le.mp (hδ₁ (t₀ + h) (x (t₀ + h)) hball_d1)).1
  rw [add_sub_cancel_left] at hfd
  have hmax_le_Mh : max |h| ‖x (t₀ + h) - x₀‖ ≤ M * h := by
    rw [abs_of_pos hh_pos]
    exact max_le (le_mul_of_one_le_left hh_pos.le hM_ge1)
      (hx_Mh (t₀ + h) ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
  have herr_bd : (ε / (3 * M)) * max |h| ‖x (t₀ + h) - x₀‖ ≤ (ε / 3) * h :=
    (mul_le_mul_of_nonneg_left hmax_le_Mh (by positivity)).trans_eq (by field_simp)
  have hint_x : x (t₀ + h) - x₀ = ∫ r in t₀..(t₀ + h), longTermField P U (x r) (ω.1 r) :=
    sub_eq_of_eq_add' (longTermTraj_eq_add_intervalIntegral P hP U sbar t₀ (t₀ + h)
      (le_add_of_nonneg_right hh_pos.le) ω.1 (ω.2.on_Icc ht₀.1.le) x₀ (t₀ + h)
      ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
  have hint_field : IntervalIntegrable (fun r ↦ longTermField P U (x r) (ω.1 r))
      volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hh_pos.le)).mpr
      ((isCaratheodoryLipschitzOn_longTermField hP U sbar (le_add_of_nonneg_right hh_pos.le)
        (ω.2.on_Icc ht₀.1.le)).integrableOn_comp
        (continuousOn_longTermTraj P hP U sbar t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
          ω.1 (ω.2.on_Icc ht₀.1.le) x₀))
  have hgrad_int : -inner ℝ (gradient (φ t₀) x₀) (x (t₀ + h) - x₀) =
      ∫ r in t₀..(t₀ + h), -inner ℝ (longTermField P U (x r) (ω.1 r)) (gradient (φ t₀) x₀) := by
    have hlin : (innerSL ℝ (gradient (φ t₀) x₀)) (x (t₀ + h) - x₀) =
        ∫ r in t₀..(t₀ + h),
          (innerSL ℝ (gradient (φ t₀) x₀)) (longTermField P U (x r) (ω.1 r)) := by
      rw [hint_x, ← (innerSL ℝ (gradient (φ t₀) x₀)).intervalIntegral_comp_comm hint_field]
    simp only [innerSL_apply_apply] at hlin
    rw [hlin, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ ↦ by rw [real_inner_comm]
  have hHam_bd : ∀ r ∈ Icc t₀ (t₀ + h), ω.1 r ∈ longTermControlBox P sbar →
      -inner ℝ (longTermField P U (x r) (ω.1 r)) (gradient (φ t₀) x₀) ≤
        longTermHamiltonian P U sbar x₀ (gradient (φ t₀) x₀) + ε / 3 := fun r hr hωr ↦ by
    have hBdd : BddAbove ((fun u ↦ -inner ℝ (longTermField P U (x r) u) (gradient (φ t₀) x₀)) ''
        longTermControlBox P sbar) :=
      ((isCompact_longTermControlBox P sbar).image
        ((((continuous_longTermField P U).comp
          ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ x r).prodMk continuous_id)).inner
            continuous_const).neg)).bddAbove
    have h1 : -inner ℝ (longTermField P U (x r) (ω.1 r)) (gradient (φ t₀) x₀) ≤
        longTermHamiltonian P U sbar (x r) (gradient (φ t₀) x₀) := by
      rw [longTermHamiltonian_def]; exact le_csSup hBdd ⟨ω.1 r, hωr, rfl⟩
    have h2 := (abs_sub_le_iff.mp (abs_longTermHamiltonian_sub_le_left hp hs U (x r) x₀
      (gradient (φ t₀) x₀))).1
    have hh_eps : h ≤ ε / (3 * (Lip * G * M + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hne : Lip * G * M + 1 ≠ 0 := by
      have := longTermFieldLip_nonneg P U; positivity
    have h3 : Lip * G * ‖x r - x₀‖ ≤ ε / 3 :=
      calc Lip * G * ‖x r - x₀‖
        _ ≤ Lip * G * (M * h) := mul_le_mul_of_nonneg_left (hx_Mh r hr)
            (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg _))
        _ = (Lip * G * M) * h := by ring
        _ ≤ (Lip * G * M + 1) * (ε / (3 * (Lip * G * M + 1))) :=
            mul_le_mul (by linarith) hh_eps hh_pos.le
              (by have := longTermFieldLip_nonneg P U; positivity)
        _ = ε / 3 := by field_simp [hne]
    linarith
  have hae_bd : ∀ᵐ r ∂volume.restrict (Icc t₀ (t₀ + h)),
      -inner ℝ (longTermField P U (x r) (ω.1 r)) (gradient (φ t₀) x₀) ≤
        longTermHamiltonian P U sbar x₀ (gradient (φ t₀) x₀) + ε / 3 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr ↦ hHam_bd r hr (ω.2.2 r (ht₀.1.le.trans hr.1))
  have hint_mono : -inner ℝ (gradient (φ t₀) x₀) (x (t₀ + h) - x₀) ≤
      h * (longTermHamiltonian P U sbar x₀ (gradient (φ t₀) x₀) + ε / 3) := by
    rw [hgrad_int]
    have hle_int := intervalIntegral.integral_mono_ae_restrict
      (le_add_of_nonneg_right hh_pos.le)
      (((intervalIntegrable_iff_integrableOn_Icc_of_le
        (le_add_of_nonneg_right hh_pos.le)).mpr
        ((innerSL ℝ (gradient (φ t₀) x₀)).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Icc_of_le
            (le_add_of_nonneg_right hh_pos.le)).mp
            hint_field))).neg.congr fun r _ ↦ by
        dsimp; rw [real_inner_comm])
      intervalIntegrable_const hae_bd
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hle_int
    linarith
  have hmul_le : h * deriv (fun s ↦ φ s x₀) t₀ ≤
      h * (longTermHamiltonian P U sbar x₀ (gradient (φ t₀) x₀) + ε) := by
    linarith [hfd, herr_bd, hφ_le, hint_mono]
  linarith [le_of_mul_le_mul_left hmul_le hh_pos]

/-- `longTermCaptureValue` is a viscosity solution of `HJB2` on `(0, t₁) × ℝ³`
(`main.tex:818–823`). -/
theorem longTermCaptureValue_isEvolutiveObstacleHJSolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn (longTermHamiltonian P U sbar)
      (longTermConstraintPenalty L) (Ioo 0 t₁) Set.univ
      (longTermCaptureValue P hP U sbar L t₁) :=
  HamiltonJacobi.isEvolutiveObstacleHJSolutionOn_iff.mpr
    ⟨longTermCaptureValue_isEvolutiveObstacleHJSubsolutionOn hP hp hs U hL hp_min hq_min hi_min
        ht₁,
      longTermCaptureValue_isEvolutiveObstacleHJSupersolutionOn hP hp hs U hL hp_min hq_min
        hi_min ht₁⟩

/-- Uniqueness of `longTermCaptureValue` as the continuous, linear-growth viscosity solution of
`HJB2` on `[0, t₁] × ℝ³` (`main.tex:816–823`). -/
theorem longTermCaptureValue_unique {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ)
    {L : LongTermConstraints} (hL : L.Valid) (hp_min : 0 < L.prodMin)
    (hq_min : 0 < L.qualMin) (hi_min : 0 < L.invMin) {t₁ : ℝ} (ht₁ : 0 < t₁)
    {w : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 t₁ ×ˢ Set.univ))
    (hw_growth : ∃ M : ℝ, ∀ t ∈ Icc 0 t₁, ∀ y : EuclideanSpace ℝ (Fin 3), |w t y| ≤ M * (1 + ‖y‖))
    (hw_sol : HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn (longTermHamiltonian P U sbar)
      (longTermConstraintPenalty L) (Ioo 0 t₁) Set.univ w)
    (hw_term : ∀ y : EuclideanSpace ℝ (Fin 3),
      w t₁ y = max (longTermViabTargetPenalty P hP U sbar L y) (longTermConstraintPenalty L y)) :
    ∀ t ∈ Icc 0 t₁, ∀ y : EuclideanSpace ℝ (Fin 3),
      w t y = longTermCaptureValue P hP U sbar L t₁ t y := by
  obtain ⟨Mu, hMu⟩ := abs_longTermCaptureValue_le_growth hP hp hs U L t₁
  obtain ⟨Mw, hMw⟩ := hw_growth
  have hH_x : ∀ x y p, |longTermHamiltonian P U sbar x p - longTermHamiltonian P U sbar y p| ≤
      longTermFieldLip P U * (1 + ‖p‖) * ‖x - y‖ := fun x y p ↦
    (abs_longTermHamiltonian_sub_le_left hp hs U x y p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (longTermFieldLip_nonneg P U)) (norm_nonneg _))
  have hH_p : ∀ x p q, |longTermHamiltonian P U sbar x p - longTermHamiltonian P U sbar x q| ≤
      max (longTermFieldBound P U sbar) (longTermFieldLip P U) * (1 + ‖x‖) * ‖p - q‖ :=
      fun x p q ↦ by
    refine (abs_longTermHamiltonian_sub_le_right hP hp hs U x p q).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := le_max_left (longTermFieldBound P U sbar) (longTermFieldLip P U)
    have := le_max_right (longTermFieldBound P U sbar) (longTermFieldLip P U)
    have := norm_nonneg x
    nlinarith
  have hbound : ∀ t ∈ Icc 0 t₁, ∀ x : EuclideanSpace ℝ (Fin 3),
      |w t x| + |longTermCaptureValue P hP U sbar L t₁ t x| ≤ (Mw + Mu) * (1 + ‖x‖) :=
      fun t ht x ↦ by
    have heq : (Mw + Mu) * (1 + ‖x‖) = Mw * (1 + ‖x‖) + Mu * (1 + ‖x‖) := by ring
    linarith [hMw t ht x, hMu t ht x]
  exact HamiltonJacobi.eq_of_isEvolutiveObstacleHJSolutionOn ht₁ hH_x hH_p
    (continuous_longTermConstraintPenalty hp_min hq_min hi_min) hw_cont
    (continuousOn_longTermCaptureValue hP hp hs U hL hp_min hq_min hi_min t₁) hbound hw_sol
    (longTermCaptureValue_isEvolutiveObstacleHJSolutionOn hP hp hs U hL hp_min hq_min hi_min ht₁)
    fun y ↦ by rw [hw_term, longTermCaptureValue_terminal hP hp hs U L ht₁.le y]

end EvolutiveHJB

/-! ### 4. Table 2 Phase 2 Non-Vacuity Witness -/

section Table2NonVacuity

/-- Explicit equilibrium non-vacuity witness for Phase 2 under Table 1 parameters, `U = 1`,
`sbar = 40`, Table 2 constraints, and `t₁ = 1`: `y_eq = (279 / 275, 30, 217 / 55)` is maintained in
`C'` forever by the constant control `(259 / 2, 36)`, so `Viab_{C'}` is nonempty, `y_eq ∈ Cap(0)`,
and `v(0, y_eq) ≤ 0`. -/
theorem table2_longTermCapture_nonvacuous :
    let y_eq : EuclideanSpace ℝ (Fin 3) := !₂[(279 / 275 : ℝ), 30, 217 / 55]
    y_eq ∈ longTermViabilityKernel table1Params table1Params_nonneg 1 40
        table2LongTermConstraints ∧
      (longTermViabilityKernel table1Params table1Params_nonneg 1 40
        table2LongTermConstraints).Nonempty ∧
      y_eq ∈ longTermCaptureBasin table1Params table1Params_nonneg 1 40
        table2LongTermConstraints 1 0 ∧
      longTermCaptureValue table1Params table1Params_nonneg 1 40
        table2LongTermConstraints 1 0 y_eq ≤ 0 := by
  intro y_eq
  let ω₀ : ℝ × ℝ := (259 / 2, 36)
  have hω₀_mem : ω₀ ∈ longTermControlBox table1Params 40 := by
    rw [mem_longTermControlBox_iff, table1Params_def]
    norm_num [ω₀]
  let ω : ℝ → ℝ × ℝ := fun _ ↦ ω₀
  have hω : IsAdmissibleLongTermControl table1Params 40 ω := isBoxControl_const hω₀_mem
  have hfield : longTermField table1Params 1 y_eq ω₀ = 0 := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change longTermField table1Params 1 y_eq ω₀ 0 = 0
      rw [longTermField_apply_zero, linearDemand_def, table1Params_def]
      simp only [y_eq, ω₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · change longTermField table1Params 1 y_eq ω₀ 1 = 0
      rw [longTermField_apply_one, table1Params_def]
      simp only [y_eq, ω₀, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hsq : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [hsq]
    · change longTermField table1Params 1 y_eq ω₀ 2 = 0
      rw [longTermField_apply_two, linearDemand_def, table1Params_def]
      simp only [y_eq, ω₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have htraj_const : ∀ (t₀ T : ℝ) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T),
      EqOn (fun _ ↦ y_eq)
        (longTermTraj table1Params table1Params_nonneg 1 40 t₀ T htT ω (hω.on_Icc ht₀) y_eq)
        (Icc t₀ T) := fun t₀ T ht₀ htT ↦
    eqOn_longTermTraj table1Params table1Params_nonneg 1 40 t₀ T htT ω (hω.on_Icc ht₀)
      (y := y_eq) (x := fun _ ↦ y_eq) continuousOn_const fun s _ ↦ by
        dsimp only [ω]; rw [hfield]; simp
  have hy_dom : y_eq ∈ longTermStateDomain := by
    rw [mem_longTermStateDomain_iff]
    simp only [y_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hy_C' : y_eq ∈ longTermTargetSet table2LongTermConstraints := by
    rw [mem_longTermTargetSet_iff, table2LongTermConstraints_def]
    simp only [y_eq, mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hy_K : y_eq ∈ longTermConstraintSet table2LongTermConstraints :=
    longTermTargetSet_subset_constraintSet table2LongTermConstraints_valid hy_C'
  have hy_viab : y_eq ∈ longTermViabilityKernel table1Params table1Params_nonneg 1 40
      table2LongTermConstraints := by
    rw [mem_longTermViabilityKernel_iff]
    refine ⟨hy_dom, ω, hω, fun s hs0 ↦ ?_⟩
    rw [← htraj_const 0 s le_rfl hs0 ⟨hs0, le_rfl⟩]
    exact hy_C'
  have hviab_ne : (longTermViabilityKernel table1Params table1Params_nonneg 1 40
      table2LongTermConstraints).Nonempty := ⟨y_eq, hy_viab⟩
  have hy_cap : y_eq ∈ longTermCaptureBasin table1Params table1Params_nonneg 1 40
      table2LongTermConstraints 1 0 := by
    rw [mem_longTermCaptureBasin_iff]
    refine ⟨hy_dom, le_rfl, zero_le_one, ω, hω, ?_, fun s hs_mem ↦ ?_⟩
    · rw [← htraj_const 0 1 le_rfl zero_le_one ⟨zero_le_one, le_rfl⟩]; exact hy_viab
    · rw [← htraj_const 0 1 le_rfl zero_le_one ⟨hs_mem.1.le, hs_mem.2.le⟩]; exact hy_K
  have hv_le : longTermCaptureValue table1Params table1Params_nonneg 1 40
      table2LongTermConstraints 1 0 y_eq ≤ 0 := by
    have hp_min : 0 < table2LongTermConstraints.prodMin := by
      rw [table2LongTermConstraints_def]; norm_num
    have hq_min : 0 < table2LongTermConstraints.qualMin := by
      rw [table2LongTermConstraints_def]; norm_num
    have hi_min : 0 < table2LongTermConstraints.invMin := by
      rw [table2LongTermConstraints_def]; norm_num
    have hcap_eq := longTermCaptureBasin_eq table1Params_nonneg table1Params_pMin_le_pMax
      (by norm_num : (0 : ℝ) ≤ 40) 1 table2LongTermConstraints_valid hp_min hq_min hi_min
      hviab_ne le_rfl zero_le_one
    exact (hcap_eq ▸ hy_cap).2
  exact ⟨hy_viab, hviab_ne, hy_cap, hv_le⟩

end Table2NonVacuity

end Papers.arxiv_2509_12205

end
