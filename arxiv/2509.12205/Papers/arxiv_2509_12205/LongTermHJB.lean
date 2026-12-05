module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Mustapha Serhani, Nadia
   Raissi, "Dynamic Decision Modeling for Viable Short and Long Term Production Policies: An HJB
   Approach", arXiv:2509.12205, https://arxiv.org/abs/2509.12205. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.ObstacleHJB
public import Papers.arxiv_2509_12205.LongTermViability

import PaperLib.Analysis.Viscosity.ObstacleComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Long-Term Dynamic Programming, Regularity, Stationary Obstacle HJB, and Table 2 Witnesses

Formalizes the remainder of Section 5.1 (`main.tex` lines 708–779) and the Table 2 equilibrium
verification (`main.tex` lines 1050–1056) of Bouhmady–Serhani–Raissi:

1. **Dynamic Programming Principle (`eq. (DDP_2)`)**: `longTermViabValue_dpp` for the stationary
   time-shifted infinite-horizon value function `longTermViabValue`.
2. **Global `1`-Lipschitz continuity and linear growth**: `abs_longTermViabValue_sub_le`,
   `lipschitzWith_longTermViabValue`, `continuous_longTermViabValue`, and
   `abs_longTermViabValue_le_growth`.
3. **Theorem `HJBV_long(ii)`**: stationary discounted obstacle HJB viscosity subsolution,
   supersolution, solution, and comparison uniqueness
   (`longTermViabValue_isStationaryObstacleHJSubsolutionOn`,
   `longTermViabValue_isStationaryObstacleHJSupersolutionOn`,
   `longTermViabValue_isStationaryObstacleHJSolutionOn`, `longTermViabValue_unique`).
4. **Statement-discrepancy witness (`paperLongTermViabValue_literal_not_hjb1`)**: proves that the
   literal `eq. (uti_viab)` expression `longTermViabValueLiteral` at `t₁ = 1` violates the
   obstacle supersolution condition of `HJB1` on `Set.univ` for `table1Params` and
   `table2LongTermConstraints`.
5. **Table 2 non-vacuity (`table2_longTermViab_nonvacuous`)**: exhibits a controlled equilibrium
   inside `C'` proving `longTermViabilityKernel` is nonempty and `longTermViabValue ≤ 0` there.

## Main declarations

* `longTermViabValue_dpp`, `abs_longTermViabValue_sub_le`, `lipschitzWith_longTermViabValue`,
  `continuous_longTermViabValue`, `abs_longTermViabValue_le_growth`.
* `longTermViabValue_isStationaryObstacleHJSubsolutionOn`,
  `longTermViabValue_isStationaryObstacleHJSupersolutionOn`,
  `longTermViabValue_isStationaryObstacleHJSolutionOn`, `longTermViabValue_unique`.
* `paperLongTermViabValue_literal_not_supersol`, `paperLongTermViabValue_literal_not_hjb1`,
  `table2_longTermViab_nonvacuous`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Section 5.1 Theorem `HJBV_long(ii)` (`lines 708–779`) and Section 6.2 Table 2
(`lines 1050–1056`).

## Formalization notes

* Equation `uti_viab` vs `HJB1` (`lines 687, 711`): for `t₁ > 0`, the literal factor `e^{-λ θ}`
  over `θ ∈ (t₁, ∞)` equals `e^{-λ t₁} ṽ(y)` (`longTermViabValueLiteral_eq`) rather than `ṽ(y)`,
  so at `y_out = (18/11, 30, 70/11)` with `t₁ = 1` it violates the obstacle bound
  `u ≥ ṽ₀` and fails `IsStationaryObstacleHJSupersolutionOn`
  (`paperLongTermViabValue_literal_not_supersol`, `paperLongTermViabValue_literal_not_hjb1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12205

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

/-! ### 1. Private Helpers -/

section Helpers

private lemma abs_max_sub_max_le {a b c d C : ℝ} (h1 : |a - c| ≤ C) (h2 : |b - d| ≤ C) :
    |max a b - max c d| ≤ C := by
  obtain ⟨h1l, h1r⟩ := abs_sub_le_iff.mp h1
  obtain ⟨h2l, h2r⟩ := abs_sub_le_iff.mp h2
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

private lemma s_mul_exp_neg_le {a s : ℝ} (ha : 0 < a) :
    s * Real.exp (-a * s) ≤ 1 / a := by
  have hbound : a * s ≤ Real.exp (a * s) := by linarith [Real.add_one_le_exp (a * s)]
  have hdiv : s ≤ Real.exp (a * s) / a := (le_div_iff₀' ha).mpr hbound
  calc s * Real.exp (-a * s)
    _ ≤ (Real.exp (a * s) / a) * Real.exp (-a * s) :=
        mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
    _ = (Real.exp (a * s) * Real.exp (-a * s)) / a := by ring
    _ = 1 / a := by rw [← Real.exp_add, show a * s + -a * s = 0 by ring, Real.exp_zero]

private lemma abs_exp_mul_targetPenalty_le {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControl P sbar ω)
    (y : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 ≤ s) :
    |Real.exp (-lam * s) *
        longTermTargetPenalty L (longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s)| ≤
      |longTermTargetPenalty L 0| + ‖y‖ +
        (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) /
          (lam - longTermFieldLip P U) := by
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ longTermStateDomain := by
    rw [mem_longTermStateDomain_iff]; exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hlam_pos : 0 < lam := (one_le_longTermFieldLip P U).trans_lt hlam |> lt_trans zero_lt_one
  have hdiff_pos : 0 < lam - longTermFieldLip P U := sub_pos.mpr hlam
  have hpen := HamiltonJacobi.abs_signedDist_le_add_dist (M := longTermTargetSet L)
    (Ω := longTermStateDomain) (x := longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s) hx₀
  rw [← longTermTargetPenalty_def, ← longTermTargetPenalty_def] at hpen
  have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s
    ⟨hs, le_rfl⟩
  rw [sub_zero] at hdisp
  have hdist : dist (longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s) 0 ≤
      ‖y‖ + ‖longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s - y‖ := by
    rw [dist_zero_right]
    have htri : longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s =
        y + (longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s - y) := by abel
    conv_lhs => rw [htri]
    exact norm_add_le _ _
  have hexp1 : Real.exp (-lam * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) hs)
  have hexp2 : Real.exp (-lam * s) * (Real.exp (longTermFieldLip P U * s) * s) ≤
      1 / (lam - longTermFieldLip P U) := by
    have heq : Real.exp (-lam * s) * (Real.exp (longTermFieldLip P U * s) * s) =
        s * Real.exp (-(lam - longTermFieldLip P U) * s) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    rw [heq]
    exact s_mul_exp_neg_le hdiff_pos
  have hc_nn : 0 ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖ :=
    add_nonneg (longTermFieldBound_nonneg P U sbar)
      (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg _))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-lam * s) *
        |longTermTargetPenalty L (longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s)|
    _ ≤ Real.exp (-lam * s) *
          (|longTermTargetPenalty L 0| + ‖y‖ +
            (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
              Real.exp (longTermFieldLip P U * s) * s) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        linarith [hpen, hdist, hdisp]
    _ = Real.exp (-lam * s) * (|longTermTargetPenalty L 0| + ‖y‖) +
          (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
            (Real.exp (-lam * s) * (Real.exp (longTermFieldLip P U * s) * s)) := by ring
    _ ≤ 1 * (|longTermTargetPenalty L 0| + ‖y‖) +
          (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
            (1 / (lam - longTermFieldLip P U)) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hexp2 hc_nn)
        exact mul_le_mul_of_nonneg_right hexp1 (by positivity)
    _ = |longTermTargetPenalty L 0| + ‖y‖ +
          (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) /
            (lam - longTermFieldLip P U) := by ring

private lemma bddAbove_longTermTrajSup {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω})
    (y : EuclideanSpace ℝ (Fin 3)) :
    BddAbove (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
      Real.exp (-lam * s.1) *
        longTermTargetPenalty L
          (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1)) := by
  refine ⟨|longTermTargetPenalty L 0| + ‖y‖ +
    (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) /
      (lam - longTermFieldLip P U), ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (le_abs_self _).trans (abs_exp_mul_targetPenalty_le hP L hlam ω.1 ω.2 y s.2)

private lemma longTermTraj_restrict_Icc {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) {h s : ℝ} (hh : 0 ≤ h) (hs0 : 0 ≤ s) (hsh : s ≤ h) {ω : ℝ → ℝ × ℝ}
    (hω : IsAdmissibleLongTermControl P sbar ω) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermTraj P hP U sbar 0 h hh ω (hω.on_Icc le_rfl) y s =
      longTermTraj P hP U sbar 0 s hs0 ω (hω.on_Icc le_rfl) y s := by
  have h1 := longTermTraj_restrict P hP U sbar 0 s h hs0 hsh ω (hω.on_Icc le_rfl) y ⟨hs0, le_rfl⟩
  have h2 := longTermTraj_congr_control P hP U sbar 0 s hs0
    ((hω.on_Icc le_rfl).mono_Icc le_rfl hsh) (hω.on_Icc le_rfl) EventuallyEq.rfl y ⟨hs0, le_rfl⟩
  exact h1.symm.trans h2

private lemma bddAbove_longTermSegmentSup {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω})
    (y : EuclideanSpace ℝ (Fin 3)) {h : ℝ} (hh : 0 ≤ h) :
    BddAbove (Set.range fun s : Icc (0 : ℝ) h ↦
      Real.exp (-lam * s.1) *
        longTermTargetPenalty L
          (longTermTraj P hP U sbar 0 h hh ω.1 (ω.2.on_Icc le_rfl) y s.1)) := by
  obtain ⟨M, hM⟩ := bddAbove_longTermTrajSup hP L hlam ω y
  refine ⟨M, ?_⟩
  rintro _ ⟨s, rfl⟩
  dsimp only
  rw [longTermTraj_restrict_Icc hP U sbar hh s.2.1 s.2.2 ω.2 y]
  exact hM ⟨⟨s.1, s.2.1⟩, rfl⟩

private lemma exists_fderiv_bound_space {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 1 φ x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, ‖y - x₀‖ ≤ δ →
      |φ y - φ x₀ - inner ℝ (gradient φ x₀) (y - x₀)| ≤ ε * ‖y - x₀‖ := by
  have hgrad := (hφ.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
  have hbound := (Asymptotics.isLittleO_iff.mp hgrad.isLittleO) hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hbound
  refine ⟨δ / 2, half_pos hδ_pos, fun y hy ↦ ?_⟩
  have hy_ball : y ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hpt : ‖φ y - φ x₀ - (InnerProductSpace.toDual ℝ E (gradient φ x₀)) (y - x₀)‖ ≤
      ε * ‖y - x₀‖ := hδ hy_ball
  simpa only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] using hpt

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

/-! ### 2. Dynamic Programming Principle (`eq. (DDP_2)`) -/

section DPP

/-- Dynamic Programming Principle (`eq. (DDP_2)`) for `longTermViabValue`. -/
theorem longTermViabValue_dpp {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} (L : LongTermConstraints)
    (hlam : longTermFieldLip P U < lam) {h : ℝ} (hh : 0 ≤ h) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermViabValue P hP U sbar lam L y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
        max (Real.exp (-lam * h) *
            longTermViabValue P hP U sbar lam L
              (longTermTraj P hP U sbar 0 h hh ω.1 (ω.2.on_Icc le_rfl) y h))
          (sSup (Set.range fun s : Icc (0 : ℝ) h ↦
            Real.exp (-lam * s.1) *
              longTermTargetPenalty L
                (longTermTraj P hP U sbar 0 h hh ω.1 (ω.2.on_Icc le_rfl) y s.1)))) := by
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  let D : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} → ℝ := fun ω ↦
    max (Real.exp (-lam * h) *
        longTermViabValue P hP U sbar lam L
          (longTermTraj P hP U sbar 0 h hh ω.1 (ω.2.on_Icc le_rfl) y h))
      (sSup (Set.range fun s : Icc (0 : ℝ) h ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 h hh ω.1 (ω.2.on_Icc le_rfl) y s.1)))
  have hD_bdd : BddBelow (Set.range D) := by
    refine ⟨longTermTargetPenalty L y, ?_⟩
    rintro _ ⟨ω, rfl⟩
    refine le_max_of_le_right ?_
    have h0 : longTermTargetPenalty L y =
        Real.exp (-lam * (0 : ℝ)) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 h hh ω.1 (ω.2.on_Icc le_rfl) y 0) := by
      simp [longTermTraj_initial]
    rw [h0]
    exact le_csSup (bddAbove_longTermSegmentSup hP L hlam ω y hh) ⟨⟨0, ⟨le_rfl, hh⟩⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω₁, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let x₁ := longTermTraj P hP U sbar 0 h hh ω₁.1 (ω₁.2.on_Icc le_rfl) y
    let z := x₁ h
    have hε_pos : 0 < ε * Real.exp (lam * h) := mul_pos hε (Real.exp_pos _)
    have hlt_z : longTermViabValue P hP U sbar lam L z <
        longTermViabValue P hP U sbar lam L z + ε * Real.exp (lam * h) :=
      lt_add_of_pos_right _ hε_pos
    rw [longTermViabValue_def] at hlt_z
    have hBdd_z := bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam z
    have hne_z : (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
        sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
          Real.exp (-lam * s.1) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) z s.1))).Nonempty :=
      ⟨_, ω₀, rfl⟩
    obtain ⟨_, ⟨ω₂, rfl⟩, hω₂_lt⟩ := (csInf_lt_iff hBdd_z hne_z).mp hlt_z
    rw [← longTermViabValue_def] at hω₂_lt
    let ωg : ℝ → ℝ × ℝ := fun t ↦ if t < h then ω₁.1 t else ω₂.1 (t - h)
    have hωg : IsAdmissibleLongTermControl P sbar ωg :=
      ⟨Measurable.ite measurableSet_Iio ω₁.2.1 (ω₂.2.1.comp (measurable_id.sub_const h)),
        fun t ht ↦ by
          by_cases hlt : t < h
          · simp only [ωg, hlt, ↓reduceIte]; exact ω₁.2.2 t ht
          · simp only [ωg, hlt, ↓reduceIte]
            exact ω₂.2.2 (t - h) (sub_nonneg.mpr (not_lt.mp hlt))⟩
    have hcon_left : EqOn (longTermTraj P hP U sbar 0 h hh ωg (hωg.on_Icc le_rfl) y) x₁
        (Icc 0 h) := by
      refine longTermTraj_congr_control P hP U sbar 0 h hh (hωg.on_Icc le_rfl)
        (ω₁.2.on_Icc le_rfl) ?_ y
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ h by simp [ae_iff, measure_singleton]] with t hne ht
      have hlt : t < h := lt_of_le_of_ne ht.2 hne
      simp [ωg, hlt]
    have hsup_le : sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ωg (hωg.on_Icc le_rfl) y s.1)) ≤
        D ω₁ + ε := by
      refine csSup_le ⟨_, ⟨0, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨⟨s, hs0⟩, rfl⟩
      dsimp only
      rcases le_or_gt s h with hsh | hhs
      · have htraj_eq : longTermTraj P hP U sbar 0 s hs0 ωg (hωg.on_Icc le_rfl) y s = x₁ s := by
          rw [← longTermTraj_restrict_Icc hP U sbar hh hs0 hsh hωg y]
          exact hcon_left ⟨hs0, hsh⟩
        rw [htraj_eq]
        have hmem := le_csSup (bddAbove_longTermSegmentSup hP L hlam ω₁ y hh)
          ⟨⟨s, ⟨hs0, hsh⟩⟩, rfl⟩
        exact hmem.trans ((le_max_right _ _).trans (le_add_of_nonneg_right hε.le))
      · let r := s - h
        have hr : 0 ≤ r := sub_nonneg.mpr hhs.le
        have hshift := longTermTraj_shift hP U sbar hh hr hωg y r ⟨hr, le_rfl⟩
        have hend := longTermTraj_end_congr hP U sbar hs0 (by linarith : 0 ≤ h + r)
          (by dsimp only [r]; ring : s = h + r) (hωg.on_Icc le_rfl) (hωg.on_Icc le_rfl) y
        have hz_eq : longTermTraj P hP U sbar 0 h hh ωg (hωg.on_Icc le_rfl) y h = z :=
          hcon_left ⟨hh, le_rfl⟩
        have hcon_right :
            longTermTraj P hP U sbar 0 r hr (fun τ ↦ ωg (τ + h))
              ((isBoxControl_shift hh hωg).on_Icc le_rfl) z r =
            longTermTraj P hP U sbar 0 r hr ω₂.1 (ω₂.2.on_Icc le_rfl) z r := by
          refine longTermTraj_congr_control P hP U sbar 0 r hr _ _ ?_ z ⟨hr, le_rfl⟩
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
          exact Eventually.of_forall fun τ hτ ↦ by
            have hnt : ¬ τ + h < h := by linarith [hτ.1]
            simp [ωg, hnt]
        rw [hend, hshift, hz_eq, hcon_right]
        have hsup_r := le_csSup (bddAbove_longTermTrajSup hP L hlam ω₂ z) ⟨⟨r, hr⟩, rfl⟩
        dsimp only at hsup_r
        have hbound_r := hsup_r.trans hω₂_lt.le
        have hexp_split : Real.exp (-lam * s) = Real.exp (-lam * h) * Real.exp (-lam * r) := by
          rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
        have hexp_cancel : Real.exp (-lam * h) * (ε * Real.exp (lam * h)) = ε := by
          rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        calc Real.exp (-lam * s) *
              longTermTargetPenalty L
                (longTermTraj P hP U sbar 0 r hr ω₂.1 (ω₂.2.on_Icc le_rfl) z r)
          _ = Real.exp (-lam * h) * (Real.exp (-lam * r) *
                longTermTargetPenalty L
                  (longTermTraj P hP U sbar 0 r hr ω₂.1 (ω₂.2.on_Icc le_rfl) z r)) := by
              rw [hexp_split, mul_assoc]
          _ ≤ Real.exp (-lam * h) *
                (longTermViabValue P hP U sbar lam L z + ε * Real.exp (lam * h)) :=
              mul_le_mul_of_nonneg_left hbound_r (Real.exp_nonneg _)
          _ = Real.exp (-lam * h) * longTermViabValue P hP U sbar lam L z + ε := by
              rw [mul_add, hexp_cancel]
          _ ≤ D ω₁ + ε := add_le_add (le_max_left _ _) le_rfl
    rw [longTermViabValue_def]
    exact (csInf_le (bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam y)
      ⟨⟨ωg, hωg⟩, rfl⟩).trans hsup_le
  · rw [longTermViabValue_def]
    refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    dsimp only
    refine (csInf_le hD_bdd ⟨ω, rfl⟩).trans (max_le ?_ ?_)
    · let ω' : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
        ⟨fun τ ↦ ω.1 (τ + h), isBoxControl_shift hh ω.2⟩
      let z := longTermTraj P hP U sbar 0 h hh ω.1 (ω.2.on_Icc le_rfl) y h
      have hv_le : longTermViabValue P hP U sbar lam L z ≤
          sSup (Set.range fun r : {r : ℝ // 0 ≤ r} ↦
            Real.exp (-lam * r.1) *
              longTermTargetPenalty L
                (longTermTraj P hP U sbar 0 r.1 r.2 ω'.1 (ω'.2.on_Icc le_rfl) z r.1)) := by
        rw [longTermViabValue_def]
        exact csInf_le (bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam z) ⟨ω', rfl⟩
      have hexp_pos : 0 < Real.exp (-lam * h) := Real.exp_pos _
      let S_full := sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1))
      have hsup_shift : sSup (Set.range fun r : {r : ℝ // 0 ≤ r} ↦
          Real.exp (-lam * r.1) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 r.1 r.2 ω'.1 (ω'.2.on_Icc le_rfl) z r.1)) ≤
          S_full / Real.exp (-lam * h) := by
        refine csSup_le ⟨_, ⟨0, le_rfl⟩, rfl⟩ ?_
        rintro _ ⟨⟨r, hr⟩, rfl⟩
        rw [le_div_iff₀ hexp_pos]
        dsimp only [ω', z]
        have hsh := longTermTraj_shift hP U sbar hh hr ω.2 y r ⟨hr, le_rfl⟩
        rw [← hsh]
        have hexp_comb : Real.exp (-lam * r) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 (h + r) (add_nonneg hh hr) ω.1 (ω.2.on_Icc le_rfl) y
                (h + r)) *
            Real.exp (-lam * h) =
            Real.exp (-lam * (h + r)) *
              longTermTargetPenalty L
                (longTermTraj P hP U sbar 0 (h + r) (add_nonneg hh hr) ω.1 (ω.2.on_Icc le_rfl) y
                  (h + r)) := by
          have he : Real.exp (-lam * r) * Real.exp (-lam * h) = Real.exp (-lam * (h + r)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_right_comm, he]
        rw [hexp_comb]
        exact le_csSup (bddAbove_longTermTrajSup hP L hlam ω y) ⟨⟨h + r, add_nonneg hh hr⟩, rfl⟩
      calc Real.exp (-lam * h) * longTermViabValue P hP U sbar lam L z
        _ ≤ Real.exp (-lam * h) * (S_full / Real.exp (-lam * h)) :=
            mul_le_mul_of_nonneg_left (hv_le.trans hsup_shift) hexp_pos.le
        _ = S_full := mul_div_cancel₀ S_full hexp_pos.ne'
    · refine csSup_le ⟨_, ⟨0, ⟨le_rfl, hh⟩⟩, rfl⟩ ?_
      rintro _ ⟨s, rfl⟩
      dsimp only
      rw [longTermTraj_restrict_Icc hP U sbar hh s.2.1 s.2.2 ω.2 y]
      exact le_csSup (bddAbove_longTermTrajSup hP L hlam ω y) ⟨⟨s.1, s.2.1⟩, rfl⟩

end DPP

/-! ### 3. Global 1-Lipschitz Continuity and Linear Growth of `ṽ` -/

section Regularity

/-- Global `1`-Lipschitz continuity of `longTermViabValue`: `|ṽ(y) - ṽ(y')| ≤ ‖y - y'‖`. -/
theorem abs_longTermViabValue_sub_le {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} {L : LongTermConstraints}
    (hp_min : 0 < L.prodTargetMin) (hq_min : 0 < L.qualTargetMin)
    (hi_min : 0 < L.invTargetMin) (hlam : longTermFieldLip P U < lam)
    (y y' : EuclideanSpace ℝ (Fin 3)) :
    |longTermViabValue P hP U sbar lam L y - longTermViabValue P hP U sbar lam L y'| ≤
      ‖y - y'‖ := by
  have hNonempty : Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
    nonempty_admissibleLongTermControl hp hs
  rw [longTermViabValue_def, longTermViabValue_def]
  refine abs_csInf_range_sub_le
    (bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam y)
    (bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam y') fun ω ↦ ?_
  have hsup_le : ∀ z z',
      sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) z s.1)) -
      sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) z' s.1)) ≤
        ‖z - z'‖ := fun z z' ↦ by
    have hle : sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) z s.1)) ≤
        sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
          Real.exp (-lam * s.1) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) z' s.1)) +
          ‖z - z'‖ := by
      refine csSup_le ⟨_, ⟨0, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨⟨s, hs0⟩, rfl⟩
      let xs := longTermTraj P hP U sbar 0 s hs0 ω.1 (ω.2.on_Icc le_rfl) z s
      let xs' := longTermTraj P hP U sbar 0 s hs0 ω.1 (ω.2.on_Icc le_rfl) z' s
      have hg := (lipschitzWith_longTermTargetPenalty hp_min hq_min hi_min).dist_le_mul xs xs'
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hg
      have htraj := norm_longTermTraj_sub_le P hP U sbar 0 s hs0 ω.1 (ω.2.on_Icc le_rfl) z z' s
        ⟨hs0, le_rfl⟩
      rw [sub_zero] at htraj
      have hexp : Real.exp (-lam * s) * Real.exp (longTermFieldLip P U * s) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        nlinarith [hlam, hs0]
      have hdiff_bd : Real.exp (-lam * s) * longTermTargetPenalty L xs -
          Real.exp (-lam * s) * longTermTargetPenalty L xs' ≤ ‖z - z'‖ := by
        calc Real.exp (-lam * s) * longTermTargetPenalty L xs -
              Real.exp (-lam * s) * longTermTargetPenalty L xs'
          _ = Real.exp (-lam * s) * (longTermTargetPenalty L xs - longTermTargetPenalty L xs') := by
              ring
          _ ≤ Real.exp (-lam * s) * ‖xs - xs'‖ :=
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hg) (Real.exp_nonneg _)
          _ ≤ Real.exp (-lam * s) * (Real.exp (longTermFieldLip P U * s) * ‖z - z'‖) :=
              mul_le_mul_of_nonneg_left htraj (Real.exp_nonneg _)
          _ = (Real.exp (-lam * s) * Real.exp (longTermFieldLip P U * s)) * ‖z - z'‖ := by ring
          _ ≤ 1 * ‖z - z'‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
          _ = ‖z - z'‖ := one_mul _
      have hmem := le_csSup (bddAbove_longTermTrajSup hP L hlam ω z') ⟨⟨s, hs0⟩, rfl⟩
      dsimp only at hmem ⊢
      linarith
    linarith
  exact abs_sub_le_iff.mpr ⟨hsup_le y y', by simpa only [norm_sub_rev] using hsup_le y' y⟩

/-- `longTermViabValue P hP U sbar lam L` is globally `1`-Lipschitz. -/
theorem lipschitzWith_longTermViabValue {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} {L : LongTermConstraints}
    (hp_min : 0 < L.prodTargetMin) (hq_min : 0 < L.qualTargetMin)
    (hi_min : 0 < L.invTargetMin) (hlam : longTermFieldLip P U < lam) :
    LipschitzWith 1 (longTermViabValue P hP U sbar lam L) :=
  LipschitzWith.of_dist_le_mul fun y y' ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_longTermViabValue_sub_le hP hp hs hp_min hq_min hi_min hlam y y'

/-- Global continuity of `longTermViabValue P hP U sbar lam L`. -/
theorem continuous_longTermViabValue {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} {L : LongTermConstraints}
    (hp_min : 0 < L.prodTargetMin) (hq_min : 0 < L.qualTargetMin)
    (hi_min : 0 < L.invTargetMin) (hlam : longTermFieldLip P U < lam) :
    Continuous (longTermViabValue P hP U sbar lam L) :=
  (lipschitzWith_longTermViabValue hP hp hs hp_min hq_min hi_min hlam).continuous

/-- Global linear growth bound `|ṽ(y)| ≤ M * (1 + ‖y‖)` for `longTermViabValue`. -/
theorem abs_longTermViabValue_le_growth {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} (L : LongTermConstraints)
    (hlam : longTermFieldLip P U < lam) :
    ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin 3),
      |longTermViabValue P hP U sbar lam L y| ≤ M * (1 + ‖y‖) := by
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  let C₀ : ℝ := |longTermTargetPenalty L 0| +
    longTermFieldBound P U sbar / (lam - longTermFieldLip P U)
  let C₁ : ℝ := 1 + longTermFieldLip P U / (lam - longTermFieldLip P U)
  refine ⟨max C₀ C₁, fun y ↦ ?_⟩
  let B : ℝ := C₀ + C₁ * ‖y‖
  have hsup_bd : ∀ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω},
      |sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1))| ≤ B := by
    intro ω
    have hpt : ∀ s : {s : ℝ // 0 ≤ s},
        |Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1)| ≤ B := fun s ↦ by
      have h0 := abs_exp_mul_targetPenalty_le hP L hlam ω.1 ω.2 y s.2
      have hB : |longTermTargetPenalty L 0| + ‖y‖ +
          (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) /
            (lam - longTermFieldLip P U) = B := by
        dsimp only [B, C₀, C₁]; ring
      linarith
    have hlo : -B ≤ sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1)) := by
      have h0 := le_csSup (bddAbove_longTermTrajSup hP L hlam ω y) ⟨⟨0, le_rfl⟩, rfl⟩
      have h0b := (abs_le.mp (hpt ⟨0, le_rfl⟩)).1
      dsimp only at h0 h0b
      linarith
    have hhi : sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1)) ≤ B := by
      refine csSup_le ⟨_, ⟨0, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨s, rfl⟩
      exact (abs_le.mp (hpt s)).2
    exact abs_le.mpr ⟨hlo, hhi⟩
  rw [longTermViabValue_def]
  have hv_hi : sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1))) ≤ B :=
    (csInf_le (bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam y) ⟨ω₀, rfl⟩).trans
      (abs_le.mp (hsup_bd ω₀)).2
  have hv_lo : -B ≤ sInf (Set.range fun ω :
      {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1))) := by
    refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    exact (abs_le.mp (hsup_bd ω)).1
  have hB_le : B ≤ max C₀ C₁ * (1 + ‖y‖) := by
    have h1 : C₀ ≤ max C₀ C₁ := le_max_left C₀ C₁
    have h2 : C₁ ≤ max C₀ C₁ := le_max_right C₀ C₁
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    dsimp only [B]
    nlinarith
  exact (abs_le.mpr ⟨hv_lo, hv_hi⟩).trans hB_le

end Regularity

/-! ### 4. Theorem `HJBV_long(ii)`: Stationary Obstacle HJB Solution and Uniqueness -/

section StationaryHJB

/-- Viscosity subsolution property of `longTermViabValue` for the stationary obstacle HJB
equation (`Theorem HJBV_long(ii)`). -/
theorem longTermViabValue_isStationaryObstacleHJSubsolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ}
    {L : LongTermConstraints} (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin)
    (hlam : longTermFieldLip P U < lam) :
    HamiltonJacobi.IsStationaryObstacleHJSubsolutionOn lam (longTermHamiltonian P U sbar)
      (longTermTargetPenalty L) Set.univ (longTermViabValue P hP U sbar lam L) := by
  rw [HamiltonJacobi.isStationaryObstacleHJSubsolutionOn_iff]
  intro x₀ φ hφ ht
  rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_univ] at ht
  rcases ht with ⟨_, hvφ, hle⟩
  by_cases hobst : longTermViabValue P hP U sbar lam L x₀ ≤ longTermTargetPenalty L x₀
  · exact min_le_of_right_le (sub_nonpos.mpr hobst)
  · push Not at hobst
    refine min_le_of_left_le ?_
    rw [longTermHamiltonian_def]
    have hsup_le : sSup ((fun ω ↦ -inner ℝ (longTermField P U x₀ ω) (gradient φ x₀)) ''
        longTermControlBox P sbar) ≤ -(lam * longTermViabValue P hP U sbar lam L x₀) := by
      refine csSup_le ((nonempty_longTermControlBox hp hs).image _) ?_
      rintro _ ⟨ω₀, hω₀, rfl⟩
      dsimp only
      let ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
        ⟨fun _ ↦ ω₀, isBoxControl_const hω₀⟩
      let x := longTermTraj P hP U sbar 0 1 zero_le_one ω.1 (ω.2.on_Icc le_rfl) x₀
      have hx_cont : ContinuousOn x (Icc 0 1) :=
        continuousOn_longTermTraj P hP U sbar 0 1 zero_le_one ω.1 (ω.2.on_Icc le_rfl) x₀
      have hpen_cont : ContinuousOn (fun s ↦ Real.exp (-lam * s) * longTermTargetPenalty L (x s))
          (Icc 0 1) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((continuous_longTermTargetPenalty hp_min hq_min hi_min).comp_continuousOn hx_cont)
      let m := (longTermTargetPenalty L x₀ + longTermViabValue P hP U sbar lam L x₀) / 2
      have hm_lt : m < longTermViabValue P hP U sbar lam L x₀ := by dsimp only [m]; linarith
      have hm_gt : longTermTargetPenalty L x₀ < m := by dsimp only [m]; linarith
      have hpen_ev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0,
          Real.exp (-lam * s) * longTermTargetPenalty L (x s) < m := by
        have h0 := (hpen_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto
        simp only [mul_zero, Real.exp_zero, one_mul, x, longTermTraj_initial] at h0
        exact h0 (Iio_mem_nhds hm_gt)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp hpen_ev
      have hx_tend : Tendsto x (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 x₀) := by
        have h0 := (hx_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto
        simpa only [x, longTermTraj_initial] using h0
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp (hx_tend hle)
      let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ longTermField P U (x (max 0 (min 1 r))) ω₀
      have hg_cont : Continuous g := by
        have hclamp : Continuous (fun r : ℝ ↦ max 0 (min 1 r)) :=
          continuous_const.max (continuous_const.min continuous_id)
        have hx_comp : Continuous (fun r : ℝ ↦ x (max 0 (min 1 r))) :=
          hx_cont.comp_continuous hclamp fun r ↦ ⟨le_max_left _ _,
            max_le zero_le_one (min_le_left _ _)⟩
        exact (continuous_longTermField P U).comp (hx_comp.prodMk continuous_const)
      let xExt : ℝ → EuclideanSpace ℝ (Fin 3) := fun h ↦ x₀ + ∫ r in (0 : ℝ)..h, g r
      have hxExt_eq : ∀ h ∈ Icc (0 : ℝ) 1, xExt h = x h := fun h hh ↦ by
        have hx_int := longTermTraj_eq_add_intervalIntegral P hP U sbar 0 1 zero_le_one ω.1
          (ω.2.on_Icc le_rfl) x₀ h hh
        have hcon : (∫ r in (0 : ℝ)..h, g r) =
            ∫ r in (0 : ℝ)..h, longTermField P U (x r) (ω.1 r) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le hh.1] at hr
          have hmax : max 0 (min 1 r) = r := by
            rw [min_eq_right (hr.2.trans hh.2), max_eq_right hr.1]
          dsimp only [g, ω]
          rw [hmax]
        dsimp only [xExt, x]
        rw [hcon, ← hx_int]
      have hxExt_deriv : HasDerivAt xExt (longTermField P U x₀ ω₀) 0 := by
        have hint : HasDerivAt (fun h ↦ ∫ r in (0 : ℝ)..h, g r) (g 0) 0 :=
          intervalIntegral.integral_hasDerivAt_right
            (hg_cont.intervalIntegrable 0 0)
            hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
            hg_cont.continuousAt
        have hg0 : g 0 = longTermField P U x₀ ω₀ := by
          dsimp only [g]
          rw [min_eq_right zero_le_one, max_eq_right le_rfl]
          simp only [x, longTermTraj_initial]
        simpa only [xExt, hg0] using hint.const_add x₀
      have hφ_grad := (hφ.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
      have hxExt0 : xExt 0 = x₀ := by simp [xExt]
      have hφ_comp : HasDerivAt (fun h ↦ φ (xExt h))
          (inner ℝ (gradient φ x₀) (longTermField P U x₀ ω₀)) 0 := by
        have hφ_grad0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
            (gradient φ x₀)) (xExt 0) := hxExt0.symm ▸ hφ_grad
        have hc := hφ_grad0.comp_hasDerivAt 0 hxExt_deriv
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
      have hexp_deriv : HasDerivAt (fun h : ℝ ↦ Real.exp (-lam * h)) (-lam) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
        simpa only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul] using h1
      let ψ : ℝ → ℝ := fun h ↦ Real.exp (-lam * h) * φ (xExt h)
      have hψ_deriv : HasDerivAt ψ
          (-lam * φ x₀ + inner ℝ (gradient φ x₀) (longTermField P U x₀ ω₀)) 0 := by
        have hm := hexp_deriv.mul hφ_comp
        convert hm using 1
        simp only [mul_zero, Real.exp_zero, one_mul, hxExt0]
      have hψ_ge : ∀ᶠ h in 𝓝[>] (0 : ℝ), ψ 0 ≤ ψ h := by
        have hIoo : Ioo (0 : ℝ) (min 1 (min δ₁ δ₂)) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos))
        filter_upwards [hIoo] with h hh
        have hh0 : 0 ≤ h := hh.1.le
        have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
        have hh_ball1 : h ∈ Metric.ball (0 : ℝ) δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
          exact hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hh_ball2 : h ∈ Metric.ball (0 : ℝ) δ₂ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]
          exact hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hv_le_phi : longTermViabValue P hP U sbar lam L (x h) ≤ φ (x h) :=
          hδ₂ ⟨hh_ball2, hh0, hh1⟩
        have hsup_lt : sSup (Set.range fun s : Icc (0 : ℝ) h ↦
            Real.exp (-lam * s.1) *
              longTermTargetPenalty L
                (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ s.1)) <
            longTermViabValue P hP U sbar lam L x₀ := by
          have hle_m : sSup (Set.range fun s : Icc (0 : ℝ) h ↦
              Real.exp (-lam * s.1) *
                longTermTargetPenalty L
                  (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ s.1)) ≤ m := by
            refine csSup_le ⟨_, ⟨0, ⟨le_rfl, hh0⟩⟩, rfl⟩ ?_
            rintro _ ⟨⟨s, hs_mem⟩, rfl⟩
            have hres := longTermTraj_restrict_Icc hP U sbar hh0 hs_mem.1 hs_mem.2 ω.2 x₀
            have hres1 := longTermTraj_restrict_Icc hP U sbar zero_le_one hs_mem.1
              (hs_mem.2.trans hh1) ω.2 x₀
            dsimp only
            rw [hres, ← hres1]
            have hs_ball1 : s ∈ Metric.ball (0 : ℝ) δ₁ := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs_mem.1]
              exact hs_mem.2.trans_lt (by
                rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1] at hh_ball1
                exact hh_ball1)
            exact (hδ₁ ⟨hs_ball1, hs_mem.1, hs_mem.2.trans hh1⟩).le
          exact hle_m.trans_lt hm_lt
        have hdpp := longTermViabValue_dpp hP hp hs L hlam hh0 x₀
        have hdpp_le : longTermViabValue P hP U sbar lam L x₀ ≤
            max (Real.exp (-lam * h) * longTermViabValue P hP U sbar lam L
                (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ h))
              (sSup (Set.range fun s : Icc (0 : ℝ) h ↦
                Real.exp (-lam * s.1) *
                  longTermTargetPenalty L
                    (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ s.1))) := by
          rw [hdpp]
          refine csInf_le ⟨longTermTargetPenalty L x₀, ?_⟩ ⟨ω, rfl⟩
          rintro _ ⟨ω', rfl⟩
          refine le_max_of_le_right ?_
          have h0 : longTermTargetPenalty L x₀ =
              Real.exp (-lam * (0 : ℝ)) *
                longTermTargetPenalty L
                  (longTermTraj P hP U sbar 0 h hh0 ω'.1 (ω'.2.on_Icc le_rfl) x₀ 0) := by
            simp [longTermTraj_initial]
          rw [h0]
          exact le_csSup (bddAbove_longTermSegmentSup hP L hlam ω' x₀ hh0)
            ⟨⟨0, ⟨le_rfl, hh0⟩⟩, rfl⟩
        have hxh_eq : longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ h = x h := by
          have h1 := longTermTraj_restrict_Icc hP U sbar hh0 hh0 le_rfl ω.2 x₀
          have h2 := longTermTraj_restrict_Icc hP U sbar zero_le_one hh0 hh1 ω.2 x₀
          exact h1.trans h2.symm
        rw [hxh_eq] at hdpp_le
        have hstep : longTermViabValue P hP U sbar lam L x₀ ≤
            Real.exp (-lam * h) * longTermViabValue P hP U sbar lam L (x h) := by
          rcases le_total
              (sSup (Set.range fun s : Icc (0 : ℝ) h ↦
                Real.exp (-lam * s.1) *
                  longTermTargetPenalty L
                    (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ s.1)))
              (Real.exp (-lam * h) * longTermViabValue P hP U sbar lam L (x h)) with hmax | hmax
          · rwa [max_eq_left hmax] at hdpp_le
          · rw [max_eq_right hmax] at hdpp_le
            exact absurd hdpp_le (not_le.mpr hsup_lt)
        have hψ0 : ψ 0 = φ x₀ := by simp [ψ, hxExt0]
        have hψh : ψ h = Real.exp (-lam * h) * φ (x h) := by
          dsimp only [ψ]; rw [hxExt_eq h ⟨hh0, hh1⟩]
        rw [hψ0, hψh, ← hvφ]
        exact hstep.trans (mul_le_mul_of_nonneg_left hv_le_phi (Real.exp_nonneg _))
      have hslope_lim := hψ_deriv.tendsto_slope_zero_right
      have hslope_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ h⁻¹ • (ψ (0 + h) - ψ 0) := by
        filter_upwards [hψ_ge, self_mem_nhdsWithin] with h hge hpos
        rw [smul_eq_mul, zero_add]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonneg.mpr hge)
      have hd_nn : 0 ≤ -lam * φ x₀ + inner ℝ (gradient φ x₀) (longTermField P U x₀ ω₀) :=
        ge_of_tendsto hslope_lim hslope_nn
      rw [real_inner_comm] at hd_nn
      rw [hvφ]
      linarith
    linarith

/-- Viscosity supersolution property of `longTermViabValue` for the stationary obstacle HJB
equation (`Theorem HJBV_long(ii)`). -/
theorem longTermViabValue_isStationaryObstacleHJSupersolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ}
    (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam) :
    HamiltonJacobi.IsStationaryObstacleHJSupersolutionOn lam (longTermHamiltonian P U sbar)
      (longTermTargetPenalty L) Set.univ (longTermViabValue P hP U sbar lam L) := by
  rw [HamiltonJacobi.isStationaryObstacleHJSupersolutionOn_iff]
  intro x₀ φ hφ ht
  rw [TauCeti.PDE.touchesFromBelowOn_iff, nhdsWithin_univ] at ht
  rcases ht with ⟨_, hvφ, hle⟩
  refine le_min ?_ (sub_nonneg.mpr (longTermTargetPenalty_le_longTermViabValue hP hp hs L hlam x₀))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlam_pos : 0 < lam := (one_le_longTermFieldLip P U).trans_lt hlam |> lt_trans zero_lt_one
  let g₀ := gradient φ x₀
  let C₀ := longTermFieldBound P U sbar + longTermFieldLip P U * ‖x₀‖
  let M_disp := C₀ * Real.exp (longTermFieldLip P U) + 1
  have hLip_nn : 0 ≤ longTermFieldLip P U := longTermFieldLip_nonneg P U
  have hC₀_nn : 0 ≤ C₀ := add_nonneg (longTermFieldBound_nonneg P U sbar)
    (mul_nonneg hLip_nn (norm_nonneg _))
  have hM_pos : 0 < M_disp := by dsimp only [M_disp]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hle
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_fderiv_bound_space hφ (ε := ε / (4 * M_disp)) (by positivity)
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) lam 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
    simpa only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul] using h1
  have hexp_lim := hexp_deriv.tendsto_slope_zero_right
  have hexp_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |h⁻¹ * (Real.exp (lam * h) - 1) - lam| < ε / (4 * (|φ x₀| + 1)) := by
    have hmem := Metric.ball_mem_nhds lam (by positivity : 0 < ε / (4 * (|φ x₀| + 1)))
    filter_upwards [hexp_lim hmem] with h hh
    simpa only [Set.mem_preimage, Metric.mem_ball, smul_eq_mul, zero_add, mul_zero, Real.exp_zero,
      Real.dist_eq] using hh
  have hexp_bd_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), Real.exp (lam * h) < 2 := by
    have hcont : ContinuousAt (fun h : ℝ ↦ Real.exp (lam * h)) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    have h0 : Tendsto (fun h : ℝ ↦ Real.exp (lam * h)) (𝓝[>] 0) (𝓝 (Real.exp (lam * 0))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact h0 (Iio_mem_nhds (by norm_num : Real.exp (lam * 0) < 2))
  let R_cap : ℝ := min (min 1 (ε / 8))
    (min (δ₁ / (2 * M_disp))
      (min (δ₂ / M_disp) (ε / (4 * (‖g₀‖ * longTermFieldLip P U * M_disp + 1)))))
  have hR_pos : 0 < R_cap := by
    dsimp only [R_cap]
    refine lt_min (lt_min zero_lt_one (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨h, hh_ev, hh_Ioo⟩ := ((hexp_ev.and hexp_bd_ev).and (Ioo_mem_nhdsGT hR_pos)).exists
  rcases hh_ev with ⟨hexp_err, hexp_lt2⟩
  have hh_pos : 0 < h := hh_Ioo.1
  have hh0 : 0 ≤ h := hh_pos.le
  have hh1 : h ≤ 1 := hh_Ioo.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh_eps : 2 * h ≤ ε / 4 := by
    have h1 := hh_Ioo.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hh_d1 : M_disp * h < δ₁ := by
    have h1 : h < δ₁ / (2 * M_disp) :=
      hh_Ioo.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 2 * M_disp * h < δ₁ := (lt_div_iff₀' (by positivity)).mp h1
    nlinarith
  have hh_d2 : M_disp * h ≤ δ₂ := by
    have h1 : h ≤ δ₂ / M_disp :=
      hh_Ioo.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (le_div_iff₀' hM_pos).mp h1
  have hh_lip : ‖g₀‖ * longTermFieldLip P U * M_disp * h ≤ ε / 4 := by
    have h1 : h ≤ ε / (4 * (‖g₀‖ * longTermFieldLip P U * M_disp + 1)) :=
      hh_Ioo.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : (‖g₀‖ * longTermFieldLip P U * M_disp + 1) * h ≤ ε / 4 := by
      have := (le_div_iff₀' (by positivity : 0 < 4 * (‖g₀‖ * longTermFieldLip P U * M_disp +
        1))).mp h1
      linarith
    nlinarith [hh0, norm_nonneg g₀, hLip_nn]
  have hdpp := longTermViabValue_dpp hP hp hs L hlam hh0 x₀
  have hlt_h2 : longTermViabValue P hP U sbar lam L x₀ <
      longTermViabValue P hP U sbar lam L x₀ + h ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos hh_pos)
  rw [hdpp] at hlt_h2
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  have hD_bdd : BddBelow (Set.range fun ω : {ω : ℝ →
    ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (Real.exp (-lam * h) * longTermViabValue P hP U sbar lam L
          (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ h))
        (sSup (Set.range fun s : Icc (0 : ℝ) h ↦
          Real.exp (-lam * s.1) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ s.1)))) := by
    refine ⟨longTermTargetPenalty L x₀, ?_⟩
    rintro _ ⟨ω', rfl⟩
    refine le_max_of_le_right ?_
    have h0 : longTermTargetPenalty L x₀ =
        Real.exp (-lam * (0 : ℝ)) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 h hh0 ω'.1 (ω'.2.on_Icc le_rfl) x₀ 0) := by
      simp [longTermTraj_initial]
    rw [h0]
    exact le_csSup (bddAbove_longTermSegmentSup hP L hlam ω' x₀ hh0) ⟨⟨0, ⟨le_rfl, hh0⟩⟩, rfl⟩
  have hD_ne : (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      max (Real.exp (-lam * h) * longTermViabValue P hP U sbar lam L
          (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ h))
        (sSup (Set.range fun s : Icc (0 : ℝ) h ↦
          Real.exp (-lam * s.1) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ s.1)))).Nonempty :=
    ⟨_, ω₀, rfl⟩
  obtain ⟨_, ⟨ω, rfl⟩, hω_lt⟩ := (csInf_lt_iff hD_bdd hD_ne).mp hlt_h2
  rw [← hdpp] at hω_lt
  let x := longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀
  have hx_disp : ∀ r ∈ Icc (0 : ℝ) h, ‖x r - x₀‖ ≤ M_disp * h := fun r hr ↦ by
    have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ r
      hr
    rw [sub_zero] at hdisp
    have hexp_r : Real.exp (longTermFieldLip P U * r) ≤ Real.exp (longTermFieldLip P U) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hLip_nn (hr.2.trans hh1))
    calc ‖x r - x₀‖
      _ ≤ C₀ * Real.exp (longTermFieldLip P U * r) * r := hdisp
      _ ≤ C₀ * Real.exp (longTermFieldLip P U) * h :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_r hC₀_nn) hr.2 hr.1 (by positivity)
      _ ≤ M_disp * h := by dsimp only [M_disp]; nlinarith [hh0]
  have hxh_ball1 : x h ∈ Metric.ball x₀ δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hx_disp h ⟨hh0, le_rfl⟩).trans_lt hh_d1
  have hφ_le_v : φ (x h) ≤ longTermViabValue P hP U sbar lam L (x h) := hδ₁ hxh_ball1
  have hφ_upper : φ (x h) - φ x₀ ≤ lam * h * φ x₀ + (ε / 4) * h + 2 * h ^ 2 := by
    have h1 : Real.exp (-lam * h) * φ (x h) ≤ φ x₀ + h ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hφ_le_v (Real.exp_nonneg (-lam * h))
      linarith [(le_max_left _ _).trans hω_lt.le, hvφ]
    have h2 : φ (x h) ≤ Real.exp (lam * h) * φ x₀ + Real.exp (lam * h) * h ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (lam * h))
      have he1 : Real.exp (lam * h) * (Real.exp (-lam * h) * φ (x h)) = φ (x h) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      linarith [he1]
    have hexp_taylor : |Real.exp (lam * h) - (1 + lam * h)| ≤ (ε / (4 * (|φ x₀| + 1))) * h := by
      have hmul : h * |h⁻¹ * (Real.exp (lam * h) - 1) - lam| ≤ h * (ε / (4 * (|φ x₀| + 1))) :=
        mul_le_mul_of_nonneg_left hexp_err.le hh0
      have heq : h * |h⁻¹ * (Real.exp (lam * h) - 1) - lam| =
          |Real.exp (lam * h) - (1 + lam * h)| := by
        calc h * |h⁻¹ * (Real.exp (lam * h) - 1) - lam|
          _ = |h| * |h⁻¹ * (Real.exp (lam * h) - 1) - lam| := by rw [abs_of_pos hh_pos]
          _ = |h * (h⁻¹ * (Real.exp (lam * h) - 1) - lam)| := (abs_mul _ _).symm
          _ = |Real.exp (lam * h) - (1 + lam * h)| := by
              congr 1; field_simp; ring
      linarith [heq]
    have hterm1 : (Real.exp (lam * h) - 1 - lam * h) * φ x₀ ≤ (ε / 4) * h := by
      have hsub : |Real.exp (lam * h) - 1 - lam * h| * |φ x₀| ≤ (ε / 4) * h := by
        have heq : Real.exp (lam * h) - 1 - lam * h = Real.exp (lam * h) - (1 + lam * h) := by ring
        rw [heq]
        calc |Real.exp (lam * h) - (1 + lam * h)| * |φ x₀|
          _ ≤ ((ε / (4 * (|φ x₀| + 1))) * h) * |φ x₀| :=
              mul_le_mul_of_nonneg_right hexp_taylor (abs_nonneg _)
          _ = (ε / 4) * h * (|φ x₀| / (|φ x₀| + 1)) := by field_simp
          _ ≤ (ε / 4) * h * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_one_of_le₀ (by linarith) (by positivity)
          _ = (ε / 4) * h := by ring
      calc (Real.exp (lam * h) - 1 - lam * h) * φ x₀
        _ ≤ |(Real.exp (lam * h) - 1 - lam * h) * φ x₀| := le_abs_self _
        _ = |Real.exp (lam * h) - 1 - lam * h| * |φ x₀| := abs_mul _ _
        _ ≤ (ε / 4) * h := hsub
    have hterm2 : Real.exp (lam * h) * h ^ 2 ≤ 2 * h ^ 2 :=
      mul_le_mul_of_nonneg_right hexp_lt2.le (sq_nonneg h)
    linarith
  have hφ_lower : inner ℝ g₀ (x h - x₀) - (ε / 4) * h ≤ φ (x h) - φ x₀ := by
    have hbd := hδ₂ (x h) ((hx_disp h ⟨hh0, le_rfl⟩).trans hh_d2)
    have hbd2 := (abs_sub_le_iff.mp hbd).2
    have hmul : (ε / (4 * M_disp)) * ‖x h - x₀‖ ≤ (ε / 4) * h := by
      calc (ε / (4 * M_disp)) * ‖x h - x₀‖
        _ ≤ (ε / (4 * M_disp)) * (M_disp * h) :=
            mul_le_mul_of_nonneg_left (hx_disp h ⟨hh0, le_rfl⟩) (by positivity)
        _ = (ε / 4) * h := by field_simp
    linarith
  have hint_field : IntervalIntegrable (fun r ↦ longTermField P U (x r) (ω.1 r)) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh0).mpr
      ((isCaratheodoryLipschitzOn_longTermField hP U sbar hh0 (ω.2.on_Icc le_rfl)).integrableOn_comp
        (continuousOn_longTermTraj P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀))
  have hx_int : x h - x₀ = ∫ r in (0 : ℝ)..h, longTermField P U (x r) (ω.1 r) :=
    sub_eq_of_eq_add'
      (longTermTraj_eq_add_intervalIntegral P hP U sbar 0 h hh0 ω.1 (ω.2.on_Icc le_rfl) x₀ h
        ⟨hh0, le_rfl⟩)
  let lmap : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ g₀
  have hinner_int : inner ℝ g₀ (x h - x₀) =
      ∫ r in (0 : ℝ)..h, inner ℝ g₀ (longTermField P U (x r) (ω.1 r)) := by
    have hcomm := lmap.intervalIntegral_comp_comm hint_field
    simpa only [lmap, innerSL_apply_apply, hx_int] using hcomm.symm
  have hH_bdd : BddAbove ((fun w ↦ -inner ℝ (longTermField P U x₀ w) g₀) ''
      longTermControlBox P sbar) := by
    have hcont : Continuous (fun w ↦ -inner ℝ (longTermField P U x₀ w) g₀) :=
      (((continuous_longTermField P U).comp
        (continuous_const.prodMk continuous_id)).inner continuous_const).neg
    exact ((isCompact_longTermControlBox P sbar).image hcont).bddAbove
  have hint_lower : (-longTermHamiltonian P U sbar x₀ g₀ - ε / 4) * h ≤
      inner ℝ g₀ (x h - x₀) := by
    rw [hinner_int]
    have hmono : (∫ _ in (0 : ℝ)..h, (-longTermHamiltonian P U sbar x₀ g₀ - ε / 4)) ≤
        ∫ r in (0 : ℝ)..h, inner ℝ g₀ (longTermField P U (x r) (ω.1 r)) := by
      refine intervalIntegral.integral_mono_on hh0 intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hh0).mpr
          (lmap.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le hh0).mp
            hint_field)))
        fun r hr ↦ ?_
      have hω_mem := ω.2.2 r hr.1
      have hH_le : -inner ℝ (longTermField P U x₀ (ω.1 r)) g₀ ≤
          longTermHamiltonian P U sbar x₀ g₀ := by
        rw [longTermHamiltonian_def]
        exact le_csSup hH_bdd ⟨ω.1 r, hω_mem, rfl⟩
      have hlip_err : |inner ℝ g₀ (longTermField P U (x r) (ω.1 r) -
        longTermField P U x₀ (ω.1 r))| ≤
          ε / 4 := by
        calc |inner ℝ g₀ (longTermField P U (x r) (ω.1 r) - longTermField P U x₀ (ω.1 r))|
          _ ≤ ‖g₀‖ * ‖longTermField P U (x r) (ω.1 r) - longTermField P U x₀ (ω.1 r)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖g₀‖ * (longTermFieldLip P U * ‖x r - x₀‖) :=
              mul_le_mul_of_nonneg_left (norm_longTermField_sub_le P U (x r) x₀ (ω.1 r))
                (norm_nonneg _)
          _ ≤ ‖g₀‖ * (longTermFieldLip P U * (M_disp * h)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx_disp r hr)
                hLip_nn) (norm_nonneg _)
          _ = ‖g₀‖ * longTermFieldLip P U * M_disp * h := by ring
          _ ≤ ε / 4 := hh_lip
      have hsplit : inner ℝ g₀ (longTermField P U (x r) (ω.1 r)) =
          inner ℝ (longTermField P U x₀ (ω.1 r)) g₀ +
            inner ℝ g₀ (longTermField P U (x r) (ω.1 r) - longTermField P U x₀ (ω.1 r)) := by
        rw [real_inner_comm g₀ (longTermField P U x₀ (ω.1 r)), inner_sub_right]
        ring
      have herr_bd := (abs_le.mp hlip_err).1
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hmono
    exact hmono
  have hcomb_h : (-longTermHamiltonian P U sbar x₀ g₀ - ε / 2) * h ≤
      (lam * φ x₀ + ε / 4 + 2 * h) * h := by
    have h1 : (-longTermHamiltonian P U sbar x₀ g₀ - ε / 2) * h =
        (-longTermHamiltonian P U sbar x₀ g₀ - ε / 4) * h - (ε / 4) * h := by ring
    have h2 : (lam * φ x₀ + ε / 4 + 2 * h) * h = lam * h * φ x₀ + (ε / 4) * h + 2 * h ^ 2 := by
      ring
    linarith
  have hdiv : -longTermHamiltonian P U sbar x₀ g₀ - ε / 2 ≤ lam * φ x₀ + ε / 4 + 2 * h :=
    le_of_mul_le_mul_right hcomb_h hh_pos
  dsimp only [g₀] at hdiv
  rw [hvφ]
  linarith [hdiv]

/-- Viscosity solution property of `longTermViabValue` for the stationary discounted obstacle
HJB equation (`Theorem HJBV_long(ii)`). -/
theorem longTermViabValue_isStationaryObstacleHJSolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ}
    {L : LongTermConstraints} (hp_min : 0 < L.prodTargetMin)
    (hq_min : 0 < L.qualTargetMin) (hi_min : 0 < L.invTargetMin)
    (hlam : longTermFieldLip P U < lam) :
    HamiltonJacobi.IsStationaryObstacleHJSolutionOn lam (longTermHamiltonian P U sbar)
      (longTermTargetPenalty L) Set.univ (longTermViabValue P hP U sbar lam L) :=
  HamiltonJacobi.isStationaryObstacleHJSolutionOn_iff.mpr
    ⟨longTermViabValue_isStationaryObstacleHJSubsolutionOn hP hp hs hp_min hq_min hi_min hlam,
      longTermViabValue_isStationaryObstacleHJSupersolutionOn hP hp hs L hlam⟩

/-- Uniqueness of `longTermViabValue` among continuous linear-growth viscosity solutions of the
stationary obstacle HJB equation (`Theorem HJBV_long(ii)`). -/
theorem longTermViabValue_unique {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} {L : LongTermConstraints}
    (hp_min : 0 < L.prodTargetMin) (hq_min : 0 < L.qualTargetMin)
    (hi_min : 0 < L.invTargetMin) (hlam : longTermFieldLip P U < lam)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw_cont : Continuous w)
    (hw_growth : ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin 3), |w y| ≤ M * (1 + ‖y‖))
    (hw_sol : HamiltonJacobi.IsStationaryObstacleHJSolutionOn lam
      (longTermHamiltonian P U sbar) (longTermTargetPenalty L) Set.univ w) :
    w = longTermViabValue P hP U sbar lam L := by
  have hlam_pos : 0 < lam := (one_le_longTermFieldLip P U).trans_lt hlam |> lt_trans zero_lt_one
  obtain ⟨M₁, hM₁⟩ := hw_growth
  obtain ⟨M₂, hM₂⟩ := abs_longTermViabValue_le_growth hP hp hs L hlam
  refine HamiltonJacobi.eq_of_isStationaryObstacleHJSolutionOn
    (L := longTermFieldLip P U) (C₁ := longTermFieldBound P U sbar)
    (L₁ := longTermFieldLip P U) (M := M₁ + M₂) hlam_pos ?_ ?_ hlam
    (continuous_longTermTargetPenalty hp_min hq_min hi_min) hw_cont
    (continuous_longTermViabValue hP hp hs hp_min hq_min hi_min hlam) ?_ hw_sol
    (longTermViabValue_isStationaryObstacleHJSolutionOn hP hp hs hp_min hq_min hi_min hlam)
  · intro x y p
    have h0 := abs_longTermHamiltonian_sub_le_left hp hs U x y p
    have h1 : longTermFieldLip P U * ‖p‖ * ‖x - y‖ ≤
        longTermFieldLip P U * (1 + ‖p‖) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (longTermFieldLip_nonneg P U)) (norm_nonneg _)
    exact h0.trans h1
  · exact abs_longTermHamiltonian_sub_le_right hP hp hs U
  · intro y
    have h1 := hM₁ y
    have h2 := hM₂ y
    linarith

end StationaryHJB

/-! ### 5. Statement-Discrepancy Witness and Table 2 Long-Term Equilibrium Non-Vacuity -/

section Witnesses

private lemma table2_prodTargetMin_pos : 0 < table2LongTermConstraints.prodTargetMin := by
  rw [table2LongTermConstraints_def]; norm_num

private lemma table2_qualTargetMin_pos : 0 < table2LongTermConstraints.qualTargetMin := by
  rw [table2LongTermConstraints_def]; norm_num

private lemma table2_invTargetMin_pos : 0 < table2LongTermConstraints.invTargetMin := by
  rw [table2LongTermConstraints_def]; norm_num

/-- Statement-discrepancy witness (`eq. (uti_viab)` vs `HJB1`): at `t₁ = 1`, the literal paper
expression `longTermViabValueLiteral` violates the stationary obstacle HJB supersolution
inequality on `Set.univ` for `table1Params` and `table2LongTermConstraints`. -/
theorem paperLongTermViabValue_literal_not_supersol :
    let lam := longTermFieldLip table1Params 1 + 1
    ¬ HamiltonJacobi.IsStationaryObstacleHJSupersolutionOn lam
        (longTermHamiltonian table1Params 1 40)
        (longTermTargetPenalty table2LongTermConstraints) Set.univ
        (longTermViabValueLiteral table1Params table1Params_nonneg 1 40 lam
          table2LongTermConstraints 1) := by
  intro lam hsup
  let u := longTermViabValueLiteral table1Params table1Params_nonneg 1 40 lam
    table2LongTermConstraints 1
  let g := longTermTargetPenalty table2LongTermConstraints
  let y_out : EuclideanSpace ℝ (Fin 3) := !₂[(18 / 11 : ℝ), 30, 70 / 11]
  have hsbar : (0 : ℝ) ≤ 40 := by norm_num
  have hlam : longTermFieldLip table1Params 1 < lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := (one_le_longTermFieldLip table1Params 1).trans_lt hlam |>
    lt_trans zero_lt_one
  have hω_mem : ((120 : ℝ), (36 : ℝ)) ∈ longTermControlBox table1Params 40 := by
    rw [mem_longTermControlBox_iff, table1Params_def]
    norm_num
  have hfield0 : longTermField table1Params 1 y_out (120, 36) = 0 := by
    ext i
    fin_cases i
    · change longTermField table1Params 1 y_out (120, 36) 0 = 0
      rw [longTermField_apply_zero, linearDemand_def, table1Params_def]
      simp only [y_out, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    · change longTermField table1Params 1 y_out (120, 36) 1 = 0
      rw [longTermField_apply_one, table1Params_def]
      simp only [y_out, Matrix.cons_val_one]
      have hsq : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      norm_num
    · change longTermField table1Params 1 y_out (120, 36) 2 = 0
      rw [longTermField_apply_two, linearDemand_def, table1Params_def]
      simp only [y_out, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hy_notMem : y_out ∉ longTermTargetSet table2LongTermConstraints := by
    intro hm
    have h2 := (mem_longTermTargetSet_iff.mp hm).2.2.2
    rw [table2LongTermConstraints_def] at h2
    simp only [y_out, Matrix.cons_val_two] at h2
    norm_num at h2
  have hg_pos : 0 < g y_out := by
    by_contra hle; push Not at hle
    exact hy_notMem
      ((longTermTargetPenalty_nonpos_iff table2LongTermConstraints_valid y_out).mp hle)
  let ω₀ : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl table1Params 40 ω} :=
    ⟨fun _ ↦ (120, 36), isBoxControl_const hω_mem⟩
  have hv_le_g : longTermViabValue table1Params table1Params_nonneg 1 40 lam
      table2LongTermConstraints y_out ≤ g y_out := by
    have hsup_le : sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty table2LongTermConstraints
            (longTermTraj table1Params table1Params_nonneg 1 40 0 s.1 s.2 ω₀.1
              (ω₀.2.on_Icc le_rfl) y_out s.1)) ≤ g y_out := by
      refine csSup_le ⟨_, ⟨0, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨⟨s, hs0⟩, rfl⟩
      dsimp only [ω₀]
      rw [longTermTraj_const_eq_of_field_eq_zero table1Params_nonneg hω_mem hfield0 hs0]
      have hexp : Real.exp (-lam * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) hs0)
      exact mul_le_of_le_one_left hg_pos.le hexp
    rw [longTermViabValue_def]
    exact (csInf_le (bddBelow_longTermViabValue_range table1Params_nonneg
      table2LongTermConstraints hlam y_out) ⟨ω₀, rfl⟩).trans hsup_le
  have hv_eq_g : longTermViabValue table1Params table1Params_nonneg 1 40 lam
      table2LongTermConstraints y_out = g y_out :=
    le_antisymm hv_le_g (longTermTargetPenalty_le_longTermViabValue table1Params_nonneg
      table1Params_pMin_le_pMax hsbar table2LongTermConstraints hlam y_out)
  have hu_eq : ∀ y, u y = Real.exp (-lam) *
      longTermViabValue table1Params table1Params_nonneg 1 40 lam
        table2LongTermConstraints y := fun y ↦ by
    dsimp only [u]
    simpa only [mul_one] using longTermViabValueLiteral_eq table1Params_nonneg
      table1Params_pMin_le_pMax hsbar table2LongTermConstraints hlam zero_le_one y
  have hu_lt_g : u y_out < g y_out := by
    rw [hu_eq, hv_eq_g]
    have hexp_lt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam_pos)
    nlinarith [hg_pos]
  have hu_lip : ∀ y y', |u y - u y'| ≤ ‖y - y'‖ := fun y y' ↦ by
    rw [hu_eq, hu_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlam_pos.le)
    have hv_lip := abs_longTermViabValue_sub_le table1Params_nonneg table1Params_pMin_le_pMax
      hsbar table2_prodTargetMin_pos table2_qualTargetMin_pos table2_invTargetMin_pos hlam y y'
    calc Real.exp (-lam) * |longTermViabValue table1Params table1Params_nonneg 1 40 lam
          table2LongTermConstraints y -
          longTermViabValue table1Params table1Params_nonneg 1 40 lam
          table2LongTermConstraints y'|
      _ ≤ 1 * ‖y - y'‖ := mul_le_mul hexp_le hv_lip (abs_nonneg _) zero_le_one
      _ = ‖y - y'‖ := one_mul _
  have hu_cont : Continuous u := by
    have hv_cont := continuous_longTermViabValue table1Params_nonneg table1Params_pMin_le_pMax
      hsbar table2_prodTargetMin_pos table2_qualTargetMin_pos table2_invTargetMin_pos hlam
    have heq : u = fun y ↦ Real.exp (-lam) *
        longTermViabValue table1Params table1Params_nonneg 1 40 lam
          table2LongTermConstraints y := funext hu_eq
    rw [heq]
    exact continuous_const.mul hv_cont
  have hg_cont : Continuous g := continuous_longTermTargetPenalty
    table2_prodTargetMin_pos table2_qualTargetMin_pos table2_invTargetMin_pos
  have hdiff_ev : ∀ᶠ y in 𝓝 y_out, u y < g y := by
    have h0 : ContinuousAt (fun y ↦ u y - g y) y_out := (hu_cont.sub hg_cont).continuousAt
    have h1 : ∀ᶠ y in 𝓝 y_out, u y - g y < 0 := h0.tendsto (Iio_mem_nhds (sub_neg.mpr hu_lt_g))
    exact h1.mono fun y hy ↦ sub_neg.mp hy
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hdiff_ev
  let A : ℝ := 4 / r
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ u y + A * ‖y - y_out‖ ^ 2
  have hF_cont : Continuous F := hu_cont.add (continuous_const.mul ((continuous_id.sub
    continuous_const).norm.pow 2))
  have hy_mem_cb : y_out ∈ Metric.closedBall y_out (r / 2) :=
    Metric.mem_closedBall_self (half_pos hr_pos).le
  obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := (isCompact_closedBall y_out (r / 2)).exists_isMinOn
    ⟨y_out, hy_mem_cb⟩ hF_cont.continuousOn
  have hy₁_dist_le : ‖y₁ - y_out‖ ≤ r / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hy₁_mem
  have hy₁_lt_r2 : ‖y₁ - y_out‖ < r / 2 := by
    by_contra hge; push Not at hge
    have hF_le : F y₁ ≤ F y_out := hy₁_min hy_mem_cb
    have hF_y0 : F y_out = u y_out := by simp [F]
    have hu_lower : u y_out - ‖y₁ - y_out‖ ≤ u y₁ := by
      have := (abs_sub_le_iff.mp (hu_lip y₁ y_out)).2
      linarith
    have hquad_gt : ‖y₁ - y_out‖ < A * ‖y₁ - y_out‖ ^ 2 := by
      have h1 : (r / 2) * ‖y₁ - y_out‖ ≤ ‖y₁ - y_out‖ ^ 2 := by nlinarith
      have h2 : A * ‖y₁ - y_out‖ ^ 2 ≥ 2 * ‖y₁ - y_out‖ := by
        dsimp only [A]
        calc (4 / r) * ‖y₁ - y_out‖ ^ 2
          _ ≥ (4 / r) * ((r / 2) * ‖y₁ - y_out‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ‖y₁ - y_out‖ := by field_simp; ring
      linarith [lt_of_lt_of_le (half_pos hr_pos) hge]
    dsimp only [F] at hF_le
    linarith
  have hy₁_ball : y₁ ∈ Metric.ball y_out r := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hy₁_ug : u y₁ < g y₁ := hr_sub hy₁_ball
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ F y₁ - A * ‖y - y_out‖ ^ 2
  have hφ_cd : ContDiffAt ℝ 1 φ y₁ := by
    have hinner : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ (y - y_out) (y - y_out)) :=
      ContDiff.inner ℝ (contDiff_id.sub contDiff_const) (contDiff_id.sub contDiff_const)
    have hsq_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - y_out‖ ^ 2) =
        fun y ↦ inner ℝ (y - y_out) (y - y_out) := funext fun y ↦
      (real_inner_self_eq_norm_sq (y - y_out)).symm
    have hφ_cd' : ContDiff ℝ 1 φ := by
      change ContDiff ℝ 1 (fun y ↦ F y₁ - A * (fun z ↦ ‖z - y_out‖ ^ 2) y)
      rw [hsq_eq]
      exact contDiff_const.sub (contDiff_const.mul hinner)
    exact hφ_cd'.contDiffAt
  have htouch : TauCeti.PDE.TouchesFromBelowOn Set.univ u φ y₁ := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff, nhdsWithin_univ]
    refine ⟨Set.mem_univ y₁, ?_, ?_⟩
    · dsimp only [φ, F]; ring
    · have hball_nhds : Metric.closedBall y_out (r / 2) ∈ 𝓝 y₁ := by
        refine Metric.closedBall_mem_nhds_of_mem ?_
        rwa [Metric.mem_ball, dist_eq_norm]
      filter_upwards [hball_nhds] with y hy
      have hmin : F y₁ ≤ F y := hy₁_min hy
      dsimp only [φ, F] at hmin ⊢
      linarith
  have hsup_ineq := (HamiltonJacobi.isStationaryObstacleHJSupersolutionOn_iff.mp hsup) y₁ φ hφ_cd
    htouch
  have hmin_lt : min (lam * u y₁ + longTermHamiltonian table1Params 1 40 y₁ (gradient φ y₁))
      (u y₁ - g y₁) < 0 :=
    min_lt_of_right_lt (sub_neg.mpr hy₁_ug)
  linarith

/-- Statement-discrepancy witness (`eq. (uti_viab)` vs `HJB1`): `longTermViabValueLiteral` at
`t₁ = 1` is not a viscosity solution of `HJB1`. -/
theorem paperLongTermViabValue_literal_not_hjb1 :
    let lam := longTermFieldLip table1Params 1 + 1
    ¬ HamiltonJacobi.IsStationaryObstacleHJSolutionOn lam
        (longTermHamiltonian table1Params 1 40)
        (longTermTargetPenalty table2LongTermConstraints) Set.univ
        (longTermViabValueLiteral table1Params table1Params_nonneg 1 40 lam
          table2LongTermConstraints 1) := fun h ↦
  paperLongTermViabValue_literal_not_supersol
    (HamiltonJacobi.isStationaryObstacleHJSolutionOn_iff.mp h).2

/-- Table 2 long-term non-vacuity witness: exhibits an equilibrium `(279/275, 30, 217/55) ∈ C'`
under constant control `(259/2, 36) ∈ 𝕍`, proving `Viab_{C'}` is nonempty and `ṽ(y_eq) ≤ 0`. -/
theorem table2_longTermViab_nonvacuous :
    let y_eq : EuclideanSpace ℝ (Fin 3) := !₂[(279 / 275 : ℝ), 30, 217 / 55]
    y_eq ∈ longTermTargetSet table2LongTermConstraints ∧
      (259 / 2, 36) ∈ longTermControlBox table1Params 40 ∧
      longTermField table1Params 1 y_eq (259 / 2, 36) = 0 ∧
      y_eq ∈ longTermViabilityKernel table1Params table1Params_nonneg 1 40
        table2LongTermConstraints ∧
      longTermViabValue table1Params table1Params_nonneg 1 40
        (longTermFieldLip table1Params 1 + 1) table2LongTermConstraints y_eq ≤ 0 := by
  intro y_eq
  have hy_mem : y_eq ∈ longTermTargetSet table2LongTermConstraints := by
    rw [mem_longTermTargetSet_iff, table2LongTermConstraints_def]
    simp only [y_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mem_Icc]
    norm_num
  have hω_mem : ((259 / 2 : ℝ), (36 : ℝ)) ∈ longTermControlBox table1Params 40 := by
    rw [mem_longTermControlBox_iff, table1Params_def]
    norm_num
  have hfield0 : longTermField table1Params 1 y_eq (259 / 2, 36) = 0 := by
    ext i
    fin_cases i
    · change longTermField table1Params 1 y_eq (259 / 2, 36) 0 = 0
      rw [longTermField_apply_zero, linearDemand_def, table1Params_def]
      simp only [y_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    · change longTermField table1Params 1 y_eq (259 / 2, 36) 1 = 0
      rw [longTermField_apply_one, table1Params_def]
      simp only [y_eq, Matrix.cons_val_one]
      have hsq : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      norm_num
    · change longTermField table1Params 1 y_eq (259 / 2, 36) 2 = 0
      rw [longTermField_apply_two, linearDemand_def, table1Params_def]
      simp only [y_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hy_viab : y_eq ∈ longTermViabilityKernel table1Params table1Params_nonneg 1 40
      table2LongTermConstraints := by
    rw [mem_longTermViabilityKernel_iff]
    refine ⟨longTermTargetSet_subset_domain table2LongTermConstraints_valid hy_mem,
      fun _ ↦ (259 / 2, 36), isBoxControl_const hω_mem, fun s hs ↦ ?_⟩
    rw [longTermTraj_const_eq_of_field_eq_zero table1Params_nonneg hω_mem hfield0 hs]
    exact hy_mem
  have hv_le0 : longTermViabValue table1Params table1Params_nonneg 1 40
      (longTermFieldLip table1Params 1 + 1) table2LongTermConstraints y_eq ≤ 0 := by
    have hlam : longTermFieldLip table1Params 1 < longTermFieldLip table1Params 1 + 1 := by
      linarith
    have hkernel := longTermViabilityKernel_eq table1Params_nonneg table1Params_pMin_le_pMax
      (by norm_num : (0 : ℝ) ≤ 40) table2LongTermConstraints table2LongTermConstraints_valid hlam
    have hy_mem' : y_eq ∈ {y ∈ longTermStateDomain |
        longTermViabValue table1Params table1Params_nonneg 1 40
          (longTermFieldLip table1Params 1 + 1) table2LongTermConstraints y ≤ 0} := by
      rw [← hkernel]
      exact hy_viab
    exact hy_mem'.2
  exact ⟨hy_mem, hω_mem, hfield0, hy_viab, hv_le0⟩

end Witnesses

end Papers.arxiv_2509_12205

end
