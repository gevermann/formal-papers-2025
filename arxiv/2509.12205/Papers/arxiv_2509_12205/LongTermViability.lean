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
public import Papers.arxiv_2509_12205.Hamiltonians

import PaperLib.Analysis.Viscosity.ObstacleComparison
import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Long-Term Target Penalty and Viability Kernel (`HJBV_long(i)`)

Formalizes Phase 1 of Section 5.1 (`main.tex` lines 667–726) of Bouhmady–Serhani–Raissi:
* `longTermTargetPenalty` (`ṽ₀`), `longTermViabilityKernel` (`Viab_{C'}`),
  `longTermViabValue` (`ṽ`, time-shifted to `s = 0`), and `longTermViabValueLiteral` (literal
  `eq. (uti_viab)` with `e^{-λ θ}` starting at `t₁`).
* Exact equivalence `longTermViabilityKernel_iff_from_t1`, time-shift scaling identity
  `longTermViabValueLiteral_eq`, and **Theorem `HJBV_long(i)`** (`longTermViabilityKernel_eq`):
  `Viab_{C'} = {y ∈ Ω | ṽ(y) ≤ 0}`.

Dynamic programming, Lipschitz regularity, Theorem `HJBV_long(ii)` (`HJB1` stationary obstacle
viscosity solution and uniqueness), the `t₁ > 0` literal-factor counterexample witness, and
Table 2 equilibrium non-vacuity live in `Papers/arxiv_2509_12205/LongTermHJB.lean`; Phase 2
(`Cap_{Viab_{C'}}` and `HJB2`) lives in `Papers/arxiv_2509_12205/LongTermCaptureBasin.lean`.

## Main declarations

* `longTermTargetPenalty`, `longTermViabilityKernel`, `longTermViabValue`,
  `longTermViabValueLiteral`.
* `longTermViabilityKernel_iff_from_t1`, `longTermViabValueLiteral_eq`,
  `longTermViabilityKernel_eq`, `exists_longTermTraj_limit_on_Icc`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Section 5.1 (`lines 667–726`).

## Formalization notes

None in this module (the Section 5.1 `eq. (uti_viab)` time-shift counterexample witness
`paperLongTermViabValue_literal_not_hjb1` lives in `Papers/arxiv_2509_12205/LongTermHJB.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12205

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

/-! ### 1. Shared Trajectory Shift, Signed Distance, and Compactness Helpers -/

section Helpers

/-- Every long-term Frobenius Lipschitz constant satisfies `1 ≤ longTermFieldLip P U`. -/
theorem one_le_longTermFieldLip (P : ProductionParameters) (U : ℝ) :
    1 ≤ longTermFieldLip P U := by
  rw [longTermFieldLip_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [one_pow]
  have h1 : 0 ≤ P.γ ^ 2 + (P.α * P.ρ * U * P.c) ^ 2 + P.β ^ 2 := by positivity
  have h2 : 0 ≤ P.δ ^ 2 := by positivity
  have h3 : 0 ≤ (P.ρ * U * P.c) ^ 2 + P.θ ^ 2 := by positivity
  linarith

private lemma signedDist_le_infDist {E : Type*} [PseudoMetricSpace E]
    (M Ω : Set E) (x : E) :
    HamiltonJacobi.signedDist M Ω x ≤ Metric.infDist x M := by
  by_cases hx : x ∈ M
  · rw [HamiltonJacobi.signedDist_of_mem hx]
    exact (neg_nonpos.mpr Metric.infDist_nonneg).trans Metric.infDist_nonneg
  · rw [HamiltonJacobi.signedDist_of_notMem hx]

private lemma infDist_le_max_signedDist {E : Type*} [PseudoMetricSpace E]
    (M Ω : Set E) (x : E) :
    Metric.infDist x M ≤ max (HamiltonJacobi.signedDist M Ω x) 0 := by
  by_cases hx : x ∈ M
  · rw [Metric.infDist_zero_of_mem hx]
    exact le_max_right _ _
  · rw [HamiltonJacobi.signedDist_of_notMem hx]
    exact le_max_left _ _

private lemma s_mul_exp_neg_le {a s : ℝ} (ha : 0 < a) :
    s * Real.exp (-a * s) ≤ 1 / a := by
  have hbound : a * s ≤ Real.exp (a * s) := by linarith [Real.add_one_le_exp (a * s)]
  have hdiv : s ≤ Real.exp (a * s) / a := (le_div_iff₀' ha).mpr hbound
  calc s * Real.exp (-a * s)
    _ ≤ (Real.exp (a * s) / a) * Real.exp (-a * s) :=
        mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
    _ = (Real.exp (a * s) * Real.exp (-a * s)) / a := by ring
    _ = 1 / a := by rw [← Real.exp_add, show a * s + -a * s = 0 by ring, Real.exp_zero]

/-- Endpoint congruence of `longTermTraj` under equal terminal times. -/
theorem longTermTraj_end_congr {P : ProductionParameters} (hP : P.Nonneg) (U sbar : ℝ)
    {t₀ T₁ T₂ : ℝ} (h₁ : t₀ ≤ T₁) (h₂ : t₀ ≤ T₂) (heq : T₁ = T₂) {ω : ℝ → ℝ × ℝ}
    (hω₁ : IsAdmissibleLongTermControlOn P sbar t₀ T₁ ω)
    (hω₂ : IsAdmissibleLongTermControlOn P sbar t₀ T₂ ω) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermTraj P hP U sbar t₀ T₁ h₁ ω hω₁ y T₁ =
      longTermTraj P hP U sbar t₀ T₂ h₂ ω hω₂ y T₂ := by
  subst heq; rfl

/-- Horizon congruence of `longTermTraj` under equal terminal times. -/
theorem longTermTraj_congr_T {P : ProductionParameters} (hP : P.Nonneg) (U sbar : ℝ)
    {t₀ T₁ T₂ : ℝ} (h₁ : t₀ ≤ T₁) (h₂ : t₀ ≤ T₂) (heq : T₁ = T₂) {ω : ℝ → ℝ × ℝ}
    (hω₁ : IsAdmissibleLongTermControlOn P sbar t₀ T₁ ω)
    (hω₂ : IsAdmissibleLongTermControlOn P sbar t₀ T₂ ω) (y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    longTermTraj P hP U sbar t₀ T₁ h₁ ω hω₁ y s =
      longTermTraj P hP U sbar t₀ T₂ h₂ ω hω₂ y s := by
  subst heq; rfl

/-- Time-shift property of `longTermTraj` starting at `t₁ ≥ 0`. -/
theorem longTermTraj_shift_base {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) {t₁ s : ℝ} (ht₁ : 0 ≤ t₁) (hs : 0 ≤ s) {ω : ℝ → ℝ × ℝ}
    (hω : IsAdmissibleLongTermControl P sbar ω) (y : EuclideanSpace ℝ (Fin 3)) :
    ∀ r ∈ Icc 0 s,
      longTermTraj P hP U sbar t₁ (t₁ + s) (by linarith) ω (hω.on_Icc ht₁) y (t₁ + r) =
        longTermTraj P hP U sbar 0 s hs (fun τ ↦ ω (τ + t₁))
          ((isBoxControl_shift ht₁ hω).on_Icc le_rfl) y r := by
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦
    longTermTraj P hP U sbar t₁ (t₁ + s) (by linarith) ω (hω.on_Icc ht₁) y (t₁ + r)
  have hx_cont : ContinuousOn x (Icc 0 s) := by
    refine (continuousOn_longTermTraj P hP U sbar t₁ (t₁ + s) (by linarith) ω (hω.on_Icc ht₁)
      y).comp (continuous_const.add continuous_id).continuousOn fun r hr ↦ ?_
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hx_eq : ∀ r ∈ Icc 0 s, x r =
      y + ∫ τ in (0 : ℝ)..r,
        longTermField P U (x τ) (ω (τ + t₁)) := fun r hr ↦ by
    dsimp only [x]
    rw [longTermTraj_eq_add_intervalIntegral P hP U sbar t₁ (t₁ + s) (by linarith) ω
      (hω.on_Icc ht₁) y (t₁ + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u ↦ longTermField P U
        (longTermTraj P hP U sbar t₁ (t₁ + s) (by linarith) ω (hω.on_Icc ht₁) y u) (ω u))
      t₁ (a := (0 : ℝ)) (b := r)
    rw [zero_add, add_comm r t₁] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [add_comm t₁ τ]
  exact eqOn_longTermTraj P hP U sbar 0 s hs (fun τ ↦ ω (τ + t₁))
    ((isBoxControl_shift ht₁ hω).on_Icc le_rfl) hx_cont hx_eq

/-- Semigroup time-shift identity for `longTermTraj` on `[0, h + s]`. -/
theorem longTermTraj_shift {P : ProductionParameters} (hP : P.Nonneg) (U sbar : ℝ)
    {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) {ω : ℝ → ℝ × ℝ}
    (hω : IsAdmissibleLongTermControl P sbar ω) (y : EuclideanSpace ℝ (Fin 3)) :
    ∀ r ∈ Icc 0 s,
      longTermTraj P hP U sbar 0 (h + s) (by linarith) ω (hω.on_Icc le_rfl) y (h + r) =
        longTermTraj P hP U sbar 0 s hs (fun τ ↦ ω (τ + h))
          ((isBoxControl_shift hh hω).on_Icc le_rfl)
          (longTermTraj P hP U sbar 0 h hh ω (hω.on_Icc le_rfl) y h) r := by
  intro r hr
  have hr_mem : h + r ∈ Icc h (h + s) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h1 := longTermTraj_concat P hP U sbar 0 h (h + s) (h + s) hh (by linarith) le_rfl ω
    (hω.on_Icc le_rfl) y hr_mem
  have h2 := longTermTraj_restrict P hP U sbar 0 h (h + s) hh (by linarith) ω
    (hω.on_Icc le_rfl) y ⟨hh, le_rfl⟩
  have h3 := longTermTraj_congr_control P hP U sbar h (h + s) (by linarith)
    ((hω.on_Icc le_rfl).mono_Icc hh le_rfl) (hω.on_Icc hh)
    (EventuallyEq.rfl)
    (longTermTraj P hP U sbar 0 h hh ω (hω.on_Icc le_rfl) y h) hr_mem
  have h4 := longTermTraj_shift_base hP U sbar hh hs hω
    (longTermTraj P hP U sbar 0 h hh ω (hω.on_Icc le_rfl) y h) r hr
  have hpt : longTermTraj P hP U sbar 0 (h + s) (by linarith) ω (hω.on_Icc le_rfl) y h =
      longTermTraj P hP U sbar 0 h hh ω (hω.on_Icc le_rfl) y h := h2.symm
  rw [← h1, hpt, h3, h4]

private def longTermF0 (P : ProductionParameters) (U : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[P.α * P.ρ * U * (P.a + P.c * x 1) - P.β * x 2 - P.γ * x 0,
    -P.δ * x 1,
    x 0 - P.ρ * U * (P.a + P.c * x 1) - P.θ * x 2]

private def longTermF1 (P : ProductionParameters) (U : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-P.α * P.ρ * U * P.b, 0, P.ρ * U * P.b]

private def longTermF2 : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]

private def longTermF (P : ProductionParameters) (U : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun k _ ↦ if k = 0 then longTermF1 P U else longTermF2

private lemma longTermField_eq_affine (P : ProductionParameters) (U : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : ℝ × ℝ) :
    longTermField P U x ω =
      longTermF0 P U x + ∑ k : Fin 2, ![ω.1, Real.sqrt ω.2] k • longTermF P U k x := by
  ext i
  fin_cases i <;>
    simp [longTermField_apply_zero, longTermField_apply_one, longTermField_apply_two,
      longTermF0, longTermF, longTermF1, longTermF2, Fin.sum_univ_two, linearDemand_def] <;>
    ring

private lemma continuous_longTermF0 (P : ProductionParameters) (U : ℝ) :
    Continuous (longTermF0 P U) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((continuous_const.mul (continuous_const.add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous))).sub
      (continuous_const.mul (EuclideanSpace.proj 2).continuous)).sub
      (continuous_const.mul (EuclideanSpace.proj 0).continuous)
  · exact continuous_const.mul (EuclideanSpace.proj 1).continuous
  · exact (((EuclideanSpace.proj 0).continuous.sub
      (continuous_const.mul (continuous_const.add
        (continuous_const.mul (EuclideanSpace.proj 1).continuous))))).sub
      (continuous_const.mul (EuclideanSpace.proj 2).continuous)

/-- Compactness of admissible long-term trajectories on `[a, b]` (`0 ≤ a < b`): every sequence
of controlled trajectories admits a subsequence converging uniformly on `[a, b]` to a trajectory
governed by an admissible control `ω_lim`. -/
theorem exists_longTermTraj_limit_on_Icc {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) (U : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (y : EuclideanSpace ℝ (Fin 3)) (ωs : ℕ → ℝ → ℝ × ℝ)
    (hωs : ∀ j, IsAdmissibleLongTermControl P sbar (ωs j)) :
    ∃ (φ : ℕ → ℕ) (ω_lim : ℝ → ℝ × ℝ) (hω_lim : IsAdmissibleLongTermControl P sbar ω_lim),
      StrictMono φ ∧
      TendstoUniformlyOn
        (fun r s ↦ longTermTraj P hP U sbar a b hab.le (ωs (φ r)) ((hωs (φ r)).on_Icc ha) y s)
        (longTermTraj P hP U sbar a b hab.le ω_lim (hω_lim.on_Icc ha) y) atTop (Icc a b) := by
  set S : ℝ := b - a
  have hS : 0 < S := sub_pos.mpr hab
  let U_box : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ fun k : Fin 2 ↦ Icc (![P.pMin, 0] k) (![P.pMax, Real.sqrt sbar] k)
  have hU_comp : IsCompact U_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_conv : Convex ℝ U_box := convex_pi fun _ _ ↦ convex_Icc _ _
  let u : ℕ → ℝ → (Fin 2 → ℝ) := fun j τ ↦ ![(ωs j (τ + a)).1, Real.sqrt (ωs j (τ + a)).2]
  let yj : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun j τ ↦
    longTermTraj P hP U sbar 0 S hS.le (fun r ↦ ωs j (r + a))
      ((isBoxControl_shift ha (hωs j)).on_Icc le_rfl) y τ
  have hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Icc 0 S)) := fun j ↦ by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ![(p.1 : ℝ), Real.sqrt p.2]) := by
      refine continuous_pi fun k ↦ ?_
      fin_cases k
      · exact continuous_fst
      · exact Real.continuous_sqrt.comp continuous_snd
    exact hcont.comp_aestronglyMeasurable
      ((hωs j).1.comp (measurable_id.add_const a)).aestronglyMeasurable
  have hu_mem : ∀ j, ∀ᵐ τ ∂volume.restrict (Icc 0 S), u j τ ∈ U_box := fun j ↦ by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun τ hτ k _ ↦ ?_
    have hw := (hωs j).2 (τ + a) (add_nonneg hτ.1 ha)
    fin_cases k
    · exact hw.1
    · exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hw.2.2⟩
  let R : ℝ := ‖y‖ +
    (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
      Real.exp (longTermFieldLip P U * S) * S
  have hy_bdd : ∃ R₀, ∀ j, ∀ τ ∈ Icc 0 S, ‖yj j τ‖ ≤ R₀ := by
    refine ⟨R, fun j τ hτ ↦ ?_⟩
    have hdisp := norm_longTermTraj_sub_initial_le P hP U sbar 0 S hS.le
      (fun r ↦ ωs j (r + a)) ((isBoxControl_shift ha (hωs j)).on_Icc le_rfl) y τ hτ
    have hexp : Real.exp (longTermFieldLip P U * (τ - 0)) ≤
        Real.exp (longTermFieldLip P U * S) := by
      rw [sub_zero]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hτ.2 (longTermFieldLip_nonneg P U))
    have hcoeff : 0 ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖ :=
      add_nonneg (longTermFieldBound_nonneg P U sbar)
        (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg _))
    have h1 : ‖yj j τ - y‖ ≤ (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
        Real.exp (longTermFieldLip P U * S) * S :=
      hdisp.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp hcoeff)
        (by linarith [hτ.2]) (by linarith [hτ.1]) (by positivity))
    calc ‖yj j τ‖ = ‖y + (yj j τ - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖yj j τ - y‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have hy_eq : ∀ j, ∀ τ ∈ Icc 0 S, yj j τ = yj j 0 +
      ∫ r in (0 : ℝ)..τ, (longTermF0 P U (yj j r) +
        ∑ k : Fin 2, u j r k • longTermF P U k (yj j r)) := fun j τ hτ ↦ by
    dsimp only [yj]
    rw [longTermTraj_initial,
      longTermTraj_eq_add_intervalIntegral P hP U sbar 0 S hS.le (fun r ↦ ωs j (r + a))
        ((isBoxControl_shift ha (hωs j)).on_Icc le_rfl) y τ hτ]
    congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    exact longTermField_eq_affine P U _ _
  obtain ⟨φ, y_lim, u_lim, hφ, hu_m, hu_U, _, hy_unif, hy_sol⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hS hU_comp hU_conv
      (continuous_longTermF0 P U) (fun k ↦ by
        fin_cases k
        · change Continuous (fun _ ↦ longTermF1 P U); exact continuous_const
        · change Continuous (fun _ ↦ longTermF2); exact continuous_const)
      hu_meas hu_mem hy_bdd hy_eq
  let u_rep : ℝ → (Fin 2 → ℝ) := hu_m.mk u_lim
  let clampU : (Fin 2 → ℝ) → ℝ × ℝ := fun v ↦
    (max P.pMin (min P.pMax (v 0)), (max 0 (min (Real.sqrt sbar) (v 1))) ^ 2)
  have hclamp_cont : Continuous clampU := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_const.max (continuous_const.min (continuous_apply 0))
    · exact (continuous_const.max (continuous_const.min (continuous_apply 1))).pow 2
  have hclamp_mem : ∀ v, clampU v ∈ longTermControlBox P sbar := fun v ↦ by
    refine ⟨⟨le_max_left _ _, max_le hp (min_le_left _ _)⟩, sq_nonneg _, ?_⟩
    have h0 : 0 ≤ max 0 (min (Real.sqrt sbar) (v 1)) := le_max_left _ _
    have h1 : max 0 (min (Real.sqrt sbar) (v 1)) ≤ Real.sqrt sbar :=
      max_le (Real.sqrt_nonneg _) (min_le_left (Real.sqrt sbar) (v 1))
    calc (max 0 (min (Real.sqrt sbar) (v 1))) ^ 2
      _ ≤ (Real.sqrt sbar) ^ 2 := by
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg h0, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact h1
      _ = sbar := Real.sq_sqrt hs
  let ω₀ : ℝ → ℝ × ℝ := clampU ∘ u_rep
  have hω₀ : IsAdmissibleLongTermControl P sbar ω₀ :=
    ⟨hclamp_cont.measurable.comp hu_m.stronglyMeasurable_mk.measurable, fun t _ ↦ hclamp_mem _⟩
  let ω_lim : ℝ → ℝ × ℝ := fun t ↦ if t < a then ω₀ 0 else ω₀ (t - a)
  have hω_lim : IsAdmissibleLongTermControl P sbar ω_lim :=
    ⟨Measurable.ite measurableSet_Iio measurable_const (hω₀.1.comp (measurable_id.sub_const a)),
      fun t _ ↦ by
        by_cases hlt : t < a
        · simp only [ω_lim, hlt, ↓reduceIte]; exact hclamp_mem _
        · simp only [ω_lim, hlt, ↓reduceIte]; exact hclamp_mem _⟩
  have hae_eq : ∀ᵐ τ ∂volume.restrict (Icc 0 S),
      longTermField P U (y_lim τ) (ω₀ τ) =
        longTermF0 P U (y_lim τ) + ∑ k : Fin 2, u_lim τ k • longTermF P U k (y_lim τ) := by
    filter_upwards [hu_m.ae_eq_mk, hu_U] with τ hmk hmem
    have hu0 : (ω₀ τ).1 = u_lim τ 0 := by
      have hp0 := hmem (0 : Fin 2) (mem_univ _)
      simp only [Matrix.cons_val_zero] at hp0
      dsimp only [Function.comp_apply, ω₀, clampU, u_rep]
      rw [← hmk, min_eq_right hp0.2, max_eq_right hp0.1]
    have hu1 : Real.sqrt (ω₀ τ).2 = u_lim τ 1 := by
      have hq0 := hmem (1 : Fin 2) (mem_univ _)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq0
      dsimp only [Function.comp_apply, ω₀, clampU, u_rep]
      rw [← hmk, min_eq_right hq0.2, max_eq_right hq0.1, Real.sqrt_sq hq0.1]
    rw [longTermField_eq_affine]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    fin_cases k
    · simp [hu0]
    · simp [hu1]
  have hy0_eq : y_lim 0 = y := by
    have h0 := hy_unif.tendsto_at (left_mem_Icc.mpr hS.le)
    have hyj0 : (fun r ↦ yj (φ r) 0) = fun _ ↦ y := funext fun r ↦ longTermTraj_initial ..
    rw [hyj0] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hy_lim_eq : EqOn y_lim (longTermTraj P hP U sbar 0 S hS.le ω₀ (hω₀.on_Icc le_rfl) y)
      (Icc 0 S) := by
    refine eqOn_longTermTraj P hP U sbar 0 S hS.le ω₀ (hω₀.on_Icc le_rfl) ?_ ?_
    · exact hy_unif.continuousOn (Frequently.of_forall fun r ↦
        continuousOn_longTermTraj P hP U sbar 0 S hS.le _ _ y)
    · intro τ hτ
      rw [hy_sol τ hτ, hy0_eq]
      congr 1
      refine (intervalIntegral.integral_congr_ae ?_).symm
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_eq] with r hr hru
      exact hr ⟨(uIoc_of_le hτ.1 ▸ hru).1.le, (uIoc_of_le hτ.1 ▸ hru).2.trans hτ.2⟩
  have hω_shift : (fun τ ↦ ω_lim (τ + a)) =ᵐ[volume.restrict (Icc 0 S)] ω₀ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun τ hτ ↦ by
      have hna : ¬ τ + a < a := by linarith [hτ.1]
      simp [ω_lim, hna]
  refine ⟨φ, ω_lim, hω_lim, hφ, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hy_unif ε hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun r hr s hs_mem ↦ ?_⟩
  have hτ_mem : s - a ∈ Icc 0 S := ⟨sub_nonneg.mpr hs_mem.1, sub_le_sub_right hs_mem.2 a⟩
  have hs_eq1 : longTermTraj P hP U sbar a b hab.le (ωs (φ r)) ((hωs (φ r)).on_Icc ha) y s =
      yj (φ r) (s - a) := by
    have hsh := longTermTraj_shift_base hP U sbar ha hS.le (hωs (φ r)) y (s - a) hτ_mem
    have hab_eq : a + S = b := by dsimp only [S]; ring
    have has_eq : a + (s - a) = s := by ring
    simpa only [hab_eq, has_eq] using hsh
  have hs_eq2 : longTermTraj P hP U sbar a b hab.le ω_lim (hω_lim.on_Icc ha) y s =
      y_lim (s - a) := by
    have hsh := longTermTraj_shift_base hP U sbar ha hS.le hω_lim y (s - a) hτ_mem
    have hcon := longTermTraj_congr_control P hP U sbar 0 S hS.le
      ((isBoxControl_shift ha hω_lim).on_Icc le_rfl) (hω₀.on_Icc le_rfl) hω_shift y hτ_mem
    have hab_eq : a + S = b := by dsimp only [S]; ring
    have has_eq : a + (s - a) = s := by ring
    rw [hy_lim_eq hτ_mem, ← hcon]
    simpa only [hab_eq, has_eq] using hsh
  rw [hs_eq1, hs_eq2]
  exact hN r hr (s - a) hτ_mem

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

end Helpers

/-! ### 2. Phase 1: Target Penalty, Viability Kernel, Value Functions, and HJBV_long(i) -/

section Phase1Definitions

/-- Long-term target penalty `ṽ₀(x) = signedDist C' Ω x` (`eq. (v0l)`). -/
def longTermTargetPenalty (L : LongTermConstraints) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  HamiltonJacobi.signedDist (longTermTargetSet L) longTermStateDomain x

/-- Definitional unfolding of `longTermTargetPenalty`. -/
theorem longTermTargetPenalty_def (L : LongTermConstraints) (x : EuclideanSpace ℝ (Fin 3)) :
    longTermTargetPenalty L x =
      HamiltonJacobi.signedDist (longTermTargetSet L) longTermStateDomain x := by
  rw [longTermTargetPenalty]

/-- Characterization `ṽ₀(x) ≤ 0 ↔ x ∈ C'` for valid long-term constraints. -/
@[grind =]
theorem longTermTargetPenalty_nonpos_iff {L : LongTermConstraints} (hL : L.Valid)
    (x : EuclideanSpace ℝ (Fin 3)) :
    longTermTargetPenalty L x ≤ 0 ↔ x ∈ longTermTargetSet L :=
  HamiltonJacobi.signedDist_nonpos_iff (isClosed_longTermTargetSet L)
    (nonempty_longTermTargetSet hL) x

/-- When `C'` has strictly positive lower bounds, `ṽ₀` agrees with the global signed distance
relative to `Set.univ`. -/
theorem longTermTargetPenalty_eq_univ {L : LongTermConstraints}
    (hp : 0 < L.prodTargetMin) (hq : 0 < L.qualTargetMin) (hi : 0 < L.invTargetMin) :
    longTermTargetPenalty L = HamiltonJacobi.signedDist (longTermTargetSet L) Set.univ := by
  refine HamiltonJacobi.signedDist_eq_univ_of_subset_interior (isClosed_longTermTargetSet L) ?_
  rw [interior_longTermStateDomain_eq]
  exact fun _ hx ↦ ⟨hp.trans_le hx.1.1, hq.trans_le hx.2.1.1, hi.trans_le hx.2.2.1⟩

/-- Global `1`-Lipschitz continuity of `longTermTargetPenalty` when `C' ⊆ interior Ω`. -/
theorem lipschitzWith_longTermTargetPenalty {L : LongTermConstraints}
    (hp : 0 < L.prodTargetMin) (hq : 0 < L.qualTargetMin) (hi : 0 < L.invTargetMin) :
    LipschitzWith 1 (longTermTargetPenalty L) := by
  rw [longTermTargetPenalty_eq_univ hp hq hi]
  exact HamiltonJacobi.lipschitzWith_signedDist_univ (isClosed_longTermTargetSet L)

/-- Continuity of `longTermTargetPenalty` when `C' ⊆ interior Ω`. -/
theorem continuous_longTermTargetPenalty {L : LongTermConstraints}
    (hp : 0 < L.prodTargetMin) (hq : 0 < L.qualTargetMin) (hi : 0 < L.invTargetMin) :
    Continuous (longTermTargetPenalty L) :=
  (lipschitzWith_longTermTargetPenalty hp hq hi).continuous

/-- Long-term viability kernel `Viab_{C'}` on `[0, ∞)` (`main.tex:671`). -/
def longTermViabilityKernel (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y ∈ longTermStateDomain | ∃ (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControl P sbar ω),
    ∀ (s : ℝ) (hs : 0 ≤ s),
      longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s ∈ longTermTargetSet L}

/-- Definitional unfolding of `longTermViabilityKernel`. -/
theorem longTermViabilityKernel_def (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)
    (L : LongTermConstraints) :
    longTermViabilityKernel P hP U sbar L =
      {y ∈ longTermStateDomain | ∃ (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControl P sbar ω),
        ∀ (s : ℝ) (hs : 0 ≤ s),
          longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s ∈ longTermTargetSet L} := by
  rw [longTermViabilityKernel]

/-- Membership characterization for `longTermViabilityKernel`. -/
@[simp, grind =]
theorem mem_longTermViabilityKernel_iff {P : ProductionParameters} {hP : P.Nonneg} {U sbar : ℝ}
    {L : LongTermConstraints} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ longTermViabilityKernel P hP U sbar L ↔
      y ∈ longTermStateDomain ∧ ∃ (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControl P sbar ω),
        ∀ (s : ℝ) (hs : 0 ≤ s),
          longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s ∈ longTermTargetSet L := by
  rw [longTermViabilityKernel]; rfl

/-- `Viab_{C'} ⊆ C'`. -/
theorem longTermViabilityKernel_subset_targetSet {P : ProductionParameters} {hP : P.Nonneg}
    {U sbar : ℝ} {L : LongTermConstraints} :
    longTermViabilityKernel P hP U sbar L ⊆ longTermTargetSet L := by
  rintro y ⟨_, ω, hω, htraj⟩
  simpa only [longTermTraj_initial] using htraj 0 le_rfl

/-- For valid constraints, `Viab_{C'} ⊆ K`. -/
theorem longTermViabilityKernel_subset_constraintSet {P : ProductionParameters} {hP : P.Nonneg}
    {U sbar : ℝ} {L : LongTermConstraints} (hL : L.Valid) :
    longTermViabilityKernel P hP U sbar L ⊆ longTermConstraintSet L :=
  longTermViabilityKernel_subset_targetSet.trans (longTermTargetSet_subset_constraintSet hL)

/-- `Viab_{C'} ⊆ Ω`. -/
theorem longTermViabilityKernel_subset_domain {P : ProductionParameters} {hP : P.Nonneg}
    {U sbar : ℝ} {L : LongTermConstraints} :
    longTermViabilityKernel P hP U sbar L ⊆ longTermStateDomain := fun _ hy ↦ hy.1

/-- Equivalence between `[0, ∞)` viability and `(t₁, ∞)` viability starting at `X(t₁) = y`. -/
theorem longTermViabilityKernel_iff_from_t1 {P : ProductionParameters} {hP : P.Nonneg}
    {U sbar : ℝ} {L : LongTermConstraints} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ longTermViabilityKernel P hP U sbar L ↔
      y ∈ longTermStateDomain ∧ ∃ (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControl P sbar ω),
        ∀ (s : ℝ) (hs : t₁ < s),
          longTermTraj P hP U sbar t₁ s hs.le ω (hω.on_Icc ht₁) y s ∈
            longTermTargetSet L := by
  constructor
  · rintro ⟨hy, ω, hω, htraj⟩
    let ω' : ℝ → ℝ × ℝ := fun t ↦ if t < t₁ then ω 0 else ω (t - t₁)
    have hω' : IsAdmissibleLongTermControl P sbar ω' :=
      ⟨Measurable.ite measurableSet_Iio measurable_const (hω.1.comp (measurable_id.sub_const t₁)),
        fun t _ ↦ by
          by_cases hlt : t < t₁
          · simp [ω', hlt, hω.2 0 le_rfl]
          · simp [ω', hlt, hω.2 (t - t₁) (sub_nonneg.mpr (not_lt.mp hlt))]⟩
    refine ⟨hy, ω', hω', fun s hs ↦ ?_⟩
    have hsh := longTermTraj_shift_base hP U sbar ht₁ (sub_nonneg.mpr hs.le) hω' y
      (s - t₁) ⟨sub_nonneg.mpr hs.le, le_rfl⟩
    have hcon : longTermTraj P hP U sbar 0 (s - t₁) (sub_nonneg.mpr hs.le)
        (fun τ ↦ ω' (τ + t₁)) ((isBoxControl_shift ht₁ hω').on_Icc le_rfl) y (s - t₁) =
        longTermTraj P hP U sbar 0 (s - t₁) (sub_nonneg.mpr hs.le) ω (hω.on_Icc le_rfl) y
          (s - t₁) := by
      refine longTermTraj_congr_control P hP U sbar 0 (s - t₁) (sub_nonneg.mpr hs.le) _ _ ?_ y
        ⟨sub_nonneg.mpr hs.le, le_rfl⟩
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun τ hτ ↦ by
        have hnt : ¬ τ + t₁ < t₁ := by linarith [hτ.1]
        simp [ω', hnt]
    have heq := longTermTraj_end_congr hP U sbar hs.le (by linarith : t₁ ≤ t₁ + (s - t₁))
      (by ring : s = t₁ + (s - t₁)) (hω'.on_Icc ht₁) (hω'.on_Icc ht₁) y
    rw [heq, hsh, hcon]
    exact htraj (s - t₁) (sub_nonneg.mpr hs.le)
  · rintro ⟨hy, ω', hω', htraj⟩
    let ω : ℝ → ℝ × ℝ := fun r ↦ ω' (r + t₁)
    have hω : IsAdmissibleLongTermControl P sbar ω := isBoxControl_shift ht₁ hω'
    refine ⟨hy, ω, hω, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [longTermTraj_initial]
      have hcont := continuousOn_longTermTraj P hP U sbar 0 1 zero_le_one ω (hω.on_Icc le_rfl) y
      have htend : Tendsto (fun n : ℕ ↦ longTermTraj P hP U sbar 0 1 zero_le_one ω
          (hω.on_Icc le_rfl) y (1 / ((n : ℝ) + 1))) atTop (𝓝 y) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hmem_Icc : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := fun n ↦
          ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by positivity)⟩
        have hcomp := (hcont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv
            (Eventually.of_forall hmem_Icc))
        simpa only [Function.comp_def, longTermTraj_initial] using hcomp
      refine (isClosed_longTermTargetSet L).mem_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hres := longTermTraj_restrict P hP U sbar 0 (1 / ((n : ℝ) + 1)) 1 hpos.le hle1 ω
        (hω.on_Icc le_rfl) y ⟨hpos.le, le_rfl⟩
      have hsh := longTermTraj_shift_base hP U sbar ht₁ hpos.le hω' y
        (1 / ((n : ℝ) + 1)) ⟨hpos.le, le_rfl⟩
      rw [← hres, ← hsh]
      exact htraj (t₁ + 1 / ((n : ℝ) + 1)) (by linarith)
    · have hsh := longTermTraj_shift_base hP U sbar ht₁ hs_pos.le hω' y s ⟨hs_pos.le, le_rfl⟩
      rw [← hsh]
      exact htraj (t₁ + s) (by linarith)

private noncomputable def longTermTrajSup (P : ProductionParameters) (hP : P.Nonneg)
    (U sbar lam : ℝ) (L : LongTermConstraints)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω})
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
    Real.exp (-lam * s.1) *
      longTermTargetPenalty L (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1))

/-- Time-shifted stationary infinite-horizon value function `ṽ(y)` (`main.tex:687`, shifted so
`y = X(t₁)` corresponds to `s = 0`). -/
def longTermViabValue (P : ProductionParameters) (hP : P.Nonneg) (U sbar lam : ℝ)
    (L : LongTermConstraints) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
    longTermTrajSup P hP U sbar lam L ω y)

/-- Definitional unfolding of `longTermViabValue`. -/
theorem longTermViabValue_def (P : ProductionParameters) (hP : P.Nonneg) (U sbar lam : ℝ)
    (L : LongTermConstraints) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermViabValue P hP U sbar lam L y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
        sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
          Real.exp (-lam * s.1) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1))) := by
  rw [longTermViabValue]
  simp only [longTermTrajSup]

/-- Literal paper infinite-horizon expression (`main.tex:687`) with unshifted factor `e^{-λ θ}`
over `θ ∈ (t₁, ∞)` starting at `X(t₁) = y`. -/
def longTermViabValueLiteral (P : ProductionParameters) (hP : P.Nonneg) (U sbar lam : ℝ)
    (L : LongTermConstraints) (t₁ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ht₁ : 0 ≤ t₁ then
    sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      sSup (Set.range fun θ : {θ : ℝ // t₁ < θ} ↦
        Real.exp (-lam * θ.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar t₁ θ.1 θ.2.le ω.1 (ω.2.on_Icc ht₁) y θ.1)))
  else 0

/-- Definitional unfolding of `longTermViabValueLiteral`. -/
theorem longTermViabValueLiteral_def (P : ProductionParameters) (hP : P.Nonneg) (U sbar lam : ℝ)
    (L : LongTermConstraints) (t₁ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermViabValueLiteral P hP U sbar lam L t₁ y =
      if ht₁ : 0 ≤ t₁ then
        sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
          sSup (Set.range fun θ : {θ : ℝ // t₁ < θ} ↦
            Real.exp (-lam * θ.1) *
              longTermTargetPenalty L
                (longTermTraj P hP U sbar t₁ θ.1 θ.2.le ω.1 (ω.2.on_Icc ht₁) y θ.1)))
      else 0 := by
  rw [longTermViabValueLiteral]

private lemma abs_exp_mul_targetPenalty_le {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControl P sbar ω)
    (y : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 ≤ s) :
    |Real.exp (-lam * s) *
        longTermTargetPenalty L (longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s)| ≤
      |longTermTargetPenalty L 0| + ‖y‖ +
        (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) /
          (lam - longTermFieldLip P U) := by
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ longTermStateDomain := by simp
  have hlam_pos : 0 < lam := (one_le_longTermFieldLip P U).trans_lt hlam |> lt_trans zero_lt_one
  have hdiff_pos : 0 < lam - longTermFieldLip P U := sub_pos.mpr hlam
  have hpen := HamiltonJacobi.abs_signedDist_le_add_dist (M := longTermTargetSet L)
    (Ω := longTermStateDomain) (x := longTermTraj P hP U sbar 0 s hs ω (hω.on_Icc le_rfl) y s) hx₀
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
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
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
        dsimp only [longTermTargetPenalty]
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

private lemma nonempty_admissibleLongTermControl {P : ProductionParameters} {sbar : ℝ}
    (hp : P.pMin ≤ P.pMax) (hs : 0 ≤ sbar) :
    Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
  ⟨⟨fun _ ↦ (P.pMin, 0), isBoxControl_const ⟨⟨le_rfl, hp⟩, ⟨le_rfl, hs⟩⟩⟩⟩

private lemma targetPenalty_le_longTermTrajSup {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω})
    (y : EuclideanSpace ℝ (Fin 3)) :
    longTermTargetPenalty L y ≤ longTermTrajSup P hP U sbar lam L ω y := by
  have h0 : longTermTargetPenalty L y =
      Real.exp (-lam * 0) *
        longTermTargetPenalty L (longTermTraj P hP U sbar 0 0 le_rfl ω.1 (ω.2.on_Icc le_rfl) y 0) :=
    by simp
  rw [h0]
  exact le_csSup (bddAbove_longTermTrajSup hP L hlam ω y) ⟨⟨0, le_rfl⟩, rfl⟩

/-- Uniform upper bound on `longTermViabValue` objective over all admissible controls. -/
theorem bddBelow_longTermViabValue_range {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (y : EuclideanSpace ℝ (Fin 3)) :
    BddBelow (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      sSup (Set.range fun s : {s : ℝ // 0 ≤ s} ↦
        Real.exp (-lam * s.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 s.1 s.2 ω.1 (ω.2.on_Icc le_rfl) y s.1))) :=
  ⟨longTermTargetPenalty L y, by
    rintro _ ⟨ω, rfl⟩
    exact targetPenalty_le_longTermTrajSup hP L hlam ω y⟩

/-- Lower obstacle bound `ṽ₀(y) ≤ ṽ(y)`. -/
theorem longTermTargetPenalty_le_longTermViabValue {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} (L : LongTermConstraints)
    (hlam : longTermFieldLip P U < lam) (y : EuclideanSpace ℝ (Fin 3)) :
    longTermTargetPenalty L y ≤ longTermViabValue P hP U sbar lam L y := by
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  refine le_csInf ⟨_, ω₀, rfl⟩ ?_
  rintro _ ⟨ω, rfl⟩
  exact targetPenalty_le_longTermTrajSup hP L hlam ω y

private lemma longTermTrajSup_eq_Ioi_zero {P : ProductionParameters} (hP : P.Nonneg)
    {U sbar lam : ℝ} (L : LongTermConstraints) (hlam : longTermFieldLip P U < lam)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω})
    (y : EuclideanSpace ℝ (Fin 3)) :
    longTermTrajSup P hP U sbar lam L ω y =
      sSup (Set.range fun r : {r : ℝ // 0 < r} ↦
        Real.exp (-lam * r.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 r.1 r.2.le ω.1 (ω.2.on_Icc le_rfl) y r.1)) := by
  have hBdd := bddAbove_longTermTrajSup hP L hlam ω y
  have hBdd_pos : BddAbove (Set.range fun r : {r : ℝ // 0 < r} ↦
      Real.exp (-lam * r.1) *
        longTermTargetPenalty L
          (longTermTraj P hP U sbar 0 r.1 r.2.le ω.1 (ω.2.on_Icc le_rfl) y r.1)) := by
    obtain ⟨M, hM⟩ := hBdd
    refine ⟨M, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact hM ⟨⟨r.1, r.2.le⟩, rfl⟩
  have hne_pos : (Set.range fun r : {r : ℝ // 0 < r} ↦
      Real.exp (-lam * r.1) *
        longTermTargetPenalty L
          (longTermTraj P hP U sbar 0 r.1 r.2.le ω.1 (ω.2.on_Icc le_rfl) y r.1)).Nonempty :=
    ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨⟨0, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [longTermTraj_initial, mul_zero, Real.exp_zero, one_mul]
      let X₁ := longTermTraj P hP U sbar 0 1 zero_le_one ω.1 (ω.2.on_Icc le_rfl) y
      have hX₁_cont : ContinuousOn X₁ (Icc 0 1) :=
        continuousOn_longTermTraj P hP U sbar 0 1 zero_le_one ω.1 (ω.2.on_Icc le_rfl) y
      by_cases hyC : y ∈ longTermTargetSet L
      · by_cases hall : ∀ N : ℕ, ∃ r ∈ Ioc (0 : ℝ) (1 / ((N : ℝ) + 1)), X₁ r ∉ longTermTargetSet L
        · obtain ⟨r, hr, hrnC⟩ := hall 0
          have hr1 : r ≤ 1 := hr.2.trans (by norm_num)
          have hpen_nn : 0 ≤ longTermTargetPenalty L (X₁ r) := by
            dsimp only [longTermTargetPenalty]
            rw [HamiltonJacobi.signedDist_of_notMem hrnC]
            exact Metric.infDist_nonneg
          have hy_np : longTermTargetPenalty L y ≤ 0 := by
            dsimp only [longTermTargetPenalty]
            rw [HamiltonJacobi.signedDist_of_mem hyC]
            exact neg_nonpos.mpr Metric.infDist_nonneg
          have hterm : 0 ≤ Real.exp (-lam * r) *
              longTermTargetPenalty L
                (longTermTraj P hP U sbar 0 r hr.1.le ω.1 (ω.2.on_Icc le_rfl) y r) := by
            rw [longTermTraj_restrict P hP U sbar 0 r 1 hr.1.le hr1 ω.1 (ω.2.on_Icc le_rfl) y
              ⟨hr.1.le, le_rfl⟩]
            exact mul_nonneg (Real.exp_nonneg _) hpen_nn
          exact hy_np.trans (hterm.trans (le_csSup hBdd_pos ⟨⟨r, hr.1⟩, rfl⟩))
        · push Not at hall
          obtain ⟨N, hN⟩ := hall
          have htend_r : Tendsto (fun k : ℕ ↦ 1 / ((N : ℝ) + (k : ℝ) + 2)) atTop (𝓝 0) := by
            have hdiv : Tendsto (fun k : ℕ ↦ (N : ℝ) + (k : ℝ) + 2) atTop atTop :=
              (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add
                tendsto_const_nhds
            exact tendsto_const_nhds.div_atTop hdiv
          have htend_X : Tendsto (fun k : ℕ ↦ X₁ (1 / ((N : ℝ) + (k : ℝ) + 2))) atTop (𝓝 y) := by
            have hmem : ∀ k : ℕ, 1 / ((N : ℝ) + (k : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := fun k ↦ by
              have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
              have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
            have h0 := (hX₁_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_r
                (Eventually.of_forall hmem))
            simpa only [Function.comp_def, X₁, longTermTraj_initial] using h0
          have htend_dist : Tendsto (fun k : ℕ ↦
              -Metric.infDist (X₁ (1 / ((N : ℝ) + (k : ℝ) + 2)))
                (longTermStateDomain \ longTermTargetSet L)) atTop
              (𝓝 (-Metric.infDist y (longTermStateDomain \ longTermTargetSet L))) :=
            ((Metric.continuous_infDist_pt
              (longTermStateDomain \ longTermTargetSet L)).neg.continuousAt.tendsto).comp htend_X
          have htend_val : Tendsto (fun k : ℕ ↦
              Real.exp (-lam * (1 / ((N : ℝ) + (k : ℝ) + 2))) *
                longTermTargetPenalty L
                  (X₁ (1 / ((N : ℝ) + (k : ℝ) + 2)))) atTop
              (𝓝 (longTermTargetPenalty L y)) := by
            have hexp : Tendsto (fun k : ℕ ↦
                Real.exp (-lam * (1 / ((N : ℝ) + (k : ℝ) + 2)))) atTop (𝓝 1) := by
              have hm := htend_r.const_mul (-lam)
              rw [mul_zero] at hm
              simpa only [Function.comp_def, Real.exp_zero] using
                (Real.continuous_exp.continuousAt.tendsto).comp hm
            have hpen_eq : ∀ k : ℕ, longTermTargetPenalty L
                (X₁ (1 / ((N : ℝ) + (k : ℝ) + 2))) =
                -Metric.infDist (X₁ (1 / ((N : ℝ) + (k : ℝ) + 2)))
                  (longTermStateDomain \ longTermTargetSet L) := fun k ↦ by
              have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
              have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
              have hr_mem : 1 / ((N : ℝ) + (k : ℝ) + 2) ∈
                  Ioc (0 : ℝ) (1 / ((N : ℝ) + 1)) := by
                refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
                linarith
              exact HamiltonJacobi.signedDist_of_mem (hN _ hr_mem)
            have hy_eq : longTermTargetPenalty L y =
                -Metric.infDist y (longTermStateDomain \ longTermTargetSet L) :=
              HamiltonJacobi.signedDist_of_mem hyC
            rw [hy_eq]
            simpa only [one_mul] using
              (hexp.mul htend_dist).congr' (Eventually.of_forall fun k ↦ by simp only [hpen_eq])
          refine le_of_tendsto htend_val (Eventually.of_forall fun k ↦ ?_)
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hk_pos : (0 : ℝ) < 1 / ((N : ℝ) + (k : ℝ) + 2) := by positivity
          have hk1 : 1 / ((N : ℝ) + (k : ℝ) + 2) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          dsimp only [X₁]
          rw [← longTermTraj_restrict P hP U sbar 0 (1 / ((N : ℝ) + (k : ℝ) + 2)) 1
            hk_pos.le hk1 ω.1 (ω.2.on_Icc le_rfl) y ⟨hk_pos.le, le_rfl⟩]
          exact le_csSup hBdd_pos ⟨⟨1 / ((N : ℝ) + (k : ℝ) + 2), hk_pos⟩, rfl⟩
      · have hopen : ∀ᶠ z in 𝓝 y, z ∉ longTermTargetSet L :=
          (isClosed_longTermTargetSet L).isOpen_compl.eventually_mem hyC
        have hev_out : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] 0, X₁ r ∉ longTermTargetSet L := by
          have h0 : X₁ 0 = y := longTermTraj_initial ..
          exact (hX₁_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.eventually
            (by simpa only [h0] using hopen)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev_out
        have htend_r : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have htend_X : Tendsto (fun k : ℕ ↦ X₁ (1 / ((k : ℝ) + 1))) atTop (𝓝 y) := by
          have hmem : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := fun k ↦ by
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
          have h0 := (hX₁_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_r
              (Eventually.of_forall hmem))
          simpa only [Function.comp_def, X₁, longTermTraj_initial] using h0
        have htend_val : Tendsto (fun k : ℕ ↦
            Real.exp (-lam * (1 / ((k : ℝ) + 1))) *
              Metric.infDist (X₁ (1 / ((k : ℝ) + 1))) (longTermTargetSet L)) atTop
            (𝓝 (longTermTargetPenalty L y)) := by
          have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-lam * (1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
            have hm := htend_r.const_mul (-lam)
            rw [mul_zero] at hm
            simpa only [Function.comp_def, Real.exp_zero] using
              (Real.continuous_exp.continuousAt.tendsto).comp hm
          have hdist : Tendsto (fun k : ℕ ↦
              Metric.infDist (X₁ (1 / ((k : ℝ) + 1))) (longTermTargetSet L)) atTop
              (𝓝 (Metric.infDist y (longTermTargetSet L))) :=
            ((Metric.continuous_infDist_pt _).continuousAt.tendsto).comp htend_X
          dsimp only [longTermTargetPenalty]
          rw [HamiltonJacobi.signedDist_of_notMem hyC]
          simpa only [one_mul] using hexp.mul hdist
        refine le_of_tendsto htend_val ?_
        filter_upwards [htend_r (Metric.ball_mem_nhds 0 hδ_pos)] with k hk
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hnotC : X₁ (1 / ((k : ℝ) + 1)) ∉ longTermTargetSet L := hδ ⟨hk, hk_pos.le, hk1⟩
        dsimp only [longTermTargetPenalty]
        rw [← HamiltonJacobi.signedDist_of_notMem (Ω := longTermStateDomain) hnotC]
        dsimp only [X₁]
        rw [← longTermTraj_restrict P hP U sbar 0 (1 / ((k : ℝ) + 1)) 1 hk_pos.le hk1 ω.1
            (ω.2.on_Icc le_rfl) y ⟨hk_pos.le, le_rfl⟩]
        exact le_csSup hBdd_pos ⟨⟨1 / ((k : ℝ) + 1), hk_pos⟩, rfl⟩
    · exact le_csSup hBdd_pos ⟨⟨s, hs_pos⟩, rfl⟩
  · refine csSup_le hne_pos ?_
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    exact le_csSup hBdd ⟨⟨r, hr.le⟩, rfl⟩

/-- Exact relation between the literal `eq. (uti_viab)` expression (`main.tex:687`) and the
time-shifted stationary value function: `longTermViabValueLiteral ... t₁ y = e^{-λ t₁} ṽ(y)`. -/
theorem longTermViabValueLiteral_eq {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} (L : LongTermConstraints)
    (hlam : longTermFieldLip P U < lam) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (y : EuclideanSpace ℝ (Fin 3)) :
    longTermViabValueLiteral P hP U sbar lam L t₁ y =
      Real.exp (-lam * t₁) * longTermViabValue P hP U sbar lam L y := by
  rw [longTermViabValueLiteral_def]
  simp only [ht₁, ↓reduceDIte]
  have hexp_pos : 0 < Real.exp (-lam * t₁) := Real.exp_pos _
  have hobj_eq : ∀ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω},
      sSup (Set.range fun θ : {θ : ℝ // t₁ < θ} ↦
        Real.exp (-lam * θ.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar t₁ θ.1 θ.2.le ω.1 (ω.2.on_Icc ht₁) y θ.1)) =
      Real.exp (-lam * t₁) *
        longTermTrajSup P hP U sbar lam L
          ⟨fun r ↦ ω.1 (r + t₁), isBoxControl_shift ht₁ ω.2⟩ y := fun ω ↦ by
    let ω' : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
      ⟨fun r ↦ ω.1 (r + t₁), isBoxControl_shift ht₁ ω.2⟩
    rw [longTermTrajSup_eq_Ioi_zero hP L hlam ω' y]
    have hset : (Set.range fun θ : {θ : ℝ // t₁ < θ} ↦
        Real.exp (-lam * θ.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar t₁ θ.1 θ.2.le ω.1 (ω.2.on_Icc ht₁) y θ.1)) =
        (fun v ↦ Real.exp (-lam * t₁) * v) '' (Set.range fun r : {r : ℝ // 0 < r} ↦
          Real.exp (-lam * r.1) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 r.1 r.2.le ω'.1 (ω'.2.on_Icc le_rfl) y r.1)) := by
      ext z
      constructor
      · rintro ⟨⟨θ, hθ⟩, rfl⟩
        refine ⟨Real.exp (-lam * (θ - t₁)) *
            longTermTargetPenalty L
              (longTermTraj P hP U sbar 0 (θ - t₁) (sub_nonneg.mpr hθ.le) ω'.1
                (ω'.2.on_Icc le_rfl) y (θ - t₁)),
          ⟨⟨θ - t₁, sub_pos.mpr hθ⟩, rfl⟩, ?_⟩
        dsimp only; dsimp only [ω']
        have hsh := longTermTraj_shift_base hP U sbar ht₁ (sub_nonneg.mpr hθ.le) ω.2 y (θ - t₁)
          ⟨sub_nonneg.mpr hθ.le, le_rfl⟩
        have heq := longTermTraj_end_congr hP U sbar hθ.le (by linarith : t₁ ≤ t₁ + (θ - t₁))
          (by ring : θ = t₁ + (θ - t₁)) (ω.2.on_Icc ht₁) (ω.2.on_Icc ht₁) y
        rw [heq, hsh, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      · rintro ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩
        refine ⟨⟨t₁ + r, by linarith⟩, ?_⟩
        dsimp only; dsimp only [ω']
        have hsh := longTermTraj_shift_base hP U sbar ht₁ hr.le ω.2 y r ⟨hr.le, le_rfl⟩
        rw [← hsh, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
    rw [hset]
    have hBdd_pos : BddAbove (Set.range fun r : {r : ℝ // 0 < r} ↦
        Real.exp (-lam * r.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 r.1 r.2.le ω'.1 (ω'.2.on_Icc le_rfl) y r.1)) := by
      obtain ⟨M, hM⟩ := bddAbove_longTermTrajSup hP L hlam ω' y
      exact ⟨M, by rintro _ ⟨r, rfl⟩; exact hM ⟨⟨r.1, r.2.le⟩, rfl⟩⟩
    have hne_pos : (Set.range fun r : {r : ℝ // 0 < r} ↦
        Real.exp (-lam * r.1) *
          longTermTargetPenalty L
            (longTermTraj P hP U sbar 0 r.1 r.2.le ω'.1 (ω'.2.on_Icc le_rfl) y r.1)).Nonempty :=
      ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne_pos.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hBdd_pos hv) hexp_pos.le
    · rw [← le_div_iff₀' hexp_pos]
      refine csSup_le hne_pos fun v hv ↦ (le_div_iff₀' hexp_pos).mpr ?_
      exact le_csSup ((monotone_id.const_mul hexp_pos.le).map_bddAbove hBdd_pos) ⟨v, hv, rfl⟩
  simp only [hobj_eq]
  obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hexp_pos]
    refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω', rfl⟩
    dsimp only
    let ωfun : ℝ → ℝ × ℝ := fun t ↦ if t < t₁ then ω'.1 0 else ω'.1 (t - t₁)
    have hωfun : IsAdmissibleLongTermControl P sbar ωfun :=
      ⟨Measurable.ite measurableSet_Iio measurable_const (ω'.2.1.comp (measurable_id.sub_const t₁)),
        fun t _ ↦ by
          by_cases hlt : t < t₁
          · simp [ωfun, hlt, ω'.2.2 0 le_rfl]
          · simp [ωfun, hlt, ω'.2.2 (t - t₁) (sub_nonneg.mpr (not_lt.mp hlt))]⟩
    have hcon_sup : longTermTrajSup P hP U sbar lam L
        ⟨fun r ↦ ωfun (r + t₁), isBoxControl_shift ht₁ hωfun⟩ y =
        longTermTrajSup P hP U sbar lam L ω' y := by
      simp only [longTermTrajSup]
      congr 1; ext z; constructor <;> rintro ⟨s, rfl⟩ <;> refine ⟨s, ?_⟩
      · have hcon := longTermTraj_congr_control P hP U sbar 0 s.1 s.2
          ((isBoxControl_shift ht₁ hωfun).on_Icc le_rfl) (ω'.2.on_Icc le_rfl) ?_ y ⟨s.2, le_rfl⟩
        · dsimp only; rw [hcon]
        · rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
          exact Eventually.of_forall fun τ hτ ↦ by
            have hnt : ¬ τ + t₁ < t₁ := by linarith [hτ.1]
            simp [ωfun, hnt]
      · have hcon := longTermTraj_congr_control P hP U sbar 0 s.1 s.2
          ((isBoxControl_shift ht₁ hωfun).on_Icc le_rfl) (ω'.2.on_Icc le_rfl) ?_ y ⟨s.2, le_rfl⟩
        · dsimp only; rw [hcon]
        · rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
          exact Eventually.of_forall fun τ hτ ↦ by
            have hnt : ¬ τ + t₁ < t₁ := by linarith [hτ.1]
            simp [ωfun, hnt]
    rw [div_le_iff₀' hexp_pos, ← hcon_sup]
    have hBdd_lhs : BddBelow (Set.range fun ω :
        {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
        Real.exp (-lam * t₁) *
          longTermTrajSup P hP U sbar lam L
            ⟨fun r ↦ ω.1 (r + t₁), isBoxControl_shift ht₁ ω.2⟩ y) :=
      ⟨Real.exp (-lam * t₁) * longTermTargetPenalty L y, by
        rintro _ ⟨ω, rfl⟩
        exact mul_le_mul_of_nonneg_left (targetPenalty_le_longTermTrajSup hP L hlam _ y)
          hexp_pos.le⟩
    exact csInf_le hBdd_lhs ⟨⟨ωfun, hωfun⟩, rfl⟩
  · refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_longTermViabValue_range hP L hlam y)
      ⟨⟨fun r ↦ ω.1 (r + t₁), isBoxControl_shift ht₁ ω.2⟩, rfl⟩) hexp_pos.le

end Phase1Definitions

/-! ### 3. Theorem `HJBV_long(i)`: Characterization of `Viab_{C'}` -/

section HJBVLongI

private lemma longTerm_one_step_invariance {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} {L : LongTermConstraints}
    (hL : L.Valid) (hlam : longTermFieldLip P U < lam) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : longTermViabValue P hP U sbar lam L z ≤ 0) :
    ∃ (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControl P sbar ω),
      (∀ s (hs_mem : s ∈ Icc (0 : ℝ) 1),
        longTermTraj P hP U sbar 0 s hs_mem.1 ω (hω.on_Icc le_rfl) z s ∈ longTermTargetSet L) ∧
      longTermViabValue P hP U sbar lam L
        (longTermTraj P hP U sbar 0 1 zero_le_one ω (hω.on_Icc le_rfl) z 1) ≤ 0 := by
  have hlam_pos : 0 < lam := (one_le_longTermFieldLip P U).trans_lt hlam |> lt_trans zero_lt_one
  have hBdd := bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam z
  have hne : (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} ↦
      longTermTrajSup P hP U sbar lam L ω z).Nonempty := by
    obtain ⟨ω₀⟩ := nonempty_admissibleLongTermControl hp hs
    exact ⟨_, ⟨ω₀, rfl⟩⟩
  have hexists : ∀ n : ℕ, ∃ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω},
      longTermTrajSup P hP U sbar lam L ω z < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : longTermViabValue P hP U sbar lam L z < 1 / ((n : ℝ) + 1) :=
      hz.trans_lt (by positivity)
    rw [longTermViabValue_def] at hlt
    simp only [longTermTrajSup] at hne
    obtain ⟨_, ⟨ω, rfl⟩, hlt'⟩ := (csInf_lt_iff hBdd hne).mp hlt
    exact ⟨ω, hlt'⟩
  choose ωs hωs_lt using hexists
  obtain ⟨φ, ω_step, hω_step, hφ, hunif⟩ := exists_longTermTraj_limit_on_Icc hP hp hs U
    le_rfl zero_lt_one z (fun j ↦ (ωs j).1) (fun j ↦ (ωs j).2)
  refine ⟨ω_step, hω_step, fun s hs_mem ↦ ?_, ?_⟩
  · have htraj_eq : longTermTraj P hP U sbar 0 s hs_mem.1 ω_step (hω_step.on_Icc le_rfl) z s =
        longTermTraj P hP U sbar 0 1 zero_le_one ω_step (hω_step.on_Icc le_rfl) z s :=
      longTermTraj_restrict P hP U sbar 0 s 1 hs_mem.1 hs_mem.2 ω_step (hω_step.on_Icc le_rfl) z
        ⟨hs_mem.1, le_rfl⟩
    rw [htraj_eq]
    have htend : Tendsto (fun r ↦
        Metric.infDist
          (longTermTraj P hP U sbar 0 1 zero_le_one (ωs (φ r)).1 ((ωs (φ r)).2.on_Icc le_rfl) z s)
          (longTermTargetSet L)) atTop (𝓝 0) := by
      have hbnd_lim : Tendsto (fun r : ℕ ↦ Real.exp lam / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbnd_lim
        (fun _ ↦ Metric.infDist_nonneg) fun r ↦ ?_
      · have hle_sup := le_csSup (bddAbove_longTermTrajSup hP L hlam (ωs (φ r)) z)
          ⟨⟨s, hs_mem.1⟩, rfl⟩
        dsimp only at hle_sup
        have hlt_r := (hle_sup.trans_lt (hωs_lt (φ r))).le
        have hres := longTermTraj_restrict P hP U sbar 0 s 1 hs_mem.1 hs_mem.2 (ωs (φ r)).1
          ((ωs (φ r)).2.on_Icc le_rfl) z ⟨hs_mem.1, le_rfl⟩
        rw [hres] at hlt_r
        set w := longTermTraj P hP U sbar 0 1 zero_le_one (ωs (φ r)).1
          ((ωs (φ r)).2.on_Icc le_rfl) z s
        have hpen_le : longTermTargetPenalty L w ≤ Real.exp lam / ((φ r : ℝ) + 1) := by
          have hexp_s : 0 < Real.exp (-lam * s) := Real.exp_pos _
          have h1 : longTermTargetPenalty L w ≤ Real.exp (lam * s) * (1 / ((φ r : ℝ) + 1)) := by
            calc longTermTargetPenalty L w
              _ = Real.exp (lam * s) * (Real.exp (-lam * s) * longTermTargetPenalty L w) := by
                  rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
              _ ≤ Real.exp (lam * s) * (1 / ((φ r : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hlt_r (Real.exp_nonneg _)
          have hexp_le : Real.exp (lam * s) ≤ Real.exp lam :=
            Real.exp_le_exp.mpr (by nlinarith [hs_mem.2])
          exact h1.trans (by
            calc Real.exp (lam * s) * (1 / ((φ r : ℝ) + 1))
              _ ≤ Real.exp lam * (1 / ((φ r : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right hexp_le (by positivity)
              _ = Real.exp lam / ((φ r : ℝ) + 1) := by ring)
        exact (infDist_le_max_signedDist (longTermTargetSet L) longTermStateDomain w).trans
          (max_le hpen_le (by positivity))
    have htend2 : Tendsto (fun r ↦
        Metric.infDist
          (longTermTraj P hP U sbar 0 1 zero_le_one (ωs (φ r)).1 ((ωs (φ r)).2.on_Icc le_rfl) z s)
          (longTermTargetSet L)) atTop
        (𝓝 (Metric.infDist
          (longTermTraj P hP U sbar 0 1 zero_le_one ω_step (hω_step.on_Icc le_rfl) z s)
          (longTermTargetSet L))) :=
      ((Metric.continuous_infDist_pt _).tendsto _).comp (hunif.tendsto_at hs_mem)
    have hinf0 : Metric.infDist
        (longTermTraj P hP U sbar 0 1 zero_le_one ω_step (hω_step.on_Icc le_rfl) z s)
        (longTermTargetSet L) = 0 := tendsto_nhds_unique htend2 htend
    rw [← (isClosed_longTermTargetSet L).closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero (nonempty_longTermTargetSet hL)).mpr hinf0
  · set z₁ := longTermTraj P hP U sbar 0 1 zero_le_one ω_step (hω_step.on_Icc le_rfl) z 1
    let z₁r : ℕ → EuclideanSpace ℝ (Fin 3) := fun r ↦
      longTermTraj P hP U sbar 0 1 zero_le_one (ωs (φ r)).1 ((ωs (φ r)).2.on_Icc le_rfl) z 1
    have hz₁_lim : Tendsto z₁r atTop (𝓝 z₁) := hunif.tendsto_at ⟨zero_le_one, le_rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hdist_lim : Tendsto (fun r ↦ dist (z₁r r) z₁) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hz₁_lim
    have hrem_lim : Tendsto (fun r ↦ Real.exp lam / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    obtain ⟨r, hr1, hr2⟩ := ((hdist_lim.eventually (Iio_mem_nhds (half_pos hε))).and
      (hrem_lim.eventually (Iio_mem_nhds (half_pos hε)))).exists
    let ωr' : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω} :=
      ⟨fun τ ↦ (ωs (φ r)).1 (τ + 1), isBoxControl_shift zero_le_one (ωs (φ r)).2⟩
    have hsup_le : longTermTrajSup P hP U sbar lam L ωr' z₁ ≤ ε := by
      refine csSup_le ⟨_, ⟨⟨0, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      dsimp only
      have hsh := longTermTraj_shift hP U sbar zero_le_one hu (ωs (φ r)).2 z u ⟨hu, le_rfl⟩
      have hsup_u := (le_csSup (bddAbove_longTermTrajSup hP L hlam (ωs (φ r)) z)
        ⟨⟨1 + u, by linarith⟩, rfl⟩).trans_lt (hωs_lt (φ r))
      dsimp only at hsup_u
      have hpen_r : longTermTargetPenalty L
          (longTermTraj P hP U sbar 0 u hu ωr'.1 (ωr'.2.on_Icc le_rfl) (z₁r r) u) ≤
          Real.exp (lam * (1 + u)) / ((φ r : ℝ) + 1) := by
        rw [← hsh]
        have hpos_e : 0 < Real.exp (-lam * (1 + u)) := Real.exp_pos _
        calc longTermTargetPenalty L _
          _ = Real.exp (lam * (1 + u)) *
              (Real.exp (-lam * (1 + u)) * longTermTargetPenalty L _) := by
              rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (lam * (1 + u)) * (1 / ((φ r : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hsup_u.le (Real.exp_nonneg _)
          _ = Real.exp (lam * (1 + u)) / ((φ r : ℝ) + 1) := by ring
      have hinf_r : Metric.infDist
          (longTermTraj P hP U sbar 0 u hu ωr'.1 (ωr'.2.on_Icc le_rfl) (z₁r r) u)
          (longTermTargetSet L) ≤
          Real.exp (lam * (1 + u)) / ((φ r : ℝ) + 1) :=
        (infDist_le_max_signedDist (longTermTargetSet L) longTermStateDomain _).trans
          (max_le hpen_r (by positivity))
      have hgron := norm_longTermTraj_sub_le P hP U sbar 0 u hu ωr'.1 (ωr'.2.on_Icc le_rfl)
        z₁ (z₁r r) u ⟨hu, le_rfl⟩
      rw [sub_zero] at hgron
      have hinf_tri := Metric.infDist_le_infDist_add_dist
        (x := longTermTraj P hP U sbar 0 u hu ωr'.1 (ωr'.2.on_Icc le_rfl) z₁ u)
        (y := longTermTraj P hP U sbar 0 u hu ωr'.1 (ωr'.2.on_Icc le_rfl) (z₁r r) u)
        (s := longTermTargetSet L)
      have hpen_z1 : longTermTargetPenalty L
          (longTermTraj P hP U sbar 0 u hu ωr'.1 (ωr'.2.on_Icc le_rfl) z₁ u) ≤
          Real.exp (lam * (1 + u)) / ((φ r : ℝ) + 1) +
            Real.exp (longTermFieldLip P U * u) * ‖z₁ - z₁r r‖ := by
        refine (signedDist_le_infDist (longTermTargetSet L) longTermStateDomain _).trans ?_
        rw [dist_eq_norm] at hinf_tri
        linarith
      have hexp_mul1 : Real.exp (-lam * u) * (Real.exp (lam * (1 + u)) / ((φ r : ℝ) + 1)) =
          Real.exp lam / ((φ r : ℝ) + 1) := by
        have heq_e : Real.exp (-lam * u) * Real.exp (lam * (1 + u)) = Real.exp lam := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-lam * u) * (Real.exp (lam * (1 + u)) / ((φ r : ℝ) + 1))
          _ = (Real.exp (-lam * u) * Real.exp (lam * (1 + u))) / ((φ r : ℝ) + 1) := by ring
          _ = Real.exp lam / ((φ r : ℝ) + 1) := by rw [heq_e]
      have hexp_mul2 : Real.exp (-lam * u) * (Real.exp (longTermFieldLip P U * u) * ‖z₁ - z₁r r‖) ≤
          dist (z₁r r) z₁ := by
        have hexp_le : Real.exp (-lam * u) * Real.exp (longTermFieldLip P U * u) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          nlinarith [hlam, hu]
        rw [← mul_assoc, dist_comm, dist_eq_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
      have hprod := mul_le_mul_of_nonneg_left hpen_z1 (Real.exp_nonneg (-lam * u))
      rw [mul_add, hexp_mul1] at hprod
      linarith [hprod, hexp_mul2, hr1, hr2]
    have hv_le := csInf_le (bddBelow_longTermViabValue_range hP (sbar := sbar) L hlam z₁) ⟨ωr', rfl⟩
    dsimp only [longTermTrajSup] at hsup_le
    dsimp only at hv_le
    rw [← longTermViabValue_def] at hv_le
    linarith

private lemma measurable_piecewiseNat {α : Type*} [MeasurableSpace α]
    (ωSeq : ℕ → ℝ → α) (hmeas : ∀ n, Measurable (ωSeq n)) (c₀ : α) :
    Measurable (fun t : ℝ ↦ if t < 0 then c₀ else ωSeq ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))) := by
  intro s hs
  have hpre : (fun t : ℝ ↦ if t < 0 then c₀ else ωSeq ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))) ⁻¹' s =
      (Iio (0 : ℝ) ∩ (fun _ ↦ c₀) ⁻¹' s) ∪
        ⋃ n : ℕ, (Ico (n : ℝ) ((n : ℝ) + 1) ∩ (fun t : ℝ ↦ ωSeq n (t - (n : ℝ))) ⁻¹' s) := by
    ext t
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_Iio, mem_iUnion, mem_Ico]
    by_cases hlt : t < 0
    · simp only [hlt, ↓reduceIte, true_and]
      constructor
      · exact .inl
      · rintro (h | ⟨n, hn, _⟩)
        · exact h
        · exfalso; linarith [Nat.cast_nonneg (α := ℝ) n, hn.1]
    · have ht : 0 ≤ t := not_lt.mp hlt
      simp only [hlt, ↓reduceIte, false_and, false_or]
      constructor
      · intro hmem
        refine ⟨⌊t⌋₊, ⟨Nat.floor_le ht, Nat.lt_floor_add_one t⟩, hmem⟩
      · rintro ⟨n, hn, hmem⟩
        have hfl : ⌊t⌋₊ = n := Nat.floor_eq_iff ht |>.mpr hn
        simpa only [hfl] using hmem
  rw [hpre]
  refine (measurableSet_Iio.inter (measurable_const hs)).union ?_
  refine MeasurableSet.iUnion fun n ↦ measurableSet_Ico.inter ?_
  exact (hmeas n).comp (measurable_id.sub_const (n : ℝ)) hs

/-- **Theorem `HJBV_long(i)` (`main.tex:703–706`)**:
`Viab_{C'} = {y ∈ Ω | ṽ(y) ≤ 0}`. -/
theorem longTermViabilityKernel_eq {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {sbar : ℝ} (hs : 0 ≤ sbar) {U lam : ℝ} (L : LongTermConstraints)
    (hL : L.Valid) (hlam : longTermFieldLip P U < lam) :
    longTermViabilityKernel P hP U sbar L =
      {y ∈ longTermStateDomain | longTermViabValue P hP U sbar lam L y ≤ 0} := by
  ext y
  rw [mem_longTermViabilityKernel_iff]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hy, ω, hω, htraj⟩
    refine ⟨hy, ?_⟩
    have hsup_le : longTermTrajSup P hP U sbar lam L ⟨ω, hω⟩ y ≤ 0 := by
      refine csSup_le ⟨_, ⟨⟨0, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨s, hs0⟩, rfl⟩
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      exact (longTermTargetPenalty_nonpos_iff hL _).mpr (htraj s hs0)
    exact (csInf_le (bddBelow_longTermViabValue_range hP L hlam y) ⟨⟨ω, hω⟩, rfl⟩).trans hsup_le
  · rintro ⟨hy, hv⟩
    refine ⟨hy, ?_⟩
    let GoodState := {z : EuclideanSpace ℝ (Fin 3) //
      z ∈ longTermStateDomain ∧ longTermViabValue P hP U sbar lam L z ≤ 0}
    have hstep : ∀ z : GoodState, ∃ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleLongTermControl P sbar ω},
        (∀ s (hs_mem : s ∈ Icc (0 : ℝ) 1),
          longTermTraj P hP U sbar 0 s hs_mem.1 ω.1 (ω.2.on_Icc le_rfl) z.1 s ∈
            longTermTargetSet L) ∧
        longTermViabValue P hP U sbar lam L
          (longTermTraj P hP U sbar 0 1 zero_le_one ω.1 (ω.2.on_Icc le_rfl) z.1 1) ≤ 0 := by
      rintro ⟨z, hzΩ, hzv⟩
      obtain ⟨ω, hω, h1, h2⟩ := longTerm_one_step_invariance hP hp hs hL hlam hzv
      exact ⟨⟨ω, hω⟩, h1, h2⟩
    choose nextCtrl hnext_mem hnext_val using hstep
    let nextState : GoodState → GoodState := fun z ↦
      ⟨longTermTraj P hP U sbar 0 1 zero_le_one (nextCtrl z).1 ((nextCtrl z).2.on_Icc le_rfl)
          z.1 1,
        longTermTargetSet_subset_domain hL (hnext_mem z 1 ⟨zero_le_one, le_rfl⟩),
        hnext_val z⟩
    let stateSeq : ℕ → GoodState := Nat.rec ⟨y, hy, hv⟩ (fun _ s ↦ nextState s)
    let ωSeq : ℕ → ℝ → ℝ × ℝ := fun n ↦ (nextCtrl (stateSeq n)).1
    let ω_glue : ℝ → ℝ × ℝ := fun t ↦ if t < 0 then (P.pMin, 0) else ωSeq ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))
    have hω_glue : IsAdmissibleLongTermControl P sbar ω_glue := by
      refine ⟨measurable_piecewiseNat ωSeq (fun n ↦ (nextCtrl (stateSeq n)).2.1) (P.pMin, 0),
        fun t ht ↦ ?_⟩
      have hnt : ¬ t < 0 := not_lt.mpr ht
      simp only [ω_glue, hnt, ↓reduceIte]
      exact (nextCtrl (stateSeq ⌊t⌋₊)).2.2 (t - (⌊t⌋₊ : ℝ)) (sub_nonneg.mpr (Nat.floor_le ht))
    have hind : ∀ n : ℕ,
        longTermTraj P hP U sbar 0 (n : ℝ) (Nat.cast_nonneg n) ω_glue
          (hω_glue.on_Icc le_rfl) y (n : ℝ) = (stateSeq n).1 ∧
        ∀ s ∈ Icc (n : ℝ) ((n : ℝ) + 1),
          longTermTraj P hP U sbar 0 ((n : ℝ) + 1) (by positivity) ω_glue
            (hω_glue.on_Icc le_rfl) y s =
            longTermTraj P hP U sbar 0 1 zero_le_one (ωSeq n)
              ((nextCtrl (stateSeq n)).2.on_Icc le_rfl) (stateSeq n).1 (s - (n : ℝ)) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.cast_zero, longTermTraj_initial, zero_add, sub_zero]
        refine ⟨rfl, fun s hs_mem ↦ ?_⟩
        refine longTermTraj_congr_control P hP U sbar 0 1 zero_le_one
          (hω_glue.on_Icc le_rfl) ((nextCtrl (stateSeq 0)).2.on_Icc le_rfl) ?_ y hs_mem
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff, measure_singleton]] with t hne ht
        have ht0 : 0 ≤ t := by simpa using ht.1
        have hfl : ⌊t⌋₊ = 0 :=
          Nat.floor_eq_iff ht0 |>.mpr ⟨by simpa using ht0, by simpa using lt_of_le_of_ne ht.2 hne⟩
        have hnt : ¬ t < 0 := not_lt.mpr ht0
        simp [ω_glue, hnt, hfl, ωSeq]
      | succ n ih =>
        have hprev_end :
            longTermTraj P hP U sbar 0 ((n : ℝ) + 1) (by positivity) ω_glue
              (hω_glue.on_Icc le_rfl) y ((n : ℝ) + 1) = (stateSeq (n + 1)).1 := by
          have h1 := ih.2 ((n : ℝ) + 1) ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩
          rw [add_sub_cancel_left] at h1
          exact h1
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        refine ⟨?_, fun s hs_mem ↦ ?_⟩
        · have heq := longTermTraj_end_congr hP U sbar (Nat.cast_nonneg (n + 1))
            (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hcast (hω_glue.on_Icc le_rfl)
            (hω_glue.on_Icc le_rfl) y
          rw [heq]
          exact hprev_end
        · have hs_mem' : s ∈ Icc ((n : ℝ) + 1) (((n : ℝ) + 1) + 1) := by
            rw [← hcast]; exact hs_mem
          have hT_eq : (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) + 1 := by rw [hcast]
          have hcongr_T := longTermTraj_congr_T hP U sbar
            (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1)
            (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) + 1) hT_eq (hω_glue.on_Icc le_rfl)
            (hω_glue.on_Icc le_rfl) y s
          have hr_mem : s - ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr hs_mem'.1, by linarith [hs_mem'.2]⟩
          have hsh := longTermTraj_shift hP U sbar (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
            zero_le_one hω_glue y (s - ((n : ℝ) + 1)) hr_mem
          have hs_eq : ((n : ℝ) + 1) + (s - ((n : ℝ) + 1)) = s := by ring
          rw [hs_eq, hprev_end] at hsh
          have hcon_seq :
              longTermTraj P hP U sbar 0 1 zero_le_one (fun τ ↦ ω_glue (τ + ((n : ℝ) + 1)))
                ((isBoxControl_shift (by positivity) hω_glue).on_Icc le_rfl)
                (stateSeq (n + 1)).1 (s - ((n : ℝ) + 1)) =
              longTermTraj P hP U sbar 0 1 zero_le_one (ωSeq (n + 1))
                ((nextCtrl (stateSeq (n + 1))).2.on_Icc le_rfl)
                (stateSeq (n + 1)).1 (s - ((n : ℝ) + 1)) := by
            refine longTermTraj_congr_control P hP U sbar 0 1 zero_le_one _ _ ?_ _ hr_mem
            rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
            filter_upwards [show ∀ᵐ τ : ℝ, τ ≠ 1 by simp [ae_iff, measure_singleton]] with τ hne hτ
            have hfl : ⌊τ + ((n : ℝ) + 1)⌋₊ = n + 1 := by
              rw [Nat.floor_eq_iff (by linarith [hτ.1, Nat.cast_nonneg (α := ℝ) n])]
              refine ⟨by push_cast; linarith [hτ.1], ?_⟩
              push_cast; linarith [lt_of_le_of_ne hτ.2 hne]
            have hnt : ¬ τ + ((n : ℝ) + 1) < 0 := by
              linarith [hτ.1, Nat.cast_nonneg (α := ℝ) n]
            simp only [ω_glue, hnt, ↓reduceIte, hfl, ωSeq, hcast]
            ring_nf
          rw [hcongr_T, hsh, hcon_seq, hcast]
    refine ⟨ω_glue, hω_glue, fun s hs0 ↦ ?_⟩
    set n := ⌊s⌋₊
    have hs_mem : s ∈ Icc (n : ℝ) ((n : ℝ) + 1) :=
      ⟨Nat.floor_le hs0, (Nat.lt_floor_add_one s).le⟩
    have hres := longTermTraj_restrict P hP U sbar 0 s ((n : ℝ) + 1) hs0 hs_mem.2 ω_glue
      (hω_glue.on_Icc le_rfl) y ⟨hs0, le_rfl⟩
    have hseg := (hind n).2 s hs_mem
    have hsub_mem : s - (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hs_mem.1, sub_le_iff_le_add'.mpr hs_mem.2⟩
    have hres_seg := longTermTraj_restrict P hP U sbar 0 (s - (n : ℝ)) 1 hsub_mem.1 hsub_mem.2
      (ωSeq n) ((nextCtrl (stateSeq n)).2.on_Icc le_rfl) (stateSeq n).1 ⟨hsub_mem.1, le_rfl⟩
    rw [hres, hseg, ← hres_seg]
    exact hnext_mem (stateSeq n) (s - (n : ℝ)) hsub_mem

end HJBVLongI

end Papers.arxiv_2509_12205

end

