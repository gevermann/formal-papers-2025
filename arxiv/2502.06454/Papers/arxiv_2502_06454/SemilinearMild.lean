module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyid Ali Benabdallah and Messaoud
   Souilah, "Existence and Uniqueness of Local Solutions for a Class of Partial
   Differential-Algebraic Equations", arXiv:2502.06454, https://arxiv.org/abs/2502.06454.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Generator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Semilinear Abstract Cauchy Problem: Local Mild Solutions and Blow-up Alternative

This module formalizes Definition 2.2 and Theorem 2.1 (citing Pazy,
*Semigroups of Linear Operators and Applications to Partial Differential Equations*, Ch. 6,
Theorems 6.1.4 and 6.1.5) of Benabdallah and Souilah (`arXiv:2502.06454`) unconditionally under
standard Lean axioms on an arbitrary real Banach space `X`.

## Main Declarations

* `IsTimeContinuous`: continuity of `t ↦ F t u` on `[0, ∞)` for each fixed `u`.
* `IsLocallyLipUniformOnBounded`: local Lipschitz continuity of `u ↦ F t u`, uniform in `t` on
  bounded intervals `[0, T]`.
* `IsSemilinearMildSolOn`: mild solution on `[0, T]` satisfying the variation-of-constants
  integral equation (Definition 2.2).
* `InHalfOpenNNReal` and `IsSemilinearMildSolIco`: mild solution on `[0, tmax)` for
  `tmax : WithTop ℝ≥0`.
* `semilinearMild_unique_on`: uniqueness of mild solutions on `[0, T]` via weighted sup-norm
  contraction.
* `exists_semilinearMildSolOn_shift`: uniform local existence on `[t₀, t₀ + δ]` via Banach's
  contraction mapping theorem (`ContractingWith.exists_fixedPoint'`).
* `existsUnique_maximal_semilinearMildSol`: existence, uniqueness, maximality, and the finite-time
  blow-up alternative `lim_{t → tmax⁻} ‖u t‖ = +∞` (Theorem 2.1).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2502_06454

/-! ## Regularity Hypotheses on the Nonlinearity -/
/-- A time-dependent map `F : ℝ → X → Y` is continuous in time for `t ≥ 0`
([Benabdallah--Souilah, Section 2]). -/
@[nolint defsWithUnderscore, expose]
def IsTimeContinuous {X Y : Type*} [TopologicalSpace Y] (F : ℝ → X → Y) : Prop :=
  ∀ u : X, ContinuousOn (fun t => F t u) (Ici 0)
@[simp] theorem isTimeContinuous_iff {X Y : Type*} [TopologicalSpace Y] {F : ℝ → X → Y} :
    IsTimeContinuous F ↔ ∀ u : X, ContinuousOn (fun t => F t u) (Ici 0) := Iff.rfl

section Regularity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
/-- A time-dependent map `F : ℝ → X → Y` is locally Lipschitz in its second argument, uniformly in
`t` on bounded intervals `[0, T]` ([Benabdallah--Souilah, Section 2]). -/
@[nolint defsWithUnderscore, expose]
def IsLocallyLipUniformOnBounded (F : ℝ → X → Y) : Prop :=
    ∀ T C : ℝ, 0 ≤ T → 0 ≤ C →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ u v : X, ‖u‖ ≤ C → ‖v‖ ≤ C → ‖F t u - F t v‖ ≤ L * ‖u - v‖
@[simp] theorem isLocallyLipUniformOnBounded_iff {F : ℝ → X → Y} :
    IsLocallyLipUniformOnBounded F ↔ ∀ T C : ℝ, 0 ≤ T → 0 ≤ C → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Icc 0 T, ∀ u v : X, ‖u‖ ≤ C → ‖v‖ ≤ C → ‖F t u - F t v‖ ≤ L * ‖u - v‖ := Iff.rfl
/-- A time-continuous, locally Lipschitz map is uniformly bounded on `[0, T] × closedBall 0 C`. -/
theorem IsTimeContinuous.exists_bound_on_Icc_closedBall {F : ℝ → X → Y}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ u : X, ‖u‖ ≤ C → ‖F t u‖ ≤ K := by
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn ((hF_cont 0).norm.mono Icc_subset_Ici_self)
  obtain ⟨L, hL, hLip⟩ := hF_lip T C hT hC
  refine ⟨L * C + max M₀ 0, by positivity, fun t ht u hu => ?_⟩
  have h1 : ‖F t u - F t 0‖ ≤ L * C := by
    have h0 := hLip t ht u 0 hu (by simpa using hC); rw [sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left hu hL)
  have h2 : ‖F t 0‖ ≤ max M₀ 0 := ((le_abs_self _).trans (hM₀ t ht)).trans (le_max_left _ _)
  linarith [norm_le_insert' (F t u) (F t 0)]
/-- Product-set version of `IsTimeContinuous.exists_bound_on_Icc_closedBall`. -/
theorem IsTimeContinuous.exists_bound_on_Icc_prod_closedBall {F : ℝ → X → Y}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Icc 0 T ×ˢ closedBall (0 : X) C, ‖F p.1 p.2‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := hF_cont.exists_bound_on_Icc_closedBall hF_lip hT hC
  exact ⟨K, hK, fun p hp => hb p.1 hp.1 p.2 (by simpa [dist_zero_right] using hp.2)⟩
/-- A time-continuous, locally Lipschitz map `F` is jointly continuous on `[0, ∞) × X`. -/
theorem IsTimeContinuous.continuousOn_uncurry {F : ℝ → X → Y}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F) :
    ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ univ) := by
  rintro ⟨t₀, u₀⟩ ⟨ht₀ : 0 ≤ t₀, _⟩; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨L, _, hLip⟩ := hF_lip (t₀ + 1) (‖u₀‖ + 1) (by linarith) (by positivity)
  set L' : ℝ := max L 1; have hL' : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ₁, hδ₁, ht_cont⟩ :=
    Metric.continuousWithinAt_iff.mp (hF_cont u₀ t₀ ht₀) (ε / 2) (half_pos hε)
  refine ⟨min 1 (min δ₁ (ε / (2 * L'))), lt_min zero_lt_one (lt_min hδ₁ (by positivity)), ?_⟩
  rintro ⟨t, u⟩ ⟨ht : 0 ≤ t, _⟩ hdist
  have hdt : dist t t₀ < min 1 (min δ₁ (ε / (2 * L'))) := (le_max_left _ _).trans_lt hdist
  have hdu : dist u u₀ < min 1 (min δ₁ (ε / (2 * L'))) := (le_max_right _ _).trans_lt hdist
  have hdt1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using hdt.trans_le (min_le_left _ _)
  have hdu1 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using hdu.trans_le (min_le_left _ _)
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by linarith [norm_le_insert' u u₀]
  have h1 : dist (F t u) (F t u₀) < ε / 2 := by
    rw [dist_eq_norm]; have hdu_eps : ‖u - u₀‖ < ε / (2 * L') := by
      rw [← dist_eq_norm]; exact hdu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖F t u - F t u₀‖
        ≤ L * ‖u - u₀‖ := hLip t ⟨ht, by linarith [(abs_lt.mp hdt1).2]⟩ u u₀ hu_norm (by linarith)
      _ ≤ L' * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < L' * (ε / (2 * L')) := mul_lt_mul_of_pos_left hdu_eps hL'
      _ = ε / 2 := by field_simp [hL'.ne']
  have h2 : dist (F t u₀) (F t₀ u₀) < ε / 2 :=
    ht_cont ht (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  dsimp [Function.uncurry]; exact (dist_triangle _ (F t u₀) _).trans_lt (by linarith)
/-- Composition of `F` with a continuous nonnegative-time curve `u` is continuous. -/
theorem IsTimeContinuous.continuousOn_comp {F : ℝ → X → Y}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {s : Set ℝ} {u : ℝ → X} (hu : ContinuousOn u s) (hs : ∀ t ∈ s, 0 ≤ t) :
    ContinuousOn (fun t => F t (u t)) s :=
  (hF_cont.continuousOn_uncurry hF_lip).comp (continuousOn_id.prodMk hu)
    (fun t ht => ⟨hs t ht, mem_univ _⟩)

end Regularity

/-! ## Half-Open Intervals `[0, tmax)` -/
/-- Membership `t ∈ [0, tmax)` for `t : ℝ` and `tmax : WithTop ℝ≥0`. -/
@[nolint defsWithUnderscore, expose]
def InHalfOpenNNReal (t : ℝ) (tmax : WithTop ℝ≥0) : Prop :=
  ∃ r : ℝ≥0, (r : ℝ) = t ∧ (r : WithTop ℝ≥0) < tmax
theorem inHalfOpenNNReal_iff {t : ℝ} {tmax : WithTop ℝ≥0} :
    InHalfOpenNNReal t tmax ↔ ∃ r : ℝ≥0, (r : ℝ) = t ∧ (r : WithTop ℝ≥0) < tmax := Iff.rfl
@[simp] theorem inHalfOpenNNReal_top {t : ℝ} : InHalfOpenNNReal t ⊤ ↔ 0 ≤ t :=
  ⟨fun ⟨r, hr, _⟩ => hr ▸ r.coe_nonneg, fun ht => ⟨⟨t, ht⟩, rfl, WithTop.coe_lt_top _⟩⟩
theorem inHalfOpenNNReal_coe {t : ℝ} {Tmax : ℝ≥0} :
    InHalfOpenNNReal t (Tmax : WithTop ℝ≥0) ↔ t ∈ Ico (0 : ℝ) Tmax :=
  ⟨fun ⟨r, hr, hlt⟩ => hr ▸ ⟨r.coe_nonneg, NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hlt)⟩,
    fun ⟨ht0, htT⟩ => ⟨⟨t, ht0⟩, rfl, WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp htT)⟩⟩
@[simp] theorem inHalfOpenNNReal_zero {tmax : WithTop ℝ≥0} : InHalfOpenNNReal 0 tmax ↔ 0 < tmax :=
  ⟨fun ⟨r, hr, hlt⟩ => by simpa [NNReal.coe_eq_zero.mp hr] using hlt, fun h => ⟨0, rfl, h⟩⟩
theorem InHalfOpenNNReal.nonneg {t : ℝ} {tmax : WithTop ℝ≥0} (h : InHalfOpenNNReal t tmax) :
    0 ≤ t := by rcases h with ⟨r, rfl, _⟩; exact r.coe_nonneg
theorem InHalfOpenNNReal.mono {t : ℝ} {tmax₁ tmax₂ : WithTop ℝ≥0}
    (h : InHalfOpenNNReal t tmax₁) (hle : tmax₁ ≤ tmax₂) : InHalfOpenNNReal t tmax₂ := by
  rcases h with ⟨r, hr, hlt⟩; exact ⟨r, hr, lt_of_lt_of_le hlt hle⟩

private theorem norm_add_sub_add_le {X : Type*} [NormedAddCommGroup X] (a b c d : X) :
    ‖(a + b) - (c + d)‖ ≤ ‖a - c‖ + (‖b‖ + ‖d‖) := by
  rw [show (a + b) - (c + d) = (a - c) + (b - d) by abel]
  linarith [norm_add_le (a - c) (b - d), norm_sub_le b d]

section Semigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Private Semigroup & Bochner-Integral Helpers -/
private theorem mul_lt_half_of_le_div {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hle : a ≤ b / (2 * (c + 1))) : a * c < b / 2 := by
  have h1 := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ c + 1)
  field_simp [(by positivity : c + 1 ≠ 0)] at h1
  linarith [mul_lt_mul_of_pos_left (lt_add_one c) ha]
private theorem existsGrowthBound_Icc [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M_T : ℝ, 1 ≤ M_T ∧ ∀ r ∈ Icc 0 T, ‖S.realOperator r‖ ≤ M_T := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  exact ⟨M * Real.exp (max ω 0 * T), hb.one_le.trans (le_mul_of_one_le_right
    (zero_le_one.trans hb.one_le) (Real.one_le_exp (mul_nonneg (le_max_right _ _) hT))),
    fun r hr => hb.norm_le_mul_exp_max_zero_mul_of_le hr.1 hr.2⟩
private theorem intervalIntegrable_semigroup_comp [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {F : ℝ → X → X}
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {a b u' v' : ℝ} (ha : 0 ≤ a) {u : ℝ → X} (hu : ContinuousOn u (Icc a b))
    (hau' : a ≤ u') (hu'v' : u' ≤ v') (hv'b : v' ≤ b) (t : ℝ) :
    IntervalIntegrable (fun s => S.realOperator (t - s) (F s (u s))) volume u' v' := by
  have hc : ContinuousOn (fun s => S.realOperator (t - s) (F s (u s))) (Icc a b) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (hF_cont.continuousOn_comp hF_lip hu (fun _ hs => ha.trans hs.1))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu'v']
  exact (hc.mono (Icc_subset_Icc hau' hv'b)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
private theorem norm_duhamel_sub_le
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {g : ℝ → X}
    {M K u v t : ℝ} (hM : 0 ≤ M) (huv : u ≤ v)
    (hS : ∀ s ∈ Ioc u v, ‖S.realOperator (t - s)‖ ≤ M) (hg : ∀ s ∈ Ioc u v, ‖g s‖ ≤ K) :
    ‖∫ s in u..v, S.realOperator (t - s) (g s)‖ ≤ (v - u) * (M * K) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * K) fun s hs => ?_).trans ?_
  · rw [uIoc_of_le huv] at hs; exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hS s hs) (hg s hs) (norm_nonneg _) hM)
  · rw [abs_of_nonneg (sub_nonneg.mpr huv), mul_comm]
private theorem duhamel_shift_split [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {g : ℝ → X} {a b m r : ℝ} (hg : ContinuousOn g (Icc a b))
    (ham : a ≤ m) (hmr : m ≤ r) (hrb : r ≤ b) :
    (∫ s in a..r, S.realOperator (r - s) (g s)) =
      S.realOperator (r - m) (∫ s in a..m, S.realOperator (m - s) (g s)) +
        ∫ s in m..r, S.realOperator (r - s) (g s) := by
  have hint : ∀ {t u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun s => S.realOperator (t - s) (g s)) volume u v := by
    intro t u v hau huv hvb; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hg).mono (Icc_subset_Icc hau hvb)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint le_rfl ham (hmr.trans hrb)) (hint ham hmr hrb)]
  congr 1; rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hint le_rfl ham (hmr.trans hrb))]
  refine intervalIntegral.integral_congr fun s hs => ?_; rw [uIcc_of_le ham] at hs
  rw [← S.realOperator_add_apply (r - m) (m - s) (sub_nonneg.mpr hmr) (sub_nonneg.mpr hs.2)]
  ring_nf

/-! ## Mild Solutions on `[0, T]` and `[0, tmax)` (Definition 2.2) -/
/-- A function `u : ℝ → X` is a mild solution on `[0, T]` to the semilinear Cauchy problem
`u'(t) = A u(t) + F(t, u(t))`, `u(0) = u₀` ([Benabdallah--Souilah, Definition 2.2]). -/
@[nolint defsWithUnderscore, expose]
def IsSemilinearMildSolOn (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (F : ℝ → X → X) (u₀ : X) (T : ℝ) (u : ℝ → X) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F s (u s))
/-- A function `u : ℝ → X` is a mild solution on `[0, tmax)` to the semilinear Cauchy problem
([Benabdallah--Souilah, Theorem 2.1]). -/
@[nolint defsWithUnderscore, expose]
def IsSemilinearMildSolIco (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (F : ℝ → X → X) (u₀ : X) (tmax : WithTop ℝ≥0) (u : ℝ → X) : Prop :=
  ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < tmax → IsSemilinearMildSolOn S F u₀ T u

section Projections

variable {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
  {F : ℝ → X → X} {u₀ : X} {T T' : ℝ} {u v : ℝ → X} {tmax tmax₁ tmax₂ : WithTop ℝ≥0}
@[simp] theorem isSemilinearMildSolOn_iff : IsSemilinearMildSolOn S F u₀ T u ↔
    ContinuousOn u (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F s (u s)) := Iff.rfl
theorem IsSemilinearMildSolOn.continuousOn (hu : IsSemilinearMildSolOn S F u₀ T u) :
    ContinuousOn u (Icc 0 T) := hu.1
theorem IsSemilinearMildSolOn.eq_mild (hu : IsSemilinearMildSolOn S F u₀ T u) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F s (u s)) := hu.2 t ht
/-- A mild solution on `[0, T]` (`0 ≤ T`) takes the initial value `u₀` at `t = 0`. -/
theorem IsSemilinearMildSolOn.apply_zero (hu : IsSemilinearMildSolOn S F u₀ T u) (hT : 0 ≤ T) :
    u 0 = u₀ := by simpa [S.realOperator_zero_apply] using hu.2 0 (left_mem_Icc.mpr hT)
/-- Restriction of a mild solution on `[0, T]` to any subinterval `[0, T']` with `T' ≤ T`. -/
theorem IsSemilinearMildSolOn.mono (hu : IsSemilinearMildSolOn S F u₀ T u) (hT' : T' ≤ T) :
    IsSemilinearMildSolOn S F u₀ T' u :=
  ⟨hu.1.mono (Icc_subset_Icc_right hT'), fun t ht => hu.2 t (Icc_subset_Icc_right hT' ht)⟩
/-- Agreement on `[0, T]` preserves `IsSemilinearMildSolOn`. -/
theorem IsSemilinearMildSolOn.congr (hu : IsSemilinearMildSolOn S F u₀ T u)
    (huv : EqOn u v (Icc 0 T)) : IsSemilinearMildSolOn S F u₀ T v := by
  refine ⟨hu.1.congr huv.symm, fun t ht => ?_⟩; rw [← huv ht, hu.2 t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs; rw [huv ⟨hs.1, hs.2.trans ht.2⟩]
/-- Semigroup cocycle identity for a mild solution: for `0 ≤ t₁ ≤ t₂ ≤ T`,
`u(t₂) = S(t₂ - t₁) u(t₁) + ∫_{t₁}^{t₂} S(t₂ - s) F(s, u(s)) ds`. -/
theorem IsSemilinearMildSolOn.cocycle [CompleteSpace X]
    (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    (hu : IsSemilinearMildSolOn S F u₀ T u) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    u t₂ = S.realOperator (t₂ - t₁) (u t₁) +
      ∫ s in t₁..t₂, S.realOperator (t₂ - s) (F s (u s)) := by
  have hg := hF_cont.continuousOn_comp hF_lip hu.1 (fun _ hs => hs.1)
  rw [hu.2 t₂ ⟨ht₁.trans ht₁₂, ht₂⟩, duhamel_shift_split S hg ht₁ ht₁₂ ht₂,
    hu.2 t₁ ⟨ht₁, ht₁₂.trans ht₂⟩, map_add,
    ← S.realOperator_add_apply (t₂ - t₁) t₁ (sub_nonneg.mpr ht₁₂) ht₁, sub_add_cancel, add_assoc]
@[simp] theorem isSemilinearMildSolIco_iff : IsSemilinearMildSolIco S F u₀ tmax u ↔
    ∀ T : ℝ≥0, (T : WithTop ℝ≥0) < tmax → IsSemilinearMildSolOn S F u₀ T u := Iff.rfl
theorem IsSemilinearMildSolIco.isSemilinearMildSolOn (hu : IsSemilinearMildSolIco S F u₀ tmax u)
    {T : ℝ≥0} (hT : (T : WithTop ℝ≥0) < tmax) : IsSemilinearMildSolOn S F u₀ T u := hu T hT
theorem IsSemilinearMildSolIco.mono (hu : IsSemilinearMildSolIco S F u₀ tmax₂ u)
    (hle : tmax₁ ≤ tmax₂) : IsSemilinearMildSolIco S F u₀ tmax₁ u :=
  fun T hT => hu T (lt_of_lt_of_le hT hle)
theorem IsSemilinearMildSolIco.apply_zero (hu : IsSemilinearMildSolIco S F u₀ tmax u)
    (htmax : 0 < tmax) : u 0 = u₀ := (hu 0 htmax).apply_zero le_rfl
theorem IsSemilinearMildSolIco.eq_mild (hu : IsSemilinearMildSolIco S F u₀ tmax u) {t : ℝ}
    (ht : InHalfOpenNNReal t tmax) :
    u t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F s (u s)) := by
  rcases ht with ⟨r, rfl, hlt⟩; exact (hu r hlt).eq_mild ⟨r.coe_nonneg, le_rfl⟩
theorem IsSemilinearMildSolIco.continuousOn_Ico {Tmax : ℝ≥0}
    (hu : IsSemilinearMildSolIco S F u₀ (Tmax : WithTop ℝ≥0) u) : ContinuousOn u (Ico 0 Tmax) := by
  intro t ⟨ht0, htT⟩
  obtain ⟨T, htT', hTTmax⟩ := exists_between (NNReal.coe_lt_coe.mp htT : (⟨t, ht0⟩ : ℝ≥0) < Tmax)
  have hcont := (hu T (WithTop.coe_lt_coe.mpr hTTmax)).1.mono Ico_subset_Icc_self
  exact (hcont t ⟨ht0, NNReal.coe_lt_coe.mpr htT'⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (inter_mem_nhdsWithin (Ico (0 : ℝ) Tmax) (Iio_mem_nhds (NNReal.coe_lt_coe.mpr htT')))
    fun s hs => ⟨hs.1.1, hs.2⟩)

end Projections

/-! ## Uniqueness on Bounded Intervals (Exponential-Weight Sup-Norm Contraction) -/
/-- Two mild solutions on `[0, T]` with the same initial datum coincide on `[0, T]`. -/
theorem semilinearMild_unique_on [CompleteSpace X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {F : ℝ → X → X} (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {u₀ : X} {T : ℝ} {u₁ u₂ : ℝ → X}
    (hu₁ : IsSemilinearMildSolOn S F u₀ T u₁) (hu₂ : IsSemilinearMildSolOn S F u₀ T u₂) :
    EqOn u₁ u₂ (Icc 0 T) := by
  intro t ht; have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₁.1.norm
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₂.1.norm
  set C : ℝ := max (max B₁ B₂) 0; have hu₁_b : ∀ s ∈ Icc 0 T, ‖u₁ s‖ ≤ C := fun s hs =>
    ((le_abs_self _).trans (hB₁ s hs)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hu₂_b : ∀ s ∈ Icc 0 T, ‖u₂ s‖ ≤ C := fun s hs =>
    ((le_abs_self _).trans (hB₂ s hs)).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨L, _, hLip⟩ := hF_lip T C hT (le_max_right _ _); obtain ⟨M_T, hM_T, hS_b⟩ :=
    existsGrowthBound_Icc S hT
  set α : ℝ := 2 * M_T * L + 1; have hα : 0 < α := by positivity
  let φ : ℝ → ℝ := fun s => Real.exp (-α * s) * ‖u₁ s - u₂ s‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).continuousOn.mul (hu₁.1.sub hu₂.1).norm
  obtain ⟨t_star, ht_star, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hφ_cont
  set D : ℝ := φ t_star
  have hdiff_b : ∀ s ∈ Icc 0 T, ‖u₁ s - u₂ s‖ ≤ D * Real.exp (α * s) := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_right (hmax hs) (Real.exp_nonneg (α * s)); dsimp [φ] at h1
    rwa [mul_comm, ← mul_assoc, ← Real.exp_add, show α * s + -α * s = 0 by ring,
      Real.exp_zero, one_mul] at h1
  have hint_norm : ‖u₁ t_star - u₂ t_star‖ ≤
      ∫ s in (0 : ℝ)..t_star, (M_T * L * D) * Real.exp (α * s) := by
    rw [hu₁.2 t_star ht_star, hu₂.2 t_star ht_star, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_semigroup_comp S hF_cont hF_lip le_rfl hu₁.1
          le_rfl ht_star.1 ht_star.2 _)
        (intervalIntegrable_semigroup_comp S hF_cont hF_lip le_rfl hu₂.1
          le_rfl ht_star.1 ht_star.2 _)]
    refine intervalIntegral.norm_integral_le_of_norm_le ht_star.1 (Filter.Eventually.of_forall
      fun s hs => ?_) (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        _).intervalIntegrable _ _)
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht_star.2⟩; rw [← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
      (hS_b _ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht_star.2]⟩)
      ((hLip s hs_mem _ _ (hu₁_b s hs_mem) (hu₂_b s hs_mem)).trans
        (mul_le_mul_of_nonneg_left (hdiff_b s hs_mem) (by positivity)))
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hint_eval : (∫ s in (0 : ℝ)..t_star, (M_T * L * D) * Real.exp (α * s)) =
      (M_T * L * D) * ((Real.exp (α * t_star) - 1) / α) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hα.ne',
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
  have hD_nn : 0 ≤ D := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hD_le : D ≤ (1 / 2) * D := by
    have h1 : ‖u₁ t_star - u₂ t_star‖ ≤ (M_T * L * D) * (Real.exp (α * t_star) / α) :=
      hint_norm.trans (by rw [hint_eval]; gcongr; linarith)
    have h2 : D ≤ (M_T * L / α) * D := by
      have hexp : Real.exp (-α * t_star) * Real.exp (α * t_star) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc D = Real.exp (-α * t_star) * ‖u₁ t_star - u₂ t_star‖ := rfl
        _ ≤ Real.exp (-α * t_star) * ((M_T * L * D) * (Real.exp (α * t_star) / α)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = (Real.exp (-α * t_star) * Real.exp (α * t_star)) * (M_T * L / α) * D := by ring
        _ = (M_T * L / α) * D := by rw [hexp, one_mul]
    exact h2.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ hα zero_lt_two).mpr (by dsimp [α]; linarith)) hD_nn)
  have hφt : Real.exp (-α * t) * ‖u₁ t - u₂ t‖ ≤ 0 := (by linarith : D = 0) ▸ hmax ht
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hφt (Real.exp_pos _)) (norm_nonneg _)))

/-! ## Local Existence via Banach Contraction (`exists_semilinearMildSolOn_shift`) -/
/-- Shifted mild solution on `[t₀, t₀ + δ]` starting from `v₀` at time `t₀`. -/
@[nolint defsWithUnderscore]
def IsSemilinearMildSolOnShift (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (F : ℝ → X → X) (t₀ δ : ℝ) (v₀ : X) (w : ℝ → X) : Prop :=
  ContinuousOn w (Icc t₀ (t₀ + δ)) ∧
    ∀ t ∈ Icc t₀ (t₀ + δ),
      w t = S.realOperator (t - t₀) v₀ + ∫ s in t₀..t, S.realOperator (t - s) (F s (w s))
/-- Continuity of the Duhamel convolution `t ↦ ∫_{t₀}^t S(t - s) g(s) ds` on `[t₀, b]`. -/
private theorem continuousOn_duhamel_integral [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {t₀ b : ℝ} (ht₀b : t₀ ≤ b)
    {g : ℝ → X} (hg : ContinuousOn g (Icc t₀ b)) :
    ContinuousOn (fun t => ∫ s in t₀..t, S.realOperator (t - s) (g s)) (Icc t₀ b) := by
  obtain ⟨M_b, hM_b, hS_b⟩ := existsGrowthBound_Icc S (sub_nonneg.mpr ht₀b)
  obtain ⟨B_g, hB_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.norm
  set K_g : ℝ := max B_g 0; have hg_b : ∀ s ∈ Icc t₀ b, ‖g s‖ ≤ K_g := fun s hs =>
    ((le_abs_self _).trans (hB_g s hs)).trans (le_max_left _ _)
  have hint_sub : ∀ {t u v : ℝ}, t₀ ≤ u → u ≤ v → v ≤ t → t ≤ b →
      ‖∫ s in u..v, S.realOperator (t - s) (g s)‖ ≤ (v - u) * (M_b * K_g) :=
    fun ht₀u huv hvt htb => norm_duhamel_sub_le S (by positivity) huv
      (fun s hs => hS_b _ ⟨sub_nonneg.mpr (hs.2.trans hvt), by linarith [hs.1]⟩)
      (fun s hs => hg_b s ⟨ht₀u.trans hs.1.le, (hs.2.trans hvt).trans htb⟩)
  intro t₁ ht₁; rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases ht₁.1.eq_or_lt with rfl | ht₀_lt
  · refine ⟨ε / (M_b * K_g + 1), by positivity, fun t ht hdist => ?_⟩
    rw [intervalIntegral.integral_same, dist_zero_right]
    have hdt : t - t₀ < ε / (M_b * K_g + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hdist
    have h1 := mul_lt_mul'' hdt (by linarith : M_b * K_g < M_b * K_g + 1)
      (sub_nonneg.mpr ht.1) (by positivity)
    rw [div_mul_cancel₀ ε (by positivity)] at h1
    exact (hint_sub le_rfl ht.1 le_rfl ht.2).trans_lt h1
  · set η : ℝ := min ((t₁ - t₀) / 2) (ε / (6 * (M_b * K_g + 1)))
    have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr ht₀_lt)) (by positivity)
    have ht₀_t₁η : t₀ ≤ t₁ - η := by
      have := min_le_left ((t₁ - t₀) / 2) (ε / (6 * (M_b * K_g + 1))); linarith
    set t_mid : ℝ := t₁ - η; set z_η : X := ∫ s in t₀..t_mid, S.realOperator (t_mid - s) (g s)
    obtain ⟨δ₁, hδ₁, hz_cont⟩ := Metric.continuousAt_iff.mp
      ((S.continuous_realOperator_apply z_η).tendsto η) (ε / 2) (half_pos hε)
    refine ⟨min η δ₁, lt_min hη_pos hδ₁, fun t ht hdist => ?_⟩
    have hdt_η : |t - t₁| < η := by simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
    have hdt_δ₁ : |t - t₁| < δ₁ := by simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
    have ht_mid_le : t_mid ≤ t := by linarith [(abs_lt.mp hdt_η).1]
    rw [dist_eq_norm, duhamel_shift_split S hg ht₀_t₁η ht_mid_le ht.2,
      duhamel_shift_split S hg ht₀_t₁η (by linarith) ht₁.2, show t₁ - t_mid = η by ring]
    have hz_term : ‖S.realOperator (t - t_mid) z_η - S.realOperator η z_η‖ < ε / 2 := by
      rw [← dist_eq_norm]
      refine hz_cont ?_
      rw [Real.dist_eq]
      have hsub : t - t_mid - η = t - t₁ := by dsimp [t_mid]; ring
      rwa [hsub]
    have htail_t : ‖∫ s in t_mid..t, S.realOperator (t - s) (g s)‖ ≤ 2 * η * (M_b * K_g) :=
      (hint_sub ht₀_t₁η ht_mid_le le_rfl ht.2).trans
        (mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hdt_η).2]) (by positivity))
    have htail_t₁ : ‖∫ s in t_mid..t₁, S.realOperator (t₁ - s) (g s)‖ ≤ η * (M_b * K_g) :=
      (hint_sub ht₀_t₁η (by linarith) le_rfl ht₁.2).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have htails : 3 * η * (M_b * K_g) < ε / 2 := by
      have hη_le : 3 * η ≤ ε / (2 * (M_b * K_g + 1)) := by
        have hmin := min_le_right ((t₁ - t₀) / 2) (ε / (6 * (M_b * K_g + 1)))
        have h1 : η * (6 * (M_b * K_g + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hmin
        rw [le_div_iff₀ (by positivity)]; linarith
      exact mul_lt_half_of_le_div (b := ε) (by positivity : 0 < 3 * η)
        (by positivity : 0 ≤ M_b * K_g) hη_le
    linarith [norm_add_sub_add_le (S.realOperator (t - t_mid) z_η)
      (∫ s in t_mid..t, S.realOperator (t - s) (g s))
      (S.realOperator η z_η) (∫ s in t_mid..t₁, S.realOperator (t₁ - s) (g s))]
/-- Uniform local existence on `[t₀, t₀ + δ]` via Banach's contraction mapping theorem
(`ContractingWith.exists_fixedPoint'`) on `Metric.closedBall (ContinuousMap.const _ v₀) R`
in `C(Icc t₀ (t₀ + δ), X)`. -/
theorem exists_semilinearMildSolOn_shift [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {F : ℝ → X → X} (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {t₀ T_bound C_bound R : ℝ} (ht₀ : 0 ≤ t₀) (ht₀_bound : t₀ + 1 ≤ T_bound)
    (hR : 0 < R) (v₀ : X) (hv₀ : ‖v₀‖ + R ≤ C_bound) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ w : ℝ → X, IsSemilinearMildSolOnShift S F t₀ δ v₀ w := by
  have hT_b : 0 ≤ T_bound := by linarith
  have hC_b : 0 ≤ C_bound := by linarith [norm_nonneg v₀]
  obtain ⟨M_T, hM_T, hS_T⟩ := existsGrowthBound_Icc S hT_b
  obtain ⟨K, _, hF_b⟩ := hF_cont.exists_bound_on_Icc_closedBall hF_lip hT_b hC_b
  obtain ⟨L, hL, hLip⟩ := hF_lip T_bound C_bound hT_b hC_b; obtain ⟨δ₀, hδ₀, hS_near⟩ :=
    Metric.continuousAt_iff.mp (S.realOperator_continuousAt_zero v₀) (R / 2) (half_pos hR)
  set δ : ℝ := min 1 (min (δ₀ / 2) (min (R / (2 * (M_T * K + 1))) (1 / (2 * (M_T * L + 1)))))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min (half_pos hδ₀) (lt_min (by positivity) (by positivity)))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_lt_δ₀ : δ < δ₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have hδ_le_K : δ ≤ R / (2 * (M_T * K + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_L : δ ≤ 1 / (2 * (M_T * L + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let I := Icc t₀ (t₀ + δ); have hI_ne : Nonempty I := ⟨⟨t₀, left_mem_Icc.mpr (by linarith)⟩⟩
  let ext : C(I, X) → ℝ → X := fun f t => if ht : t ∈ I then f ⟨t, ht⟩ else v₀
  have hext_eq : ∀ (f : C(I, X)) {t : ℝ} (ht : t ∈ I), ext f t = f ⟨t, ht⟩ :=
    fun f t ht => by simp [ext, ht]
  have hext_cont : ∀ f : C(I, X), ContinuousOn (ext f) I := fun f =>
    continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun x => (hext_eq f x.2).symm)
  have hext_ball : ∀ {f : C(I, X)},
      f ∈ closedBall (ContinuousMap.const I v₀) R → ∀ t ∈ I, ‖ext f t‖ ≤ C_bound := by
    intro f hf t ht; have hfd : ‖f ⟨t, ht⟩ - v₀‖ ≤ R := by
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist ⟨t, ht⟩).trans (mem_closedBall.mp hf)
    rw [hext_eq f ht]; linarith [norm_le_insert' (f ⟨t, ht⟩) v₀]
  let Φ : C(I, X) → C(I, X) := fun f =>
    ⟨fun x => S.realOperator (x.1 - t₀) v₀ +
        ∫ s in t₀..x.1, S.realOperator (x.1 - s) (F s (ext f s)),
      (((S.continuous_realOperator_apply v₀).continuousOn.comp
        (continuous_id.sub continuous_const).continuousOn (fun _ _ => mem_univ _)).add
        (continuousOn_duhamel_integral S (by linarith : t₀ ≤ t₀ + δ) (hF_cont.continuousOn_comp
          hF_lip (hext_cont f) (fun _ hs => ht₀.trans hs.1)))).domRestrict⟩
  have hmaps : MapsTo Φ (closedBall (ContinuousMap.const I v₀) R)
      (closedBall (ContinuousMap.const I v₀) R) := by
    intro f hf; rw [mem_closedBall, ContinuousMap.dist_le hR.le]; rintro ⟨t, ht⟩
    have ht_icc : t ∈ Icc t₀ (t₀ + δ) := ht; rw [ContinuousMap.const_apply, dist_eq_norm]
    change ‖(S.realOperator (t - t₀) v₀ +
        ∫ s in t₀..t, S.realOperator (t - s) (F s (ext f s))) - v₀‖ ≤ R
    have horb_b : ‖S.realOperator (t - t₀) v₀ - v₀‖ ≤ R / 2 := by
      have hd0 : dist (t - t₀) 0 < δ₀ := by
        rw [Real.dist_0_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_icc.1)]
        exact (sub_le_iff_le_add'.mpr ht_icc.2).trans_lt hδ_lt_δ₀
      simpa [S.realOperator_zero_apply, dist_eq_norm] using (hS_near hd0).le
    have hint_b : ‖∫ s in t₀..t, S.realOperator (t - s) (F s (ext f s))‖ ≤ R / 2 := by
      refine (norm_duhamel_sub_le S (by positivity) ht_icc.1
        (fun s hs => hS_T _ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht_icc.2]⟩)
        (fun s hs => hF_b s ⟨ht₀.trans hs.1.le, by linarith [hs.2, ht_icc.2]⟩ _
          (hext_ball hf s ⟨hs.1.le, hs.2.trans ht_icc.2⟩))).trans ?_
      have h1 := mul_lt_half_of_le_div hδ_pos (by positivity : 0 ≤ M_T * K) hδ_le_K
      have h2 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ht_icc.2)
        (by positivity : 0 ≤ M_T * K)
      linarith
    calc ‖(S.realOperator (t - t₀) v₀ +
          ∫ s in t₀..t, S.realOperator (t - s) (F s (ext f s))) - v₀‖
        = ‖(S.realOperator (t - t₀) v₀ +
            ∫ s in t₀..t, S.realOperator (t - s) (F s (ext f s))) - (v₀ + 0)‖ := by rw [add_zero]
      _ ≤ ‖S.realOperator (t - t₀) v₀ - v₀‖ +
            (‖∫ s in t₀..t, S.realOperator (t - s) (F s (ext f s))‖ + ‖(0 : X)‖) :=
          norm_add_sub_add_le _ _ _ _
      _ ≤ R := by rw [norm_zero]; linarith
  have hcontract : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict Φ (closedBall (ContinuousMap.const I v₀) R)
        (closedBall (ContinuousMap.const I v₀) R)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ => ?_⟩
    rw [Subtype.dist_eq,
      ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg (1 / 2 : ℝ≥0)) dist_nonneg)]
    rintro ⟨t, ht⟩; have ht_icc : t ∈ Icc t₀ (t₀ + δ) := ht
    rw [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    change ‖(S.realOperator (t - t₀) v₀ +
        ∫ s in t₀..t, S.realOperator (t - s) (F s (ext f₁.1 s))) -
      (S.realOperator (t - t₀) v₀ +
        ∫ s in t₀..t, S.realOperator (t - s) (F s (ext f₂.1 s)))‖ ≤ 1 / 2 * dist f₁ f₂
    rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_semigroup_comp S hF_cont hF_lip ht₀ (hext_cont f₁)
          le_rfl ht_icc.1 ht_icc.2 _)
        (intervalIntegrable_semigroup_comp S hF_cont hF_lip ht₀ (hext_cont f₂)
          le_rfl ht_icc.1 ht_icc.2 _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_T * (L * dist f₁ f₂))
      fun s hs => ?_).trans ?_
    · rw [uIoc_of_le ht_icc.1] at hs
      have hs_I : s ∈ I := ⟨hs.1.le, hs.2.trans ht_icc.2⟩
      have hs_T : s ∈ Icc 0 T_bound := ⟨ht₀.trans hs_I.1, by linarith [hs_I.2]⟩
      have hdist_s : ‖ext f₁ s - ext f₂ s‖ ≤ dist f₁ f₂ := by
        rw [hext_eq f₁ hs_I, hext_eq f₂ hs_I, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (⟨s, hs_I⟩ : I)
      rw [← map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (hS_T _ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht_icc.2]⟩)
        ((hLip s hs_T _ _ (hext_ball f₁.2 s hs_I) (hext_ball f₂.2 s hs_I)).trans
          (mul_le_mul_of_nonneg_left hdist_s hL)) (norm_nonneg _) (by positivity))
    · rw [abs_of_nonneg (sub_nonneg.mpr ht_icc.1), mul_comm]
      have h1 := mul_lt_half_of_le_div hδ_pos (by positivity : 0 ≤ M_T * L) hδ_le_L
      have h2 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ht_icc.2)
        (by positivity : 0 ≤ M_T * L)
      calc (t - t₀) * (M_T * (L * dist f₁ f₂)) = ((t - t₀) * (M_T * L)) * dist f₁ f₂ := by ring
        _ ≤ (1 / 2) * dist f₁ f₂ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  obtain ⟨f_star, _, hfix, _, _⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
      (Metric.mem_closedBall_self hR.le) (edist_ne_top _ _)
  refine ⟨δ, hδ_pos, hδ_le_one, ext f_star, hext_cont f_star, fun t ht => ?_⟩
  rw [hext_eq f_star ht, congrArg (fun g : C(I, X) => g ⟨t, ht⟩) hfix.symm]; rfl

section Complete

variable [CompleteSpace X]
/-- Concatenation of a mild solution on `[0, t₁]` with a shifted mild solution on `[t₁, t₁ + δ]`. -/
private theorem IsSemilinearMildSolOn.concat
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {F : ℝ → X → X} (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {u₀ : X} {t₁ δ : ℝ} {u w : ℝ → X}
    (hu : IsSemilinearMildSolOn S F u₀ t₁ u) (hw : IsSemilinearMildSolOnShift S F t₁ δ (u t₁) w)
    (ht₁ : 0 ≤ t₁) (hδ : 0 ≤ δ) :
    IsSemilinearMildSolOn S F u₀ (t₁ + δ) (fun t => if t ≤ t₁ then u t else w t) := by
  let v : ℝ → X := fun t => if t ≤ t₁ then u t else w t; have hwt₁ : w t₁ = u t₁ := by
    simpa [S.realOperator_zero_apply] using hw.2 t₁ (left_mem_Icc.mpr (by linarith))
  have hv_cont : ContinuousOn v (Icc 0 (t₁ + δ)) := by
    rw [← Icc_union_Icc_eq_Icc ht₁ (by linarith : t₁ ≤ t₁ + δ)]
    exact (hu.1.congr fun t ht => by simp [v, ht.2]).union_of_isClosed
      (hw.1.congr fun t ht => ht.1.eq_or_lt.elim (fun h => by simp [v, ← h, hwt₁])
        (fun h => by simp [v, not_le.mpr h])) isClosed_Icc isClosed_Icc
  refine ⟨hv_cont, fun t ht => ?_⟩
  change v t = S.realOperator t u₀ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F s (v s))
  rcases le_or_gt t t₁ with hle | hgt
  · rw [(by simp [v, hle] : v t = u t), hu.2 t ⟨ht.1, hle⟩]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs; simp [v, hs.2.trans hle]
  · have hg := hF_cont.continuousOn_comp hF_lip hv_cont (fun _ hs => hs.1)
    have hpart₁ : (∫ s in (0 : ℝ)..t₁, S.realOperator (t₁ - s) (F s (v s))) =
        ∫ s in (0 : ℝ)..t₁, S.realOperator (t₁ - s) (F s (u s)) :=
      intervalIntegral.integral_congr fun s hs => by rw [uIcc_of_le ht₁] at hs; simp [v, hs.2]
    have hpart₂ : (∫ s in t₁..t, S.realOperator (t - s) (F s (v s))) =
        ∫ s in t₁..t, S.realOperator (t - s) (F s (w s)) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hgt.le] at hs; rcases hs.1.eq_or_lt with rfl | hslt
        · simp [v, hwt₁]
        · simp [v, not_le.mpr hslt]
    have hcocycle : S.realOperator t u₀ +
        S.realOperator (t - t₁) (∫ s in (0 : ℝ)..t₁, S.realOperator (t₁ - s) (F s (u s))) =
        S.realOperator (t - t₁) (u t₁) := by
      rw [hu.2 t₁ ⟨ht₁, le_rfl⟩, map_add,
        ← S.realOperator_add_apply (t - t₁) t₁ (sub_nonneg.mpr hgt.le) ht₁, sub_add_cancel]
    rw [(by simp [v, not_le.mpr hgt] : v t = w t), hw.2 t ⟨hgt.le, ht.2⟩,
      duhamel_shift_split S hg ht₁ hgt.le ht.2, hpart₁, hpart₂, ← add_assoc, hcocycle]

/-! ## Maximal Existence Time and Blow-up Alternative (Theorem 2.1) -/
/-- If a mild solution on `[0, Tmax)` (`0 < Tmax`) is uniformly bounded on `[0, Tmax)`, it admits
a continuous extension to `[0, Tmax + δ]` for some `δ > 0`. -/
private theorem exists_extension_of_bounded_Ico
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {F : ℝ → X → X} (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    {u₀ : X} {Tmax : ℝ≥0} (hTmax : 0 < Tmax) {u : ℝ → X}
    (hu : IsSemilinearMildSolIco S F u₀ (Tmax : WithTop ℝ≥0) u)
    {B : ℝ} (hB : ∀ t ∈ Ico (0 : ℝ) Tmax, ‖u t‖ ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ v : ℝ → X, IsSemilinearMildSolOn S F u₀ ((Tmax : ℝ) + δ) v := by
  obtain ⟨M_T, hM_T, hS_T⟩ := existsGrowthBound_Icc S Tmax.coe_nonneg; obtain ⟨K, _, hF_b⟩ :=
    hF_cont.exists_bound_on_Icc_closedBall hF_lip Tmax.coe_nonneg (le_max_right B 0)
  have hFu_b : ∀ s ∈ Ico (0 : ℝ) Tmax, ‖F s (u s)‖ ≤ K := fun s hs =>
    hF_b s ⟨hs.1, hs.2.le⟩ (u s) ((hB s hs).trans (le_max_left _ _))
  have hcauchy : CauchySeq (fun p : Iio (Tmax : ℝ) => u p.1) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    set η : ℝ := min ((Tmax : ℝ) / 2) (ε / (6 * (M_T * K + 1)))
    have hη_pos : 0 < η := lt_min (half_pos (NNReal.coe_pos.mpr hTmax)) (by positivity)
    set t_mid : ℝ := (Tmax : ℝ) - η; have ht_mid_nn : 0 ≤ t_mid := by
      have := min_le_left ((Tmax : ℝ) / 2) (ε / (6 * (M_T * K + 1))); linarith
    set z_η : X := ∫ s in (0 : ℝ)..t_mid, S.realOperator (t_mid - s) (F s (u s))
    let g_lead : ℝ → X := fun r => S.realOperator r u₀ + S.realOperator (r - t_mid) z_η
    obtain ⟨δ_g, hδ_g, hg_near⟩ := Metric.continuousAt_iff.mp
      ((S.continuous_realOperator_apply u₀).continuousAt.add
        ((S.continuous_realOperator_apply z_η).continuousAt.comp
          (continuousAt_id.sub continuousAt_const)) : ContinuousAt g_lead (Tmax : ℝ))
      (ε / 6) (by positivity)
    set δ_c : ℝ := min (η / 2) (δ_g / 2)
    refine ⟨⟨(Tmax : ℝ) - δ_c, sub_lt_self _ (lt_min (half_pos hη_pos) (half_pos hδ_g))⟩,
      fun p hp q hq => ?_⟩
    have hδ_c_η : δ_c ≤ η / 2 := min_le_left _ _
    have hδ_c_g : δ_c < δ_g := (min_le_right _ _).trans_lt (half_lt_self hδ_g)
    have hp_mid : t_mid ≤ p.1 := by have : (Tmax : ℝ) - δ_c ≤ p.1 := hp; linarith
    have hq_mid : t_mid ≤ q.1 := by have : (Tmax : ℝ) - δ_c ≤ q.1 := hq; linarith
    have hsplit_u : ∀ {r : ℝ}, t_mid ≤ r → r < Tmax →
        u r = g_lead r + ∫ s in t_mid..r, S.realOperator (r - s) (F s (u s)) := by
      intro r hmr hrT
      have hur := hu ⟨r, ht_mid_nn.trans hmr⟩ (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hrT))
      rw [hur.2 r ⟨ht_mid_nn.trans hmr, le_rfl⟩, duhamel_shift_split S
        (hF_cont.continuousOn_comp hF_lip hur.1 (fun _ hs => hs.1)) ht_mid_nn hmr le_rfl,
        ← add_assoc]
    have htail_b : ∀ {r : ℝ}, t_mid ≤ r → r < Tmax →
        ‖∫ s in t_mid..r, S.realOperator (r - s) (F s (u s))‖ ≤ η * (M_T * K) := fun hmr hrT =>
      (norm_duhamel_sub_le S (by positivity) hmr
        (fun s hs => hS_T _ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hrT]⟩)
        (fun s hs => hFu_b s ⟨ht_mid_nn.trans hs.1.le, hs.2.trans_lt hrT⟩)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hg_diff : ‖g_lead p.1 - g_lead q.1‖ < ε / 3 := by
      have hd : ∀ {r : ℝ}, (Tmax : ℝ) - δ_c ≤ r → r < Tmax → dist r Tmax < δ_g := fun hr1 hr2 => by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr2)]; linarith
      rw [← dist_eq_norm]
      have h1 : dist (g_lead p.1) (g_lead Tmax) < ε / 6 := hg_near (hd hp p.2)
      have h2 : dist (g_lead Tmax) (g_lead q.1) < ε / 6 := by
        rw [dist_comm]; exact hg_near (hd hq q.2)
      linarith [dist_triangle (g_lead p.1) (g_lead Tmax) (g_lead q.1)]
    have htails : 2 * η * (M_T * K) < ε / 3 := by
      have hη_le : 2 * η ≤ (2 * ε / 3) / (2 * (M_T * K + 1)) := by
        have hmin := min_le_right ((Tmax : ℝ) / 2) (ε / (6 * (M_T * K + 1)))
        have hpos : (0 : ℝ) < M_T * K + 1 := by positivity
        have h1 : η * (6 * (M_T * K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hmin
        rw [le_div_iff₀ (by positivity)]; linarith
      simpa [mul_assoc, show (2 * ε / 3) / 2 = ε / 3 by ring] using
        mul_lt_half_of_le_div (b := 2 * ε / 3) (by positivity : 0 < 2 * η)
          (by positivity : 0 ≤ M_T * K) hη_le
    rw [dist_eq_norm, hsplit_u hp_mid p.2, hsplit_u hq_mid q.2]
    linarith [norm_add_sub_add_le (g_lead p.1)
      (∫ s in t_mid..p.1, S.realOperator (p.1 - s) (F s (u s)))
      (g_lead q.1) (∫ s in t_mid..q.1, S.realOperator (q.1 - s) (F s (u s))),
      htail_b hp_mid p.2, htail_b hq_mid q.2]
  obtain ⟨u_Tmax, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let u_ext : ℝ → X := fun t => if t = (Tmax : ℝ) then u_Tmax else u t
  have hu_ext_left : ContinuousWithinAt u_ext (Iio (Tmax : ℝ)) Tmax := by
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hu_lim ε hε)
    refine ⟨(Tmax : ℝ) - N.1, sub_pos.mpr N.2, fun y hy_lt hy_dist => ?_⟩
    have hy_ge : N.1 ≤ y := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)] at hy_dist; linarith
    simpa [u_ext, hy_lt.ne] using hN ⟨y, hy_lt⟩ hy_ge
  have hu_ext_cont : ContinuousOn u_ext (Icc 0 Tmax) := by
    intro t ht; rcases ht.2.eq_or_lt with rfl | ht_lt
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hu_ext_left ε hε
      refine ⟨δ, hδ, fun y hy hdist => ?_⟩
      rcases hy.2.eq_or_lt with rfl | hylt
      · simpa using hε
      · exact hnear hylt hdist
    · exact ((hu.continuousOn_Ico.congr fun s hs => by simp [u_ext, hs.2.ne])
        t ⟨ht.1, ht_lt⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (inter_mem_nhdsWithin (Icc (0 : ℝ) Tmax) (Iio_mem_nhds ht_lt)) fun s hs => ⟨hs.1.1, hs.2⟩)
  have hu_eq_on : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r < (Tmax : ℝ)),
      u_ext r = S.realOperator r u₀ +
        ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F s (u_ext s)) := by
    intro r hr0 hr_lt
    have hur := hu ⟨r, hr0⟩ (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hr_lt))
    rw [(by simp [u_ext, hr_lt.ne] : u_ext r = u r), hur.2 r ⟨hr0, le_rfl⟩]; congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr0] at hs; simp [u_ext, (hs.2.trans_lt hr_lt).ne]
  have hu_ext_mild : IsSemilinearMildSolOn S F u₀ Tmax u_ext := by
    refine ⟨hu_ext_cont, fun t ht => ?_⟩; rcases ht.2.eq_or_lt with rfl | ht_lt
    · let Φ_rhs : ℝ → X := fun r => S.realOperator r u₀ +
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F s (u_ext s))
      have hΦ_cont : ContinuousOn Φ_rhs (Icc 0 Tmax) :=
        (S.continuous_realOperator_apply u₀).continuousOn.add (continuousOn_duhamel_integral S
          Tmax.coe_nonneg (hF_cont.continuousOn_comp hF_lip hu_ext_cont (fun _ hs => hs.1)))
      refine eq_of_forall_dist_le fun ε hε => ?_
      change dist (u_ext Tmax) (Φ_rhs Tmax) ≤ ε
      obtain ⟨δ₁, hδ₁, hnear₁⟩ := Metric.continuousWithinAt_iff.mp
        (hu_ext_cont Tmax (right_mem_Icc.mpr Tmax.coe_nonneg)) (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hnear₂⟩ := Metric.continuousWithinAt_iff.mp
        (hΦ_cont Tmax (right_mem_Icc.mpr Tmax.coe_nonneg)) (ε / 2) (half_pos hε)
      set η_y : ℝ := min ((Tmax : ℝ) / 2) (min (δ₁ / 2) (δ₂ / 2))
      have hη_y_pos : 0 < η_y := lt_min (half_pos (NNReal.coe_pos.mpr hTmax))
        (lt_min (half_pos hδ₁) (half_pos hδ₂))
      set y : ℝ := (Tmax : ℝ) - η_y
      have hy_nn : 0 ≤ y := by
        have := min_le_left ((Tmax : ℝ) / 2) (min (δ₁ / 2) (δ₂ / 2)); linarith
      have hy_lt : y < Tmax := sub_lt_self _ hη_y_pos
      have hy_d1 : dist y Tmax < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
        have := (min_le_right ((Tmax : ℝ) / 2) (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_left _ _)
        linarith
      have hy_d2 : dist y Tmax < δ₂ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
        have := (min_le_right ((Tmax : ℝ) / 2) (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_right _ _)
        linarith
      have hd1 := hnear₁ ⟨hy_nn, hy_lt.le⟩ hy_d1; rw [dist_comm] at hd1
      have hd2 := hnear₂ ⟨hy_nn, hy_lt.le⟩ hy_d2
      have heq_y : u_ext y = Φ_rhs y := hu_eq_on hy_nn hy_lt
      rw [heq_y] at hd1
      linarith [dist_triangle (u_ext Tmax) (Φ_rhs y) (Φ_rhs Tmax)]
    · exact hu_eq_on ht.1 ht_lt
  obtain ⟨δ, hδ_pos, _, w, hw⟩ := exists_semilinearMildSolOn_shift S hF_cont hF_lip
    Tmax.coe_nonneg le_rfl zero_lt_one (u_ext Tmax) le_rfl
  exact ⟨δ, hδ_pos, _, hu_ext_mild.concat hF_cont hF_lip hw Tmax.coe_nonneg hδ_pos.le⟩
/-- **Theorem 2.1** of Benabdallah and Souilah (Pazy, Ch. 6, Theorems 6.1.4 and
6.1.5): existence, uniqueness, maximality, and finite-time blow-up alternative for mild solutions
of the semilinear abstract Cauchy problem `u'(t) = A u(t) + F(t, u(t))`, `u(0) = u₀`. -/
theorem existsUnique_maximal_semilinearMildSol
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {F : ℝ → X → X} (hF_cont : IsTimeContinuous F) (hF_lip : IsLocallyLipUniformOnBounded F)
    (u₀ : X) :
    ∃ (tmax : WithTop ℝ≥0) (u : ℝ → X),
      0 < tmax ∧
      (∀ t, ¬InHalfOpenNNReal t tmax → u t = 0) ∧
      IsSemilinearMildSolIco S F u₀ tmax u ∧
      (∀ (tmax' : WithTop ℝ≥0) (v : ℝ → X), IsSemilinearMildSolIco S F u₀ tmax' v →
        tmax' ≤ tmax ∧ ∀ t, InHalfOpenNNReal t tmax' → v t = u t) ∧
      (∀ Tmax : ℝ≥0, tmax = (Tmax : WithTop ℝ≥0) →
        Tendsto (fun t => ‖u t‖) (nhdsWithin (Tmax : ℝ) (Iio (Tmax : ℝ))) atTop) := by
  classical
  let Reachable : Set ℝ≥0 := { T : ℝ≥0 | ∃ w : ℝ → X, IsSemilinearMildSolOn S F u₀ T w }
  let tmax : WithTop ℝ≥0 := sSup ((fun T : ℝ≥0 => (T : WithTop ℝ≥0)) '' Reachable)
  have hlt_reach : ∀ {T : ℝ≥0}, (T : WithTop ℝ≥0) < tmax → T ∈ Reachable := fun hT => by
    obtain ⟨_, ⟨T', ⟨w, hw⟩, rfl⟩, hTT'⟩ := lt_sSup_iff.mp hT
    exact ⟨w, hw.mono (NNReal.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hTT').le)⟩
  obtain ⟨δ₀, hδ₀_pos, _, w₀, hw₀⟩ :=
    exists_semilinearMildSolOn_shift S hF_cont hF_lip le_rfl (zero_add 1).le zero_lt_one u₀ le_rfl
  have hT₀_reach : (⟨δ₀, hδ₀_pos.le⟩ : ℝ≥0) ∈ Reachable := by
    have hzero_sol : IsSemilinearMildSolOn S F u₀ 0 (fun _ => u₀) :=
      ⟨continuousOn_const, fun t ht => by obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simp⟩
    have hcat := hzero_sol.concat hF_cont hF_lip
      (by simpa [sub_zero] using hw₀ : IsSemilinearMildSolOnShift S F 0 δ₀ ((fun _ => u₀) 0) w₀)
      le_rfl hδ₀_pos.le
    rw [zero_add] at hcat; exact ⟨_, hcat⟩
  have htmax_pos : 0 < tmax := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (NNReal.coe_pos.mpr hδ₀_pos))
    (le_sSup ⟨⟨δ₀, hδ₀_pos.le⟩, hT₀_reach, rfl⟩)
  have ht_reach : ∀ {t : ℝ} (ht : InHalfOpenNNReal t tmax), (⟨t, ht.nonneg⟩ : ℝ≥0) ∈ Reachable :=
    fun ht => by rcases ht with ⟨r, rfl, hlt⟩; exact hlt_reach hlt
  let u : ℝ → X := fun t =>
    if ht : InHalfOpenNNReal t tmax then Classical.choose (ht_reach ht) t else 0
  have hu_agree_reach : ∀ {T : ℝ≥0} {v : ℝ → X},
      (T : WithTop ℝ≥0) < tmax → IsSemilinearMildSolOn S F u₀ T v → EqOn u v (Icc 0 T) := by
    intro T v hT hv t ht; have ht_in : InHalfOpenNNReal t tmax :=
      ⟨⟨t, ht.1⟩, rfl, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp ht.2)) hT⟩
    simp only [u, ht_in, ↓reduceDIte]
    exact semilinearMild_unique_on hF_cont hF_lip
      (Classical.choose_spec (ht_reach ht_in)) (hv.mono ht.2) ⟨ht.1, le_rfl⟩
  have hu_sol : IsSemilinearMildSolIco S F u₀ tmax u := fun T hT => by
    obtain ⟨v, hv⟩ := hlt_reach hT; exact hv.congr (hu_agree_reach hT hv).symm
  have hu_max : ∀ (tmax' : WithTop ℝ≥0) (v : ℝ → X), IsSemilinearMildSolIco S F u₀ tmax' v →
      tmax' ≤ tmax ∧ ∀ t, InHalfOpenNNReal t tmax' → v t = u t := by
    intro tmax' v hv
    have hle : tmax' ≤ tmax := le_of_forall_lt_imp_le_of_dense fun c hc => by cases c with
      | top => exact absurd hc not_top_lt
      | coe T' => exact le_sSup ⟨T', ⟨v, hv T' hc⟩, rfl⟩
    refine ⟨hle, fun t ht' => ?_⟩; rcases ht' with ⟨r, rfl, hrt'⟩
    exact (hu_agree_reach (lt_of_lt_of_le hrt' hle) (hv r hrt') ⟨r.coe_nonneg, le_rfl⟩).symm
  refine ⟨tmax, u, htmax_pos, fun t ht => dite_eq_right_iff.mpr fun h => absurd h ht,
    hu_sol, hu_max, ?_⟩; intro Tmax htmax_eq
  have hTmax_pos : 0 < Tmax := WithTop.coe_lt_coe.mp (htmax_eq ▸ htmax_pos)
  have hu_Tmax : IsSemilinearMildSolIco S F u₀ (Tmax : WithTop ℝ≥0) u := htmax_eq ▸ hu_sol
  have h_unbdd : ∀ M : ℝ, ∃ s ∈ Ico (0 : ℝ) Tmax, M < ‖u s‖ := by
    intro M; by_contra hno; push Not at hno
    obtain ⟨δ, hδ, v, hv⟩ := exists_extension_of_bounded_Ico S hF_cont hF_lip hTmax_pos hu_Tmax hno
    let Tnext : ℝ≥0 := ⟨(Tmax : ℝ) + δ, by positivity⟩
    have hle : (Tnext : WithTop ℝ≥0) ≤ tmax := le_sSup ⟨Tnext, ⟨v, hv⟩, rfl⟩
    rw [htmax_eq, WithTop.coe_le_coe, ← NNReal.coe_le_coe] at hle
    change (Tmax : ℝ) + δ ≤ (Tmax : ℝ) at hle; linarith
  by_contra hnot_tendsto; rw [Filter.tendsto_atTop] at hnot_tendsto; push Not at hnot_tendsto
  obtain ⟨B₀, hfreq⟩ := hnot_tendsto; set B : ℝ := max B₀ 0
  obtain ⟨M_T, hM_T, hS_T⟩ := existsGrowthBound_Icc S Tmax.coe_nonneg
  set R_star : ℝ := M_T * B + 1; obtain ⟨K, _, hF_b⟩ :=
    hF_cont.exists_bound_on_Icc_closedBall hF_lip Tmax.coe_nonneg (by positivity : 0 ≤ R_star)
  have h_escape : ∀ t₁ ∈ Ico (0 : ℝ) Tmax, ‖u t₁‖ ≤ B →
      ∃ r ∈ Ioo t₁ Tmax, ‖u r‖ = R_star ∧ ∀ s ∈ Icc t₁ r, ‖u s‖ ≤ R_star := by
    intro t₁ ht₁ hu_t₁; obtain ⟨B_left, hB_left⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hu_Tmax ⟨t₁, ht₁.1⟩ (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp ht₁.2))).1.norm)
    obtain ⟨s₂, hs₂, hu_s₂⟩ := h_unbdd (max R_star B_left)
    have ht₁_s₂ : t₁ < s₂ := lt_of_not_ge fun hle => not_lt_of_ge
      (((le_abs_self _).trans (hB_left s₂ ⟨hs₂.1, hle⟩)).trans (le_max_right _ _)) hu_s₂
    have hcont_norm : ContinuousOn (fun s => ‖u s‖) (Icc t₁ s₂) := ((hu_Tmax ⟨s₂,
      ht₁.1.trans ht₁_s₂.le⟩ (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hs₂.2))).1.mono
        (Icc_subset_Icc_left ht₁.1)).norm
    let E : Set ℝ := Icc t₁ s₂ ∩ (fun s => ‖u s‖) ⁻¹' Ici R_star
    have hE_bdd : BddBelow E := ⟨t₁, fun _ h => h.1.1⟩; have hE_closed : IsClosed E :=
      hcont_norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set r : ℝ := sInf E; have hr_mem : r ∈ E := hE_closed.csInf_mem
      ⟨s₂, ⟨ht₁_s₂.le, le_rfl⟩, (lt_of_le_of_lt (le_max_left _ _) hu_s₂).le⟩ hE_bdd
    have hr_gt : t₁ < r := lt_of_le_of_ne hr_mem.1.1 fun heq => by
      have h1 : R_star ≤ ‖u t₁‖ := heq ▸ hr_mem.2; have : 0 ≤ B := le_max_right _ _; nlinarith
    have hlt_R : ∀ y ∈ Ico t₁ r, ‖u y‖ < R_star := fun y hy => by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hy.1, hy.2.le.trans hr_mem.1.2⟩, hge⟩) hy.2
    have hr_eq : ‖u r‖ = R_star := (le_of_tendsto ((hcont_norm r hr_mem.1).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hr_gt) fun y hy =>
        ⟨hy.1.le, hy.2.le.trans hr_mem.1.2⟩))) (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr_gt)
          fun y hy => (hlt_R y ⟨hy.1.le, hy.2⟩).le)).antisymm hr_mem.2
    exact ⟨r, ⟨hr_gt, hr_mem.1.2.trans_lt hs₂.2⟩, hr_eq, fun s hs =>
      hs.2.eq_or_lt.elim (fun h => h ▸ hr_eq.le) (fun h => (hlt_R s ⟨hs.1, h⟩).le)⟩
  set δ_esc : ℝ := 1 / (2 * (M_T * K + 1)); have hδ_esc : 0 < δ_esc := by positivity
  obtain ⟨t₁, ht₁_not_ge, ht₁_Ioo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT
    (sub_lt_self (Tmax : ℝ) (lt_min (NNReal.coe_pos.mpr hTmax_pos) hδ_esc)))).exists
  have ht₁_nn : 0 ≤ t₁ := by
    have h1 : (Tmax : ℝ) - min (Tmax : ℝ) δ_esc < t₁ := ht₁_Ioo.1
    have h2 := min_le_left (Tmax : ℝ) δ_esc; linarith
  obtain ⟨r, ⟨hr_gt, hr_lt⟩, hr_eq, hr_bound⟩ :=
    h_escape t₁ ⟨ht₁_nn, ht₁_Ioo.2⟩ (ht₁_not_ge.le.trans (le_max_left _ _))
  have hur := hu_Tmax ⟨r, ht₁_nn.trans hr_gt.le⟩
    (WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hr_lt))
  have horb_b : ‖S.realOperator (r - t₁) (u t₁)‖ ≤ M_T * B :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hS_T _ ⟨sub_nonneg.mpr hr_gt.le,
      by linarith⟩) (ht₁_not_ge.le.trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
  have hint_b : ‖∫ s in t₁..r, S.realOperator (r - s) (F s (u s))‖ < 1 / 2 := by
    refine (norm_duhamel_sub_le S (by positivity) hr_gt.le
      (fun s hs => hS_T _ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩)
      (fun s hs => hF_b s ⟨ht₁_nn.trans hs.1.le, hs.2.trans hr_lt.le⟩ _
        (hr_bound s ⟨hs.1.le, hs.2⟩))).trans_lt ?_
    have hrt_lt : r - t₁ < δ_esc := by
      have h1 : (Tmax : ℝ) - min (Tmax : ℝ) δ_esc < t₁ := ht₁_Ioo.1
      have h2 := min_le_right (Tmax : ℝ) δ_esc; linarith
    have h2 := mul_lt_mul_of_pos_right hrt_lt (by positivity : 0 < M_T * K + 1)
    have h3 : (r - t₁) * (M_T * K) ≤ (r - t₁) * (M_T * K + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hr_gt.le)
    have h_half : δ_esc * (M_T * K + 1) = 1 / 2 := by dsimp [δ_esc]; field_simp
    linarith
  rw [hur.cocycle hF_cont hF_lip ht₁_nn hr_gt.le le_rfl] at hr_eq; linarith [norm_add_le
    (S.realOperator (r - t₁) (u t₁)) (∫ s in t₁..r, S.realOperator (r - s) (F s (u s)))]

end Complete

end Semigroup

end Papers.arxiv_2502_06454

end

