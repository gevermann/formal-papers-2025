module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.ReproductionMoments
public import Papers.arxiv_2501_07379.GaussianInitialData

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Truncated Duhamel Contraction, Continuity Bootstrap, and Local Uniqueness

This module establishes the Banach contraction well-posedness of the truncated weighted Duhamel
operator on `[0, T]`, a continuity bootstrap principle on compact intervals, dominated Fubini
time-differentiation of weighted spatial integrals, and local-in-time uniqueness of classical
positive-mass exponentially-decaying solutions for `arXiv:2501.07379` (*Eco-evolutionary dynamics
of trait-structured, sexually reproducing interacting populations with time-dependent birth and
mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold under
standard Lean axioms.

## Main results

* `IsDampingRate`: structural regularity, boundedness, `L¹`-Lipschitz continuity, and
  clamped-trajectory continuity conditions for nonlocal density-dependent mortality operators.
* `bootstrap_on_Icc`: open-closed continuity bootstrap on `[0, T]`.
* `exists_unique_truncated_duhamel`: Banach contraction fixed-point existence and uniqueness for
  the truncated weighted Duhamel equation on `[0, T]`.
* `duhamel_solution_unique_on_Icc`: uniqueness of classical positive-mass exponentially-decaying
  solutions on `[0, T]`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### 1. Truncated Duhamel Contraction and Continuity Bootstrap -/

/-- Joint continuity of evaluation `(x, y) ↦ w y x` for a continuous family `w : Y → (ℝ →ᵇ ℝ)`. -/
lemma continuous_eval_bcf {Y : Type*} [PseudoMetricSpace Y] {w : Y → (ℝ →ᵇ ℝ)}
    (hw : Continuous w) : Continuous (fun p : ℝ × Y ↦ w p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨δ₁, hδ₁, hx⟩ := Metric.continuousAt_iff.mp (w y₀).continuous.continuousAt
    (δ / 2) (half_pos hδ)
  obtain ⟨δ₂, hδ₂, hy⟩ := Metric.continuousAt_iff.mp hw.continuousAt (δ / 2) (half_pos hδ)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨x, y⟩ hd ↦ ?_⟩
  rw [Prod.dist_eq] at hd
  have hdx : dist x x₀ < δ₁ := (le_max_left _ _).trans_lt (hd.trans_le (min_le_left _ _))
  have hdy : dist y y₀ < δ₂ := (le_max_right _ _).trans_lt (hd.trans_le (min_le_right _ _))
  have h1 : |w y x - w y₀ x| < δ / 2 :=
    (BoundedContinuousFunction.norm_coe_le_norm (w y - w y₀) x).trans_lt
      (by simpa [dist_eq_norm] using hy hdy)
  have h2 : |w y₀ x - w y₀ x₀| < δ / 2 := by simpa [Real.dist_eq] using hx hdx
  rw [Real.dist_eq]
  exact (abs_sub_le (w y x) (w y₀ x) (w y₀ x₀)).trans_lt (by linarith)

/-- Structural hypotheses on a nonlocal density-dependent damping rate `μ(u, x, t)` ensuring
local-in-time contraction and global a priori bounds. -/
structure IsDampingRate (μ : (ℝ → ℝ) → ℝ → ℝ → ℝ) : Prop where
  /-- Nonnegativity of `μ u x t` for nonnegative integrable densities `u` at `t ≥ 0`. -/
  nonneg : ∀ {u : ℝ → ℝ}, Integrable u → (∀ y, 0 ≤ u y) → ∀ x, ∀ t ≥ 0, 0 ≤ μ u x t
  /-- Uniform bound on `[0, T]` when total mass `∫ u` is bounded by `B`. -/
  bdd : ∀ T ≥ 0, ∀ B ≥ 0, ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, ∀ {u : ℝ → ℝ},
    Integrable u → (∀ y, 0 ≤ u y) → ∫ y, u y ≤ B → μ u x t ≤ M
  /-- `L¹`-Lipschitz continuity in the density argument on `[0, T]`. -/
  lip : ∀ T ≥ 0, ∃ L ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, ∀ {u₁ u₂ : ℝ → ℝ},
    Integrable u₁ → Integrable u₂ → (∀ y, 0 ≤ u₁ y) → (∀ y, 0 ≤ u₂ y) →
    |μ u₁ x t - μ u₂ x t| ≤ L * ∫ y, |u₁ y - u₂ y|
  /-- Joint space-time continuity along continuous clamped weighted trajectories. -/
  cont : ∀ {T γ R_w : ℝ}, 0 ≤ T → 0 < γ → 0 ≤ R_w →
    ∀ w : C(Set.Icc 0 T, ℝ →ᵇ ℝ),
      Continuous (fun p : ℝ × Set.Icc 0 T ↦ μ (uClamped γ R_w (w p.2)) p.1 p.2.1)

/-- Open-closed continuity bootstrap on `[0, T]`: if `N ≤ R_w` and `ρ_min ≤ P` on `[0, τ]` imply
the strict improvements `N ≤ R_w / 2` and `2 * ρ_min ≤ P` on `[0, τ]`, then the strict bounds hold
throughout `[0, T]`. -/
lemma bootstrap_on_Icc {T R_w ρ_min : ℝ} (hT : 0 ≤ T) (hR : 0 < R_w) (hρ : 0 < ρ_min)
    {N P : ℝ → ℝ} (hN_cont : ContinuousOn N (Set.Icc 0 T))
    (hP_cont : ContinuousOn P (Set.Icc 0 T))
    (hN0 : N 0 ≤ R_w / 2) (hP0 : 2 * ρ_min ≤ P 0)
    (hstep : ∀ τ ∈ Set.Icc 0 T,
      (∀ s ∈ Set.Icc 0 τ, N s ≤ R_w ∧ ρ_min ≤ P s) →
      (∀ s ∈ Set.Icc 0 τ, N s ≤ R_w / 2 ∧ 2 * ρ_min ≤ P s)) :
    ∀ t ∈ Set.Icc 0 T, N t ≤ R_w / 2 ∧ 2 * ρ_min ≤ P t := by
  let A : Set ℝ := {τ ∈ Set.Icc 0 T | ∀ s ∈ Set.Icc 0 τ, N s ≤ R_w ∧ ρ_min ≤ P s}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1]; exact ⟨by linarith, by linarith⟩⟩
  have hAbdd : BddAbove A := ⟨T, fun _ hτ ↦ hτ.1.2⟩
  set τ₀ : ℝ := sSup A
  have hτ₀_nn : 0 ≤ τ₀ := le_csSup hAbdd h0A
  have hτ₀_le : τ₀ ≤ T := csSup_le ⟨0, h0A⟩ fun _ hτ ↦ hτ.1.2
  have hτ₀_Icc : τ₀ ∈ Set.Icc 0 T := ⟨hτ₀_nn, hτ₀_le⟩
  have hlt_good : ∀ s, 0 ≤ s → s < τ₀ → N s ≤ R_w ∧ ρ_min ≤ P s := fun s hs0 hs_lt ↦ by
    obtain ⟨τ, hτA, hsτ⟩ := (lt_csSup_iff hAbdd ⟨0, h0A⟩).mp hs_lt
    exact hτA.2 s ⟨hs0, hsτ.le⟩
  have hτ₀_in_A : τ₀ ∈ A := by
    refine ⟨hτ₀_Icc, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · rcases eq_or_lt_of_le hτ₀_nn with hzero | hpos
      · rw [← hzero]; exact h0A.2 0 ⟨le_rfl, le_rfl⟩
      · constructor
        · by_contra hbad; push Not at hbad
          obtain ⟨δ, _, hclose⟩ := Metric.continuousOn_iff.mp hN_cont τ₀ hτ₀_Icc
            ((N τ₀ - R_w) / 2) (by linarith)
          set s₁ := max 0 (τ₀ - δ / 2)
          have hs₁_lt : s₁ < τ₀ := max_lt hpos (by linarith)
          have hdist : dist s₁ τ₀ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
            linarith [le_max_right 0 (τ₀ - δ / 2)]
          have hN_c := hclose s₁ ⟨le_max_left _ _, hs₁_lt.le.trans hτ₀_le⟩ hdist
          rw [Real.dist_eq] at hN_c
          linarith [(hlt_good s₁ (le_max_left _ _) hs₁_lt).1, (abs_lt.mp hN_c).1]
        · by_contra hbad; push Not at hbad
          obtain ⟨δ, _, hclose⟩ := Metric.continuousOn_iff.mp hP_cont τ₀ hτ₀_Icc
            ((ρ_min - P τ₀) / 2) (by linarith)
          set s₁ := max 0 (τ₀ - δ / 2)
          have hs₁_lt : s₁ < τ₀ := max_lt hpos (by linarith)
          have hdist : dist s₁ τ₀ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
            linarith [le_max_right 0 (τ₀ - δ / 2)]
          have hP_c := hclose s₁ ⟨le_max_left _ _, hs₁_lt.le.trans hτ₀_le⟩ hdist
          rw [Real.dist_eq] at hP_c
          linarith [(hlt_good s₁ (le_max_left _ _) hs₁_lt).2, (abs_lt.mp hP_c).2]
    · exact hlt_good s hs.1 hslt
  have hstrict := hstep τ₀ hτ₀_Icc hτ₀_in_A.2
  have hτ₀_eq_T : τ₀ = T := by
    by_contra hne
    have hlt : τ₀ < T := lt_of_le_of_ne hτ₀_le hne
    obtain ⟨δ₁, hδ₁, hcN⟩ := Metric.continuousOn_iff.mp hN_cont τ₀ hτ₀_Icc
      (R_w / 2) (half_pos hR)
    obtain ⟨δ₂, hδ₂, hcP⟩ := Metric.continuousOn_iff.mp hP_cont τ₀ hτ₀_Icc ρ_min hρ
    set δ := min (T - τ₀) (min (δ₁ / 2) (δ₂ / 2))
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt) (lt_min (half_pos hδ₁) (half_pos hδ₂))
    have hmem : τ₀ + δ ∈ A := by
      refine ⟨⟨by linarith, by linarith [min_le_left (T - τ₀) (min (δ₁ / 2) (δ₂ / 2))]⟩,
        fun s hs ↦ ?_⟩
      rcases le_or_gt s τ₀ with hs_le | hs_gt
      · exact hτ₀_in_A.2 s ⟨hs.1, hs_le⟩
      · have hs_Icc : s ∈ Set.Icc 0 T :=
          ⟨hs.1, hs.2.trans (by linarith [min_le_left (T - τ₀) (min (δ₁ / 2) (δ₂ / 2))])⟩
        have hd1 : dist s τ₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
          linarith [hs.2, (min_le_right (T - τ₀) (min (δ₁ / 2) (δ₂ / 2))).trans
            (min_le_left _ _)]
        have hd2 : dist s τ₀ < δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
          linarith [hs.2, (min_le_right (T - τ₀) (min (δ₁ / 2) (δ₂ / 2))).trans
            (min_le_right _ _)]
        have hN_s := hcN s hs_Icc hd1
        have hP_s := hcP s hs_Icc hd2
        rw [Real.dist_eq] at hN_s hP_s
        exact ⟨by linarith [(hstrict τ₀ ⟨hτ₀_nn, le_rfl⟩).1, (abs_lt.mp hN_s).2],
          by linarith [(hstrict τ₀ ⟨hτ₀_nn, le_rfl⟩).2, (abs_lt.mp hP_s).1]⟩
    linarith [le_csSup hAbdd hmem]
  rw [← hτ₀_eq_T]; exact hstrict

private lemma hasDerivWithinAt_duhamel_const {T Λ y₀ : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt
        (fun t ↦ Real.exp (-Λ * t) * y₀ +
          ∫ s in (0 : ℝ)..t, Real.exp (-Λ * (t - s)) * g s)
        (-Λ * (Real.exp (-Λ * t) * y₀ +
          ∫ s in (0 : ℝ)..t, Real.exp (-Λ * (t - s)) * g s) + g t)
        (Set.Icc 0 T) t := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc 0 T := fun s ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc 0 T, clamp s = s := fun s hs ↦
    (max_eq_right (by simpa [min_eq_right hs.2] using hs.1)).trans (min_eq_right hs.2)
  let h : ℝ → ℝ := fun s ↦ Real.exp (Λ * s) * g (clamp s)
  have hh_cont : Continuous h :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.comp_continuous hclamp_cont hclamp_mem)
  let Y : ℝ → ℝ := fun t ↦ Real.exp (-(Λ * t)) * (y₀ + ∫ s in (0 : ℝ)..t, h s)
  have hY_eq : ∀ t ∈ Set.Icc 0 T,
      Y t = Real.exp (-Λ * t) * y₀ + ∫ s in (0 : ℝ)..t, Real.exp (-Λ * (t - s)) * g s := by
    intro t ht; dsimp only [Y]
    rw [neg_mul, mul_add, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    dsimp only [h]
    rw [hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  intro t ht
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(Λ * s)))
      (Real.exp (-(Λ * t)) * (-Λ)) t := by
    simpa [neg_mul] using ((hasDerivAt_id t).const_mul (-Λ)).exp
  have hd_int : HasDerivAt (fun s : ℝ ↦ y₀ + ∫ τ in (0 : ℝ)..s, h τ) (h t) t := by
    simpa using (hh_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y₀
  have hd_Y := hd_exp.mul hd_int
  have hval :
      Real.exp (-(Λ * t)) * (-Λ) * (y₀ + ∫ s in (0 : ℝ)..t, h s) +
          Real.exp (-(Λ * t)) * h t =
        -Λ * (Real.exp (-Λ * t) * y₀ +
          ∫ s in (0 : ℝ)..t, Real.exp (-Λ * (t - s)) * g s) + g t := by
    have h1 : Real.exp (-(Λ * t)) * h t = g t := by
      dsimp only [h]
      rw [hclamp_eq t ht, ← mul_assoc, ← Real.exp_add, show -(Λ * t) + Λ * t = 0 by ring,
        Real.exp_zero, one_mul]
    rw [h1, ← hY_eq t ht]; dsimp only [Y]; ring
  rw [hval] at hd_Y
  exact hd_Y.hasDerivWithinAt.congr (fun s hs ↦ (hY_eq s hs).symm) (hY_eq t ht).symm

/-- Restrict a derivative within `[0, T]` at `t ∈ [0, T)` to `[0, ∞)`. -/
lemma hasDerivWithinAt_Ici_of_Icc {T : ℝ} {f : ℝ → ℝ} {d t : ℝ}
    (ht : t ∈ Set.Ico 0 T) (hd : HasDerivWithinAt f d (Set.Icc 0 T) t) :
    HasDerivWithinAt f d (Set.Ici 0) t :=
  (hd.mono Set.Ico_subset_Icc_self).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht.2)))

/-- Clamped and mass-floored sexual reproduction operator used in the truncated Duhamel map. -/
noncomputable def truncatedRepOp (ε γ R_w ρ_min : ℝ) (v : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  (max ρ_min (∫ y, uClamped γ R_w v y))⁻¹ * reproductionOp ε (uClamped γ R_w v) x

/-- Unapplied definitional equality for `truncatedRepOp`. -/
theorem truncatedRepOp_def :
    truncatedRepOp = fun ε γ R_w ρ_min v x ↦
      (max ρ_min (∫ y, uClamped γ R_w v y))⁻¹ * reproductionOp ε (uClamped γ R_w v) x := by
  rfl

/-- Pointwise evaluation of `truncatedRepOp`. -/
@[simp]
theorem truncatedRepOp_apply (ε γ R_w ρ_min : ℝ) (v : ℝ →ᵇ ℝ) (x : ℝ) :
    truncatedRepOp ε γ R_w ρ_min v x =
      (max ρ_min (∫ y, uClamped γ R_w v y))⁻¹ * reproductionOp ε (uClamped γ R_w v) x := by
  rfl

private lemma truncatedRepOp_nonneg {ε : ℝ} (hε : 0 < ε) {ρ_min : ℝ} (hρ : 0 < ρ_min)
    (γ R_w : ℝ) (v : ℝ →ᵇ ℝ) (x : ℝ) : 0 ≤ truncatedRepOp ε γ R_w ρ_min v x :=
  mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hρ (le_max_left _ _)).le)
    (reproductionOp_nonneg hε (uClamped_nonneg γ R_w v) x)

private lemma coshWeight_mul_truncatedRepOp_le {ε γ R_w ρ_min : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 ≤ R_w) (hρ : 0 < ρ_min)
    (v : ℝ →ᵇ ℝ) (x : ℝ) :
    coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v x ≤
      (128 * kernelExpConst ε γ / (γ ^ 2 * ρ_min)) * R_w ^ 2 := by
  unfold truncatedRepOp
  have hrep_nn := reproductionOp_nonneg hε (uClamped_nonneg γ R_w v) x
  have hrep := coshWeight_mul_reproductionOp_le hε hγ hR (integrable_uClamped hγ hR v)
    (fun y ↦ by rw [abs_of_nonneg (uClamped_nonneg γ R_w v y)]; exact uClamped_le γ hR v y) x
  rw [abs_of_nonneg hrep_nn] at hrep
  calc coshWeight γ x * ((max ρ_min (∫ y, uClamped γ R_w v y))⁻¹ *
          reproductionOp ε (uClamped γ R_w v) x)
        = (max ρ_min (∫ y, uClamped γ R_w v y))⁻¹ *
            (coshWeight γ x * reproductionOp ε (uClamped γ R_w v) x) := by ring
    _ ≤ ρ_min⁻¹ * ((128 * kernelExpConst ε γ / γ ^ 2) * R_w ^ 2) :=
        mul_le_mul (inv_anti₀ hρ (le_max_left _ _)) hrep
          (mul_nonneg (coshWeight_pos γ x).le hrep_nn) (inv_nonneg.mpr hρ.le)
    _ = (128 * kernelExpConst ε γ / (γ ^ 2 * ρ_min)) * R_w ^ 2 := by
        field_simp [hγ.ne', hρ.ne']

private lemma coshWeight_mul_abs_truncatedRepOp_sub_le {ε γ R_w ρ_min : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 ≤ R_w) (hρ : 0 < ρ_min)
    (v₁ v₂ : ℝ →ᵇ ℝ) (x : ℝ) :
    coshWeight γ x * |truncatedRepOp ε γ R_w ρ_min v₁ x - truncatedRepOp ε γ R_w ρ_min v₂ x| ≤
      (512 * kernelExpConst ε γ * R_w ^ 2 / (γ ^ 3 * ρ_min ^ 2) +
        128 * kernelExpConst ε γ * R_w / (γ ^ 2 * ρ_min)) * ‖v₁ - v₂‖ := by
  set m₁ := max ρ_min (∫ y, uClamped γ R_w v₁ y)
  set m₂ := max ρ_min (∫ y, uClamped γ R_w v₂ y)
  have hm₁ : ρ_min ≤ m₁ := le_max_left _ _
  have hm₂ : ρ_min ≤ m₂ := le_max_left _ _
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le hρ hm₁
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hρ hm₂
  have hm_diff : |m₁ - m₂| ≤ (4 / γ) * ‖v₁ - v₂‖ := by
    refine (abs_max_sub_max_le ρ_min _ _).trans ?_
    rw [← integral_sub (integrable_uClamped hγ hR v₁) (integrable_uClamped hγ hR v₂)]
    exact abs_integral_le_integral_abs.trans (integral_abs_uClamped_sub_le hγ hR v₁ v₂)
  have hinv_diff : |m₁⁻¹ - m₂⁻¹| ≤ (4 / (γ * ρ_min ^ 2)) * ‖v₁ - v₂‖ := by
    rw [show m₁⁻¹ - m₂⁻¹ = (m₂ - m₁) / (m₁ * m₂) by field_simp [hm₁_pos.ne', hm₂_pos.ne'],
      abs_div, abs_sub_comm, abs_of_pos (mul_pos hm₁_pos hm₂_pos)]
    calc |m₁ - m₂| / (m₁ * m₂) ≤ |m₁ - m₂| / ρ_min ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hρ) (by nlinarith)
      _ ≤ ((4 / γ) * ‖v₁ - v₂‖) / ρ_min ^ 2 :=
          div_le_div_of_nonneg_right hm_diff (sq_nonneg ρ_min)
      _ = (4 / (γ * ρ_min ^ 2)) * ‖v₁ - v₂‖ := by ring
  have hrep1 := coshWeight_mul_reproductionOp_le hε hγ hR (integrable_uClamped hγ hR v₁)
    (fun y ↦ by rw [abs_of_nonneg (uClamped_nonneg γ R_w v₁ y)]; exact uClamped_le γ hR v₁ y) x
  have hrep_diff := coshWeight_mul_abs_reproductionOp_sub_le hε hγ hR (norm_nonneg (v₁ - v₂))
    (integrable_uClamped hγ hR v₁) (integrable_uClamped hγ hR v₂)
    (fun y ↦ by rw [abs_of_nonneg (uClamped_nonneg γ R_w v₁ y)]; exact uClamped_le γ hR v₁ y)
    (fun y ↦ by rw [abs_of_nonneg (uClamped_nonneg γ R_w v₂ y)]; exact uClamped_le γ hR v₂ y)
    (abs_uClamped_sub_le γ R_w v₁ v₂) x
  unfold truncatedRepOp
  change coshWeight γ x * |m₁⁻¹ * reproductionOp ε (uClamped γ R_w v₁) x -
      m₂⁻¹ * reproductionOp ε (uClamped γ R_w v₂) x| ≤ _
  rw [show m₁⁻¹ * reproductionOp ε (uClamped γ R_w v₁) x -
      m₂⁻¹ * reproductionOp ε (uClamped γ R_w v₂) x =
      (m₁⁻¹ - m₂⁻¹) * reproductionOp ε (uClamped γ R_w v₁) x +
        m₂⁻¹ * (reproductionOp ε (uClamped γ R_w v₁) x -
          reproductionOp ε (uClamped γ R_w v₂) x) by ring]
  calc coshWeight γ x * |(m₁⁻¹ - m₂⁻¹) * reproductionOp ε (uClamped γ R_w v₁) x +
          m₂⁻¹ * (reproductionOp ε (uClamped γ R_w v₁) x -
            reproductionOp ε (uClamped γ R_w v₂) x)|
        ≤ |m₁⁻¹ - m₂⁻¹| * (coshWeight γ x * |reproductionOp ε (uClamped γ R_w v₁) x|) +
            m₂⁻¹ * (coshWeight γ x * |reproductionOp ε (uClamped γ R_w v₁) x -
              reproductionOp ε (uClamped γ R_w v₂) x|) := by
        have htri := abs_add_le ((m₁⁻¹ - m₂⁻¹) * reproductionOp ε (uClamped γ R_w v₁) x)
          (m₂⁻¹ * (reproductionOp ε (uClamped γ R_w v₁) x -
            reproductionOp ε (uClamped γ R_w v₂) x))
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hm₂_pos)] at htri
        linarith [mul_le_mul_of_nonneg_left htri (coshWeight_pos γ x).le]
    _ ≤ ((4 / (γ * ρ_min ^ 2)) * ‖v₁ - v₂‖) *
          ((128 * kernelExpConst ε γ / γ ^ 2) * R_w ^ 2) +
          ρ_min⁻¹ * ((128 * kernelExpConst ε γ / γ ^ 2) * R_w * ‖v₁ - v₂‖) :=
        add_le_add
          (mul_le_mul hinv_diff hrep1
            (mul_nonneg (coshWeight_pos γ x).le (abs_nonneg _)) (by positivity))
          (mul_le_mul (inv_anti₀ hρ hm₂) hrep_diff
            (mul_nonneg (coshWeight_pos γ x).le (abs_nonneg _)) (inv_nonneg.mpr hρ.le))
    _ = (512 * kernelExpConst ε γ * R_w ^ 2 / (γ ^ 3 * ρ_min ^ 2) +
          128 * kernelExpConst ε γ * R_w / (γ ^ 2 * ρ_min)) * ‖v₁ - v₂‖ := by
        field_simp [hγ.ne', hρ.ne']; ring

/-- Truncated weighted Duhamel source integrand with damping shift `Λ`. -/
noncomputable def duhamelIntegrand (ε γ R_w ρ_min Λ : ℝ) (r : ℝ → ℝ)
    (μ : (ℝ → ℝ) → ℝ → ℝ → ℝ) (v : ℝ →ᵇ ℝ) (s x : ℝ) : ℝ :=
  (r s / ε ^ 2) * (coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v x) +
    (Λ - μ (uClamped γ R_w v) x s / ε ^ 2) * clampR R_w (v x)

/-- Unapplied definitional equality for `duhamelIntegrand`. -/
theorem duhamelIntegrand_def :
    duhamelIntegrand = fun ε γ R_w ρ_min Λ r μ v s x ↦
      (r s / ε ^ 2) * (coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v x) +
        (Λ - μ (uClamped γ R_w v) x s / ε ^ 2) * clampR R_w (v x) := by
  rfl

/-- Pointwise evaluation of `duhamelIntegrand`. -/
@[simp]
theorem duhamelIntegrand_apply (ε γ R_w ρ_min Λ : ℝ) (r : ℝ → ℝ)
    (μ : (ℝ → ℝ) → ℝ → ℝ → ℝ) (v : ℝ →ᵇ ℝ) (s x : ℝ) :
    duhamelIntegrand ε γ R_w ρ_min Λ r μ v s x =
      (r s / ε ^ 2) * (coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v x) +
        (Λ - μ (uClamped γ R_w v) x s / ε ^ 2) * clampR R_w (v x) := by
  rfl

private lemma duhamelIntegrand_nonneg {ε γ R_w ρ_min Λ : ℝ} {r : ℝ → ℝ}
    {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ} {v : ℝ →ᵇ ℝ} (hε : 0 < ε) (hρ : 0 < ρ_min) {s x : ℝ}
    (hrs : 0 ≤ r s) (hμ_le : μ (uClamped γ R_w v) x s ≤ ε ^ 2 * Λ) :
    0 ≤ duhamelIntegrand ε γ R_w ρ_min Λ r μ v s x := by
  unfold duhamelIntegrand
  have h1 : 0 ≤ (r s / ε ^ 2) * (coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v x) :=
    mul_nonneg (div_nonneg hrs (sq_nonneg ε))
      (mul_nonneg (coshWeight_pos γ x).le (truncatedRepOp_nonneg hε hρ γ R_w v x))
  have h2 : 0 ≤ Λ - μ (uClamped γ R_w v) x s / ε ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hε)]; linarith
  exact add_nonneg h1 (mul_nonneg h2 (clampR_nonneg R_w (v x)))

private lemma duhamelIntegrand_le {ε γ R_w ρ_min Λ R_T : ℝ} {r : ℝ → ℝ}
    {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ} {v : ℝ →ᵇ ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 ≤ R_w)
    (hρ : 0 < ρ_min) (hΛ : 0 ≤ Λ) {s x : ℝ}
    (hrs0 : 0 ≤ r s) (hrsT : r s ≤ R_T) (hμ0 : 0 ≤ μ (uClamped γ R_w v) x s)
    (hμ_le : μ (uClamped γ R_w v) x s ≤ ε ^ 2 * Λ) :
    |duhamelIntegrand ε γ R_w ρ_min Λ r μ v s x| ≤
      (R_T / ε ^ 2) * ((128 * kernelExpConst ε γ / (γ ^ 2 * ρ_min)) * R_w ^ 2) + Λ * R_w := by
  rw [abs_of_nonneg (duhamelIntegrand_nonneg hε hρ hrs0 hμ_le)]
  unfold duhamelIntegrand
  have h1 := mul_le_mul (div_le_div_of_nonneg_right hrsT (sq_nonneg ε))
    (coshWeight_mul_truncatedRepOp_le hε hγ hR hρ v x)
    (mul_nonneg (coshWeight_pos γ x).le (truncatedRepOp_nonneg hε hρ γ R_w v x))
    (div_nonneg (hrs0.trans hrsT) (sq_nonneg ε))
  have h2 : (Λ - μ (uClamped γ R_w v) x s / ε ^ 2) * clampR R_w (v x) ≤ Λ * R_w :=
    mul_le_mul (sub_le_self Λ (div_nonneg hμ0 (sq_nonneg ε))) (clampR_le hR (v x))
      (clampR_nonneg R_w (v x)) hΛ
  linarith

private lemma abs_duhamelIntegrand_sub_le {ε γ R_w ρ_min Λ R_T L_μ : ℝ} {r : ℝ → ℝ}
    {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ} {v₁ v₂ : ℝ →ᵇ ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 ≤ R_w)
    (hρ : 0 < ρ_min) (hΛ : 0 ≤ Λ) (hLμ : 0 ≤ L_μ) {s x : ℝ}
    (hrs0 : 0 ≤ r s) (hrsT : r s ≤ R_T)
    (hμ0_1 : 0 ≤ μ (uClamped γ R_w v₁) x s) (hμ_le_1 : μ (uClamped γ R_w v₁) x s ≤ ε ^ 2 * Λ)
    (hμ_lip : |μ (uClamped γ R_w v₁) x s - μ (uClamped γ R_w v₂) x s| ≤
      L_μ * ∫ y, |uClamped γ R_w v₁ y - uClamped γ R_w v₂ y|) :
    |duhamelIntegrand ε γ R_w ρ_min Λ r μ v₁ s x -
        duhamelIntegrand ε γ R_w ρ_min Λ r μ v₂ s x| ≤
      ((R_T / ε ^ 2) *
          (512 * kernelExpConst ε γ * R_w ^ 2 / (γ ^ 3 * ρ_min ^ 2) +
            128 * kernelExpConst ε γ * R_w / (γ ^ 2 * ρ_min)) +
        Λ + 4 * R_w * L_μ / (ε ^ 2 * γ)) * ‖v₁ - v₂‖ := by
  unfold duhamelIntegrand
  rw [show ((r s / ε ^ 2) * (coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v₁ x) +
        (Λ - μ (uClamped γ R_w v₁) x s / ε ^ 2) * clampR R_w (v₁ x)) -
      ((r s / ε ^ 2) * (coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v₂ x) +
        (Λ - μ (uClamped γ R_w v₂) x s / ε ^ 2) * clampR R_w (v₂ x)) =
      (r s / ε ^ 2) * (coshWeight γ x *
        (truncatedRepOp ε γ R_w ρ_min v₁ x - truncatedRepOp ε γ R_w ρ_min v₂ x)) +
      ((Λ - μ (uClamped γ R_w v₁) x s / ε ^ 2) * (clampR R_w (v₁ x) - clampR R_w (v₂ x)) -
        ((μ (uClamped γ R_w v₁) x s - μ (uClamped γ R_w v₂) x s) / ε ^ 2) *
          clampR R_w (v₂ x)) by ring]
  have ht1 : |(r s / ε ^ 2) * (coshWeight γ x *
      (truncatedRepOp ε γ R_w ρ_min v₁ x - truncatedRepOp ε γ R_w ρ_min v₂ x))| ≤
      (R_T / ε ^ 2) * (512 * kernelExpConst ε γ * R_w ^ 2 / (γ ^ 3 * ρ_min ^ 2) +
        128 * kernelExpConst ε γ * R_w / (γ ^ 2 * ρ_min)) * ‖v₁ - v₂‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hrs0 (sq_nonneg ε)),
      abs_of_pos (coshWeight_pos γ x)]
    calc (r s / ε ^ 2) * (coshWeight γ x *
            |truncatedRepOp ε γ R_w ρ_min v₁ x - truncatedRepOp ε γ R_w ρ_min v₂ x|)
          ≤ (R_T / ε ^ 2) * ((512 * kernelExpConst ε γ * R_w ^ 2 / (γ ^ 3 * ρ_min ^ 2) +
              128 * kernelExpConst ε γ * R_w / (γ ^ 2 * ρ_min)) * ‖v₁ - v₂‖) :=
          mul_le_mul (div_le_div_of_nonneg_right hrsT (sq_nonneg ε))
            (coshWeight_mul_abs_truncatedRepOp_sub_le hε hγ hR hρ v₁ v₂ x)
            (mul_nonneg (coshWeight_pos γ x).le (abs_nonneg _))
            (div_nonneg (hrs0.trans hrsT) (sq_nonneg ε))
      _ = _ := by ring
  have hcoeff_abs : |Λ - μ (uClamped γ R_w v₁) x s / ε ^ 2| ≤ Λ := by
    rw [abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hε)]; linarith)]
    exact sub_le_self Λ (div_nonneg hμ0_1 (sq_nonneg ε))
  have ht2 : |(Λ - μ (uClamped γ R_w v₁) x s / ε ^ 2) * (clampR R_w (v₁ x) - clampR R_w (v₂ x))| ≤
      Λ * ‖v₁ - v₂‖ := by
    rw [abs_mul]
    exact mul_le_mul hcoeff_abs ((abs_clampR_sub_le R_w (v₁ x) (v₂ x)).trans
      (BoundedContinuousFunction.norm_coe_le_norm (v₁ - v₂) x)) (abs_nonneg _) hΛ
  have ht3 : |((μ (uClamped γ R_w v₁) x s - μ (uClamped γ R_w v₂) x s) / ε ^ 2) *
      clampR R_w (v₂ x)| ≤ (4 * R_w * L_μ / (ε ^ 2 * γ)) * ‖v₁ - v₂‖ := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε),
      abs_of_nonneg (clampR_nonneg R_w (v₂ x))]
    have hmu_b := hμ_lip.trans
      (mul_le_mul_of_nonneg_left (integral_abs_uClamped_sub_le hγ hR v₁ v₂) hLμ)
    calc (|μ (uClamped γ R_w v₁) x s - μ (uClamped γ R_w v₂) x s| / ε ^ 2) * clampR R_w (v₂ x)
          ≤ ((L_μ * ((4 / γ) * ‖v₁ - v₂‖)) / ε ^ 2) * R_w :=
          mul_le_mul (div_le_div_of_nonneg_right hmu_b (sq_nonneg ε))
            (clampR_le hR (v₂ x)) (clampR_nonneg R_w (v₂ x)) (by positivity)
      _ = (4 * R_w * L_μ / (ε ^ 2 * γ)) * ‖v₁ - v₂‖ := by
          field_simp [hε.ne', hγ.ne']
  exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))).trans (by linarith)

/-- Joint space-time continuity of `duhamelIntegrand` along a continuous trajectory `w`. -/
lemma continuous_duhamelIntegrand {T ε γ R_w ρ_min Λ : ℝ}
    {r : ℝ → ℝ} {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 ≤ R_w) (hρ : 0 < ρ_min)
    (hr_cont : ContinuousOn r (Set.Icc 0 T)) (hμ : IsDampingRate μ)
    (w : C(Set.Icc 0 T, ℝ →ᵇ ℝ)) :
    Continuous (fun p : ℝ × Set.Icc 0 T ↦
      duhamelIntegrand ε γ R_w ρ_min Λ r μ (w p.2) p.2.1 p.1) := by
  let repMap : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun v ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v x)
      ((continuous_coshWeight γ).mul (continuous_const.mul
        (continuous_reproductionOp hε (integrable_uClamped hγ hR v))))
      ((128 * kernelExpConst ε γ / (γ ^ 2 * ρ_min)) * R_w ^ 2)
      (fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos γ x).le
          (truncatedRepOp_nonneg hε hρ γ R_w v x))]
        exact coshWeight_mul_truncatedRepOp_le hε hγ hR hρ v x)
  have hrepMap_cont : Continuous repMap := by
    have hKpos := kernelExpConst_pos hε γ
    set C_rep : ℝ := 512 * kernelExpConst ε γ * R_w ^ 2 / (γ ^ 3 * ρ_min ^ 2) +
      128 * kernelExpConst ε γ * R_w / (γ ^ 2 * ρ_min)
    have hC_nn : 0 ≤ C_rep := by positivity
    let K_rep : ℝ≥0 := ⟨C_rep, hC_nn⟩
    refine (LipschitzWith.of_dist_le_mul (K := K_rep) fun v₁ v₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    change ‖repMap v₁ - repMap v₂‖ ≤ C_rep * ‖v₁ - v₂‖
    rw [BoundedContinuousFunction.norm_le (mul_nonneg hC_nn (norm_nonneg _))]
    intro x
    change |coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v₁ x -
        coshWeight γ x * truncatedRepOp ε γ R_w ρ_min v₂ x| ≤ C_rep * ‖v₁ - v₂‖
    rw [← mul_sub, abs_mul, abs_of_pos (coshWeight_pos γ x)]
    exact coshWeight_mul_abs_truncatedRepOp_sub_le hε hγ hR hρ v₁ v₂ x
  have hw_eval := continuous_eval_bcf w.continuous
  have hrep_eval := continuous_eval_bcf (hrepMap_cont.comp w.continuous)
  have hμ_c := hμ.cont hT hγ hR w
  have hr_c : Continuous (fun p : ℝ × Set.Icc 0 T ↦ r p.2.1) :=
    hr_cont.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p ↦ p.2.2
  have hcl_c : Continuous (fun p : ℝ × Set.Icc 0 T ↦ clampR R_w (w p.2 p.1)) :=
    (continuous_clampR R_w).comp hw_eval
  exact (((hr_c.div_const (ε ^ 2)).mul hrep_eval).add
    ((continuous_const.sub (hμ_c.div_const (ε ^ 2))).mul hcl_c)).congr fun p ↦ rfl

/-- Existence, uniqueness, nonnegativity, and right-differentiability of the fixed point of the
truncated Duhamel operator on `[0, T]`. -/
lemma exists_unique_truncated_duhamel {T ε γ R_w ρ_min Λ R_T : ℝ}
    {r : ℝ → ℝ} {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ} {w₀ : ℝ →ᵇ ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 < R_w) (hρ : 0 < ρ_min) (hΛ : 0 < Λ)
    (hr_cont : ContinuousOn r (Set.Icc 0 T))
    (hr_bounds : ∀ s ∈ Set.Icc 0 T, 0 ≤ r s ∧ r s ≤ R_T)
    (hμ : IsDampingRate μ)
    (hμ_cap : ∀ s ∈ Set.Icc 0 T, ∀ x, ∀ v : ℝ →ᵇ ℝ,
      μ (uClamped γ R_w v) x s ≤ ε ^ 2 * Λ)
    (hw₀_nn : ∀ x, 0 ≤ w₀ x) :
    let clampIcc : ℝ → Set.Icc (0 : ℝ) T :=
      fun s ↦ ⟨max 0 (min T s), ⟨le_max_left 0 _, max_le hT.le (min_le_left T s)⟩⟩
    ∃ w : C(Set.Icc 0 T, ℝ →ᵇ ℝ),
      (∀ t : Set.Icc 0 T, ∀ x,
        w t x = Real.exp (-Λ * t.1) * w₀ x +
          ∫ s in (0 : ℝ)..t.1,
            Real.exp (-Λ * (t.1 - s)) *
              duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc s)) s x) ∧
      (∀ t : Set.Icc 0 T, ∀ x, 0 ≤ w t x) ∧
      (∀ x, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ w (clampIcc s) x)
          (-Λ * w (clampIcc t) x +
            duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc t)) t x)
          (Set.Icc 0 T) t) ∧
      (∀ w' : C(Set.Icc 0 T, ℝ →ᵇ ℝ),
        (∀ t : Set.Icc 0 T, ∀ x,
          w' t x = Real.exp (-Λ * t.1) * w₀ x +
            ∫ s in (0 : ℝ)..t.1,
              Real.exp (-Λ * (t.1 - s)) *
                duhamelIntegrand ε γ R_w ρ_min Λ r μ (w' (clampIcc s)) s x) →
        w' = w) := by
  intro clampIcc
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  have hKpos := kernelExpConst_pos hε γ
  obtain ⟨L_μ, hLμ_nn, hμ_lip⟩ := hμ.lip T hT.le
  have hR_T_nn : 0 ≤ R_T := (hr_bounds 0 ⟨le_rfl, hT.le⟩).1.trans (hr_bounds 0 ⟨le_rfl, hT.le⟩).2
  let M_G : ℝ :=
    (R_T / ε ^ 2) * ((128 * kernelExpConst ε γ / (γ ^ 2 * ρ_min)) * R_w ^ 2) + Λ * R_w
  have hMG_nn : 0 ≤ M_G := by positivity
  let L_lip : ℝ :=
    (R_T / ε ^ 2) *
        (512 * kernelExpConst ε γ * R_w ^ 2 / (γ ^ 3 * ρ_min ^ 2) +
          128 * kernelExpConst ε γ * R_w / (γ ^ 2 * ρ_min)) +
      Λ + 4 * R_w * L_μ / (ε ^ 2 * γ)
  have hL_lip_nn : 0 ≤ L_lip := by positivity
  let γB : ℝ := 2 * L_lip + 1
  have hγB_pos : 0 < γB := by positivity
  have hclampIcc_cont : Continuous clampIcc :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclampIcc_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) T), clampIcc s = ⟨s, hs⟩ := fun s hs ↦ by
    ext; exact (max_eq_right (by simpa [min_eq_right hs.2] using hs.1)).trans (min_eq_right hs.2)
  let gFun : C(Set.Icc 0 T, ℝ →ᵇ ℝ) → ℝ → ℝ → ℝ := fun w s x ↦
    Real.exp (Λ * (clampIcc s).1) *
      duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc s)) (clampIcc s).1 x
  have hgFun_cont : ∀ w, Continuous (fun p : ℝ × ℝ ↦ gFun w p.2 p.1) := fun w ↦ by
    have hdu : Continuous (fun p : ℝ × ℝ ↦
        duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc p.2)) (clampIcc p.2).1 p.1) :=
      (continuous_duhamelIntegrand hT.le hε hγ hR.le hρ hr_cont hμ w).comp
        (continuous_fst.prodMk (hclampIcc_cont.comp continuous_snd))
    have hexp_c : Continuous (fun p : ℝ × ℝ ↦ Real.exp (Λ * (clampIcc p.2).1)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_subtype_val.comp (hclampIcc_cont.comp continuous_snd)))
    exact hexp_c.mul hdu
  have hgFun_le : ∀ w s x, |gFun w s x| ≤ Real.exp (Λ * T) * M_G := by
    intro w s x; dsimp only [gFun]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hc := (clampIcc s).2
    have hrb := hr_bounds (clampIcc s).1 hc
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.2 hΛ.le))
      (duhamelIntegrand_le hε hγ hR.le hρ hΛ.le hrb.1 hrb.2
        (hμ.nonneg (integrable_uClamped hγ hR.le _) (uClamped_nonneg γ R_w _) x _ hc.1)
        (hμ_cap _ hc x _)) (abs_nonneg _) (Real.exp_nonneg _)
  let intBCF : C(Set.Icc 0 T, ℝ →ᵇ ℝ) → Set.Icc 0 T → (ℝ →ᵇ ℝ) := fun w t ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ ∫ s in (0 : ℝ)..t.1, gFun w s x)
      (intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ Real.exp (Λ * T) * M_G)
        (fun x ↦ ((hgFun_cont w).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun x ↦ Eventually.of_forall fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact hgFun_le w s x)
        intervalIntegrable_const
        (Eventually.of_forall fun s _ ↦
          (hgFun_cont w).comp (continuous_id.prodMk continuous_const)))
      (Real.exp (Λ * T) * M_G * T)
      (fun x ↦ by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (Λ * T) * M_G)
          fun s _ ↦ ?_).trans ?_
        · rw [Real.norm_eq_abs]; exact hgFun_le w s x
        · rw [sub_zero, abs_of_nonneg t.2.1]
          exact mul_le_mul_of_nonneg_left t.2.2 (by positivity))
  have hintBCF_cont : ∀ w, Continuous (intBCF w) := by
    intro w
    set C_i : ℝ := Real.exp (Λ * T) * M_G
    have hCi_nn : 0 ≤ C_i := by positivity
    let K_i : ℝ≥0 := ⟨C_i, hCi_nn⟩
    refine (LipschitzWith.of_dist_le_mul (K := K_i) fun t₁ t₂ ↦ ?_).continuous
    rw [dist_eq_norm]
    change ‖intBCF w t₁ - intBCF w t₂‖ ≤ C_i * dist t₁ t₂
    rw [BoundedContinuousFunction.norm_le (mul_nonneg hCi_nn dist_nonneg)]
    intro x
    have hcont_s : Continuous (fun s ↦ gFun w s x) :=
      (hgFun_cont w).comp (continuous_const.prodMk continuous_id)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont_s.intervalIntegrable (μ := volume) 0 t₂.1)
      (hcont_s.intervalIntegrable (μ := volume) t₂.1 t₁.1)
    change ‖(∫ s in (0 : ℝ)..t₁.1, gFun w s x) - ∫ s in (0 : ℝ)..t₂.1, gFun w s x‖ ≤
      C_i * dist t₁ t₂
    rw [show (∫ s in (0 : ℝ)..t₁.1, gFun w s x) - ∫ s in (0 : ℝ)..t₂.1, gFun w s x =
      ∫ s in t₂.1..t₁.1, gFun w s x by linarith]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_i) fun s _ ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs]; exact hgFun_le w s x
    · simp [Subtype.dist_eq, Real.dist_eq]
  let phiOp : C(Set.Icc 0 T, ℝ →ᵇ ℝ) → C(Set.Icc 0 T, ℝ →ᵇ ℝ) := fun w ↦
    ⟨fun t ↦ Real.exp (-Λ * t.1) • (w₀ + intBCF w t),
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
        (continuous_const.add (hintBCF_cont w))⟩
  have hphiOp_eval : ∀ (w : C(Set.Icc 0 T, ℝ →ᵇ ℝ)) (t : Set.Icc 0 T) (x : ℝ),
      phiOp w t x = Real.exp (-Λ * t.1) * w₀ x +
        ∫ s in (0 : ℝ)..t.1,
          Real.exp (-Λ * (t.1 - s)) *
            duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc s)) s x := by
    intro w t x
    change Real.exp (-Λ * t.1) * (w₀ x + ∫ s in (0 : ℝ)..t.1, gFun w s x) = _
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hce : (clampIcc s).1 = s :=
      congrArg Subtype.val (hclampIcc_eq s ⟨hs.1, hs.2.trans t.2.2⟩)
    dsimp only [gFun]
    rw [hce, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  let toB : C(Set.Icc 0 T, ℝ →ᵇ ℝ) → C(Set.Icc 0 T, ℝ →ᵇ ℝ) := fun w ↦
    ⟨fun t ↦ Real.exp (-γB * t.1) • w t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul w.continuous⟩
  let fromB : C(Set.Icc 0 T, ℝ →ᵇ ℝ) → C(Set.Icc 0 T, ℝ →ᵇ ℝ) := fun z ↦
    ⟨fun t ↦ Real.exp (γB * t.1) • z t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul z.continuous⟩
  have hfrom_to : ∀ w, fromB (toB w) = w := fun w ↦ by
    ext t x; change Real.exp (γB * t.1) * (Real.exp (-γB * t.1) * w t x) = w t x
    rw [← mul_assoc, ← Real.exp_add, show γB * t.1 + -γB * t.1 = 0 by ring, Real.exp_zero, one_mul]
  let bOp : C(Set.Icc 0 T, ℝ →ᵇ ℝ) → C(Set.Icc 0 T, ℝ →ᵇ ℝ) := fun z ↦ toB (phiOp (fromB z))
  let K_half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hint_duhamel : ∀ (w : C(Set.Icc 0 T, ℝ →ᵇ ℝ)) (t : Set.Icc 0 T) (x : ℝ),
      IntervalIntegrable
        (fun s ↦ Real.exp (-Λ * (t.1 - s)) *
          duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc s)) s x) volume 0 t.1 := by
    intro w t x
    have hc : Continuous (fun s ↦ Real.exp (-Λ * t.1) * gFun w s x) :=
      continuous_const.mul ((hgFun_cont w).comp (continuous_const.prodMk continuous_id))
    refine (hc.intervalIntegrable 0 t.1).congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le t.2.1] at hs
    have hce : (clampIcc s).1 = s :=
      congrArg Subtype.val (hclampIcc_eq s ⟨hs.1.le, hs.2.trans t.2.2⟩)
    dsimp only [gFun]
    rw [hce, ← mul_assoc, ← Real.exp_add, show -Λ * t.1 + Λ * s = -Λ * (t.1 - s) by ring]
  have hcontract : ContractingWith K_half bOp := by
    refine ⟨Subtype.mk_lt_mk.mpr (by norm_num), LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro t
    rw [ContinuousMap.sub_apply,
      BoundedContinuousFunction.norm_le (by positivity : (0 : ℝ) ≤ K_half * dist z₁ z₂)]
    intro x
    change |Real.exp (-γB * t.1) * phiOp (fromB z₁) t x -
      Real.exp (-γB * t.1) * phiOp (fromB z₂) t x| ≤ (1 / 2 : ℝ) * dist z₁ z₂
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), hphiOp_eval, hphiOp_eval,
      add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint_duhamel (fromB z₁) t x) (hint_duhamel (fromB z₂) t x)]
    have hexp_int_eq : ∫ s in (0 : ℝ)..t.1, Real.exp (γB * s) =
        (Real.exp (γB * t.1) - 1) / γB := by
      have hd : ∀ s ∈ Set.uIcc 0 t.1,
          HasDerivAt (fun τ ↦ Real.exp (γB * τ) / γB) (Real.exp (γB * s)) s := fun s _ ↦ by
        have h1 := ((Real.hasDerivAt_exp (γB * s)).comp s
          ((hasDerivAt_id s).const_mul γB)).div_const γB
        refine h1.congr_deriv ?_
        field_simp [hγB_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t.1)]
      simp [sub_div]
    have hdom_int : IntervalIntegrable
        (fun s ↦ (L_lip * dist z₁ z₂) * Real.exp (γB * s)) volume 0 t.1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        _).intervalIntegrable 0 t.1
    have hbound_int :
        |∫ s in (0 : ℝ)..t.1,
          (Real.exp (-Λ * (t.1 - s)) *
              duhamelIntegrand ε γ R_w ρ_min Λ r μ (fromB z₁ (clampIcc s)) s x -
            Real.exp (-Λ * (t.1 - s)) *
              duhamelIntegrand ε γ R_w ρ_min Λ r μ (fromB z₂ (clampIcc s)) s x)| ≤
          ∫ s in (0 : ℝ)..t.1, (L_lip * dist z₁ z₂) * Real.exp (γB * s) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (Eventually.of_forall fun s hs ↦ ?_) hdom_int
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hrb := hr_bounds s hsT
      have hexp1 : Real.exp (-Λ * (t.1 - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2, hΛ])
      have hsub := abs_duhamelIntegrand_sub_le (v₁ := fromB z₁ (clampIcc s))
        (v₂ := fromB z₂ (clampIcc s)) hε hγ hR.le hρ hΛ.le hLμ_nn hrb.1 hrb.2
        (hμ.nonneg (integrable_uClamped hγ hR.le _) (uClamped_nonneg γ R_w _) x s hsT.1)
        (hμ_cap s hsT x _)
        (hμ_lip s hsT x (integrable_uClamped hγ hR.le _) (integrable_uClamped hγ hR.le _)
          (uClamped_nonneg γ R_w _) (uClamped_nonneg γ R_w _))
      have hnorm_fb : ‖fromB z₁ (clampIcc s) - fromB z₂ (clampIcc s)‖ ≤
          Real.exp (γB * s) * dist z₁ z₂ := by
        have hce : (clampIcc s).1 = s := congrArg Subtype.val (hclampIcc_eq s hsT)
        change ‖Real.exp (γB * (clampIcc s).1) • z₁ (clampIcc s) -
          Real.exp (γB * (clampIcc s).1) • z₂ (clampIcc s)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), hce, dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (z₁ - z₂) (clampIcc s))
          (Real.exp_nonneg _)
      calc Real.exp (-Λ * (t.1 - s)) * _ ≤ 1 * (L_lip * (Real.exp (γB * s) * dist z₁ z₂)) :=
            mul_le_mul hexp1 (hsub.trans (mul_le_mul_of_nonneg_left hnorm_fb hL_lip_nn))
              (abs_nonneg _) zero_le_one
        _ = (L_lip * dist z₁ z₂) * Real.exp (γB * s) := by ring
    have hrhs_eval : ∫ s in (0 : ℝ)..t.1, (L_lip * dist z₁ z₂) * Real.exp (γB * s) =
        (L_lip * dist z₁ z₂) * ((Real.exp (γB * t.1) - 1) / γB) := by
      rw [intervalIntegral.integral_const_mul, hexp_int_eq]
    rw [hrhs_eval] at hbound_int
    have hprod_exp : Real.exp (-γB * t.1) * Real.exp (γB * t.1) = 1 := by
      rw [← Real.exp_add, show -γB * t.1 + γB * t.1 = 0 by ring, Real.exp_zero]
    have hstep1 : Real.exp (-γB * t.1) * ((L_lip * dist z₁ z₂) *
        ((Real.exp (γB * t.1) - 1) / γB)) ≤ (L_lip / γB) * dist z₁ z₂ := by
      have hle_e : (Real.exp (γB * t.1) - 1) / γB ≤ Real.exp (γB * t.1) / γB :=
        div_le_div_of_nonneg_right (by linarith) hγB_pos.le
      calc Real.exp (-γB * t.1) * ((L_lip * dist z₁ z₂) * ((Real.exp (γB * t.1) - 1) / γB))
            ≤ Real.exp (-γB * t.1) * ((L_lip * dist z₁ z₂) * (Real.exp (γB * t.1) / γB)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle_e (mul_nonneg hL_lip_nn dist_nonneg))
              (Real.exp_nonneg _)
        _ = (L_lip / γB) * dist z₁ z₂ * (Real.exp (-γB * t.1) * Real.exp (γB * t.1)) := by ring
        _ = (L_lip / γB) * dist z₁ z₂ := by rw [hprod_exp, mul_one]
    have hhalf_le : L_lip / γB ≤ 1 / 2 := by
      rw [div_le_iff₀ hγB_pos]; dsimp [γB]; linarith
    exact (mul_le_mul_of_nonneg_left hbound_int (Real.exp_nonneg _)).trans
      (hstep1.trans (mul_le_mul_of_nonneg_right hhalf_le dist_nonneg))
  let zFix := ContractingWith.fixedPoint bOp hcontract
  have hzFix : bOp zFix = zFix := hcontract.fixedPoint_isFixedPt
  let w := fromB zFix
  have hw_fp : phiOp w = w := by
    calc phiOp w = fromB (toB (phiOp (fromB zFix))) := (hfrom_to _).symm
      _ = fromB (bOp zFix) := rfl
      _ = w := congrArg fromB hzFix
  have hw_eq : ∀ t : Set.Icc 0 T, ∀ x,
      w t x = Real.exp (-Λ * t.1) * w₀ x +
        ∫ s in (0 : ℝ)..t.1,
          Real.exp (-Λ * (t.1 - s)) *
            duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc s)) s x := fun t x ↦ by
    simpa only [hw_fp] using hphiOp_eval w t x
  refine ⟨w, hw_eq, ?_, ?_, ?_⟩
  · intro t x
    rw [hw_eq t x]
    refine add_nonneg (mul_nonneg (Real.exp_nonneg _) (hw₀_nn x))
      (intervalIntegral.integral_nonneg t.2.1 fun s hs ↦ ?_)
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
    exact mul_nonneg (Real.exp_nonneg _)
      (duhamelIntegrand_nonneg hε hρ (hr_bounds s hsT).1 (hμ_cap s hsT x _))
  · intro x t ht
    let g_x : ℝ → ℝ := fun s ↦ duhamelIntegrand ε γ R_w ρ_min Λ r μ (w (clampIcc s)) s x
    have hg_cont : ContinuousOn g_x (Set.Icc 0 T) := by
      have hc : Continuous (fun s : ℝ ↦ Real.exp (-(Λ * s)) * gFun w s x) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          ((hgFun_cont w).comp (continuous_const.prodMk continuous_id))
      refine hc.continuousOn.congr fun s hs ↦ ?_
      have hce : (clampIcc s).1 = s := congrArg Subtype.val (hclampIcc_eq s hs)
      dsimp only [g_x, gFun]
      rw [hce, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hd := hasDerivWithinAt_duhamel_const (y₀ := w₀ x) (Λ := Λ) hT.le hg_cont t ht
    have hcongr : ∀ s ∈ Set.Icc 0 T,
        Real.exp (-Λ * s) * w₀ x + ∫ τ in (0 : ℝ)..s, Real.exp (-Λ * (s - τ)) * g_x τ =
          w (clampIcc s) x := fun s hs ↦ by
      rw [hclampIcc_eq s hs, hw_eq ⟨s, hs⟩ x]
    rw [hcongr t ht] at hd
    exact hd.congr (fun s hs ↦ (hcongr s hs).symm) (hcongr t ht).symm
  · intro w' hw'
    have hphi' : phiOp w' = w' := by
      ext t x; rw [hphiOp_eval, hw' t x]
    have hb' : bOp (toB w') = toB w' := by
      dsimp only [bOp]; rw [hfrom_to, hphi']
    have heq_z : toB w' = zFix := hcontract.fixedPoint_unique hb'
    calc w' = fromB (toB w') := (hfrom_to w').symm
      _ = w := congrArg fromB heq_z

/-- Mass conservation for the unnormalized sexual reproduction operator `infinitesimalOp`. -/
private lemma integral_infinitesimalOp {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hu : Integrable u) (hρ : ∫ z, u z ≠ 0) :
    ∫ x, infinitesimalOp ε u x = ∫ z, u z := by
  have hq : Integrable (fun y ↦ u y / ∫ z, u z) := hu.div_const _
  have hq1 : ∫ y, u y / ∫ z, u z = 1 := by rw [integral_div, div_self hρ]
  simp_rw [infinitesimalOp_eq_mul_reproductionOp_div hρ ε]
  rw [integral_const_mul, integral_reproductionOp_eq_one hε hq hq1, mul_one]

/-- Dominated Fubini differentiation under the integral sign on `[0, τ]`. -/
lemma hasDerivWithinAt_weighted_integral {τ : ℝ} (hτ : 0 < τ)
    {ψ g : ℝ → ℝ} {u F : ℝ → ℝ → ℝ}
    (hψ : Continuous ψ) (hg : Integrable g)
    (hu_cont : ∀ x, ContinuousOn (fun s ↦ u s x) (Set.Icc 0 τ))
    (hu_deriv : ∀ x, ∀ s ∈ Set.Ico 0 τ, HasDerivWithinAt (fun t ↦ u t x) (F s x) (Set.Ici 0) s)
    (hF_cont : Continuous (fun p : ℝ × Set.Icc 0 τ ↦ F p.2.1 p.1))
    (hdom : ∀ (s : Set.Icc 0 τ) (x : ℝ), |ψ x * F s.1 x| ≤ g x)
    (hu0_int : Integrable (fun x ↦ ψ x * u 0 x)) :
    (∀ t ∈ Set.Icc 0 τ, Integrable (fun x ↦ ψ x * u t x)) ∧
    ContinuousOn (fun t ↦ ∫ x, ψ x * u t x) (Set.Icc 0 τ) ∧
    (∀ t ∈ Set.Ico 0 τ,
      HasDerivWithinAt (fun s ↦ ∫ x, ψ x * u s x) (∫ x, ψ x * F t x) (Set.Ici 0) t) := by
  let clampτ : ℝ → Set.Icc 0 τ :=
    fun s ↦ ⟨max 0 (min τ s), ⟨le_max_left 0 _, max_le hτ.le (min_le_left τ s)⟩⟩
  have hclampτ_cont : Continuous clampτ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclampτ_eq : ∀ s (hs : s ∈ Set.Icc 0 τ), clampτ s = ⟨s, hs⟩ := fun s hs ↦ by
    ext; exact (max_eq_right (by simpa [min_eq_right hs.2] using hs.1)).trans (min_eq_right hs.2)
  have hψF_cont : Continuous (fun p : ℝ × Set.Icc 0 τ ↦ ψ p.1 * F p.2.1 p.1) :=
    (hψ.comp continuous_fst).mul hF_cont
  let H_sub : Set.Icc 0 τ → ℝ := fun s ↦ ∫ x, ψ x * F s.1 x
  have hH_sub_cont : Continuous H_sub :=
    MeasureTheory.continuous_of_dominated
      (fun s ↦ (hψF_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdom s x)
      hg
      (Eventually.of_forall fun x ↦ hψF_cont.comp (continuous_const.prodMk continuous_id))
  let K : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * F (clampτ p.2).1 p.1
  have hK_cont : Continuous K :=
    hψF_cont.comp (continuous_fst.prodMk (hclampτ_cont.comp continuous_snd))
  have hpt : ∀ (t : Set.Icc 0 τ) (x : ℝ),
      ψ x * u t.1 x = ψ x * u 0 x + ∫ s in (0 : ℝ)..t.1, K (x, s) := by
    intro t x
    have hf_cont : ContinuousOn (fun s ↦ ψ x * u s x) (Set.uIcc 0 t.1) := by
      rw [Set.uIcc_of_le t.2.1]
      exact continuousOn_const.mul ((hu_cont x).mono (Set.Icc_subset_Icc_right t.2.2))
    have hf_deriv : ∀ s ∈ Set.Ioo (min 0 t.1) (max 0 t.1),
        HasDerivWithinAt (fun r ↦ ψ x * u r x) (K (x, s)) (Set.Ioi s) s := by
      intro s hs
      rw [min_eq_left t.2.1, max_eq_right t.2.1] at hs
      have hs_Ico : s ∈ Set.Ico 0 τ := ⟨hs.1.le, hs.2.trans_le t.2.2⟩
      have hce : (clampτ s).1 = s := congrArg Subtype.val (hclampτ_eq s ⟨hs.1.le, hs_Ico.2.le⟩)
      dsimp only [K]; rw [hce]
      exact ((hu_deriv x s hs_Ico).mono fun r hr ↦ (hs.1.trans hr).le).const_mul (ψ x)
    have hf'_int : IntervalIntegrable (fun s ↦ K (x, s)) volume 0 t.1 :=
      (hK_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 t.1
    linarith [intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont hf_deriv hf'_int]
  have hK_prod : ∀ t : Set.Icc 0 τ,
      Integrable K (volume.prod (volume.restrict (Set.Ioc 0 t.1))) := by
    intro t
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t.1)) := ⟨by simp⟩
    refine (hg.mul_prod (integrable_const (1 : ℝ))).mono' hK_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, mul_one]; exact hdom (clampτ p.2) p.1
  have hu_int : ∀ t ∈ Set.Icc 0 τ, Integrable (fun x ↦ ψ x * u t x) := by
    intro t ht
    refine (hu0_int.add (hK_prod ⟨t, ht⟩).integral_prod_left).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← intervalIntegral.integral_of_le ht.1]
    exact (hpt ⟨t, ht⟩ x).symm
  let H_ext : ℝ → ℝ := H_sub ∘ clampτ
  have hH_ext_cont : Continuous H_ext := hH_sub_cont.comp hclampτ_cont
  let Φ : ℝ → ℝ := fun t ↦ (∫ x, ψ x * u 0 x) + ∫ s in (0 : ℝ)..t, H_ext s
  have hΦ_eq : ∀ t ∈ Set.Icc 0 τ, ∫ x, ψ x * u t x = Φ t := by
    intro t ht
    have heq_x : (fun x ↦ ψ x * u t x) =
        fun x ↦ ψ x * u 0 x + ∫ s, K (x, s) ∂(volume.restrict (Set.Ioc 0 t)) := by
      ext x; rw [← intervalIntegral.integral_of_le ht.1]; exact hpt ⟨t, ht⟩ x
    rw [heq_x, integral_add hu0_int (hK_prod ⟨t, ht⟩).integral_prod_left,
      ← integral_prod K (hK_prod ⟨t, ht⟩), integral_prod_symm K (hK_prod ⟨t, ht⟩),
      ← intervalIntegral.integral_of_le ht.1]
    rfl
  have hΦ_deriv : ∀ t, HasDerivAt Φ (H_ext t) t := fun t ↦
    (hH_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (∫ x, ψ x * u 0 x)
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ_deriv t).continuousAt
  refine ⟨hu_int, hΦ_cont.continuousOn.congr fun t ht ↦ hΦ_eq t ht, fun t ht ↦ ?_⟩
  have hIt : t ∈ Set.Icc 0 τ := ⟨ht.1, ht.2.le⟩
  have hd_Icc : HasDerivWithinAt (fun s ↦ ∫ x, ψ x * u s x) (H_ext t) (Set.Icc 0 τ) t :=
    (hΦ_deriv t).hasDerivWithinAt.congr (fun s hs ↦ hΦ_eq s hs) (hΦ_eq t hIt)
  have hHt : H_ext t = ∫ x, ψ x * F t x := by
    dsimp only [H_ext, Function.comp_apply, H_sub]
    rw [hclampτ_eq t hIt]
  rw [hHt] at hd_Icc
  exact hasDerivWithinAt_Ici_of_Icc ht hd_Icc

/-- Global integrability of `(coshWeight γ y)⁻¹` on `ℝ` for `0 < γ`. -/
lemma integrable_inv_coshWeight {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun y : ℝ ↦ (coshWeight γ y)⁻¹) := by
  refine ((TauCeti.integrable_exp_neg_mul_abs hγ).const_mul 2).mono'
    (continuous_inv_coshWeight γ).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (coshWeight_pos γ y).le)]
  simpa [neg_mul] using inv_coshWeight_le γ y

/-- Uniqueness of classical positive-mass exponentially-decaying solutions to the
trait-structured integro-differential equation on `[0, T]`. -/
lemma duhamel_solution_unique_on_Icc {T ε β₀ : ℝ}
    {r : ℝ → ℝ} {μ : (ℝ → ℝ) → ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hβ₀ : 0 < β₀)
    (hr_cont : ContinuousOn r (Set.Icc 0 T)) (hr_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ r t)
    (hμ : IsDampingRate μ)
    (hu₁_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ u₁ x t)
    (hu₁_bd : ∃ M₁ ≥ 0, ∀ x, ∀ t ∈ Set.Icc 0 T, coshWeight β₀ x * u₁ x t ≤ M₁)
    (hu₁_pos : ∃ ρ₁ > 0, ∀ t ∈ Set.Icc 0 T, ρ₁ ≤ ∫ y, u₁ y t)
    (hu₁_cont_x : ∀ t ∈ Set.Icc 0 T, Continuous (fun x ↦ u₁ x t))
    (hu₁_cont_u : ContinuousOn (Function.uncurry u₁) (Set.univ ×ˢ Set.Icc 0 T))
    (hu₁_deriv : ∀ x, ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun s ↦ u₁ x s)
        ((r t * infinitesimalOp ε (fun y ↦ u₁ y t) x -
          μ (fun y ↦ u₁ y t) x t * u₁ x t) / ε ^ 2) (Set.Ici 0) t)
    (hu₂_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ u₂ x t)
    (hu₂_bd : ∃ M₂ ≥ 0, ∀ x, ∀ t ∈ Set.Icc 0 T, coshWeight β₀ x * u₂ x t ≤ M₂)
    (hu₂_pos : ∃ ρ₂ > 0, ∀ t ∈ Set.Icc 0 T, ρ₂ ≤ ∫ y, u₂ y t)
    (hu₂_cont_x : ∀ t ∈ Set.Icc 0 T, Continuous (fun x ↦ u₂ x t))
    (hu₂_cont_u : ContinuousOn (Function.uncurry u₂) (Set.univ ×ˢ Set.Icc 0 T))
    (hu₂_deriv : ∀ x, ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun s ↦ u₂ x s)
        ((r t * infinitesimalOp ε (fun y ↦ u₂ y t) x -
          μ (fun y ↦ u₂ y t) x t * u₂ x t) / ε ^ 2) (Set.Ici 0) t)
    (hu₀ : ∀ x, u₁ x 0 = u₂ x 0) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, u₁ x t = u₂ x t := by
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hu₁_bd
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hu₂_bd
  obtain ⟨ρ₁, hρ₁, hP₁⟩ := hu₁_pos
  obtain ⟨ρ₂, hρ₂, hP₂⟩ := hu₂_pos
  let α : ℝ := β₀ / 2
  have hα : 0 < α := half_pos hβ₀
  have h2α : 2 * α = β₀ := by dsimp [α]; ring
  obtain ⟨M_r, hMr⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
  let R_T : ℝ := max M_r 0
  have hr_bounds : ∀ s ∈ Set.Icc 0 T, 0 ≤ r s ∧ r s ≤ R_T := fun s hs ↦
    ⟨hr_nn s hs, (le_abs_self (r s)).trans ((hMr s hs).trans (le_max_left _ _))⟩
  let R_w : ℝ := max (2 * M₁) (2 * M₂) + 1
  have hRw_pos : 0 < R_w := by positivity
  let ρ_min : ℝ := min ρ₁ ρ₂
  have hρ_min : 0 < ρ_min := lt_min hρ₁ hρ₂
  let B_cap : ℝ := ∫ y, R_w * (coshWeight α y)⁻¹
  have hBcap_nn : 0 ≤ B_cap :=
    integral_nonneg fun y ↦ mul_nonneg hRw_pos.le (inv_nonneg.mpr (coshWeight_pos α y).le)
  obtain ⟨M_cap, hMcap_nn, hMcap_bdd⟩ := hμ.bdd T hT.le B_cap hBcap_nn
  let Λ : ℝ := M_cap / ε ^ 2 + 1
  have hΛ_pos : 0 < Λ := by positivity
  have hμ_cap : ∀ s ∈ Set.Icc 0 T, ∀ x, ∀ v : ℝ →ᵇ ℝ,
      μ (uClamped α R_w v) x s ≤ ε ^ 2 * Λ := by
    intro s hs x v
    have hint_le : ∫ y, uClamped α R_w v y ≤ B_cap := by
      refine integral_mono (integrable_uClamped hα hRw_pos.le v)
        ((integrable_inv_coshWeight hα).const_mul R_w) fun y ↦ ?_
      rw [uClamped_apply, mul_comm]
      exact mul_le_mul_of_nonneg_right (clampR_le hRw_pos.le _)
        (inv_nonneg.mpr (coshWeight_pos α y).le)
    have hle := hMcap_bdd s hs x (integrable_uClamped hα hRw_pos.le v)
      (uClamped_nonneg α R_w v) hint_le
    have hε_eq : ε ^ 2 * Λ = M_cap + ε ^ 2 := by dsimp [Λ]; field_simp [hε.ne']
    linarith [sq_pos_of_pos hε]
  let clampIcc : ℝ → Set.Icc (0 : ℝ) T :=
    fun s ↦ ⟨max 0 (min T s), ⟨le_max_left 0 _, max_le hT.le (min_le_left T s)⟩⟩
  have hclampIcc_cont : Continuous clampIcc :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclampIcc_eq : ∀ s (hs : s ∈ Set.Icc 0 T), clampIcc s = ⟨s, hs⟩ := fun s hs ↦ by
    ext; exact (max_eq_right (by simpa [min_eq_right hs.2] using hs.1)).trans (min_eq_right hs.2)
  have hpack : ∀ (u : ℝ → ℝ → ℝ) (M ρ : ℝ),
      0 ≤ M → 2 * M ≤ R_w - 1 → ρ_min ≤ ρ →
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ u x t) →
      (∀ x, ∀ t ∈ Set.Icc 0 T, coshWeight β₀ x * u x t ≤ M) →
      (∀ t ∈ Set.Icc 0 T, ρ ≤ ∫ y, u y t) →
      (∀ t ∈ Set.Icc 0 T, Continuous (fun x ↦ u x t)) →
      ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) →
      (∀ x, ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun s ↦ u x s)
          ((r t * infinitesimalOp ε (fun y ↦ u y t) x -
            μ (fun y ↦ u y t) x t * u x t) / ε ^ 2) (Set.Ici 0) t) →
      ∃ w : C(Set.Icc 0 T, ℝ →ᵇ ℝ),
        (∀ (t : Set.Icc 0 T) (x : ℝ), w t x = coshWeight α x * u x t.1) ∧
        (∀ (t : Set.Icc 0 T) (x : ℝ),
          w t x = Real.exp (-Λ * t.1) * (coshWeight α x * u x 0) +
            ∫ s in (0 : ℝ)..t.1,
              Real.exp (-Λ * (t.1 - s)) *
                duhamelIntegrand ε α R_w ρ_min Λ r μ (w (clampIcc s)) s x) := by
    intro u M ρ hM_nn hM_le hρ_ge hu_nn hu_M hu_P hu_cx hu_cu hu_d
    have hu_α : ∀ x, ∀ t ∈ Set.Icc 0 T, coshWeight α x * u x t ≤ 2 * M * Real.exp (-α * |x|) := by
      intro x t ht
      have hu_le : u x t ≤ M * (2 * Real.exp (-β₀ * |x|)) := by
        calc u x t = (coshWeight β₀ x * u x t) * (coshWeight β₀ x)⁻¹ := by
              rw [mul_comm (coshWeight β₀ x),
                mul_inv_cancel_right₀ (coshWeight_pos β₀ x).ne' (u x t)]
          _ ≤ M * (2 * Real.exp (-β₀ * |x|)) :=
              mul_le_mul (hu_M x t ht) (inv_coshWeight_le β₀ x)
                (inv_nonneg.mpr (coshWeight_pos β₀ x).le) hM_nn
      calc coshWeight α x * u x t
            ≤ Real.exp (α * |x|) * (M * (2 * Real.exp (-β₀ * |x|))) :=
            mul_le_mul (coshWeight_le_exp_abs hα.le x) hu_le (hu_nn x t ht) (Real.exp_nonneg _)
        _ = 2 * M * (Real.exp (α * |x|) * Real.exp (-β₀ * |x|)) := by ring
        _ = 2 * M * Real.exp (-α * |x|) := by
            rw [← Real.exp_add]; congr 2; dsimp [α]; ring
    have hu_2M : ∀ (t : Set.Icc 0 T) (x : ℝ), ‖coshWeight α x * u x t.1‖ ≤ 2 * M := by
      intro t x
      rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_pos α x).le (hu_nn x t.1 t.2))]
      refine (hu_α x t.1 t.2).trans ?_
      calc 2 * M * Real.exp (-α * |x|) ≤ 2 * M * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x]))
              (by positivity)
        _ = 2 * M := mul_one _
    let wRaw : Set.Icc 0 T → (ℝ →ᵇ ℝ) := fun t ↦
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ coshWeight α x * u x t.1) ((continuous_coshWeight α).mul (hu_cx t.1 t.2))
        (2 * M) (hu_2M t)
    have hwRaw_cont : Continuous wRaw := by
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [Metric.continuousAt_iff]
      intro δ hδ
      have htend :
          Filter.Tendsto (fun r : ℝ ↦ 2 * M * Real.exp (-α * r)) Filter.atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (2 * M)
      obtain ⟨R₀, hR₀⟩ := (htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).exists
      set R := max R₀ 1
      have hbox_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coshWeight α p.1 * u p.1 p.2)
          (Set.Icc (-R) R ×ˢ Set.Icc 0 T) :=
        ((continuous_coshWeight α).comp continuous_fst).continuousOn.mul
          (hu_cu.mono (Set.prod_mono_left (Set.subset_univ _)))
      have hbox_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        hbox_cont
      obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hbox_uc (δ / 3) (by positivity)
      refine ⟨η, hη_pos, fun t ht ↦ ?_⟩
      rw [dist_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity : (0 : ℝ) ≤ 2 * δ / 3)).mpr
        (fun x ↦ ?_) |>.trans_lt (by linarith)
      change |coshWeight α x * u x t.1 - coshWeight α x * u x t₀.1| ≤ 2 * δ / 3
      rcases le_or_gt |x| R with hxR | hxR
      · have hx_mem : x ∈ Set.Icc (-R) R := abs_le.mp hxR
        have hd_prod : dist (x, t.1) (x, t₀.1) < η := by
          simpa [Prod.dist_eq, Subtype.dist_eq] using ht
        have hclose := hη (x, t.1) ⟨hx_mem, t.2⟩ (x, t₀.1) ⟨hx_mem, t₀.2⟩ hd_prod
        rw [Real.dist_eq] at hclose
        exact hclose.le.trans (by linarith)
      · have hexp_le : 2 * M * Real.exp (-α * |x|) ≤ δ / 4 := by
          have hle1 : 2 * M * Real.exp (-α * |x|) ≤ 2 * M * Real.exp (-α * R₀) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [le_max_left R₀ 1]))
              (by positivity)
          exact hle1.trans hR₀.le
        have h1 : |coshWeight α x * u x t.1| ≤ δ / 4 := by
          rw [abs_of_nonneg (mul_nonneg (coshWeight_pos α x).le (hu_nn x t.1 t.2))]
          exact (hu_α x t.1 t.2).trans hexp_le
        have h2 : |coshWeight α x * u x t₀.1| ≤ δ / 4 := by
          rw [abs_of_nonneg (mul_nonneg (coshWeight_pos α x).le (hu_nn x t₀.1 t₀.2))]
          exact (hu_α x t₀.1 t₀.2).trans hexp_le
        exact (abs_sub _ _).trans (by linarith)
    let w : C(Set.Icc 0 T, ℝ →ᵇ ℝ) := ⟨wRaw, hwRaw_cont⟩
    have hw_eval : ∀ (t : Set.Icc 0 T) (x : ℝ), w t x = coshWeight α x * u x t.1 := fun _ _ ↦ rfl
    have hu_int : ∀ s ∈ Set.Icc 0 T, Integrable (fun y ↦ u y s) := by
      intro s hs
      simpa using integrable_abs_pow_mul_of_exp_decay (hu_cx s hs).aestronglyMeasurable
        (fun y ↦ hu_nn y s hs) hβ₀ (fun y ↦ by
          calc u y s = (coshWeight β₀ y * u y s) * (coshWeight β₀ y)⁻¹ := by
                rw [mul_comm (coshWeight β₀ y),
                  mul_inv_cancel_right₀ (coshWeight_pos β₀ y).ne' (u y s)]
            _ ≤ M * (2 * Real.exp (-β₀ * |y|)) :=
                mul_le_mul (hu_M y s hs) (inv_coshWeight_le β₀ y)
                  (inv_nonneg.mpr (coshWeight_pos β₀ y).le) hM_nn
            _ = (2 * M) * Real.exp (-β₀ * |y|) := by ring) 0
    have hunclamp : ∀ s ∈ Set.Icc 0 T, uClamped α R_w (w (clampIcc s)) = fun x ↦ u x s := by
      intro s hs; ext x
      rw [uClamped_apply, hclampIcc_eq s hs, hw_eval ⟨s, hs⟩ x,
        clampR_eq_self (mul_nonneg (coshWeight_pos α x).le (hu_nn x s hs))
          ((hu_2M ⟨s, hs⟩ x).trans' (le_abs_self _) |>.trans (by linarith)),
        inv_mul_cancel_left₀ (coshWeight_pos α x).ne']
    have htrunc : ∀ s ∈ Set.Icc 0 T, ∀ x,
        truncatedRepOp ε α R_w ρ_min (w (clampIcc s)) x =
          infinitesimalOp ε (fun y ↦ u y s) x := by
      intro s hs x
      rw [truncatedRepOp_apply, hunclamp s hs, max_eq_right (hρ_ge.trans (hu_P s hs)),
        infinitesimalOp_apply]
    refine ⟨w, hw_eval, fun t x ↦ ?_⟩
    let f : ℝ → ℝ := fun s ↦ w (clampIcc s) x
    let g : ℝ → ℝ := fun s ↦ duhamelIntegrand ε α R_w ρ_min Λ r μ (w (clampIcc s)) s x
    have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
      ((continuous_eval_bcf w.continuous).comp
        (continuous_const.prodMk hclampIcc_cont)).continuousOn
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      have hc := (continuous_duhamelIntegrand (Λ := Λ) hT.le hε hα hRw_pos.le hρ_min
        hr_cont hμ w).comp ((continuous_const (y := x)).prodMk hclampIcc_cont)
      refine hc.continuousOn.congr fun s hs ↦ ?_
      dsimp only [g, Function.comp_apply]; rw [hclampIcc_eq s hs]
    have hf_deriv : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt f
          (coshWeight α x * ((r s * infinitesimalOp ε (fun y ↦ u y s) x -
            μ (fun y ↦ u y s) x s * u x s) / ε ^ 2)) (Set.Ici 0) s := by
      intro s hs
      have hd1 := ((hu_d x s hs).const_mul (coshWeight α x)).mono
        (Set.Icc_subset_Ici_self (a := T) (b := 0))
      have hd2 : HasDerivWithinAt f
          (coshWeight α x * ((r s * infinitesimalOp ε (fun y ↦ u y s) x -
            μ (fun y ↦ u y s) x s * u x s) / ε ^ 2)) (Set.Icc 0 T) s := by
        refine hd1.congr (fun τ hτ ↦ ?_) ?_
        · dsimp only [f]; rw [hclampIcc_eq τ hτ, hw_eval ⟨τ, hτ⟩ x]
        · dsimp only [f]; rw [hclampIcc_eq s ⟨hs.1, hs.2.le⟩, hw_eval ⟨s, ⟨hs.1, hs.2.le⟩⟩ x]
      exact hasDerivWithinAt_Ici_of_Icc hs hd2
    have hode : ∀ s ∈ Set.Ico 0 T,
        coshWeight α x * ((r s * infinitesimalOp ε (fun y ↦ u y s) x -
          μ (fun y ↦ u y s) x s * u x s) / ε ^ 2) + Λ * f s = g s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
      dsimp only [f, g]
      rw [duhamelIntegrand_apply, htrunc s hsIcc x, hunclamp s hsIcc, hclampIcc_eq s hsIcc,
        hw_eval ⟨s, hsIcc⟩ x, clampR_eq_self (mul_nonneg (coshWeight_pos α x).le (hu_nn x s hsIcc))
          ((hu_2M ⟨s, hsIcc⟩ x).trans' (le_abs_self _) |>.trans (by linarith))]
      field_simp [hε.ne']; ring
    have hduh := eq_duhamel_const_of_hasDerivWithinAt_Ici hT.le hf_cont hg_cont hf_deriv hode t.2
    have hf_t : f t.1 = w t x := by dsimp only [f]; rw [hclampIcc_eq t.1 t.2]
    have hf_0 : f 0 = coshWeight α x * u x 0 := by
      dsimp only [f]; rw [hclampIcc_eq 0 ⟨le_rfl, hT.le⟩, hw_eval]
    rw [hf_t, hf_0] at hduh
    rw [hduh, mul_comm (coshWeight α x * u x 0)]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  obtain ⟨w₁, hw₁_eval, hw₁_fp⟩ := hpack u₁ M₁ ρ₁ hM₁_nn
    (by dsimp [R_w]; linarith [le_max_left (2 * M₁) (2 * M₂)])
    (min_le_left _ _) hu₁_nn hM₁ hP₁ hu₁_cont_x hu₁_cont_u hu₁_deriv
  obtain ⟨w₂, hw₂_eval, hw₂_fp⟩ := hpack u₂ M₂ ρ₂ hM₂_nn
    (by dsimp [R_w]; linarith [le_max_right (2 * M₁) (2 * M₂)])
    (min_le_right _ _) hu₂_nn hM₂ hP₂ hu₂_cont_x hu₂_cont_u hu₂_deriv
  let w₀ : ℝ →ᵇ ℝ := w₁ ⟨0, ⟨le_rfl, hT.le⟩⟩
  have hw₀_nn : ∀ x, 0 ≤ w₀ x := fun x ↦ by
    rw [hw₁_eval]; exact mul_nonneg (coshWeight_pos α x).le (hu₁_nn x 0 ⟨le_rfl, hT.le⟩)
  obtain ⟨w_fix, _, _, _, hw_uniq⟩ := exists_unique_truncated_duhamel hT hε hα hRw_pos hρ_min
    hΛ_pos hr_cont hr_bounds hμ hμ_cap hw₀_nn
  have hw₁_eq : w₁ = w_fix := hw_uniq w₁ fun t x ↦ by
    have h0 : w₀ x = coshWeight α x * u₁ x 0 := hw₁_eval ⟨0, ⟨le_rfl, hT.le⟩⟩ x
    rw [h0]; exact hw₁_fp t x
  have hw₂_eq : w₂ = w_fix := hw_uniq w₂ fun t x ↦ by
    have h0 : w₀ x = coshWeight α x * u₂ x 0 := by
      rw [hw₁_eval ⟨0, ⟨le_rfl, hT.le⟩⟩ x, hu₀ x]
    rw [h0]; exact hw₂_fp t x
  intro x t ht
  have heq : coshWeight α x * u₁ x t = coshWeight α x * u₂ x t := by
    rw [← hw₁_eval ⟨t, ht⟩ x, ← hw₂_eval ⟨t, ht⟩ x, hw₁_eq, hw₂_eq]
  exact mul_left_cancel₀ (coshWeight_pos α x).ne' heq

end Papers.arxiv_2501_07379
