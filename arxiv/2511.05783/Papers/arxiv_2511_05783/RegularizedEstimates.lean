module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Papers.arxiv_2511_05783.CompatibleInitialData
public import Papers.arxiv_2511_05783.Definitions
public import Papers.arxiv_2511_05783.InteriorSchauder
public import Papers.arxiv_2511_05783.PeriodicHolderReflection
public import Papers.arxiv_2511_05783.RegularizedInitialData
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2511_05783.MaximumPrinciple
import Papers.arxiv_2511_05783.ParabolicLimitTools
import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction
import TauCeti.Analysis.PDE.Parabolic.Holder.Solvability
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder

/-!
# Global Regularized Solutions and Uniform A Priori Estimates

This module constructs the global-in-time classical solutions `v^ε` (`regSolOn`, `regGaugeSol`),
`u^ε` (`regCylSol`), and `y^ε` (`regSol`) of the regularized non-cylindrical parabolic problem for
`ε ∈ (0, 1]`, and establishes all uniform-in-`ε` a priori estimates required to pass to the limit
`ε → 0⁺`: positivity and linear right-boundary barrier, time-Lipschitz and time-derivative bounds,
uniform flux bound `|a_ε y_ξ^ε| ≤ F`, spatial `(1 - α)`-Hölder equicontinuity, global uniform
equicontinuity of `u^ε` on `[0, 1] × [0, T]`, and interior pointwise `C^{2,1}` and parabolic
`1/2`-Hölder equicontinuity bounds on `[a, b] × [t₁, T]` via `InteriorSchauder`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05783

open Filter Real Set Topology TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal

/-! ### Elementary Moving-Boundary and Gauge Continuity Helpers -/

private theorem continuousOn_movingBoundary {L₀ k γ : ℝ} (hk : 0 < k) :
    ContinuousOn (movingBoundary L₀ k γ) (Ici 0) :=
  fun _ ht ↦ (differentiableAt_movingBoundary hk ht).continuousAt.continuousWithinAt

private theorem monotoneOn_movingBoundary {L₀ k γ : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    MonotoneOn (movingBoundary L₀ k γ) (Ici 0) := fun t₁ ht₁ _ _ h12 ↦ by
  have : 0 ≤ t₁ := ht₁
  rw [movingBoundary_def, movingBoundary_def]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by nlinarith) (by nlinarith) hγ.le) hL₀.le

private theorem continuousOn_gaugeFactor_and_dx {α L₀ k γ ε : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactor α L₀ k γ ε p.1 p.2) (univ ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactorDx α L₀ k γ ε p.1 p.2) (univ ×ˢ Ici 0) := by
  set D : Set (ℝ × ℝ) := univ ×ˢ Ici 0
  have hl_c : ContinuousOn (fun p : ℝ × ℝ ↦ movingBoundary L₀ k γ p.2) D :=
    (continuousOn_movingBoundary hk).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hl_p : ∀ p ∈ D, 0 < movingBoundary L₀ k γ p.2 := fun _ hp ↦ movingBoundary_pos hL₀ hk hp.2
  have hr_c : ContinuousOn (fun p : ℝ × ℝ ↦ ε / movingBoundary L₀ k γ p.2) D :=
    continuousOn_const.div hl_c fun p hp ↦ (hl_p p hp).ne'
  have hr_p : ∀ p ∈ D, 0 < ε / movingBoundary L₀ k γ p.2 := fun p hp ↦ div_pos hε (hl_p p hp)
  have hS_c : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 + (ε / movingBoundary L₀ k γ p.2) ^ 2) D :=
    (continuous_fst.pow 2).continuousOn.add (hr_c.pow 2)
  have hS_p : ∀ p ∈ D, 0 < p.1 ^ 2 + (ε / movingBoundary L₀ k γ p.2) ^ 2 := fun p hp ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hr_p p hp))
  have hp_c : ContinuousOn (fun p : ℝ × ℝ ↦ (movingBoundary L₀ k γ p.2) ^ (α - 2)) D :=
    hl_c.rpow_const fun p hp ↦ Or.inl (hl_p p hp).ne'
  have hq_c : ContinuousOn (fun p : ℝ × ℝ ↦ k * γ / (1 + k * p.2)) D :=
    continuousOn_const.div (continuous_const.add (continuous_const.mul continuous_snd)).continuousOn
      fun p hp ↦ by have : 0 ≤ p.2 := hp.2; linarith [mul_nonneg hk.le this]
  have hcoeff : ContinuousOn (fun p : ℝ × ℝ ↦
      -((k * γ / (1 + k * p.2)) / (2 * (2 - α) * (movingBoundary L₀ k γ p.2) ^ (α - 2)))) D := by
    by_cases h2α : 2 - α = 0
    · simp only [h2α, mul_zero, zero_mul, div_zero, neg_zero]; exact continuousOn_const
    · exact (hq_c.div (continuousOn_const.mul hp_c) fun p hp ↦
        mul_ne_zero (mul_ne_zero two_ne_zero h2α) (rpow_pos_of_pos (hl_p p hp) _).ne').neg
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactor α L₀ k γ ε p.1 p.2) D :=
    ((hS_c.rpow_const (p := -α / 4) fun p hp ↦ Or.inl (hS_p p hp).ne').mul
      (Real.continuous_exp.comp_continuousOn (hcoeff.mul
        ((hS_c.rpow_const (p := 1 - α / 2) fun p hp ↦ Or.inl (hS_p p hp).ne').sub
          (hr_c.rpow_const (p := 2 - α) fun p hp ↦ Or.inl (hr_p p hp).ne'))))).congr
      fun _ _ ↦ by simp [gaugeFactor_apply]
  have ht1 := ((continuousOn_const (c := -α)).mul continuous_fst.continuousOn).div
    ((continuousOn_const (c := (2 : ℝ))).mul hS_c) fun p hp ↦
      mul_ne_zero two_ne_zero (hS_p p hp).ne'
  have ht2 := ((hq_c.div ((continuousOn_const (c := (2 : ℝ))).mul hp_c) fun p hp ↦
    mul_ne_zero two_ne_zero (rpow_pos_of_pos (hl_p p hp) _).ne').mul
      continuous_fst.continuousOn).mul
    (hS_c.rpow_const (p := -α / 2) fun p hp ↦ Or.inl (hS_p p hp).ne')
  exact ⟨hg, ((ht1.sub ht2).mul hg).congr fun _ _ ↦ by simp [gaugeFactorDx_apply]⟩

private theorem gaugeA_isBoundedLipschitz {α L₀ k γ ε T : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    (hε : 0 < ε) : IsBoundedLipschitzOnUnit T (gaugeA α L₀ k γ ε) :=
  let ⟨M, hM, L, hL, hbdd, hlip⟩ := gaugeA_bounded_lipschitz (α := α) (γ := γ) (T := T) hL₀ hk hε
  (isBoundedLipschitzOnUnit_iff T (gaugeA α L₀ k γ ε)).mpr ⟨M, L, hM, hL, hbdd, hlip⟩

private theorem gaugeC_isBoundedLipschitz {α L₀ k γ ε T : ℝ} (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hε : 0 < ε) : IsBoundedLipschitzOnUnit T (gaugeC α L₀ k γ ε) :=
  let ⟨M, hM, L, hL, hbdd, hlip⟩ := gaugeC_bounded_lipschitz (γ := γ) (T := T) hα1 hL₀ hk hε
  (isBoundedLipschitzOnUnit_iff T (gaugeC α L₀ k γ ε)).mpr ⟨M, L, hM, hL, hbdd, hlip⟩

/-! ### Part 1: Global Regularized Solutions -/

/-- The regularized gauge-transformed solution `v^ε` on `[0, T]` constructed via odd/even periodic
reflection and whole-space parabolic Schauder solvability. -/
noncomputable def regSolOn {α L₀ k γ ε : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) (hT : (0 : ℝ) < T) :
    ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT :=
  dirichletParabolicSol hT (gaugeA α L₀ k γ ε) (gaugeC α L₀ k γ ε)
    (gaugeA_isBoundedLipschitz hL₀ hk hε) (gaugeC_isBoundedLipschitz hα1 hL₀ hk hε)
    (Classical.choose_spec (gaugeA_pos_lower hα0 hα1 hL₀ hk hγ hε hT)).1
    (Classical.choose_spec (gaugeA_pos_lower hα0 hα1 hL₀ hk hγ hε hT)).2
    (regInitGauge α L₀ k γ ε M₀) (contDiff_three_regInitGauge hL₀ hk hε)
    regInitGauge_zero (regInitGauge_one hL₀ hε)
    (deriv_deriv_regInitGauge_zero hα1 hL₀ hk hε) (deriv_deriv_regInitGauge_one hα1 hL₀ hk hγ hε)

private theorem regSolOn_pde_slab {α L₀ k γ ε : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) (hT : (0 : ℝ) < T)
    {p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T}
    (hx : p.1.space 0 ∈ Icc (0 : ℝ) 1) (ht : p.1.time ∈ Ioo (0 : ℝ) T) :
    let sol := regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT
    ParabolicC2HolderSpace.timeDerivL sol p -
      gaugeA α L₀ k γ ε (p.1.space 0) p.1.time *
        ParabolicC2HolderSpace.spatialSecondFDerivL sol p (e1OfReal 1) (e1OfReal 1) -
      gaugeC α L₀ k γ ε (p.1.space 0) p.1.time * sol p = 0 := by
  intro sol
  have hpde := (dirichletParabolicSol_pde hT (gaugeA α L₀ k γ ε) (gaugeC α L₀ k γ ε)
    (gaugeA_isBoundedLipschitz hL₀ hk hε) (gaugeC_isBoundedLipschitz hα1 hL₀ hk hε)
    (Classical.choose_spec (gaugeA_pos_lower hα0 hα1 hL₀ hk hγ hε hT)).1
    (Classical.choose_spec (gaugeA_pos_lower hα0 hα1 hL₀ hk hγ hε hT)).2
    (regInitGauge α L₀ k γ ε M₀) (contDiff_three_regInitGauge hL₀ hk hε) regInitGauge_zero
    (regInitGauge_one hL₀ hε) (deriv_deriv_regInitGauge_zero hα1 hL₀ hk hε)
    (deriv_deriv_regInitGauge_one hα1 hL₀ hk hγ hε) hx ht).2.2
  set w : ℝ → ℝ → ℝ := fun ξ s ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal ξ) s
  have hp_eq : slabMk (e1OfReal (p.1.space 0)) (slabTime p) = p := by
    rw [show e1OfReal (p.1.space 0) = p.1.space by
      simpa [realOfE1_apply] using e1OfReal_realOfE1 p.1.space]; exact slabMk_space_slabTime p
  have hdt : deriv (fun s ↦ w (p.1.space 0) s) p.1.time =
      ParabolicC2HolderSpace.timeDerivL sol p := by
    simpa [w, coe_slabTime, hp_eq] using ParabolicC2HolderSpace.deriv_eq sol
      (e1OfReal (p.1.space 0)) (slabTime p) (by simpa [coe_slabTime] using ht)
  have hw_slice : (fun ξ ↦ w ξ p.1.time) = fun ξ ↦ sol (slabMk (e1OfReal ξ) (slabTime p)) :=
    funext fun ξ ↦ by simpa [w, coe_slabTime] using
      ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal ξ) (slabTime p)
  have hdxx : deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ p.1.time) ξ) (p.1.space 0) =
      ParabolicC2HolderSpace.spatialSecondFDerivL sol p (e1OfReal 1) (e1OfReal 1) := by
    rw [hw_slice, e1OfReal_one_eq_single, deriv_deriv_comp_e1OfReal (sol.hasSpatialFDerivAt
      (slabTime p)) (sol.hasSpatialSecondFDerivAt (slabTime p) (e1OfReal (p.1.space 0))), hp_eq]
  have hwx : w (p.1.space 0) p.1.time = sol p := by
    simpa [w, coe_slabTime, hp_eq] using
      ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal (p.1.space 0)) (slabTime p)
  have h3 : deriv (fun s ↦ w (p.1.space 0) s) p.1.time -
      gaugeA α L₀ k γ ε (p.1.space 0) p.1.time *
        deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ p.1.time) ξ) (p.1.space 0) -
      gaugeC α L₀ k γ ε (p.1.space 0) p.1.time * w (p.1.space 0) p.1.time = 0 := hpde
  rwa [hdt, hdxx, hwx] at h3

private theorem timeExtension_joint_diff_of_parabolic {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (sol : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    {x t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    DifferentiableAt ℝ
      (Function.uncurry fun ξ s ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal ξ) s)
      (x, t) := by
  set w : ℝ → ℝ → ℝ := fun ξ s ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal ξ) s
  have hnhds : (univ ×ˢ Ioo (0 : ℝ) T : Set (ℝ × ℝ)) ∈ 𝓝 (x, t) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩
  have hderiv_eq : ∀ p : ℝ × ℝ, ∀ hp : p.2 ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun ξ ↦ w ξ p.2) (ParabolicC2HolderSpace.spatialFDerivL sol
        (slabMk (e1OfReal p.1) ⟨p.2, Ioo_subset_Icc_self hp⟩) (e1OfReal 1)) p.1 := fun p hp ↦ by
    rw [show (fun ξ ↦ w ξ p.2) = fun ξ ↦ sol (slabMk (e1OfReal ξ) ⟨p.2, Ioo_subset_Icc_self hp⟩)
      from funext fun ξ ↦ ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal ξ)
        ⟨p.2, Ioo_subset_Icc_self hp⟩, e1OfReal_one_eq_single]
    exact hasDerivAt_comp_e1OfReal (sol.hasSpatialFDerivAt ⟨p.2, Ioo_subset_Icc_self hp⟩ _)
  have hvx_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ w ξ p.2) p.1) (x, t) := by
    let f1 : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T → ℝ :=
      fun q ↦ ParabolicC2HolderSpace.spatialFDerivL sol q (e1OfReal 1)
    have hg_cont : Continuous (fun p : ℝ × ℝ ↦
        ParabolicC2HolderSpace.timeExtension hT.le f1 (e1OfReal p.1) p.2) := by
      have hsub : Continuous f1 := ((ContinuousLinearMap.apply ℝ ℝ (e1OfReal 1)).continuous).comp
        (ParabolicC2HolderSpace.spatialFDerivL sol).continuous
      convert (ParabolicC2HolderSpace.continuous_timeExtension hT.le hsub).comp
        (continuous_snd.prodMk (e1LinearIsometryEquiv.symm.continuous.comp continuous_fst)) using 1
      ext p; simp [e1LinearIsometryEquiv_symm_apply]
    exact hg_cont.continuousAt.congr <| Filter.eventually_of_mem hnhds fun p hp ↦ by
      dsimp only; rw [(hderiv_eq p hp.2).deriv]
      exact ParabolicC2HolderSpace.timeExtension_of_mem hT.le f1 (e1OfReal p.1)
        ⟨p.2, Ioo_subset_Icc_self hp.2⟩
  exact differentiableAt_uncurry_of_continuousAt_deriv
    (Filter.eventually_of_mem hnhds fun p hp ↦ (hderiv_eq p hp.2).differentiableAt) hvx_cont
    ((sol.hasTimeDerivWithinAt (e1OfReal x) ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt

private theorem regSolOn_pullback_props {α L₀ k γ ε : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) (hT : (0 : ℝ) < T) :
    let l := movingBoundary L₀ k γ; let sol := regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT
    let y : ℝ → ℝ → ℝ := fun ξ s ↦ gaugeFactor α L₀ k γ ε (ξ / l s) s *
      ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal (ξ / l s)) s
    ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) (closedNonCylindricalDomain l T) ∧
    (∀ t ∈ Icc (0 : ℝ) T, y 0 t = 0 ∧ y (l t) t = 0) ∧
    (∀ ξ ∈ Icc (0 : ℝ) L₀, y ξ 0 = regInit α L₀ k γ ε M₀ ξ) ∧
    (∀ p ∈ nonCylindricalDomain l T,
      ContDiffAt ℝ 2 (fun ξ ↦ y ξ p.2) p.1 ∧ DifferentiableAt ℝ (fun s ↦ y p.1 s) p.2 ∧
      DifferentiableAt ℝ (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ y ζ p.2) ξ) p.1 ∧
      deriv (fun s ↦ y p.1 s) p.2 -
        deriv (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ y ζ p.2) ξ) p.1 = 0) := by
  intro l sol y
  have hA := gaugeA_isBoundedLipschitz (α := α) (γ := γ) (T := T) hL₀ hk hε
  have hC := gaugeC_isBoundedLipschitz (γ := γ) (T := T) hα1 hL₀ hk hε
  have hsp := Classical.choose_spec (gaugeA_pos_lower hα0 hα1 hL₀ hk hγ hε hT)
  have h3 := contDiff_three_regInitGauge (α := α) (γ := γ) (M₀ := M₀) hL₀ hk hε
  have h01 := regInitGauge_one (α := α) (k := k) (γ := γ) (M₀ := M₀) hL₀ hε
  have h00'' := deriv_deriv_regInitGauge_zero (γ := γ) (M₀ := M₀) hα1 hL₀ hk hε
  have h11'' := deriv_deriv_regInitGauge_one (M₀ := M₀) hα1 hL₀ hk hγ hε
  have hmap_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 / l p.2, p.2))
      (closedNonCylindricalDomain l T) :=
    (continuous_fst.continuousOn.div ((continuousOn_movingBoundary hk).comp
      continuous_snd.continuousOn fun (_ : ℝ × ℝ) (hp : _ ∈ closedNonCylindricalDomain l T) ↦
        hp.1.1) fun (_ : ℝ × ℝ) (hp : _ ∈ closedNonCylindricalDomain l T) ↦
      (movingBoundary_pos hL₀ hk hp.1.1).ne').prodMk continuous_snd.continuousOn
  have hmap_mem : MapsTo (fun p : ℝ × ℝ ↦ (p.1 / l p.2, p.2)) (closedNonCylindricalDomain l T)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) := fun p hp ↦ have hl := movingBoundary_pos hL₀ hk hp.1.1
    ⟨⟨div_nonneg hp.2.1 hl.le, (div_le_one hl).2 hp.2.2⟩, hp.1⟩
  refine ⟨((continuousOn_gaugeFactor_and_dx (α := α) (γ := γ) hL₀ hk hε).1.comp hmap_cont
      fun _ hp ↦ ⟨trivial, hp.1.1⟩).mul ((dirichletParabolicSol_continuousOn hT _ _ hA hC hsp.1
        hsp.2 _ h3 regInitGauge_zero h01 h00'' h11'').comp hmap_cont hmap_mem), ?_, ?_, ?_⟩
  · intro t ht; refine ⟨?_, ?_⟩
    · simp only [y, zero_div]
      rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal 0) ⟨t, ht⟩]
      dsimp only [sol, regSolOn]; rw [dirichletParabolicSol_zero_left hT _ _ hA hC hsp.1 hsp.2 _ h3
        regInitGauge_zero h01 h00'' h11'' ⟨t, ht⟩, mul_zero]
    · simp only [y, l, div_self (movingBoundary_pos hL₀ hk ht.1).ne']
      rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal 1) ⟨t, ht⟩]
      dsimp only [sol, regSolOn]; rw [dirichletParabolicSol_one_right hT _ _ hA hC hsp.1 hsp.2 _ h3
        regInitGauge_zero h01 h00'' h11'' ⟨t, ht⟩, mul_zero]
  · intro ξ hξ
    have hx : ξ / L₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hξ.1 hL₀.le, (div_le_one hL₀).2 hξ.2⟩
    simp only [y, l, movingBoundary_zero]
    rw [ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal (ξ / L₀))
      ⟨0, left_mem_Icc.2 hT.le⟩]; dsimp only [sol, regSolOn]
    rw [dirichletParabolicSol_init hT _ _ hA hC hsp.1 hsp.2 _ h3 regInitGauge_zero h01 h00''
      h11'' hx, regInitGauge_def, mul_div_cancel₀ ξ hL₀.ne',
      mul_div_cancel₀ _ (gaugeFactor_pos (α := α) (γ := γ) hL₀ hk hε le_rfl (ξ / L₀)).ne']
  · intro p hp; have hl : 0 < l p.2 := movingBoundary_pos hL₀ hk hp.1.1.le
    have hpde := dirichletParabolicSol_pde hT _ _ hA hC hsp.1 hsp.2 _ h3 regInitGauge_zero h01
      h00'' h11'' ⟨div_nonneg hp.2.1.le hl.le, (div_le_one hl).2 hp.2.2.le⟩ hp.1
    simpa [y, l, mul_div_cancel₀ p.1 hl.ne'] using gauge_pullback_pde
      (v := fun ξ s ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal ξ) s)
      hα1 hL₀ hk hε hp.1.1 hpde.1 (timeExtension_joint_diff_of_parabolic hT sol hp.1) hpde.2.2

private theorem regSolOn_restrict_eq_on_unit {α L₀ k γ ε : ℝ} {T₁ T₂ : ℝ≥0} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ)
    (hT₁ : (0 : ℝ) < T₁) (hT₁₂ : T₁ ≤ T₂) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T₁) :
    regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT₁ (slabMk (e1OfReal x) ⟨t, ht⟩) =
      regSolOn hα0 hα1 hL₀ hk hγ hε M₀ (lt_of_lt_of_le hT₁ (by exact_mod_cast hT₁₂))
        (slabMk (e1OfReal x) ⟨t, ht.1, ht.2.trans (by exact_mod_cast hT₁₂)⟩) := by
  have hT₁₂R : (T₁ : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast hT₁₂
  have hspec₁ := Classical.choose_spec (gaugeA_pos_lower hα0 hα1 hL₀ hk hγ hε hT₁)
  have hspec₂ := Classical.choose_spec
    (gaugeA_pos_lower hα0 hα1 hL₀ hk hγ hε (lt_of_lt_of_le hT₁ hT₁₂R))
  have hA₂ := gaugeA_isBoundedLipschitz (α := α) (γ := γ) (T := T₂) hL₀ hk hε
  have hC₂ := gaugeC_isBoundedLipschitz (γ := γ) (T := T₂) hα1 hL₀ hk hε
  have h3 := contDiff_three_regInitGauge (α := α) (γ := γ) (M₀ := M₀) hL₀ hk hε
  have h01 := regInitGauge_one (α := α) (k := k) (γ := γ) (M₀ := M₀) hL₀ hε
  have h00'' := deriv_deriv_regInitGauge_zero (γ := γ) (M₀ := M₀) hα1 hL₀ hk hε
  have h11'' := deriv_deriv_regInitGauge_one (M₀ := M₀) hα1 hL₀ hk hγ hε
  exact (congrArg (fun f ↦ f (slabMk (e1OfReal x) ⟨t, ht⟩))
    (dirichletParabolicSol_congr_lam hT₁ _ _ (hA₂.mono hT₁₂R) (hC₂.mono hT₁₂R)
      hspec₁.1 hspec₂.1 hspec₁.2 (fun y hy s hs ↦ hspec₂.2 y hy s ⟨hs.1, hs.2.trans hT₁₂R⟩)
      _ h3 regInitGauge_zero h01 h00'' h11'')).trans
    (dirichletParabolicSol_restrict_eq hT₁ hT₁₂ _ _ hA₂ hC₂ hspec₂.1 hspec₂.2
      _ h3 regInitGauge_zero h01 h00'' h11'' x ⟨t, ht⟩)

/-- The global-in-time gauge-transformed regularized solution `v^ε(x, t)` for `t ≥ 0`
(extended by `0` for `t < 0`). -/
noncomputable def regGaugeSol {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ x t : ℝ) : ℝ :=
  if ht : 0 ≤ t then
    let T : ℝ≥0 := ⟨max t 1, le_trans zero_le_one (le_max_right t 1)⟩
    have hT : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT (slabMk (e1OfReal x) ⟨t, ht, le_max_left t 1⟩)
  else 0

theorem regGaugeSol_eq_regSolOn {α L₀ k γ ε : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) (hT : (0 : ℝ) < T)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    regGaugeSol hα0 hα1 hL₀ hk hγ hε M₀ x t =
      regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT (slabMk (e1OfReal x) ⟨t, ht⟩) := by
  unfold regGaugeSol; split_ifs with h0
  · set Tt : ℝ≥0 := ⟨max t 1, le_trans zero_le_one (le_max_right t 1)⟩
    have hTt : (0 : ℝ) < Tt := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    exact (regSolOn_restrict_eq_on_unit hα0 hα1 hL₀ hk hγ hε M₀ hTt (le_max_right T Tt)
      (x := x) ⟨ht.1, le_max_left t 1⟩).trans
      (regSolOn_restrict_eq_on_unit hα0 hα1 hL₀ hk hγ hε M₀ hT (le_max_left T Tt) (x := x) ht).symm
  · exact absurd ht.1 h0

theorem regGaugeSol_eq_timeExtension {α L₀ k γ ε : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) (hT : (0 : ℝ) < T)
    {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    regGaugeSol hα0 hα1 hL₀ hk hγ hε M₀ x t =
      ParabolicC2HolderSpace.timeExtension hT.le
        (regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT) (e1OfReal x) t := by
  rw [regGaugeSol_eq_regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT ht]
  exact (ParabolicC2HolderSpace.timeExtension_of_mem hT.le _ (e1OfReal x) ⟨t, ht⟩).symm

/-- The global-in-time cylindrical regularized solution `u^ε(x, t) = g_ε(x, t) v^ε(x, t)`. -/
noncomputable def regCylSol {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ x t : ℝ) : ℝ :=
  gaugeFactor α L₀ k γ ε x t * regGaugeSol hα0 hα1 hL₀ hk hγ hε M₀ x t

theorem regCylSol_def {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k)
    (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) :
    regCylSol hα0 hα1 hL₀ hk hγ hε M₀ = fun x t ↦
      gaugeFactor α L₀ k γ ε x t * regGaugeSol hα0 hα1 hL₀ hk hγ hε M₀ x t := by rfl

@[simp]
theorem regCylSol_apply {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k)
    (hγ : 0 < γ) (hε : 0 < ε) (M₀ x t : ℝ) :
    regCylSol hα0 hα1 hL₀ hk hγ hε M₀ x t =
      gaugeFactor α L₀ k γ ε x t * regGaugeSol hα0 hα1 hL₀ hk hγ hε M₀ x t := by rfl

/-- The global-in-time physical regularized solution `y^ε(ξ, t) = u^ε(ξ / l(t), t)`. -/
noncomputable def regSol {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ ξ t : ℝ) : ℝ :=
  regCylSol hα0 hα1 hL₀ hk hγ hε M₀ (ξ / movingBoundary L₀ k γ t) t

theorem regSol_def {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k)
    (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) :
    regSol hα0 hα1 hL₀ hk hγ hε M₀ = fun ξ t ↦
      regCylSol hα0 hα1 hL₀ hk hγ hε M₀ (ξ / movingBoundary L₀ k γ t) t := by rfl

@[simp]
theorem regSol_apply {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k)
    (hγ : 0 < γ) (hε : 0 < ε) (M₀ ξ t : ℝ) :
    regSol hα0 hα1 hL₀ hk hγ hε M₀ ξ t =
      regCylSol hα0 hα1 hL₀ hk hγ hε M₀ (ξ / movingBoundary L₀ k γ t) t := by rfl

private theorem regSol_eq_pullback {α L₀ k γ ε : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) (hT : (0 : ℝ) < T)
    {ξ t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    regSol hα0 hα1 hL₀ hk hγ hε M₀ ξ t =
      gaugeFactor α L₀ k γ ε (ξ / movingBoundary L₀ k γ t) t *
        ParabolicC2HolderSpace.timeExtension hT.le
          (regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT) (e1OfReal (ξ / movingBoundary L₀ k γ t)) t := by
  rw [regSol_apply, regCylSol_apply, regGaugeSol_eq_timeExtension hα0 hα1 hL₀ hk hγ hε M₀ hT ht]

theorem regSol_continuousOn {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ p.1 p.2)
      (closedNonCylindricalDomain (movingBoundary L₀ k γ) T) :=
  (regSolOn_pullback_props hα0 hα1 hL₀ hk hγ hε M₀ (T := ⟨T, hT.le⟩) hT).1.congr fun _ hp ↦
    regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε M₀ (T := ⟨T, hT.le⟩) hT hp.1

theorem regCylSol_continuousOn {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ regCylSol hα0 hα1 hL₀ hk hγ hε M₀ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (movingBoundary L₀ k γ p.2 * p.1, p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) :=
    (((continuousOn_movingBoundary hk).comp continuous_snd.continuousOn
      fun (_ : ℝ × ℝ) (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) ↦ hp.2.1).mul
      continuous_fst.continuousOn).prodMk continuous_snd.continuousOn
  have hmem : MapsTo (fun p : ℝ × ℝ ↦ (movingBoundary L₀ k γ p.2 * p.1, p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (closedNonCylindricalDomain (movingBoundary L₀ k γ) T) :=
    fun p hp ↦ have hl := movingBoundary_pos hL₀ hk hp.2.1
      ⟨hp.2, mul_nonneg hl.le hp.1.1, mul_le_of_le_one_right hl.le hp.1.2⟩
  refine ((regSol_continuousOn hα0 hα1 hL₀ hk hγ hε M₀ hT).comp hmap hmem).congr fun p hp ↦ ?_
  simp [regSol_apply, mul_div_cancel_left₀ _ (movingBoundary_pos hL₀ hk hp.2.1).ne']

theorem regSol_zero_left {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    regSol hα0 hα1 hL₀ hk hγ hε M₀ 0 t = 0 := by
  have hTnn : (0 : ℝ) < (⟨t + 1, by linarith⟩ : ℝ≥0) := by change 0 < t + 1; linarith
  have htT : t ∈ Icc (0 : ℝ) (⟨t + 1, by linarith⟩ : ℝ≥0) := ⟨ht, by change t ≤ t + 1; linarith⟩
  rw [regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε M₀ hTnn htT]
  exact ((regSolOn_pullback_props hα0 hα1 hL₀ hk hγ hε M₀ hTnn).2.1 t htT).1

theorem regSol_right {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    regSol hα0 hα1 hL₀ hk hγ hε M₀ (movingBoundary L₀ k γ t) t = 0 := by
  have hTnn : (0 : ℝ) < (⟨t + 1, by linarith⟩ : ℝ≥0) := by change 0 < t + 1; linarith
  have htT : t ∈ Icc (0 : ℝ) (⟨t + 1, by linarith⟩ : ℝ≥0) := ⟨ht, by change t ≤ t + 1; linarith⟩
  rw [regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε M₀ hTnn htT]
  exact ((regSolOn_pullback_props hα0 hα1 hL₀ hk hγ hε M₀ hTnn).2.1 t htT).2

theorem regSol_init {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) L₀) :
    regSol hα0 hα1 hL₀ hk hγ hε M₀ ξ 0 = regInit α L₀ k γ ε M₀ ξ := by
  rw [regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε M₀ (T := (1 : ℝ≥0)) (by norm_num)
    ⟨le_rfl, zero_le_one⟩]
  exact (regSolOn_pullback_props hα0 hα1 hL₀ hk hγ hε M₀ (T := (1 : ℝ≥0)) (by norm_num)).2.2.1 ξ hξ

theorem regSol_contDiff_slice {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 2 (fun ξ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ ξ t) := by
  set T : ℝ≥0 := ⟨max t 1, le_trans zero_le_one (le_max_right t 1)⟩
  have hT : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have heq : (fun ξ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ ξ t) =
      (fun x ↦ gaugeFactor α L₀ k γ ε x t *
        regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT (slabMk (e1OfReal x) ⟨t, ht, le_max_left t 1⟩)) ∘
        fun ξ : ℝ ↦ ξ / movingBoundary L₀ k γ t := by
    ext ξ; simp only [Function.comp_apply, regSol_apply, regCylSol_apply, regGaugeSol, T]
    split_ifs; rfl
  have he1 : ContDiff ℝ 2 e1OfReal := by
    rw [show e1OfReal = ⇑e1LinearIsometryEquiv.symm from funext fun x ↦
      (e1LinearIsometryEquiv_symm_apply x).symm]; exact e1LinearIsometryEquiv.symm.contDiff
  rw [heq]
  exact (((contDiff_gaugeFactor_space hL₀ hk hε ht).of_le (by simp)).mul
    (((regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hT).contDiff_spatialSlice
      ⟨t, ht, le_max_left t 1⟩).comp he1)).comp (contDiff_id.div_const _)

theorem regSol_pde {α L₀ k γ ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hε : 0 < ε) (M₀ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ nonCylindricalRegion (movingBoundary L₀ k γ)) :
    ContDiffAt ℝ 2 (fun ξ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ ξ p.2) p.1 ∧
    DifferentiableAt ℝ (fun s ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ p.1 s) p.2 ∧
    DifferentiableAt ℝ
      (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ ζ p.2) ξ) p.1 ∧
    deriv (fun s ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ p.1 s) p.2 -
      deriv (fun ξ ↦ regDiff α ε ξ *
        deriv (fun ζ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ ζ p.2) ξ) p.1 = 0 := by
  set Tnn : ℝ≥0 := ⟨p.2 + 1, by linarith [hp.1]⟩
  have hTnn : (0 : ℝ) < Tnn := by change 0 < p.2 + 1; linarith [hp.1]
  have hpt : p.2 ∈ Ioo (0 : ℝ) Tnn := ⟨hp.1, by change p.2 < p.2 + 1; linarith⟩
  set yT : ℝ → ℝ → ℝ := fun ξ s ↦ gaugeFactor α L₀ k γ ε (ξ / movingBoundary L₀ k γ s) s *
    ParabolicC2HolderSpace.timeExtension hTnn.le
      (regSolOn hα0 hα1 hL₀ hk hγ hε M₀ hTnn) (e1OfReal (ξ / movingBoundary L₀ k γ s)) s
  have hpb := (regSolOn_pullback_props hα0 hα1 hL₀ hk hγ hε M₀ hTnn).2.2.2 p ⟨hpt, hp.2⟩
  have hslice_eq : (fun ξ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ ξ p.2) =ᶠ[𝓝 p.1] fun ξ ↦ yT ξ p.2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hp.2.1 hp.2.2) fun _ _ ↦
      regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε M₀ hTnn (Ioo_subset_Icc_self hpt)
  have htime_eq : (fun s ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ p.1 s) =ᶠ[𝓝 p.2] fun s ↦ yT p.1 s :=
    Filter.eventually_of_mem (Ioo_mem_nhds hpt.1 hpt.2) fun _ hs ↦
      regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε M₀ hTnn (Ioo_subset_Icc_self hs)
  have hflux_eq :
      (fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ regSol hα0 hα1 hL₀ hk hγ hε M₀ ζ p.2) ξ) =ᶠ[𝓝 p.1]
      fun ξ ↦ regDiff α ε ξ * deriv (fun ζ ↦ yT ζ p.2) ξ := by
    filter_upwards [hslice_eq.eventuallyEq_nhds] with ξ hξ; rw [hξ.deriv_eq]
  refine ⟨hpb.1.congr_of_eventuallyEq hslice_eq, hpb.2.1.congr_of_eventuallyEq htime_eq,
    hpb.2.2.1.congr_of_eventuallyEq hflux_eq, ?_⟩
  rw [htime_eq.deriv_eq, hflux_eq.deriv_eq]; exact hpb.2.2.2

/-! ### Part 2: Uniform-in-`ε` A Priori Estimates -/

private theorem hasDerivAt_movingBoundary {L₀ k γ t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    HasDerivAt (movingBoundary L₀ k γ) (L₀ * k * γ * (1 + k * t) ^ (γ - 1)) t := by
  have ht1 : 0 < 1 + k * t := by nlinarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add 1
  convert (hlin.rpow_const (p := γ) (Or.inl ht1.ne')).const_mul L₀ using 1
  · ext s; exact movingBoundary_def L₀ k γ s
  · ring

private theorem movingBoundary_deriv_bound {L₀ k γ T : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) :
    let L' := L₀ * k * γ * max 1 ((1 + k * T) ^ (γ - 1))
    0 < L' ∧ (∀ t ∈ Icc (0 : ℝ) T,
      0 < deriv (movingBoundary L₀ k γ) t ∧ deriv (movingBoundary L₀ k γ) t ≤ L') ∧
    (∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |movingBoundary L₀ k γ t₁ - movingBoundary L₀ k γ t₂| ≤ L' * |t₁ - t₂|) := by
  intro L'
  have hL'_pos : 0 < L' :=
    mul_pos (mul_pos (mul_pos hL₀ hk) hγ) (zero_lt_one.trans_le (le_max_left _ _))
  have hdb : ∀ t ∈ Icc (0 : ℝ) T,
      0 < deriv (movingBoundary L₀ k γ) t ∧ deriv (movingBoundary L₀ k γ) t ≤ L' := fun t ht ↦ by
    have ht1 : 0 < 1 + k * t := by nlinarith [ht.1]
    rw [(hasDerivAt_movingBoundary (L₀ := L₀) (γ := γ) hk ht.1).deriv]
    refine ⟨mul_pos (mul_pos (mul_pos hL₀ hk) hγ) (rpow_pos_of_pos ht1 _),
      mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    rcases le_or_gt (γ - 1) 0 with hle | hgt
    · exact (rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [ht.1]) hle).trans (by simp)
    · exact (rpow_le_rpow ht1.le (by nlinarith [ht.2]) hgt.le).trans (le_max_right _ _)
  refine ⟨hL'_pos, hdb, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases eq_or_ne t₁ t₂ with rfl | hne; · simp
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]
    exact this t₂ ht₂ t₁ ht₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (movingBoundary L₀ k γ) hlt
    ((continuousOn_movingBoundary hk).mono fun _ hs ↦ ht₁.1.trans hs.1)
    (fun _ hs ↦ (differentiableAt_movingBoundary hk (ht₁.1.trans hs.1.le)).differentiableWithinAt)
  have hcd := hdb c ⟨ht₁.1.trans hc.1.le, hc.2.le.trans ht₂.2⟩
  have hsub : movingBoundary L₀ k γ t₂ - movingBoundary L₀ k γ t₁ =
      deriv (movingBoundary L₀ k γ) c * (t₂ - t₁) := by
    have hne' : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp [hne'] at hslope; linarith
  rw [abs_sub_comm, hsub, abs_mul, abs_of_pos hcd.1, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right hcd.2 (abs_nonneg _)

private lemma tendsto_div_add_two (c : ℝ) : Tendsto (fun n : ℕ ↦ c / (n + 2 : ℝ)) atTop (𝓝 0) := by
  have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).const_mul c
  rw [mul_zero] at h1
  exact h1.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring

private theorem mp_regDiff_le {α ε T M : ℝ} {l : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hl_c : ContinuousOn l (Icc (0 : ℝ) T)) (hl_p : ∀ s ∈ Icc (0 : ℝ) T, 0 < l s)
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T ∧ p.1 ∈ Icc 0 (l p.2)})
    (hu_pde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) T → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun ζ ↦ u ζ p.2) p.1 ∧ DifferentiableAt ℝ (fun s ↦ u p.1 s) p.2 ∧
      deriv (fun s ↦ u p.1 s) p.2 - deriv (fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ u w p.2) ζ) p.1 +
        0 * deriv (fun w ↦ u w p.2) p.1 ≤ 0)
    (hinit : ∀ ζ ∈ Icc (0 : ℝ) (l 0), u ζ 0 ≤ M)
    (hlat : ∀ s ∈ Icc (0 : ℝ) T, u 0 s ≤ M ∧ u (l s) s ≤ M) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ ζ ∈ Icc (0 : ℝ) (l s), u ζ s ≤ M :=
  noncylindrical_le_of_parabolicBoundary_le (a := fun ζ _ ↦ regDiff α ε ζ) (b := fun _ _ ↦ 0)
    hT hl_c hl_p hu_c (fun p _ _ ↦ regDiff_pos hε p.1)
    (fun _ _ _ ↦ (contDiff_regDiff hε).continuous.continuousAt) hu_pde hinit hlat

private theorem mp_regDiff_ge {α ε T m : ℝ} {l : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hl_c : ContinuousOn l (Icc (0 : ℝ) T)) (hl_p : ∀ s ∈ Icc (0 : ℝ) T, 0 < l s)
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T ∧ p.1 ∈ Icc 0 (l p.2)})
    (hu_pde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) T → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun ζ ↦ u ζ p.2) p.1 ∧ DifferentiableAt ℝ (fun s ↦ u p.1 s) p.2 ∧
      deriv (fun s ↦ u p.1 s) p.2 - deriv (fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ u w p.2) ζ) p.1 +
        0 * deriv (fun w ↦ u w p.2) p.1 ≥ 0)
    (hinit : ∀ ζ ∈ Icc (0 : ℝ) (l 0), m ≤ u ζ 0)
    (hlat : ∀ s ∈ Icc (0 : ℝ) T, m ≤ u 0 s ∧ m ≤ u (l s) s) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ ζ ∈ Icc (0 : ℝ) (l s), m ≤ u ζ s :=
  noncylindrical_ge_of_parabolicBoundary_ge (a := fun ζ _ ↦ regDiff α ε ζ) (b := fun _ _ ↦ 0)
    hT hl_c hl_p hu_c (fun p _ _ ↦ regDiff_pos hε p.1)
    (fun _ _ _ ↦ (contDiff_regDiff hε).continuous.continuousAt) hu_pde hinit hlat

/-- Uniform-in-`ε` positivity, global upper bound, and linear right-boundary barrier
`0 ≤ y^ε(ξ, t) ≤ B (l(t) - ξ)` for `regSol`. -/
theorem regSol_bounds_and_right_barrier {α L₀ k γ M₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) :
    ∃ B > 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1), ∀ t ≥ 0,
      ∀ ξ ∈ Icc (0 : ℝ) (movingBoundary L₀ k γ t),
        0 ≤ regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ t ∧
        regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ t ≤ B ∧
        regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ t ≤ B * (movingBoundary L₀ k γ t - ξ) := by
  obtain ⟨B₀, hB₀, hinit_bd⟩ := regInit_linear_right_uniform_bound hα0 hα1 hL₀ hk hγ hM₀
  refine ⟨max (B₀ * L₀) B₀, lt_of_lt_of_le hB₀ (le_max_right _ _), fun ε hε t ht ξ hξ ↦ ?_⟩
  set l := movingBoundary L₀ k γ; set y := regSol hα0 hα1 hL₀ hk hγ hε.1 M₀; set T := t + 1
  have hT : 0 < T := by linarith
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht, by linarith⟩
  have hl_c : ContinuousOn l (Icc (0 : ℝ) T) := (continuousOn_movingBoundary hk).mono fun _ h ↦ h.1
  have hl_p : ∀ s ∈ Icc (0 : ℝ) T, 0 < l s := fun _ hs ↦ movingBoundary_pos hL₀ hk hs.1
  have hy_c := regSol_continuousOn hα0 hα1 hL₀ hk hγ hε.1 M₀ hT
  have hy_pde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) T → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun ζ ↦ y ζ p.2) p.1 ∧ DifferentiableAt ℝ (fun s ↦ y p.1 s) p.2 ∧
      deriv (fun s ↦ y p.1 s) p.2 - deriv (fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ y w p.2) ζ) p.1 +
        0 * deriv (fun w ↦ y w p.2) p.1 = 0 := fun p hpt hpx ↦
    let hp := regSol_pde hα0 hα1 hL₀ hk hγ hε.1 M₀ (p := p) ⟨hpt.1, hpx⟩
    ⟨hp.1, hp.2.1, by rw [zero_mul, add_zero]; exact hp.2.2.2⟩
  have hlat0 : ∀ s ∈ Icc (0 : ℝ) T, y 0 s = 0 ∧ y (l s) s = 0 := fun _ hs ↦
    ⟨regSol_zero_left hα0 hα1 hL₀ hk hγ hε.1 M₀ hs.1, regSol_right hα0 hα1 hL₀ hk hγ hε.1 M₀ hs.1⟩
  have hge0 := mp_regDiff_ge (u := y) (m := 0) hε.1 hT hl_c hl_p hy_c
    (fun p hpt hpx ↦ let h := hy_pde p hpt hpx; ⟨h.1, h.2.1, h.2.2.ge⟩)
    (fun ζ hζ ↦ by
      have hζ' : ζ ∈ Icc (0 : ℝ) L₀ := by simpa [l, movingBoundary_zero] using hζ
      dsimp only [y]; rw [regSol_init hα0 hα1 hL₀ hk hγ hε.1 M₀ hζ']; exact (hinit_bd ε hε ζ hζ').1)
    (fun s hs ↦ by rw [(hlat0 s hs).1, (hlat0 s hs).2]; exact ⟨le_rfl, le_rfl⟩)
  have hleB0 := mp_regDiff_le (u := y) (M := B₀ * L₀) hε.1 hT hl_c hl_p hy_c
    (fun p hpt hpx ↦ let h := hy_pde p hpt hpx; ⟨h.1, h.2.1, h.2.2.le⟩)
    (fun ζ hζ ↦ by
      have hζ' : ζ ∈ Icc (0 : ℝ) L₀ := by simpa [l, movingBoundary_zero] using hζ
      dsimp only [y]; rw [regSol_init hα0 hα1 hL₀ hk hγ hε.1 M₀ hζ']
      nlinarith [(hinit_bd ε hε ζ hζ').2, hζ'.1])
    (fun s hs ↦ by rw [(hlat0 s hs).1, (hlat0 s hs).2]; exact ⟨by positivity, by positivity⟩)
  let w : ℝ → ℝ → ℝ := fun ζ s ↦ y ζ s - B₀ * (l s - ζ)
  have hw_c : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T ∧ p.1 ∈ Icc 0 (l p.2)} :=
    hy_c.sub (continuousOn_const.mul ((hl_c.comp continuous_snd.continuousOn
      fun (_ : ℝ × ℝ) (hp : _ ∈ {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T ∧ p.1 ∈ Icc 0 (l p.2)}) ↦
        hp.1).sub continuous_fst.continuousOn))
  have hw_le0 := mp_regDiff_le (u := w) (M := 0) hε.1 hT hl_c hl_p hw_c
    (fun p hpt hpx ↦ by
      have hp := regSol_pde hα0 hα1 hL₀ hk hγ hε.1 M₀ (p := p) ⟨hpt.1, hpx⟩
      have hwt_d := ((hasDerivAt_movingBoundary (L₀ := L₀) (γ := γ) hk hpt.1.le).sub_const
        p.1).const_mul B₀
      have hfl_eq : (fun ζ ↦ regDiff α ε ζ * deriv (fun ζ' ↦ w ζ' p.2) ζ) =
          fun ζ ↦ regDiff α ε ζ * deriv (fun ζ' ↦ y ζ' p.2) ζ + B₀ * regDiff α ε ζ :=
        funext fun ζ ↦ by
          have hy_d := ((regSol_contDiff_slice hα0 hα1 hL₀ hk hγ hε.1 M₀ hpt.1.le).differentiable
            (by decide)).differentiableAt (x := ζ)
          have hlin : HasDerivAt (fun ζ' : ℝ ↦ B₀ * (l p.2 - ζ')) (-B₀) ζ := by
            simpa using ((hasDerivAt_const ζ (l p.2)).sub (hasDerivAt_id ζ)).const_mul B₀
          rw [show (fun ζ' ↦ w ζ' p.2) = fun ζ' ↦ y ζ' p.2 - B₀ * (l p.2 - ζ') from rfl,
            deriv_fun_sub hy_d hlin.differentiableAt, hlin.deriv]; ring
      refine ⟨hp.1.sub (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)),
        hp.2.1.sub hwt_d.differentiableAt, ?_⟩
      rw [show (fun s ↦ w p.1 s) = fun s ↦ y p.1 s - B₀ * (l s - p.1) from rfl,
        deriv_fun_sub hp.2.1 hwt_d.differentiableAt, hwt_d.deriv, hfl_eq,
        deriv_fun_add hp.2.2.1 ((hasDerivAt_regDiff hε.1 p.1).differentiableAt.const_mul B₀),
        deriv_const_mul_field, zero_mul, add_zero]
      have : 0 ≤ B₀ * (L₀ * k * γ * (1 + k * p.2) ^ (γ - 1)) :=
        mul_nonneg hB₀.le (mul_nonneg (by positivity) (rpow_pos_of_pos (by nlinarith [hpt.1]) _).le)
      have : 0 ≤ B₀ * deriv (regDiff α ε) p.1 :=
        mul_nonneg hB₀.le (deriv_regDiff_nonneg hα0 hε.1 hpx.1.le)
      linarith [hp.2.2.2])
    (fun ζ hζ ↦ by
      have hζ' : ζ ∈ Icc (0 : ℝ) L₀ := by simpa [l, movingBoundary_zero] using hζ
      dsimp only [w, y, l]; rw [regSol_init hα0 hα1 hL₀ hk hγ hε.1 M₀ hζ', movingBoundary_zero]
      linarith [(hinit_bd ε hε ζ hζ').2])
    (fun s hs ↦ by
      dsimp only [w]; rw [(hlat0 s hs).1, (hlat0 s hs).2, sub_self, mul_zero, sub_zero]
      exact ⟨by nlinarith [hl_p s hs], by linarith⟩)
  exact ⟨hge0 t htT ξ hξ, (hleB0 t htT ξ hξ).trans (le_max_left _ _),
    (by linarith [hw_le0 t htT ξ hξ] : y ξ t ≤ B₀ * (l t - ξ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hξ.2))⟩

/-- Uniform-in-`ε` time-Lipschitz bound for `regSol` on `[0, T]`. -/
theorem regSol_time_lipschitz {α L₀ k γ M₀ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) (hT : 0 < T) :
    ∃ K > 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, t₁ ≤ t₂ →
        ∀ ξ ∈ Icc (0 : ℝ) (movingBoundary L₀ k γ t₁),
          |regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ t₂ -
            regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ t₁| ≤ K * (t₂ - t₁) := by
  obtain ⟨B, hB, hbd⟩ := regSol_bounds_and_right_barrier hα0 hα1 hL₀ hk hγ hM₀
  obtain ⟨K₀, hK₀, hflux0⟩ := regInit_flux_deriv_uniform_bound hα0 hL₀ hk hγ hM₀
  obtain ⟨hL'_pos, _, hl_lip⟩ := movingBoundary_deriv_bound (T := T) hL₀ hk hγ
  set L' := L₀ * k * γ * max 1 ((1 + k * T) ^ (γ - 1)); set K := max K₀ (B * L')
  refine ⟨K, lt_of_lt_of_le hK₀ (le_max_left _ _), fun ε hε t₁ ht₁ t₂ ht₂ h12 ξ hξ ↦ ?_⟩
  rcases eq_or_lt_of_le h12 with rfl | hlt; · simp
  set l := movingBoundary L₀ k γ; set y := regSol hα0 hα1 hL₀ hk hγ hε.1 M₀; set h := t₂ - t₁
  have hh_pos : 0 < h := sub_pos.mpr hlt
  have hh_leT : h ≤ T := by linarith [ht₁.1, ht₂.2]
  have hy_c := regSol_continuousOn hα0 hα1 hL₀ hk hγ hε.1 M₀ hT
  have hLle_fn : ∀ {s : ℝ}, 0 ≤ s → L₀ ≤ l s := fun {s} hs ↦ by
    simpa [l, movingBoundary_zero] using monotoneOn_movingBoundary hL₀ hk hγ le_rfl hs hs
  have hstep0 : ∀ ζ ∈ Icc (0 : ℝ) L₀, |y ζ h - y ζ 0| ≤ K * h := by
    have hsub_dom : {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) h ∧ p.1 ∈ Icc (0 : ℝ) L₀} ⊆
        closedNonCylindricalDomain l T := fun p hp ↦
      ⟨⟨hp.1.1, hp.1.2.trans hh_leT⟩, hp.2.1, hp.2.2.trans (hLle_fn hp.1.1)⟩
    have hinit0 : regInit α L₀ k γ ε M₀ 0 = 0 := by
      rw [regInit_def, zero_div, regProfile_zero, mul_zero]
    have hinitL : regInit α L₀ k γ ε M₀ L₀ = 0 := by
      rw [regInit_def, div_self hL₀.ne', regProfile_one hL₀ hε.1, mul_zero]
    have hK_nn : 0 ≤ K := hK₀.le.trans (le_max_left _ _)
    have hpde_shift : ∀ c : ℝ, ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) h → p.1 ∈ Ioo (0 : ℝ) L₀ →
        ContDiffAt ℝ 2 (fun ζ ↦ y ζ p.2 - regInit α L₀ k γ ε M₀ ζ + c * p.2) p.1 ∧
        DifferentiableAt ℝ (fun s ↦ y p.1 s - regInit α L₀ k γ ε M₀ p.1 + c * s) p.2 ∧
        deriv (fun s ↦ y p.1 s - regInit α L₀ k γ ε M₀ p.1 + c * s) p.2 -
          deriv (fun ζ ↦ regDiff α ε ζ *
            deriv (fun w ↦ y w p.2 - regInit α L₀ k γ ε M₀ w + c * p.2) ζ) p.1 +
          0 * deriv (fun w ↦ y w p.2 - regInit α L₀ k γ ε M₀ w + c * p.2) p.1 =
          deriv (fun ζ ↦ regDiff α ε ζ * deriv (regInit α L₀ k γ ε M₀) ζ) p.1 + c :=
      fun c p hpt hpx ↦ by
        have hp := regSol_pde hα0 hα1 hL₀ hk hγ hε.1 M₀ (p := p)
          ⟨hpt.1, hpx.1, hpx.2.trans_le (hLle_fn hpt.1.le)⟩
        have hdt_lin : HasDerivAt (fun s : ℝ ↦ c * s) c p.2 := by
          simpa using (hasDerivAt_id p.2).const_mul c
        have hfl_eq : (fun ζ ↦ regDiff α ε ζ *
            deriv (fun w ↦ y w p.2 - regInit α L₀ k γ ε M₀ w + c * p.2) ζ) =
            fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ y w p.2) ζ -
              regDiff α ε ζ * deriv (regInit α L₀ k γ ε M₀) ζ := funext fun ζ ↦ by
          rw [deriv_add_const, deriv_fun_sub
            (((regSol_contDiff_slice hα0 hα1 hL₀ hk hγ hε.1 M₀ hpt.1.le).differentiable
              (by decide)).differentiableAt)
            (((regInit_contDiff hL₀ hε.1).differentiable (by decide)).differentiableAt), mul_sub]
        have hinit_fl_d : DifferentiableAt ℝ
            (fun ζ ↦ regDiff α ε ζ * deriv (regInit α L₀ k γ ε M₀) ζ) p.1 :=
          ((((contDiff_regDiff hε.1).of_le (by simp)).mul
            (contDiff_succ_iff_deriv.mp (regInit_contDiff hL₀ hε.1)).2.2).differentiable
              one_ne_zero).differentiableAt
        refine ⟨(hp.1.sub (regInit_contDiff hL₀ hε.1).contDiffAt).add contDiffAt_const,
          (hp.2.1.sub_const _).add hdt_lin.differentiableAt, ?_⟩
        rw [deriv_fun_add (hp.2.1.sub_const _) hdt_lin.differentiableAt, deriv_sub_const,
          hdt_lin.deriv, hfl_eq, deriv_fun_sub hp.2.2.1 hinit_fl_d, zero_mul, add_zero]
        linarith [hp.2.2.2]
    have hcont_s : ∀ c : ℝ, ContinuousOn
        (fun p : ℝ × ℝ ↦ y p.1 p.2 - regInit α L₀ k γ ε M₀ p.1 + c * p.2)
        {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) h ∧ p.1 ∈ Icc 0 L₀} := fun c ↦
      ((hy_c.mono hsub_dom).sub ((regInit_contDiff hL₀ hε.1).continuous.comp
        continuous_fst).continuousOn).add (continuous_const.mul continuous_snd).continuousOn
    have hinit_eq : ∀ ζ ∈ Icc (0 : ℝ) L₀, y ζ 0 = regInit α L₀ k γ ε M₀ ζ := fun _ hζ ↦
      regSol_init hα0 hα1 hL₀ hk hγ hε.1 M₀ hζ
    have hy0 : ∀ {s}, 0 ≤ s → y 0 s = 0 := fun hs ↦ regSol_zero_left hα0 hα1 hL₀ hk hγ hε.1 M₀ hs
    have hup := mp_regDiff_le (l := fun _ ↦ L₀) (M := 0)
      (u := fun ζ s ↦ y ζ s - regInit α L₀ k γ ε M₀ ζ + (-K) * s) hε.1 hh_pos
      continuousOn_const (fun _ _ ↦ hL₀) (hcont_s (-K))
      (fun p hpt hpx ↦ let h1 := hpde_shift (-K) p hpt hpx
        have := (abs_le.mp (hflux0 ε hε p.1 (Ioo_subset_Icc_self hpx))).2
        ⟨h1.1, h1.2.1, by linarith [h1.2.2, le_max_left K₀ (B * L')]⟩)
      (fun ζ hζ ↦ by rw [hinit_eq ζ hζ]; ring_nf; exact le_rfl)
      (fun s hs ↦ by
        have hL_bd := (hbd ε hε s hs.1 L₀ ⟨hL₀.le, hLle_fn hs.1⟩).2.2
        have hl_diff : l s - L₀ ≤ L' * s := by
          have h1 := hl_lip s ⟨hs.1, hs.2.trans hh_leT⟩ 0 ⟨le_rfl, hT.le⟩
          rwa [show l 0 = L₀ from movingBoundary_zero L₀ k γ, sub_zero,
            abs_of_nonneg (sub_nonneg.mpr (hLle_fn hs.1)), abs_of_nonneg hs.1] at h1
        exact ⟨by rw [hy0 hs.1, hinit0]; nlinarith [hs.1],
          by rw [hinitL]; have : B * L' ≤ K := le_max_right _ _; nlinarith [hs.1, hB]⟩)
    have hlo := mp_regDiff_ge (l := fun _ ↦ L₀) (m := 0)
      (u := fun ζ s ↦ y ζ s - regInit α L₀ k γ ε M₀ ζ + K * s) hε.1 hh_pos
      continuousOn_const (fun _ _ ↦ hL₀) (hcont_s K)
      (fun p hpt hpx ↦ let h1 := hpde_shift K p hpt hpx
        have := (abs_le.mp (hflux0 ε hε p.1 (Ioo_subset_Icc_self hpx))).1
        ⟨h1.1, h1.2.1, by linarith [h1.2.2, le_max_left K₀ (B * L')]⟩)
      (fun ζ hζ ↦ by rw [hinit_eq ζ hζ]; ring_nf; exact le_rfl)
      (fun s hs ↦ by
        have hL_nn := (hbd ε hε s hs.1 L₀ ⟨hL₀.le, hLle_fn hs.1⟩).1
        exact ⟨by rw [hy0 hs.1, hinit0]; nlinarith [hs.1], by rw [hinitL]; nlinarith [hs.1]⟩)
    intro ζ hζ; rw [hinit_eq ζ hζ, abs_le]; have hh : h ∈ Icc (0 : ℝ) h := ⟨hh_pos.le, le_rfl⟩
    exact ⟨by linarith [hlo h hh ζ hζ], by linarith [hup h hh ζ hζ]⟩
  rcases eq_or_lt_of_le ht₁.1 with ht₁0 | _
  · simpa [← ht₁0, h, sub_zero] using hstep0 ξ (by simpa [← ht₁0, l, movingBoundary_zero] using hξ)
  set T' := T - h; have hT'_pos : 0 < T' := by dsimp [T', h]; linarith [ht₂.2]
  have hd_c : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 (p.2 + h) - y p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T' ∧ p.1 ∈ Icc 0 (l p.2)} := by
    have hshift : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2 + h))
        {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) T' ∧ p.1 ∈ Icc 0 (l p.2)} :=
      continuous_fst.continuousOn.prodMk (continuous_snd.add continuous_const).continuousOn
    exact (hy_c.comp hshift fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.1,
      hp.2.2.trans (monotoneOn_movingBoundary hL₀ hk hγ hp.1.1
        (by change 0 ≤ p.2 + h; linarith [hp.1.1]) (by linarith))⟩).sub
      (hy_c.mono fun p hp ↦ ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩)
  have hd_pde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (0 : ℝ) T' → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun ζ ↦ y ζ (p.2 + h) - y ζ p.2) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ y p.1 (s + h) - y p.1 s) p.2 ∧
      deriv (fun s ↦ y p.1 (s + h) - y p.1 s) p.2 -
        deriv (fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ y w (p.2 + h) - y w p.2) ζ) p.1 +
        0 * deriv (fun w ↦ y w (p.2 + h) - y w p.2) p.1 = 0 := fun p hpt hpx ↦ by
    have hsh_nn : 0 ≤ p.2 + h := by linarith [hpt.1]
    have hp1 := regSol_pde hα0 hα1 hL₀ hk hγ hε.1 M₀ (p := p) ⟨hpt.1, hpx⟩
    have hp2 := regSol_pde hα0 hα1 hL₀ hk hγ hε.1 M₀ (p := (p.1, p.2 + h))
      ⟨by linarith [hpt.1], hpx.1, hpx.2.trans_le
        (monotoneOn_movingBoundary hL₀ hk hγ hpt.1.le hsh_nn (by linarith))⟩
    have hsh_d : HasDerivAt (fun s ↦ y p.1 (s + h)) (deriv (fun s ↦ y p.1 s) (p.2 + h)) p.2 := by
      convert hp2.2.1.hasDerivAt.comp p.2 ((hasDerivAt_id p.2).add_const h) using 1
      · ext s; simp [Function.comp_apply, y]
      · simp [y]
    have hfl_eq : (fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ y w (p.2 + h) - y w p.2) ζ) =
        fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ y w (p.2 + h)) ζ -
          regDiff α ε ζ * deriv (fun w ↦ y w p.2) ζ := funext fun ζ ↦ by
      rw [deriv_fun_sub (((regSol_contDiff_slice hα0 hα1 hL₀ hk hγ hε.1 M₀ hsh_nn).differentiable
        (by decide)).differentiableAt) (((regSol_contDiff_slice hα0 hα1 hL₀ hk hγ hε.1 M₀
        hpt.1.le).differentiable (by decide)).differentiableAt), mul_sub]
    refine ⟨hp2.1.sub hp1.1, hsh_d.differentiableAt.sub hp1.2.1, ?_⟩
    rw [deriv_fun_sub hsh_d.differentiableAt hp1.2.1, hsh_d.deriv, hfl_eq,
      deriv_fun_sub hp2.2.2.1 hp1.2.2.1, zero_mul, add_zero]; linarith [hp1.2.2.2, hp2.2.2.2]
  have hd_init : ∀ ζ ∈ Icc (0 : ℝ) (l 0), |y ζ (0 + h) - y ζ 0| ≤ K * h := fun ζ hζ ↦ by
    simpa [zero_add] using hstep0 ζ (by simpa [l, movingBoundary_zero] using hζ)
  have hd_lat : ∀ s ∈ Icc (0 : ℝ) T', |y 0 (s + h) - y 0 s| ≤ K * h ∧
      |y (l s) (s + h) - y (l s) s| ≤ K * h := fun s hs ↦ by
    have hsh_nn : 0 ≤ s + h := by linarith [hs.1]
    have hle : l s ≤ l (s + h) := monotoneOn_movingBoundary hL₀ hk hγ hs.1 hsh_nn (by linarith)
    have hlat := hbd ε hε (s + h) hsh_nn (l s) ⟨(movingBoundary_pos hL₀ hk hs.1).le, hle⟩
    have hl_diff : l (s + h) - l s ≤ L' * h := by
      have h1 := hl_lip (s + h) ⟨hsh_nn, by linarith [hs.2]⟩ s ⟨hs.1, by linarith [hs.2]⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel_left, abs_of_pos hh_pos] at h1
    refine ⟨?_, ?_⟩
    · dsimp only [y]; rw [regSol_zero_left hα0 hα1 hL₀ hk hγ hε.1 M₀ hsh_nn,
        regSol_zero_left hα0 hα1 hL₀ hk hγ hε.1 M₀ hs.1, sub_self, abs_zero]
      exact mul_nonneg (hK₀.le.trans (le_max_left _ _)) hh_pos.le
    · dsimp only [y, l]; rw [regSol_right hα0 hα1 hL₀ hk hγ hε.1 M₀ hs.1, sub_zero,
        abs_of_nonneg hlat.1]
      have : B * L' ≤ K := le_max_right _ _; nlinarith [hlat.2.2, hB, hh_pos]
  have hlt1 : t₁ ∈ Icc (0 : ℝ) T' := ⟨ht₁.1, by dsimp [T', h]; linarith [ht₂.2]⟩
  have hlc' : ContinuousOn l (Icc (0 : ℝ) T') := (continuousOn_movingBoundary hk).mono fun _ h ↦ h.1
  have hlp' : ∀ s ∈ Icc (0 : ℝ) T', 0 < l s := fun _ hs ↦ movingBoundary_pos hL₀ hk hs.1
  have habs := abs_le.mpr ⟨mp_regDiff_ge (u := fun ζ s ↦ y ζ (s + h) - y ζ s) (m := -(K * h))
      hε.1 hT'_pos hlc' hlp' hd_c
      (fun p hpt hpx ↦ let h1 := hd_pde p hpt hpx; ⟨h1.1, h1.2.1, h1.2.2.ge⟩)
      (fun ζ hζ ↦ (abs_le.mp (hd_init ζ hζ)).1)
      (fun s hs ↦ ⟨(abs_le.mp (hd_lat s hs).1).1, (abs_le.mp (hd_lat s hs).2).1⟩) t₁ hlt1 ξ hξ,
    mp_regDiff_le (u := fun ζ s ↦ y ζ (s + h) - y ζ s) (M := K * h) hε.1 hT'_pos hlc' hlp' hd_c
      (fun p hpt hpx ↦ let h1 := hd_pde p hpt hpx; ⟨h1.1, h1.2.1, h1.2.2.le⟩)
      (fun ζ hζ ↦ (abs_le.mp (hd_init ζ hζ)).2)
      (fun s hs ↦ ⟨(abs_le.mp (hd_lat s hs).1).2, (abs_le.mp (hd_lat s hs).2).2⟩) t₁ hlt1 ξ hξ⟩
  simpa [show t₁ + h = t₂ by dsimp [h]; ring] using habs

/-- Uniform-in-`ε` pointwise bound on the time derivative `|∂_t y^ε(ξ, t)| ≤ K` on `Q_T^l`. -/
theorem regSol_timeDeriv_bound {α L₀ k γ M₀ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) (hT : 0 < T) :
    ∃ K > 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ ξ ∈ Ioo (0 : ℝ) (movingBoundary L₀ k γ t),
        |deriv (fun s ↦ regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ s) t| ≤ K := by
  obtain ⟨K, hK, hlip⟩ := regSol_time_lipschitz hα0 hα1 hL₀ hk hγ hM₀ hT
  refine ⟨K, hK, fun ε hε t ht ξ hξ ↦ ?_⟩
  let s : ℕ → ℝ := fun n ↦ t + (T - t) / (n + 2 : ℝ)
  have hs_gt : ∀ n, t < s n := fun n ↦
    lt_add_of_pos_right t (div_pos (sub_pos.mpr ht.2) (by positivity))
  have hs_le : ∀ n, s n ≤ T := fun n ↦ by
    have : (T - t) / (n + 2 : ℝ) ≤ T - t := div_le_self (sub_nonneg.mpr ht.2.le) (by linarith)
    dsimp [s]; linarith
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
    (regSol_pde hα0 hα1 hL₀ hk hγ hε.1 M₀ (p := (ξ, t)) ⟨ht.1, hξ⟩).2.1.hasDerivAt).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s
      (by simpa [s] using (tendsto_const_nhds (x := t)).add (tendsto_div_add_two (T - t)))
      (Eventually.of_forall fun n ↦ (hs_gt n).ne'))).abs (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, slope_def_field, abs_div, abs_of_pos (sub_pos.mpr (hs_gt n))]
  rw [div_le_iff₀ (sub_pos.mpr (hs_gt n))]
  exact hlip ε hε t (Ioo_subset_Icc_self ht) (s n) ⟨ht.1.le.trans (hs_gt n).le, hs_le n⟩
    (hs_gt n).le ξ (Ioo_subset_Icc_self hξ)

/-- Uniform-in-`ε` flux bound `|a_ε(ξ) y_ξ^ε(ξ, t)| ≤ F` for `t ∈ (0, T]` and `ξ ∈ [0, l(t)]`. -/
theorem regSol_flux_bound {α L₀ k γ M₀ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) (hT : 0 < T) :
    ∃ F > 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ ∈ Icc (0 : ℝ) (movingBoundary L₀ k γ t),
        |regDiff α ε ξ * deriv (fun ζ ↦ regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ζ t) ξ| ≤ F := by
  obtain ⟨K, hK, hdt⟩ := regSol_timeDeriv_bound hα0 hα1 hL₀ hk hγ hM₀ (T := T + 1) (by linarith)
  set l := movingBoundary L₀ k γ
  refine ⟨K * l T, mul_pos hK (movingBoundary_pos hL₀ hk hT.le), fun ε hε t ht ξ hξ ↦ ?_⟩
  set y := regSol hα0 hα1 hL₀ hk hγ hε.1 M₀
  have hy_cd : ContDiff ℝ 2 (fun ζ ↦ y ζ t) :=
    regSol_contDiff_slice hα0 hα1 hL₀ hk hγ hε.1 M₀ ht.1.le
  obtain ⟨ξ₀, hξ₀, hξ₀_d⟩ := exists_deriv_eq_zero (movingBoundary_pos (γ := γ) hL₀ hk ht.1.le)
    hy_cd.continuous.continuousOn (by dsimp only [y]; rw [regSol_zero_left hα0 hα1 hL₀ hk hγ hε.1
      M₀ ht.1.le, regSol_right hα0 hα1 hL₀ hk hγ hε.1 M₀ ht.1.le])
  set q : ℝ → ℝ := fun ζ ↦ regDiff α ε ζ * deriv (fun w ↦ y w t) ζ
  have hq0 : q ξ₀ = 0 := by simp [q, hξ₀_d]
  have hq_cd : ContDiff ℝ 1 q :=
    ((contDiff_regDiff hε.1).of_le (by simp)).mul (contDiff_succ_iff_deriv.mp hy_cd).2.2
  rcases eq_or_ne ξ ξ₀ with rfl | hne
  · change |q ξ| ≤ K * l T; rw [hq0, abs_zero]
    exact mul_nonneg hK.le (movingBoundary_pos hL₀ hk hT.le).le
  have hq_diff : ∀ a b : ℝ, a < b → a ∈ Icc (0 : ℝ) (l t) → b ∈ Icc (0 : ℝ) (l t) →
      |q b - q a| ≤ K * (b - a) := fun a b hab ha hb ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q hab hq_cd.continuous.continuousOn
      (hq_cd.differentiable one_ne_zero).differentiableOn
    have hc_mem : c ∈ Ioo (0 : ℝ) (l t) := ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩
    have hp := regSol_pde hα0 hα1 hL₀ hk hγ hε.1 M₀ (p := (c, t)) ⟨ht.1, hc_mem⟩
    have hbd_c : |deriv q c| ≤ K := by
      rw [show deriv q c = deriv (fun s ↦ y c s) t by linarith [hp.2.2.2]]
      exact hdt ε hε t ⟨ht.1, by linarith [ht.2]⟩ c hc_mem
    have hsub : q b - q a = deriv q c * (b - a) := by
      have hne' : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; field_simp [hne'] at hslope; linarith
    rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right hbd_c (sub_nonneg.mpr hab.le)
  have hq_le : |q ξ| ≤ K * |ξ - ξ₀| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hq_diff ξ ξ₀ hlt hξ (Ioo_subset_Icc_self hξ₀)
      rw [hq0, zero_sub, abs_neg] at h1; rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    · have h1 := hq_diff ξ₀ ξ hgt (Ioo_subset_Icc_self hξ₀) hξ
      rw [hq0, sub_zero] at h1; rwa [abs_of_pos (sub_pos.mpr hgt)]
  exact hq_le.trans (mul_le_mul_of_nonneg_left ((abs_le.mpr
    ⟨by linarith [hξ.1, hξ₀.2], by linarith [hξ.2, hξ₀.1]⟩).trans
    (monotoneOn_movingBoundary hL₀ hk hγ ht.1.le hT.le ht.2)) hK.le)

private theorem rpow_sub_rpow_le_sub_rpow {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) : b ^ p - a ^ p ≤ (b - a) ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hab with rfl | hab_lt; · simp [zero_rpow hp0.ne']
  have hb_pos : 0 < b := ha_pos.trans hab_lt
  have hx1 : a / b < 1 := (div_lt_one hb_pos).mpr hab_lt
  have h1 : a / b ≤ (a / b) ^ p := by
    simpa using rpow_le_rpow_of_exponent_ge (div_pos ha_pos hb_pos) hx1.le hp1
  have h2 : 1 - a / b ≤ (1 - a / b) ^ p := by
    simpa using rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx1)
      (sub_le_self 1 (div_pos ha_pos hb_pos).le) hp1
  have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (a / b) ^ p + (1 - a / b) ^ p)
    (rpow_pos_of_pos hb_pos p).le
  rw [one_mul, add_mul, div_rpow ha_pos.le hb_pos.le,
    div_mul_cancel₀ _ (rpow_pos_of_pos hb_pos p).ne', ← mul_rpow (sub_nonneg.mpr hx1.le) hb_pos.le,
    sub_mul, one_mul, div_mul_cancel₀ _ hb_pos.ne'] at hmul; linarith

/-- Uniform-in-`ε` spatial `(1 - α)`-Hölder modulus for `regSol` on `[0, l(t)] × [0, T]`. -/
theorem regSol_spatial_holder {α L₀ k γ M₀ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) (hT : 0 < T) :
    ∃ H > 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ₁ ∈ Icc (0 : ℝ) (movingBoundary L₀ k γ t),
        ∀ ξ₂ ∈ Icc (0 : ℝ) (movingBoundary L₀ k γ t),
          |regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ₁ t -
            regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ ξ₂ t| ≤ H * |ξ₁ - ξ₂| ^ (1 - α) := by
  obtain ⟨F, hF, hflux⟩ := regSol_flux_bound hα0 hα1 hL₀ hk hγ hM₀ hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1; set H := F / (1 - α)
  refine ⟨H, div_pos hF h1α, fun ε hε ↦ ?_⟩
  set l := movingBoundary L₀ k γ; set y := regSol hα0 hα1 hL₀ hk hγ hε.1 M₀
  have hpos_t_pos_x : ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ₁ ξ₂ : ℝ, 0 < ξ₁ → ξ₁ ≤ ξ₂ → ξ₂ ≤ l t →
      |y ξ₂ t - y ξ₁ t| ≤ H * (ξ₂ - ξ₁) ^ (1 - α) := fun t ht ξ₁ ξ₂ hξ₁ h12 hξ₂ ↦ by
    have hy_cd : ContDiff ℝ 2 (fun w ↦ y w t) :=
      regSol_contDiff_slice hα0 hα1 hL₀ hk hγ hε.1 M₀ ht.1.le
    have hy'_cd : ContDiff ℝ 1 (fun ζ ↦ deriv (fun w ↦ y w t) ζ) :=
      (contDiff_succ_iff_deriv.mp hy_cd).2.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ζ _ ↦ ((hy_cd.differentiable (by decide)).differentiableAt).hasDerivAt)
      (hy'_cd.continuous.intervalIntegrable ξ₁ ξ₂)
    have hpow_c : ContinuousOn (fun ζ : ℝ ↦ F * ζ ^ (-α)) (uIcc ξ₁ ξ₂) := by
      rw [uIcc_of_le h12]
      exact continuousOn_const.mul
        (continuousOn_id.rpow_const fun ζ hζ ↦ Or.inl (hξ₁.trans_le hζ.1).ne')
    have hpow_int : ∫ ζ in ξ₁..ξ₂, F * ζ ^ (-α) = H * (ξ₂ ^ (1 - α) - ξ₁ ^ (1 - α)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -α)),
        show -α + 1 = 1 - α by ring]; dsimp [H]; ring
    have habs_le : |y ξ₂ t - y ξ₁ t| ≤ ∫ ζ in ξ₁..ξ₂, F * ζ ^ (-α) := by
      rw [← hftc]
      refine (intervalIntegral.abs_integral_le_integral_abs h12).trans <|
        intervalIntegral.integral_mono_on h12 (hy'_cd.continuous.abs.intervalIntegrable _ _)
          hpow_c.intervalIntegrable fun ζ hζ ↦ ?_
      have hζ_pos : 0 < ζ := hξ₁.trans_le hζ.1
      have hfl := hflux ε hε t ht ζ ⟨hζ_pos.le, hζ.2.trans hξ₂⟩
      rw [abs_mul, abs_of_pos (regDiff_pos hε.1 ζ)] at hfl
      have h2 := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (rpow_le_regDiff hα0 hζ_pos.le) (abs_nonneg _)).trans hfl)
        (rpow_pos_of_pos hζ_pos (-α)).le
      have hcancel : ζ ^ α * |deriv (fun w ↦ y w t) ζ| * ζ ^ (-α) = |deriv (fun w ↦ y w t) ζ| := by
        rw [mul_right_comm, ← rpow_add hζ_pos, add_neg_cancel, rpow_zero, one_mul]
      linarith
    rw [hpow_int] at habs_le
    exact habs_le.trans (mul_le_mul_of_nonneg_left
      (rpow_sub_rpow_le_sub_rpow h1α (by linarith) hξ₁.le h12) (div_pos hF h1α).le)
  have hpos_t : ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ₁ ∈ Icc (0 : ℝ) (l t), ∀ ξ₂ ∈ Icc (0 : ℝ) (l t),
      ξ₁ ≤ ξ₂ → |y ξ₂ t - y ξ₁ t| ≤ H * (ξ₂ - ξ₁) ^ (1 - α) := fun t ht ξ₁ hξ₁ ξ₂ hξ₂ h12 ↦ by
    rcases eq_or_lt_of_le hξ₁.1 with rfl | hξ₁_pos
    · rcases eq_or_lt_of_le h12 with rfl | hξ₂_pos; · simp [zero_rpow h1α.ne']
      exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub ((regSol_contDiff_slice hα0 hα1 hL₀
        hk hγ hε.1 M₀ ht.1.le).continuous.continuousAt.tendsto.comp (tendsto_div_add_two ξ₂))).abs)
        (tendsto_const_nhds.mul (((continuous_rpow_const h1α.le).continuousAt.tendsto).comp
          (tendsto_const_nhds.sub (tendsto_div_add_two ξ₂))))
        (Eventually.of_forall fun n ↦ hpos_t_pos_x t ht (ξ₂ / (n + 2 : ℝ)) ξ₂
          (div_pos hξ₂_pos (by positivity)) (div_le_self hξ₂_pos.le (by linarith)) hξ₂.2)
    · exact hpos_t_pos_x t ht ξ₁ ξ₂ hξ₁_pos h12 hξ₂.2
  have hall_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ ξ₁ ∈ Icc (0 : ℝ) (l t), ∀ ξ₂ ∈ Icc (0 : ℝ) (l t),
      ξ₁ ≤ ξ₂ → |y ξ₂ t - y ξ₁ t| ≤ H * (ξ₂ - ξ₁) ^ (1 - α) := fun t ht ξ₁ hξ₁ ξ₂ hξ₂ h12 ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · let s : ℕ → ℝ := fun n ↦ T / (n + 2 : ℝ)
      have hs_mem : ∀ n, s n ∈ Ioc (0 : ℝ) T := fun n ↦
        ⟨div_pos hT (by positivity), div_le_self hT.le (by linarith)⟩
      have hdom : ∀ ζ ∈ Icc (0 : ℝ) (l 0), ∀ n, (ζ, s n) ∈ closedNonCylindricalDomain l T :=
        fun ζ hζ n ↦ ⟨Ioc_subset_Icc_self (hs_mem n), hζ.1, hζ.2.trans
          (monotoneOn_movingBoundary hL₀ hk hγ le_rfl (hs_mem n).1.le (hs_mem n).1.le)⟩
      have htend_at : ∀ ζ ∈ Icc (0 : ℝ) (l 0), Tendsto (fun n ↦ y ζ (s n)) atTop (𝓝 (y ζ 0)) :=
        fun ζ hζ ↦ ((regSol_continuousOn hα0 hα1 hL₀ hk hγ hε.1 M₀ hT) (ζ, 0)
          ⟨⟨le_rfl, hT.le⟩, hζ⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds (tendsto_div_add_two T))
            (Eventually.of_forall fun n ↦ hdom ζ hζ n))
      exact le_of_tendsto (((htend_at ξ₂ hξ₂).sub (htend_at ξ₁ hξ₁)).abs)
        (Eventually.of_forall fun n ↦
          hpos_t (s n) (hs_mem n) ξ₁ (hdom ξ₁ hξ₁ n).2 ξ₂ (hdom ξ₂ hξ₂ n).2 h12)
    · exact hpos_t t ⟨ht_pos, ht.2⟩ ξ₁ hξ₁ ξ₂ hξ₂ h12
  intro t ht ξ₁ hξ₁ ξ₂ hξ₂
  rcases le_total ξ₁ ξ₂ with h12 | h21
  · rw [abs_sub_comm, abs_sub_comm ξ₁ ξ₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hall_le t ht ξ₁ hξ₁ ξ₂ hξ₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]; exact hall_le t ht ξ₂ hξ₂ ξ₁ hξ₁ h21

/-- Uniform-in-`ε` equicontinuity of the cylindrical regularized solutions `regCylSol` on
`[0, 1] × [0, T]`. -/
theorem regCylSol_uniform_equicontinuous {α L₀ k γ M₀ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) (hT : 0 < T) :
    ∀ η > 0, ∃ δ > 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T,
        dist p q < δ →
          |regCylSol hα0 hα1 hL₀ hk hγ hε.1 M₀ p.1 p.2 -
            regCylSol hα0 hα1 hL₀ hk hγ hε.1 M₀ q.1 q.2| < η := by
  obtain ⟨K, hK, hlip⟩ := regSol_time_lipschitz hα0 hα1 hL₀ hk hγ hM₀ hT
  obtain ⟨H, hH, hhold⟩ := regSol_spatial_holder hα0 hα1 hL₀ hk hγ hM₀ hT
  obtain ⟨hL'_pos, _, hl_lip⟩ := movingBoundary_deriv_bound (T := T) hL₀ hk hγ
  set l := movingBoundary L₀ k γ; set L' := L₀ * k * γ * max 1 ((1 + k * T) ^ (γ - 1))
  set C := l T + L'; have hlT_pos : 0 < l T := movingBoundary_pos hL₀ hk hT.le
  have hC_pos : 0 < C := add_pos hlT_pos hL'_pos; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  intro η hη; set δ₁ := η / (2 * K); set δ₂ := (η / (2 * H)) ^ (1 / (1 - α)) / C
  refine ⟨min δ₁ δ₂, lt_min (div_pos hη (by positivity))
    (div_pos (rpow_pos_of_pos (div_pos hη (by positivity)) _) hC_pos),
      fun ε hε p hp q hq hdist ↦ ?_⟩
  wlog hpq : p.2 ≤ q.2 generalizing p q
  · rw [abs_sub_comm]; exact this q hq p hp (by rwa [dist_comm]) (le_of_not_ge hpq)
  have hlp : 0 < l p.2 := movingBoundary_pos hL₀ hk hp.2.1
  have hlq : 0 < l q.2 := movingBoundary_pos hL₀ hk hq.2.1
  have hcy : ∀ r : ℝ × ℝ, 0 < l r.2 → regCylSol hα0 hα1 hL₀ hk hγ hε.1 M₀ r.1 r.2 =
      regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ (l r.2 * r.1) r.2 := fun r hr ↦ by
    dsimp only [l]; rw [regSol_apply, mul_div_cancel_left₀ _ hr.ne']
  rw [hcy p hlp, hcy q hlq]
  have hξp : l p.2 * p.1 ∈ Icc (0 : ℝ) (l p.2) :=
    ⟨mul_nonneg hlp.le hp.1.1, mul_le_of_le_one_right hlp.le hp.1.2⟩
  have hx_le : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have ht_le : |p.2 - q.2| ≤ dist p q := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have h1 := hlip ε hε p.2 hp.2 q.2 hq.2 hpq (l p.2 * p.1) hξp; rw [abs_sub_comm] at h1
  have h2 := hhold ε hε q.2 hq.2 (l p.2 * p.1)
    ⟨hξp.1, hξp.2.trans (monotoneOn_movingBoundary hL₀ hk hγ hp.2.1 hq.2.1 hpq)⟩
    (l q.2 * q.1) ⟨mul_nonneg hlq.le hq.1.1, mul_le_of_le_one_right hlq.le hq.1.2⟩
  have h1_lt : K * (q.2 - p.2) < η / 2 := by
    have hqp : q.2 - p.2 < δ₁ := by
      have := ht_le.trans_lt (hdist.trans_le (min_le_left _ _))
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq)] at this
    calc K * (q.2 - p.2) < K * δ₁ := mul_lt_mul_of_pos_left hqp hK
      _ = η / 2 := by dsimp [δ₁]; field_simp [hK.ne']
  have hspatial_dist : |l p.2 * p.1 - l q.2 * q.1| < C * δ₂ := by
    have htri : |l p.2 * p.1 - l q.2 * q.1| ≤
        |l p.2 - l q.2| * |p.1| + |l q.2| * |p.1 - q.1| := by
      rw [show l p.2 * p.1 - l q.2 * q.1 = (l p.2 - l q.2) * p.1 + l q.2 * (p.1 - q.1) by ring,
        ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have habs_p1 : |p.1| ≤ 1 := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2
    have habs_lq : |l q.2| ≤ l T := by
      rw [abs_of_pos hlq]; exact monotoneOn_movingBoundary hL₀ hk hγ hq.2.1 hT.le hq.2.2
    have hleC : |l p.2 * p.1 - l q.2 * q.1| ≤ C * dist p q :=
      htri.trans <| (add_le_add (mul_le_mul_of_nonneg_left habs_p1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right habs_lq (abs_nonneg _))).trans <| by
          rw [mul_one]
          calc |l p.2 - l q.2| + l T * |p.1 - q.1| ≤ L' * dist p q + l T * dist p q :=
                add_le_add ((hl_lip p.2 hp.2 q.2 hq.2).trans
                  (mul_le_mul_of_nonneg_left ht_le hL'_pos.le))
                  (mul_le_mul_of_nonneg_left hx_le hlT_pos.le)
            _ = C * dist p q := by dsimp [C]; ring
    exact hleC.trans_lt (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hC_pos)
  have h2_lt : H * |l p.2 * p.1 - l q.2 * q.1| ^ (1 - α) < η / 2 := by
    have hCδ : (C * δ₂) ^ (1 - α) = η / (2 * H) := by
      dsimp [δ₂]; rw [mul_div_cancel₀ _ hC_pos.ne',
        ← rpow_mul (div_pos hη (by positivity)).le, one_div_mul_cancel h1α.ne', rpow_one]
    calc H * |l p.2 * p.1 - l q.2 * q.1| ^ (1 - α) < H * (η / (2 * H)) := by
          rw [← hCδ]; exact mul_lt_mul_of_pos_left
            (rpow_lt_rpow (abs_nonneg _) hspatial_dist h1α) hH
      _ = η / 2 := by field_simp [hH.ne']
  linarith [abs_sub_le (regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ (l p.2 * p.1) p.2)
    (regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ (l p.2 * p.1) q.2)
    (regSol hα0 hα1 hL₀ hk hγ hε.1 M₀ (l q.2 * q.1) q.2)]

/-! ### Part 3: Interior `C^{2,1}` Pointwise Bounds and Parabolic Schauder Equicontinuity -/

private theorem hasDerivAt_comp_curve {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {φ' t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (φ t, t)) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ f (φ s) s)
      (φ' * deriv (fun ζ ↦ f ζ t) (φ t) + deriv (fun s ↦ f (φ t) s) t) t := by
  have mk : ∀ {g h : ℝ → ℝ} {g' h' u : ℝ}, HasDerivAt g g' u → HasDerivAt h h' u →
      HasDerivAt (fun s ↦ (g s, h s)) (g', h') u := fun hg hh ↦ by
    rw [hasDerivAt_iff_hasFDerivAt]; convert hg.hasFDerivAt.prodMk hh.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro c; ext <;> simp
  have hL := hf.hasFDerivAt
  have h1 : HasDerivAt (fun ζ ↦ f ζ t) (fderiv ℝ (Function.uncurry f) (φ t, t) (1, 0)) (φ t) := by
    simpa [Function.comp_def] using
      hL.comp_hasDerivAt (φ t) (mk (hasDerivAt_id (φ t)) (hasDerivAt_const (φ t) t))
  have h2 : HasDerivAt (fun s ↦ f (φ t) s) (fderiv ℝ (Function.uncurry f) (φ t, t) (0, 1)) t := by
    simpa [Function.comp_def] using
      hL.comp_hasDerivAt t (mk (hasDerivAt_const t (φ t)) (hasDerivAt_id t))
  have hlin : fderiv ℝ (Function.uncurry f) (φ t, t) (φ', 1) =
      φ' * deriv (fun ζ ↦ f ζ t) (φ t) + deriv (fun s ↦ f (φ t) s) t := by
    rw [show (φ', (1 : ℝ)) = φ' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, h1.deriv, h2.deriv]
  have hγ : HasDerivAt (fun s ↦ (φ s, s)) (φ', 1) t := mk hφ (hasDerivAt_id t)
  simpa [Function.comp_def, hlin] using
    HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (φ s, s)) t hL hγ

private theorem differentiableAt_gaugeFactor_uncurry {α L₀ k γ ε x t : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (ht : 0 < t) :
    DifferentiableAt ℝ (Function.uncurry (gaugeFactor α L₀ k γ ε)) (x, t) := by
  have hnhds : (univ ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) ∈ 𝓝 (x, t) :=
    (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, ht⟩
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun ζ ↦ gaugeFactor α L₀ k γ ε ζ p.2) p.1) =ᶠ[𝓝 (x, t)]
      fun p ↦ gaugeFactorDx α L₀ k γ ε p.1 p.2 :=
    Filter.eventually_of_mem hnhds fun _ hp ↦ (hasDerivAt_gaugeFactor_x hα1 hL₀ hk hε hp.2.le).deriv
  exact differentiableAt_uncurry_of_continuousAt_deriv
    (Filter.eventually_of_mem hnhds fun _ hp ↦
      (hasDerivAt_gaugeFactor_x hα1 hL₀ hk hε hp.2.le).differentiableAt)
    (((continuousOn_gaugeFactor_and_dx hL₀ hk hε).2.continuousAt
      (Filter.mem_of_superset hnhds fun _ hp ↦ ⟨trivial, hp.2.le⟩)).congr heq.symm)
    (hasDerivAt_gaugeFactor_t hα1 hL₀ hk hε ht.le).differentiableAt

private theorem gaugeFactor_interior_pt_aux {α L₀ k γ a' T ε x t : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    (ha' : 0 < a') (hT : 0 < T) (hε : ε ∈ Ioc (0 : ℝ) 1) (hx : x ∈ Icc a' 1) (ht : t ∈ Icc 0 T) :
    let l := movingBoundary L₀ k γ t; let r := ε / l; let S := x ^ 2 + r ^ 2
    let p := l ^ (α - 2); let q := k * γ / (1 + k * t)
    let Smax := 1 + (1 / L₀) ^ 2; let pMin := movingBoundary L₀ k γ T ^ (α - 2)
    (0 < r ∧ r ≤ 1 / L₀) ∧ (a' ^ 2 ≤ S ∧ S ≤ Smax) ∧ (pMin ≤ p ∧ 0 < p) ∧
    (0 < q ∧ q ≤ k * γ) ∧ (0 ≤ S ^ (1 - α / 2) - r ^ (2 - α) ∧
      S ^ (1 - α / 2) - r ^ (2 - α) ≤ Smax ^ (1 - α / 2)) ∧
    (0 ≤ q / (2 * (2 - α) * p) ∧ q / (2 * (2 - α) * p) ≤ k * γ / (2 * (2 - α) * pMin)) ∧
    gaugeFactor α L₀ k γ ε x t ≤ (a' ^ 2) ^ (-α / 4) := by
  intro l r S p q Smax pMin; have h2α : 0 < 2 - α := by linarith
  have hl_lo : L₀ ≤ l := by
    simpa [l, movingBoundary_zero] using monotoneOn_movingBoundary hL₀ hk hγ le_rfl ht.1 ht.1
  have hl_hi : l ≤ movingBoundary L₀ k γ T := monotoneOn_movingBoundary hL₀ hk hγ ht.1 hT.le ht.2
  have hl_pos : 0 < l := hL₀.trans_le hl_lo; have hr_pos : 0 < r := div_pos hε.1 hl_pos
  have hr_le : r ≤ 1 / L₀ := div_le_div₀ zero_le_one hε.2 hL₀ hl_lo
  have hS_lo : a' ^ 2 ≤ S := by dsimp [S]; nlinarith [hx.1, sq_nonneg r]
  have hS_hi : S ≤ Smax := by
    have : x ^ 2 ≤ 1 := by nlinarith [ha', hx.1, hx.2]
    have : r ^ 2 ≤ (1 / L₀) ^ 2 := by nlinarith [hr_pos, hr_le]
    dsimp [S, Smax]; linarith
  have hS_pos : 0 < S := (sq_pos_of_pos ha').trans_le hS_lo
  have hpMin : 0 < pMin := rpow_pos_of_pos (movingBoundary_pos hL₀ hk hT.le) _
  have hp_lo : pMin ≤ p := rpow_le_rpow_of_nonpos hl_pos hl_hi (by linarith)
  have hp_pos : 0 < p := hpMin.trans_le hp_lo; have h1kt : 1 ≤ 1 + k * t := by nlinarith [ht.1]
  have hq_pos : 0 < q := div_pos (mul_pos hk hγ) (by linarith)
  have hq_le : q ≤ k * γ := div_le_self (mul_nonneg hk.le hγ.le) h1kt
  have hSr_nn : 0 ≤ S ^ (1 - α / 2) - r ^ (2 - α) := by
    have hr2 : r ^ (2 - α) = (r ^ 2) ^ (1 - α / 2) := by
      rw [show r ^ (2 : ℕ) = r ^ (2 : ℝ) by norm_cast, ← rpow_mul hr_pos.le]; congr 1; ring
    rw [hr2]; exact sub_nonneg.mpr (rpow_le_rpow (sq_nonneg r)
      (by dsimp [S]; nlinarith [sq_nonneg x]) (by linarith))
  have hSr_le : S ^ (1 - α / 2) - r ^ (2 - α) ≤ Smax ^ (1 - α / 2) :=
    (sub_le_self _ (rpow_pos_of_pos hr_pos _).le).trans (rpow_le_rpow hS_pos.le hS_hi (by linarith))
  have hψ_nn : 0 ≤ q / (2 * (2 - α) * p) :=
    div_nonneg hq_pos.le (mul_pos (mul_pos two_pos h2α) hp_pos).le
  have hψ_le : q / (2 * (2 - α) * p) ≤ k * γ / (2 * (2 - α) * pMin) :=
    div_le_div₀ (mul_nonneg hk.le hγ.le) hq_le (mul_pos (mul_pos two_pos h2α) hpMin)
      (mul_le_mul_of_nonneg_left hp_lo (by linarith))
  have hg_hi : gaugeFactor α L₀ k γ ε x t ≤ (a' ^ 2) ^ (-α / 4) := by
    rw [gaugeFactor_apply]
    have hexp : Real.exp (-(q / (2 * (2 - α) * p)) * (S ^ (1 - α / 2) - r ^ (2 - α))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hψ_nn) hSr_nn)
    exact (mul_le_of_le_one_right (rpow_pos_of_pos hS_pos _).le hexp).trans
      (rpow_le_rpow_of_nonpos (sq_pos_of_pos ha') hS_lo (by linarith : -α / 4 ≤ 0))
  exact ⟨⟨hr_pos, hr_le⟩, ⟨hS_lo, hS_hi⟩, ⟨hp_lo, hp_pos⟩, ⟨hq_pos, hq_le⟩,
    ⟨hSr_nn, hSr_le⟩, ⟨hψ_nn, hψ_le⟩, hg_hi⟩

private theorem gaugeFactor_interior_bounds {α L₀ k γ a' T : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    (ha' : 0 < a') (hT : 0 < T) :
    ∃ gMin > 0, ∃ G > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc a' 1, ∀ t ∈ Icc (0 : ℝ) T,
      gMin ≤ gaugeFactor α L₀ k γ ε x t ∧ gaugeFactor α L₀ k γ ε x t ≤ G ∧
      |gaugeFactorDx α L₀ k γ ε x t| ≤ G ∧ |gaugeFactorDt α L₀ k γ ε x t| ≤ G := by
  let Smax := 1 + (1 / L₀) ^ 2; let pMin := movingBoundary L₀ k γ T ^ (α - 2)
  let G0 := (a' ^ 2) ^ (-α / 4); have h2α : 0 < 2 - α := by linarith
  have hSmax : 0 < Smax := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hpMin : 0 < pMin := rpow_pos_of_pos (movingBoundary_pos hL₀ hk hT.le) _
  have hG0 : 0 < G0 := rpow_pos_of_pos (sq_pos_of_pos ha') _
  have ha1_nn : 0 ≤ (2 - α) * (k * γ) + k :=
    add_nonneg (mul_nonneg h2α.le (mul_nonneg hk.le hγ.le)) hk.le
  have hψM_nn : 0 ≤ k * γ / (2 * (2 - α) * pMin) :=
    div_nonneg (mul_nonneg hk.le hγ.le) (mul_pos (mul_pos two_pos h2α) hpMin).le
  have hqM_nn : 0 ≤ k * γ / (2 * pMin) :=
    div_nonneg (mul_nonneg hk.le hγ.le) (mul_pos two_pos hpMin).le
  have hq2M_nn : 0 ≤ (k * γ) ^ 2 / (2 * pMin) :=
    div_nonneg (sq_nonneg _) (mul_pos two_pos hpMin).le
  let gMin := Smax ^ (-α / 4) * Real.exp (-(k * γ / (2 * (2 - α) * pMin) * Smax ^ (1 - α / 2)))
  let cDx := α / (2 * a' ^ 2) + k * γ / (2 * pMin) * (a' ^ 2) ^ (-α / 2)
  let c1 := (α / 2) * (k * γ)
  let c2 := ((2 - α) * (k * γ) + k) * (k * γ / (2 * (2 - α) * pMin)) * Smax ^ (1 - α / 2)
  let c3 := ((k * γ) ^ 2 / (2 * pMin)) * ((1 / L₀) ^ 2 * (a' ^ 2) ^ (-α / 2) + (1 / L₀) ^ (2 - α))
  have hcDx : 0 ≤ cDx := add_nonneg (div_nonneg hα0 (mul_nonneg zero_le_two (sq_nonneg _)))
    (mul_nonneg hqM_nn (rpow_pos_of_pos (sq_pos_of_pos ha') _).le)
  have hcDt : 0 ≤ c1 + c2 + c3 :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith) (mul_nonneg hk.le hγ.le))
      (mul_nonneg (mul_nonneg ha1_nn hψM_nn) (rpow_pos_of_pos hSmax _).le))
      (mul_nonneg hq2M_nn (add_nonneg (mul_nonneg (sq_nonneg _) (rpow_pos_of_pos
        (sq_pos_of_pos ha') _).le) (rpow_pos_of_pos (div_pos zero_lt_one hL₀) _).le))
  let G := max (max G0 (cDx * G0)) ((c1 + c2 + c3) * G0)
  refine ⟨gMin, mul_pos (rpow_pos_of_pos hSmax _) (Real.exp_pos _), G,
    lt_of_lt_of_le hG0 ((le_max_left _ _).trans (le_max_left _ _)), fun ε hε x hx t ht ↦ ?_⟩
  obtain ⟨⟨hr_pos, hr_le⟩, ⟨hS_lo, hS_hi⟩, ⟨hp_lo, hp_pos⟩, ⟨hq_pos, hq_le⟩,
    ⟨hSr_nn, hSr_le⟩, ⟨hψ_nn, hψ_le⟩, hg_hi⟩ :=
    gaugeFactor_interior_pt_aux hα0 hα1 hL₀ hk hγ ha' hT hε hx ht
  set r := ε / movingBoundary L₀ k γ t; set S := x ^ 2 + r ^ 2
  set p := movingBoundary L₀ k γ t ^ (α - 2); set q := k * γ / (1 + k * t)
  have hS_pos := (sq_pos_of_pos ha').trans_le hS_lo
  have hg_lo : gMin ≤ gaugeFactor α L₀ k γ ε x t := by
    rw [gaugeFactor_apply]
    refine mul_le_mul (rpow_le_rpow_of_nonpos hS_pos hS_hi (by linarith))
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (rpow_pos_of_pos hS_pos _).le
    have := mul_le_mul hψ_le hSr_le hSr_nn hψM_nn; linarith
  have hdx : |gaugeFactorDx α L₀ k γ ε x t| ≤ cDx * G0 := by
    rw [gaugeFactorDx_apply, abs_mul, abs_of_pos (gaugeFactor_pos hL₀ hk hε.1 ht.1 x)]
    have h1 : |-α * x / (2 * S)| ≤ α / (2 * a' ^ 2) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hα0, abs_of_pos (ha'.trans_le hx.1),
        abs_of_pos (mul_pos two_pos hS_pos)]
      exact div_le_div₀ hα0 (mul_le_of_le_one_right hα0 hx.2)
        (mul_pos two_pos (sq_pos_of_pos ha')) (by linarith)
    have h2 : |q / (2 * p) * x * S ^ (-α / 2)| ≤ k * γ / (2 * pMin) * (a' ^ 2) ^ (-α / 2) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg hq_pos.le (mul_pos two_pos hp_pos).le)
        (ha'.le.trans hx.1)) (rpow_pos_of_pos hS_pos _).le)]
      exact mul_le_mul ((mul_le_of_le_one_right (div_nonneg hq_pos.le (mul_pos two_pos hp_pos).le)
        hx.2).trans (div_le_div₀ (mul_nonneg hk.le hγ.le) hq_le (mul_pos two_pos hpMin)
          (by linarith)))
        (rpow_le_rpow_of_nonpos (sq_pos_of_pos ha') hS_lo (by linarith : -α / 2 ≤ 0))
        (rpow_pos_of_pos hS_pos _).le hqM_nn
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add h1 h2)) hg_hi
      (gaugeFactor_pos hL₀ hk hε.1 ht.1 x).le hcDx
  have hdt : |gaugeFactorDt α L₀ k γ ε x t| ≤ (c1 + c2 + c3) * G0 := by
    rw [gaugeFactorDt_apply, abs_mul, abs_of_pos (gaugeFactor_pos hL₀ hk hε.1 ht.1 x)]
    have ht1 : |(α / 2) * q * r ^ 2 / S| ≤ c1 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hq_pos.le) (sq_nonneg _))
        hS_pos.le), mul_div_assoc]
      exact (mul_le_of_le_one_right (mul_nonneg (by linarith) hq_pos.le)
        ((div_le_one hS_pos).mpr (by dsimp [S]; nlinarith [sq_nonneg x]))).trans
        (mul_le_mul_of_nonneg_left hq_le (by linarith))
    have ht2 : |((2 - α) * q - k / (1 + k * t)) * (q / (2 * (2 - α) * p)) *
        (S ^ (1 - α / 2) - r ^ (2 - α))| ≤ c2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hψ_nn, abs_of_nonneg hSr_nn]
      have ha1 : |(2 - α) * q - k / (1 + k * t)| ≤ (2 - α) * (k * γ) + k :=
        (abs_sub _ _).trans (add_le_add
          (by rw [abs_of_nonneg (mul_nonneg h2α.le hq_pos.le)]
              exact mul_le_mul_of_nonneg_left hq_le h2α.le)
          (by rw [abs_of_pos (div_pos hk (by nlinarith [ht.1]))]
              exact div_le_self hk.le (by nlinarith [ht.1])))
      exact mul_le_mul (mul_le_mul ha1 hψ_le hψ_nn ha1_nn) hSr_le hSr_nn (mul_nonneg ha1_nn hψM_nn)
    have ht3 : |(q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2) - r ^ (2 - α))| ≤ c3 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos two_pos hp_pos).le)]
      have hq2p : q ^ 2 / (2 * p) ≤ (k * γ) ^ 2 / (2 * pMin) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hq_pos.le hq_le 2) (mul_pos two_pos hpMin)
          (mul_le_mul_of_nonneg_left hp_lo zero_le_two)
      have hdiff : |r ^ 2 * S ^ (-α / 2) - r ^ (2 - α)| ≤
          (1 / L₀) ^ 2 * (a' ^ 2) ^ (-α / 2) + (1 / L₀) ^ (2 - α) :=
        (abs_sub _ _).trans (add_le_add
          (by rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (rpow_pos_of_pos hS_pos _).le)]
              exact mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_le 2)
                (rpow_le_rpow_of_nonpos (sq_pos_of_pos ha') hS_lo (by linarith : -α / 2 ≤ 0))
                (rpow_pos_of_pos hS_pos _).le (sq_nonneg _))
          (by rw [abs_of_pos (rpow_pos_of_pos hr_pos _)]
              exact rpow_le_rpow hr_pos.le hr_le h2α.le))
      exact mul_le_mul hq2p hdiff (abs_nonneg _) hq2M_nn
    have hsum := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)
    exact mul_le_mul hsum hg_hi (gaugeFactor_pos hL₀ hk hε.1 ht.1 x).le hcDt
  exact ⟨hg_lo, hg_hi.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hdx.trans ((le_max_right _ _).trans (le_max_left _ _)), hdt.trans (le_max_right _ _)⟩

/-- Uniform-in-`ε` interior pointwise `C^{2,1}` bounds for `regSolOn` on `[a', b'] × [t₁', T]`. -/
theorem regSolOn_interior_pointwise_bounds {α L₀ k γ M₀ : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) (hT : (0 : ℝ) < T) {a' b' t₁' : ℝ}
    (ha' : 0 < a') (ha'b' : a' < b') (hb' : b' < 1) (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) :
    ∃ M ≥ 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      let v := regSolOn hα0 hα1 hL₀ hk hγ hε.1 M₀ hT
      ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
        p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
          |v p| ≤ M ∧
          |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ M ∧
          |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ M ∧
          |ParabolicC2HolderSpace.timeDerivL v p| ≤ M := by
  obtain ⟨B, hB, hbd⟩ := regSol_bounds_and_right_barrier hα0 hα1 hL₀ hk hγ hM₀
  obtain ⟨K, _, hdt_bd⟩ := regSol_timeDeriv_bound hα0 hα1 hL₀ hk hγ hM₀ hT
  obtain ⟨F, _, hflux_bd⟩ := regSol_flux_bound hα0 hα1 hL₀ hk hγ hM₀ hT
  obtain ⟨hL'_pos, hdb, _⟩ := movingBoundary_deriv_bound (T := T) hL₀ hk hγ
  obtain ⟨gMin, hgMin, G, hG, hg_bd⟩ := gaugeFactor_interior_bounds hα0 hα1 hL₀ hk hγ ha' hT
  obtain ⟨lam₀, hlam₀, hA_lo⟩ :=
    exists_uniform_clampedGaugeA_lower (α := α) (γ := γ) hα0 hα1 hL₀ hk hγ ha' ha'b' ht₁' ht₁'T
  obtain ⟨K_c, hK_c⟩ :=
    exists_uniform_clampedGauge_norm_bound (α := α) (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T
  set l := movingBoundary L₀ k γ; set L' := L₀ * k * γ * max 1 ((1 + k * T) ^ (γ - 1))
  set M0 := B / gMin; set M1 := (l T * (F / (L₀ * a') ^ α) + G * M0) / gMin
  set Mt := (K + (L' / L₀) * (G * M0 + G * M1) + G * M0) / gMin
  set M2 := (Mt + (K_c : ℝ) * M0) / lam₀; set M := max (max M0 M1) (max M2 Mt)
  refine ⟨M, (div_nonneg hB.le hgMin.le).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun ε hε ↦ ?_⟩
  intro v; set y := regSol hα0 hα1 hL₀ hk hγ hε.1 M₀
  set w : ℝ → ℝ → ℝ := fun ξ s ↦ ParabolicC2HolderSpace.timeExtension hT.le v (e1OfReal ξ) s
  have hopen_bd : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Ioo t₁' T →
        |v p| ≤ M ∧ |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ M ∧
        |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ M ∧
        |ParabolicC2HolderSpace.timeDerivL v p| ≤ M := fun p hx ht ↦ by
    set x := p.1.space 0; set t := p.1.time
    set g := gaugeFactor α L₀ k γ ε x t; set gx := gaugeFactorDx α L₀ k γ ε x t
    set gt := gaugeFactorDt α L₀ k γ ε x t
    set vx := ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)
    set vxx := ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)
    set vt := ParabolicC2HolderSpace.timeDerivL v p
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨ha'.le.trans hx.1, hx.2.trans hb'.le⟩
    have ht0T : t ∈ Icc (0 : ℝ) T := ⟨ht₁'.le.trans ht.1.le, ht.2.le⟩
    have ht_open : t ∈ Ioo (0 : ℝ) T := ⟨ht₁'.trans ht.1, ht.2⟩
    have hl_lo : L₀ ≤ l t := by
      simpa [l, movingBoundary_zero] using monotoneOn_movingBoundary hL₀ hk hγ le_rfl ht0T.1 ht0T.1
    have hl_hi : l t ≤ l T := monotoneOn_movingBoundary hL₀ hk hγ ht0T.1 hT.le ht0T.2
    have hl_pos : 0 < l t := hL₀.trans_le hl_lo
    have hp_eq : slabMk (e1OfReal x) (slabTime p) = p := by
      rw [show e1OfReal x = p.1.space by
        simpa [x, realOfE1_apply] using e1OfReal_realOfE1 p.1.space]; exact slabMk_space_slabTime p
    have hg1 := hg_bd ε hε x ⟨hx.1, hx.2.trans hb'.le⟩ t ht0T
    have hg_pos : 0 < g := hgMin.trans_le hg1.1
    have hw_val : w x t = v p := by
      simpa [w, t, coe_slabTime, hp_eq] using
        ParabolicC2HolderSpace.timeExtension_of_mem hT.le v (e1OfReal x) (slabTime p)
    have hξ_mem : l t * x ∈ Ioo (0 : ℝ) (l t) :=
      ⟨mul_pos hl_pos (ha'.trans_le hx.1), mul_lt_of_lt_one_right hl_pos (hx.2.trans_lt hb')⟩
    have hv0 : |v p| ≤ M0 := by
      have hy_eq : y (l t * x) t = g * v p := by
        dsimp only [y, g]; rw [regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε.1 M₀ hT ht0T,
          mul_div_cancel_left₀ x hl_pos.ne']; exact congrArg _ hw_val
      have hy_bd := hbd ε hε t ht0T.1 (l t * x) (Ioo_subset_Icc_self hξ_mem)
      refine (le_div_iff₀' hgMin).mpr <|
        (mul_le_mul_of_nonneg_right hg1.1 (abs_nonneg _)).trans ?_
      change g * |v p| ≤ B
      rw [← abs_of_pos hg_pos, ← abs_mul, ← hy_eq, abs_of_nonneg hy_bd.1]; exact hy_bd.2.1
    have hwx_d : HasDerivAt (fun ζ ↦ w ζ t) vx x := by
      have hraw := hasDerivAt_comp_e1OfReal (v.hasSpatialFDerivAt (slabTime p) (e1OfReal x))
      rw [← e1OfReal_one_eq_single, hp_eq] at hraw
      rwa [show (fun ζ ↦ w ζ t) = fun ζ ↦ v (slabMk (e1OfReal ζ) (slabTime p)) from
        funext fun ζ ↦ by simpa [w, t, coe_slabTime] using
          ParabolicC2HolderSpace.timeExtension_of_mem hT.le v (e1OfReal ζ) (slabTime p)]
    have hwt_d : HasDerivAt (fun s ↦ w x s) vt t := by
      simpa [w, t, coe_slabTime, hp_eq] using (v.hasTimeDerivWithinAt (e1OfReal x)
        (slabTime p)).hasDerivAt (Icc_mem_nhds (by simpa [coe_slabTime] using ht_open.1)
          (by simpa [coe_slabTime] using ht_open.2))
    have hyx_bd : |deriv (fun ζ ↦ y ζ t) (l t * x)| ≤ F / (L₀ * a') ^ α := by
      have hfl := hflux_bd ε hε t ⟨ht_open.1, ht0T.2⟩ (l t * x) (Ioo_subset_Icc_self hξ_mem)
      rw [abs_mul, abs_of_pos (regDiff_pos hε.1 _)] at hfl
      exact (le_div_iff₀' (rpow_pos_of_pos (mul_pos hL₀ ha') _)).mpr <|
        (mul_le_mul_of_nonneg_right ((rpow_le_rpow (mul_nonneg hL₀.le ha'.le)
          (mul_le_mul hl_lo hx.1 ha'.le hl_pos.le) hα0).trans
          (rpow_le_regDiff hα0 hξ_mem.1.le)) (abs_nonneg _)).trans hfl
    have hv1 : |vx| ≤ M1 := by
      have hlhs := (hasDerivAt_gaugeFactor_x (γ := γ) hα1 hL₀ hk hε.1 ht0T.1).mul hwx_d
      have hrhs := ((regSol_contDiff_slice hα0 hα1 hL₀ hk hγ hε.1 M₀ ht0T.1).differentiable
        (by decide)).differentiableAt.hasDerivAt.comp x ((hasDerivAt_id x).const_mul (l t))
      have heq_f : (fun ζ ↦ gaugeFactor α L₀ k γ ε ζ t * w ζ t) =
          (fun ζ ↦ y ζ t) ∘ fun ζ ↦ l t * ζ := funext fun ζ ↦ by
        simp only [Function.comp_apply, y]
        rw [regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε.1 M₀ hT ht0T, mul_div_cancel_left₀ ζ hl_pos.ne']
      have hrel := hlhs.unique (heq_f ▸ hrhs); simp only [hw_val, id_eq] at hrel
      have hstep : g * |vx| ≤ l t * |deriv (fun ζ ↦ y ζ t) (l t * x)| + |gx| * |v p| := by
        rw [← abs_of_pos hg_pos, ← abs_mul,
          show g * vx = deriv (fun ζ ↦ y ζ t) (l t * x) * (l t * 1) - gx * v p by
            dsimp only [y, g, gx]; linarith]
        refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_mul]))
        rw [mul_one, abs_mul, abs_of_pos hl_pos, mul_comm]
      exact (le_div_iff₀' hgMin).mpr <| (mul_le_mul_of_nonneg_right hg1.1 (abs_nonneg _)).trans <|
        hstep.trans <| add_le_add (mul_le_mul hl_hi hyx_bd (abs_nonneg _) (hl_pos.le.trans hl_hi))
          (mul_le_mul hg1.2.2.1 hv0 (abs_nonneg _) hG.le)
    have hvt : |vt| ≤ Mt := by
      set ξ₀ := l t * x
      have hφ : HasDerivAt (fun s ↦ ξ₀ / l s) (-(deriv l t / l t) * x) t := by
        have hl' := hasDerivAt_movingBoundary (L₀ := L₀) (γ := γ) hk ht0T.1
        convert ((hl'.inv hl_pos.ne').const_mul ξ₀) using 1
        · ext s; simp [l, div_eq_mul_inv]
        · rw [hl'.deriv]; dsimp [ξ₀, l]; field_simp [hl_pos.ne']
      have hφt : ξ₀ / l t = x := mul_div_cancel_left₀ x hl_pos.ne'
      have hgd := hasDerivAt_comp_curve (f := gaugeFactor α L₀ k γ ε)
        (by rw [hφt]; exact differentiableAt_gaugeFactor_uncurry hα1 hL₀ hk hε.1 ht_open.1) hφ
      have hwd := hasDerivAt_comp_curve (f := w)
        (by rw [hφt]; exact timeExtension_joint_diff_of_parabolic hT v ht_open) hφ
      have hev : (fun s ↦ y ξ₀ s) =ᶠ[𝓝 t]
          fun s ↦ gaugeFactor α L₀ k γ ε (ξ₀ / l s) s * w (ξ₀ / l s) s :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht_open.1 ht_open.2) fun _ hs ↦
          regSol_eq_pullback hα0 hα1 hL₀ hk hγ hε.1 M₀ hT (Ioo_subset_Icc_self hs)
      have hyt_eq : deriv (fun s ↦ y ξ₀ s) t =
          (-(deriv l t / l t) * x * gx + gt) * v p + g * (-(deriv l t / l t) * x * vx + vt) := by
        rw [hev.deriv_eq, (hgd.fun_mul hwd).deriv, hφt, hw_val,
          (hasDerivAt_gaugeFactor_x hα1 hL₀ hk hε.1 ht0T.1).deriv,
          (hasDerivAt_gaugeFactor_t hα1 hL₀ hk hε.1 ht0T.1).deriv, hwx_d.deriv, hwt_d.deriv]
      have hφ_bd : |-(deriv l t / l t) * x| ≤ L' / L₀ := by
        have hdl := hdb t ht0T
        rw [abs_mul, abs_neg, abs_div, abs_of_pos hdl.1, abs_of_pos hl_pos,
          abs_of_pos (ha'.trans_le hx.1)]
        exact (mul_le_of_le_one_right (div_nonneg hdl.1.le hl_pos.le) hx01.2).trans
          (div_le_div₀ hL'_pos.le hdl.2 hL₀ hl_lo)
      have hstep : g * |vt| ≤ |deriv (fun s ↦ y ξ₀ s) t| +
          |-(deriv l t / l t) * x| * (|gx| * |v p| + g * |vx|) + |gt| * |v p| := by
        rw [← abs_of_pos hg_pos, ← abs_mul,
          show g * vt = deriv (fun s ↦ y ξ₀ s) t -
            (-(deriv l t / l t) * x * (gx * v p + g * vx)) - gt * v p by linarith [hyt_eq]]
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_))
          (by rw [abs_mul]))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]) (by rw [abs_mul, abs_of_pos hg_pos]))) (abs_nonneg _)
      exact (le_div_iff₀' hgMin).mpr <| (mul_le_mul_of_nonneg_right hg1.1 (abs_nonneg _)).trans <|
        hstep.trans <| add_le_add (add_le_add (hdt_bd ε hε t ht_open ξ₀ hξ_mem)
          (mul_le_mul hφ_bd (add_le_add (mul_le_mul hg1.2.2.1 hv0 (abs_nonneg _) hG.le)
            (mul_le_mul hg1.2.1 hv1 (abs_nonneg _) hG.le))
            (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg hg_pos.le (abs_nonneg _)))
            (div_nonneg hL'_pos.le hL₀.le))) (mul_le_mul hg1.2.2.2 hv0 (abs_nonneg _) hG.le)
    have hv2 : |vxx| ≤ M2 := by
      have hpde := regSolOn_pde_slab hα0 hα1 hL₀ hk hγ hε.1 M₀ hT hx01 ht_open
      have hA_ge : lam₀ ≤ gaugeA α L₀ k γ ε x t := by
        rw [← clampedGaugeA_eq_on_box (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε hx
          (Ioo_subset_Icc_self ht)]; exact hA_lo ε hε p
      have hC_le : |gaugeC α L₀ k γ ε x t| ≤ (K_c : ℝ) := by
        rw [← clampedGaugeC_eq_on_box (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε hx
          (Ioo_subset_Icc_self ht)]
        exact le_trans (by simpa [Real.norm_eq_abs] using
          (clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε).norm_apply_le p) (hK_c ε hε).2
      have hstep : gaugeA α L₀ k γ ε x t * |vxx| ≤ |vt| + |gaugeC α L₀ k γ ε x t| * |v p| := by
        rw [← abs_of_pos (hlam₀.trans_le hA_ge), ← abs_mul,
          show gaugeA α L₀ k γ ε x t * vxx = vt - gaugeC α L₀ k γ ε x t * v p by linarith]
        exact (abs_sub _ _).trans (by rw [abs_mul])
      exact (le_div_iff₀' hlam₀).mpr <| (mul_le_mul_of_nonneg_right hA_ge (abs_nonneg _)).trans <|
        hstep.trans (add_le_add hvt (mul_le_mul hC_le hv0 (abs_nonneg _) (NNReal.coe_nonneg _)))
    exact ⟨hv0.trans ((le_max_left _ _).trans (le_max_left _ _)),
      hv1.trans ((le_max_right _ _).trans (le_max_left _ _)),
      hv2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hvt.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  intro p hx ht; set tmid := (t₁' + T) / 2
  let s : ℕ → ℝ := fun n ↦ p.1.time + (tmid - p.1.time) / (n + 2 : ℝ)
  have hs_open : ∀ n, s n ∈ Ioo t₁' T := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have : (1 : ℝ) / (n + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [show s n = (1 - 1 / (n + 2 : ℝ)) * p.1.time + (1 / (n + 2 : ℝ)) * tmid by dsimp [s]; ring]
    constructor <;> dsimp [tmid] <;> nlinarith [ht.1, ht.2, ht₁'T]
  let q : ℕ → slab (E := EuclideanSpace ℝ (Fin 1)) 0 T := fun n ↦
    slabMk p.1.space ⟨s n, ht₁'.le.trans (hs_open n).1.le, (hs_open n).2.le⟩
  have hq_tend : Tendsto q atTop (𝓝 p) := by
    have hs_tend : Tendsto (fun n ↦ (⟨s n, ht₁'.le.trans (hs_open n).1.le, (hs_open n).2.le⟩ :
        Icc (0 : ℝ) T)) atTop (𝓝 (slabTime p)) := by
      rw [tendsto_subtype_rng, coe_slabTime]
      simpa [s] using tendsto_const_nhds.add (tendsto_div_add_two (tmid - p.1.time))
    simpa [q, Function.comp_def, slabMk_space_slabTime] using
      (continuous_slabMk (a := (0 : ℝ)) (b := T)).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := p.1.space)).prodMk_nhds hs_tend)
  have hq_bd := fun n ↦ hopen_bd (q n) (by simpa [q] using hx) (by simpa [q] using hs_open n)
  have hct : ∀ {f : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T → ℝ},
      Continuous f → (∀ n, |f (q n)| ≤ M) → |f p| ≤ M := fun hf hb ↦
    le_of_tendsto (hf.abs.continuousAt.tendsto.comp hq_tend) (Eventually.of_forall hb)
  exact ⟨hct (ParabolicC2HolderSpace.valueL v).continuous (fun n ↦ (hq_bd n).1),
    hct (((ContinuousLinearMap.apply ℝ ℝ (e1OfReal 1)).continuous).comp
      (ParabolicC2HolderSpace.spatialFDerivL v).continuous) (fun n ↦ (hq_bd n).2.1),
    hct (((ContinuousLinearMap.apply ℝ ℝ (e1OfReal 1)).continuous).comp
      (((ContinuousLinearMap.apply ℝ _ (e1OfReal 1)).continuous).comp
        (ParabolicC2HolderSpace.spatialSecondFDerivL v).continuous)) (fun n ↦ (hq_bd n).2.2.1),
    hct (ParabolicC2HolderSpace.timeDerivL v).continuous (fun n ↦ (hq_bd n).2.2.2)⟩

/-- Uniform-in-`ε` interior boundedness and parabolic `1/2`-Hölder equicontinuity of `v^ε`, `v_x^ε`,
`v_{xx}^ε`, and `v_t^ε` on `[a, b] × [t₁, T] ⊂ (0, 1) × (0, T]`. -/
theorem regSolOn_interior_equicontinuous {α L₀ k γ M₀ : ℝ} {T : ℝ≥0} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) (hT : (0 : ℝ) < T) {a b t₁ : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (ht₁ : 0 < t₁) (ht₁T : t₁ < T) :
    ∃ C ≥ 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      let v := regSolOn hα0 hα1 hL₀ hk hγ hε.1 M₀ hT
      (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
        p.1.space 0 ∈ Icc a b → p.1.time ∈ Icc t₁ T →
          |v p| ≤ C ∧
          |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ C ∧
          |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ C ∧
          |ParabolicC2HolderSpace.timeDerivL v p| ≤ C) ∧
      (∀ p q : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
        p.1.space 0 ∈ Icc a b → p.1.time ∈ Icc t₁ T →
        q.1.space 0 ∈ Icc a b → q.1.time ∈ Icc t₁ T →
          |v p - v q| ≤ C * (dist p q) ^ (1 / 2 : ℝ) ∧
          |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1) -
            ParabolicC2HolderSpace.spatialFDerivL v q (e1OfReal 1)| ≤
            C * (dist p q) ^ (1 / 2 : ℝ) ∧
          |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1) -
            ParabolicC2HolderSpace.spatialSecondFDerivL v q (e1OfReal 1) (e1OfReal 1)| ≤
            C * (dist p q) ^ (1 / 2 : ℝ) ∧
          |ParabolicC2HolderSpace.timeDerivL v p - ParabolicC2HolderSpace.timeDerivL v q| ≤
            C * (dist p q) ^ (1 / 2 : ℝ)) := by
  set a' := a / 2; set b' := (b + 1) / 2; set t₁' := t₁ / 2
  have ha' : 0 < a' := half_pos ha; have ha'a : a' < a := half_lt_self ha
  have hbb' : b < b' := left_lt_add_div_two.mpr hb; have hb' : b' < 1 := add_div_two_lt_right.mpr hb
  have ht₁' : 0 < t₁' := half_pos ht₁; have ht₁'t₁ : t₁' < t₁ := half_lt_self ht₁
  obtain ⟨M, hM, hpt⟩ := regSolOn_interior_pointwise_bounds hα0 hα1 hL₀ hk hγ hM₀ hT
    ha' (ha'a.trans (hab.trans hbb')) hb' ht₁' (ht₁'t₁.trans ht₁T)
  obtain ⟨C, hC, heq⟩ := uniform_interior_equicontinuity_of_bound hα0 hα1 hL₀ hk hγ hT
    ha' ha'a hab hbb' ht₁' ht₁'t₁ ht₁T hM
  refine ⟨C, hC, fun ε hε ↦ heq ε hε (regSolOn hα0 hα1 hL₀ hk hγ hε.1 M₀ hT)
    (fun p hx ht ↦ regSolOn_pde_slab hα0 hα1 hL₀ hk hγ hε.1 M₀ hT
      ⟨ha'.le.trans hx.1.le, hx.2.le.trans hb'.le⟩ ⟨ht₁'.trans ht.1, ht.2⟩) (hpt ε hε)⟩

end Papers.arxiv_2511_05783
