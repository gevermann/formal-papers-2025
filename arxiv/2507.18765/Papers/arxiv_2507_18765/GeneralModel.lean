module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Greyson-Gaito, Sabrina H.
   Streipert, Gail S. K. Wolkowicz, "Adding a fecundity-survival trade-off to a discrete
   population model with maturation delay", arXiv:2507.18765 (v2),
   https://arxiv.org/abs/2507.18765, DOI: https://doi.org/10.1016/j.mbs.2026.109767. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18765.ModelDefs
public import PaperLib.Dynamics.DifferenceEquation.SpectralInstability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Delay Model Dynamics, Boundedness, and Threshold Stability

This module formalizes the general mathematical theory of the discrete delay population model
with fecundity–survival trade-off from Greyson-Gaito, Streipert, and Wolkowicz, *Adding a
fecundity-survival trade-off to a discrete population model with maturation delay*
(`arXiv:2507.18765v2`, Sections 2 and 3 and Appendix A), proved under standard Lean axioms.

## Main declarations

- State-space and survival bridges: `Papers.«arxiv-2507.18765».isMatureSurvival_one_div_one_add`,
  `Papers.«arxiv-2507.18765».delayStateMap_delayStep_zero`,
  `Papers.«arxiv-2507.18765».iterate_delayStateMap_delayStep_eq_delayOrbit`,
  `Papers.«arxiv-2507.18765».tendsto_delayStateMap_iff_tendsto_delayOrbit`,
  `Papers.«arxiv-2507.18765».continuous_delayStateMap_constDelayStep`,
  `Papers.«arxiv-2507.18765».continuousOn_delayStateMap_constDelayStep`, and
  `Papers.«arxiv-2507.18765».continuousAt_delayStateMap_constDelayStep`.
- Invariance and positivity: `Papers.«arxiv-2507.18765».delayOrbitOf_zero_init`,
  `Papers.«arxiv-2507.18765».delayOrbitOf_nonneg`,
  `Papers.«arxiv-2507.18765».delayOrbitOf_pos_of_posOrthant`,
  `Papers.«arxiv-2507.18765».delayOrbitOf_pos_ge_of_pos_coord`, and
  `Papers.«arxiv-2507.18765».delayOrbitOf_pos_of_nontrivial`.
- Unboundedness and boundedness: `Papers.«arxiv-2507.18765».delayOrbitOf_unbounded_of_inf_gt_one`,
  `Papers.«arxiv-2507.18765».propBound_counterexample`,
  `Papers.«arxiv-2507.18765».delayOrbitOf_bddAbove_of_uniform_bound`, and
  `Papers.«arxiv-2507.18765».delayOrbitOf_bddAbove_of_uniform_bound_continuousOn`.
- Threshold stability for constant immature survival:
  `Papers.«arxiv-2507.18765».constDelayStep_eq_zero_iff_of_lt`,
  `Papers.«arxiv-2507.18765».constDelayStep_existsUnique_pos_equil`,
  `Papers.«arxiv-2507.18765».constDelay_zero_gas_of_lt`,
  `Papers.«arxiv-2507.18765».constDelay_zero_las_of_lt`, and
  `Papers.«arxiv-2507.18765».constDelay_zero_unstable_of_gt`.
- Critical delay extinction and local stability near the bifurcation threshold:
  `Papers.«arxiv-2507.18765».lem1_counterexample`,
  `Papers.«arxiv-2507.18765».constDelay_zero_gas_eventually_of_p_zero_lt_one`,
  `Papers.«arxiv-2507.18765».constDelay_posEquil_las_of_near_threshold`, and
  `Papers.«arxiv-2507.18765».generalModel_nonvacuity_witness`.

## Source correspondence

Corresponds to `arXiv:2507.18765v2`, Sections 2–3:
- Proposition `\ref{Proppos}`: `delayOrbitOf_zero_init`, `delayOrbitOf_nonneg`,
  `delayOrbitOf_pos_of_posOrthant`, `delayOrbitOf_pos_ge_of_pos_coord`,
  `delayOrbitOf_pos_of_nontrivial`.
- Proposition `\ref{Propbound}`: `delayOrbitOf_unbounded_of_lower_bound_gt_one`,
  `delayOrbitOf_unbounded_of_inf_gt_one`.
- Proposition `\ref{Prop:bound}` (disproof and sharp repair): `propBound_counterexample`,
  `delayOrbitOf_bddAbove_of_uniform_bound`,
  `delayOrbitOf_bddAbove_of_uniform_bound_continuousOn`.
- Theorems `\ref{thm:1}` and `\ref{thm:2}`: `constDelayStep_eq_zero_iff_of_lt`,
  `constDelayStep_existsUnique_pos_equil`, `constDelay_zero_gas_of_lt`,
  `constDelay_zero_las_of_lt`, `constDelay_zero_unstable_of_gt`.
- Lemma `\ref{lem:1}` (disproof and sharp repair): `lem1_counterexample`,
  `constDelay_zero_gas_eventually_of_p_zero_lt_one`.
- Theorem `\ref{thm:NstarLAS1}`: `constDelay_posEquil_las_of_near_threshold`.

See `README.md#formalization-notes` for documented discrepancies and repairs in
Proposition `\ref{Prop:bound}` (`propBound_counterexample`,
`delayOrbitOf_bddAbove_of_uniform_bound`)
and Lemma `\ref{lem:1}` (`lem1_counterexample`, `constDelay_zero_gas_eventually_of_p_zero_lt_one`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2507_18765

/-! ### 1. State-space bridge and auxiliary mature survival function -/

section StateSpaceBridge

/-- The unit Beverton–Holt survival profile `z ↦ 1 / (1 + z)` satisfies `IsMatureSurvival`
(with boundary value `p 0 = 1`). -/
theorem isMatureSurvival_one_div_one_add :
    IsMatureSurvival (fun z : ℝ ↦ 1 / (1 + z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : ContDiffOn ℝ 1 (fun z : ℝ ↦ 1 + z) (Set.Ici 0) :=
      contDiffOn_const.add contDiffOn_id
    have hne : ∀ z ∈ Set.Ici (0 : ℝ), 1 + z ≠ 0 := fun z hz ↦ by
      have hz0 : 0 ≤ z := hz
      linarith
    have hfun : (fun z : ℝ ↦ 1 / (1 + z)) = fun z : ℝ ↦ (1 + z)⁻¹ :=
      funext fun z ↦ one_div (1 + z)
    rw [hfun]
    exact hlin.inv hne
  · intro x hx
    have hden : (0 : ℝ) < 1 + x := by linarith
    refine ⟨(one_div_pos.mpr hden).le, (div_le_one hden).mpr (by linarith)⟩
  · intro x hx y _ hxy
    have hdenx : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    exact one_div_lt_one_div_of_lt hdenx (by linarith)
  · have hlin : Tendsto (fun z : ℝ ↦ 1 + z) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M - 1, fun z hz ↦ by linarith⟩
    have hfun : (fun z : ℝ ↦ 1 / (1 + z)) = fun z : ℝ ↦ (1 + z)⁻¹ :=
      funext fun z ↦ one_div (1 + z)
    rw [hfun]
    exact tendsto_inv_atTop_zero.comp hlin

/-- Zero is annihilated by `delayStep`. -/
@[grind =]
theorem delayStep_zero (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ) :
    delayStep p mFun τ 0 = 0 := by
  simp

/-- Zero is annihilated by `constDelayStep`. -/
@[grind =]
theorem constDelayStep_zero (p : ℝ → ℝ) (m : ℝ) (τ : ℕ) :
    constDelayStep p m τ 0 = 0 := by
  simp

/-- Evaluation of `constDelayStep` on a constant history `fun _ ↦ x`. -/
theorem constDelayStep_diag (p : ℝ → ℝ) (m : ℝ) (τ : ℕ) (x : ℝ) :
    constDelayStep p m τ (fun _ ↦ x) = (p x + m) * x := by
  simp [constDelayStep_apply]
  ring

/-- Zero history vector is a fixed point of `delayStateMap (delayStep p mFun τ)`. -/
theorem delayStateMap_delayStep_zero (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ) :
    Dynamics.delayStateMap (delayStep p mFun τ) 0 = 0 :=
  (Dynamics.delayStateMap_const_eq_iff (delayStep p mFun τ) 0).mpr (delayStep_zero p mFun τ)

/-- Zero history vector is a fixed point of `delayStateMap (constDelayStep p m τ)`. -/
theorem delayStateMap_constDelayStep_zero (p : ℝ → ℝ) (m : ℝ) (τ : ℕ) :
    Dynamics.delayStateMap (constDelayStep p m τ) 0 = 0 :=
  delayStateMap_delayStep_zero p (fun _ _ ↦ m) τ

/-- Iterates of `delayStateMap (delayStep p mFun τ)` recover shifted windows of `delayOrbitOf`. -/
theorem iterate_delayStateMap_delayStep_eq_delayOrbit (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ)
    (τ : ℕ) (init : Fin (τ + 1) → ℝ) (n : ℕ) (i : Fin (τ + 1)) :
    (Dynamics.delayStateMap (delayStep p mFun τ))^[n] init i =
      delayOrbitOf p mFun τ init (n + i.1) :=
  Dynamics.iterate_delayStateMap_eq_delayOrbit (delayStep p mFun τ) init n i

/-- Convergence of iterates of `delayStateMap F` to a constant vector equals convergence of the
scalar delay orbit `delayOrbit F init`. -/
theorem tendsto_delayStateMap_iff_tendsto_delayOrbit_of_step {τ : ℕ}
    (F : (Fin (τ + 1) → ℝ) → ℝ) (init : Fin (τ + 1) → ℝ) (xstar : ℝ) :
    Tendsto (fun n : ℕ ↦ (Dynamics.delayStateMap F)^[n] init) atTop (𝓝 (fun _ ↦ xstar)) ↔
      Tendsto (Dynamics.delayOrbit F init) atTop (𝓝 xstar) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h
    have h0 := h 0
    simpa only [Dynamics.iterate_delayStateMap_eq_delayOrbit, Fin.val_zero, add_zero] using h0
  · intro h i
    have hshift : Tendsto (fun n : ℕ ↦ Dynamics.delayOrbit F init (n + i.1)) atTop (𝓝 xstar) :=
      (tendsto_add_atTop_iff_nat i.1).mpr h
    exact hshift.congr fun n ↦ (Dynamics.iterate_delayStateMap_eq_delayOrbit F init n i).symm

/-- Convergence of iterates of `delayStateMap (delayStep p mFun τ)` to `fun _ ↦ xstar` is
equivalent to convergence of `delayOrbitOf p mFun τ init` to `xstar`. -/
theorem tendsto_delayStateMap_iff_tendsto_delayOrbit (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ)
    (τ : ℕ) (init : Fin (τ + 1) → ℝ) (xstar : ℝ) :
    Tendsto (fun n : ℕ ↦ (Dynamics.delayStateMap (delayStep p mFun τ))^[n] init)
        atTop (𝓝 (fun _ ↦ xstar)) ↔
      Tendsto (delayOrbitOf p mFun τ init) atTop (𝓝 xstar) :=
  tendsto_delayStateMap_iff_tendsto_delayOrbit_of_step (delayStep p mFun τ) init xstar

/-- Global continuity of `constDelayStep p m τ` when `p` is continuous on `ℝ`. -/
theorem continuous_constDelayStep {p : ℝ → ℝ} (hp : Continuous p) (m : ℝ) (τ : ℕ) :
    Continuous (constDelayStep p m τ) := by
  change Continuous fun x : Fin (τ + 1) → ℝ ↦ p (x (Fin.last τ)) * x (Fin.last τ) + m * x 0
  have hlast : Continuous (fun x : Fin (τ + 1) → ℝ ↦ x (Fin.last τ)) := continuous_apply _
  have hzero : Continuous (fun x : Fin (τ + 1) → ℝ ↦ x 0) := continuous_apply _
  exact ((hp.comp hlast).mul hlast).add (continuous_const.mul hzero)

/-- Global continuity of `delayStateMap (constDelayStep p m τ)` when `p` is continuous on `ℝ`.
-/
theorem continuous_delayStateMap_constDelayStep {p : ℝ → ℝ} (hp : Continuous p) (m : ℝ)
    (τ : ℕ) :
    Continuous (Dynamics.delayStateMap (constDelayStep p m τ)) :=
  Dynamics.continuous_delayStateMap (continuous_constDelayStep hp m τ)

/-- Continuity of `constDelayStep p m τ` on a product box `s^(τ+1)` when `p` is continuous
on `s`. -/
theorem continuousOn_constDelayStep {p : ℝ → ℝ} {s : Set ℝ} (hp : ContinuousOn p s) (m : ℝ)
    (τ : ℕ) :
    ContinuousOn (constDelayStep p m τ) (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ s) := by
  let S : Set (Fin (τ + 1) → ℝ) := Set.pi Set.univ fun _ : Fin (τ + 1) ↦ s
  have hlast : ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ x (Fin.last τ)) S :=
    (continuous_apply (Fin.last τ)).continuousOn
  have hpcomp : ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ p (x (Fin.last τ))) S :=
    hp.comp hlast fun x hx ↦ hx (Fin.last τ) (Set.mem_univ _)
  have hzero : ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ x 0) S :=
    (continuous_apply (0 : Fin (τ + 1))).continuousOn
  change ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ p (x (Fin.last τ)) * x (Fin.last τ) + m * x 0) S
  exact (hpcomp.mul hlast).add (continuousOn_const.mul hzero)

/-- Continuity of `delayStateMap (constDelayStep p m τ)` on `nonnegOrthant τ` when `p` is
continuous on `[0, ∞)`. -/
theorem continuousOn_delayStateMap_constDelayStep {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Ici 0))
    (m : ℝ) (τ : ℕ) :
    ContinuousOn (Dynamics.delayStateMap (constDelayStep p m τ)) (nonnegOrthant τ) := by
  have hstep : ContinuousOn (constDelayStep p m τ) (nonnegOrthant τ) := by
    rw [nonnegOrthant_eq_pi]
    exact continuousOn_constDelayStep hp m τ
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [Dynamics.delayStateMap_apply]
  split_ifs with h
  · exact (continuous_apply (⟨i.1 + 1, h⟩ : Fin (τ + 1))).continuousOn
  · exact hstep

/-- Pointwise continuity of `constDelayStep p m τ` at `x` when `p` is continuous at
`x (Fin.last τ)`. -/
theorem continuousAt_constDelayStep {p : ℝ → ℝ} {m : ℝ} {τ : ℕ} {x : Fin (τ + 1) → ℝ}
    (hp : ContinuousAt p (x (Fin.last τ))) :
    ContinuousAt (constDelayStep p m τ) x := by
  change ContinuousAt (fun y : Fin (τ + 1) → ℝ ↦ p (y (Fin.last τ)) * y (Fin.last τ) + m * y 0) x
  have hlast : ContinuousAt (fun y : Fin (τ + 1) → ℝ ↦ y (Fin.last τ)) x :=
    (continuous_apply (Fin.last τ)).continuousAt
  have hpcomp : ContinuousAt (fun y : Fin (τ + 1) → ℝ ↦ p (y (Fin.last τ))) x :=
    ContinuousAt.comp hp hlast
  have hzero : ContinuousAt (fun y : Fin (τ + 1) → ℝ ↦ y 0) x :=
    (continuous_apply (0 : Fin (τ + 1))).continuousAt
  exact (hpcomp.mul hlast).add (continuousAt_const.mul hzero)

/-- Pointwise continuity of `delayStateMap (constDelayStep p m τ)` at `x` when `p` is
continuous at `x (Fin.last τ)`. -/
theorem continuousAt_delayStateMap_constDelayStep {p : ℝ → ℝ} {m : ℝ} {τ : ℕ}
    {x : Fin (τ + 1) → ℝ} (hp : ContinuousAt p (x (Fin.last τ))) :
    ContinuousAt (Dynamics.delayStateMap (constDelayStep p m τ)) x :=
  Dynamics.continuousAt_delayStateMap (continuousAt_constDelayStep hp)

end StateSpaceBridge

/-! ### 2. Nonnegativity and positivity of solutions -/

section Positivity

/-- Every solution starting from the zero initial history remains identically zero. -/
theorem delayOrbitOf_zero_init {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    {init : Fin (τ + 1) → ℝ} (hinit : ∀ i, init i = 0) (k : ℕ) :
    delayOrbitOf p mFun τ init k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < τ + 1
    · rw [delayOrbitOf_lt _ _ _ _ hk]
      exact hinit ⟨k, hk⟩
    · have hkm : k = (k - (τ + 1)) + (τ + 1) := by omega
      rw [hkm, delayOrbitOf_add]
      have ih1 := ih (k - (τ + 1) + τ) (by omega)
      have ih2 := ih (k - (τ + 1)) (by omega)
      rw [ih1, ih2]
      ring

/-- Nonnegative initial histories generate nonnegative orbits whenever `p` and `mFun τ` are
nonnegative on `[0, ∞)`. -/
theorem delayOrbitOf_nonneg {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 ≤ p x) (hm : ∀ x ≥ 0, 0 ≤ mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ) (k : ℕ) :
    0 ≤ delayOrbitOf p mFun τ init k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < τ + 1
    · rw [delayOrbitOf_lt _ _ _ _ hk]
      exact hinit ⟨k, hk⟩
    · have hkm : k = (k - (τ + 1)) + (τ + 1) := by omega
      rw [hkm, delayOrbitOf_add]
      have h1 : 0 ≤ delayOrbitOf p mFun τ init (k - (τ + 1) + τ) :=
        ih (k - (τ + 1) + τ) (by omega)
      have h2 : 0 ≤ delayOrbitOf p mFun τ init (k - (τ + 1)) :=
        ih (k - (τ + 1)) (by omega)
      exact add_nonneg (mul_nonneg (hp _ h1) h1) (mul_nonneg (hm _ h2) h2)

/-- Nonnegative initial histories generate nonnegative orbits under `IsMatureSurvival p` and
nonnegative `mFun τ`. -/
theorem delayOrbitOf_nonneg_of_isMatureSurvival {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    {mFun : ℕ → ℝ → ℝ} {τ : ℕ} (hm : ∀ x ≥ 0, 0 ≤ mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ) (k : ℕ) :
    0 ≤ delayOrbitOf p mFun τ init k :=
  delayOrbitOf_nonneg (fun _ hx ↦ hp.nonneg hx) hm hinit k

private lemma delayOrbitOf_pos_from {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 < p x) (hm : ∀ x ≥ 0, 0 ≤ mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ)
    {N : ℕ} (hNτ : τ ≤ N) (hN : 0 < delayOrbitOf p mFun τ init N) :
    ∀ k ≥ N, 0 < delayOrbitOf p mFun τ init k := by
  have hnn : ∀ n, 0 ≤ delayOrbitOf p mFun τ init n :=
    delayOrbitOf_nonneg (fun x hx ↦ (hp x hx).le) hm hinit
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hN
  | succ d ih =>
    have hd : τ ≤ N + d := by omega
    have hstep : N + (d + 1) = (N + d - τ) + (τ + 1) := by omega
    rw [hstep, delayOrbitOf_add]
    have hidx : N + d - τ + τ = N + d := by omega
    rw [hidx]
    have hcur : 0 < delayOrbitOf p mFun τ init (N + d) := ih (by omega)
    have h1 : 0 < p (delayOrbitOf p mFun τ init (N + d)) * delayOrbitOf p mFun τ init (N + d) :=
      mul_pos (hp _ hcur.le) hcur
    have h2 : 0 ≤ mFun τ (delayOrbitOf p mFun τ init (N + d - τ)) *
        delayOrbitOf p mFun τ init (N + d - τ) :=
      mul_nonneg (hm _ (hnn _)) (hnn _)
    linarith

/-- Strictly positive initial histories stay strictly positive for all time when `p > 0` and
`mFun τ ≥ 0` on `[0, ∞)`. -/
theorem delayOrbitOf_pos_of_posOrthant {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 < p x) (hm : ∀ x ≥ 0, 0 ≤ mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ posOrthant τ) (k : ℕ) :
    0 < delayOrbitOf p mFun τ init k := by
  by_cases hk : k < τ + 1
  · rw [delayOrbitOf_lt _ _ _ _ hk]
    exact hinit ⟨k, hk⟩
  · have hlast : 0 < delayOrbitOf p mFun τ init τ := by
      rw [delayOrbitOf_lt _ _ _ _ (Nat.lt_succ_self τ)]
      exact hinit (Fin.last τ)
    exact delayOrbitOf_pos_from hp hm (posOrthant_subset_nonnegOrthant τ hinit)
      le_rfl hlast k (by omega)

/-- Strictly positive initial histories stay strictly positive for all time under
`IsMatureSurvival p` and `mFun τ ≥ 0`. -/
theorem delayOrbitOf_pos_of_posOrthant_of_isMatureSurvival {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    {mFun : ℕ → ℝ → ℝ} {τ : ℕ} (hm : ∀ x ≥ 0, 0 ≤ mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ posOrthant τ) (k : ℕ) :
    0 < delayOrbitOf p mFun τ init k :=
  delayOrbitOf_pos_of_posOrthant (fun _ hx ↦ hp.pos hx) hm hinit k

/-- Sharp coordinate-level positivity threshold: if `init ∈ nonnegOrthant τ` has `0 < init i₀`,
then `delayOrbitOf p mFun τ init k > 0` for all `k ≥ τ` when `i₀ = Fin.last τ`, and for all
`k ≥ i₀.1 + (τ + 1)` otherwise (and in particular for all `k ≥ 2 * τ`). -/
theorem delayOrbitOf_pos_ge_of_pos_coord {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 < p x) (hm : ∀ x ≥ 0, 0 < mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ)
    {i₀ : Fin (τ + 1)} (hi₀ : 0 < init i₀) {k : ℕ}
    (hk : (if i₀.1 = τ then τ else i₀.1 + (τ + 1)) ≤ k) :
    0 < delayOrbitOf p mFun τ init k := by
  have hm_nn : ∀ x ≥ 0, 0 ≤ mFun τ x := fun x hx ↦ (hm x hx).le
  have hnn : ∀ n, 0 ≤ delayOrbitOf p mFun τ init n :=
    delayOrbitOf_nonneg (fun x hx ↦ (hp x hx).le) hm_nn hinit
  by_cases hi : i₀.1 = τ
  · simp only [hi, ↓reduceIte] at hk
    have hτ : 0 < delayOrbitOf p mFun τ init τ := by
      rw [delayOrbitOf_lt _ _ _ _ (Nat.lt_succ_self τ)]
      have heq : (⟨τ, Nat.lt_succ_self τ⟩ : Fin (τ + 1)) = i₀ := Fin.ext hi.symm
      simpa [heq] using hi₀
    exact delayOrbitOf_pos_from hp hm_nn hinit le_rfl hτ k hk
  · simp only [hi, ↓reduceIte] at hk
    have hstart : 0 < delayOrbitOf p mFun τ init (i₀.1 + (τ + 1)) := by
      rw [delayOrbitOf_add]
      have h0 : delayOrbitOf p mFun τ init i₀.1 = init i₀ := by
        rw [delayOrbitOf_lt _ _ _ _ i₀.isLt]
      have h1 : 0 ≤ p (delayOrbitOf p mFun τ init (i₀.1 + τ)) *
          delayOrbitOf p mFun τ init (i₀.1 + τ) :=
        mul_nonneg (hp _ (hnn _)).le (hnn _)
      have h2 : 0 < mFun τ (delayOrbitOf p mFun τ init i₀.1) *
          delayOrbitOf p mFun τ init i₀.1 := by
        rw [h0]
        exact mul_pos (hm _ hi₀.le) hi₀
      linarith
    exact delayOrbitOf_pos_from hp hm_nn hinit (by omega) hstart k hk

/-- Every nontrivial nonnegative initial history yields a strictly positive orbit for all
`k > 2 * τ` when `p > 0` and `mFun τ > 0` on `[0, ∞)`. -/
theorem delayOrbitOf_pos_of_nontrivial {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 < p x) (hm : ∀ x ≥ 0, 0 < mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nontrivialNonneg τ)
    {k : ℕ} (hk : 2 * τ < k) :
    0 < delayOrbitOf p mFun τ init k := by
  obtain ⟨i₀, hi₀⟩ := hinit.2
  have hle : (if i₀.1 = τ then τ else i₀.1 + (τ + 1)) ≤ k := by
    split_ifs with h
    · omega
    · have hi_lt : i₀.1 < τ := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i₀.isLt) h
      omega
  exact delayOrbitOf_pos_ge_of_pos_coord hp hm (nontrivialNonneg_subset_nonnegOrthant τ hinit)
    hi₀ hle

/-- Every nontrivial nonnegative initial history yields a strictly positive orbit for all
`k > 2 * τ` under `IsMatureSurvival p` and `mFun τ > 0` on `[0, ∞)`. -/
theorem delayOrbitOf_pos_of_nontrivial_of_isMatureSurvival {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    {mFun : ℕ → ℝ → ℝ} {τ : ℕ} (hm : ∀ x ≥ 0, 0 < mFun τ x)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nontrivialNonneg τ)
    {k : ℕ} (hk : 2 * τ < k) :
    0 < delayOrbitOf p mFun τ init k :=
  delayOrbitOf_pos_of_nontrivial (fun _ hx ↦ hp.pos hx) hm hinit hk

end Positivity

/-! ### 3. Unboundedness when immature recruitment is bounded below above `1` -/

section Unboundedness

/-- If `p ≥ 0` on `[0, ∞)` and `mFun τ x ≥ mLow > 1` for all `x ≥ 0`, then every orbit from a
nontrivial nonnegative initial history is unbounded above. -/
theorem delayOrbitOf_unbounded_of_lower_bound_gt_one {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 ≤ p x) {mLow : ℝ} (hmLow : 1 < mLow)
    (hm : ∀ x ≥ 0, mLow ≤ mFun τ x) {init : Fin (τ + 1) → ℝ}
    (hinit : init ∈ nontrivialNonneg τ) :
    ∀ B : ℝ, ∃ k : ℕ, B < delayOrbitOf p mFun τ init k := by
  have hm_nn : ∀ x ≥ 0, 0 ≤ mFun τ x := fun x hx ↦ (zero_lt_one.trans hmLow).le.trans (hm x hx)
  have hnn : ∀ n, 0 ≤ delayOrbitOf p mFun τ init n :=
    delayOrbitOf_nonneg hp hm_nn (nontrivialNonneg_subset_nonnegOrthant τ hinit)
  obtain ⟨i₀, hi₀⟩ := hinit.2
  have hgeom : ∀ j : ℕ, mLow ^ j * init i₀ ≤
      delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1)) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, zero_mul, add_zero]
      rw [delayOrbitOf_lt _ _ _ _ i₀.isLt]
    | succ j ih =>
      have hidx : i₀.1 + (j + 1) * (τ + 1) = (i₀.1 + j * (τ + 1)) + (τ + 1) := by ring
      rw [hidx, delayOrbitOf_add]
      have h1 : 0 ≤ p (delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1) + τ)) *
          delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1) + τ) :=
        mul_nonneg (hp _ (hnn _)) (hnn _)
      have hm_step : mLow ≤ mFun τ (delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1))) :=
        hm _ (hnn _)
      have hmul : mLow * (mLow ^ j * init i₀) ≤
          mFun τ (delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1))) *
            delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1)) :=
        mul_le_mul hm_step ih (mul_nonneg (pow_nonneg (zero_lt_one.trans hmLow).le j) hi₀.le)
          (hm_nn _ (hnn _))
      calc mLow ^ (j + 1) * init i₀ = mLow * (mLow ^ j * init i₀) := by rw [pow_succ']; ring
        _ ≤ mFun τ (delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1))) *
            delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1)) := hmul
        _ ≤ p (delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1) + τ)) *
              delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1) + τ) +
            mFun τ (delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1))) *
              delayOrbitOf p mFun τ init (i₀.1 + j * (τ + 1)) := le_add_of_nonneg_left h1
  intro B
  obtain ⟨j, hj⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hmLow).eventually_gt_atTop (B / init i₀)).exists
  have hB : B < mLow ^ j * init i₀ := (div_lt_iff₀ hi₀).mp hj
  exact ⟨i₀.1 + j * (τ + 1), hB.trans_le (hgeom j)⟩

/-- Range of an unbounded orbit from `delayOrbitOf_unbounded_of_lower_bound_gt_one` is not
bounded above. -/
theorem not_bddAbove_delayOrbitOf_of_lower_bound_gt_one {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 ≤ p x) {mLow : ℝ} (hmLow : 1 < mLow)
    (hm : ∀ x ≥ 0, mLow ≤ mFun τ x) {init : Fin (τ + 1) → ℝ}
    (hinit : init ∈ nontrivialNonneg τ) :
    ¬ BddAbove (Set.range (delayOrbitOf p mFun τ init)) := by
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := delayOrbitOf_unbounded_of_lower_bound_gt_one hp hmLow hm hinit B
  exact absurd (hB ⟨k, rfl⟩) hk.not_ge

/-- Guarded `sInf` formulation: if `mFun τ '' Set.Ici 0` is bounded below with
`1 < sInf (mFun τ '' Set.Ici 0)` and `p ≥ 0` on `[0, ∞)`, then every orbit from a nontrivial
nonnegative initial history is unbounded above. -/
theorem delayOrbitOf_unbounded_of_inf_gt_one {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 ≤ p x) (hbdd : BddBelow (mFun τ '' Set.Ici 0))
    (hm : 1 < sInf (mFun τ '' Set.Ici 0)) {init : Fin (τ + 1) → ℝ}
    (hinit : init ∈ nontrivialNonneg τ) :
    ∀ B : ℝ, ∃ k : ℕ, B < delayOrbitOf p mFun τ init k :=
  delayOrbitOf_unbounded_of_lower_bound_gt_one hp hm
    (fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩) hinit

/-- Range of an unbounded orbit under the guarded `sInf` hypothesis is not bounded above. -/
theorem not_bddAbove_delayOrbitOf_of_inf_gt_one {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    (hp : ∀ x ≥ 0, 0 ≤ p x) (hbdd : BddBelow (mFun τ '' Set.Ici 0))
    (hm : 1 < sInf (mFun τ '' Set.Ici 0)) {init : Fin (τ + 1) → ℝ}
    (hinit : init ∈ nontrivialNonneg τ) :
    ¬ BddAbove (Set.range (delayOrbitOf p mFun τ init)) := by
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := delayOrbitOf_unbounded_of_inf_gt_one hp hbdd hm hinit B
  exact absurd (hB ⟨k, rfl⟩) hk.not_ge

end Unboundedness

/-! ### 4. Counterexample and sharp repair for boundedness under initial vs. uniform bounds -/

section Boundedness

private lemma errBoundP_mul_id_le {x : ℝ} (hx : 0 ≤ x) :
    x * (1 / (1 + x)) ≤ 1 := by
  have hden : 0 < 1 + x := by linarith
  rw [mul_one_div, div_le_one hden]
  linarith

private lemma errBoundP_mul_id_tendsto :
    Tendsto (fun x : ℝ ↦ x * (1 / (1 + x))) atTop (𝓝 1) := by
  have hfun : ∀ᶠ x : ℝ in atTop, x * (1 / (1 + x)) = 1 - (1 + x)⁻¹ := by
    refine eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩
    have hden : (1 + x : ℝ) ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hlin : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
    tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M - 1, fun x hx ↦ by linarith⟩
  have hlim : Tendsto (fun x : ℝ ↦ 1 - (1 + x)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hlin)
  exact hlim.congr' (hfun.mono fun _ h ↦ h.symm)

private lemma errBoundPTilde_contDiff :
    ContDiff ℝ 1 (fun x : ℝ ↦ (1 / 16 + 16 * x ^ 2) / (1 + 16 * x ^ 2)) := by
  have hnum : ContDiff ℝ 1 (fun x : ℝ ↦ (1 / 16 : ℝ) + 16 * x ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hden : ContDiff ℝ 1 (fun x : ℝ ↦ (1 : ℝ) + 16 * x ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hne : ∀ x : ℝ, (1 : ℝ) + 16 * x ^ 2 ≠ 0 := fun x ↦ by positivity
  exact hnum.div hden hne

private lemma propBound_step_ge {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {init : Fin (1 + 1) → ℝ}
    (hp_pos : ∀ x ≥ 0, 0 < p x) (hm_ge : ∀ x : ℝ, 1 / 12 ≤ x → (5 / 4 : ℝ) ≤ mFun 1 x)
    {t : ℕ} {c : ℝ} (hc : 1 / 12 ≤ c) (ht : c ≤ delayOrbitOf p mFun 1 init t)
    (ht1 : 0 ≤ delayOrbitOf p mFun 1 init (t + 1)) :
    (5 / 4 : ℝ) * c ≤ delayOrbitOf p mFun 1 init (t + 2) := by
  have hstep := delayOrbitOf_add p mFun 1 init t
  rw [show t + (1 + 1) = t + 2 by ring] at hstep
  have hp_nn : 0 ≤ p (delayOrbitOf p mFun 1 init (t + 1)) *
      delayOrbitOf p mFun 1 init (t + 1) := mul_nonneg (hp_pos _ ht1).le ht1
  have hm_t : (5 / 4 : ℝ) ≤ mFun 1 (delayOrbitOf p mFun 1 init t) := hm_ge _ (hc.trans ht)
  have hmul : (5 / 4 : ℝ) * c ≤ mFun 1 (delayOrbitOf p mFun 1 init t) *
      delayOrbitOf p mFun 1 init t :=
    mul_le_mul hm_t ht (by linarith) (by linarith)
  linarith

/-- Counterexample showing that bounding `m(τ, x)` only at the initial history `init` (together
with `IsMatureSurvival p`, smooth `g > 0` increasing in `τ`, smooth `pTilde ∈ (0, 1]`,
`p 0 + mBar > 1`, `mBar < 1`, and finite `lim_{x→∞} x p(x)`) does not guarantee boundedness of
positive solutions. -/
theorem propBound_counterexample :
    ∃ (p : ℝ → ℝ) (g pTilde mFun : ℕ → ℝ → ℝ) (init : Fin (1 + 1) → ℝ),
      IsMatureSurvival p ∧
      (∀ x ≥ 0, 0 < p x) ∧
      (∀ x ≥ 0, x * p x ≤ 1) ∧
      Tendsto (fun x : ℝ ↦ x * p x) atTop (𝓝 1) ∧
      (∀ τ x, 0 < g τ x) ∧
      (∀ τ, ContDiff ℝ 1 (g τ)) ∧
      (∀ τ₁ τ₂ x, τ₁ < τ₂ → g τ₁ x < g τ₂ x) ∧
      (∀ τ x, 0 < pTilde τ x ∧ pTilde τ x ≤ 1) ∧
      (∀ τ, ContDiff ℝ 1 (pTilde τ)) ∧
      (∀ τ x, mFun τ x = g τ x * pTilde τ x) ∧
      init ∈ posOrthant 1 ∧
      init ∈ nonnegOrthant 1 ∧
      max (mFun 1 (init 0)) (mFun 1 (init 1)) = 41 / 52 ∧
      (41 / 52 : ℝ) < 1 ∧
      1 < p 0 + max (mFun 1 (init 0)) (mFun 1 (init 1)) ∧
      (∀ B : ℝ, ∃ k : ℕ, B < delayOrbitOf p mFun 1 init k) ∧
      ¬ BddAbove (Set.range (delayOrbitOf p mFun 1 init)) := by
  let p : ℝ → ℝ := fun z ↦ 1 / (1 + z)
  let g : ℕ → ℝ → ℝ := fun τ _ ↦ 4 * ((τ : ℝ) + 1)
  let pTilde : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 16 + 16 * x ^ 2) / (1 + 16 * x ^ 2)
  let mFun : ℕ → ℝ → ℝ := fun τ x ↦ g τ x * pTilde τ x
  let init : Fin (1 + 1) → ℝ := fun _ ↦ 1 / 20
  have hp_surv : IsMatureSurvival p := isMatureSurvival_one_div_one_add
  have hp_pos : ∀ x ≥ 0, 0 < p x := fun _ hx ↦ hp_surv.pos hx
  have hg_pos : ∀ τ x, 0 < g τ x := fun τ _ ↦ by dsimp [g]; positivity
  have hpT_bounds : ∀ τ x, 0 < pTilde τ x ∧ pTilde τ x ≤ 1 := fun _ x ↦ by
    dsimp [pTilde]
    have hden : 0 < 1 + 16 * x ^ 2 := by positivity
    refine ⟨div_pos (by positivity) hden, (div_le_one hden).mpr (by linarith)⟩
  have hm_init : mFun 1 (1 / 20) = 41 / 52 := by dsimp [mFun, g, pTilde]; norm_num
  have hm_ge : ∀ x : ℝ, 1 / 12 ≤ x → (5 / 4 : ℝ) ≤ mFun 1 x := fun x hx ↦ by
    dsimp [mFun, g, pTilde]
    have hden : 0 < 1 + 16 * x ^ 2 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hden]
    have hsq : (1 / 144 : ℝ) ≤ x ^ 2 := by nlinarith
    push_cast
    nlinarith
  let y : ℕ → ℝ := delayOrbitOf p mFun 1 init
  have hy0 : y 0 = 1 / 20 := by
    change delayOrbitOf p mFun 1 init 0 = 1 / 20; rw [delayOrbitOf_lt _ _ _ _ (by omega)]
  have hy1 : y 1 = 1 / 20 := by
    change delayOrbitOf p mFun 1 init 1 = 1 / 20; rw [delayOrbitOf_lt _ _ _ _ (by omega)]
  have hy2 : y 2 = 1901 / 21840 := by
    have hstep := delayOrbitOf_add p mFun 1 init 0
    change y 2 = p (y 1) * y 1 + mFun 1 (y 0) * y 0 at hstep
    rw [hstep, hy0, hy1, hm_init]; dsimp [p]; norm_num
  have hy2_gt : (1 / 12 : ℝ) < y 2 := by rw [hy2]; norm_num
  have hy3_gt : (1 / 12 : ℝ) < y 3 := by
    have hstep := delayOrbitOf_add p mFun 1 init 1
    change y 3 = p (y 2) * y 2 + mFun 1 (y 1) * y 1 at hstep
    have hp2 : (1 / 13 : ℝ) < p (y 2) * y 2 := by
      dsimp [p]
      have hden : 0 < 1 + y 2 := by linarith
      rw [one_div_mul_eq_div, lt_div_iff₀ hden]; linarith
    rw [hstep, hy1, hm_init]; linarith
  have hy_geom : ∀ k : ℕ,
      (5 / 4 : ℝ) ^ k * (1 / 12) ≤ y (2 * k + 2) ∧
        (5 / 4 : ℝ) ^ k * (1 / 12) ≤ y (2 * k + 3) := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, mul_zero, zero_add]
      exact ⟨hy2_gt.le, hy3_gt.le⟩
    | succ k ih =>
      have hc : (1 / 12 : ℝ) ≤ (5 / 4 : ℝ) ^ k * (1 / 12) := by
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5 / 4) (n := k)]
      have heven : (5 / 4 : ℝ) ^ (k + 1) * (1 / 12) ≤ y (2 * (k + 1) + 2) := by
        rw [pow_succ', mul_assoc, show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring]
        exact propBound_step_ge hp_pos hm_ge hc ih.1 (by linarith [ih.2])
      have hodd : (5 / 4 : ℝ) ^ (k + 1) * (1 / 12) ≤ y (2 * (k + 1) + 3) := by
        rw [pow_succ', mul_assoc, show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by ring]
        have hnn_next : 0 ≤ delayOrbitOf p mFun 1 init ((2 * k + 3) + 1) := by
          rw [show (2 * k + 3) + 1 = 2 * (k + 1) + 2 by ring]
          exact (by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ (k + 1) * (1 / 12)).trans heven
        exact propBound_step_ge hp_pos hm_ge hc ih.2 hnn_next
      exact ⟨heven, hodd⟩
  have hunbdd : ∀ B : ℝ, ∃ k : ℕ, B < y k := fun B ↦ by
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 5 / 4)).eventually_gt_atTop (12 * B)).exists
    have hBk : B < (5 / 4 : ℝ) ^ k * (1 / 12) := by linarith
    exact ⟨2 * k + 2, hBk.trans_le (hy_geom k).1⟩
  refine ⟨p, g, pTilde, mFun, init, hp_surv, hp_pos, fun _ hx ↦ errBoundP_mul_id_le hx,
    errBoundP_mul_id_tendsto, hg_pos, fun _ ↦ contDiff_const, fun τ₁ τ₂ _ hτ ↦ ?_, hpT_bounds,
    fun _ ↦ errBoundPTilde_contDiff, fun _ _ ↦ rfl, fun _ ↦ by dsimp [init]; norm_num,
    fun _ ↦ by dsimp [init]; norm_num, ?_, by norm_num, ?_, hunbdd, ?_⟩
  · dsimp [g]
    have hlt : (τ₁ : ℝ) < (τ₂ : ℝ) := Nat.cast_lt.mpr hτ
    linarith
  · change max (mFun 1 (1 / 20)) (mFun 1 (1 / 20)) = 41 / 52
    rw [hm_init]
    norm_num
  · change 1 < p 0 + max (mFun 1 (1 / 20)) (mFun 1 (1 / 20))
    rw [hm_init]
    dsimp [p]
    norm_num
  · rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := hunbdd B
    exact absurd (hB ⟨k, rfl⟩) hk.not_ge

/-- Explicit uniform upper bound `delayOrbitOf p mFun τ init k ≤ max_{i} init i` when
`p x ≤ p 0`, `mFun τ x ≤ mBar`, and `p 0 + mBar ≤ 1` for all `x ≥ 0`. -/
theorem delayOrbitOf_le_initMax_of_add_le_one {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    {mBar : ℝ} (hp_nn : ∀ x ≥ 0, 0 ≤ p x) (hp_le : ∀ x ≥ 0, p x ≤ p 0)
    (hm_nn : ∀ x ≥ 0, 0 ≤ mFun τ x) (hm_le : ∀ x ≥ 0, mFun τ x ≤ mBar)
    (hsum : p 0 + mBar ≤ 1) {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ) :
    ∀ k : ℕ, delayOrbitOf p mFun τ init k ≤ Finset.univ.sup' Finset.univ_nonempty init := by
  let N₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty init
  have hN₀_nn : 0 ≤ N₀ := (hinit 0).trans (Finset.le_sup' init (Finset.mem_univ (0 : Fin (τ + 1))))
  have hmBar_nn : 0 ≤ mBar := (hm_nn 0 le_rfl).trans (hm_le 0 le_rfl)
  have hnn : ∀ n, 0 ≤ delayOrbitOf p mFun τ init n := delayOrbitOf_nonneg hp_nn hm_nn hinit
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < τ + 1
    · rw [delayOrbitOf_lt _ _ _ _ hk]
      exact Finset.le_sup' init (Finset.mem_univ ⟨k, hk⟩)
    · have hkm : k = (k - (τ + 1)) + (τ + 1) := by omega
      rw [hkm, delayOrbitOf_add]
      have ih1 : delayOrbitOf p mFun τ init (k - (τ + 1) + τ) ≤ N₀ :=
        ih (k - (τ + 1) + τ) (by omega)
      have ih2 : delayOrbitOf p mFun τ init (k - (τ + 1)) ≤ N₀ :=
        ih (k - (τ + 1)) (by omega)
      have h1 : p (delayOrbitOf p mFun τ init (k - (τ + 1) + τ)) *
          delayOrbitOf p mFun τ init (k - (τ + 1) + τ) ≤ p 0 * N₀ :=
        mul_le_mul (hp_le _ (hnn _)) ih1 (hnn _) (hp_nn 0 le_rfl)
      have h2 : mFun τ (delayOrbitOf p mFun τ init (k - (τ + 1))) *
          delayOrbitOf p mFun τ init (k - (τ + 1)) ≤ mBar * N₀ :=
        mul_le_mul (hm_le _ (hnn _)) ih2 (hnn _) hmBar_nn
      calc p (delayOrbitOf p mFun τ init (k - (τ + 1) + τ)) *
              delayOrbitOf p mFun τ init (k - (τ + 1) + τ) +
            mFun τ (delayOrbitOf p mFun τ init (k - (τ + 1))) *
              delayOrbitOf p mFun τ init (k - (τ + 1))
          ≤ p 0 * N₀ + mBar * N₀ := add_le_add h1 h2
        _ = (p 0 + mBar) * N₀ := by ring
        _ ≤ 1 * N₀ := mul_le_mul_of_nonneg_right hsum hN₀_nn
        _ = N₀ := one_mul N₀

/-- Under the strict threshold `p 0 + mBar < 1`, orbits converge to `0` (hence are bounded). -/
theorem delayOrbitOf_tendsto_zero_of_add_lt_one {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    {mBar : ℝ} (hp_nn : ∀ x ≥ 0, 0 ≤ p x) (hp_le : ∀ x ≥ 0, p x ≤ p 0)
    (hm_nn : ∀ x ≥ 0, 0 ≤ mFun τ x) (hm_le : ∀ x ≥ 0, mFun τ x ≤ mBar)
    (hsum : p 0 + mBar < 1) {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ) :
    Tendsto (delayOrbitOf p mFun τ init) atTop (𝓝 0) := by
  let c : Fin (τ + 1) → ℝ := fun i ↦
    (if i = Fin.last τ then p 0 else 0) + (if i = 0 then mBar else 0)
  have hmBar_nn : 0 ≤ mBar := (hm_nn 0 le_rfl).trans (hm_le 0 le_rfl)
  have hc_nn : ∀ i : Fin (τ + 1), 0 ≤ c i := fun i ↦ by
    dsimp [c]
    positivity [hp_nn 0 le_rfl]
  have hc_sum : ∑ i : Fin (τ + 1), c i < 1 := by
    have hsum_eq : ∑ i : Fin (τ + 1), c i = p 0 + mBar := by
      simp [c, Finset.sum_add_distrib]
    linarith
  have hF_nn : ∀ x : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ delayStep p mFun τ x :=
    fun x hx ↦ add_nonneg (mul_nonneg (hp_nn _ (hx _)) (hx _)) (mul_nonneg (hm_nn _ (hx _)) (hx _))
  have hF_le : ∀ x : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ x i) →
      delayStep p mFun τ x ≤ ∑ i, c i * x i := fun x hx ↦ by
    have hsum_x : ∑ i : Fin (τ + 1), c i * x i = p 0 * x (Fin.last τ) + mBar * x 0 := by
      simp [c, add_mul, Finset.sum_add_distrib, ite_mul]
    rw [hsum_x, delayStep_apply]
    exact add_le_add (mul_le_mul_of_nonneg_right (hp_le _ (hx _)) (hx _))
      (mul_le_mul_of_nonneg_right (hm_le _ (hx _)) (hx _))
  have hgas := Dynamics.isDiscreteGloballyAsymptoticallyStableIn_nonneg_delayStateMap_of_sum_lt_one
    hc_nn hc_sum hF_nn hF_le
  exact (tendsto_delayStateMap_iff_tendsto_delayOrbit p mFun τ init 0).mp (hgas.tendsto hinit)

/-- Explicit uniform upper bound `max (max_{i} init i) (M / (1 - mBar))` and asymptotic
`limsup` bound `M / (1 - mBar)` under `mFun τ x ≤ mBar < 1` and `x * p x ≤ M` on `[0, ∞)`. -/
theorem delayOrbitOf_le_max_and_limsup_of_mBar_lt_one {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    {mBar M : ℝ} (hp_nn : ∀ x ≥ 0, 0 ≤ p x) (hm_nn : ∀ x ≥ 0, 0 ≤ mFun τ x)
    (hm_le : ∀ x ≥ 0, mFun τ x ≤ mBar) (hmBar : mBar < 1)
    (hbound : ∀ x ≥ 0, x * p x ≤ M)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ) :
    (∀ k : ℕ, delayOrbitOf p mFun τ init k ≤
        max (Finset.univ.sup' Finset.univ_nonempty init) (M / (1 - mBar))) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, delayOrbitOf p mFun τ init k < M / (1 - mBar) + ε) ∧
      Filter.limsup (delayOrbitOf p mFun τ init) atTop ≤ M / (1 - mBar) := by
  let y : ℕ → ℝ := delayOrbitOf p mFun τ init
  have hmBar_nn : 0 ≤ mBar := (hm_nn 0 le_rfl).trans (hm_le 0 le_rfl)
  have h1m : 0 < 1 - mBar := sub_pos.mpr hmBar
  have hnn : ∀ n, 0 ≤ y n := delayOrbitOf_nonneg hp_nn hm_nn hinit
  let B : ℝ := max (Finset.univ.sup' Finset.univ_nonempty init) (M / (1 - mBar))
  have hB_ge : M / (1 - mBar) ≤ B := le_max_right _ _
  have hB_rec : M + mBar * B ≤ B := by
    have hMB : M ≤ (1 - mBar) * B := (div_le_iff₀' h1m).mp hB_ge
    linarith
  have hle_B : ∀ k : ℕ, y k ≤ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < τ + 1
      · change delayOrbitOf p mFun τ init k ≤ B
        rw [delayOrbitOf_lt _ _ _ _ hk]
        exact (Finset.le_sup' init (Finset.mem_univ ⟨k, hk⟩)).trans (le_max_left _ _)
      · have hkm : k = (k - (τ + 1)) + (τ + 1) := by omega
        have hy_step := delayOrbitOf_add p mFun τ init (k - (τ + 1))
        rw [← hkm] at hy_step
        change y k = p (y (k - (τ + 1) + τ)) * y (k - (τ + 1) + τ) +
          mFun τ (y (k - (τ + 1))) * y (k - (τ + 1)) at hy_step
        have hp_le_M : p (y (k - (τ + 1) + τ)) * y (k - (τ + 1) + τ) ≤ M := by
          rw [mul_comm]
          exact hbound _ (hnn _)
        have hm_le_B : mFun τ (y (k - (τ + 1))) * y (k - (τ + 1)) ≤ mBar * B :=
          mul_le_mul (hm_le _ (hnn _)) (ih (k - (τ + 1)) (by omega)) (hnn _) hmBar_nn
        linarith
  let R : Finset ℕ := Finset.range (τ + 1)
  have hR_ne : R.Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero τ)
  let blockMax : ℕ → ℝ := fun j ↦ R.sup' hR_ne fun r ↦ y (j * (τ + 1) + r)
  have hblock_rec : ∀ j ≥ 0, blockMax (j + 1) ≤ mBar * blockMax j + M := fun j _ ↦ by
    refine Finset.sup'_le hR_ne _ fun r hr ↦ ?_
    have hidx : (j + 1) * (τ + 1) + r = (j * (τ + 1) + r) + (τ + 1) := by ring
    have hstep := delayOrbitOf_add p mFun τ init (j * (τ + 1) + r)
    rw [← hidx] at hstep
    change y ((j + 1) * (τ + 1) + r) =
      p (y (j * (τ + 1) + r + τ)) * y (j * (τ + 1) + r + τ) +
        mFun τ (y (j * (τ + 1) + r)) * y (j * (τ + 1) + r) at hstep
    have hp_le_M : p (y (j * (τ + 1) + r + τ)) * y (j * (τ + 1) + r + τ) ≤ M := by
      rw [mul_comm]
      exact hbound _ (hnn _)
    have hy_le : y (j * (τ + 1) + r) ≤ blockMax j :=
      Finset.le_sup' (f := fun s ↦ y (j * (τ + 1) + s)) hr
    have hm_le_b : mFun τ (y (j * (τ + 1) + r)) * y (j * (τ + 1) + r) ≤ mBar * blockMax j :=
      mul_le_mul (hm_le _ (hnn _)) hy_le (hnn _) hmBar_nn
    linarith
  have hev_lt : ∀ ε > 0, ∀ᶠ k in atTop, y k < M / (1 - mBar) + ε := fun ε hε ↦ by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (Dynamics.eventually_lt_add_of_affine_rec hmBar_nn hmBar hblock_rec hε)
    refine eventually_atTop.mpr ⟨J * (τ + 1), fun k hk ↦ ?_⟩
    let j : ℕ := k / (τ + 1)
    let r : ℕ := k % (τ + 1)
    have hdiv : J ≤ j := (Nat.le_div_iff_mul_le (Nat.succ_pos τ)).mpr hk
    have hrem : r ∈ R := Finset.mem_range.mpr (Nat.mod_lt k (Nat.succ_pos τ))
    have hdecomp : j * (τ + 1) + r = k := by
      rw [mul_comm]
      exact Nat.div_add_mod k (τ + 1)
    have hy_le : y k ≤ blockMax j := by
      rw [← hdecomp]
      exact Finset.le_sup' (f := fun s ↦ y (j * (τ + 1) + s)) hrem
    exact hy_le.trans_lt (hJ j hdiv)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop y :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hnn)
  have hlimsup : Filter.limsup y atTop ≤ M / (1 - mBar) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact Filter.limsup_le_of_le hcobdd ((hev_lt ε hε).mono fun _ h ↦ h.le)
  exact ⟨hle_B, hev_lt, hlimsup⟩

/-- Sharp repair for boundedness: under a uniform upper bound `0 ≤ mFun τ x ≤ mBar` on `[0, ∞)`,
nonnegativity of `p`, and either `(∀ x ≥ 0, p x ≤ p 0) ∧ p 0 + mBar ≤ 1` or
`mBar < 1 ∧ ∃ M ≥ 0, ∀ x ≥ 0, x * p x ≤ M`, every orbit from `nonnegOrthant τ` is bounded above. -/
theorem delayOrbitOf_bddAbove_of_uniform_bound {p : ℝ → ℝ} {mFun : ℕ → ℝ → ℝ} {τ : ℕ}
    {mBar : ℝ} (hm_bound : ∀ x ≥ 0, 0 ≤ mFun τ x ∧ mFun τ x ≤ mBar)
    (hp_nn : ∀ x ≥ 0, 0 ≤ p x) {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ)
    (hcases : ((∀ x ≥ 0, p x ≤ p 0) ∧ p 0 + mBar ≤ 1) ∨
      (mBar < 1 ∧ ∃ M ≥ 0, ∀ x ≥ 0, x * p x ≤ M)) :
    BddAbove (Set.range (delayOrbitOf p mFun τ init)) := by
  have hm_nn : ∀ x ≥ 0, 0 ≤ mFun τ x := fun x hx ↦ (hm_bound x hx).1
  have hm_le : ∀ x ≥ 0, mFun τ x ≤ mBar := fun x hx ↦ (hm_bound x hx).2
  rcases hcases with ⟨hp_le, hsum⟩ | ⟨hmBar, M, _, hbound⟩
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty init, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact delayOrbitOf_le_initMax_of_add_le_one hp_nn hp_le hm_nn hm_le hsum hinit k
  · refine ⟨max (Finset.univ.sup' Finset.univ_nonempty init) (M / (1 - mBar)), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (delayOrbitOf_le_max_and_limsup_of_mBar_lt_one hp_nn hm_nn hm_le hmBar hbound
      hinit).1 k

private lemma exists_mul_le_of_continuousOn_of_isBoundedUnder {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Ici 0))
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ x * p x)) :
    ∃ M ≥ 0, ∀ x ≥ 0, x * p x ≤ M := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨R, hR⟩ := eventually_atTop.mp hC
  let R' : ℝ := max R 0
  have hmul_cont : ContinuousOn (fun x : ℝ ↦ x * p x) (Set.Icc 0 R') :=
    continuousOn_id.mul (hp_cont.mono Set.Icc_subset_Ici_self)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hmul_cont
  refine ⟨max (max M₁ C) 0, le_max_right _ _, fun x hx ↦ ?_⟩
  rcases le_total x R' with hx_le | hx_ge
  · have hmem : x * p x ∈ (fun z : ℝ ↦ z * p z) '' Set.Icc 0 R' := ⟨x, ⟨hx, hx_le⟩, rfl⟩
    exact (hM₁ hmem).trans ((le_max_left M₁ C).trans (le_max_left _ _))
  · have hRx : R ≤ x := (le_max_left R 0).trans hx_ge
    exact (hR x hRx).trans ((le_max_right M₁ C).trans (le_max_left _ _))

/-- Corollary replacing the explicit global bound `∃ M ≥ 0, ∀ x ≥ 0, x * p x ≤ M` by
`ContinuousOn p (Set.Ici 0)` and `Filter.IsBoundedUnder (· ≤ ·) atTop (fun x ↦ x * p x)`. -/
theorem delayOrbitOf_bddAbove_of_uniform_bound_continuousOn {p : ℝ → ℝ}
    {mFun : ℕ → ℝ → ℝ} {τ : ℕ} {mBar : ℝ}
    (hm_bound : ∀ x ≥ 0, 0 ≤ mFun τ x ∧ mFun τ x ≤ mBar)
    (hp_nn : ∀ x ≥ 0, 0 ≤ p x) (hp_cont : ContinuousOn p (Set.Ici 0))
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ)
    (hcases : ((∀ x ≥ 0, p x ≤ p 0) ∧ p 0 + mBar ≤ 1) ∨
      (mBar < 1 ∧ Filter.IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ x * p x))) :
    BddAbove (Set.range (delayOrbitOf p mFun τ init)) := by
  refine delayOrbitOf_bddAbove_of_uniform_bound hm_bound hp_nn hinit ?_
  rcases hcases with h1 | ⟨hmBar, hbdd⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hmBar, exists_mul_le_of_continuousOn_of_isBoundedUnder hp_cont hbdd⟩

end Boundedness

/-! ### 5. Equilibria, global extinction, and instability for constant immature survival -/

section ConstantImmatureGeneral

/-- Positive diagonal fixed-point characterization for `constDelayStep p m τ`. -/
theorem constDelayStep_diag_eq_iff_of_pos (p : ℝ → ℝ) (m : ℝ) (τ : ℕ) {x : ℝ} (hx : 0 < x) :
    constDelayStep p m τ (fun _ ↦ x) = x ↔ p x = 1 - m := by
  rw [constDelayStep_diag]
  constructor <;> intro h
  · have hmul : (p x + m - 1) * x = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hx0
    · linarith
    · exact absurd hx0 hx.ne'
  · rw [h]
    ring

/-- When `IsMatureSurvival p` and `p 0 < 1 - m`, `0` is the unique nonnegative diagonal fixed
point of `constDelayStep p m τ`. -/
theorem constDelayStep_eq_zero_iff_of_lt {p : ℝ → ℝ} (hp : IsMatureSurvival p) {m : ℝ}
    (hlt : p 0 < 1 - m) (τ : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    constDelayStep p m τ (fun _ ↦ x) = x ↔ x = 0 := by
  constructor
  · intro hfix
    by_contra hx0
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hpx : p x = 1 - m := (constDelayStep_diag_eq_iff_of_pos p m τ hx_pos).mp hfix
    have hlt_px : p x < p 0 := hp.lt_eval_zero hx_pos
    linarith
  · rintro rfl
    simp

/-- Existence and uniqueness of the positive equilibrium `xstar > 0` satisfying `p xstar = 1 - m`
and `constDelayStep p m τ (fun _ ↦ xstar) = xstar` when `IsMatureSurvival p`, `m < 1`, and
`1 - m < p 0`. -/
theorem constDelayStep_existsUnique_pos_equil {p : ℝ → ℝ} (hp : IsMatureSurvival p) {m : ℝ}
    (hm : m < 1) (hgt : 1 - m < p 0) (τ : ℕ) :
    ∃! xstar : ℝ, 0 < xstar ∧ p xstar = 1 - m ∧
      constDelayStep p m τ (fun _ ↦ xstar) = xstar := by
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hp.tendsto_atTop.eventually (Iio_mem_nhds h1m_pos))
  let b : ℝ := max R 1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hpb : p b < 1 - m := hR b (le_max_left R 1)
  have hcont : ContinuousOn p (Set.Icc 0 b) := hp.continuousOn.mono Set.Icc_subset_Ici_self
  have hmem : (1 - m) ∈ Set.Icc (p b) (p 0) := ⟨hpb.le, hgt.le⟩
  obtain ⟨xstar, hxstar_mem, hxstar_eq⟩ := intermediate_value_Icc' hb_pos.le hcont hmem
  have hxstar_pos : 0 < xstar := by
    rcases eq_or_lt_of_le hxstar_mem.1 with h0 | hpos
    · rw [h0, hxstar_eq] at hgt
      exact absurd hgt (lt_irrefl _)
    · exact hpos
  refine ⟨xstar, ⟨hxstar_pos, hxstar_eq,
    (constDelayStep_diag_eq_iff_of_pos p m τ hxstar_pos).mpr hxstar_eq⟩, ?_⟩
  rintro y ⟨hy_pos, hy_eq, _⟩
  exact hp.strictAntiOn_Ioi.injOn hy_pos hxstar_pos (hy_eq.trans hxstar_eq.symm)

private lemma hasDerivAt_mul_self_at_zero {p : ℝ → ℝ} (hp : ContinuousAt p 0) :
    HasDerivAt (fun t : ℝ ↦ p t * t) (p 0) 0 := by
  rw [hasDerivAt_iff_tendsto]
  have hlim : Tendsto (fun t : ℝ ↦ |p t - p 0|) (𝓝 0) (𝓝 0) := by
    have hsub : ContinuousAt (fun t : ℝ ↦ p t - p 0) 0 := hp.sub continuousAt_const
    have habs : ContinuousAt (fun t : ℝ ↦ |p t - p 0|) 0 := hsub.abs
    have h0 : |p 0 - p 0| = 0 := by simp
    simpa [ContinuousAt, h0] using habs
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun t ↦ ?_) hlim
  simp only [sub_zero, mul_zero, smul_eq_mul, Real.norm_eq_abs]
  by_cases ht : t = 0
  · subst ht; simp
  · have hrew : p t * t - t * p 0 = (p t - p 0) * t := by ring
    rw [hrew, abs_mul, mul_comm |p t - p 0| |t|, ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

/-- Below the persistence threshold (`p 0 < 1 - m`), `0` is globally asymptotically stable on
`nonnegOrthant τ` under `delayStateMap (constDelayStep p m τ)`. -/
theorem constDelay_zero_gas_of_lt {p : ℝ → ℝ} (hp : IsMatureSurvival p) {m : ℝ} (hm : 0 ≤ m)
    (hlt : p 0 < 1 - m) (τ : ℕ) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (Dynamics.delayStateMap (constDelayStep p m τ)) (nonnegOrthant τ) 0 := by
  let c : Fin (τ + 1) → ℝ := fun i ↦
    (if i = Fin.last τ then p 0 else 0) + (if i = 0 then m else 0)
  have hc_nn : ∀ i : Fin (τ + 1), 0 ≤ c i := fun i ↦ by
    dsimp [c]
    positivity [hp.eval_zero_pos.le]
  have hc_sum : ∑ i : Fin (τ + 1), c i < 1 := by
    have hsum_eq : ∑ i : Fin (τ + 1), c i = p 0 + m := by
      simp [c, Finset.sum_add_distrib]
    linarith
  have hF_nn : ∀ x : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ constDelayStep p m τ x :=
    fun x hx ↦ add_nonneg (mul_nonneg (hp.nonneg (hx _)) (hx _)) (mul_nonneg hm (hx _))
  have hF_le : ∀ x : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ x i) →
      constDelayStep p m τ x ≤ ∑ i, c i * x i := fun x hx ↦ by
    have hsum_x : ∑ i : Fin (τ + 1), c i * x i = p 0 * x (Fin.last τ) + m * x 0 := by
      simp [c, add_mul, Finset.sum_add_distrib, ite_mul]
    rw [hsum_x, constDelayStep_apply]
    exact add_le_add (mul_le_mul_of_nonneg_right (hp.le_eval_zero (hx _)) (hx _)) le_rfl
  exact Dynamics.isDiscreteGloballyAsymptoticallyStableIn_nonneg_delayStateMap_of_sum_lt_one
    hc_nn hc_sum hF_nn hF_le

/-- Relative local asymptotic stability corollary of `constDelay_zero_gas_of_lt`. -/
theorem constDelay_zero_lasIn_of_lt {p : ℝ → ℝ} (hp : IsMatureSurvival p) {m : ℝ} (hm : 0 ≤ m)
    (hlt : p 0 < 1 - m) (τ : ℕ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (Dynamics.delayStateMap (constDelayStep p m τ)) (nonnegOrthant τ) 0 :=
  (constDelay_zero_gas_of_lt hp hm hlt τ).isDiscreteLocallyAsymptoticallyStableIn

/-- Unconditional local asymptotic stability of `0` when `p` is continuous at `0`, `0 ≤ m`,
and `p 0 < 1 - m`. -/
theorem constDelay_zero_las_of_lt {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    (hcont : ContinuousAt p 0) {m : ℝ} (hm : 0 ≤ m) (hlt : p 0 < 1 - m) (τ : ℕ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (Dynamics.delayStateMap (constDelayStep p m τ)) 0 := by
  let pLast : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ)
  let pZero : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
  let L : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ := p 0 • pLast + m • pZero
  have h1 : HasFDerivAt (fun x : Fin (τ + 1) → ℝ ↦ p (x (Fin.last τ)) * x (Fin.last τ))
      (p 0 • pLast) 0 := by
    convert (hasDerivAt_mul_self_at_zero hcont).comp_hasFDerivAt (0 : Fin (τ + 1) → ℝ)
      (pLast.hasFDerivAt (x := 0)) using 1
    rfl
  have h2 : HasFDerivAt (fun x : Fin (τ + 1) → ℝ ↦ m * x 0) (m • pZero) 0 := by
    convert (pZero.hasFDerivAt (x := 0)).const_smul m using 1
    ext x
    simp [pZero, smul_eq_mul]
  have hF : HasFDerivAt (constDelayStep p m τ) L 0 := by
    change HasFDerivAt (fun x : Fin (τ + 1) → ℝ ↦
      p (x (Fin.last τ)) * x (Fin.last τ) + m * x 0) L 0
    exact h1.add h2
  have hsum : ∑ i : Fin (τ + 1), |L (Pi.single i 1)| < 1 := by
    have hsum_single : ∀ j : Fin (τ + 1),
        ∑ i : Fin (τ + 1), |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) j| = 1 := by
      intro j
      refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp)
      rw [Pi.single_eq_of_ne hij.symm, abs_zero]
    have hterm : ∀ i : Fin (τ + 1),
        |L (Pi.single i 1)| ≤ p 0 * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ)| +
          m * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0| := fun i ↦ by
      have hLi : L (Pi.single i 1) =
          p 0 * (Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ) +
            m * (Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0 := by
        simp [L, pLast, pZero, smul_eq_mul]
      rw [hLi]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hp.eval_zero_pos.le]
      · rw [abs_mul, abs_of_nonneg hm]
    have hle : ∑ i : Fin (τ + 1), |L (Pi.single i 1)| ≤ p 0 + m := by
      calc ∑ i : Fin (τ + 1), |L (Pi.single i 1)|
          ≤ ∑ i : Fin (τ + 1),
              (p 0 * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ)| +
                m * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0|) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = p 0 * (∑ i : Fin (τ + 1),
                |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ)|) +
              m * (∑ i : Fin (τ + 1), |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = p 0 + m := by rw [hsum_single (Fin.last τ), hsum_single 0]; ring
    linarith
  have hF' : HasFDerivAt (constDelayStep p m τ) L (fun _ : Fin (τ + 1) ↦ (0 : ℝ)) := hF
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one
    (constDelayStep_zero p m τ) hF' hsum

/-- Above the persistence threshold (`1 - m < p 0`), `0` is not Lyapunov stable relative to
`nonnegOrthant τ` (works for all `τ : ℕ` without extending `p` to `(-∞, 0)`). -/
theorem constDelay_zero_unstable_of_gt {p : ℝ → ℝ} (hp : IsMatureSurvival p) {m : ℝ}
    (hgt : 1 - m < p 0) (τ : ℕ) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn
        (Dynamics.delayStateMap (constDelayStep p m τ)) (nonnegOrthant τ) 0 := by
  have hm_pos : 0 < m := by linarith [hp.eval_zero_le_one]
  let η : ℝ := min ((p 0 + m - 1) / 2) (p 0 / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (half_pos hp.eval_zero_pos)
  have hp_sub_pos : 0 < p 0 - η := by
    have : η ≤ p 0 / 2 := min_le_right _ _
    linarith [hp.eval_zero_pos]
  let q : ℝ := p 0 - η + m
  have hq_gt_one : 1 < q := by
    have : η ≤ (p 0 + m - 1) / 2 := min_le_left _ _
    dsimp [q]
    linarith
  have hcont0 : ContinuousWithinAt p (Set.Ici 0) 0 := hp.continuousOn 0 (Set.mem_Ici.mpr le_rfl)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont0 (Ioo_mem_nhds (by linarith : p 0 - η < p 0) (by linarith : p 0 < p 0 + η)))
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := (Dynamics.isDiscreteLyapunovStableIn_iff_norm.mp hstab) ε₀ hε₀_pos
  let c : ℝ := min δ ε₀ / 2
  have hc_pos : 0 < c := half_pos (lt_min hδ_pos hε₀_pos)
  let x₀ : Fin (τ + 1) → ℝ := fun _ ↦ c
  have hx₀_mem : x₀ ∈ nonnegOrthant τ := fun _ ↦ hc_pos.le
  have hx₀_norm : ‖x₀ - 0‖ < δ := by
    rw [sub_zero]
    have hle : ‖x₀‖ ≤ c := (pi_norm_le_iff_of_nonneg hc_pos.le).mpr fun _ ↦ by
      simp [x₀, Real.norm_eq_abs, abs_of_nonneg hc_pos.le]
    dsimp [c] at hle
    linarith [min_le_left δ ε₀]
  let y : ℕ → ℝ := delayOrbitOf p (fun _ _ ↦ m) τ x₀
  have hy_nn : ∀ n : ℕ, 0 ≤ y n :=
    delayOrbitOf_nonneg (fun _ hx ↦ hp.nonneg hx) (fun _ _ ↦ hm_pos.le) hx₀_mem
  have hy_lt : ∀ n : ℕ, y n < ε₀ := fun n ↦ by
    have hnorm := hδ x₀ hx₀_mem hx₀_norm n
    rw [sub_zero] at hnorm
    have hy_eq : y n = (Dynamics.delayStateMap (constDelayStep p m τ))^[n] x₀ 0 := by
      have hiter := Dynamics.iterate_delayStateMap_eq_delayOrbit (constDelayStep p m τ) x₀ n 0
      have hstep : delayStep p (fun _ _ ↦ m) τ = constDelayStep p m τ :=
        funext fun x ↦ (constDelayStep_def p m τ x).symm
      have horb : y n = Dynamics.delayOrbit (constDelayStep p m τ) x₀ n := by
        change delayOrbitOf p (fun _ _ ↦ m) τ x₀ n = Dynamics.delayOrbit (constDelayStep p m τ) x₀ n
        rw [delayOrbitOf_apply, hstep]
      simpa [horb] using hiter.symm
    have hle : y n ≤ ‖(Dynamics.delayStateMap (constDelayStep p m τ))^[n] x₀‖ := by
      let z : Fin (τ + 1) → ℝ := (Dynamics.delayStateMap (constDelayStep p m τ))^[n] x₀
      change y n ≤ ‖z‖
      rw [hy_eq]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm z (0 : Fin (τ + 1)))
    exact hle.trans_lt hnorm
  have hp_lo : ∀ n : ℕ, p 0 - η ≤ p (y n) := fun n ↦ by
    have hdist : dist (y n) 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy_nn n)]
      exact hy_lt n
    exact (hε₀ ⟨Metric.mem_ball.mpr hdist, hy_nn n⟩).1.le
  have hblock : ∀ k : ℕ, ∀ r : ℕ, k * (τ + 1) ≤ r → q ^ k * c ≤ y r := by
    intro k
    induction k with
    | zero =>
      intro r h0r
      clear h0r
      rw [pow_zero, one_mul]
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        by_cases hr : r < τ + 1
        · change c ≤ delayOrbitOf p (fun _ _ ↦ m) τ x₀ r
          rw [delayOrbitOf_lt _ _ _ _ hr]
        · have hrm : r = (r - (τ + 1)) + (τ + 1) := by omega
          have hstep := delayOrbitOf_add p (fun _ _ ↦ m) τ x₀ (r - (τ + 1))
          rw [← hrm] at hstep
          change y r = p (y (r - (τ + 1) + τ)) * y (r - (τ + 1) + τ) +
            m * y (r - (τ + 1)) at hstep
          have ih1 : c ≤ y (r - (τ + 1) + τ) := ihr (r - (τ + 1) + τ) (by omega)
          have ih2 : c ≤ y (r - (τ + 1)) := ihr (r - (τ + 1)) (by omega)
          have h1 : (p 0 - η) * c ≤ p (y (r - (τ + 1) + τ)) * y (r - (τ + 1) + τ) :=
            mul_le_mul (hp_lo _) ih1 hc_pos.le (hp.nonneg (hy_nn _))
          have h2 : m * c ≤ m * y (r - (τ + 1)) := mul_le_mul_of_nonneg_left ih2 hm_pos.le
          have hqc : c ≤ q * c := by nlinarith
          linarith
    | succ k ih =>
      intro r hr
      have hmul_eq : (k + 1) * (τ + 1) = k * (τ + 1) + (τ + 1) := by ring
      rw [hmul_eq] at hr
      let n : ℕ := r - (τ + 1)
      have hn1 : k * (τ + 1) ≤ n := by omega
      have hn2 : k * (τ + 1) ≤ n + τ := by omega
      have hrm : r = n + (τ + 1) := by omega
      have hstep := delayOrbitOf_add p (fun _ _ ↦ m) τ x₀ n
      rw [← hrm] at hstep
      change y r = p (y (n + τ)) * y (n + τ) + m * y n at hstep
      have hpow_nn : 0 ≤ q ^ k * c := mul_nonneg (pow_nonneg (zero_lt_one.trans hq_gt_one).le k)
        hc_pos.le
      have h1 : (p 0 - η) * (q ^ k * c) ≤ p (y (n + τ)) * y (n + τ) :=
        mul_le_mul (hp_lo _) (ih (n + τ) hn2) hpow_nn (hp.nonneg (hy_nn _))
      have h2 : m * (q ^ k * c) ≤ m * y n :=
        mul_le_mul_of_nonneg_left (ih n hn1) hm_pos.le
      calc q ^ (k + 1) * c = q * (q ^ k * c) := by rw [pow_succ']; ring
        _ = (p 0 - η) * (q ^ k * c) + m * (q ^ k * c) := by dsimp [q]; ring
        _ ≤ p (y (n + τ)) * y (n + τ) + m * y n := add_le_add h1 h2
        _ = y r := hstep.symm
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
    (ε₀ / c)).exists
  have hbig : ε₀ < q ^ K * c := (div_lt_iff₀ hc_pos).mp hK
  have hle : q ^ K * c ≤ y (K * (τ + 1)) := hblock K (K * (τ + 1)) le_rfl
  linarith [hy_lt (K * (τ + 1))]

/-- Unconditional Lyapunov instability corollary of `constDelay_zero_unstable_of_gt`. -/
theorem constDelay_zero_not_lyapunovStable_of_gt {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    {m : ℝ} (hgt : 1 - m < p 0) (τ : ℕ) :
    ¬ Dynamics.IsDiscreteLyapunovStable (Dynamics.delayStateMap (constDelayStep p m τ)) 0 :=
  fun h ↦ constDelay_zero_unstable_of_gt hp hgt τ (h.isDiscreteLyapunovStableIn _)

/-- Combined instability of `0` and existence/uniqueness of the positive equilibrium when
`IsMatureSurvival p`, `m < 1`, and `1 - m < p 0`. -/
theorem constDelay_zero_unstable_and_posEquil_of_gt {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    {m : ℝ} (hm : m < 1) (hgt : 1 - m < p 0) (τ : ℕ) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn
        (Dynamics.delayStateMap (constDelayStep p m τ)) (nonnegOrthant τ) 0 ∧
      ∃! xstar : ℝ, 0 < xstar ∧ p xstar = 1 - m ∧
        constDelayStep p m τ (fun _ ↦ xstar) = xstar :=
  ⟨constDelay_zero_unstable_of_gt hp hgt τ, constDelayStep_existsUnique_pos_equil hp hm hgt τ⟩

end ConstantImmatureGeneral

/-! ### 6. Counterexample and sharp repair for critical delay extinction -/

section CriticalDelayExtinction

/-- Counterexample showing that `IsMatureSurvival p` alone does not guarantee global asymptotic
stability of `0` for large delays `τ`: when `p 0 = 1` (e.g. `p z = 1 / (1 + z)`), a positive
equilibrium `m(τ) / (1 - m(τ)) > 0` persists for every `τ : ℕ`. -/
theorem lem1_counterexample :
    ∃ (p : ℝ → ℝ) (a b K pBar : ℝ),
      IsMatureSurvival p ∧
      0 < a ∧ 0 < b ∧ 0 < K ∧ 0 < pBar ∧ pBar < 1 ∧
      b * Real.exp (-K) < a ∧
      (∀ τ : ℕ, 0 < mConst a b K pBar τ ∧ mConst a b K pBar τ < 1) ∧
      ∀ τ : ℕ,
        ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
            (Dynamics.delayStateMap (constDelayStep p (mConst a b K pBar τ) τ))
            (nonnegOrthant τ) 0 := by
  let p : ℝ → ℝ := fun z ↦ 1 / (1 + z)
  have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hm_bounds : ∀ τ : ℕ, 0 < mConst 1 (1 / 2) 1 (1 / 2) τ ∧
      mConst 1 (1 / 2) 1 (1 / 2) τ < 1 := fun τ ↦ by
    refine ⟨mConst_pos (by norm_num) zero_lt_one (by linarith) (by norm_num) τ, ?_⟩
    rw [mConst_apply]
    have hg : growthRate 1 (1 / 2) 1 τ < 1 := growthRate_lt_self (by norm_num) τ
    have hp_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (τ + 1) := pow_pos (by norm_num) (τ + 1)
    have hp_pow_le : (1 / 2 : ℝ) ^ (τ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  refine ⟨p, 1, 1 / 2, 1, 1 / 2, isMatureSurvival_one_div_one_add, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by linarith, hm_bounds, fun τ hgas ↦ ?_⟩
  let m : ℝ := mConst 1 (1 / 2) 1 (1 / 2) τ
  have hm_pos : 0 < m := (hm_bounds τ).1
  have hm_lt : m < 1 := (hm_bounds τ).2
  let xstar : ℝ := m / (1 - m)
  have hxstar_pos : 0 < xstar := div_pos hm_pos (sub_pos.mpr hm_lt)
  have hpx : p xstar = 1 - m := by
    dsimp [p, xstar]
    have h1m : (1 - m : ℝ) ≠ 0 := (sub_pos.mpr hm_lt).ne'
    field_simp [h1m]
    ring
  have hfix : Dynamics.delayStateMap (constDelayStep p m τ) (fun _ ↦ xstar) = fun _ ↦ xstar :=
    (Dynamics.delayStateMap_const_eq_iff _ _).mpr
      ((constDelayStep_diag_eq_iff_of_pos p m τ hxstar_pos).mpr hpx)
  have hiter : ∀ n : ℕ,
      (Dynamics.delayStateMap (constDelayStep p m τ))^[n] (fun _ ↦ xstar) = fun _ ↦ xstar :=
    fun n ↦ Function.iterate_fixed hfix n
  have hlim : Tendsto (fun _ : ℕ ↦ (fun _ : Fin (τ + 1) ↦ xstar)) atTop (𝓝 0) :=
    (hgas.tendsto fun _ ↦ hxstar_pos.le).congr fun n ↦ hiter n
  have hx0 : xstar = 0 := tendsto_const_nhds_iff.mp ((tendsto_pi_nhds.mp hlim) 0)
  linarith

/-- Sharp repair for critical delay extinction: when `IsMatureSurvival p` and `p 0 < 1`, there
exists a critical delay `τc : ℕ` beyond which `0 < mConst a b K pBar τ < 1` and `0` is globally
asymptotically stable on `nonnegOrthant τ` for all `τ ≥ τc`. -/
theorem constDelay_zero_gas_eventually_of_p_zero_lt_one {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    (hp0 : p 0 < 1) {a b K pBar : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hpBar0 : 0 < pBar) (hpBar1 : pBar < 1) :
    ∃ τc : ℕ, ∀ τ ≥ τc,
      0 < mConst a b K pBar τ ∧ mConst a b K pBar τ < 1 ∧
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (constDelayStep p (mConst a b K pBar τ) τ))
          (nonnegOrthant τ) 0 := by
  let ε : ℝ := min (1 - p 0) 1
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hp0) zero_lt_one
  have htend := tendsto_mConstReal_atTop a b hK hpBar0 hpBar1
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε_pos))
  refine ⟨Nat.ceil (max R 0), fun τ hτ ↦ ?_⟩
  have hτ_real : max R 0 ≤ (τ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hτ)
  have hm_pos : 0 < mConst a b K pBar τ := mConst_pos hb hK hab hpBar0 τ
  have hm_lt_ε : mConst a b K pBar τ < ε := by
    rw [mConst_eq_mConstReal a b K hpBar0 τ]
    exact hR τ ((le_max_left R 0).trans hτ_real)
  have hm_lt_one : mConst a b K pBar τ < 1 := hm_lt_ε.trans_le (min_le_right _ _)
  have hlt : p 0 < 1 - mConst a b K pBar τ := by
    have : mConst a b K pBar τ < 1 - p 0 := hm_lt_ε.trans_le (min_le_left _ _)
    linarith
  exact ⟨hm_pos, hm_lt_one, constDelay_zero_gas_of_lt hp hm_pos.le hlt τ⟩

end CriticalDelayExtinction

/-! ### 7. Local asymptotic stability of the positive equilibrium near threshold -/

section PositiveEquilibriumLAS

private lemma monotoneOn_mul_self_near_zero {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ ≤ 1 ∧ MonotoneOn (fun u : ℝ ↦ p u * u) (Set.Icc 0 x₁) := by
  have hd_cont : ContinuousOn (derivWithin p (Set.Ici 0)) (Set.Ici 0) :=
    hp.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have habs_cont : ContinuousOn (fun x : ℝ ↦ |derivWithin p (Set.Ici 0) x|) (Set.Icc 0 1) :=
    continuous_abs.comp_continuousOn (hd_cont.mono Set.Icc_subset_Ici_self)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image habs_cont
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hp1_pos : 0 < p 1 := hp.pos (by norm_num)
  let x₁ : ℝ := min 1 (p 1 / (2 * M))
  have hx₁_pos : 0 < x₁ := lt_min zero_lt_one (div_pos hp1_pos (by positivity))
  have hx₁_le : x₁ ≤ 1 := min_le_left _ _
  refine ⟨x₁, hx₁_pos, hx₁_le, ?_⟩
  have hmul_cont : ContinuousOn (fun u : ℝ ↦ p u * u) (Set.Icc 0 x₁) :=
    (hp.continuousOn.mono (Set.Icc_subset_Ici_self.trans'
      (Set.Icc_subset_Icc_right hx₁_le))).mul continuousOn_id
  have hdiff_Ioi : DifferentiableOn ℝ p (Set.Ioi 0) :=
    (hp.contDiffOn.mono Set.Ioi_subset_Ici_self).differentiableOn one_ne_zero
  have hmul_diff : DifferentiableOn ℝ (fun u : ℝ ↦ p u * u) (interior (Set.Icc 0 x₁)) := by
    rw [interior_Icc]
    exact (hdiff_Ioi.mono (Set.Ioo_subset_Ioi_self)).mul differentiableOn_id
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₁) hmul_cont hmul_diff fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_Ioi : x ∈ Set.Ioi (0 : ℝ) := hx.1
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hx₁_le⟩
  have hp_diff : DifferentiableAt ℝ p x := hdiff_Ioi.differentiableAt (isOpen_Ioi.mem_nhds hx_Ioi)
  have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx_Ioi) Set.Ioi_subset_Ici_self
  have hderiv_eq : derivWithin p (Set.Ici 0) x = deriv p x := derivWithin_of_mem_nhds hnhds
  have hhas : HasDerivAt (fun u : ℝ ↦ p u * u) (deriv p x * x + p x * 1) x :=
    hp_diff.hasDerivAt.mul (hasDerivAt_id x)
  rw [hhas.deriv, mul_one, ← hderiv_eq]
  have habs_le : |derivWithin p (Set.Ici 0) x| ≤ M :=
    (hB ⟨x, hx_Icc, rfl⟩).trans (le_max_left B 1)
  have hneg_le : -M ≤ derivWithin p (Set.Ici 0) x := (abs_le.mp habs_le).1
  have hMx : M * x ≤ p 1 / 2 := by
    have hx_le : x ≤ p 1 / (2 * M) := hx.2.le.trans (min_le_right _ _)
    calc M * x ≤ M * (p 1 / (2 * M)) := mul_le_mul_of_nonneg_left hx_le hM_pos.le
      _ = p 1 / 2 := by field_simp [hM_pos.ne']
  have hprod : - (p 1 / 2) ≤ derivWithin p (Set.Ici 0) x * x := by
    have h1 : -M * x ≤ derivWithin p (Set.Ici 0) x * x :=
      mul_le_mul_of_nonneg_right hneg_le hx.1.le
    linarith
  have hpx_ge : p 1 ≤ p x := hp.antitoneOn_Ici hx_Icc.1 (by norm_num) hx_Icc.2
  linarith

/-- Near the persistence threshold `p 0 > 1 - m`, the unique positive equilibrium `xstar` is
locally asymptotically stable (uniformly for all delays `τ : ℕ` without assuming `p' xstar < 0`). -/
theorem constDelay_posEquil_las_of_near_threshold {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    ∃ δ > 0, ∀ (τ : ℕ) (m : ℝ), 0 < m → m < 1 → 1 - m < p 0 → p 0 < 1 - m + δ →
      ∃! xstar : ℝ, 0 < xstar ∧
        constDelayStep p m τ (fun _ ↦ xstar) = xstar ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (constDelayStep p m τ)) (fun _ ↦ xstar) := by
  obtain ⟨x₁, hx₁_pos, _, hmono_mul⟩ := monotoneOn_mul_self_near_zero hp
  let δ : ℝ := p 0 - p (x₁ / 2)
  have hδ_pos : 0 < δ := sub_pos.mpr (hp.lt_eval_zero (half_pos hx₁_pos))
  refine ⟨δ, hδ_pos, fun τ m hm0 hm1 hgt hnear ↦ ?_⟩
  obtain ⟨xstar, ⟨hxstar_pos, hpxstar, hfix⟩, huniq⟩ :=
    constDelayStep_existsUnique_pos_equil hp hm1 hgt τ
  have hlt_half : xstar < x₁ / 2 := by
    have hlt_p : p (x₁ / 2) < p xstar := by
      rw [hpxstar]
      dsimp [δ] at hnear
      linarith
    by_contra! hge
    have hle_p : p xstar ≤ p (x₁ / 2) :=
      hp.antitoneOn_Ici (half_pos hx₁_pos).le hxstar_pos.le hge
    linarith
  let r : ℝ := min (xstar / 2) (x₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hxstar_pos) (half_pos hx₁_pos)
  have hbox_sub : ∀ r' : ℝ, 0 < r' → r' ≤ r →
      Set.Icc (xstar - r') (xstar + r') ⊆ Set.Icc 0 x₁ := fun r' hr' hr'r z hz ↦ by
    have h1 : r' ≤ xstar / 2 := hr'r.trans (min_le_left _ _)
    have h2 : r' ≤ x₁ / 2 := hr'r.trans (min_le_right _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hbox_pos : ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ z ∈ Set.Icc (xstar - r') (xstar + r'),
      0 < z := fun r' _ hr'r z hz ↦ by
    have h1 : r' ≤ xstar / 2 := hr'r.trans (min_le_left _ _)
    linarith [hz.1]
  have hmono_box : ∀ r' : ℝ, 0 < r' → r' ≤ r →
      MonotoneOn (constDelayStep p m τ)
        (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Icc (xstar - r') (xstar + r')) :=
    fun r' hr' hr'r u hu v hv huv ↦ by
      have hu_last : u (Fin.last τ) ∈ Set.Icc 0 x₁ :=
        hbox_sub r' hr' hr'r (hu (Fin.last τ) (Set.mem_univ _))
      have hv_last : v (Fin.last τ) ∈ Set.Icc 0 x₁ :=
        hbox_sub r' hr' hr'r (hv (Fin.last τ) (Set.mem_univ _))
      have hmul_last : p (u (Fin.last τ)) * u (Fin.last τ) ≤
          p (v (Fin.last τ)) * v (Fin.last τ) :=
        hmono_mul hu_last hv_last (huv (Fin.last τ))
      have hmul_zero : m * u 0 ≤ m * v 0 := mul_le_mul_of_nonneg_left (huv 0) hm0.le
      simp only [constDelayStep_apply]
      exact add_le_add hmul_last hmul_zero
  have hcont_box : ∀ r' : ℝ, 0 < r' → r' ≤ r →
      ContinuousOn (constDelayStep p m τ)
        (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Icc (xstar - r') (xstar + r')) :=
    fun r' hr' hr'r ↦ continuousOn_constDelayStep
      (hp.continuousOn.mono fun _ hz ↦ (hbox_sub r' hr' hr'r hz).1) m τ
  have hdiag : ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ u ∈ Set.Icc (xstar - r') (xstar + r'),
      u ≠ xstar → (u - xstar) * (constDelayStep p m τ (fun _ ↦ u) - u) < 0 :=
    fun r' hr' hr'r u hu hne ↦ by
      have hu_pos : 0 < u := hbox_pos r' hr' hr'r u hu
      have hrew : constDelayStep p m τ (fun _ ↦ u) - u = (p u - p xstar) * u := by
        rw [constDelayStep_diag, hpxstar]
        ring
      rw [hrew]
      rcases lt_or_gt_of_ne hne with hlt | hgt_u
      · have hp_gt : p xstar < p u := hp.strictAntiOn_Ioi hu_pos hxstar_pos hlt
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos (sub_pos.mpr hp_gt) hu_pos)
      · have hp_lt : p u < p xstar := hp.strictAntiOn_Ioi hxstar_pos hu_pos hgt_u
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt_u)
          (mul_neg_of_neg_of_pos (sub_neg.mpr hp_lt) hu_pos)
  have hlyap : Dynamics.IsDiscreteLyapunovStable
      (Dynamics.delayStateMap (constDelayStep p m τ)) (fun _ ↦ xstar) := by
    rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
    intro ε hε
    let r' : ℝ := min (ε / 2) r
    have hr' : 0 < r' := lt_min (half_pos hε) hr_pos
    have hr'r : r' ≤ r := min_le_right _ _
    refine ⟨r', hr', fun x hx n ↦ ?_⟩
    have hx_box : ∀ i : Fin (τ + 1), x i ∈ Set.Icc (xstar - r') (xstar + r') := fun i ↦ by
      have hi : |x i - xstar| ≤ ‖x - (fun _ ↦ xstar)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (x - fun _ ↦ xstar) i
      have hle := abs_le.mp (hi.trans hx.le)
      exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
    have hxstar_mem : xstar ∈ Set.Icc (xstar - r') (xstar + r') :=
      ⟨by linarith, by linarith⟩
    have horbit_mem : ∀ k : ℕ,
        Dynamics.delayOrbit (constDelayStep p m τ) x k ∈ Set.Icc (xstar - r') (xstar + r') :=
      Dynamics.delayOrbit_mem_of_monotone (Nat.succ_pos τ) Set.ordConnected_Icc hxstar_mem
        (hmono_box r' hr' hr'r) hfix (hdiag r' hr' hr'r) hx_box
    refine (pi_norm_le_iff_of_nonneg hr'.le).mpr (fun i ↦ ?_) |>.trans_lt ?_
    · rw [Pi.sub_apply, Real.norm_eq_abs, Dynamics.iterate_delayStateMap_eq_delayOrbit]
      have hmem := horbit_mem (n + i.1)
      exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · linarith [min_le_left (ε / 2) r]
  have hattr : ∃ W ∈ 𝓝 (fun _ : Fin (τ + 1) ↦ xstar), ∀ x ∈ Set.univ, x ∈ W →
      Tendsto (fun n : ℕ ↦ (Dynamics.delayStateMap (constDelayStep p m τ))^[n] x)
        atTop (𝓝 (fun _ ↦ xstar)) := by
    refine ⟨Metric.ball (fun _ ↦ xstar) r, Metric.ball_mem_nhds _ hr_pos, fun x _ hx ↦ ?_⟩
    have hx_box : ∀ i : Fin (τ + 1), x i ∈ Set.Icc (xstar - r) (xstar + r) := fun i ↦ by
      have hi : |x i - xstar| ≤ ‖x - (fun _ ↦ xstar)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (x - fun _ ↦ xstar) i
      have hlt_r : |x i - xstar| < r := hi.trans_lt (Metric.mem_ball.mp hx)
      exact ⟨by linarith [(abs_lt.mp hlt_r).1], by linarith [(abs_lt.mp hlt_r).2]⟩
    have hxstar_mem : xstar ∈ Set.Icc (xstar - r) (xstar + r) := ⟨by linarith, by linarith⟩
    have htend_orbit : Tendsto (Dynamics.delayOrbit (constDelayStep p m τ) x) atTop (𝓝 xstar) :=
      Dynamics.tendsto_delayOrbit_of_monotone (Nat.succ_pos τ) Set.ordConnected_Icc hxstar_mem
        (hcont_box r hr_pos le_rfl) (hmono_box r hr_pos le_rfl) hfix (hdiag r hr_pos le_rfl)
        hx_box
    exact (tendsto_delayStateMap_iff_tendsto_delayOrbit_of_step
      (constDelayStep p m τ) x xstar).mpr htend_orbit
  refine ⟨xstar, ⟨hxstar_pos, hfix, hlyap, hattr⟩, ?_⟩
  rintro y ⟨hy_pos, hy_fix, _⟩
  exact huniq y ⟨hy_pos, (constDelayStep_diag_eq_iff_of_pos p m τ hy_pos).mp hy_fix, hy_fix⟩

private lemma exists_posEquil_las_witness {p : ℝ → ℝ} (hp : IsMatureSurvival p)
    (hp0 : p 0 < 1) (τ : ℕ) :
    ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∃! xstar : ℝ, 0 < xstar ∧
      constDelayStep p m τ (fun _ ↦ xstar) = xstar ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (constDelayStep p m τ)) (fun _ ↦ xstar) := by
  obtain ⟨δ, hδ, hlas⟩ := constDelay_posEquil_las_of_near_threshold hp
  let m : ℝ := (1 - p 0) + min (p 0 / 2) (δ / 2)
  have hmin_pos : 0 < min (p 0 / 2) (δ / 2) := lt_min (half_pos hp.eval_zero_pos) (half_pos hδ)
  have hm_mem : m ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [m]; linarith,
      by dsimp [m]; linarith [min_le_left (p 0 / 2) (δ / 2), hp.eval_zero_pos]⟩
  refine ⟨m, hm_mem, hlas τ m hm_mem.1 hm_mem.2 (by dsimp [m]; linarith)
    (by dsimp [m]; linarith [min_le_right (p 0 / 2) (δ / 2)])⟩

/-- Non-vacuity witness instantiating extinction, zero instability, and near-threshold positive
equilibrium local asymptotic stability on both `bevHoltSurv 1 1` and `rickerSurv 1 1`. -/
theorem generalModel_nonvacuity_witness :
    (Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (constDelayStep (bevHoltSurv 1 1) (1 / 4) 1))
        (nonnegOrthant 1) 0 ∧
      ¬ Dynamics.IsDiscreteLyapunovStableIn
        (Dynamics.delayStateMap (constDelayStep (bevHoltSurv 1 1) (3 / 4) 1))
        (nonnegOrthant 1) 0 ∧
      ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∃! xstar : ℝ, 0 < xstar ∧
        constDelayStep (bevHoltSurv 1 1) m 1 (fun _ ↦ xstar) = xstar ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (constDelayStep (bevHoltSurv 1 1) m 1)) (fun _ ↦ xstar)) ∧
    (Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (constDelayStep (rickerSurv 1 1) (1 / 4) 1))
        (nonnegOrthant 1) 0 ∧
      ¬ Dynamics.IsDiscreteLyapunovStableIn
        (Dynamics.delayStateMap (constDelayStep (rickerSurv 1 1) (3 / 4) 1))
        (nonnegOrthant 1) 0 ∧
      ∃ m ∈ Set.Ioo (0 : ℝ) 1, ∃! xstar : ℝ, 0 < xstar ∧
        constDelayStep (rickerSurv 1 1) m 1 (fun _ ↦ xstar) = xstar ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (constDelayStep (rickerSurv 1 1) m 1)) (fun _ ↦ xstar)) := by
  have hbh_surv : IsMatureSurvival (bevHoltSurv 1 1) :=
    isMatureSurvival_bevHoltSurv zero_lt_one zero_lt_one
  have hbh_zero : bevHoltSurv 1 1 0 = 1 / 2 := by simp [bevHoltSurv_apply]; norm_num
  have hrick_surv : IsMatureSurvival (rickerSurv 1 1) :=
    isMatureSurvival_rickerSurv zero_lt_one zero_lt_one
  have hrick_zero : rickerSurv 1 1 0 = Real.exp (-1) := rickerSurv_zero 1 1
  have hexp_neg_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith
  have hexp_neg_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  exact ⟨⟨constDelay_zero_gas_of_lt hbh_surv (m := 1 / 4) (by norm_num)
      (by rw [hbh_zero]; norm_num) 1,
    constDelay_zero_unstable_of_gt hbh_surv (m := 3 / 4) (by rw [hbh_zero]; norm_num) 1,
    exists_posEquil_las_witness hbh_surv (by rw [hbh_zero]; norm_num) 1⟩,
    ⟨constDelay_zero_gas_of_lt hrick_surv (m := 1 / 4) (by norm_num)
      (by rw [hrick_zero]; linarith) 1,
    constDelay_zero_unstable_of_gt hrick_surv (m := 3 / 4) (by rw [hrick_zero]; linarith) 1,
    exists_posEquil_las_witness hrick_surv (by rw [hrick_zero]; linarith) 1⟩⟩

end PositiveEquilibriumLAS

end Papers.arxiv_2507_18765
