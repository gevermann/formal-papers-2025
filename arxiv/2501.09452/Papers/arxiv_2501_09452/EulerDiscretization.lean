/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.DirectTranscription
public import Papers.arxiv_2501_09452.FisheryDynamics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Forward Euler Discretization, Domain-Restricted Comparison, and O(T / N) Convergence

Formalizes the polygonal Forward Euler discretization of Section 3.3 of L. Bayón,
P. Fortuny Ayuso, P. J. García-Nieto, J. A. Otero, P. M. Suárez, and C. Tasis, *Mid-term
bio-economic optimization of multi-species fisheries* (`arXiv:2501.09452`, *Applied Mathematical
Modelling* 66 (2019), 548–561), under standard Lean axioms:

- **Direct-transcription bridge**: `eulerStateRollout1D`, equivalence with
  `Dynamics.discreteControlledRollout`, `Dynamics.IsRKControlledSeq forwardEulerTableau`,
  `TauCeti.IsPiecewiseC1On`, and `Dynamics.IsPiecewiseAdmissibleProcess`.
- **Domain-restricted monotonicity / comparison**: `eulerStateRollout1D_mono_of_stepMono`,
  `eulerStateRollout1D_mono_control_on`, and `eulerStateRollout1D_mono_control`, together with
  lower-slope and Lipschitz estimates for `logisticGrowth` on `[0, k]` and a concrete Table I–II
  Species 1 witness (`table1_species1_euler_mono_witness`).
- **Domain-restricted `O(T / N)` convergence**: discrete Grönwall error estimates on bounded
  invariant stock sets `S` / `Icc a b` (`eulerStateRollout1D_error_le_of_defect`,
  `eulerStateRollout1D_global_error_le`), interval-clamped Carathéodory bridge via
  `Set.projIcc a b hab` (`eulerStateRollout1D_global_error_le_of_caratheodory`), local existence
  under boundary inwardness (`exists_caratheodory_sol_and_euler_error_le_of_invariant_Icc`),
  and Table I–II Species 1 witness (`table1_species1_euler_global_error_witness`).

## Main declarations

- `Papers.arxiv_2501_09452.eulerStateRollout1D`,
  `Papers.arxiv_2501_09452.eulerStateRollout1D_autonomous_eq_discreteControlledRollout`,
  `Papers.arxiv_2501_09452.isRKControlledSeq_eulerStateRollout1D_autonomous`,
  `Papers.arxiv_2501_09452.isPiecewiseC1On_piecewiseLinearCurve_eulerStateRollout1D`,
  `Papers.arxiv_2501_09452.hasDerivAt_piecewiseLinearCurve_eulerStateRollout1D`,
  `Papers.arxiv_2501_09452.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_eulerStateRollout1D`.
- `Papers.arxiv_2501_09452.eulerStateRollout1D_mono_of_stepMono`,
  `Papers.arxiv_2501_09452.eulerStateRollout1D_mono_control_on`,
  `Papers.arxiv_2501_09452.eulerStateRollout1D_mono_control`,
  `Papers.arxiv_2501_09452.logisticGrowth_lower_slope_on_Icc`,
  `Papers.arxiv_2501_09452.logisticGrowth_lipschitz_on_Icc`,
  `Papers.arxiv_2501_09452.table1_species1_euler_mono_witness`.
- `Papers.arxiv_2501_09452.eulerStateRollout1D_error_le_of_defect`,
  `Papers.arxiv_2501_09452.eulerStateRollout1D_global_error_le`,
  `Papers.arxiv_2501_09452.eulerStateRollout1D_global_error_le_of_caratheodory`,
  `Papers.arxiv_2501_09452.exists_caratheodory_sol_and_euler_error_le_of_invariant_Icc`,
  `Papers.arxiv_2501_09452.table1_species1_euler_global_error_witness`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.3
  (`\label{eq:numerical-diffeq}`, polygonal Euler step `d = T / N`): `eulerStateRollout1D`,
  `isPiecewiseAdmissibleProcess_piecewiseLinearCurve_eulerStateRollout1D`,
  `eulerStateRollout1D_mono_control`, `eulerStateRollout1D_global_error_le`, and
  `table1_species1_euler_global_error_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set

section EulerRollout

/-- Explicit Forward Euler state rollout on `[0, T]` with `N` uniform steps from `z 0 = x₀`:
`z (k + 1) = z k + timeGridStep 0 T N * f (timeGridNode 0 T N k) (z k) (u k)`. -/
noncomputable def eulerStateRollout1D (f : ℝ → ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let z_k := eulerStateRollout1D f T x₀ N u k
    z_k + timeGridStep 0 T N * f (timeGridNode 0 T N k) z_k (u k)

lemma eulerStateRollout1D_def (f : ℝ → ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    eulerStateRollout1D f T x₀ N u = fun k ↦
      Nat.rec x₀
        (fun j acc ↦ acc + timeGridStep 0 T N * f (timeGridNode 0 T N j) acc (u j)) k := by
  ext k; induction k <;> simp [eulerStateRollout1D, *]

@[simp, grind =] lemma eulerStateRollout1D_zero (f : ℝ → ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u : ℕ → ℝ) : eulerStateRollout1D f T x₀ N u 0 = x₀ := rfl

@[simp, grind =] lemma eulerStateRollout1D_succ (f : ℝ → ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u : ℕ → ℝ) (k : ℕ) : eulerStateRollout1D f T x₀ N u (k + 1) =
      eulerStateRollout1D f T x₀ N u k +
        timeGridStep 0 T N * f (timeGridNode 0 T N k) (eulerStateRollout1D f T x₀ N u k) (u k) :=
  rfl

/-- For autonomous `f : ℝ → ℝ → ℝ`, `eulerStateRollout1D (fun _ y v ↦ f y v)` agrees pointwise
with `discreteControlledRollout (fun h v y ↦ y + h * f y v)`. -/
theorem eulerStateRollout1D_autonomous_eq_discreteControlledRollout
    (f : ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    eulerStateRollout1D (fun _ y v ↦ f y v) T x₀ N u =
      discreteControlledRollout (fun h v y ↦ y + h * f y v) (timeGridStep 0 T N) x₀ u := by
  ext k; induction k <;> simp [*]

/-- Autonomous `eulerStateRollout1D` satisfies `IsRKControlledSeq forwardEulerTableau`. -/
theorem isRKControlledSeq_eulerStateRollout1D_autonomous
    (f : ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    let z := eulerStateRollout1D (fun _ y v ↦ f y v) T x₀ N u
    IsRKControlledSeq forwardEulerTableau f 0 T N z (fun k _ ↦ z k) u := by
  intro z
  rw [show z = discreteControlledRollout (fun h v y ↦ y + h • f y v) (timeGridStep 0 T N) x₀ u
    from by simpa only [smul_eq_mul] using
      eulerStateRollout1D_autonomous_eq_discreteControlledRollout f T x₀ N u]
  exact isRKControlledSeq_discreteControlledRollout_forwardEuler f 0 T N x₀ u

private lemma exists_gridCell_of_mem_Ioo {T t : ℝ} {N : ℕ} (hN : 0 < N) (ht : t ∈ Ioo 0 T) :
    ∃ k < N, t ∈ Ico (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)) := by
  have haux : ∀ n : ℕ, timeGridNode 0 T N 0 ≤ t → t < timeGridNode 0 T N n →
      ∃ k < n, t ∈ Ico (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)) := by
    intro n; induction n with
    | zero => intro h0 h1; linarith
    | succ m ih =>
      intro h0 hm1
      rcases lt_or_ge t (timeGridNode 0 T N m) with hlt | hge
      · obtain ⟨k, hkm, hkmem⟩ := ih h0 hlt; exact ⟨k, Nat.lt_succ_of_lt hkm, hkmem⟩
      · exact ⟨m, Nat.lt_succ_self m, hge, hm1⟩
  exact haux N (by rw [timeGridNode_zero]; exact ht.1.le)
    (by rw [timeGridNode_eq_right 0 T hN.ne']; exact ht.2)

/-- For `0 < T` and `0 < N`, the piecewise-linear interpolant of `eulerStateRollout1D` is
`TauCeti.IsPiecewiseC1On` on `[0, T]`. -/
theorem isPiecewiseC1On_piecewiseLinearCurve_eulerStateRollout1D
    (f : ℝ → ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T) (x₀ : ℝ) {N : ℕ} (hN : 0 < N) (u : ℕ → ℝ) :
    TauCeti.IsPiecewiseC1On
      (piecewiseLinearCurve 0 T N (eulerStateRollout1D f T x₀ N u)) 0 T :=
  isPiecewiseC1On_piecewiseLinearCurve hT hN _

/-- Off `gridNodesFinset 0 T N`, `piecewiseLinearCurve 0 T N (eulerStateRollout1D f T x₀ N u)`
has exact derivative `f (t_pc t) (z_pc t) (u_pc t)` at `t ∈ Ioo 0 T \ gridNodesFinset 0 T N`. -/
theorem hasDerivAt_piecewiseLinearCurve_eulerStateRollout1D
    (f : ℝ → ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T) (x₀ : ℝ) {N : ℕ} (hN : 0 < N) (u : ℕ → ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 T \ (gridNodesFinset 0 T N : Set ℝ)) :
    let z := eulerStateRollout1D f T x₀ N u
    HasDerivAt (piecewiseLinearCurve 0 T N z)
      (f (clampedPiecewiseConstFun 0 T N (timeGridNode 0 T N) t)
        (clampedPiecewiseConstFun 0 T N z t) (clampedPiecewiseConstFun 0 T N u t)) t := by
  intro z
  obtain ⟨k, hk, ht_Ico⟩ := exists_gridCell_of_mem_Ioo hN ht.1
  have hne : t ≠ timeGridNode 0 T N k := fun h_eq ↦
    ht.2 (Finset.mem_coe.mpr (mem_gridNodesFinset_iff.mpr ⟨k, hk.le, h_eq.symm⟩))
  have ht_Ioo : t ∈ Ioo (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)) :=
    ⟨lt_of_le_of_ne ht_Ico.1 hne.symm, ht_Ico.2⟩
  rw [clampedPiecewiseConstFun_apply_of_mem_Ico hT hN hk _ ht_Ico,
    clampedPiecewiseConstFun_apply_of_mem_Ico hT hN hk _ ht_Ico,
    clampedPiecewiseConstFun_apply_of_mem_Ico hT hN hk _ ht_Ico]
  have hh : timeGridStep 0 T N ≠ 0 := (timeGridStep_pos hT hN).ne'
  have hslope : (timeGridStep 0 T N)⁻¹ • (z (k + 1) - z k) =
      f (timeGridNode 0 T N k) (z k) (u k) := by
    simp only [z, eulerStateRollout1D_succ, add_sub_cancel_left, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hh, one_mul]
  rw [← hslope]; exact hasDerivAt_piecewiseLinearCurve_of_mem_Ioo hT hN hk z ht_Ioo

/-- Continuous piecewise-linear direct-transcription bridge: for `0 < T`, `0 < N`, and
`∀ k < N, u k ∈ Ω`, `(piecewiseLinearCurve 0 T N z, clampedPiecewiseConstFun 0 T N u)` is an
`IsPiecewiseAdmissibleProcess` for the step-frozen non-autonomous dynamics and running cost. -/
theorem isPiecewiseAdmissibleProcess_piecewiseLinearCurve_eulerStateRollout1D
    (f L : ℝ → ℝ → ℝ → ℝ) {Ω : Set ℝ} {T : ℝ} (hT : 0 < T) (x₀ : ℝ) {N : ℕ} (hN : 0 < N)
    {u : ℕ → ℝ} (hu_mem : ∀ k < N, u k ∈ Ω) :
    let z := eulerStateRollout1D f T x₀ N u
    IsPiecewiseAdmissibleProcess
      (fun t _ v ↦ f (clampedPiecewiseConstFun 0 T N (timeGridNode 0 T N) t)
        (clampedPiecewiseConstFun 0 T N z t) v)
      (fun t _ v ↦ L (clampedPiecewiseConstFun 0 T N (timeGridNode 0 T N) t)
        (clampedPiecewiseConstFun 0 T N z t) v)
      Ω 0 T x₀ (piecewiseLinearCurve 0 T N z) (clampedPiecewiseConstFun 0 T N u) := by
  intro z
  refine isPiecewiseAdmissibleProcess_iff.mpr ⟨?_, continuousOn_piecewiseLinearCurve hT hN z,
    fun t _ ↦ clampedPiecewiseConstFun_mem_set hN hu_mem t, ?_, ?_, gridNodesFinset 0 T N,
    fun t ht ↦ hasDerivAt_piecewiseLinearCurve_eulerStateRollout1D f hT x₀ hN u ht⟩
  · rw [piecewiseLinearCurve_left hT hN z]; rfl
  · exact intervalIntegrable_comp_clampedPiecewiseConstFun 0 T N
      (fun k ↦ (timeGridNode 0 T N k, z k, u k)) (fun q ↦ f q.1 q.2.1 q.2.2)
  · exact intervalIntegrable_comp_clampedPiecewiseConstFun 0 T N
      (fun k ↦ (timeGridNode 0 T N k, z k, u k)) (fun q ↦ L q.1 q.2.1 q.2.2)

/-- Domain-restricted step-monotonicity comparison for `eulerStateRollout1D`: if `x₁₀ ≤ x₂₀`,
`0 ≤ T`, both rollouts stay in `S` for `k < N`, each Euler step `y ↦ y + h * f t_k y (u₁ k)` is
order-preserving on `S`, and `f t_k y (u₁ k) ≤ f t_k y (u₂ k)` for `y ∈ S` and `k < N`, then
`z₁ k ≤ z₂ k` for all `k ≤ N`. -/
theorem eulerStateRollout1D_mono_of_stepMono
    {f : ℝ → ℝ → ℝ → ℝ} {S : Set ℝ} {T x₁₀ x₂₀ : ℝ} {N : ℕ} {u₁ u₂ : ℕ → ℝ}
    (hx : x₁₀ ≤ x₂₀) (hT : 0 ≤ T)
    (hz₁ : ∀ k < N, eulerStateRollout1D f T x₁₀ N u₁ k ∈ S)
    (hz₂ : ∀ k < N, eulerStateRollout1D f T x₂₀ N u₂ k ∈ S)
    (hstep : ∀ k < N, ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≤ y₂ →
      y₁ + timeGridStep 0 T N * f (timeGridNode 0 T N k) y₁ (u₁ k) ≤
        y₂ + timeGridStep 0 T N * f (timeGridNode 0 T N k) y₂ (u₁ k))
    (hctrl : ∀ k < N, ∀ y ∈ S,
      f (timeGridNode 0 T N k) y (u₁ k) ≤ f (timeGridNode 0 T N k) y (u₂ k)) :
    ∀ k ≤ N, eulerStateRollout1D f T x₁₀ N u₁ k ≤ eulerStateRollout1D f T x₂₀ N u₂ k := by
  have hh : 0 ≤ timeGridStep 0 T N := timeGridStep_nonneg hT N
  intro k hk
  induction k with
  | zero => simpa only [eulerStateRollout1D_zero] using hx
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hk
    simp only [eulerStateRollout1D_succ]
    exact (hstep m hm _ (hz₁ m hm) _ (hz₂ m hm) (ih hm.le)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hctrl m hm _ (hz₂ m hm)) hh))

/-- Domain-restricted Euler control comparison for `drift t x - u`: on any stock region `S`
containing both rollouts for `k < N`, if `drift` satisfies `L_x k * (y₂ - y₁) ≤ drift t_k y₂ -
drift t_k y₁`, `0 ≤ 1 + timeGridStep 0 T N * L_x k`, and `u₂ k ≤ u₁ k`, then `z₁ k ≤ z₂ k` for all
`k ≤ N`. -/
theorem eulerStateRollout1D_mono_control_on
    {drift : ℝ → ℝ → ℝ} {S : Set ℝ} {T x₁₀ x₂₀ : ℝ} {L_x : ℕ → ℝ} {N : ℕ}
    {u₁ u₂ : ℕ → ℝ} (hx : x₁₀ ≤ x₂₀) (hT : 0 ≤ T)
    (hz₁ : ∀ k < N, eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₁₀ N u₁ k ∈ S)
    (hz₂ : ∀ k < N, eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₂₀ N u₂ k ∈ S)
    (h_slope : ∀ k < N, ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≤ y₂ →
      L_x k * (y₂ - y₁) ≤ drift (timeGridNode 0 T N k) y₂ - drift (timeGridNode 0 T N k) y₁)
    (h_stab : ∀ k < N, 0 ≤ 1 + timeGridStep 0 T N * L_x k)
    (hu : ∀ k < N, u₂ k ≤ u₁ k) :
    ∀ k ≤ N,
      eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₁₀ N u₁ k ≤
        eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₂₀ N u₂ k := by
  have hh : 0 ≤ timeGridStep 0 T N := timeGridStep_nonneg hT N
  intro k hk
  induction k with
  | zero => simpa only [eulerStateRollout1D_zero] using hx
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hk
    have ih_m := ih hm.le
    have hdrift_mul := mul_le_mul_of_nonneg_left
      (h_slope m hm _ (hz₁ m hm) _ (hz₂ m hm) ih_m) hh
    have hstab_m := mul_nonneg (h_stab m hm) (sub_nonneg.mpr ih_m)
    have hu_mul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (hu m hm)) hh
    simp only [eulerStateRollout1D_succ]; linarith

/-- Domain-restricted discrete Euler control comparison with uniform lower slope `L_x`:
on any stock region `S` containing both rollouts for `k < N`, if `x₁₀ ≤ x₂₀`, `0 ≤ T`,
`L_x * (y₂ - y₁) ≤ drift t_k y₂ - drift t_k y₁` for `y₁ ≤ y₂` in `S`,
`0 ≤ 1 + timeGridStep 0 T N * L_x`, and `u₂ k ≤ u₁ k` for `k < N`, then `z₁ k ≤ z₂ k` for all
`k ≤ N`. -/
theorem eulerStateRollout1D_mono_control
    {drift : ℝ → ℝ → ℝ} {S : Set ℝ} {T x₁₀ x₂₀ L_x : ℝ} {N : ℕ} {u₁ u₂ : ℕ → ℝ}
    (hx : x₁₀ ≤ x₂₀) (hT : 0 ≤ T)
    (hz₁ : ∀ k < N, eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₁₀ N u₁ k ∈ S)
    (hz₂ : ∀ k < N, eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₂₀ N u₂ k ∈ S)
    (h_slope : ∀ k < N, ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≤ y₂ →
      L_x * (y₂ - y₁) ≤ drift (timeGridNode 0 T N k) y₂ - drift (timeGridNode 0 T N k) y₁)
    (h_stab : 0 ≤ 1 + timeGridStep 0 T N * L_x)
    (hu : ∀ k < N, u₂ k ≤ u₁ k) :
    ∀ k ≤ N,
      eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₁₀ N u₁ k ≤
        eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₂₀ N u₂ k :=
  eulerStateRollout1D_mono_control_on (S := S) (L_x := fun _ ↦ L_x) hx hT hz₁ hz₂ h_slope
    (fun _ _ ↦ h_stab) hu

private lemma logisticGrowth_sub_eq (r : ℝ) {k : ℝ} (hk : k ≠ 0) (y₁ y₂ : ℝ) :
    logisticGrowth r k y₂ - logisticGrowth r k y₁ =
      r * (1 - (y₁ + y₂) / k) * (y₂ - y₁) := by
  simp only [logisticGrowth_apply]; field_simp [hk]; ring

/-- Lower-slope bound `(-r) * (y₂ - y₁) ≤ logisticGrowth r k y₂ - logisticGrowth r k y₁` on
`Icc 0 k` for `0 ≤ r` and `0 < k`. -/
theorem logisticGrowth_lower_slope_on_Icc {r k : ℝ} (hr : 0 ≤ r) (hk : 0 < k)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc 0 k) (hy₂ : y₂ ∈ Icc 0 k) (hle : y₁ ≤ y₂) :
    (-r) * (y₂ - y₁) ≤ logisticGrowth r k y₂ - logisticGrowth r k y₁ := by
  rw [logisticGrowth_sub_eq r hk.ne']
  have hdiv : (y₁ + y₂) / k ≤ 2 := (div_le_iff₀ hk).mpr (by linarith [hy₁.2, hy₂.2])
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hle)]

/-- State Lipschitz bound `|logisticGrowth r k y₁ - logisticGrowth r k y₂| ≤ r * |y₁ - y₂|` on
`Icc 0 k` for `0 ≤ r` and `0 < k`. -/
theorem logisticGrowth_lipschitz_on_Icc {r k : ℝ} (hr : 0 ≤ r) (hk : 0 < k)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc 0 k) (hy₂ : y₂ ∈ Icc 0 k) :
    |logisticGrowth r k y₁ - logisticGrowth r k y₂| ≤ r * |y₁ - y₂| := by
  rw [logisticGrowth_sub_eq r hk.ne' y₂ y₁, abs_mul, abs_mul, abs_of_nonneg hr]
  have h0 : 0 ≤ (y₂ + y₁) / k := div_nonneg (add_nonneg hy₂.1 hy₁.1) hk.le
  have h2 : (y₂ + y₁) / k ≤ 2 := (div_le_iff₀ hk).mpr (by linarith [hy₁.2, hy₂.2])
  have habs : |1 - (y₂ + y₁) / k| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    r * |1 - (y₂ + y₁) / k| * |y₁ - y₂| ≤ r * 1 * |y₁ - y₂| := by gcongr
    _ = r * |y₁ - y₂| := by ring

lemma singleSpecies_euler_step_mem_Icc {r k c_lo h y u : ℝ} (hr : 0 ≤ r) (hk : 0 < k)
    (hh : 0 ≤ h) (hhr : h * r ≤ 1) (hc_lo : 0 ≤ c_lo) (hu : 0 ≤ u)
    (hy : y ∈ Icc c_lo k) (hlo : c_lo ≤ y + h * (logisticGrowth r k y - u)) :
    y + h * (logisticGrowth r k y - u) ∈ Icc c_lo k := by
  refine ⟨hlo, ?_⟩
  have hy0 : 0 ≤ y := hc_lo.trans hy.1
  have hrem : k - (y + h * (logisticGrowth r k y - u)) =
      (k - y) * (1 - h * r * y / k) + h * u := by
    simp only [logisticGrowth_apply]; field_simp [hk.ne']; ring
  have hfac : h * r * y / k ≤ 1 := by
    rw [div_le_one hk]
    exact (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hh hr)).trans (by nlinarith [hk])
  have hnn : 0 ≤ (k - y) * (1 - h * r * y / k) + h * u :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hfac)) (mul_nonneg hh hu)
  linarith

lemma table1_species1_euler_step_lower {h y u : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hy : y ∈ Icc (100 : ℝ) 1000) (hu : u ≤ 25) :
    100 ≤ y + h * (logisticGrowth 0.5 1000 y - u) := by
  rcases le_or_gt y 900 with hy9 | hy9
  · have h_quad : 0 ≤ (900 - y) * (y - 100) :=
      mul_nonneg (by linarith) (by linarith [hy.1])
    have h_diff : logisticGrowth 0.5 1000 y - 45 = (900 - y) * (y - 100) / 2000 := by
      simp only [logisticGrowth_apply]; ring
    have h_drift : 45 ≤ logisticGrowth 0.5 1000 y := by
      linarith [div_nonneg h_quad (by norm_num : (0 : ℝ) ≤ 2000)]
    linarith [mul_nonneg hh0 (show 0 ≤ logisticGrowth 0.5 1000 y - u by linarith), hy.1]
  · have h_log : 0 ≤ logisticGrowth 0.5 1000 y := by
      rw [logisticGrowth_apply]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hy.1]))
        (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hy.2))
    nlinarith [mul_nonneg hh0 h_log]

/-- Non-vacuity witness for `eulerStateRollout1D_mono_control` on the Table I–II Species 1
logistic fishery (`r = 0.5`, `k = 1000`, `x₀ = 150`, `T = 10`, `N = 20`, controls in `[0, 25]`):
smaller harvest yields larger terminal stock. -/
theorem table1_species1_euler_mono_witness {u₁ u₂ : ℕ → ℝ}
    (hu₁ : ∀ k < 20, u₁ k ∈ Icc (0 : ℝ) 25) (hu₂ : ∀ k < 20, u₂ k ∈ Icc (0 : ℝ) 25)
    (hle : ∀ k < 20, u₂ k ≤ u₁ k) :
    ∀ k ≤ 20,
      eulerStateRollout1D (fun _ y v ↦ singleSpeciesRHS 0.5 1000 y v) 10 150 20 u₁ k ≤
        eulerStateRollout1D (fun _ y v ↦ singleSpeciesRHS 0.5 1000 y v) 10 150 20 u₂ k := by
  have hh0 : 0 ≤ timeGridStep 0 10 20 := timeGridStep_nonneg (by norm_num) 20
  have hh_val : timeGridStep 0 10 20 = 0.5 := by simp [timeGridStep_apply]; norm_num
  have h_inv : ∀ u : ℕ → ℝ, (∀ k < 20, u k ∈ Icc (0 : ℝ) 25) → ∀ k ≤ 20,
      eulerStateRollout1D (fun _ y v ↦ singleSpeciesRHS 0.5 1000 y v) 10 150 20 u k ∈
        Icc (100 : ℝ) 1000 := by
    intro u hu k hk
    induction k with
    | zero => simp only [eulerStateRollout1D_zero, mem_Icc]; norm_num
    | succ m ih =>
      have hm : m < 20 := Nat.lt_of_succ_le hk
      have ih_m := ih hm.le
      simp only [eulerStateRollout1D_succ, singleSpeciesRHS_apply]
      exact singleSpecies_euler_step_mem_Icc (by norm_num) (by norm_num) hh0
        (by rw [hh_val]; norm_num) (by norm_num) (hu m hm).1 ih_m
        (table1_species1_euler_step_lower hh0 (by rw [hh_val]; norm_num) ih_m (hu m hm).2)
  refine eulerStateRollout1D_mono_control (drift := fun _ y ↦ logisticGrowth 0.5 1000 y)
    (S := Icc 0 1000) (L_x := -0.5) le_rfl (by norm_num) ?_ ?_ ?_ ?_ hle
  · intro k hk
    have hmem := h_inv u₁ hu₁ k hk.le
    simp only [singleSpeciesRHS_apply] at hmem ⊢; exact ⟨by linarith [hmem.1], hmem.2⟩
  · intro k hk
    have hmem := h_inv u₂ hu₂ k hk.le
    simp only [singleSpeciesRHS_apply] at hmem ⊢; exact ⟨by linarith [hmem.1], hmem.2⟩
  · intro _ _ y₁ hy₁ y₂ hy₂ hy
    exact logisticGrowth_lower_slope_on_Icc (by norm_num) (by norm_num) hy₁ hy₂ hy
  · rw [hh_val]; norm_num

private lemma discrete_gronwall_geom_sum {e : ℕ → ℝ} {h L c : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (he0 : e 0 = 0)
    (hstep : ∀ k < N, e (k + 1) ≤ (1 + h * L) * e k + c) :
    ∀ k ≤ N, e k ≤ c * ∑ j ∈ Finset.range k, (1 + h * L) ^ j := by
  intro k hk
  induction k with
  | zero => simp [he0]
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hk
    have hmul := mul_le_mul_of_nonneg_left (ih hm.le) (by positivity : 0 ≤ 1 + h * L)
    calc
      e (m + 1) ≤ (1 + h * L) * e m + c := hstep m hm
      _ ≤ (1 + h * L) * (c * ∑ j ∈ Finset.range m, (1 + h * L) ^ j) + c := by linarith
      _ = c * ∑ j ∈ Finset.range (m + 1), (1 + h * L) ^ j := by
          rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring

private lemma geom_sum_mul_step_le_exp {T L : ℝ} {N k : ℕ} (hT : 0 ≤ T) (hN : 0 < N)
    (hL : 0 ≤ L) (hk : k ≤ N) :
    timeGridStep 0 T N * ∑ j ∈ Finset.range k, (1 + timeGridStep 0 T N * L) ^ j ≤
      T * Real.exp (L * T) := by
  set h := timeGridStep 0 T N
  have hh : 0 ≤ h := timeGridStep_nonneg hT N
  have hpow_le : ∀ j ∈ Finset.range k, (1 + h * L) ^ j ≤ Real.exp (L * T) := fun j hj ↦ by
    have hpow1 : (1 + h * L) ^ j ≤ (1 + h * L) ^ N :=
      pow_le_pow_right₀ (by linarith [mul_nonneg hh hL]) ((Finset.mem_range.mp hj).le.trans hk)
    have hpow2 : (1 + h * L) ^ N ≤ (Real.exp (h * L)) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * L)]) N
    have hexp : (Real.exp (h * L)) ^ N = Real.exp (L * T) := by
      have hNT : (N : ℝ) * h = T := by simpa only [sub_zero] using nat_mul_timeGridStep 0 T hN.ne'
      rw [← Real.exp_nat_mul, show (N : ℝ) * (h * L) = L * ((N : ℝ) * h) by ring, hNT]
    exact hpow1.trans (hpow2.trans_eq hexp)
  have hsum : ∑ j ∈ Finset.range k, (1 + h * L) ^ j ≤ (k : ℝ) * Real.exp (L * T) :=
    (Finset.sum_le_sum hpow_le).trans_eq (by simp)
  have hkh : h * (k : ℝ) ≤ T := by
    have hNT : h * (N : ℝ) = T := by
      rw [mul_comm]; simpa only [sub_zero] using nat_mul_timeGridStep 0 T hN.ne'
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hh).trans_eq hNT
  calc
    h * ∑ j ∈ Finset.range k, (1 + h * L) ^ j ≤ h * ((k : ℝ) * Real.exp (L * T)) :=
      mul_le_mul_of_nonneg_left hsum hh
    _ ≤ T * Real.exp (L * T) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkh (Real.exp_nonneg _)

private lemma integral_sub_of_sol {x g : ℝ → ℝ} {T x₀ a b : ℝ} (hT : 0 ≤ T)
    (hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, g s)
    (hg_int : IntervalIntegrable g volume 0 T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    x b - x a = ∫ s in a..b, g s := by
  have hi_0a : IntervalIntegrable g volume 0 a :=
    hg_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ left_mem_Icc.mpr hT) (uIcc_of_le hT ▸ ha))
  have hi_ab : IntervalIntegrable g volume a b :=
    hg_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ ha) (uIcc_of_le hT ▸ hb))
  rw [hx_sol b hb, hx_sol a ha, ← intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab]
  ring

/-- **Discrete Grönwall global Euler error bound (defect form).** Given an integral solution
`x t = x₀ + ∫ s in 0..t, f s (x s) (uCont s)` on `[0, T]` staying in stock set `S`, with
`0 ≤ T`, `0 < N`, Euler iterates staying in `S` for `k < N`, state Lipschitz constant `L_x ≥ 0` on
`S` at grid nodes, and cellwise quadrature/discretization defect `≤ ε` on `(t_k, t_{k+1})`, the
Euler rollout error at node `k ≤ N` is bounded by `ε * h * ∑ j ∈ range k, (1 + h * L_x) ^ j`
and by `ε * T * Real.exp (L_x * T)`. -/
theorem eulerStateRollout1D_error_le_of_defect
    {f : ℝ → ℝ → ℝ → ℝ} {S : Set ℝ} {x uCont : ℝ → ℝ} {T x₀ L_x ε : ℝ} {N : ℕ}
    {u : ℕ → ℝ} (hT : 0 ≤ T) (hN : 0 < N) (hL : 0 ≤ L_x) (hε : 0 ≤ ε)
    (hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, f s (x s) (uCont s))
    (hf_int : IntervalIntegrable (fun s ↦ f s (x s) (uCont s)) volume 0 T)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ S)
    (hz_mem : ∀ k < N, eulerStateRollout1D f T x₀ N u k ∈ S)
    (hf_lip : ∀ k < N, ∀ y ∈ S, ∀ w ∈ S,
      |f (timeGridNode 0 T N k) y (u k) - f (timeGridNode 0 T N k) w (u k)| ≤ L_x * |y - w|)
    (hdef : ∀ k < N, ∀ s ∈ Ioo (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)),
      |f s (x s) (uCont s) - f (timeGridNode 0 T N k) (x (timeGridNode 0 T N k)) (u k)| ≤ ε) :
    ∀ k ≤ N,
      |eulerStateRollout1D f T x₀ N u k - x (timeGridNode 0 T N k)| ≤
        ε * timeGridStep 0 T N * ∑ j ∈ Finset.range k, (1 + timeGridStep 0 T N * L_x) ^ j ∧
      |eulerStateRollout1D f T x₀ N u k - x (timeGridNode 0 T N k)| ≤
        ε * T * Real.exp (L_x * T) := by
  set z := eulerStateRollout1D f T x₀ N u
  set h := timeGridStep 0 T N
  have hh : 0 ≤ h := timeGridStep_nonneg hT N
  let e : ℕ → ℝ := fun k ↦ |z k - x (timeGridNode 0 T N k)|
  have he0 : e 0 = 0 := by
    have hx0 : x 0 = x₀ := by
      rw [hx_sol 0 (left_mem_Icc.mpr hT), intervalIntegral.integral_same, add_zero]
    simp [e, z, hx0]
  have he_step : ∀ k < N, e (k + 1) ≤ (1 + h * L_x) * e k + ε * h := by
    intro k hk
    set t_k := timeGridNode 0 T N k; set t_k1 := timeGridNode 0 T N (k + 1)
    have htk_mem : t_k ∈ Icc 0 T := timeGridNode_mem_Icc hT hk.le
    have htk1_mem : t_k1 ∈ Icc 0 T := timeGridNode_mem_Icc hT hk
    have ht_le : t_k ≤ t_k1 := monotone_timeGridNode hT N (Nat.le_succ k)
    have hsub_t : t_k1 - t_k = h := timeGridNode_succ_sub 0 T N k
    have hi_kk1 : IntervalIntegrable (fun s ↦ f s (x s) (uCont s)) volume t_k t_k1 :=
      hf_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ htk_mem) (uIcc_of_le hT ▸ htk1_mem))
    have hx_diff := integral_sub_of_sol hT hx_sol hf_int htk_mem htk1_mem
    have hconst : h * f t_k (x t_k) (u k) = ∫ _ in t_k..t_k1, f t_k (x t_k) (u k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hsub_t]
    have hrem : |∫ s in t_k..t_k1, (f s (x s) (uCont s) - f t_k (x t_k) (u k))| ≤ ε * h := by
      have hne_tk1 : ∀ᵐ s : ℝ, s ≠ t_k1 := by simp [ae_iff, measure_singleton]
      have hpt : ∀ᵐ s, s ∈ Ioc t_k t_k1 → ‖f s (x s) (uCont s) - f t_k (x t_k) (u k)‖ ≤ ε := by
        filter_upwards [hne_tk1] with s hs_ne hs_mem
        exact hdef k hk s ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht_le hpt intervalIntegrable_const
      simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul,
        hsub_t, mul_comm h ε] using hnorm
    have hsplit : z (k + 1) - x t_k1 = (z k - x t_k) +
        h * (f t_k (z k) (u k) - f t_k (x t_k) (u k)) -
        ∫ s in t_k..t_k1, (f s (x s) (uCont s) - f t_k (x t_k) (u k)) := by
      have hint_sub : (∫ s in t_k..t_k1, (f s (x s) (uCont s) - f t_k (x t_k) (u k))) =
          (x t_k1 - x t_k) - h * f t_k (x t_k) (u k) := by
        rw [intervalIntegral.integral_sub hi_kk1 intervalIntegrable_const, ← hx_diff, ← hconst]
      rw [hint_sub, show z (k + 1) = z k + h * f t_k (z k) (u k) from eulerStateRollout1D_succ ..]
      ring
    have hlip_k : h * |f t_k (z k) (u k) - f t_k (x t_k) (u k)| ≤ h * L_x * e k := by
      simpa only [e, mul_assoc] using mul_le_mul_of_nonneg_left
        (hf_lip k hk (z k) (hz_mem k hk) (x t_k) (hx_mem t_k htk_mem)) hh
    have habs : |z (k + 1) - x t_k1| ≤ |z k - x t_k| +
        |h * (f t_k (z k) (u k) - f t_k (x t_k) (u k))| +
        |∫ s in t_k..t_k1, (f s (x s) (uCont s) - f t_k (x t_k) (u k))| :=
      hsplit ▸ (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul, abs_of_nonneg hh] at habs
    change e (k + 1) ≤ (1 + h * L_x) * e k + ε * h
    linarith [habs, hlip_k, hrem]
  have hgeom := discrete_gronwall_geom_sum hh hL he0 he_step
  intro k hk
  refine ⟨by simpa only [mul_assoc] using hgeom k hk, (hgeom k hk).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (geom_sum_mul_step_le_exp hT hN hL hk) hε).trans_eq
    (by rw [← mul_assoc])

/-- **Global `O(T / N)` Forward Euler convergence theorem on bounded stock region `S`.**
Given an exact trajectory `x(t)` and Euler rollout `z_k` remaining in `S`, state Lipschitz constant
`L_x ≥ 0` on `S`, trajectory slope bound `|f s (x s) (uCont s)| ≤ M`, and gridwise time/control
Lipschitz bound `|f s y (uCont s) - f t_k y (u k)| ≤ C_t * |s - t_k|` on `S`, the Euler error
at every node `k ≤ N` obeys `|z_k - x(t_k)| ≤ (L_x * M + C_t) * T * exp (L_x * T) * h`. -/
theorem eulerStateRollout1D_global_error_le
    {f : ℝ → ℝ → ℝ → ℝ} {S : Set ℝ} {x uCont : ℝ → ℝ} {T x₀ L_x C_t M : ℝ} {N : ℕ}
    {u : ℕ → ℝ} (hT : 0 ≤ T) (hN : 0 < N) (hL : 0 ≤ L_x) (hC : 0 ≤ C_t) (hM : 0 ≤ M)
    (hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, f s (x s) (uCont s))
    (hf_int : IntervalIntegrable (fun s ↦ f s (x s) (uCont s)) volume 0 T)
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ S)
    (hz_mem : ∀ k < N, eulerStateRollout1D f T x₀ N u k ∈ S)
    (hf_bound : ∀ s ∈ Icc 0 T, |f s (x s) (uCont s)| ≤ M)
    (hf_lip_x : ∀ s ∈ Icc 0 T, ∀ y ∈ S, ∀ w ∈ S, ∀ v : ℝ, |f s y v - f s w v| ≤ L_x * |y - w|)
    (hf_lip_tu : ∀ k < N, ∀ s ∈ Ioo (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)),
      ∀ y ∈ S, |f s y (uCont s) - f (timeGridNode 0 T N k) y (u k)| ≤
        C_t * |s - timeGridNode 0 T N k|) :
    ∀ k ≤ N,
      |eulerStateRollout1D f T x₀ N u k - x (timeGridNode 0 T N k)| ≤
        (L_x * M + C_t) * T * Real.exp (L_x * T) * timeGridStep 0 T N := by
  set h := timeGridStep 0 T N
  have hh : 0 ≤ h := timeGridStep_nonneg hT N
  have hdef : ∀ k < N, ∀ s ∈ Ioo (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)),
      |f s (x s) (uCont s) - f (timeGridNode 0 T N k) (x (timeGridNode 0 T N k)) (u k)| ≤
        (L_x * M + C_t) * h := by
    intro k hk s hs
    set t_k := timeGridNode 0 T N k
    have htk_mem : t_k ∈ Icc 0 T := timeGridNode_mem_Icc hT hk.le
    have hs_mem : s ∈ Icc 0 T :=
      ⟨htk_mem.1.trans hs.1.le, hs.2.le.trans (timeGridNode_mem_Icc hT hk).2⟩
    have hdist' : s - t_k ≤ h := by linarith [hs.2, timeGridNode_succ_sub 0 T N k]
    have hdist : |s - t_k| ≤ h := (abs_of_nonneg (sub_nonneg.mpr hs.1.le)).symm ▸ hdist'
    have hx_dist : |x s - x t_k| ≤ M * h := by
      have hpt : ∀ᵐ τ, τ ∈ Ioc t_k s → ‖f τ (x τ) (uCont τ)‖ ≤ M :=
        ae_of_all _ fun τ hτ ↦ hf_bound τ ⟨htk_mem.1.trans hτ.1.le, hτ.2.trans hs_mem.2⟩
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le hs.1.le hpt
        intervalIntegrable_const
      rw [Real.norm_eq_abs, ← integral_sub_of_sol hT hx_sol hf_int htk_mem hs_mem,
        intervalIntegral.integral_const, smul_eq_mul] at hnorm
      exact hnorm.trans ((mul_le_mul_of_nonneg_right hdist' hM).trans_eq (mul_comm _ _))
    have h1 := hf_lip_x s hs_mem (x s) (hx_mem s hs_mem) (x t_k) (hx_mem t_k htk_mem) (uCont s)
    have h2 := hf_lip_tu k hk s hs (x t_k) (hx_mem t_k htk_mem)
    have h3 : |f s (x s) (uCont s) - f t_k (x t_k) (u k)| ≤
        |f s (x s) (uCont s) - f s (x t_k) (uCont s)| +
          |f s (x t_k) (uCont s) - f t_k (x t_k) (u k)| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        (f s (x s) (uCont s) - f s (x t_k) (uCont s))
        (f s (x t_k) (uCont s) - f t_k (x t_k) (u k))
    have h4 : L_x * |x s - x t_k| ≤ L_x * M * h :=
      (mul_le_mul_of_nonneg_left hx_dist hL).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_left hdist hC]
  have hbound := eulerStateRollout1D_error_le_of_defect (S := S) hT hN hL
    (by positivity : 0 ≤ (L_x * M + C_t) * h) hx_sol hf_int hx_mem hz_mem
    (fun k hk y hy w hw ↦ hf_lip_x _ (timeGridNode_mem_Icc hT hk.le) y hy w hw (u k)) hdef
  exact fun k hk ↦ (hbound k hk).2.trans_eq (by ring)

private lemma abs_coe_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (y₁ y₂ : ℝ) :
    |(Set.projIcc a b hab y₁ : ℝ) - (Set.projIcc a b hab y₂ : ℝ)| ≤ |y₁ - y₂| := by
  rw [Set.coe_projIcc, Set.coe_projIcc]
  have hmin : ∀ u v : ℝ, |min b u - min b v| ≤ |u - v| := fun u v ↦ by
    rcases le_total b u with hu | hu <;> rcases le_total b v with hv | hv
    · simp [min_eq_left hu, min_eq_left hv]
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (sub_nonneg.mpr hv)]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (sub_nonpos.mpr hu), abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [min_eq_right hu, min_eq_right hv]
  have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := fun u v ↦ by
    rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (sub_nonneg.mpr hu)]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (sub_nonpos.mpr hv), abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · simp [max_eq_left hu, max_eq_left hv]
  exact (hmax _ _).trans (hmin y₁ y₂)

/-- Bridge from the interval-clamped Carathéodory ODE `Set.projIcc a b hab` to the global
`O(T / N)` Euler convergence bound when both `hf_car.forwardSol x₀` and the Euler iterates stay
inside `Icc a b` (requiring no global Lipschitzness on `ℝ`). -/
theorem eulerStateRollout1D_global_error_le_of_caratheodory
    {f : ℝ → ℝ → ℝ → ℝ} {uCont : ℝ → ℝ} {kLip : ℝ → ℝ} {a b T x₀ L_x C_t M : ℝ}
    {N : ℕ} {u : ℕ → ℝ} (hab : a ≤ b)
    (hf_car : ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ f t (Set.projIcc a b hab y : ℝ) (uCont t)) 0 T kLip)
    (hT : 0 ≤ T) (hN : 0 < N) (hL : 0 ≤ L_x) (hC : 0 ≤ C_t) (hM : 0 ≤ M)
    (hx_mem : ∀ t ∈ Icc 0 T, hf_car.forwardSol x₀ t ∈ Icc a b)
    (hz_mem : ∀ k < N, eulerStateRollout1D f T x₀ N u k ∈ Icc a b)
    (hf_bound : ∀ s ∈ Icc 0 T, |f s (hf_car.forwardSol x₀ s) (uCont s)| ≤ M)
    (hf_lip_x : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, ∀ w ∈ Icc a b, ∀ v : ℝ,
      |f s y v - f s w v| ≤ L_x * |y - w|)
    (hf_lip_tu : ∀ k < N, ∀ s ∈ Ioo (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)),
      ∀ y ∈ Icc a b, |f s y (uCont s) - f (timeGridNode 0 T N k) y (u k)| ≤
        C_t * |s - timeGridNode 0 T N k|) :
    ∀ k ≤ N,
      |eulerStateRollout1D f T x₀ N u k - hf_car.forwardSol x₀ (timeGridNode 0 T N k)| ≤
        (L_x * M + C_t) * T * Real.exp (L_x * T) * timeGridStep 0 T N := by
  have hx_sol : ∀ t ∈ Icc 0 T,
      hf_car.forwardSol x₀ t = x₀ + ∫ s in 0..t, f s (hf_car.forwardSol x₀ s) (uCont s) := by
    intro t ht
    rw [hf_car.forwardSol_eq_add_intervalIntegral x₀ t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc 0 T := (uIcc_of_le ht.1 ▸ hs) |> Icc_subset_Icc_right ht.2
    rw [Set.projIcc_of_mem hab (hx_mem s hs_Icc)]
  have hf_int : IntervalIntegrable
      (fun s ↦ f s (hf_car.forwardSol x₀ s) (uCont s)) volume 0 T := by
    have hi := hf_car.integrableOn_comp (hf_car.continuousOn_forwardSol x₀)
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (hi.congr_fun (fun s hs ↦ ?_) measurableSet_Icc)
    exact congrArg (fun z ↦ f s z (uCont s))
      (congrArg Subtype.val (Set.projIcc_of_mem hab (hx_mem s hs)))
  exact eulerStateRollout1D_global_error_le (S := Icc a b) hT hN hL hC hM
    hx_sol hf_int hx_mem hz_mem hf_bound hf_lip_x hf_lip_tu

private lemma projIcc_sol_mem_Icc {f : ℝ → ℝ → ℝ → ℝ} {uCont : ℝ → ℝ} {a b T x₀ : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hx₀ : x₀ ∈ Icc a b) {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_int : ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in 0..t, f s (Set.projIcc a b hab (x s) : ℝ) (uCont s))
    (hf_int : IntervalIntegrable
      (fun s ↦ f s (Set.projIcc a b hab (x s) : ℝ) (uCont s)) volume 0 T)
    (h_inward : ∀ t ∈ Icc 0 T, 0 ≤ f t a (uCont t) ∧ f t b (uCont t) ≤ 0) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc a b := by
  intro t ht
  have hx0 : x 0 = x₀ := by
    rw [hx_int 0 (left_mem_Icc.mpr hT), intervalIntegral.integral_same, add_zero]
  have hxt_cont : ContinuousOn x (Icc 0 t) := hx_cont.mono (Icc_subset_Icc_right ht.2)
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    let S_lo : Set ℝ := Icc 0 t ∩ x ⁻¹' Ici a
    have h0 : 0 ∈ S_lo := ⟨⟨le_rfl, ht.1⟩, by simpa only [mem_preimage, mem_Ici, hx0] using hx₀.1⟩
    have hS_bdd : BddAbove S_lo := ⟨t, fun _ hτ ↦ hτ.1.2⟩
    have hS_closed : IsClosed S_lo :=
      hxt_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨⟨hτ₀_0, hτ₀_t⟩, ha_mem⟩ := hS_closed.csSup_mem ⟨0, h0⟩ hS_bdd
    have ha_le : a ≤ x (sSup S_lo) := ha_mem
    set τ₀ := sSup S_lo
    have hτ₀_lt : τ₀ < t := lt_of_le_of_ne hτ₀_t fun h_eq ↦ by linarith [h_eq ▸ ha_le]
    have h_lt_Ioo : ∀ τ ∈ Ioo τ₀ t, x τ < a := fun τ hτ ↦ by
      by_contra! hle
      exact absurd (le_csSup hS_bdd ⟨⟨hτ₀_0.trans hτ.1.le, hτ.2.le⟩, hle⟩) hτ.1.not_ge
    have hdiff := integral_sub_of_sol hT hx_int hf_int ⟨hτ₀_0, hτ₀_t.trans ht.2⟩ ht
    have hint_ge : 0 ≤ ∫ s in τ₀..t, f s (Set.projIcc a b hab (x s) : ℝ) (uCont s) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hτ₀_lt.le
        ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ τ₀ by simp [ae_iff, measure_singleton],
        show ∀ᵐ s : ℝ, s ≠ t by simp [ae_iff, measure_singleton]] with s hs0 hst hs_Icc
      have hs_oo : s ∈ Ioo τ₀ t := ⟨hs_Icc.1.lt_of_ne' hs0, hs_Icc.2.lt_of_ne hst⟩
      rw [show (Set.projIcc a b hab (x s) : ℝ) = a from
        congrArg Subtype.val (Set.projIcc_of_le_left hab (h_lt_Ioo s hs_oo).le)]
      exact (h_inward s ⟨hτ₀_0.trans hs_oo.1.le, hs_oo.2.le.trans ht.2⟩).1
    linarith
  · by_contra! hgt
    let S_hi : Set ℝ := Icc 0 t ∩ x ⁻¹' Iic b
    have h0 : 0 ∈ S_hi := ⟨⟨le_rfl, ht.1⟩, by simpa only [mem_preimage, mem_Iic, hx0] using hx₀.2⟩
    have hS_bdd : BddAbove S_hi := ⟨t, fun _ hτ ↦ hτ.1.2⟩
    have hS_closed : IsClosed S_hi :=
      hxt_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    obtain ⟨⟨hτ₀_0, hτ₀_t⟩, hb_mem⟩ := hS_closed.csSup_mem ⟨0, h0⟩ hS_bdd
    have hb_ge : x (sSup S_hi) ≤ b := hb_mem
    set τ₀ := sSup S_hi
    have hτ₀_lt : τ₀ < t := lt_of_le_of_ne hτ₀_t fun h_eq ↦ by linarith [h_eq ▸ hb_ge]
    have h_gt_Ioo : ∀ τ ∈ Ioo τ₀ t, b < x τ := fun τ hτ ↦ by
      by_contra! hle
      exact absurd (le_csSup hS_bdd ⟨⟨hτ₀_0.trans hτ.1.le, hτ.2.le⟩, hle⟩) hτ.1.not_ge
    have hdiff := integral_sub_of_sol hT hx_int hf_int ⟨hτ₀_0, hτ₀_t.trans ht.2⟩ ht
    have hint_le : ∫ s in τ₀..t, f s (Set.projIcc a b hab (x s) : ℝ) (uCont s) ≤ 0 := by
      have hnn : 0 ≤ ∫ s in τ₀..t, -(f s (Set.projIcc a b hab (x s) : ℝ) (uCont s)) := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict hτ₀_lt.le
          ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ τ₀ by simp [ae_iff, measure_singleton],
          show ∀ᵐ s : ℝ, s ≠ t by simp [ae_iff, measure_singleton]] with s hs0 hst hs_Icc
        have hs_oo : s ∈ Ioo τ₀ t := ⟨hs_Icc.1.lt_of_ne' hs0, hs_Icc.2.lt_of_ne hst⟩
        rw [show (Set.projIcc a b hab (x s) : ℝ) = b from
          congrArg Subtype.val (Set.projIcc_of_right_le hab (h_gt_Ioo s hs_oo).le)]
        exact neg_nonneg.mpr (h_inward s ⟨hτ₀_0.trans hs_oo.1.le, hs_oo.2.le.trans ht.2⟩).2
      rw [intervalIntegral.integral_neg] at hnn; linarith
    linarith

/-- **Local Carathéodory existence, invariance, and `O(T / N)` Euler convergence on `[a, b]`:**
under local measurability, boundedness, Lipschitzness on `Icc a b`, boundary inwardness
(`0 ≤ f t a (uCont t)` and `f t b (uCont t) ≤ 0`), and Euler iterates remaining in `Icc a b`,
there exists a continuous Carathéodory solution `x` staying in `Icc a b` and obeying the
`O(T / N)` global Euler error bound. -/
theorem exists_caratheodory_sol_and_euler_error_le_of_invariant_Icc
    {f : ℝ → ℝ → ℝ → ℝ} {uCont : ℝ → ℝ} {a b T x₀ L_x C_t M : ℝ} {N : ℕ} {u : ℕ → ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hN : 0 < N) (hL : 0 ≤ L_x) (hC : 0 ≤ C_t) (hM : 0 ≤ M)
    (hx₀ : x₀ ∈ Icc a b)
    (hmeas : ∀ y ∈ Icc a b, AEStronglyMeasurable (fun t ↦ f t y (uCont t))
      (volume.restrict (Icc 0 T)))
    (hf_bound : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, |f s y (uCont s)| ≤ M)
    (hf_lip_x : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, ∀ w ∈ Icc a b, ∀ v : ℝ,
      |f s y v - f s w v| ≤ L_x * |y - w|)
    (hf_lip_tu : ∀ k < N, ∀ s ∈ Ioo (timeGridNode 0 T N k) (timeGridNode 0 T N (k + 1)),
      ∀ y ∈ Icc a b, |f s y (uCont s) - f (timeGridNode 0 T N k) y (u k)| ≤
        C_t * |s - timeGridNode 0 T N k|)
    (h_inward : ∀ t ∈ Icc 0 T, 0 ≤ f t a (uCont t) ∧ f t b (uCont t) ≤ 0)
    (hz_mem : ∀ k < N, eulerStateRollout1D f T x₀ N u k ∈ Icc a b) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, x t ∈ Icc a b) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, f s (x s) (uCont s)) ∧
      ∀ k ≤ N,
        |eulerStateRollout1D f T x₀ N u k - x (timeGridNode 0 T N k)| ≤
          (L_x * M + C_t) * T * Real.exp (L_x * T) * timeGridStep 0 T N := by
  let fClamp : ℝ → ℝ → ℝ := fun t y ↦ f t (Set.projIcc a b hab y : ℝ) (uCont t)
  have hf_car : ODE.IsCaratheodoryLipschitzOn fClamp 0 T (fun _ ↦ L_x) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Filter.Eventually.of_forall fun _ ↦ hL,
      fun y ↦ hmeas _ (Set.projIcc a b hab y).2, ?_,
      (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun t ht y w ↦ ?_)⟩
    · refine IntegrableOn.of_bound measure_Icc_lt_top (hmeas _ (Set.projIcc a b hab 0).2) M ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun t ht ↦
        (Real.norm_eq_abs _).le.trans (hf_bound t ht _ (Set.projIcc a b hab 0).2)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hf_lip_x t ht _ (Set.projIcc a b hab y).2 _ (Set.projIcc a b hab w).2 (uCont t)).trans
        (mul_le_mul_of_nonneg_left (abs_coe_projIcc_sub_le hab y w) hL)
  let x := hf_car.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc 0 T) := hf_car.continuousOn_forwardSol x₀
  have hf_int_clamp : IntervalIntegrable (fun s ↦ fClamp s (x s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf_car.integrableOn_comp hx_cont)
  have hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Icc a b := projIcc_sol_mem_Icc hab hT hx₀ hx_cont
    (hf_car.forwardSol_eq_add_intervalIntegral x₀) hf_int_clamp h_inward
  have hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, f s (x s) (uCont s) := by
    intro t ht
    rw [show x t = hf_car.forwardSol x₀ t from rfl,
      hf_car.forwardSol_eq_add_intervalIntegral x₀ t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc 0 T := (uIcc_of_le ht.1 ▸ hs) |> Icc_subset_Icc_right ht.2
    dsimp only [fClamp]; rw [Set.projIcc_of_mem hab (hx_mem s hs_Icc)]
  exact ⟨x, hx_cont, hx_mem, hx_sol,
    eulerStateRollout1D_global_error_le_of_caratheodory hab hf_car hT hN hL hC hM
      hx_mem hz_mem (fun s hs ↦ hf_bound s hs _ (hx_mem s hs)) hf_lip_x hf_lip_tu⟩

/-- Concrete non-vacuity witness for `exists_caratheodory_sol_and_euler_error_le_of_invariant_Icc`
on the Table I–II Species 1 logistic fishery (`r = 0.5`, `k = 1000`, `x₀ = 150`, `T = 10`, `N = 20`)
with any `C_u`-Lipschitz continuous control `uCont t ∈ [0, 25]`: yields a Carathéodory solution
in `[100, 1000]` and the explicit `O(T / N)` Forward Euler convergence bound. -/
theorem table1_species1_euler_global_error_witness {uCont : ℝ → ℝ} {C_u : ℝ}
    (hCu : 0 ≤ C_u) (hu_cont : ContinuousOn uCont (Icc 0 10))
    (hu_mem : ∀ t ∈ Icc 0 10, uCont t ∈ Icc (0 : ℝ) 25)
    (hu_lip : ∀ s ∈ Icc 0 10, ∀ t ∈ Icc 0 10, |uCont s - uCont t| ≤ C_u * |s - t|) :
    let u : ℕ → ℝ := fun k ↦ uCont (timeGridNode 0 10 20 k)
    ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 10) ∧ (∀ t ∈ Icc 0 10, x t ∈ Icc (100 : ℝ) 1000) ∧
      (∀ t ∈ Icc 0 10, x t = 150 + ∫ s in 0..t, singleSpeciesRHS 0.5 1000 (x s) (uCont s)) ∧
      ∀ k ≤ 20,
        |eulerStateRollout1D (fun _ y v ↦ singleSpeciesRHS 0.5 1000 y v) 10 150 20 u k -
            x (timeGridNode 0 10 20 k)| ≤
          (0.5 * 150 + C_u) * 10 * Real.exp (0.5 * 10) * timeGridStep 0 10 20 := by
  intro u
  have hh0 : 0 ≤ timeGridStep 0 10 20 := timeGridStep_nonneg (by norm_num) 20
  have hh_val : timeGridStep 0 10 20 = 0.5 := by simp [timeGridStep_apply]; norm_num
  have hz_mem : ∀ k < 20,
      eulerStateRollout1D (fun _ y v ↦ singleSpeciesRHS 0.5 1000 y v) 10 150 20 u k ∈
        Icc (100 : ℝ) 1000 := by
    have h_all : ∀ k ≤ 20,
        eulerStateRollout1D (fun _ y v ↦ singleSpeciesRHS 0.5 1000 y v) 10 150 20 u k ∈
          Icc (100 : ℝ) 1000 := by
      intro k hk
      induction k with
      | zero => simp only [eulerStateRollout1D_zero, mem_Icc]; norm_num
      | succ m ih =>
        have hm : m < 20 := Nat.lt_of_succ_le hk
        have ih_m := ih hm.le
        have hum := hu_mem _ (timeGridNode_mem_Icc (by norm_num) hm.le)
        simp only [eulerStateRollout1D_succ, singleSpeciesRHS_apply]
        exact singleSpecies_euler_step_mem_Icc (by norm_num) (by norm_num) hh0
          (by rw [hh_val]; norm_num) (by norm_num) hum.1 ih_m
          (table1_species1_euler_step_lower hh0 (by rw [hh_val]; norm_num) ih_m hum.2)
    exact fun k hk ↦ h_all k hk.le
  refine exists_caratheodory_sol_and_euler_error_le_of_invariant_Icc (a := 100) (b := 1000)
    (T := 10) (x₀ := 150) (L_x := 0.5) (C_t := C_u) (M := 150) (N := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hCu (by norm_num)
    (by norm_num) ?_ ?_ ?_ ?_ ?_ hz_mem
  · intro y _; exact (continuousOn_const.sub hu_cont).aestronglyMeasurable measurableSet_Icc
  · intro s hs y hy
    simp only [singleSpeciesRHS_apply]
    have hlog_nn : 0 ≤ logisticGrowth 0.5 1000 y := by
      rw [logisticGrowth_apply]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hy.1]))
        (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hy.2))
    have hlog_le : logisticGrowth 0.5 1000 y ≤ 125 := by
      have hhalf := logisticGrowth_le_half (r := 0.5) (k := 1000) (by norm_num) (by norm_num) y
      have heq := logisticGrowth_half_eq (r := 0.5) (k := 1000) (by norm_num)
      linarith
    have hus := hu_mem s hs
    exact abs_le.mpr ⟨by linarith [hus.2], by linarith [hus.1]⟩
  · intro _ _ y hy w hw v
    simp only [singleSpeciesRHS_apply, sub_sub_sub_cancel_right]
    exact logisticGrowth_lipschitz_on_Icc (by norm_num) (by norm_num)
      ⟨by linarith [hy.1], hy.2⟩ ⟨by linarith [hw.1], hw.2⟩
  · intro k hk s hs y _
    have htk : timeGridNode 0 10 20 k ∈ Icc 0 10 := timeGridNode_mem_Icc (by norm_num) hk.le
    have hs_mem : s ∈ Icc 0 10 :=
      ⟨htk.1.trans hs.1.le, hs.2.le.trans (timeGridNode_mem_Icc (by norm_num) hk).2⟩
    simpa only [singleSpeciesRHS_apply, sub_sub_sub_cancel_left, abs_sub_comm] using
      hu_lip s hs_mem _ htk
  · intro t ht
    have hut := hu_mem t ht
    refine ⟨?_, ?_⟩
    · have hd : singleSpeciesRHS 0.5 1000 100 (uCont t) = 45 - uCont t := by
        simp only [singleSpeciesRHS_apply, logisticGrowth_apply]; norm_num
      linarith [hut.2]
    · have hd : singleSpeciesRHS 0.5 1000 1000 (uCont t) = -uCont t := by
        simp only [singleSpeciesRHS_apply, logisticGrowth_self 0.5 (k := 1000) (by norm_num),
          zero_sub]
      linarith [hut.1]

end EulerRollout

end Papers.arxiv_2501_09452
