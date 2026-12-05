module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.NumericalScheme

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# `Q¹` Space-Time Extension, Derivatives, FTC Identities, and Integration by Parts

Formalizes Section 3.2 and space-time regularity/IBP infrastructure of `arXiv:2501.18428` under
standard Lean axioms:

1. Discrete time slope `discreteTimeSlope` (`\label{def.tau}`) and upwind formula
   `discreteTimeSlope_eq_of_schemeStep`.
2. `Q¹` space-time extension `q1Ext` (`\label{defQ1ext}`), piecewise spatial derivative
   `q1ExtDx` (`\label{uepsilonx}`), and piecewise temporal derivative `q1ExtDt`
   (`\label{decompo.patuPeps}`), with periodicity, cell formulas, grid interpolation, global
   `L^∞` bound, continuity, and `exists_cell_time_of_mem_Icc`.
3. Measurability, integrability, `HasDerivAt`, FTC identities (`q1Ext_sub_eq_integral_q1ExtDx`,
   `q1Ext_sub_eq_integral_q1ExtDt`), and space-time integration by parts
   (`integral_q1Ext_mul_deriv_x`, `integral_q1Ext_mul_deriv_t`,
   `integral_q1Ext_mul_deriv_t_of_vanish`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Mesh Helpers and Discrete Time Slope -/

private lemma gridDx_mul_two_nat' (P : ℝ) {N : ℕ} (hN : 0 < N) :
    gridDx P N * (2 * N : ℝ) = 2 * P := by
  rw [gridDx_def]; field_simp [Nat.cast_ne_zero.mpr hN.ne']

private lemma gridDt_mul_nat (T : ℝ) {NT : ℕ} (hNT : 0 < NT) : (NT : ℝ) * gridDt T NT = T := by
  rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr hNT.ne']

private lemma sum_range_zmod' {n : ℕ} [NeZero n] {α : Type*} [AddCommMonoid α]
    (f : ZMod n → α) : ∑ j ∈ Finset.range n, f (j : ZMod n) = ∑ j : ZMod n, f j := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
    (fun _ _ ↦ rfl)
  intro a ha b hb h; rw [Finset.mem_range] at ha hb
  have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

/-- Discrete time slope `τ_i^{P, n + 1/2} = (u^{n+1}_i - u^n_i) / Δt` (`\label{def.tau}`). -/
noncomputable def discreteTimeSlope (T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (n : ℕ) (i : ZMod (2 * N)) : ℝ :=
  if 0 < NT then
    (u ⟨min (n + 1) NT, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ i -
      u ⟨min n NT, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ i) / gridDt T NT
  else 0

theorem discreteTimeSlope_def (T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (n : ℕ) (i : ZMod (2 * N)) :
    discreteTimeSlope T N NT u n i =
      if 0 < NT then
        (u ⟨min (n + 1) NT, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ i -
          u ⟨min n NT, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ i) / gridDt T NT
      else 0 := by rfl

@[simp]
theorem discreteTimeSlope_of_lt {T : ℝ} {N NT : ℕ}
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {n : ℕ} (hn : n < NT) (i : ZMod (2 * N)) :
    discreteTimeSlope T N NT u n i =
      (u ⟨n + 1, Nat.succ_lt_succ hn⟩ i - u ⟨n, Nat.lt_succ_of_lt hn⟩ i) / gridDt T NT := by
  have hNT : 0 < NT := Nat.zero_lt_of_lt hn
  simp only [discreteTimeSlope_def, ite_eq_left_iff.mpr fun h ↦ (h hNT).elim]
  congr 2 <;> exact congrArg (u · i) (Fin.ext (by dsimp; omega))

/-- Upwind decomposition `\label{tau in theta}` of `discreteTimeSlope` from `schemeStepEq`. -/
theorem discreteTimeSlope_eq_of_schemeStep {T P LP : ℝ} {K : ℝ → ℝ} {M N NT : ℕ}
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (n : Fin NT)
    (hstep : schemeStepEq T P LP K M N NT (u n.castSucc) (u n.succ)) (i : ZMod (2 * N)) :
    discreteTimeSlope T N NT u n.1 i =
      posPart (discreteVelocity P K M N (u n.succ) i) *
          (discreteGrad P N (u n.castSucc) i + LP) -
        negPart (discreteVelocity P K M N (u n.succ) i) *
          (discreteGrad P N (u n.castSucc) (i - 1) + LP) := by
  rw [discreteTimeSlope_of_lt u n.2 i]
  have hst := (schemeStepEq_iff T P LP K M N NT (u n.castSucc) (u n.succ)).1 hstep i
  have hvel := posPart_sub_negPart (discreteVelocity P K M N (u n.succ) i)
  change (u n.succ i - u n.castSucc i) / gridDt T NT = _
  rw [hst, show LP * discreteVelocity P K M N (u n.succ) i =
    LP * (posPart (discreteVelocity P K M N (u n.succ) i) -
      negPart (discreteVelocity P K M N (u n.succ) i)) from congrArg (LP * ·) hvel.symm]; ring

/-! ### `Q¹` Bilinear Space-Time Extension and Piecewise Derivatives -/

/-- `Q¹` bilinear space-time extension of a discrete grid function `u` (`\label{defQ1ext}`). -/
noncomputable def q1Ext (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) : ℝ :=
  if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
    let k : ℤ := ⌊x / gridDx P N⌋; let rx : ℝ := x / gridDx P N - (k : ℝ)
    let s : ℝ := min (max t 0) T; let n : ℕ := min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋)
    let rt : ℝ := (s - (n : ℝ) * gridDt T NT) / gridDt T NT
    let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
    let u_l0 := u ⟨n, Nat.lt_succ_of_lt hn⟩ (k : ZMod (2 * N))
    let u_r0 := u ⟨n, Nat.lt_succ_of_lt hn⟩ ((k + 1 : ℤ) : ZMod (2 * N))
    let u_l1 := u ⟨n + 1, Nat.succ_lt_succ hn⟩ (k : ZMod (2 * N))
    let u_r1 := u ⟨n + 1, Nat.succ_lt_succ hn⟩ ((k + 1 : ℤ) : ZMod (2 * N))
    rt * (rx * u_r1 + (1 - rx) * u_l1) + (1 - rt) * (rx * u_r0 + (1 - rx) * u_l0)
  else 0

theorem q1Ext_def (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    q1Ext P T N NT u x t =
      if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
        let k : ℤ := ⌊x / gridDx P N⌋; let rx : ℝ := x / gridDx P N - (k : ℝ)
        let s : ℝ := min (max t 0) T; let n : ℕ := min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋)
        let rt : ℝ := (s - (n : ℝ) * gridDt T NT) / gridDt T NT
        let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
        let u_l0 := u ⟨n, Nat.lt_succ_of_lt hn⟩ (k : ZMod (2 * N))
        let u_r0 := u ⟨n, Nat.lt_succ_of_lt hn⟩ ((k + 1 : ℤ) : ZMod (2 * N))
        let u_l1 := u ⟨n + 1, Nat.succ_lt_succ hn⟩ (k : ZMod (2 * N))
        let u_r1 := u ⟨n + 1, Nat.succ_lt_succ hn⟩ ((k + 1 : ℤ) : ZMod (2 * N))
        rt * (rx * u_r1 + (1 - rx) * u_l1) + (1 - rt) * (rx * u_r0 + (1 - rx) * u_l0)
      else 0 := by rfl

/-- Piecewise spatial derivative `∂_x u^{P,ε}_M` (`\label{uepsilonx}`). -/
noncomputable def q1ExtDx (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) : ℝ :=
  if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
    let k : ℤ := ⌊x / gridDx P N⌋; let s : ℝ := min (max t 0) T
    let n : ℕ := min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋)
    let rt : ℝ := (s - (n : ℝ) * gridDt T NT) / gridDt T NT
    let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
    rt * discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn⟩) (k : ZMod (2 * N)) +
      (1 - rt) * discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (k : ZMod (2 * N))
  else 0

theorem q1ExtDx_def (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    q1ExtDx P T N NT u x t =
      if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
        let k : ℤ := ⌊x / gridDx P N⌋; let s : ℝ := min (max t 0) T
        let n : ℕ := min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋)
        let rt : ℝ := (s - (n : ℝ) * gridDt T NT) / gridDt T NT
        let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
        rt * discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn⟩) (k : ZMod (2 * N)) +
          (1 - rt) * discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (k : ZMod (2 * N))
      else 0 := by rfl

/-- Piecewise temporal derivative `∂_t u^{P,ε}_M` (`\label{decompo.patuPeps}`). -/
noncomputable def q1ExtDt (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) : ℝ :=
  if 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
    let k : ℤ := ⌊x / gridDx P N⌋; let rx : ℝ := x / gridDx P N - (k : ℝ)
    let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
    rx * discreteTimeSlope T N NT u n ((k + 1 : ℤ) : ZMod (2 * N)) +
      (1 - rx) * discreteTimeSlope T N NT u n (k : ZMod (2 * N))
  else 0

theorem q1ExtDt_def (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    q1ExtDt P T N NT u x t =
      if 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
        let k : ℤ := ⌊x / gridDx P N⌋; let rx : ℝ := x / gridDx P N - (k : ℝ)
        let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
        rx * discreteTimeSlope T N NT u n ((k + 1 : ℤ) : ZMod (2 * N)) +
          (1 - rx) * discreteTimeSlope T N NT u n (k : ZMod (2 * N))
      else 0 := by rfl

private lemma floor_add_two_period {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ⌊(x + 2 * P) / gridDx P N⌋ = ⌊x / gridDx P N⌋ + (2 * N : ℤ) ∧
      (x + 2 * P) / gridDx P N - ((⌊x / gridDx P N⌋ + (2 * N : ℤ) : ℤ) : ℝ) =
        x / gridDx P N - (⌊x / gridDx P N⌋ : ℝ) := by
  have h2P : (x + 2 * P) / gridDx P N = x / gridDx P N + ((2 * N : ℤ) : ℝ) := by
    rw [gridDx_def]; push_cast; field_simp [hP.ne', Nat.cast_ne_zero.mpr hN.ne']
  refine ⟨by rw [h2P, Int.floor_add_intCast], ?_⟩; rw [h2P]; push_cast; ring

private lemma intCast_add_two_mul_zmod (N : ℕ) (k : ℤ) :
    ((k + (2 * N : ℤ) : ℤ) : ZMod (2 * N)) = (k : ZMod (2 * N)) := by
  rw [Int.cast_add, show ((2 * N : ℤ) : ZMod (2 * N)) = ((2 * N : ℕ) : ZMod (2 * N)) by
    push_cast; rfl, ZMod.natCast_self, add_zero]

/-- Spatial `2 * P`-periodicity of `q1Ext`. -/
theorem q1Ext_per {P T : ℝ} (hP : 0 < P) {N NT : ℕ} (hN : 0 < N)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    q1Ext P T N NT u (x + 2 * P) t = q1Ext P T N NT u x t := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · obtain ⟨hfl, hrx⟩ := floor_add_two_period hP hN x
    simp only [q1Ext_def, dite_eq_left h, hfl, hrx, intCast_add_two_mul_zmod,
      show ⌊x / gridDx P N⌋ + (2 * N : ℤ) + 1 = ⌊x / gridDx P N⌋ + 1 + (2 * N : ℤ) by ring]
  · simp only [q1Ext_def, dite_eq_right h]

/-- Spatial `2 * P`-periodicity of `q1ExtDx`. -/
theorem q1ExtDx_per {P T : ℝ} (hP : 0 < P) {N NT : ℕ} (hN : 0 < N)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    q1ExtDx P T N NT u (x + 2 * P) t = q1ExtDx P T N NT u x t := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · obtain ⟨hfl, _⟩ := floor_add_two_period hP hN x
    simp only [q1ExtDx_def, dite_eq_left h, hfl, intCast_add_two_mul_zmod]
  · simp only [q1ExtDx_def, dite_eq_right h]

/-- Spatial `2 * P`-periodicity of `q1ExtDt`. -/
theorem q1ExtDt_per {P T : ℝ} (hP : 0 < P) {N NT : ℕ} (hN : 0 < N)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    q1ExtDt P T N NT u (x + 2 * P) t = q1ExtDt P T N NT u x t := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · obtain ⟨hfl, hrx⟩ := floor_add_two_period hP hN x
    simp only [q1ExtDt_def, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, hfl, hrx,
      intCast_add_two_mul_zmod,
      show ⌊x / gridDx P N⌋ + (2 * N : ℤ) + 1 = ⌊x / gridDx P N⌋ + 1 + (2 * N : ℤ) by ring]
  · simp only [q1ExtDt_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

theorem q1Ext_clamp_time {P T : ℝ} (hT : 0 ≤ T) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t : ℝ) :
    q1Ext P T N NT u x t = q1Ext P T N NT u x (min (max t 0) T) := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · simp only [q1Ext_def, dite_eq_left h,
      max_eq_left (le_min (le_max_right t 0) hT), min_eq_left (min_le_right _ _)]
  · simp only [q1Ext_def, dite_eq_right h]

private lemma linInterpX_cell_eq {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N)
    (v : ZMod (2 * N) → ℝ) {k : ℤ} {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N)) :
    (x / gridDx P N - (⌊x / gridDx P N⌋ : ℝ)) * v ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)) +
        (1 - (x / gridDx P N - (⌊x / gridDx P N⌋ : ℝ))) * v (⌊x / gridDx P N⌋ : ZMod (2 * N)) =
      ((x - (k : ℝ) * gridDx P N) / gridDx P N) * v ((k + 1 : ℤ) : ZMod (2 * N)) +
        (1 - (x - (k : ℝ) * gridDx P N) / gridDx P N) * v (k : ZMod (2 * N)) := by
  have hdx := gridDx_pos hP hN
  rcases eq_or_lt_of_le hx.2 with heq | hlt
  · rw [heq]
    have hdiv : (((k : ℝ) + 1) * gridDx P N) / gridDx P N = ((k + 1 : ℤ) : ℝ) := by
      push_cast; field_simp [hdx.ne']
    have hrx' : (((k : ℝ) + 1) * gridDx P N - (k : ℝ) * gridDx P N) / gridDx P N = 1 := by
      field_simp [hdx.ne']; ring
    rw [hdiv, Int.floor_intCast, hrx']; simp
  · have hfl : ⌊x / gridDx P N⌋ = k := Int.floor_eq_iff.2 ⟨(le_div_iff₀ hdx).2 hx.1,
      (div_lt_iff₀ hdx).2 hlt⟩
    rw [hfl, show x / gridDx P N - (k : ℝ) = (x - (k : ℝ) * gridDx P N) / gridDx P N by
      field_simp [hdx.ne']]

private lemma time_clamp_eq_of_cell {T : ℝ} (hT : 0 < T) {NT : ℕ} (hNT : 0 < NT)
    {n : ℕ} (hn : n < NT) {t : ℝ}
    (ht : t ∈ Icc ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT)) :
    min (max t 0) T = t := by
  have hdt := gridDt_pos hT hNT
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hdt.le).trans ht.1
  have htT : t ≤ T := ht.2.trans <|
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) + 1 ≤ NT) hdt.le).trans_eq
      (gridDt_mul_nat T hNT)
  rw [max_eq_left ht0, min_eq_left htT]

private lemma linInterpT_cell_eq {T : ℝ} (hT : 0 < T) {NT : ℕ} (hNT : 0 < NT)
    (row : Fin (NT + 1) → ℝ) {n : ℕ} (hn : n < NT) {t : ℝ}
    (ht : t ∈ Icc ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT)) :
    let dt := gridDt T NT; let s := min (max t 0) T
    let m := min (NT - 1) (Int.toNat ⌊s / dt⌋); let rt := (s - (m : ℝ) * dt) / dt
    let hm : m < NT := Nat.lt_of_le_pred hNT (Nat.min_le_left _ _)
    rt * row ⟨m + 1, Nat.succ_lt_succ hm⟩ + (1 - rt) * row ⟨m, Nat.lt_succ_of_lt hm⟩ =
      ((t - (n : ℝ) * dt) / dt) * row ⟨n + 1, Nat.succ_lt_succ hn⟩ +
        (1 - (t - (n : ℝ) * dt) / dt) * row ⟨n, Nat.lt_succ_of_lt hn⟩ := by
  have hdt := gridDt_pos hT hNT; dsimp only; rw [time_clamp_eq_of_cell hT hNT hn ht]
  rcases eq_or_lt_of_le ht.2 with heq | hlt
  · rw [heq]
    have hdiv : (((n : ℝ) + 1) * gridDt T NT) / gridDt T NT = (((n + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast; field_simp [hdt.ne']
    have htoNat : Int.toNat ⌊(((n : ℝ) + 1) * gridDt T NT) / gridDt T NT⌋ = n + 1 := by
      rw [hdiv, Int.floor_intCast, Int.toNat_natCast]
    have hrt' : (((n : ℝ) + 1) * gridDt T NT - (n : ℝ) * gridDt T NT) / gridDt T NT = 1 := by
      field_simp [hdt.ne']; ring
    rw [hrt', one_mul, sub_self, zero_mul, add_zero]
    by_cases hn1 : n + 1 < NT
    · have hm : min (NT - 1) (Int.toNat ⌊(((n : ℝ) + 1) * gridDt T NT) / gridDt T NT⌋) =
          n + 1 := by rw [htoNat]; exact min_eq_right (by omega)
      have hrt0 : ((((n : ℝ) + 1) * gridDt T NT) - ((n + 1 : ℕ) : ℝ) * gridDt T NT) /
          gridDt T NT = 0 := by push_cast; field_simp [hdt.ne']; ring
      simp only [hm, hrt0, zero_mul, sub_zero, one_mul, zero_add]
    · have hm : min (NT - 1) (Int.toNat ⌊(((n : ℝ) + 1) * gridDt T NT) / gridDt T NT⌋) = n := by
        rw [htoNat]; omega
      simp only [hm, hrt', one_mul, sub_self, zero_mul, add_zero]
  · have hfl : ⌊t / gridDt T NT⌋ = (n : ℤ) := Int.floor_eq_iff.2
      ⟨(le_div_iff₀ hdt).2 ht.1, (div_lt_iff₀ hdt).2 (by simpa [Int.cast_natCast] using hlt)⟩
    have hm : min (NT - 1) (Int.toNat ⌊t / gridDt T NT⌋) = n := by
      rw [hfl, Int.toNat_natCast]; exact min_eq_right (by omega)
    simp only [hm]

/-- Exact bilinear cell formula (`\label{defQ1ext}`) for `q1Ext` on every closed grid cell
`[k Δx, (k + 1) Δx] × [n Δt, (n + 1) Δt]`. -/
theorem q1Ext_cell_eq {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {k : ℤ} {n : ℕ} (hn : n < NT) {x t : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N))
    (ht : t ∈ Icc ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT)) :
    q1Ext P T N NT u x t =
      ((t - (n : ℝ) * gridDt T NT) / gridDt T NT) *
          (((x - (k : ℝ) * gridDx P N) / gridDx P N) *
              u ⟨n + 1, Nat.succ_lt_succ hn⟩ ((k + 1 : ℤ) : ZMod (2 * N)) +
            (1 - (x - (k : ℝ) * gridDx P N) / gridDx P N) *
              u ⟨n + 1, Nat.succ_lt_succ hn⟩ (k : ZMod (2 * N))) +
        (1 - (t - (n : ℝ) * gridDt T NT) / gridDt T NT) *
          (((x - (k : ℝ) * gridDx P N) / gridDx P N) *
              u ⟨n, Nat.lt_succ_of_lt hn⟩ ((k + 1 : ℤ) : ZMod (2 * N)) +
            (1 - (x - (k : ℝ) * gridDx P N) / gridDx P N) *
              u ⟨n, Nat.lt_succ_of_lt hn⟩ (k : ZMod (2 * N))) := by
  rw [q1Ext_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]
  let row : Fin (NT + 1) → ℝ := fun m ↦
    (x / gridDx P N - (⌊x / gridDx P N⌋ : ℝ)) * u m ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)) +
      (1 - (x / gridDx P N - (⌊x / gridDx P N⌋ : ℝ))) * u m (⌊x / gridDx P N⌋ : ZMod (2 * N))
  have ht_eq := linInterpT_cell_eq hT hNT row hn ht; dsimp only [row] at ht_eq
  rw [ht_eq, linInterpX_cell_eq hP hN (u ⟨n + 1, Nat.succ_lt_succ hn⟩) hx,
    linInterpX_cell_eq hP hN (u ⟨n, Nat.lt_succ_of_lt hn⟩) hx]

/-- Exact piecewise-linear-in-`t` cell formula (`\label{uepsilonx}`) for `q1ExtDx`. -/
theorem q1ExtDx_cell_eq {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {k : ℤ} {n : ℕ} (hn : n < NT) {x t : ℝ}
    (hx : x ∈ Ico ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N))
    (ht : t ∈ Icc ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT)) :
    q1ExtDx P T N NT u x t =
      ((t - (n : ℝ) * gridDt T NT) / gridDt T NT) *
          discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn⟩) (k : ZMod (2 * N)) +
        (1 - (t - (n : ℝ) * gridDt T NT) / gridDt T NT) *
          discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (k : ZMod (2 * N)) := by
  have hdx := gridDx_pos hP hN
  have hfl : ⌊x / gridDx P N⌋ = k := Int.floor_eq_iff.2 ⟨(le_div_iff₀ hdx).2 hx.1,
    (div_lt_iff₀ hdx).2 hx.2⟩
  rw [q1ExtDx_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]; dsimp only; rw [hfl]
  exact linInterpT_cell_eq hT hNT (fun m ↦ discreteGrad P N (u m) (k : ZMod (2 * N))) hn ht

/-- Exact piecewise-linear-in-`x` cell formula (`\label{decompo.patuPeps}`) for `q1ExtDt`. -/
theorem q1ExtDt_cell_eq {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {k : ℤ} {n : ℕ} (hn : n < NT) {x t : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N))
    (ht : t ∈ Ico ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT)) :
    q1ExtDt P T N NT u x t =
      ((x - (k : ℝ) * gridDx P N) / gridDx P N) *
          discreteTimeSlope T N NT u n ((k + 1 : ℤ) : ZMod (2 * N)) +
        (1 - (x - (k : ℝ) * gridDx P N) / gridDx P N) *
          discreteTimeSlope T N NT u n (k : ZMod (2 * N)) := by
  have hdt := gridDt_pos hT hNT
  have hfl : ⌊t / gridDt T NT⌋ = (n : ℤ) := Int.floor_eq_iff.2
    ⟨(le_div_iff₀ hdt).2 ht.1, (div_lt_iff₀ hdt).2 (by simpa [Int.cast_natCast] using ht.2)⟩
  have hm : min (NT - 1) (Int.toNat ⌊t / gridDt T NT⌋) = n := by
    rw [hfl, Int.toNat_natCast]; exact min_eq_right (by omega)
  rw [q1ExtDt_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hP, hT, hN, hNT⟩).elim]; dsimp only
  rw [time_clamp_eq_of_cell hT hNT hn (Ico_subset_Icc_self ht), hm]
  exact linInterpX_cell_eq hP hN (discreteTimeSlope T N NT u n) hx

theorem exists_cell_time_of_mem_Icc {T : ℝ} (hT : 0 < T) {NT : ℕ} (hNT : 0 < NT)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ n : ℕ, n < NT ∧ t ∈ Icc ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT) ∧
      (t < T → t ∈ Ico ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT)) := by
  have hdt := gridDt_pos hT hNT
  rcases eq_or_lt_of_le ht.2 with heq | hltT
  · refine ⟨NT - 1, Nat.sub_lt hNT zero_lt_one, ?_, fun h ↦ absurd heq h.ne⟩
    have hNT1 : ((NT - 1 : ℕ) : ℝ) + 1 = (NT : ℝ) := by exact_mod_cast Nat.sub_add_cancel hNT
    rw [show (((NT - 1 : ℕ) : ℝ) + 1) * gridDt T NT = T by rw [hNT1, gridDt_mul_nat T hNT], heq]
    exact ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le NT 1) hdt.le).trans_eq
      (gridDt_mul_nat T hNT), le_rfl⟩
  · set n : ℕ := Int.toNat ⌊t / gridDt T NT⌋
    have hfl_nn : 0 ≤ ⌊t / gridDt T NT⌋ := Int.floor_nonneg.2 (div_nonneg ht.1 hdt.le)
    have hfl_lt : ⌊t / gridDt T NT⌋ < (NT : ℤ) := Int.floor_lt.2 <| by
      simpa using (div_lt_iff₀ hdt).2 (by rw [gridDt_mul_nat T hNT]; exact hltT)
    have hn_cast : (n : ℝ) = (⌊t / gridDt T NT⌋ : ℝ) := by
      dsimp only [n]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hlo : (n : ℝ) * gridDt T NT ≤ t := by
      rw [hn_cast]; exact (le_div_iff₀ hdt).1 (Int.floor_le _)
    have hhi : t < ((n : ℝ) + 1) * gridDt T NT := by
      rw [hn_cast]; exact (div_lt_iff₀ hdt).1 (Int.lt_floor_add_one _)
    exact ⟨n, by dsimp only [n]; omega, ⟨hlo, hhi.le⟩, fun _ ↦ ⟨hlo, hhi⟩⟩

/-- Exact grid-node interpolation: `q1Ext` equals `u n i` at `(x_i, t_n)`. -/
theorem q1Ext_gridPoint {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (i : ZMod (2 * N)) (n : Fin (NT + 1)) :
    q1Ext P T N NT u (gridPoint P N i) (gridTime T NT n.1) = u n i := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have hdx := gridDx_pos hP hN; have hdt := gridDt_pos hT hNT
  have hi_mem : gridPoint P N i ∈
      Icc (((i.val : ℤ) : ℝ) * gridDx P N) ((((i.val : ℤ) : ℝ) + 1) * gridDx P N) := by
    rw [gridPoint_def, Int.cast_natCast]; exact ⟨le_rfl, by linarith⟩
  have hx0 : (gridPoint P N i - ((i.val : ℤ) : ℝ) * gridDx P N) / gridDx P N = 0 := by
    rw [gridPoint_def, Int.cast_natCast, sub_self, zero_div]
  have hi_cast : ((i.val : ℤ) : ZMod (2 * N)) = i := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rcases Nat.lt_succ_iff_lt_or_eq.1 n.2 with hn_lt | hn_eq
  · rw [q1Ext_cell_eq hP hT hN hNT u hn_lt hi_mem
        (by rw [gridTime_def]; exact ⟨le_rfl, by linarith⟩),
      hx0, show (gridTime T NT n.1 - (n.1 : ℝ) * gridDt T NT) / gridDt T NT = 0 by
        rw [gridTime_def, sub_self, zero_div], hi_cast]
    simp only [zero_mul, sub_zero, one_mul, zero_add]
  · have hm : NT - 1 < NT := Nat.sub_lt hNT zero_lt_one
    have hNT1 : ((NT - 1 : ℕ) : ℝ) + 1 = (NT : ℝ) := by exact_mod_cast Nat.sub_add_cancel hNT
    rw [q1Ext_cell_eq hP hT hN hNT u hm hi_mem (by
        rw [gridTime_def, hn_eq, hNT1]; exact ⟨by nlinarith, le_rfl⟩),
      hx0, show (gridTime T NT n.1 - ((NT - 1 : ℕ) : ℝ) * gridDt T NT) / gridDt T NT = 1 by
        rw [gridTime_def, hn_eq, ← hNT1]; field_simp [hdt.ne']; ring, hi_cast]
    simp only [zero_mul, sub_zero, one_mul, sub_self, add_zero, zero_add]
    exact congrArg (u · i) (Fin.ext (by dsimp; omega))

private lemma abs_affine_comb_le {r a b B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : |a| ≤ B) (hb : |b| ≤ B) : |r * a + (1 - r) * b| ≤ B := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr1
  calc |r * a + (1 - r) * b| ≤ |r * a| + |(1 - r) * b| := abs_add_le _ _
    _ = r * |a| + (1 - r) * |b| := by rw [abs_mul, abs_of_nonneg hr0, abs_mul, abs_of_nonneg h1r]
    _ ≤ r * B + (1 - r) * B := by gcongr
    _ = B := by ring

/-- Uniform `L^∞` bound for `q1Ext` from discrete `L^∞` bounds. -/
theorem abs_q1Ext_le (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {B : ℝ} (hu : ∀ n i, |u n i| ≤ B) (x t : ℝ) : |q1Ext P T N NT u x t| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg (u 0 0)).trans (hu 0 0)
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · rcases h with ⟨hP, hT, hN, hNT⟩
    have hdx := gridDx_pos hP hN; have hdt := gridDt_pos hT hNT
    obtain ⟨n, hn, ht_mem, _⟩ := exists_cell_time_of_mem_Icc hT hNT
      ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩
    set k := ⌊x / gridDx P N⌋
    have hx_mem : x ∈ Icc ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N) :=
      ⟨(le_div_iff₀ hdx).1 (Int.floor_le _), (div_le_iff₀ hdx).1 (Int.lt_floor_add_one _).le⟩
    rw [q1Ext_clamp_time hT.le, q1Ext_cell_eq hP hT hN hNT u hn hx_mem ht_mem]
    exact abs_affine_comb_le (div_nonneg (sub_nonneg.2 ht_mem.1) hdt.le)
      ((div_le_one hdt).2 (by linarith [ht_mem.2]))
      (abs_affine_comb_le (div_nonneg (sub_nonneg.2 hx_mem.1) hdx.le)
        ((div_le_one hdx).2 (by linarith [hx_mem.2])) (hu _ _) (hu _ _))
      (abs_affine_comb_le (div_nonneg (sub_nonneg.2 hx_mem.1) hdx.le)
        ((div_le_one hdx).2 (by linarith [hx_mem.2])) (hu _ _) (hu _ _))
  · rw [q1Ext_def, dite_eq_right h, abs_zero]; exact hB

private lemma continuousOn_biUnion_finset_of_isClosed {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (s : Finset ι) (A : ι → Set α)
    (hclosed : ∀ i ∈ s, IsClosed (A i)) (hf : ∀ i ∈ s, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_empty]
  | insert a s _ ih =>
    rw [show (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i by ext x; simp [Finset.mem_insert]]
    exact (hf a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (hclosed a (Finset.mem_insert_self a s))
      (s.finite_toSet.isClosed_biUnion fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))

/-- Global continuity of `(x, t) ↦ q1Ext P T N NT u x t` on `ℝ × ℝ`. -/
theorem continuous_q1Ext (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    Continuous (Function.uncurry (q1Ext P T N NT u)) := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · rcases h with ⟨hP, hT, hN, hNT⟩; have hdx := gridDx_pos hP hN
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
    set k₀ : ℤ := ⌊x₀ / gridDx P N⌋
    set S : Finset (ℤ × ℕ) := Finset.Icc (k₀ - 1) k₀ ×ˢ Finset.range NT
    let A : ℤ × ℕ → Set (ℝ × ℝ) := fun q ↦
      Icc ((q.1 : ℝ) * gridDx P N) (((q.1 : ℝ) + 1) * gridDx P N) ×ˢ
        Icc ((q.2 : ℝ) * gridDt T NT) (((q.2 : ℝ) + 1) * gridDt T NT)
    have hcont_cell : ∀ q ∈ S, ContinuousOn (Function.uncurry (q1Ext P T N NT u)) (A q) := by
      intro q hq; have hqn : q.2 < NT := Finset.mem_range.1 (Finset.mem_product.1 hq).2
      let F : ℝ × ℝ → ℝ := fun p ↦
        ((p.2 - (q.2 : ℝ) * gridDt T NT) / gridDt T NT) *
            (((p.1 - (q.1 : ℝ) * gridDx P N) / gridDx P N) *
                u ⟨q.2 + 1, Nat.succ_lt_succ hqn⟩ ((q.1 + 1 : ℤ) : ZMod (2 * N)) +
              (1 - (p.1 - (q.1 : ℝ) * gridDx P N) / gridDx P N) *
                u ⟨q.2 + 1, Nat.succ_lt_succ hqn⟩ (q.1 : ZMod (2 * N))) +
          (1 - (p.2 - (q.2 : ℝ) * gridDt T NT) / gridDt T NT) *
            (((p.1 - (q.1 : ℝ) * gridDx P N) / gridDx P N) *
                u ⟨q.2, Nat.lt_succ_of_lt hqn⟩ ((q.1 + 1 : ℤ) : ZMod (2 * N)) +
              (1 - (p.1 - (q.1 : ℝ) * gridDx P N) / gridDx P N) *
                u ⟨q.2, Nat.lt_succ_of_lt hqn⟩ (q.1 : ZMod (2 * N)))
      exact ContinuousOn.congr (by fun_prop : ContinuousOn F (A q)) fun ⟨x, t⟩ ⟨hx, ht⟩ ↦
        q1Ext_cell_eq hP hT hN hNT u hqn hx ht
    have hsub : Icc (((k₀ - 1 : ℤ) : ℝ) * gridDx P N) (((k₀ : ℝ) + 1) * gridDx P N) ×ˢ
        Icc 0 T ⊆ ⋃ q ∈ S, A q := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩; obtain ⟨n, hn, ht_mem, _⟩ := exists_cell_time_of_mem_Icc hT hNT ht
      refine mem_iUnion₂.2 ⟨if x ≤ (k₀ : ℝ) * gridDx P N then (k₀ - 1, n) else (k₀, n), ?_, ?_⟩
      · split_ifs <;> exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 (by constructor <;> omega),
          Finset.mem_range.2 hn⟩
      · split_ifs with hle
        · exact ⟨⟨hx.1, by push_cast; linarith⟩, ht_mem⟩
        · exact ⟨⟨(not_le.1 hle).le, hx.2⟩, ht_mem⟩
    let clamp : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, min (max p.2 0) T)
    have hcomp_cont : ContinuousOn (Function.uncurry (q1Ext P T N NT u) ∘ clamp)
        (Ioo (((k₀ - 1 : ℤ) : ℝ) * gridDx P N) (((k₀ : ℝ) + 1) * gridDx P N) ×ˢ univ) :=
      ((continuousOn_biUnion_finset_of_isClosed S A
        (fun _ _ ↦ isClosed_Icc.prod isClosed_Icc) hcont_cell).mono hsub).comp
        (continuous_fst.prodMk
          ((continuous_snd.max continuous_const).min continuous_const)).continuousOn
        fun ⟨_, _⟩ ⟨hx, _⟩ ↦ ⟨Ioo_subset_Icc_self hx, le_min (le_max_right _ _) hT.le,
          min_le_right _ _⟩
    rw [show Function.uncurry (q1Ext P T N NT u) = Function.uncurry (q1Ext P T N NT u) ∘ clamp from
      funext fun ⟨x, t⟩ ↦ q1Ext_clamp_time hT.le N NT u x t]
    have hx₀_lo : (((k₀ - 1 : ℤ) : ℝ) * gridDx P N) < x₀ := by
      have h1 : (k₀ : ℝ) * gridDx P N ≤ x₀ := (le_div_iff₀ hdx).1 (Int.floor_le _)
      push_cast; linarith
    exact hcomp_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hx₀_lo, (div_lt_iff₀ hdx).1 (Int.lt_floor_add_one _)⟩, mem_univ _⟩)
  · rw [show Function.uncurry (q1Ext P T N NT u) = 0 by ext ⟨x, t⟩; simp [q1Ext_def, h]]
    exact continuous_zero

/-! ### Measurability, Integrability, Differentiation, FTC, and Integration by Parts -/

private lemma rt_mem_Icc {T : ℝ} (hT : 0 < T) {NT : ℕ} (hNT : 0 < NT)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    0 ≤ (s - ((min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋) : ℕ) : ℝ) * gridDt T NT) /
        gridDt T NT ∧
      (s - ((min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋) : ℕ) : ℝ) * gridDt T NT) /
        gridDt T NT ≤ 1 := by
  have hdt := gridDt_pos hT hNT; have hNTne : (NT : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
  rcases eq_or_lt_of_le hs.2 with heq | hlt
  · rw [heq]
    have hfl : ⌊T / gridDt T NT⌋ = (NT : ℤ) := by
      rw [gridDt_def, show T / (T / (NT : ℝ)) = ((NT : ℤ) : ℝ) by
        push_cast; field_simp [hT.ne', hNTne], Int.floor_intCast]
    have hm : min (NT - 1) (Int.toNat ⌊T / gridDt T NT⌋) = NT - 1 := by
      rw [hfl, Int.toNat_natCast]; exact min_eq_left (Nat.sub_le NT 1)
    have hNT1 : ((NT - 1 : ℕ) : ℝ) + 1 = (NT : ℝ) := by exact_mod_cast Nat.sub_add_cancel hNT
    have hrt1 : (T - ((NT - 1 : ℕ) : ℝ) * gridDt T NT) / gridDt T NT = 1 := by
      rw [gridDt_def, show ((NT - 1 : ℕ) : ℝ) = (NT : ℝ) - 1 by linarith]
      field_simp [hT.ne', hNTne]; ring
    rw [hm, hrt1]; exact ⟨zero_le_one, le_rfl⟩
  · have hfl_nn : 0 ≤ ⌊s / gridDt T NT⌋ := Int.floor_nonneg.2 (div_nonneg hs.1 hdt.le)
    have hfl_lt : ⌊s / gridDt T NT⌋ < (NT : ℤ) := Int.floor_lt.2 <| by
      simpa using (div_lt_iff₀ hdt).2 (by rw [gridDt_mul_nat T hNT]; exact hlt)
    rw [show ((min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋) : ℕ) : ℝ) = (⌊s / gridDt T NT⌋ : ℝ) by
      rw [min_eq_right (by omega)]; exact_mod_cast Int.toNat_of_nonneg hfl_nn]
    exact ⟨div_nonneg (sub_nonneg.2 ((le_div_iff₀ hdt).1 (Int.floor_le (s / gridDt T NT)))) hdt.le,
      (div_le_one hdt).2 <| by
        linarith [(div_lt_iff₀ hdt).1 (Int.lt_floor_add_one (s / gridDt T NT))]⟩

private lemma measurable_timeIdx (T : ℝ) (NT : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋)) :=
  (measurable_from_top (f := fun z : ℤ ↦ min (NT - 1) (Int.toNat z))).comp
    ((((measurable_snd.max measurable_const).min measurable_const).div_const _).floor)

private lemma measurable_spaceFloor (P : ℝ) (N : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ ⌊p.1 / gridDx P N⌋) := (measurable_fst.div_const _).floor

private lemma measurable_piecewise_time {T : ℝ} {NT : ℕ} (hNT : 0 < NT)
    (f : Fin NT → ℝ × ℝ → ℝ) (hf : ∀ m, Measurable (f m)) :
    Measurable (fun p : ℝ × ℝ ↦
      f ⟨min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋),
        Nat.lt_of_le_pred hNT (Nat.min_le_left _ _)⟩ p) := by
  have heq : (fun p : ℝ × ℝ ↦ f ⟨min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋),
      Nat.lt_of_le_pred hNT (Nat.min_le_left _ _)⟩ p) = fun p ↦
      ∑ m : Fin NT, if min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋) = m.1 then
        f m p else 0 := by
    ext ⟨x, t⟩; let idx := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
    let m₀ : Fin NT := ⟨idx, Nat.lt_of_le_pred hNT (Nat.min_le_left _ _)⟩
    rw [Fintype.sum_eq_single m₀ fun m hm ↦ ite_eq_right_iff.mpr fun h1 ↦
      (hm (Fin.ext h1.symm)).elim, ite_eq_left_iff.mpr fun h1 ↦ (h1 rfl).elim]
  rw [heq]; exact Finset.measurable_sum Finset.univ fun m _ ↦
    Measurable.ite ((measurable_timeIdx T NT) (measurableSet_singleton m.1)) (hf m) measurable_const

/-- Measurability of `(x, t) ↦ q1ExtDx P T N NT u x t` on `ℝ × ℝ`. -/
theorem measurable_q1ExtDx (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    Measurable (Function.uncurry (q1ExtDx P T N NT u)) := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · let f : Fin NT → ℝ × ℝ → ℝ := fun m q ↦
      ((min (max q.2 0) T - (m.1 : ℝ) * gridDt T NT) / gridDt T NT) *
          discreteGrad P N (u m.succ) (⌊q.1 / gridDx P N⌋ : ZMod (2 * N)) +
        (1 - (min (max q.2 0) T - (m.1 : ℝ) * gridDt T NT) / gridDt T NT) *
          discreteGrad P N (u m.castSucc) (⌊q.1 / gridDx P N⌋ : ZMod (2 * N))
    rw [show Function.uncurry (q1ExtDx P T N NT u) = fun p : ℝ × ℝ ↦
      f ⟨min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋),
        Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)⟩ p from by
      ext ⟨x, t⟩; simp [q1ExtDx_def, h, f]]
    refine measurable_piecewise_time h.2.2.2 f fun m ↦ ?_
    have hrt : Measurable (fun q : ℝ × ℝ ↦
        (min (max q.2 0) T - (m.1 : ℝ) * gridDt T NT) / gridDt T NT) :=
      (((measurable_snd.max measurable_const).min
        measurable_const).sub measurable_const).div_const _
    exact (hrt.mul ((measurable_from_top (f := fun k : ℤ ↦
      discreteGrad P N (u m.succ) (k : ZMod (2 * N)))).comp (measurable_spaceFloor P N))).add
      ((measurable_const.sub hrt).mul ((measurable_from_top (f := fun k : ℤ ↦
        discreteGrad P N (u m.castSucc) (k : ZMod (2 * N)))).comp (measurable_spaceFloor P N)))
  · rw [show Function.uncurry (q1ExtDx P T N NT u) = 0 by ext ⟨x, t⟩; simp [q1ExtDx_def, h]]
    exact measurable_const

/-- Measurability of `(x, t) ↦ q1ExtDt P T N NT u x t` on `ℝ × ℝ`. -/
theorem measurable_q1ExtDt (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    Measurable (Function.uncurry (q1ExtDt P T N NT u)) := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · let f : Fin NT → ℝ × ℝ → ℝ := fun m q ↦
      (q.1 / gridDx P N - (⌊q.1 / gridDx P N⌋ : ℝ)) *
          discreteTimeSlope T N NT u m.1 ((⌊q.1 / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)) +
        (1 - (q.1 / gridDx P N - (⌊q.1 / gridDx P N⌋ : ℝ))) *
          discreteTimeSlope T N NT u m.1 (⌊q.1 / gridDx P N⌋ : ZMod (2 * N))
    rw [show Function.uncurry (q1ExtDt P T N NT u) = fun p : ℝ × ℝ ↦
      f ⟨min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋),
        Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)⟩ p from by
      ext ⟨x, t⟩; simp [q1ExtDt_def, h, f]]
    refine measurable_piecewise_time h.2.2.2 f fun m ↦ ?_
    have hrx : Measurable (fun q : ℝ × ℝ ↦ q.1 / gridDx P N - (⌊q.1 / gridDx P N⌋ : ℝ)) :=
      (measurable_fst.div_const _).sub
        ((measurable_from_top (f := fun k : ℤ ↦ (k : ℝ))).comp (measurable_spaceFloor P N))
    exact (hrx.mul ((measurable_from_top (f := fun k : ℤ ↦
      discreteTimeSlope T N NT u m.1 ((k + 1 : ℤ) : ZMod (2 * N)))).comp
        (measurable_spaceFloor P N))).add
      ((measurable_const.sub hrx).mul ((measurable_from_top (f := fun k : ℤ ↦
        discreteTimeSlope T N NT u m.1 (k : ZMod (2 * N)))).comp (measurable_spaceFloor P N)))
  · rw [show Function.uncurry (q1ExtDt P T N NT u) = 0 by ext ⟨x, t⟩; simp [q1ExtDt_def, h]]
    exact measurable_const

theorem aestronglyMeasurable_q1ExtDx (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    AEStronglyMeasurable (Function.uncurry (q1ExtDx P T N NT u)) volume :=
  (measurable_q1ExtDx P T N NT u).aestronglyMeasurable

theorem aestronglyMeasurable_q1ExtDt (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    AEStronglyMeasurable (Function.uncurry (q1ExtDt P T N NT u)) volume :=
  (measurable_q1ExtDt P T N NT u).aestronglyMeasurable

theorem abs_q1ExtDx_le (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hdu : ∀ n i, |discreteGrad P N (u n) i| ≤ B) (x t : ℝ) :
    |q1ExtDx P T N NT u x t| ≤ B := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · rw [q1ExtDx_def, dite_eq_left h]
    obtain ⟨hrt0, hrt1⟩ := rt_mem_Icc h.2.1 h.2.2.2
      ⟨le_min (le_max_right _ _) h.2.1.le, min_le_right _ _⟩
    exact abs_affine_comb_le hrt0 hrt1 (hdu _ _) (hdu _ _)
  · rw [q1ExtDx_def, dite_eq_right h, abs_zero]; exact hB

theorem abs_q1ExtDt_le (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hdtu : ∀ n : Fin NT, ∀ i, |discreteTimeSlope T N NT u n.1 i| ≤ B)
    (x t : ℝ) : |q1ExtDt P T N NT u x t| ≤ B := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · rw [q1ExtDt_def, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    exact abs_affine_comb_le (sub_nonneg.2 (Int.floor_le _))
      (by linarith [Int.lt_floor_add_one (x / gridDx P N)])
      (hdtu ⟨_, Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)⟩ _)
      (hdtu ⟨_, Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)⟩ _)
  · rw [q1ExtDt_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, abs_zero]; exact hB

private lemma exists_abs_bound_fin {α : Type*} [Finite α] (a₀ : α) (f : α → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : α, |f a| ≤ B := by
  have := Fintype.ofFinite α
  let B : ℝ := Finset.univ.sup' ⟨a₀, Finset.mem_univ a₀⟩ (fun a ↦ |f a|)
  exact ⟨B, (abs_nonneg _).trans (Finset.le_sup' (fun a ↦ |f a|) (Finset.mem_univ a₀)),
    fun a ↦ Finset.le_sup' (fun a ↦ |f a|) (Finset.mem_univ a)⟩

private lemma exists_bound_q1Ext (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t : ℝ, |q1Ext P T N NT u x t| ≤ B := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have : NeZero (2 * N) := ⟨by omega⟩
    obtain ⟨B, hB, hbd⟩ := exists_abs_bound_fin ((0, 0) : Fin (NT + 1) × ZMod (2 * N))
      fun p ↦ u p.1 p.2
    exact ⟨B, hB, abs_q1Ext_le P T N NT u fun n i ↦ hbd (n, i)⟩
  · exact ⟨0, le_rfl, fun x t ↦ by rw [q1Ext_def, dite_eq_right h, abs_zero]⟩

private lemma exists_bound_q1ExtDx (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t : ℝ, |q1ExtDx P T N NT u x t| ≤ B := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have : NeZero (2 * N) := ⟨by omega⟩
    obtain ⟨B, hB, hbd⟩ := exists_abs_bound_fin ((0, 0) : Fin (NT + 1) × ZMod (2 * N))
      fun p ↦ discreteGrad P N (u p.1) p.2
    exact ⟨B, hB, abs_q1ExtDx_le P T N NT u hB fun n i ↦ hbd (n, i)⟩
  · exact ⟨0, le_rfl, fun x t ↦ by rw [q1ExtDx_def, dite_eq_right h, abs_zero]⟩

private lemma exists_bound_q1ExtDt (P T : ℝ) (N NT : ℕ) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t : ℝ, |q1ExtDt P T N NT u x t| ≤ B := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have : NeZero (2 * N) := ⟨by omega⟩
    obtain ⟨B, hB, hbd⟩ := exists_abs_bound_fin ((⟨0, h.2.2.2⟩, 0) : Fin NT × ZMod (2 * N))
      fun p ↦ discreteTimeSlope T N NT u p.1.1 p.2
    exact ⟨B, hB, abs_q1ExtDt_le P T N NT u hB fun n i ↦ hbd (n, i)⟩
  · exact ⟨0, le_rfl, fun x t ↦ by
      rw [q1ExtDt_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, abs_zero]⟩

private lemma integrableOn_of_measurable_bounded_prod {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bd : ∀ p : ℝ × ℝ, |f p| ≤ B)
    {s t : Set ℝ} (hs : volume s ≠ ⊤) (ht : volume t ≠ ⊤) :
    IntegrableOn f (s ×ˢ t) volume := by
  have : IsFiniteMeasure (volume.restrict (s ×ˢ t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top hs.lt_top ht.lt_top⟩
  exact (integrable_const B).mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hf_bd p)

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bd : ∀ x, |f x| ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have : IsFiniteMeasure (volume.restrict (uIcc a b)) := ⟨by simp [uIcc]⟩
  have hInt : IntegrableOn f (uIcc a b) volume :=
    (integrable_const B : Integrable (fun _ : ℝ ↦ B) (volume.restrict (uIcc a b))).mono'
      hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)
  exact hInt.intervalIntegrable

theorem integrableOn_q1Ext_prod (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {s t : Set ℝ} (hs : volume s ≠ ⊤) (ht : volume t ≠ ⊤) :
    IntegrableOn (Function.uncurry (q1Ext P T N NT u)) (s ×ˢ t) volume :=
  let ⟨_, _, hbd⟩ := exists_bound_q1Ext P T N NT u
  integrableOn_of_measurable_bounded_prod (continuous_q1Ext P T N NT u).measurable
    (fun ⟨x, t⟩ ↦ hbd x t) hs ht

theorem integrableOn_q1ExtDx_prod (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {s t : Set ℝ} (hs : volume s ≠ ⊤) (ht : volume t ≠ ⊤) :
    IntegrableOn (Function.uncurry (q1ExtDx P T N NT u)) (s ×ˢ t) volume :=
  let ⟨_, _, hbd⟩ := exists_bound_q1ExtDx P T N NT u
  integrableOn_of_measurable_bounded_prod (measurable_q1ExtDx P T N NT u)
    (fun ⟨x, t⟩ ↦ hbd x t) hs ht

theorem integrableOn_q1ExtDt_prod (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {s t : Set ℝ} (hs : volume s ≠ ⊤) (ht : volume t ≠ ⊤) :
    IntegrableOn (Function.uncurry (q1ExtDt P T N NT u)) (s ×ˢ t) volume :=
  let ⟨_, _, hbd⟩ := exists_bound_q1ExtDt P T N NT u
  integrableOn_of_measurable_bounded_prod (measurable_q1ExtDt P T N NT u)
    (fun ⟨x, t⟩ ↦ hbd x t) hs ht

theorem intervalIntegrable_q1ExtDx_x (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t a b : ℝ) :
    IntervalIntegrable (fun x ↦ q1ExtDx P T N NT u x t) volume a b :=
  let ⟨_, _, hbd⟩ := exists_bound_q1ExtDx P T N NT u
  intervalIntegrable_of_measurable_bounded
    ((measurable_q1ExtDx P T N NT u).comp (measurable_id.prodMk measurable_const))
    (fun x ↦ hbd x t) a b

theorem intervalIntegrable_q1ExtDt_x (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t a b : ℝ) :
    IntervalIntegrable (fun x ↦ q1ExtDt P T N NT u x t) volume a b :=
  let ⟨_, _, hbd⟩ := exists_bound_q1ExtDt P T N NT u
  intervalIntegrable_of_measurable_bounded
    ((measurable_q1ExtDt P T N NT u).comp (measurable_id.prodMk measurable_const))
    (fun x ↦ hbd x t) a b

theorem intervalIntegrable_q1ExtDt_t (P T : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (x t₁ t₂ : ℝ) :
    IntervalIntegrable (fun t ↦ q1ExtDt P T N NT u x t) volume t₁ t₂ :=
  let ⟨_, _, hbd⟩ := exists_bound_q1ExtDt P T N NT u
  intervalIntegrable_of_measurable_bounded
    ((measurable_q1ExtDt P T N NT u).comp (measurable_const.prodMk measurable_id)) (hbd x) t₁ t₂

/-- Spatial derivative `HasDerivAt` for `x ↦ q1Ext P T N NT u x t` off the spatial grid points. -/
theorem hasDerivAt_q1Ext_x {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∉ range (fun k : ℤ ↦ (k : ℝ) * gridDx P N)) :
    HasDerivAt (fun y ↦ q1Ext P T N NT u y t) (q1ExtDx P T N NT u x t) x := by
  have hdx := gridDx_pos hP hN
  obtain ⟨n, hn, ht_mem, _⟩ := exists_cell_time_of_mem_Icc hT hNT ht
  set k : ℤ := ⌊x / gridDx P N⌋
  have hx_ioo : x ∈ Ioo ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N) :=
    ⟨lt_of_le_of_ne ((le_div_iff₀ hdx).1 (Int.floor_le _)) (fun heq ↦ hx ⟨k, heq⟩),
      (div_lt_iff₀ hdx).1 (Int.lt_floor_add_one _)⟩
  set rt := (t - (n : ℝ) * gridDt T NT) / gridDt T NT
  set u_l0 := u ⟨n, Nat.lt_succ_of_lt hn⟩ (k : ZMod (2 * N))
  set u_r0 := u ⟨n, Nat.lt_succ_of_lt hn⟩ ((k + 1 : ℤ) : ZMod (2 * N))
  set u_l1 := u ⟨n + 1, Nat.succ_lt_succ hn⟩ (k : ZMod (2 * N))
  set u_r1 := u ⟨n + 1, Nat.succ_lt_succ hn⟩ ((k + 1 : ℤ) : ZMod (2 * N))
  have hev : (fun y ↦ q1Ext P T N NT u y t) =ᶠ[𝓝 x] fun y ↦
      rt * (((y - (k : ℝ) * gridDx P N) / gridDx P N) * u_r1 +
          (1 - (y - (k : ℝ) * gridDx P N) / gridDx P N) * u_l1) +
        (1 - rt) * (((y - (k : ℝ) * gridDx P N) / gridDx P N) * u_r0 +
          (1 - (y - (k : ℝ) * gridDx P N) / gridDx P N) * u_l0) := by
    filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with y hy
    exact q1Ext_cell_eq hP hT hN hNT u hn (Ioo_subset_Icc_self hy) ht_mem
  have hrx : HasDerivAt (fun y ↦ (y - (k : ℝ) * gridDx P N) / gridDx P N) (1 / gridDx P N) x :=
    ((hasDerivAt_id x).sub_const _).div_const _
  have h1rx : HasDerivAt (fun y ↦ 1 - (y - (k : ℝ) * gridDx P N) / gridDx P N)
      (-(1 / gridDx P N)) x := by
    simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub hrx
  have hdx_eq : rt * ((1 / gridDx P N) * u_r1 + (-(1 / gridDx P N)) * u_l1) +
        (1 - rt) * ((1 / gridDx P N) * u_r0 + (-(1 / gridDx P N)) * u_l0) =
      q1ExtDx P T N NT u x t := by
    rw [q1ExtDx_cell_eq hP hT hN hNT u hn (Ioo_subset_Ico_self hx_ioo) ht_mem]
    simp only [discreteGrad_def, u_r1, u_l1, u_r0, u_l0, Int.cast_add, Int.cast_one]; ring
  rw [← hdx_eq]
  exact ((((hrx.mul_const u_r1).add (h1rx.mul_const u_l1)).const_mul rt).add
    (((hrx.mul_const u_r0).add (h1rx.mul_const u_l0)).const_mul (1 - rt))).congr_of_eventuallyEq hev

/-- Temporal derivative `HasDerivAt` for `t ↦ q1Ext P T N NT u x t` off the time grid points. -/
theorem hasDerivAt_q1Ext_t {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (ht_not : t ∉ range (fun n : ℕ ↦ (n : ℝ) * gridDt T NT)) :
    HasDerivAt (fun s ↦ q1Ext P T N NT u x s) (q1ExtDt P T N NT u x t) t := by
  have hdx := gridDx_pos hP hN
  obtain ⟨n, hn, ht_mem, _⟩ := exists_cell_time_of_mem_Icc hT hNT (Ioo_subset_Icc_self ht)
  have ht_ioo : t ∈ Ioo ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT) :=
    ⟨lt_of_le_of_ne ht_mem.1 (fun heq ↦ ht_not ⟨n, heq⟩),
      lt_of_le_of_ne ht_mem.2 (fun heq ↦ ht_not ⟨n + 1, by simpa [Nat.cast_add] using heq.symm⟩)⟩
  set k : ℤ := ⌊x / gridDx P N⌋
  have hx_mem : x ∈ Icc ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N) :=
    ⟨(le_div_iff₀ hdx).1 (Int.floor_le _), (div_le_iff₀ hdx).1 (Int.lt_floor_add_one _).le⟩
  set rx := (x - (k : ℝ) * gridDx P N) / gridDx P N
  set A1 := rx * u ⟨n + 1, Nat.succ_lt_succ hn⟩ ((k + 1 : ℤ) : ZMod (2 * N)) +
    (1 - rx) * u ⟨n + 1, Nat.succ_lt_succ hn⟩ (k : ZMod (2 * N))
  set A0 := rx * u ⟨n, Nat.lt_succ_of_lt hn⟩ ((k + 1 : ℤ) : ZMod (2 * N)) +
    (1 - rx) * u ⟨n, Nat.lt_succ_of_lt hn⟩ (k : ZMod (2 * N))
  have hev : (fun s ↦ q1Ext P T N NT u x s) =ᶠ[𝓝 t] fun s ↦
      ((s - (n : ℝ) * gridDt T NT) / gridDt T NT) * A1 +
        (1 - (s - (n : ℝ) * gridDt T NT) / gridDt T NT) * A0 := by
    filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
    exact q1Ext_cell_eq hP hT hN hNT u hn hx_mem (Ioo_subset_Icc_self hs)
  have hrt : HasDerivAt (fun s ↦ (s - (n : ℝ) * gridDt T NT) / gridDt T NT) (1 / gridDt T NT) t :=
    ((hasDerivAt_id t).sub_const _).div_const _
  have h1rt : HasDerivAt (fun s ↦ 1 - (s - (n : ℝ) * gridDt T NT) / gridDt T NT)
      (-(1 / gridDt T NT)) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub hrt
  have hdt_eq : (1 / gridDt T NT) * A1 + (-(1 / gridDt T NT)) * A0 = q1ExtDt P T N NT u x t := by
    rw [q1ExtDt_cell_eq hP hT hN hNT u hn hx_mem (Ioo_subset_Ico_self ht_ioo),
      discreteTimeSlope_of_lt u hn, discreteTimeSlope_of_lt u hn]; dsimp only [A1, A0, rx]; ring
  rw [← hdt_eq]; exact ((hrt.mul_const A1).add (h1rt.mul_const A0)).congr_of_eventuallyEq hev

/-- Spatial fundamental theorem of calculus for `q1Ext` and `q1ExtDx`. -/
theorem q1Ext_sub_eq_integral_q1ExtDx {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a b : ℝ) :
    q1Ext P T N NT u b t - q1Ext P T N NT u a t = ∫ x in a..b, q1ExtDx P T N NT u x t :=
  (MeasureTheory.integral_eq_of_hasDerivAt_off_countable
    (fun x ↦ q1Ext P T N NT u x t) (fun x ↦ q1ExtDx P T N NT u x t)
    (Set.countable_range fun k : ℤ ↦ (k : ℝ) * gridDx P N)
    ((continuous_q1Ext P T N NT u).comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ hx ↦ hasDerivAt_q1Ext_x hP hT hN hNT u ht hx.2)
    (intervalIntegrable_q1ExtDx_x P T N NT u t a b)).symm

/-- Temporal fundamental theorem of calculus for `q1Ext` and `q1ExtDt`. -/
theorem q1Ext_sub_eq_integral_q1ExtDt {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (x : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    q1Ext P T N NT u x t₂ - q1Ext P T N NT u x t₁ = ∫ s in t₁..t₂, q1ExtDt P T N NT u x s :=
  (MeasureTheory.integral_eq_of_hasDerivAt_off_countable
    (fun s ↦ q1Ext P T N NT u x s) (fun s ↦ q1ExtDt P T N NT u x s)
    (Set.countable_range fun n : ℕ ↦ (n : ℝ) * gridDt T NT)
    ((continuous_q1Ext P T N NT u).comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ hs ↦ hasDerivAt_q1Ext_t hP hT hN hNT u x
      ⟨(le_min ht₁.1 ht₂.1).trans_lt hs.1.1, hs.1.2.trans_le (max_le ht₁.2 ht₂.2)⟩ hs.2)
    (intervalIntegrable_q1ExtDt_t P T N NT u x t₁ t₂)).symm

private lemma intervalIntegral_ibp_of_countable {q dq φ : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hs : s.Countable) (hq : Continuous q) (hφ : ContDiff ℝ 1 φ)
    (hint1 : IntervalIntegrable (fun z ↦ dq z * φ z) volume a b)
    (hderiv : ∀ z ∈ uIoo a b \ s, HasDerivAt q (dq z) z) :
    ∫ z in a..b, q z * deriv φ z = (q b * φ b - q a * φ a) - ∫ z in a..b, dq z * φ z := by
  have hint2 : IntervalIntegrable (fun z ↦ q z * deriv φ z) volume a b :=
    (hq.mul (hφ.continuous_deriv le_rfl)).intervalIntegrable a b
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun z ↦ q z * φ z)
    (fun z ↦ dq z * φ z + q z * deriv φ z) hs (hq.mul hφ.continuous).continuousOn
    (fun z hz ↦ (hderiv z hz).mul ((hφ.differentiable one_ne_zero z).hasDerivAt)) (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc; linarith

/-- Spatial interval integration by parts for `q1Ext` against `C¹` test functions. -/
theorem intervalIntegral_q1Ext_mul_deriv_x {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : t ∈ Icc 0 T) (a b : ℝ) :
    ∫ x in a..b, q1Ext P T N NT u x t * deriv (fun y ↦ φ (y, t)) x =
      (q1Ext P T N NT u b t * φ (b, t) - q1Ext P T N NT u a t * φ (a, t)) -
        ∫ x in a..b, q1ExtDx P T N NT u x t * φ (x, t) :=
  have hφ_x : ContDiff ℝ 1 (fun x ↦ φ (x, t)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  intervalIntegral_ibp_of_countable (Set.countable_range fun k : ℤ ↦ (k : ℝ) * gridDx P N)
    ((continuous_q1Ext P T N NT u).comp (continuous_id.prodMk (continuous_const (y := t)))) hφ_x
    ((intervalIntegrable_q1ExtDx_x P T N NT u t a b).mul_continuousOn hφ_x.continuous.continuousOn)
    fun _ hx ↦ hasDerivAt_q1Ext_x hP hT hN hNT u ht hx.2

/-- Temporal interval integration by parts for `q1Ext` against `C¹` test functions. -/
theorem intervalIntegral_q1Ext_mul_deriv_t {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x : ℝ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ∫ s in t₁..t₂, q1Ext P T N NT u x s * deriv (fun τ ↦ φ (x, τ)) s =
      (q1Ext P T N NT u x t₂ * φ (x, t₂) - q1Ext P T N NT u x t₁ * φ (x, t₁)) -
        ∫ s in t₁..t₂, q1ExtDt P T N NT u x s * φ (x, s) :=
  have hφ_t : ContDiff ℝ 1 (fun s ↦ φ (x, s)) := hφ.comp (contDiff_const.prodMk contDiff_id)
  intervalIntegral_ibp_of_countable (Set.countable_range fun n : ℕ ↦ (n : ℝ) * gridDt T NT)
    ((continuous_q1Ext P T N NT u).comp ((continuous_const (y := x)).prodMk continuous_id)) hφ_t
    ((intervalIntegrable_q1ExtDt_t P T N NT u x t₁ t₂).mul_continuousOn
      hφ_t.continuous.continuousOn)
    fun _ hs ↦ hasDerivAt_q1Ext_t hP hT hN hNT u x
      ⟨(le_min ht₁.1 ht₂.1).trans_lt hs.1.1, hs.1.2.trans_le (max_le ht₁.2 ht₂.2)⟩ hs.2

private lemma continuous_deriv_fst {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
    funext fun p ↦ (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_snd {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
    funext fun p ↦ (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integrableOn_prod_bounded_mul_cont (P T : ℝ)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bd : ∀ x t, |f (x, t)| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f p * φ p) (Ico (-P) P ×ˢ Ioo 0 T) volume := by
  have hB : 0 ≤ B := (abs_nonneg (f (0, 0))).trans (hf_bd 0 0)
  obtain ⟨Bφ, hBφ⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-P) P ×ˢ Icc (0 : ℝ) T)).exists_bound_of_continuousOn hφ.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)) := by
    rw [Measure.volume_eq_prod]
    exact ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
              exact ENNReal.mul_lt_top (by simp) (by simp)⟩
  refine (integrable_const (B * max Bφ 0)).mono' (hf_meas.mul hφ.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hf_bd p.1 p.2)
    ((hBφ p (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self hp)).trans (le_max_left _ _))
    (abs_nonneg _) hB

/-- Space-time integration by parts in `x` on `Ico (-P) P ×ˢ Ioo 0 T` for `2 * P`-periodic
`C¹` test functions `φ`. -/
theorem integral_q1Ext_mul_deriv_x {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_per : ∀ x t, φ (x + 2 * P, t) = φ (x, t)) :
    ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        q1Ext P T N NT u p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 =
      - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, q1ExtDx P T N NT u p.1 p.2 * φ p := by
  obtain ⟨_, _, hdx_bd⟩ := exists_bound_q1ExtDx P T N NT u
  have hint_lhs : IntegrableOn
      (fun p : ℝ × ℝ ↦ q1Ext P T N NT u p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1)
      (Ico (-P) P ×ˢ Ioo 0 T) volume :=
    (((continuous_q1Ext P T N NT u).mul
        (continuous_deriv_fst hφ)).locallyIntegrable.integrableOn_isCompact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
  have hint_rhs : IntegrableOn (fun p : ℝ × ℝ ↦ q1ExtDx P T N NT u p.1 p.2 * φ p)
      (Ico (-P) P ×ˢ Ioo 0 T) volume :=
    integrableOn_prod_bounded_mul_cont P T (measurable_q1ExtDx P T N NT u) hdx_bd hφ.continuous
  rw [Measure.volume_eq_prod] at hint_lhs hint_rhs
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
    ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
    setIntegral_prod (fun z : ℝ × ℝ ↦
      q1Ext P T N NT u z.swap.1 z.swap.2 * deriv (fun y ↦ φ (y, z.swap.2)) z.swap.1)
      hint_lhs.swap,
    setIntegral_prod (fun z : ℝ × ℝ ↦ q1ExtDx P T N NT u z.swap.1 z.swap.2 * φ z.swap)
      hint_rhs.swap, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hperP : q1Ext P T N NT u P t * φ (P, t) = q1Ext P T N NT u (-P) t * φ (-P, t) := by
    have hq := q1Ext_per (T := T) hP hN u (-P) t; have hφp := hφ_per (-P) t
    rw [show -P + 2 * P = P by ring] at hq hφp; rw [hq, hφp]
  have hibp := intervalIntegral_q1Ext_mul_deriv_x hP hT hN hNT u hφ
    (Ioo_subset_Icc_self ht) (-P) P
  rwa [hperP, sub_self, zero_sub, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ico_ae_eq_Ioc.symm,
    setIntegral_congr_set Ico_ae_eq_Ioc.symm] at hibp

/-- Space-time integration by parts in `t` on `Ico (-P) P ×ˢ Ioo 0 T` for `C¹` test
functions, including boundary terms at `t = 0` and `t = T`. -/
theorem integral_q1Ext_mul_deriv_t {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        q1Ext P T N NT u p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 =
      (∫ x in Ico (-P) P,
          (q1Ext P T N NT u x T * φ (x, T) - q1Ext P T N NT u x 0 * φ (x, 0))) -
        ∫ p in Ico (-P) P ×ˢ Ioo 0 T, q1ExtDt P T N NT u p.1 p.2 * φ p := by
  obtain ⟨_, _, hdt_bd⟩ := exists_bound_q1ExtDt P T N NT u
  have hint_lhs : IntegrableOn
      (fun p : ℝ × ℝ ↦ q1Ext P T N NT u p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2)
      (Ico (-P) P ×ˢ Ioo 0 T) volume :=
    (((continuous_q1Ext P T N NT u).mul
        (continuous_deriv_snd hφ)).locallyIntegrable.integrableOn_isCompact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
  have hint_rhs : IntegrableOn (fun p : ℝ × ℝ ↦ q1ExtDt P T N NT u p.1 p.2 * φ p)
      (Ico (-P) P ×ˢ Ioo 0 T) volume :=
    integrableOn_prod_bounded_mul_cont P T (measurable_q1ExtDt P T N NT u) hdt_bd hφ.continuous
  have hint_bd : IntegrableOn
      (fun x ↦ q1Ext P T N NT u x T * φ (x, T) - q1Ext P T N NT u x 0 * φ (x, 0))
      (Ico (-P) P) volume := by
    have hcont : Continuous
        (fun x ↦ q1Ext P T N NT u x T * φ (x, T) - q1Ext P T N NT u x 0 * φ (x, 0)) :=
      (((continuous_q1Ext P T N NT u).comp (continuous_id.prodMk (continuous_const (y := T)))).mul
        (hφ.continuous.comp (continuous_id.prodMk (continuous_const (y := T))))).sub
      (((continuous_q1Ext P T N NT u).comp
          (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).mul
        (hφ.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hint_rhs_x : IntegrableOn (fun x ↦ ∫ s in Ioo 0 T, q1ExtDt P T N NT u x s * φ (x, s))
      (Ico (-P) P) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_rhs
    exact hint_rhs.integral_prod_left
  rw [Measure.volume_eq_prod] at hint_lhs hint_rhs
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_lhs, setIntegral_prod _ hint_rhs,
    ← integral_sub hint_bd hint_rhs_x]
  refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
  have hibp :=
    intervalIntegral_q1Ext_mul_deriv_t hP hT hN hNT u hφ x ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
  rwa [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm] at hibp

/-- Space-time integration by parts in `t` when `φ` vanishes at `t = 0` and `t = T` on
`Ico (-P) P`. -/
theorem integral_q1Ext_mul_deriv_t_of_vanish {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_bd : ∀ x ∈ Ico (-P) P, φ (x, 0) = 0 ∧ φ (x, T) = 0) :
    ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        q1Ext P T N NT u p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 =
      - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, q1ExtDt P T N NT u p.1 p.2 * φ p := by
  rw [integral_q1Ext_mul_deriv_t hP hT hN hNT u hφ]
  have hzero : ∫ x in Ico (-P) P,
      (q1Ext P T N NT u x T * φ (x, T) - q1Ext P T N NT u x 0 * φ (x, 0)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [(hφ_bd x hx).1, (hφ_bd x hx).2, mul_zero, mul_zero, sub_self]
  rw [hzero, zero_sub]


end Papers.arxiv_2501_18428
