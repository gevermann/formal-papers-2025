module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzo Ferreira Tomaz Silva, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Multivariable Extremum Seeking
   Unit-Vector Control Design", arXiv:2504.07251 (v1), https://arxiv.org/abs/2504.07251. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07251.AveragingAndOptimization
public import Papers.arxiv_2504_07251.ClosedLoopConvergence
public import Papers.arxiv_2504_07251.ErrataCounterexamples
public import Papers.arxiv_2504_07251.LMIControllerDesign
public import Papers.arxiv_2504_07251.ProblemFormulation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Closed-Loop Trajectory Existence and End-to-End Extremum Seeking Convergence

Global existence of causal sliding-window closed-loop trajectories via Euler polygons and
Arzelà–Ascoli diagonal extraction, combined with the practical convergence bounds of
`ClosedLoopConvergence` and instantiated on the Section 4 2-dimensional benchmark controller
(`arXiv:2504.07251v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Closed-loop trajectory existence**: `exists_filteredUVCESClosedLoopSol`.
- **End-to-end practical convergence**: `thm_1_end_to_end`.
- **Section 4 benchmark witnesses**: `sec4_polytopic_closedLoop_convergence`,
  `sec4_closedLoop_convergence_witness`.

## Source correspondence

`root.tex`:
- Section 3.2 (`\label{thm:1}` repaired, `\label{eq:theta_desigualdades}`,
  `\label{eq:y_desigualdades}`): `exists_filteredUVCESClosedLoopSol`, `thm_1_end_to_end`.
- Section 4 (`\label{sec:results}`): `sec4_polytopic_closedLoop_convergence`,
  `sec4_closedLoop_convergence_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction InnerProductSpace Matrix Topology

namespace Papers.arxiv_2504_07251

/-! ### 1. Piecewise-Linear Euler Polygons for the Sliding-Window ODE -/

section ClosedLoopExistence

private noncomputable def eulerPrefix {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin n)) (h : ℝ) : ℕ → (ℝ → EuclideanSpace ℝ (Fin n))
  | 0 => fun _ ↦ theta0
  | j + 1 =>
      let f := eulerPrefix qStar thetaStar H K a k ω theta0 h j
      let v := K.toEuclideanLin
        (unitVectorPhi (gradEstWindowAvg qStar thetaStar H f a k ω ((j : ℝ) * h)))
      fun t ↦ f t + max 0 (min (t - (j : ℝ) * h) h) • v

private lemma continuous_eulerPrefix {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    ∀ N, Continuous (eulerPrefix qStar thetaStar H K a k ω theta0 h N)
  | 0 => continuous_const
  | j + 1 => (continuous_eulerPrefix qStar thetaStar H K a k ω theta0 h j).add
      (((continuous_const.max (continuous_id.sub continuous_const |>.min continuous_const))).smul
        continuous_const)

private lemma eulerPrefix_eq_of_le {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h) :
    ∀ {j m : ℕ}, j ≤ m → ∀ t ≤ (j : ℝ) * h,
      eulerPrefix qStar thetaStar H K a k ω theta0 h m t =
        eulerPrefix qStar thetaStar H K a k ω theta0 h j t := by
  intro j m hjm t ht
  induction m with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjm
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
    · rfl
    · have hle : j ≤ m := Nat.lt_succ_iff.mp hlt
      have htj : t ≤ (m : ℝ) * h :=
        ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hh.le)
      have hramp : max (0 : ℝ) (min (t - (m : ℝ) * h) h) = 0 := by
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      change eulerPrefix qStar thetaStar H K a k ω theta0 h m t +
          max 0 (min (t - (m : ℝ) * h) h) • _ = _
      rw [hramp, zero_smul, add_zero, ih hle]

private lemma eulerPrefix_const_ge {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 ≤ h) :
    ∀ (N : ℕ) {a' b' : ℝ}, (N : ℝ) * h ≤ a' → a' ≤ b' →
      eulerPrefix qStar thetaStar H K a k ω theta0 h N b' =
        eulerPrefix qStar thetaStar H K a k ω theta0 h N a'
  | 0, _, _, _, _ => rfl
  | N + 1, a', b', ha', hab => by
    have haN : (N : ℝ) * h ≤ a' := by
      have : (N : ℝ) * h ≤ ((N + 1 : ℕ) : ℝ) * h := by push_cast; linarith
      exact this.trans ha'
    have hprev := eulerPrefix_const_ge qStar thetaStar H K a k ω theta0 hh N haN hab
    have hr1 : max (0 : ℝ) (min (b' - (N : ℝ) * h) h) = h := by
      have h1 : h ≤ b' - (N : ℝ) * h := by push_cast at ha'; linarith
      rw [min_eq_right h1, max_eq_right hh]
    have hr2 : max (0 : ℝ) (min (a' - (N : ℝ) * h) h) = h := by
      have h1 : h ≤ a' - (N : ℝ) * h := by push_cast at ha'; linarith
      rw [min_eq_right h1, max_eq_right hh]
    change eulerPrefix qStar thetaStar H K a k ω theta0 h N b' + _ =
      eulerPrefix qStar thetaStar H K a k ω theta0 h N a' + _
    rw [hprev, hr1, hr2]

private lemma eulerPrefix_step_diff {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 ≤ h) :
    ∀ {N j : ℕ}, j < N → ∀ {a' b' : ℝ}, (j : ℝ) * h ≤ a' → a' ≤ b' →
      b' ≤ ((j + 1 : ℕ) : ℝ) * h →
      eulerPrefix qStar thetaStar H K a k ω theta0 h N b' -
          eulerPrefix qStar thetaStar H K a k ω theta0 h N a' =
        (b' - a') • K.toEuclideanLin (unitVectorPhi (gradEstWindowAvg qStar thetaStar H
          (eulerPrefix qStar thetaStar H K a k ω theta0 h j) a k ω ((j : ℝ) * h)))
  | 0, _, hj, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | N + 1, j, hj, a', b', ha', hab, hb' => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hbN : b' ≤ (N : ℝ) * h :=
        hb'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hh)
      have haN : a' ≤ (N : ℝ) * h := hab.trans hbN
      have hr1 : max (0 : ℝ) (min (b' - (N : ℝ) * h) h) = 0 := by
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      have hr2 : max (0 : ℝ) (min (a' - (N : ℝ) * h) h) = 0 := by
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      change (eulerPrefix qStar thetaStar H K a k ω theta0 h N b' +
          max 0 (min (b' - (N : ℝ) * h) h) • _) -
        (eulerPrefix qStar thetaStar H K a k ω theta0 h N a' +
          max 0 (min (a' - (N : ℝ) * h) h) • _) = _
      rw [hr1, hr2, zero_smul, add_zero, add_zero]
      exact eulerPrefix_step_diff qStar thetaStar H K a k ω theta0 hh hlt ha' hab hb'
    · have hprev := eulerPrefix_const_ge qStar thetaStar H K a k ω theta0 hh j ha' hab
      have hr1 : max (0 : ℝ) (min (b' - (j : ℝ) * h) h) = b' - (j : ℝ) * h := by
        have h1 : b' - (j : ℝ) * h ≤ h := by push_cast at hb'; linarith
        rw [min_eq_left h1, max_eq_right (by linarith)]
      have hr2 : max (0 : ℝ) (min (a' - (j : ℝ) * h) h) = a' - (j : ℝ) * h := by
        have h1 : a' - (j : ℝ) * h ≤ h := by push_cast at hb'; linarith
        rw [min_eq_left h1, max_eq_right (by linarith)]
      change (eulerPrefix qStar thetaStar H K a k ω theta0 h j b' +
          max 0 (min (b' - (j : ℝ) * h) h) • _) -
        (eulerPrefix qStar thetaStar H K a k ω theta0 h j a' +
          max 0 (min (a' - (j : ℝ) * h) h) • _) = _
      rw [hprev, hr1, hr2, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; ring

private noncomputable def eulerTraj {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin n)) (h : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if t ≤ 0 then theta0
  else eulerPrefix qStar thetaStar H K a k ω theta0 h (Nat.floor (t / h) + 1) t

private lemma eulerTraj_eq_prefix {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ)
    (theta0 : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h) {N : ℕ} {t : ℝ}
    (ht : t ≤ (N : ℝ) * h) :
    eulerTraj qStar thetaStar H K a k ω theta0 h t =
      eulerPrefix qStar thetaStar H K a k ω theta0 h N t := by
  unfold eulerTraj
  split_ifs with ht0
  · exact (eulerPrefix_eq_of_le qStar thetaStar H K a k ω theta0 hh (Nat.zero_le N) t
      (by simpa only [Nat.cast_zero, zero_mul] using ht0)).symm
  · push Not at ht0
    have hdiv_nn : 0 ≤ t / h := div_nonneg ht0.le hh.le
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have hfl_lt : Nat.floor (t / h) < N :=
        Nat.floor_lt hdiv_nn |>.mpr (by rw [div_lt_iff₀ hh]; exact hlt)
      have hle : Nat.floor (t / h) + 1 ≤ N := hfl_lt
      have ht_le : t ≤ ((Nat.floor (t / h) + 1 : ℕ) : ℝ) * h := by
        rw [← div_le_iff₀ hh]
        push_cast
        exact (Nat.lt_floor_add_one (t / h)).le
      exact (eulerPrefix_eq_of_le qStar thetaStar H K a k ω theta0 hh hle t ht_le).symm
    · have hfl : Nat.floor ((N : ℝ) * h / h) = N := by
        rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
      rw [hfl]
      exact eulerPrefix_eq_of_le qStar thetaStar H K a k ω theta0 hh (Nat.le_succ N) ((N : ℝ) * h)
        le_rfl

private lemma eulerTraj_lip_and_integral {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H K : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n → ℕ) {ω : ℝ} (hω : 0 < ω)
    (theta0 : EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h) :
    let u : ℝ → EuclideanSpace ℝ (Fin n) := eulerTraj qStar thetaStar H K a k ω theta0 h
    let v : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ K.toEuclideanLin (unitVectorPhi
      (gradEstWindowAvg qStar thetaStar H u a k ω ((Nat.floor (r / h) : ℝ) * h)))
    Continuous u ∧ u 0 = theta0 ∧
      (∀ a' b', 0 ≤ a' → a' ≤ b' →
        ‖u b' - u a'‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * (b' - a')) ∧
      (∀ a' b', 0 ≤ a' → a' ≤ b' → u b' - u a' = ∫ r in a'..b', v r) := by
  dsimp only
  set u := eulerTraj qStar thetaStar H K a k ω theta0 h
  set v : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ K.toEuclideanLin (unitVectorPhi
    (gradEstWindowAvg qStar thetaStar H u a k ω ((Nat.floor (r / h) : ℝ) * h)))
  have hcont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (t / h)
    have hlt : t < (N : ℝ) * h := (div_lt_iff₀ hh).mp hN
    have hev : u =ᶠ[𝓝 t] eulerPrefix qStar thetaStar H K a k ω theta0 h N := by
      filter_upwards [eventually_lt_nhds hlt] with s hs
      exact eulerTraj_eq_prefix qStar thetaStar H K a k ω theta0 hh hs.le
    exact (continuous_eulerPrefix qStar thetaStar H K a k ω theta0 h N).continuousAt
      |>.congr_of_eventuallyEq hev
  have hu0 : u 0 = theta0 := by
    change (if (0 : ℝ) ≤ 0 then theta0 else _) = theta0
    simp
  have hv_norm : ∀ r, ‖v r‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ := fun r ↦
    (K.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_unitVectorPhi_le_one _))
  have hdiff_on : ∀ (N j : ℕ) {a' b' : ℝ}, j < N → (j : ℝ) * h ≤ a' → a' ≤ b' →
      b' ≤ ((j + 1 : ℕ) : ℝ) * h →
      u b' - u a' = (b' - a') • v ((j : ℝ) * h) := by
    intro N j a' b' hj ha' hab hb'
    have hbN : b' ≤ (N : ℝ) * h := hb'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le)
    have haN : a' ≤ (N : ℝ) * h := hab.trans hbN
    dsimp only [u]
    rw [eulerTraj_eq_prefix qStar thetaStar H K a k ω theta0 hh hbN,
      eulerTraj_eq_prefix qStar thetaStar H K a k ω theta0 hh haN,
      eulerPrefix_step_diff qStar thetaStar H K a k ω theta0 hh.le hj ha' hab hb']
    have hfl : Nat.floor (((j : ℝ) * h) / h) = j := by
      rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
    have hwin : gradEstWindowAvg qStar thetaStar H
        (eulerPrefix qStar thetaStar H K a k ω theta0 h j) a k ω ((j : ℝ) * h) =
        gradEstWindowAvg qStar thetaStar H u a k ω ((j : ℝ) * h) := by
      simp only [gradEstWindowAvg_apply]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith [div_pos Real.two_pi_pos hω])] at hs
      have hs_le : max s 0 ≤ (j : ℝ) * h := max_le hs.2 (mul_nonneg (Nat.cast_nonneg j) hh.le)
      have heq : eulerPrefix qStar thetaStar H K a k ω theta0 h j (max s 0) = u (max s 0) :=
        (eulerTraj_eq_prefix qStar thetaStar H K a k ω theta0 hh hs_le).symm
      rw [heq]
    simp only [v, hfl, hwin]
  have hmain : ∀ {a' b' : ℝ}, 0 ≤ a' → a' ≤ b' →
      ‖u b' - u a'‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * (b' - a') ∧
        u b' - u a' = ∫ r in a'..b', v r := by
    intro a' b' ha' hab
    obtain ⟨N, hN⟩ := exists_nat_gt (b' / h)
    have hbN : b' < (N : ℝ) * h := (div_lt_iff₀ hh).mp hN
    let x : ℕ → ℝ := fun j ↦ min (max ((j : ℝ) * h) a') b'
    have hx0 : x 0 = a' := by
      simp only [x, Nat.cast_zero, zero_mul, max_eq_right ha', min_eq_left hab]
    have hxN : x N = b' := by
      simp only [x, max_eq_left (hab.trans hbN.le), min_eq_right hbN.le]
    have hx_mono : ∀ j, x j ≤ x (j + 1) := fun j ↦
      min_le_min_right b' (max_le_max_right a' (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ j)) hh.le))
    have hx_step : ∀ j < N,
        u (x (j + 1)) - u (x j) = (x (j + 1) - x j) • v ((j : ℝ) * h) ∧
        IntervalIntegrable v volume (x j) (x (j + 1)) ∧
        ∫ r in x j..x (j + 1), v r = (x (j + 1) - x j) • v ((j : ℝ) * h) := by
      intro j hj
      rcases eq_or_lt_of_le (hx_mono j) with h_eq | h_lt
      · rw [h_eq]
        refine ⟨by simp, IntervalIntegrable.refl, by simp⟩
      · have hj_lt_b : (j : ℝ) * h < b' := by
          by_contra hle; push Not at hle
          have h1 : x j = b' := min_eq_right (le_max_of_le_left hle)
          have h2 : x (j + 1) = b' := min_eq_right (le_max_of_le_left (hle.trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hh.le)))
          linarith
        have ha_lt_j1 : a' < ((j + 1 : ℕ) : ℝ) * h := by
          by_contra hle; push Not at hle
          have hj_le_a : (j : ℝ) * h ≤ a' :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hh.le).trans hle
          have h1 : x j = a' := by simp only [x, max_eq_right hj_le_a, min_eq_left hab]
          have h2 : x (j + 1) = a' := by simp only [x, max_eq_right hle, min_eq_left hab]
          linarith
        have hj_le_xj : (j : ℝ) * h ≤ x j := le_min (le_max_left _ _) hj_lt_b.le
        have hxj1_le : x (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * h :=
          min_le_of_left_le (max_le le_rfl ha_lt_j1.le)
        have ha_le_xj : a' ≤ x j := le_min (le_max_right _ _) hab
        have hv_eq : ∀ r ∈ Ico (x j) (x (j + 1)), v r = v ((j : ℝ) * h) := fun r hr ↦ by
          have hr_ge : (j : ℝ) * h ≤ r := hj_le_xj.trans hr.1
          have hr_lt : r < ((j + 1 : ℕ) : ℝ) * h := hr.2.trans_le hxj1_le
          have hfl : Nat.floor (r / h) = j :=
            (Nat.floor_eq_iff (div_nonneg (ha'.trans (ha_le_xj.trans hr.1)) hh.le)).mpr
              ⟨(le_div_iff₀ hh).mpr hr_ge,
                (div_lt_iff₀ hh).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using hr_lt)⟩
          have hflj : Nat.floor (((j : ℝ) * h) / h) = j := by
            rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
          simp only [v, hfl, hflj]
        have hae : ∀ᵐ r ∂volume, r ∈ uIoc (x j) (x (j + 1)) → v r = v ((j : ℝ) * h) := by
          filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (measure_singleton (x (j + 1)))]
            with r hr_ne hr_mem
          rw [uIoc_of_le h_lt.le] at hr_mem
          exact hv_eq r ⟨hr_mem.1.le, lt_of_le_of_ne hr_mem.2 hr_ne⟩
        have hint_step : IntervalIntegrable v volume (x j) (x (j + 1)) :=
          (intervalIntegrable_const (c := v ((j : ℝ) * h))).congr_ae
            ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
              (hae.mono fun _ h hmem ↦ (h hmem).symm))
        have hint_val : ∫ r in x j..x (j + 1), v r = (x (j + 1) - x j) • v ((j : ℝ) * h) := by
          rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
        exact ⟨hdiff_on N j hj hj_le_xj h_lt.le hxj1_le, hint_step, hint_val⟩
    have hint_ab : u b' - u a' = ∫ r in a'..b', v r := by
      rw [← hx0, ← hxN, ← Finset.sum_range_sub (fun j ↦ u (x j)) N,
        ← intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ (hx_step j hj).2.1]
      exact Finset.sum_congr rfl fun j hj ↦
        (hx_step j (Finset.mem_range.mp hj)).1.trans
          (hx_step j (Finset.mem_range.mp hj)).2.2.symm
    have hlip_ab : ‖u b' - u a'‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * (b' - a') := by
      rw [hint_ab]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a') (b := b')
        (f := v) (C := ‖K.toEuclideanLin.toContinuousLinearMap‖) fun r _ ↦ hv_norm r
      simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hbd
    exact ⟨hlip_ab, hint_ab⟩
  exact ⟨hcont, hu0, fun a' b' ha' hab ↦ (hmain ha' hab).1, fun a' b' ha' hab ↦ (hmain ha' hab).2⟩

private lemma subseq_unif_cauchy_on_Icc {n : ℕ} {theta0 : EuclideanSpace ℝ (Fin n)}
    (M : ℕ) {C : ℝ} (hC : 0 ≤ C) (seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n))
    (hcont : ∀ m, Continuous (seq m)) (hzero : ∀ m, seq m 0 = theta0)
    (hlip : ∀ m a b, 0 ≤ a → a ≤ b → dist (seq m b) (seq m a) ≤ C * (b - a)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ k ≥ K,
      ∀ t ∈ Icc (0 : ℝ) (M : ℝ), dist (seq (ψ m) t) (seq (ψ k) t) < ε := by
  let _ : CompactSpace (Icc (0 : ℝ) (M : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → (Icc (0 : ℝ) (M : ℝ) →ᵇ EuclideanSpace ℝ (Fin n)) := fun m ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ seq m t.1, (hcont m).comp continuous_subtype_val⟩
  have hmem : ∀ (f : Icc (0 : ℝ) (M : ℝ) →ᵇ EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) (M : ℝ)),
      f ∈ range F → f t ∈ Metric.closedBall theta0 (C * M) := by
    rintro _ t ⟨m, rfl⟩
    rw [Metric.mem_closedBall, ← hzero m]
    have h1 := hlip m 0 t.1 le_rfl t.2.1
    simpa [F, dist_comm] using h1.trans (mul_le_mul_of_nonneg_left (by linarith [t.2.2]) hC)
  have heq : Equicontinuous
      (fun x : range F ↦ ⇑(x : Icc (0 : ℝ) (M : ℝ) →ᵇ EuclideanSpace ℝ (Fin n))) := by
    have hlim_b : Tendsto (fun r : ℝ ↦ C * r) (𝓝 0) (𝓝 0) := by
      simpa [mul_zero] using (continuous_const_mul C).tendsto 0
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ C * r) hlim_b _ ?_
    rintro x y ⟨_, ⟨m, rfl⟩⟩
    rcases le_total x.1 y.1 with hxy | hyx
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, dist_comm]
      exact hlip m x.1 y.1 x.2.1 hxy
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hlip m y.1 x.1 y.2.1 hyx
  have hcomp : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall theta0 (C * M))
      (isCompact_closedBall _ _) (range F) hmem heq
  obtain ⟨f, _, ψ, hψ, hlim⟩ := hcomp.isSeqCompact (fun m ↦ subset_closure (mem_range_self m))
  refine ⟨ψ, hψ, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  refine ⟨K, fun m hm k hk t ht ↦ ?_⟩
  exact (BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Icc (0 : ℝ) (M : ℝ))).trans_lt
    (hK m hm k hk)

private lemma diag_extract {n : ℕ} {theta0 : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 ≤ C)
    (seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (hcont : ∀ m, Continuous (seq m))
    (hzero : ∀ m, seq m 0 = theta0)
    (hlip : ∀ m a b, 0 ≤ a → a ≤ b → dist (seq m b) (seq m a) ≤ C * (b - a)) :
    ∃ (d : ℕ → ℕ) (thetaHat : ℝ → EuclideanSpace ℝ (Fin n)),
      StrictMono d ∧
      (∀ t ≥ 0, Tendsto (fun m ↦ seq (d m) t) atTop (𝓝 (thetaHat t))) ∧
      (∀ M : ℕ, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) (M : ℝ),
        dist (seq (d m) t) (thetaHat t) < ε) := by
  let step : ∀ (M : ℕ) (p : {ψ : ℕ → ℕ // StrictMono ψ}),
      {q : {ψ : ℕ → ℕ // StrictMono ψ} //
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ q.1 = p.1 ∘ φ) ∧
        ∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) (M : ℝ),
          dist (seq (q.1 m) t) (seq (q.1 k) t) < ε} := fun M p ↦
    let h := subseq_unif_cauchy_on_Icc M hC (fun m ↦ seq (p.1 m))
      (fun m ↦ hcont (p.1 m)) (fun m ↦ hzero (p.1 m))
      (fun m a b ha hab ↦ hlip (p.1 m) a b ha hab)
    ⟨⟨p.1 ∘ Classical.choose h, p.2.comp (Classical.choose_spec h).1⟩,
      ⟨Classical.choose h, (Classical.choose_spec h).1, rfl⟩, (Classical.choose_spec h).2⟩
  let tower : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun M p ↦ (step (M + 1) p).1
  have hsub : ∀ M k, M ≤ k → ∀ j, ∃ j', j ≤ j' ∧ (tower k).1 j = (tower M).1 j' := by
    intro M k hMk
    induction hMk with
    | refl => exact fun j ↦ ⟨j, le_rfl, rfl⟩
    | @step k' hk' ih =>
      intro j
      obtain ⟨φ, hφ, heq⟩ := (step (k' + 1) (tower k')).2.1
      obtain ⟨j', hj', heq'⟩ := ih (φ j)
      have hsucc : (tower (k' + 1)).1 j = (tower k').1 (φ j) := by
        change (step (k' + 1) (tower k')).1.1 j = (tower k').1 (φ j)
        rw [heq]; rfl
      exact ⟨j', (hφ.id_le j).trans hj', hsucc.trans heq'⟩
  let d : ℕ → ℕ := fun m ↦ (tower m).1 m
  have hd_mono : StrictMono d := strictMono_nat_of_lt_succ fun m ↦ by
    obtain ⟨φ, hφ, heq⟩ := (step (m + 1) (tower m)).2.1
    change (tower m).1 m < (step (m + 1) (tower m)).1.1 (m + 1)
    rw [heq]
    exact (tower m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (hφ.id_le (m + 1)))
  have hcauchy_Icc : ∀ M : ℕ, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      ∀ t ∈ Icc (0 : ℝ) (M : ℝ), dist (seq (d m) t) (seq (d k) t) < ε := by
    intro M ε hε
    rcases eq_or_ne M 0 with rfl | hM
    · refine ⟨0, fun m _ k _ t ht ↦ ?_⟩
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0
      simp [hzero, hε]
    · obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
      obtain ⟨K, hK⟩ := (step (M' + 1) (tower M')).2.2 ε hε
      refine ⟨max K (M' + 1), fun m hm k hk t ht ↦ ?_⟩
      obtain ⟨jm, hjm, heqm⟩ := hsub (M' + 1) m (le_trans (le_max_right _ _) hm) m
      obtain ⟨jk, hjk, heqk⟩ := hsub (M' + 1) k (le_trans (le_max_right _ _) hk) k
      have hmK : K ≤ jm := (le_trans (le_max_left _ _) hm).trans hjm
      have hkK : K ≤ jk := (le_trans (le_max_left _ _) hk).trans hjk
      exact by simpa only [d, heqm, heqk] using hK jm hmK jk hkK t ht
  have hcauchy_pt : ∀ t ≥ 0, CauchySeq (fun m ↦ seq (d m) t) := by
    intro t ht
    obtain ⟨M, hM⟩ := exists_nat_ge t
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_Icc M ε hε
    exact ⟨N, fun m hm k hk ↦ hN m hm k hk t ⟨ht, hM⟩⟩
  let thetaHat : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if ht : 0 ≤ t then Classical.choose (cauchySeq_tendsto_of_complete (hcauchy_pt t ht))
    else theta0
  have hpt : ∀ t ≥ 0, Tendsto (fun m ↦ seq (d m) t) atTop (𝓝 (thetaHat t)) := fun t ht ↦ by
    simpa only [thetaHat, dite_eq_left, ht] using
      Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy_pt t ht))
  refine ⟨d, thetaHat, hd_mono, hpt, fun M ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hcauchy_Icc M (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm t ht ↦ ?_⟩
  have hlim : Tendsto (fun k ↦ dist (seq (d m) t) (seq (d k) t)) atTop
      (𝓝 (dist (seq (d m) t) (thetaHat t))) :=
    tendsto_const_nhds.dist (hpt t ht.1)
  have hev : ∀ᶠ k in atTop, dist (seq (d m) t) (seq (d k) t) ≤ ε / 2 :=
    eventually_atTop.mpr ⟨N, fun k hk ↦ (hN m hm k hk t ht).le⟩
  exact (le_of_tendsto hlim hev).trans_lt (half_lt_self hε)

/-- **Global closed-loop trajectory existence**: for any quadratic plant `(qStar, thetaStar, H)`,
controller gain `K`, dither parameters `(a, k, ω)` with `ω > 0`, and initial condition `theta0`,
the sliding-window closed-loop ODE admits a globally `‖K‖`-Lipschitz trajectory `thetaHat` on
$[0, \infty)$ starting at `theta0` that satisfies
$\dot{\hat{\theta}}(t) = K \phi(\hat{G}_{\mathrm{win}}(t))$ at every $t > 0$ where
$\hat{G}_{\mathrm{win}}(t) \neq 0$. -/
theorem exists_filteredUVCESClosedLoopSol {n : ℕ} (qStar : ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (H K : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (k : Fin n → ℕ) {ω : ℝ} (hω : 0 < ω)
    (theta0 : EuclideanSpace ℝ (Fin n)) :
    ∃ thetaHat : ℝ → EuclideanSpace ℝ (Fin n),
      thetaHat 0 = theta0 ∧ ContinuousOn thetaHat (Ici 0) ∧
      (∀ s t, 0 ≤ s → s ≤ t →
        ‖thetaHat t - thetaHat s‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * (t - s)) ∧
      (∀ t > 0, gradEstWindowAvg qStar thetaStar H thetaHat a k ω t ≠ 0 →
        HasDerivAt thetaHat (K.toEuclideanLin
          (unitVectorPhi (gradEstWindowAvg qStar thetaStar H thetaHat a k ω t))) t) := by
  set h : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hh : ∀ m, 0 < h m := fun m ↦ div_pos one_pos (by positivity)
  set seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun m ↦ eulerTraj qStar thetaStar H K a k ω theta0 (h m)
  set v : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun m r ↦ K.toEuclideanLin (unitVectorPhi
    (gradEstWindowAvg qStar thetaStar H (seq m) a k ω ((Nat.floor (r / h m) : ℝ) * h m)))
  have hseq := fun m ↦ eulerTraj_lip_and_integral qStar thetaStar H K a k hω theta0 (hh m)
  obtain ⟨d, thetaHat, hd_mono, hpt, hunif⟩ := diag_extract (norm_nonneg _) seq
    (fun m ↦ (hseq m).1) (fun m ↦ (hseq m).2.1)
    (fun m a' b' ha' hab ↦ by rw [dist_eq_norm]; exact (hseq m).2.2.1 a' b' ha' hab)
  have htheta0 : thetaHat 0 = theta0 := by
    have h0 : Tendsto (fun m ↦ seq (d m) 0) atTop (𝓝 theta0) := by
      have hfn : (fun m ↦ seq (d m) 0) = fun _ ↦ theta0 := funext fun m ↦ (hseq (d m)).2.1
      rw [hfn]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hpt 0 le_rfl) h0
  have htheta_lip : ∀ s t, 0 ≤ s → s ≤ t →
      ‖thetaHat t - thetaHat s‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * (t - s) := by
    intro s t hs hst
    have hlim : Tendsto (fun m ↦ ‖seq (d m) t - seq (d m) s‖) atTop
        (𝓝 ‖thetaHat t - thetaHat s‖) :=
      ((hpt t (hs.trans hst)).sub (hpt s hs)).norm
    exact le_of_tendsto hlim (Eventually.of_forall fun m ↦ (hseq (d m)).2.2.1 s t hs hst)
  have htheta_cont : ContinuousOn thetaHat (Ici 0) := by
    let Lnn : NNReal := ⟨‖K.toEuclideanLin.toContinuousLinearMap‖, norm_nonneg _⟩
    have hLnn : ENNReal.ofReal ‖K.toEuclideanLin.toContinuousLinearMap‖ = (Lnn : ENNReal) :=
      ENNReal.ofReal_coe_nnreal (p := Lnn)
    refine LipschitzOnWith.continuousOn (K := Lnn) fun x hx y hy ↦ ?_
    rw [edist_dist, edist_dist, dist_eq_norm (thetaHat x)]
    have hbd : ‖thetaHat x - thetaHat y‖ ≤
        ‖K.toEuclideanLin.toContinuousLinearMap‖ * dist x y := by
      rcases le_total x y with hxy | hyx
      · rw [norm_sub_rev, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact htheta_lip x y hx hxy
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact htheta_lip y x hy hyx
    exact (ENNReal.ofReal_le_ofReal hbd).trans_eq
      (by rw [ENNReal.ofReal_mul (norm_nonneg _), hLnn])
  refine ⟨thetaHat, htheta0, htheta_cont, htheta_lip, fun t₀ ht₀ hw₀ ↦ ?_⟩
  set T : ℝ := 2 * Real.pi / ω
  have hT : 0 < T := div_pos Real.two_pi_pos hω
  set omegaVec : Fin n → ℝ := fun r ↦ (k r : ℝ) * ω
  set W : ℝ → EuclideanSpace ℝ (Fin n) := gradEstWindowAvg qStar thetaStar H thetaHat a k ω
  set W_m : ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
    fun m ↦ gradEstWindowAvg qStar thetaStar H (seq (d m)) a k ω
  have hW_cont : Continuous W := continuous_gradEstWindowAvg qStar thetaStar H htheta_cont a k ω
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hW_cont.continuousAt (‖W t₀‖ / 2) (half_pos (norm_pos_iff.mpr hw₀))
  set δ : ℝ := min (δ₀ / 2) (t₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos ht₀)
  have ht₀_sub_pos : 0 < t₀ - δ := by linarith [min_le_right (δ₀ / 2) (t₀ / 2)]
  have hW_ne : ∀ r ∈ Icc (t₀ - δ) (t₀ + δ), W r ≠ 0 := fun r hr ↦ by
    have hdist : dist r t₀ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1, min_le_left (δ₀ / 2) (t₀ / 2)],
        by linarith [hr.2, min_le_left (δ₀ / 2) (t₀ / 2)]⟩
    have h1 := hδ₀ hdist
    rw [dist_eq_norm] at h1
    refine norm_pos_iff.mp ?_
    have htri : ‖W t₀‖ ≤ ‖W r‖ + ‖W r - W t₀‖ := by
      simpa only [add_sub_cancel, norm_sub_rev] using norm_add_le (W r) (W t₀ - W r)
    have hnorm_pos : 0 < ‖W t₀‖ := norm_pos_iff.mpr hw₀
    linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (t₀ + δ)
  set R₀ : ℝ := ‖theta0 - thetaStar‖ + ‖K.toEuclideanLin.toContinuousLinearMap‖ * M
  set M_norm : ℝ := Real.sqrt (∑ i, (2 / a i) ^ 2)
  set aNorm : ℝ := Real.sqrt (∑ i, a i ^ 2)
  set H_op : ℝ := ‖H.toEuclideanLin.toContinuousLinearMap‖
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have hbd_seq : ∀ m u, u ≤ (M : ℝ) → ‖seq (d m) (max u 0) - thetaStar‖ ≤ R₀ := by
    intro m u hu
    have hmax_le : max u 0 ≤ M := max_le hu (Nat.cast_nonneg M)
    have hsplit : seq (d m) (max u 0) - thetaStar =
        (seq (d m) (max u 0) - seq (d m) 0) + (theta0 - thetaStar) := by
      have h0 : seq (d m) 0 = theta0 := (hseq (d m)).2.1
      rw [h0]; abel
    rw [hsplit]
    have hstep := (hseq (d m)).2.2.1 0 (max u 0) le_rfl (le_max_right u 0)
    rw [sub_zero] at hstep
    calc ‖seq (d m) (max u 0) - seq (d m) 0 + (theta0 - thetaStar)‖
        ≤ ‖seq (d m) (max u 0) - seq (d m) 0‖ + ‖theta0 - thetaStar‖ := norm_add_le _ _
      _ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * max u 0 + ‖theta0 - thetaStar‖ :=
          add_le_add hstep le_rfl
      _ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * M + ‖theta0 - thetaStar‖ := by
          gcongr
      _ = R₀ := by ring
  have hbd_lim : ∀ u, u ≤ (M : ℝ) → ‖thetaHat (max u 0) - thetaStar‖ ≤ R₀ := by
    intro u hu
    have hsplit : thetaHat (max u 0) - thetaStar =
        (thetaHat (max u 0) - thetaHat 0) + (theta0 - thetaStar) := by rw [htheta0]; abel
    rw [hsplit]
    have hstep := htheta_lip 0 (max u 0) le_rfl (le_max_right u 0)
    rw [sub_zero] at hstep
    calc ‖thetaHat (max u 0) - thetaHat 0 + (theta0 - thetaStar)‖
        ≤ ‖thetaHat (max u 0) - thetaHat 0‖ + ‖theta0 - thetaStar‖ := norm_add_le _ _
      _ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * max u 0 + ‖theta0 - thetaStar‖ :=
          add_le_add hstep le_rfl
      _ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * M + ‖theta0 - thetaStar‖ := by
          gcongr; exact max_le hu (Nat.cast_nonneg M)
      _ = R₀ := by ring
  have hWm_lim : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), Tendsto (fun m ↦ W_m m s) atTop (𝓝 (W s)) := by
    intro s hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C₀ : ℝ := (ω / (2 * Real.pi)) * T * M_norm * H_op * (R₀ + aNorm) + 1
    have hC₀ : 0 < C₀ := by positivity
    obtain ⟨N, hN⟩ := hunif M (ε / C₀) (div_pos hε hC₀)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    set f₁ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ gradEst qStar thetaStar H (seq (d m) (max u 0)) a omegaVec u
    set f₂ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ gradEst qStar thetaStar H (thetaHat (max u 0)) a omegaVec u
    have hi1 : IntervalIntegrable f₁ volume (s - T) s :=
      (continuous_gradEst_along qStar thetaStar H (hseq (d m)).1.continuousOn a k ω)
        |>.intervalIntegrable (s - T) s
    have hi2 : IntervalIntegrable f₂ volume (s - T) s :=
      (continuous_gradEst_along qStar thetaStar H htheta_cont a k ω).intervalIntegrable (s - T) s
    have hsub : W_m m s - W s = (ω / (2 * Real.pi)) • ∫ u in (s - T)..s, (f₁ u - f₂ u) := by
      simp only [W_m, W, gradEstWindowAvg_apply]
      rw [← smul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    have hpt_bd : ∀ u ∈ uIoc (s - T) s, ‖f₁ u - f₂ u‖ ≤
        M_norm * H_op * (R₀ + aNorm) * (ε / C₀) := by
      intro u hu
      rw [uIoc_of_le (by linarith)] at hu
      have huM : u ≤ (M : ℝ) := hu.2.trans (hs.2.trans hM)
      have hmax_mem : max u 0 ∈ Icc (0 : ℝ) (M : ℝ) :=
        ⟨le_max_right u 0, max_le huM (Nat.cast_nonneg M)⟩
      have hq_sub := abs_quadMap_sub_le_general qStar thetaStar H
        (seq (d m) (max u 0) + ditherS a omegaVec u) (thetaHat (max u 0) + ditherS a omegaVec u)
      have hdiff_eq : (seq (d m) (max u 0) + ditherS a omegaVec u) -
          (thetaHat (max u 0) + ditherS a omegaVec u) =
          seq (d m) (max u 0) - thetaHat (max u 0) := by abel
      rw [hdiff_eq] at hq_sub
      have hunif_u : ‖seq (d m) (max u 0) - thetaHat (max u 0)‖ ≤ ε / C₀ :=
        (dist_eq_norm (seq (d m) (max u 0)) (thetaHat (max u 0)) ▸
          hN m hm (max u 0) hmax_mem).le
      have hb1 : ‖seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar‖ ≤ R₀ + aNorm := by
        rw [add_sub_right_comm]
        exact (norm_add_le _ _).trans (add_le_add (hbd_seq m u huM) (norm_ditherS_le a omegaVec u))
      have hb2 : ‖thetaHat (max u 0) + ditherS a omegaVec u - thetaStar‖ ≤ R₀ + aNorm := by
        rw [add_sub_right_comm]
        exact (norm_add_le _ _).trans (add_le_add (hbd_lim u huM) (norm_ditherS_le a omegaVec u))
      have hq_bd : |quadMap qStar thetaStar H (seq (d m) (max u 0) + ditherS a omegaVec u) -
          quadMap qStar thetaStar H (thetaHat (max u 0) + ditherS a omegaVec u)| ≤
          H_op * (R₀ + aNorm) * (ε / C₀) := by
        calc _ ≤ (1 / 2 : ℝ) * (ε / C₀) * H_op * ((R₀ + aNorm) + (R₀ + aNorm)) :=
              hq_sub.trans (by gcongr)
          _ = H_op * (R₀ + aNorm) * (ε / C₀) := by ring
      calc ‖f₁ u - f₂ u‖
          = |quadMap qStar thetaStar H (seq (d m) (max u 0) + ditherS a omegaVec u) -
              quadMap qStar thetaStar H (thetaHat (max u 0) + ditherS a omegaVec u)| *
              ‖demodM a omegaVec u‖ := by
            simp only [f₁, f₂, gradEst_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ (H_op * (R₀ + aNorm) * (ε / C₀)) * M_norm :=
            mul_le_mul hq_bd (norm_demodM_le a omegaVec u) (norm_nonneg _) (by positivity)
        _ = M_norm * H_op * (R₀ + aNorm) * (ε / C₀) := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
    rw [show |s - (s - T)| = T by rw [sub_sub_cancel, abs_of_pos hT]] at hint_bd
    have hfinal : ‖W_m m s - W s‖ ≤
        (ω / (2 * Real.pi)) * T * M_norm * H_op * (R₀ + aNorm) * (ε / C₀) := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_pos hω Real.two_pi_pos).le]
      calc (ω / (2 * Real.pi)) * ‖∫ u in (s - T)..s, (f₁ u - f₂ u)‖
          ≤ (ω / (2 * Real.pi)) * (M_norm * H_op * (R₀ + aNorm) * (ε / C₀) * T) :=
            mul_le_mul_of_nonneg_left hint_bd (div_pos hω Real.two_pi_pos).le
        _ = _ := by ring
    have hlt_eps : (ω / (2 * Real.pi)) * T * M_norm * H_op * (R₀ + aNorm) * (ε / C₀) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hC₀]
      have h1 : (ω / (2 * Real.pi)) * T * M_norm * H_op * (R₀ + aNorm) < C₀ := by
        simp only [C₀]; linarith
      nlinarith
    exact hfinal.trans_lt hlt_eps
  set B : ℝ := (|qStar| + (1 / 2 : ℝ) * H_op * (R₀ + aNorm) ^ 2) * M_norm
  have hB_nn : 0 ≤ B := by positivity
  have hf_bd : ∀ m u, u ≤ (M : ℝ) →
      ‖gradEst qStar thetaStar H (seq (d m) (max u 0)) a omegaVec u‖ ≤ B := by
    intro m u hu
    rw [gradEst_apply, norm_smul, Real.norm_eq_abs]
    have hq_le : |quadMap qStar thetaStar H (seq (d m) (max u 0) + ditherS a omegaVec u)| ≤
        |qStar| + (1 / 2 : ℝ) * H_op * (R₀ + aNorm) ^ 2 := by
      rw [quadMap_apply]
      have hcs : |⟪seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar,
          H.toEuclideanLin (seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar)⟫_ℝ| ≤
          H_op * (R₀ + aNorm) ^ 2 := by
        have h1 := abs_real_inner_le_norm (seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar)
          (H.toEuclideanLin (seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar))
        have h2 := H.toEuclideanLin.toContinuousLinearMap.le_opNorm
          (seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar)
        have h3 : ‖seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar‖ ≤ R₀ + aNorm := by
          rw [add_sub_right_comm]
          exact (norm_add_le _ _).trans (add_le_add (hbd_seq m u hu) (norm_ditherS_le a omegaVec u))
        calc _ ≤ ‖seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar‖ *
                (H_op * ‖seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          _ ≤ (R₀ + aNorm) * (H_op * (R₀ + aNorm)) := by gcongr
          _ = H_op * (R₀ + aNorm) ^ 2 := by ring
      calc |qStar + (1 / 2 : ℝ) * ⟪seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar,
              H.toEuclideanLin (seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar)⟫_ℝ|
          ≤ |qStar| + |(1 / 2 : ℝ) * ⟪seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar,
              H.toEuclideanLin (seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar)⟫_ℝ| :=
            abs_add_le _ _
        _ = |qStar| + (1 / 2 : ℝ) * |⟪seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar,
              H.toEuclideanLin (seq (d m) (max u 0) + ditherS a omegaVec u - thetaStar)⟫_ℝ| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ |qStar| + (1 / 2 : ℝ) * (H_op * (R₀ + aNorm) ^ 2) := by linarith
        _ = _ := by ring
    exact mul_le_mul hq_le (norm_demodM_le a omegaVec u) (norm_nonneg _) (by positivity)
  have hshift_zero : ∀ r ∈ Icc (t₀ - δ) (t₀ + δ), Tendsto (fun m ↦
      W_m m ((Nat.floor (r / h (d m)) : ℝ) * h (d m)) - W_m m r) atTop (𝓝 0) := by
    intro r hr
    have hr_pos : 0 < r := ht₀_sub_pos.trans_le hr.1
    have hr_le : r ≤ (M : ℝ) := hr.2.trans hM
    have hbd_m : ∀ m : ℕ, ‖W_m m ((Nat.floor (r / h (d m)) : ℝ) * h (d m)) - W_m m r‖ ≤
        (ω / (2 * Real.pi)) * (2 * B) * (1 / ((m : ℝ) + 1)) := by
      intro m
      set hm := h (d m)
      have hhm : 0 < hm := hh (d m)
      set s₁ := (Nat.floor (r / hm) : ℝ) * hm
      have hs₁_le : s₁ ≤ r := by
        rw [← le_div_iff₀ hhm]
        exact Nat.floor_le (div_nonneg hr_pos.le hhm.le)
      have hr_sub : r - s₁ ≤ hm := by
        have hlt := Nat.lt_floor_add_one (r / hm)
        rw [div_lt_iff₀ hhm, add_mul, one_mul] at hlt
        linarith
      have hhm_le : hm ≤ 1 / ((m : ℝ) + 1) := by
        have hdm : m ≤ d m := hd_mono.id_le m
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hdm)
      set fm := fun u ↦ gradEst qStar thetaStar H (seq (d m) (max u 0)) a omegaVec u
      have hfm_cont : Continuous fm :=
        continuous_gradEst_along qStar thetaStar H (hseq (d m)).1.continuousOn a k ω
      have hint_eq : (∫ u in (s₁ - T)..s₁, fm u) - ∫ u in (r - T)..r, fm u =
          (∫ u in (s₁ - T)..(r - T), fm u) - ∫ u in s₁..r, fm u := by
        have ha1 := intervalIntegral.integral_add_adjacent_intervals
          (hfm_cont.intervalIntegrable (μ := volume) (s₁ - T) s₁)
          (hfm_cont.intervalIntegrable (μ := volume) s₁ r)
        have ha2 := intervalIntegral.integral_add_adjacent_intervals
          (hfm_cont.intervalIntegrable (μ := volume) (s₁ - T) (r - T))
          (hfm_cont.intervalIntegrable (μ := volume) (r - T) r)
        exact sub_eq_sub_iff_add_eq_add.mpr (ha1.trans ha2.symm)
      have hW_eq : W_m m s₁ - W_m m r = (ω / (2 * Real.pi)) •
          ((∫ u in (s₁ - T)..(r - T), fm u) - ∫ u in s₁..r, fm u) := by
        simp only [W_m, gradEstWindowAvg_apply]
        rw [← smul_sub, hint_eq]
      have h1 : ‖∫ u in (s₁ - T)..(r - T), fm u‖ ≤ B * (r - s₁) := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₁ - T)
          (b := r - T) (f := fm) (C := B) fun u hu ↦ by
            rw [uIoc_of_le (by linarith)] at hu
            exact hf_bd m u (by linarith [hu.2, hT, hr_le])
        simpa only [show |(r - T) - (s₁ - T)| = r - s₁ by
          rw [show (r - T) - (s₁ - T) = r - s₁ by ring, abs_of_nonneg (sub_nonneg.mpr hs₁_le)]]
          using hbd
      have h2 : ‖∫ u in s₁..r, fm u‖ ≤ B * (r - s₁) := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₁) (b := r)
          (f := fm) (C := B) fun u hu ↦ by
            rw [uIoc_of_le hs₁_le] at hu
            exact hf_bd m u (hu.2.trans hr_le)
        simpa only [abs_of_nonneg (sub_nonneg.mpr hs₁_le)] using hbd
      rw [hW_eq, norm_smul, Real.norm_of_nonneg (div_pos hω Real.two_pi_pos).le]
      calc (ω / (2 * Real.pi)) * ‖(∫ u in (s₁ - T)..(r - T), fm u) - ∫ u in s₁..r, fm u‖
          ≤ (ω / (2 * Real.pi)) * (‖∫ u in (s₁ - T)..(r - T), fm u‖ + ‖∫ u in s₁..r, fm u‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (div_pos hω Real.two_pi_pos).le
        _ ≤ (ω / (2 * Real.pi)) * (B * (r - s₁) + B * (r - s₁)) := by gcongr
        _ ≤ (ω / (2 * Real.pi)) * (B * hm + B * hm) := by gcongr
        _ ≤ (ω / (2 * Real.pi)) * (B * (1 / ((m : ℝ) + 1)) + B * (1 / ((m : ℝ) + 1))) := by gcongr
        _ = (ω / (2 * Real.pi)) * (2 * B) * (1 / ((m : ℝ) + 1)) := by ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd_m ?_)
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (ω / (2 * Real.pi)) * (2 * B))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hv_lim : ∀ r ∈ Icc (t₀ - δ) (t₀ + δ),
      Tendsto (fun m ↦ v (d m) r) atTop (𝓝 (K.toEuclideanLin (unitVectorPhi (W r)))) := by
    intro r hr
    have hw_lim : Tendsto (fun m ↦ W_m m ((Nat.floor (r / h (d m)) : ℝ) * h (d m))) atTop
        (𝓝 (W r)) := by
      have h1 := (hshift_zero r hr).add (hWm_lim r hr)
      simpa only [sub_add_cancel, zero_add] using h1
    have hphi_cont : ContinuousAt (unitVectorPhi (n := n)) (W r) := by
      rw [unitVectorPhi_def]
      exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr (hW_ne r hr))).smul continuousAt_id
    exact (K.toEuclideanLin.toContinuousLinearMap.continuous.continuousAt.comp
      hphi_cont).tendsto.comp hw_lim
  have h_int_eq : ∀ u ∈ Icc (t₀ - δ) (t₀ + δ),
      thetaHat u = thetaHat (t₀ - δ) +
        ∫ r in (t₀ - δ)..u, K.toEuclideanLin (unitVectorPhi (W r)) := by
    intro u hu
    have hmeas : ∀ m, AEStronglyMeasurable (v (d m)) (volume.restrict (uIoc (t₀ - δ) u)) := by
      intro m
      obtain ⟨P, hP⟩ := exists_nat_gt ((M : ℝ) / h (d m))
      have hMP : (M : ℝ) < (P : ℝ) * h (d m) := (div_lt_iff₀ (hh (d m))).mp hP
      set S : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦
        ∑ j ∈ Finset.range P,
          (Ico ((j : ℝ) * h (d m)) (((j + 1 : ℕ) : ℝ) * h (d m))).indicator
            (fun _ ↦ v (d m) ((j : ℝ) * h (d m))) r
      have hS_sm : StronglyMeasurable S := Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
        stronglyMeasurable_const.indicator measurableSet_Ico
      refine hS_sm.aestronglyMeasurable.congr ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ ?_
      rw [uIoc_of_le hu.1] at hr
      have hr0 : 0 ≤ r := ht₀_sub_pos.le.trans (le_of_lt hr.1)
      have hrP : r < (P : ℝ) * h (d m) := lt_of_le_of_lt (le_trans hr.2 (hu.2.trans hM)) hMP
      have hflP : Nat.floor (r / h (d m)) < P :=
        (Nat.floor_lt (div_nonneg hr0 (hh (d m)).le)).mpr ((div_lt_iff₀ (hh (d m))).mpr hrP)
      have hmem : r ∈ Ico ((Nat.floor (r / h (d m)) : ℝ) * h (d m))
          (((Nat.floor (r / h (d m)) + 1 : ℕ) : ℝ) * h (d m)) :=
        ⟨(le_div_iff₀ (hh (d m))).mp (Nat.floor_le (div_nonneg hr0 (hh (d m)).le)),
          by simpa only [Nat.cast_add, Nat.cast_one] using
            (div_lt_iff₀ (hh (d m))).mp (Nat.lt_floor_add_one (r / h (d m)))⟩
      have hsum_eq : S r = v (d m) ((Nat.floor (r / h (d m)) : ℝ) * h (d m)) := by
        simp only [S]
        rw [Finset.sum_eq_single (Nat.floor (r / h (d m)))]
        · exact Set.indicator_of_mem hmem _
        · intro j _ hjne
          refine Set.indicator_of_notMem (fun hjmem ↦ hjne ?_) _
          exact ((Nat.floor_eq_iff (div_nonneg hr0 (hh (d m)).le)).mpr
            ⟨(le_div_iff₀ (hh (d m))).mpr hjmem.1,
              (div_lt_iff₀ (hh (d m))).mpr
                (by simpa [Nat.cast_add, Nat.cast_one] using hjmem.2)⟩).symm
        · intro hnot; exact absurd (Finset.mem_range.mpr hflP) hnot
      have hv_eq : v (d m) ((Nat.floor (r / h (d m)) : ℝ) * h (d m)) = v (d m) r := by
        simp only [v, mul_div_cancel_right₀ _ (hh (d m)).ne', Nat.floor_natCast]
      exact hsum_eq.trans hv_eq
    have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖K.toEuclideanLin.toContinuousLinearMap‖) (Eventually.of_forall hmeas)
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun r _ ↦
        (K.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (norm_unitVectorPhi_le_one _)))
      (intervalIntegrable_const) (Eventually.of_forall fun r hr ↦ by
        rw [uIoc_of_le hu.1] at hr
        exact hv_lim r ⟨hr.1.le, hr.2.trans hu.2⟩)
    have hlhs : Tendsto (fun m ↦ seq (d m) u - seq (d m) (t₀ - δ)) atTop
        (𝓝 (thetaHat u - thetaHat (t₀ - δ))) :=
      (hpt u (ht₀_sub_pos.le.trans hu.1)).sub (hpt (t₀ - δ) ht₀_sub_pos.le)
    have hcon : ∀ m, seq (d m) u - seq (d m) (t₀ - δ) = ∫ r in (t₀ - δ)..u, v (d m) r :=
      fun m ↦ (hseq (d m)).2.2.2 (t₀ - δ) u ht₀_sub_pos.le hu.1
    have heq := tendsto_nhds_unique hlhs (by simpa only [← hcon] using hdom)
    calc thetaHat u = thetaHat (t₀ - δ) + (thetaHat u - thetaHat (t₀ - δ)) := by abel
      _ = _ := by rw [heq]
  set g : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ K.toEuclideanLin (unitVectorPhi (W r))
  have hg_sm : StronglyMeasurable g := by
    have hphi : StronglyMeasurable (fun r ↦ unitVectorPhi (W r)) := by
      simp_rw [unitVectorPhi_def]
      exact (hW_cont.norm.stronglyMeasurable.inv₀).smul hW_cont.stronglyMeasurable
    exact K.toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable hphi
  have hg_int : IntervalIntegrable g volume (t₀ - δ) t₀ :=
    (intervalIntegrable_const (c := ‖K.toEuclideanLin.toContinuousLinearMap‖)).mono_fun'
      hg_sm.aestronglyMeasurable.restrict (Eventually.of_forall fun r ↦
        (K.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (norm_unitVectorPhi_le_one _)))
  have hg_cont : ContinuousAt g t₀ := by
    have hphi_cont : ContinuousAt (unitVectorPhi (n := n)) (W t₀) := by
      rw [unitVectorPhi_def]
      exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hw₀)).smul continuousAt_id
    exact K.toEuclideanLin.toContinuousLinearMap.continuous.continuousAt.comp
      (hphi_cont.comp hW_cont.continuousAt)
  have hprim : HasDerivAt (fun u ↦ thetaHat (t₀ - δ) + ∫ r in (t₀ - δ)..u, g r) (g t₀) t₀ :=
    (intervalIntegral.integral_hasDerivAt_right hg_int hg_sm.stronglyMeasurableAtFilter
      hg_cont).const_add (thetaHat (t₀ - δ))
  exact hprim.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) h_int_eq)

/-- **End-to-end closed-loop convergence for multivariable UVC extremum seeking**: under
`UVCLMICondition H μ X M L`, for any polytopic weight $\alpha$ in the unit simplex with
$H(\alpha) > 0$, any nonzero dither amplitudes $a$, non-resonant integer frequencies $k$, and decay
rate $\eta > 0$:
1. Every continuous trajectory $\tilde{\theta}_{\mathrm{av}}$ of the average system
   $\dot{\tilde{\theta}}_{\mathrm{av}} = K \phi(H(\alpha)\tilde{\theta}_{\mathrm{av}})$ converges to
   zero in finite time $T_r$ and satisfies $\|\tilde{\theta}_{\mathrm{av}}(t)\| \le
   \bar{\kappa}_{\mathrm{av}} e^{-\eta t}$.
2. There exist a threshold frequency $\omega_0 > 0$ and constants $\bar{\kappa}, \kappa_y,
   C_\omega, C_y \ge 0$ such that for every $\omega \ge \omega_0$, there exists a global Lipschitz
   trajectory $\hat{\theta}$ starting at $\theta_0$ solving the sliding-window closed-loop ODE away
   from $\hat{G}_{\mathrm{win}}(t) = 0$, and every such trajectory satisfies
   $\|\theta(t) - \theta^*\| \le \bar{\kappa} e^{-\eta t} + \|a\| + C_\omega / \omega$ and
   $|y(t) - Q^*| \le \kappa_y e^{-\eta t} + \tfrac{3}{2}\|H(\alpha)\|_{\mathrm{op}} \|a\|^2 +
   C_y / \omega^2$ for all $t \ge 0$. -/
theorem thm_1_end_to_end {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα : α ∈ unitSimplex N)
    (hHα : (polytopicHessian H α).PosDef) (qStar : ℝ)
    (thetaStar theta0 : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (k : Fin n → ℕ) (hk : IsNonResonantFreqs k) {η : ℝ} (hη : 0 < η) :
    let Hα := polytopicHessian H α
    let K := L * X⁻¹
    let aNorm : ℝ := Real.sqrt (∑ i, a i ^ 2)
    (∀ thetaTildeAv : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn thetaTildeAv (Ici 0) →
      (∀ t > 0, thetaTildeAv t ≠ 0 → HasDerivAt thetaTildeAv
        (K.toEuclideanLin (unitVectorPhi (Hα.toEuclideanLin (thetaTildeAv t)))) t) →
      let g0 := Hα.toEuclideanLin (thetaTildeAv 0)
      let T_r := (if g0 = 0 then 0 else lyapV X⁻¹ (zCoord g0)) /
        lambdaMin (uvcQ_posDef hLMI).isHermitian
      let kappaAv :=
        (lambdaMax (uvcP_posDef hLMI).isHermitian / lambdaMin (uvcP_posDef hLMI).isHermitian) *
          (lambdaMax hHα.isHermitian / lambdaMin hHα.isHermitian) *
          ‖thetaTildeAv 0‖ * Real.exp (η * T_r)
      0 ≤ T_r ∧ (∀ t ≥ T_r, thetaTildeAv t = 0) ∧
        0 ≤ kappaAv ∧ ∀ t ≥ 0, ‖thetaTildeAv t‖ ≤ kappaAv * Real.exp (-η * t)) ∧
    ∃ ω₀ > 0, ∃ kappaBar ≥ 0, ∃ kappaY ≥ 0, ∃ C_ω ≥ 0, ∃ C_y ≥ 0,
      ∀ ω ≥ ω₀,
        (∃ thetaHat : ℝ → EuclideanSpace ℝ (Fin n),
          thetaHat 0 = theta0 ∧ ContinuousOn thetaHat (Ici 0) ∧
          (∀ s t, 0 ≤ s → s ≤ t →
            ‖thetaHat t - thetaHat s‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * (t - s)) ∧
          (∀ t > 0, gradEstWindowAvg qStar thetaStar Hα thetaHat a k ω t ≠ 0 →
            HasDerivAt thetaHat (K.toEuclideanLin
              (unitVectorPhi (gradEstWindowAvg qStar thetaStar Hα thetaHat a k ω t))) t)) ∧
        (∀ thetaHat : ℝ → EuclideanSpace ℝ (Fin n),
          thetaHat 0 = theta0 →
          (∀ s t, 0 ≤ s → s ≤ t →
            ‖thetaHat t - thetaHat s‖ ≤ ‖K.toEuclideanLin.toContinuousLinearMap‖ * (t - s)) →
          (∀ t > 0, gradEstWindowAvg qStar thetaStar Hα thetaHat a k ω t ≠ 0 →
            HasDerivAt thetaHat (K.toEuclideanLin
              (unitVectorPhi (gradEstWindowAvg qStar thetaStar Hα thetaHat a k ω t))) t) →
          let theta := fun t ↦ thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t
          let y := fun t ↦ quadMap qStar thetaStar Hα (theta t)
          (∀ t ≥ 0, ‖theta t - thetaStar‖ ≤ kappaBar * Real.exp (-η * t) + aNorm + C_ω / ω) ∧
            (∀ t ≥ 0, |y t - qStar| ≤
              kappaY * Real.exp (-η * t) +
                ((3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖) * aNorm ^ 2 +
                C_y / ω ^ 2)) := by
  dsimp only
  refine ⟨fun thetaTildeAv hcont hode ↦ ?_, ?_⟩
  · obtain ⟨hTr, _, hreach⟩ := thm_1_avg_finite_time hLMI hα hHα hcont hode
    obtain ⟨hkappa, hexp⟩ := thm_1_avg_exp_decay hLMI hα hHα hcont hode hη
    exact ⟨hTr, hreach, hkappa, hexp⟩
  · obtain ⟨ω₀, hω₀, kappaBar, hkb, kappaY, hky, C_ω, hcω, C_y, hcy, hconv⟩ :=
      thm_1_practical_convergence hLMI hα hHα qStar thetaStar theta0 a ha k hk hη
    refine ⟨ω₀, hω₀, kappaBar, hkb, kappaY, hky, C_ω, hcω, C_y, hcy, fun ω hω ↦ ⟨?_, ?_⟩⟩
    · exact exists_filteredUVCESClosedLoopSol qStar thetaStar (polytopicHessian H α) (L * X⁻¹)
        a k (hω₀.trans_le hω) theta0
    · intro thetaHat h0 hlip hode
      exact hconv ω hω thetaHat h0 hlip hode

/-- Robust polytopic closed-loop convergence witness for the 2-dimensional numerical controller
`numK`, covering every Hessian `polytopicHessian numH α` with `α ∈ unitSimplex 2` and the exact
numerical plant parameters `(sec4QStar, sec4ThetaStar, sec4ThetaHat0, sec4A, sec4KFreq)`. -/
theorem sec4_polytopic_closedLoop_convergence {α : Fin 2 → ℝ} (hα : α ∈ unitSimplex 2) :
    let Hα := polytopicHessian numH α
    let aNorm : ℝ := Real.sqrt (∑ i, sec4A i ^ 2)
    ∃ ω₀ > 0, ∃ kappaBar ≥ 0, ∃ kappaY ≥ 0, ∃ C_ω ≥ 0, ∃ C_y ≥ 0,
      ∀ ω ≥ ω₀,
        (∃ thetaHat : ℝ → EuclideanSpace ℝ (Fin 2),
          thetaHat 0 = sec4ThetaHat0 ∧ ContinuousOn thetaHat (Ici 0) ∧
          (∀ s t, 0 ≤ s → s ≤ t →
            ‖thetaHat t - thetaHat s‖ ≤ ‖numK.toEuclideanLin.toContinuousLinearMap‖ * (t - s)) ∧
          (∀ t > 0, gradEstWindowAvg sec4QStar sec4ThetaStar Hα thetaHat sec4A sec4KFreq ω t ≠ 0 →
            HasDerivAt thetaHat (numK.toEuclideanLin (unitVectorPhi
              (gradEstWindowAvg sec4QStar sec4ThetaStar Hα thetaHat sec4A sec4KFreq ω t))) t)) ∧
        (∀ thetaHat : ℝ → EuclideanSpace ℝ (Fin 2),
          thetaHat 0 = sec4ThetaHat0 →
          (∀ s t, 0 ≤ s → s ≤ t →
            ‖thetaHat t - thetaHat s‖ ≤ ‖numK.toEuclideanLin.toContinuousLinearMap‖ * (t - s)) →
          (∀ t > 0, gradEstWindowAvg sec4QStar sec4ThetaStar Hα thetaHat sec4A sec4KFreq ω t ≠ 0 →
            HasDerivAt thetaHat (numK.toEuclideanLin (unitVectorPhi
              (gradEstWindowAvg sec4QStar sec4ThetaStar Hα thetaHat sec4A sec4KFreq ω t))) t) →
          let theta := fun t ↦ thetaHat t + ditherS sec4A (fun r ↦ (sec4KFreq r : ℝ) * ω) t
          let y := fun t ↦ quadMap sec4QStar sec4ThetaStar Hα (theta t)
          (∀ t ≥ 0, ‖theta t - sec4ThetaStar‖ ≤ kappaBar * Real.exp (-t) + aNorm + C_ω / ω) ∧
            (∀ t ≥ 0, |y t - sec4QStar| ≤
              kappaY * Real.exp (-t) +
                ((3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖) * aNorm ^ 2 +
                C_y / ω ^ 2)) := by
  have ha : ∀ i, sec4A i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [sec4A_def]
  have hmain := (thm_1_end_to_end numUVC_LMICondition hα (numH_polytopic_posDef hα)
    sec4QStar sec4ThetaStar sec4ThetaHat0 sec4A ha sec4KFreq isNonResonantFreqs_one_seven
    zero_lt_one).2
  simpa only [numL_mul_numX_inv, neg_one_mul] using hmain

/-- Closed-loop convergence witness on the nominal 2-dimensional benchmark plant
`(sec4QStar, sec4ThetaStar, sec4H0, sec4ThetaHat0, sec4A, sec4KFreq)` with `numK` (`α = (1/2, 1/2)`
in `numH`), directly contrasting with `sec4_unfiltered_trajectory_fails_to_converge`. -/
theorem sec4_closedLoop_convergence_witness :
    let aNorm : ℝ := Real.sqrt (∑ i, sec4A i ^ 2)
    ∃ ω₀ > 0, ∃ kappaBar ≥ 0, ∃ kappaY ≥ 0, ∃ C_ω ≥ 0, ∃ C_y ≥ 0,
      ∀ ω ≥ ω₀,
        (∃ thetaHat : ℝ → EuclideanSpace ℝ (Fin 2),
          thetaHat 0 = sec4ThetaHat0 ∧ ContinuousOn thetaHat (Ici 0) ∧
          (∀ s t, 0 ≤ s → s ≤ t →
            ‖thetaHat t - thetaHat s‖ ≤ ‖numK.toEuclideanLin.toContinuousLinearMap‖ * (t - s)) ∧
          (∀ t > 0,
            gradEstWindowAvg sec4QStar sec4ThetaStar sec4H0 thetaHat sec4A sec4KFreq ω t ≠ 0 →
            HasDerivAt thetaHat (numK.toEuclideanLin (unitVectorPhi
              (gradEstWindowAvg sec4QStar sec4ThetaStar sec4H0 thetaHat sec4A sec4KFreq ω t)))
              t)) ∧
        (∀ thetaHat : ℝ → EuclideanSpace ℝ (Fin 2),
          thetaHat 0 = sec4ThetaHat0 →
          (∀ s t, 0 ≤ s → s ≤ t →
            ‖thetaHat t - thetaHat s‖ ≤ ‖numK.toEuclideanLin.toContinuousLinearMap‖ * (t - s)) →
          (∀ t > 0,
            gradEstWindowAvg sec4QStar sec4ThetaStar sec4H0 thetaHat sec4A sec4KFreq ω t ≠ 0 →
            HasDerivAt thetaHat (numK.toEuclideanLin (unitVectorPhi
              (gradEstWindowAvg sec4QStar sec4ThetaStar sec4H0 thetaHat sec4A sec4KFreq ω t)))
              t) →
          let theta := fun t ↦ thetaHat t + ditherS sec4A (fun r ↦ (sec4KFreq r : ℝ) * ω) t
          let y := fun t ↦ quadMap sec4QStar sec4ThetaStar sec4H0 (theta t)
          (∀ t ≥ 0, ‖theta t - sec4ThetaStar‖ ≤ kappaBar * Real.exp (-t) + aNorm + C_ω / ω) ∧
            (∀ t ≥ 0, |y t - sec4QStar| ≤
              kappaY * Real.exp (-t) +
                ((3 / 2 : ℝ) * ‖sec4H0.toEuclideanLin.toContinuousLinearMap‖) * aNorm ^ 2 +
                C_y / ω ^ 2)) := by
  let α : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  have hα : α ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [α], by norm_num [α, Fin.sum_univ_two]⟩
  have hHα : polytopicHessian numH α = sec4H0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polytopicHessian_entry, α, numH_def, numH0_def, sec4H0_def, Fin.sum_univ_two] <;>
      norm_num
  simpa only [hHα] using sec4_polytopic_closedLoop_convergence hα

end ClosedLoopExistence

end Papers.arxiv_2504_07251
