module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin Castellano, Shijie Pan, Enrique
   Mallada, "Data-driven Acceleration of MPC with Guarantees", arXiv:2511.13588 (v2),
   https://arxiv.org/abs/2511.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13588.Performance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Counterexample for Proposition 3 Selection-Radius Erratum

Provides an explicit 5-point `(ε / L_f)`-cover counterexample (`prop3_counterexample`) on `[-1, 1]`
satisfying every standing paper assumption and Proposition 3 hypothesis (including both the
`(ε / L_f)`-cover condition and the `localFeasibilityRadius`-ball union condition), showing that
`nonparamPolicy` at `lam = 4` violates recursive feasibility without tightening the covering radius
by `(lam - L_J) / (lam + L_J)`.

## Source correspondence

- Proposition 3 (`main.tex:319-326`): `prop3_counterexample`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open PaperLib

namespace Papers.arxiv_2511_13588

section Erratum2Proposition3

private lemma p3_phi_bellman (x u : ℝ) (hcons : (2 * x + u) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    max 0 (2 * x + 1 / 7) ≤ |u - 1 / 2| + (1 / 8) * max 0 (2 * (2 * x + u) + 1 / 7) := by
  let y := 2 * x + u
  have hy_le : y ≤ 1 / 2 := hcons.2
  have h1 : 1 / 2 + 2 * x - y ≤ |u - 1 / 2| := by
    have heq : 1 / 2 + 2 * x - y = -(u - 1 / 2) := by dsimp [y]; ring
    rw [heq]
    exact neg_le_abs _
  have h2 : 2 * y + 1 / 7 ≤ max 0 (2 * y + 1 / 7) := le_max_right _ _
  have hid : (1 / 2 + 2 * x - y) + (1 / 8) * (2 * y + 1 / 7) =
      (2 * x + 1 / 7) + (3 / 4) * (1 / 2 - y) := by ring
  have h3 : 2 * x + 1 / 7 ≤ |u - 1 / 2| + (1 / 8) * max 0 (2 * y + 1 / 7) := by
    nlinarith
  exact max_le (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (le_max_left _ _))) h3

private lemma p3_exact_values :
    let f : ℝ → ℝ → ℝ := fun x u ↦ 2 * x + u
    let c : ℝ → ℝ → ℝ := fun _ u ↦ |u - 1 / 2|
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let U_set : Set ℝ := Set.Icc (-3 : ℝ) 3
    let J_0 := fun x ↦ (optCostInf f c (1 / 8) X U_set x).toReal
    let J_ε := fun x ↦ (conservativeCostInf f c (1 / 8) X U_set (1 / 2) x).toReal
    let π_ε : ℝ → ℝ := fun x ↦
      if x < -1 / 2 then -1 / 2 - 2 * x else if x ≤ 0 then 1 / 2 else 1 / 2 - 2 * x
    (∀ x ∈ X, conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≠ ⊤) ∧
      J_ε (-1) = 1 ∧ J_ε (-1 / 2) = 0 ∧ J_ε 0 = 1 / 7 ∧
      J_ε (1 / 2) = 8 / 7 ∧ J_ε 1 = 15 / 7 ∧
      IsValueLipschitz J_ε X 2 ∧
      IsShrunkFeasible f X U_set (1 / 2) ∧
      IsPerturbLipschitz J_ε J_0 X (1 / 2) 6 ∧
      IsStationaryBellman f c (1 / 8) X (erodedSet X (1 / 2)) U_set J_ε π_ε := by
  intro f c X U_set J_0 J_ε π_ε
  have her_iff : ∀ y : ℝ, y ∈ erodedSet X (1 / 2) ↔ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro y
    rw [mem_erodedSet_iff]
    constructor
    · intro hy
      have hm1 : y - 1 / 2 ∈ Metric.closedBall y (1 / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]; norm_num
      have hp1 : y + 1 / 2 ∈ Metric.closedBall y (1 / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]; norm_num
      exact ⟨by linarith [(hy hm1).1], by linarith [(hy hp1).2]⟩
    · intro hy z hz
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, abs_sub_le_iff] at hz
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsafe : ∀ x ∈ X, ∃ u : ℕ → ℝ,
      IsInfAdmissible f (erodedSet X (1 / 2)) U_set x u ∧
        trajCostInf f c (1 / 8) x u = ENNReal.ofReal |-2 * x - 1| := by
    intro x hx
    let u_safe : ℕ → ℝ := fun t ↦ if t = 0 then -1 / 2 - 2 * x else 1 / 2
    have hroll : ∀ s : ℕ, Dynamics.stateRollout (fun _ ↦ f) x u_safe (s + 1) = -1 / 2 := by
      intro s
      induction s with
      | zero =>
        rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
        dsimp [f, u_safe]; ring
      | succ k ih =>
        rw [Dynamics.stateRollout_succ, ih]
        have hu : u_safe (k + 1) = 1 / 2 := rfl
        rw [hu]
        dsimp [f]; ring
    have hadm : IsInfAdmissible f (erodedSet X (1 / 2)) U_set x u_safe := by
      rw [isInfAdmissible_iff]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · cases t with
        | zero =>
          dsimp [u_safe]
          exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        | succ k => simp [u_safe, U_set]; norm_num
      · rw [hroll t, her_iff]
        exact ⟨le_rfl, by norm_num⟩
    have hcost : trajCostInf f c (1 / 8) x u_safe = ENNReal.ofReal |-2 * x - 1| := by
      rw [trajCostInf_def, tsum_eq_single 0]
      · simp [c, u_safe]; ring_nf
      · intro b hb
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        simp [c, u_safe]
    exact ⟨u_safe, hadm, hcost⟩
  have hfin : ∀ x ∈ X, conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≠ ⊤ := by
    intro x hx
    obtain ⟨u, hadm, hcost⟩ := hsafe x hx
    have hle : conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≤ ENNReal.ofReal |-2 * x - 1| := by
      rw [conservativeCostInf_def, optCostInf_def]
      refine (sInf_le ?_).trans_eq hcost
      exact ⟨u, hadm, rfl⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hshrunk : IsShrunkFeasible f X U_set (1 / 2) := by
    rw [isShrunkFeasible_iff]
    exact ⟨by norm_num, fun x hx ↦ let ⟨u, hu, _⟩ := hsafe x hx; ⟨u, hu⟩⟩
  have hpert : IsPerturbLipschitz J_ε J_0 X (1 / 2) 6 := by
    rw [isPerturbLipschitz_iff]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    obtain ⟨u, hadm, hcost⟩ := hsafe x hx
    have hle_enn : conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≤ ENNReal.ofReal 3 := by
      have h1 : conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≤
          trajCostInf f c (1 / 8) x u := by
        rw [conservativeCostInf_def, optCostInf_def]
        exact sInf_le ⟨u, hadm, rfl⟩
      refine h1.trans ?_
      rw [hcost]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have hJ_le3 : J_ε x ≤ 3 := by
      simpa [J_ε] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    have hJ0_nn : 0 ≤ J_0 x := ENNReal.toReal_nonneg
    linarith
  have htsum_split : ∀ g : ℕ → ℝ≥0∞, (∑' t : ℕ, g t) = g 0 + ∑' k : ℕ, g (k + 1) := by
    intro g
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
    have hmono : Monotone fun n ↦ ∑ t ∈ Finset.range n, g t :=
      fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
    rw [← hmono.iSup_nat_add 1]
    simp_rw [Finset.sum_range_succ', add_comm (∑ _ ∈ _, _)]
    exact (ENNReal.add_iSup _).symm
  have hlipJ : IsValueLipschitz J_ε X 2 := by
    rw [isValueLipschitz_iff]
    refine ⟨by norm_num, fun x hx x' hx' ↦ ?_⟩
    have henn : conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≤
        conservativeCostInf f c (1 / 8) X U_set (1 / 2) x' +
          ENNReal.ofReal (2 * |x - x'|) := by
      rw [← tsub_le_iff_right]
      conv_rhs => rw [conservativeCostInf_def, optCostInf_def]
      refine le_sInf ?_
      rintro v ⟨u, hu, rfl⟩
      rw [tsub_le_iff_right]
      have hu' := isInfAdmissible_iff.mp hu
      have hx1_er : 2 * x' + u 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have h := hu'.2 0
        rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, her_iff] at h
        exact h
      let u' : ℕ → ℝ := fun t ↦ if t = 0 then (2 * x' + u 0) - 2 * x else u t
      have hroll : ∀ t : ℕ, Dynamics.stateRollout (fun _ ↦ f) x u' (t + 1) =
          Dynamics.stateRollout (fun _ ↦ f) x' u (t + 1) := by
        intro t
        induction t with
        | zero =>
          rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero,
            Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
          dsimp [f, u']
          ring
        | succ k ih =>
          rw [Dynamics.stateRollout_succ, ih, Dynamics.stateRollout_succ]
          rfl
      have hadm' : IsInfAdmissible f (erodedSet X (1 / 2)) U_set x u' := by
        rw [isInfAdmissible_iff]
        refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
        · cases t with
          | zero =>
            dsimp [u']
            exact ⟨by linarith [hx1_er.1, hx.2], by linarith [hx1_er.2, hx.1]⟩
          | succ k => exact hu'.1 (k + 1)
        · rw [hroll t]
          exact hu'.2 t
      have hcost' : trajCostInf f c (1 / 8) x u' ≤
          trajCostInf f c (1 / 8) x' u + ENNReal.ofReal (2 * |x - x'|) := by
        rw [trajCostInf_def, trajCostInf_def]
        conv_lhs => rw [htsum_split]
        conv_rhs => rw [htsum_split]
        have htail : (∑' k : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1) *
            c (Dynamics.stateRollout (fun _ ↦ f) x u' (k + 1)) (u' (k + 1)))) =
            ∑' k : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1) *
              c (Dynamics.stateRollout (fun _ ↦ f) x' u (k + 1)) (u (k + 1))) := by
          refine tsum_congr fun k ↦ ?_
          rw [hroll k]
          rfl
        have h0_le : |u' 0 - 1 / 2| ≤ |u 0 - 1 / 2| + 2 * |x - x'| := by
          have heq : u' 0 - 1 / 2 = (u 0 - 1 / 2) + 2 * (x' - x) := by dsimp [u']; ring
          rw [heq]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_sub_comm x' x, show |(2 : ℝ)| = 2 by norm_num]
        have h0_enn : ENNReal.ofReal ((1 / 8 : ℝ) ^ 0 *
            c (Dynamics.stateRollout (fun _ ↦ f) x u' 0) (u' 0)) ≤
            ENNReal.ofReal ((1 / 8 : ℝ) ^ 0 *
              c (Dynamics.stateRollout (fun _ ↦ f) x' u 0) (u 0)) +
              ENNReal.ofReal (2 * |x - x'|) := by
          simp only [pow_zero, one_mul, c]
          rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
          exact ENNReal.ofReal_le_ofReal h0_le
        rw [htail]
        calc
          ENNReal.ofReal ((1 / 8 : ℝ) ^ 0 *
              c (Dynamics.stateRollout (fun _ ↦ f) x u' 0) (u' 0)) +
              ∑' k : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1) *
                c (Dynamics.stateRollout (fun _ ↦ f) x' u (k + 1)) (u (k + 1)))
              ≤ (ENNReal.ofReal ((1 / 8 : ℝ) ^ 0 *
                  c (Dynamics.stateRollout (fun _ ↦ f) x' u 0) (u 0)) +
                  ENNReal.ofReal (2 * |x - x'|)) +
                  ∑' k : ℕ, ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1) *
                    c (Dynamics.stateRollout (fun _ ↦ f) x' u (k + 1)) (u (k + 1))) := by
                  gcongr
          _ = _ := by ac_rfl
      have hs : conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≤
          trajCostInf f c (1 / 8) x u' := by
        rw [conservativeCostInf_def, optCostInf_def]
        refine sInf_le ?_
        exact ⟨u', hadm', rfl⟩
      exact hs.trans hcost'
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin x' hx', ENNReal.ofReal_ne_top⟩) henn
    rw [ENNReal.toReal_add (hfin x' hx') ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hreal
    change J_ε x - J_ε x' ≤ 2 * ‖x - x'‖
    rw [Real.norm_eq_abs]
    linarith
  have hphi_lb : ∀ x ∈ X, ENNReal.ofReal (max 0 (2 * x + 1 / 7)) ≤
      conservativeCostInf f c (1 / 8) X U_set (1 / 2) x := by
    intro x _hx
    rw [conservativeCostInf_def, optCostInf_def]
    refine le_sInf ?_
    rintro v ⟨u, hu, rfl⟩
    have hu' := isInfAdmissible_iff.mp hu
    have hstep_sum : ∀ T : ℕ,
        max 0 (2 * x + 1 / 7) ≤
          (∑ t ∈ Finset.range T, (1 / 8 : ℝ) ^ t *
            |u t - 1 / 2|) +
            (1 / 8 : ℝ) ^ T *
              max 0 (2 * Dynamics.stateRollout (fun _ ↦ f) x u T + 1 / 7) := by
      intro T
      induction T with
      | zero => simp [Dynamics.stateRollout_zero]
      | succ T ih =>
        have hxT1 : Dynamics.stateRollout (fun _ ↦ f) x u (T + 1) ∈
            Set.Icc (-1 / 2 : ℝ) (1 / 2) := (her_iff _).mp (hu'.2 T)
        rw [Dynamics.stateRollout_succ] at hxT1 ⊢
        have hbell := p3_phi_bellman (Dynamics.stateRollout (fun _ ↦ f) x u T) (u T) hxT1
        have hmul := mul_le_mul_of_nonneg_left hbell
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) T)
        rw [Finset.sum_range_succ, pow_succ']
        linarith
    have htail_bd : ∀ k : ℕ,
        max 0 (2 * x + 1 / 7) - (1 / 8 : ℝ) ^ (k + 1) * (8 / 7) ≤
          ∑ t ∈ Finset.range (k + 1), (1 / 8 : ℝ) ^ t * |u t - 1 / 2| := by
      intro k
      have hx1 : Dynamics.stateRollout (fun _ ↦ f) x u (k + 1) ∈
          Set.Icc (-1 / 2 : ℝ) (1 / 2) := (her_iff _).mp (hu'.2 k)
      have hphi_le : max 0 (2 * Dynamics.stateRollout (fun _ ↦ f) x u (k + 1) + 1 / 7) ≤
          8 / 7 := max_le (by norm_num) (by linarith [hx1.2])
      have hpow_nn : 0 ≤ (1 / 8 : ℝ) ^ (k + 1) := by positivity
      have := hstep_sum (k + 1)
      nlinarith
    have henn_seq : ∀ k : ℕ,
        ENNReal.ofReal (max 0 (2 * x + 1 / 7) - (1 / 8 : ℝ) ^ (k + 1) * (8 / 7)) ≤
          trajCostInf f c (1 / 8) x u := by
      intro k
      have hsum_enn : (∑ t ∈ Finset.range (k + 1), ENNReal.ofReal ((1 / 8 : ℝ) ^ t *
          |u t - 1 / 2|)) =
          ENNReal.ofReal (∑ t ∈ Finset.range (k + 1), (1 / 8 : ℝ) ^ t * |u t - 1 / 2|) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro t _
        exact mul_nonneg (by positivity) (abs_nonneg _)
      calc
        ENNReal.ofReal (max 0 (2 * x + 1 / 7) - (1 / 8 : ℝ) ^ (k + 1) * (8 / 7))
            ≤ ENNReal.ofReal (∑ t ∈ Finset.range (k + 1), (1 / 8 : ℝ) ^ t * |u t - 1 / 2|) :=
              ENNReal.ofReal_le_ofReal (htail_bd k)
        _ = ∑ t ∈ Finset.range (k + 1), ENNReal.ofReal ((1 / 8 : ℝ) ^ t * |u t - 1 / 2|) :=
              hsum_enn.symm
        _ ≤ trajCostInf f c (1 / 8) x u := by
              rw [trajCostInf_def]
              exact sum_le_tsum (Finset.range (k + 1))
    have htend : Filter.Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (max 0 (2 * x + 1 / 7) - (1 / 8 : ℝ) ^ (k + 1) * (8 / 7)))
        Filter.atTop (nhds (ENNReal.ofReal (max 0 (2 * x + 1 / 7)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 8 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using (tendsto_const_nhds.sub (h0.mul_const (8 / 7 : ℝ)))
    exact le_of_tendsto' htend henn_seq
  have hpos_branch : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      conservativeCostInf f c (1 / 8) X U_set (1 / 2) x = ENNReal.ofReal (2 * x + 1 / 7) := by
    intro x hx0 hx1
    have hlb := hphi_lb x ⟨by linarith, hx1⟩
    rw [max_eq_right (by linarith)] at hlb
    refine le_antisymm ?_ hlb
    let u_pos : ℕ → ℝ := fun t ↦ if t = 0 then 1 / 2 - 2 * x else -1 / 2
    have hroll : ∀ s : ℕ, Dynamics.stateRollout (fun _ ↦ f) x u_pos (s + 1) = 1 / 2 := by
      intro s
      induction s with
      | zero =>
        rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
        dsimp [f, u_pos]; ring
      | succ k ih =>
        rw [Dynamics.stateRollout_succ, ih]
        have hu : u_pos (k + 1) = -1 / 2 := rfl
        rw [hu]
        dsimp [f]; ring
    have hadm : IsInfAdmissible f (erodedSet X (1 / 2)) U_set x u_pos := by
      rw [isInfAdmissible_iff]
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · cases t with
        | zero =>
          dsimp [u_pos]
          exact ⟨by linarith, by linarith⟩
        | succ k => simp [u_pos, U_set]; norm_num
      · rw [hroll t, her_iff]
        exact ⟨by norm_num, le_rfl⟩
    have hcost : trajCostInf f c (1 / 8) x u_pos = ENNReal.ofReal (2 * x + 1 / 7) := by
      have hreal_seq : ∀ t : ℕ, (1 / 8 : ℝ) ^ t *
          c (Dynamics.stateRollout (fun _ ↦ f) x u_pos t) (u_pos t) =
          if t = 0 then 2 * x else (1 / 8 : ℝ) ^ t := by
        intro t
        cases t with
        | zero =>
          simp only [pow_zero, one_mul, ↓reduceIte, c, u_pos]
          rw [show (1 / 2 - 2 * x - 1 / 2 : ℝ) = -(2 * x) by ring, abs_neg,
            abs_of_nonneg (by linarith)]
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, c, u_pos]
          rw [show (-1 / 2 - 1 / 2 : ℝ) = -1 by norm_num, abs_neg, abs_one, mul_one]
      have hcongr : ∀ t : ℕ, (1 / 8 : ℝ) ^ (t + 1) *
          c (Dynamics.stateRollout (fun _ ↦ f) x u_pos (t + 1)) (u_pos (t + 1)) =
          (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ t := by
        intro t
        rw [hreal_seq (t + 1)]
        simp [pow_succ']
      have hsum_real : Summable fun t : ℕ ↦ (1 / 8 : ℝ) ^ t *
          c (Dynamics.stateRollout (fun _ ↦ f) x u_pos t) (u_pos t) := by
        rw [← summable_nat_add_iff 1]
        simp_rw [hcongr]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8)
      have htsum_eq : (∑' t : ℕ, (1 / 8 : ℝ) ^ t *
          c (Dynamics.stateRollout (fun _ ↦ f) x u_pos t) (u_pos t)) = 2 * x + 1 / 7 := by
        have hsplit := hsum_real.tsum_eq_zero_add
        have htail : (∑' t : ℕ, (1 / 8 : ℝ) ^ (t + 1) *
            c (Dynamics.stateRollout (fun _ ↦ f) x u_pos (t + 1)) (u_pos (t + 1))) = 1 / 7 := by
          simp_rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
            (by norm_num : (1 / 8 : ℝ) < 1)]
          norm_num
        rw [hsplit, htail, hreal_seq 0]
        norm_num
      rw [trajCostInf_def, ← ENNReal.ofReal_tsum_of_nonneg
        (fun t ↦ mul_nonneg (by positivity) (abs_nonneg _)) hsum_real, htsum_eq]
    rw [conservativeCostInf_def, optCostInf_def]
    refine (sInf_le ?_).trans_eq hcost
    exact ⟨u_pos, hadm, rfl⟩
  have hneg_branch : ∀ x : ℝ, -1 ≤ x → x ≤ -1 / 2 →
      conservativeCostInf f c (1 / 8) X U_set (1 / 2) x = ENNReal.ofReal (-2 * x - 1) := by
    intro x hx1 hx2
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hadm, hcost⟩ := hsafe x ⟨hx1, by linarith⟩
      have h1 : conservativeCostInf f c (1 / 8) X U_set (1 / 2) x ≤
          trajCostInf f c (1 / 8) x u := by
        rw [conservativeCostInf_def, optCostInf_def]
        exact sInf_le ⟨u, hadm, rfl⟩
      refine h1.trans ?_
      rw [hcost, abs_of_nonneg (by linarith)]
    · rw [conservativeCostInf_def, optCostInf_def]
      refine le_sInf ?_
      rintro v ⟨u, hu, rfl⟩
      have hx1_er : 2 * x + u 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have h := (isInfAdmissible_iff.mp hu).2 0
        rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, her_iff] at h
        exact h
      have hu0 : -2 * x - 1 ≤ |u 0 - 1 / 2| :=
        (by linarith [hx1_er.1] : -2 * x - 1 ≤ u 0 - 1 / 2).trans (le_abs_self _)
      rw [trajCostInf_def]
      have hterm0 : ENNReal.ofReal (-2 * x - 1) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ 0 *
          c (Dynamics.stateRollout (fun _ ↦ f) x u 0) (u 0)) := by
        simp only [pow_zero, one_mul, c]
        exact ENNReal.ofReal_le_ofReal hu0
      exact hterm0.trans (le_tsum (fun t : ℕ ↦ ENNReal.ofReal ((1 / 8 : ℝ) ^ t *
        c (Dynamics.stateRollout (fun _ ↦ f) x u t) (u t))) 0)
  have hJm1 : J_ε (-1) = 1 := by
    dsimp [J_ε]
    rw [hneg_branch (-1) le_rfl (by norm_num)]
    norm_num
  have hJmh : J_ε (-1 / 2) = 0 := by
    dsimp [J_ε]
    rw [hneg_branch (-1 / 2) (by norm_num) le_rfl]
    norm_num
  have hJ0 : J_ε 0 = 1 / 7 := by
    dsimp [J_ε]
    rw [hpos_branch 0 le_rfl (by norm_num)]
    norm_num
  have hJh : J_ε (1 / 2) = 8 / 7 := by
    dsimp [J_ε]
    rw [hpos_branch (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  have hJ1 : J_ε 1 = 15 / 7 := by
    dsimp [J_ε]
    rw [hpos_branch 1 (by norm_num) le_rfl]
    norm_num
  have hbell : IsStationaryBellman f c (1 / 8) X (erodedSet X (1 / 2)) U_set J_ε π_ε := by
    rw [isStationaryBellman_iff]
    intro x hx
    by_cases hlt : x < -1 / 2
    · have hpi : π_ε x = -1 / 2 - 2 * x := by simp [π_ε, hlt]
      rw [hpi]
      refine ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩,
        (her_iff _).mpr ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩, ?_⟩
      have heq_f : f x (-1 / 2 - 2 * x) = -1 / 2 := by dsimp [f]; ring
      rw [heq_f, hJmh]
      dsimp [J_ε, c]
      rw [hneg_branch x hx.1 hlt.le, ENNReal.toReal_ofReal (by linarith),
        show (-1 / 2 - 2 * x - 1 / 2 : ℝ) = -2 * x - 1 by ring, abs_of_nonneg (by linarith)]
      ring
    · by_cases hle : x ≤ 0
      · have hpi : π_ε x = 1 / 2 := by simp [π_ε, hlt, hle]
        rw [hpi]
        have hx_lo : -1 / 2 ≤ x := le_of_not_gt hlt
        have hfx_er : f x (1 / 2) ∈ erodedSet X (1 / 2) :=
          (her_iff _).mpr ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
        have hfx_X : f x (1 / 2) ∈ X := erodedSet_subset X (by norm_num) hfx_er
        refine ⟨⟨by norm_num, by norm_num⟩, hfx_er, ?_⟩
        have hbell_ub : J_ε x ≤ c x (1 / 2) + (1 / 8) * J_ε (f x (1 / 2)) := by
          have h1 := optCostInf_le_bellman (f := f) (c := c) (γ := 1 / 8)
            (S := erodedSet X (1 / 2)) (U_set := U_set) (x₀ := x) (u₀ := 1 / 2)
            (by norm_num) ⟨by norm_num, by norm_num⟩ hfx_er
          rw [← conservativeCostInf_def, ← conservativeCostInf_def] at h1
          have hc0 : c x (1 / 2) = 0 := by simp [c]
          rw [hc0, ENNReal.ofReal_zero, zero_add] at h1
          have hreal := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (f x (1 / 2)) hfx_X)) h1
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
          dsimp [J_ε]
          linarith [hc0]
        have hbell_lb : (1 / 8) * J_ε (f x (1 / 2)) ≤ J_ε x := by
          have henn_lb : ENNReal.ofReal ((1 / 8 : ℝ) * J_ε (f x (1 / 2))) ≤
              conservativeCostInf f c (1 / 8) X U_set (1 / 2) x := by
            rw [conservativeCostInf_def, optCostInf_def]
            refine le_sInf ?_
            rintro v ⟨u, hu, rfl⟩
            have hu' := isInfAdmissible_iff.mp hu
            let y := f x (u 0)
            have hy_er : y ∈ erodedSet X (1 / 2) := by
              have h := hu'.2 0
              rwa [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero] at h
            have hy_X : y ∈ X := erodedSet_subset X (by norm_num) hy_er
            let u_tail : ℕ → ℝ := fun t ↦ u (t + 1)
            have hroll_tail : ∀ t : ℕ, Dynamics.stateRollout (fun _ ↦ f) x u (t + 1) =
                Dynamics.stateRollout (fun _ ↦ f) y u_tail t := by
              intro t
              induction t with
              | zero =>
                rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero,
                  Dynamics.stateRollout_zero]
              | succ k ih =>
                rw [Dynamics.stateRollout_succ, ih, Dynamics.stateRollout_succ]
            have hadm_tail : IsInfAdmissible f (erodedSet X (1 / 2)) U_set y u_tail := by
              rw [isInfAdmissible_iff]
              refine ⟨fun t ↦ hu'.1 (t + 1), fun t ↦ ?_⟩
              rw [← hroll_tail (t + 1)]
              exact hu'.2 (t + 1)
            have hJy_le : ENNReal.ofReal (J_ε y) ≤ trajCostInf f c (1 / 8) y u_tail := by
              dsimp [J_ε]
              rw [ENNReal.ofReal_toReal (hfin y hy_X), conservativeCostInf_def, optCostInf_def]
              refine sInf_le ?_
              exact ⟨u_tail, hadm_tail, rfl⟩
            have hsplit : trajCostInf f c (1 / 8) x u = ENNReal.ofReal |u 0 - 1 / 2| +
                ENNReal.ofReal (1 / 8) * trajCostInf f c (1 / 8) y u_tail := by
              let g : ℕ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((1 / 8 : ℝ) ^ t *
                c (Dynamics.stateRollout (fun _ ↦ f) x u t) (u t))
              rw [trajCostInf_def]
              change ∑' t : ℕ, g t = _
              rw [htsum_split g]
              have hg0 : g 0 = ENNReal.ofReal |u 0 - 1 / 2| := by simp [g, c]
              have htail : (∑' t : ℕ, g (t + 1)) =
                  ENNReal.ofReal (1 / 8) * trajCostInf f c (1 / 8) y u_tail := by
                rw [trajCostInf_def, ← ENNReal.tsum_mul_left]
                refine tsum_congr fun t ↦ ?_
                change ENNReal.ofReal ((1 / 8 : ℝ) ^ (t + 1) *
                    c (Dynamics.stateRollout (fun _ ↦ f) x u (t + 1)) (u (t + 1))) = _
                rw [hroll_tail t, pow_succ', mul_assoc, ENNReal.ofReal_mul (by norm_num)]
              rw [hg0, htail]
            have hlip_diff : J_ε (f x (1 / 2)) - J_ε y ≤ 2 * |u 0 - 1 / 2| := by
              have h1 := (isValueLipschitz_iff.mp hlipJ).2 (f x (1 / 2)) hfx_X y hy_X
              have hdist : ‖f x (1 / 2) - y‖ = |u 0 - 1 / 2| := by
                rw [Real.norm_eq_abs]
                dsimp [y, f]
                rw [show (2 * x + 1 / 2 - (2 * x + u 0) : ℝ) = -(u 0 - 1 / 2) by ring, abs_neg]
              linarith
            have hreal_ineq : (1 / 8 : ℝ) * J_ε (f x (1 / 2)) ≤
                |u 0 - 1 / 2| + (1 / 8) * J_ε y := by
              linarith [abs_nonneg (u 0 - 1 / 2)]
            calc
              ENNReal.ofReal ((1 / 8 : ℝ) * J_ε (f x (1 / 2)))
                  ≤ ENNReal.ofReal (|u 0 - 1 / 2| + (1 / 8) * J_ε y) :=
                    ENNReal.ofReal_le_ofReal hreal_ineq
              _ = ENNReal.ofReal |u 0 - 1 / 2| +
                    ENNReal.ofReal (1 / 8) * ENNReal.ofReal (J_ε y) := by
                    rw [ENNReal.ofReal_add (abs_nonneg _)
                      (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),
                      ENNReal.ofReal_mul (by norm_num)]
              _ ≤ ENNReal.ofReal |u 0 - 1 / 2| +
                    ENNReal.ofReal (1 / 8) * trajCostInf f c (1 / 8) y u_tail := by
                    gcongr
              _ = trajCostInf f c (1 / 8) x u := hsplit.symm
          have hreal := ENNReal.toReal_mono (hfin x hx) henn_lb
          rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)] at hreal
          exact hreal
        have hc0 : c x (1 / 2) = 0 := by simp [c]
        linarith
      · have hx_pos : 0 < x := lt_of_not_ge hle
        have hpi : π_ε x = 1 / 2 - 2 * x := by simp [π_ε, hlt, hle]
        rw [hpi]
        refine ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩,
          (her_iff _).mpr ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩, ?_⟩
        have heq_f : f x (1 / 2 - 2 * x) = 1 / 2 := by dsimp [f]; ring
        rw [heq_f, hJh]
        dsimp [J_ε, c]
        rw [hpos_branch x hx_pos.le hx.2, ENNReal.toReal_ofReal (by linarith),
          show (1 / 2 - 2 * x - 1 / 2 : ℝ) = -(2 * x) by ring, abs_neg,
          abs_of_pos (by linarith)]
        ring
  exact ⟨hfin, hJm1, hJmh, hJ0, hJh, hJ1, hlipJ, hshrunk, hpert, hbell⟩

/-- **Selection-radius counterexample for regularized nonparametric lookup**:
on `X = [-1, 1]`, `U_set = [-3, 3]`, `f(x, u) = 2x + u`, `c(x, u) = |u - 1/2|`, `γ = 1/8`,
`ε = 1/2`, with 5-point `(ε / L_f) = (1/4)`-cover `xD = ![-1, -1/2, 0, 1/2, 1]` and consistent
conservative optimal tuples `jD = J_ε ∘ xD`, all standing assumptions (`IsCompact`,
`IsEquilibriumOrigin`, `IsLipschitzDynamics`, `IsShrunkFeasible`, `IsStationaryBellman`,
`IsPerturbLipschitz`, `IsValueLipschitz`, `IsDatasetConsistent`, trajectory closure,
`(ε / L_f)`-cover, and Theorem 1's `λ` bound `((1 + γ L_f) / (1 - γ L_f)) * L_J ≤ 4`) hold, yet
at `lam = 4`, `nonparamPolicy xD uD jD 4` is not recursively feasible
(`f(1/3, π(1/3)) = 7/6 ∉ X`). -/
theorem prop3_counterexample :
    let f : ℝ → ℝ → ℝ := fun x u ↦ 2 * x + u
    let c : ℝ → ℝ → ℝ := fun _ u ↦ |u - 1 / 2|
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let U_set : Set ℝ := Set.Icc (-3 : ℝ) 3
    let J_0 := fun x ↦ (optCostInf f c (1 / 8) X U_set x).toReal
    let J_ε := fun x ↦ (conservativeCostInf f c (1 / 8) X U_set (1 / 2) x).toReal
    let π_ε : ℝ → ℝ := fun x ↦
      if x < -1 / 2 then -1 / 2 - 2 * x else if x ≤ 0 then 1 / 2 else 1 / 2 - 2 * x
    let xD : Fin 5 → ℝ := fun i ↦ match i with
      | 0 => -1 | 1 => -1 / 2 | 2 => 0 | 3 => 1 / 2 | 4 => 1
    let uD : Fin 5 → ℝ := fun i ↦ match i with
      | 0 => 3 / 2 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => -1 / 2 | 4 => -3 / 2
    let jD : Fin 5 → ℝ := fun i ↦ J_ε (xD i)
    IsCompact X ∧ IsCompact U_set ∧
      (∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u) ∧
      IsEquilibriumOrigin f X U_set ∧
      IsLipschitzDynamics f X U_set 2 1 ∧
      IsShrunkFeasible f X U_set (1 / 2) ∧
      IsStationaryBellman f c (1 / 8) X (erodedSet X (1 / 2)) U_set J_ε π_ε ∧
      IsPerturbLipschitz J_ε J_0 X (1 / 2) 6 ∧
      IsValueLipschitz J_ε X 2 ∧
      ((1 + (1 / 8 : ℝ) * 2) / (1 - (1 / 8 : ℝ) * 2)) * 2 ≤ 4 ∧
      IsDatasetConsistent f c (1 / 8) X U_set (1 / 2) J_ε xD uD jD ∧
      (∀ i : Fin 5, ∃ j : Fin 5, xD j = f (xD i) (uD i)) ∧
      Metric.IsCover (Real.toNNReal ((1 / 2 : ℝ) / 2)) X (Set.range xD) ∧
      (∀ x ∈ X, ∃ i : Fin 5,
        x ∈ Metric.closedBall (xD i) (localFeasibilityRadius f X 2 (xD i) (uD i))) ∧
      ¬ IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD 4) := by
  intro f c X U_set J_0 J_ε π_ε xD uD jD
  obtain ⟨_, hJm1, hJmh, hJ0, hJh, hJ1, hlipJ, hshrunk, hpert, hbell⟩ := p3_exact_values
  change J_ε (-1) = 1 at hJm1
  change J_ε (-1 / 2) = 0 at hJmh
  change J_ε 0 = 1 / 7 at hJ0
  change J_ε (1 / 2) = 8 / 7 at hJh
  change J_ε 1 = 15 / 7 at hJ1
  have hjD_val : jD 0 = 1 ∧ jD 1 = 0 ∧ jD 2 = 1 / 7 ∧ jD 3 = 8 / 7 ∧ jD 4 = 15 / 7 :=
    ⟨hJm1, hJmh, hJ0, hJh, hJ1⟩
  have hdata : IsDatasetConsistent f c (1 / 8) X U_set (1 / 2) J_ε xD uD jD := by
    rw [isDatasetConsistent_iff]
    intro i
    have hx_mem : xD i ∈ X := by fin_cases i <;> exact ⟨by norm_num [xD], by norm_num [xD]⟩
    have hu_mem : uD i ∈ U_set := by fin_cases i <;> exact ⟨by norm_num [uD], by norm_num [uD]⟩
    have hfx_er : f (xD i) (uD i) ∈ erodedSet X (1 / 2) := by
      rw [mem_erodedSet_iff]
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, abs_sub_le_iff] at hy
      fin_cases i <;> exact ⟨by dsimp [f, xD, uD] at hy ⊢; linarith,
        by dsimp [f, xD, uD] at hy ⊢; linarith⟩
    refine ⟨hx_mem, hu_mem, hfx_er, rfl, ?_⟩
    fin_cases i
    · dsimp [jD, xD, uD, f, c]
      rw [show (2 * (-1 : ℝ) + 3 / 2 : ℝ) = -1 / 2 by norm_num, hJm1, hJmh]; norm_num
    · dsimp [jD, xD, uD, f, c]
      rw [show (2 * (-1 / 2 : ℝ) + 1 / 2 : ℝ) = -1 / 2 by norm_num, hJmh]; norm_num
    · dsimp [jD, xD, uD, f, c]
      rw [show (2 * (0 : ℝ) + 1 / 2 : ℝ) = 1 / 2 by norm_num, hJ0, hJh]; norm_num
    · dsimp [jD, xD, uD, f, c]
      rw [show (2 * (1 / 2 : ℝ) + -1 / 2 : ℝ) = 1 / 2 by norm_num, hJh]; norm_num
    · dsimp [jD, xD, uD, f, c]
      rw [show (2 * (1 : ℝ) + -3 / 2 : ℝ) = 1 / 2 by norm_num, hJ1, hJh]; norm_num
  have htraj : ∀ i : Fin 5, ∃ j : Fin 5, xD j = f (xD i) (uD i) := by
    intro i
    fin_cases i
    · exact ⟨1, by norm_num [f, xD, uD]⟩
    · exact ⟨1, by norm_num [f, xD, uD]⟩
    · exact ⟨3, by norm_num [f, xD, uD]⟩
    · exact ⟨3, by norm_num [f, xD, uD]⟩
    · exact ⟨3, by norm_num [f, xD, uD]⟩
  have hcov : Metric.IsCover (Real.toNNReal ((1 / 2 : ℝ) / 2)) X (Set.range xD) := by
    intro x hx
    have hpick : ∃ i : Fin 5, |x - xD i| ≤ 1 / 4 := by
      by_cases h1 : x ≤ -3 / 4
      · exact ⟨0, abs_le.mpr ⟨by linarith [hx.1], by linarith⟩⟩
      · by_cases h2 : x ≤ -1 / 4
        · exact ⟨1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · by_cases h3 : x ≤ 1 / 4
          · exact ⟨2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · by_cases h4 : x ≤ 3 / 4
            · exact ⟨3, abs_le.mpr ⟨by linarith, by linarith⟩⟩
            · exact ⟨4, abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩⟩
    obtain ⟨i, hi⟩ := hpick
    refine ⟨xD i, ⟨i, rfl⟩, ?_⟩
    change edist x (xD i) ≤ _
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, Real.norm_eq_abs]
    exact hi.trans (by norm_num)
  have hcov_loc : ∀ x ∈ X, ∃ i : Fin 5,
      x ∈ Metric.closedBall (xD i) (localFeasibilityRadius f X 2 (xD i) (uD i)) := by
    intro x hx
    obtain ⟨y, ⟨i, rfl⟩, hxy⟩ := hcov hx
    have hXne : X ≠ Set.univ := by
      intro huniv
      have : (2 : ℝ) ∈ X := huniv ▸ Set.mem_univ _
      norm_num [X] at this
    have hcons_i : IsOneStepFeasibleConservative f X U_set (1 / 2) (xD i) (uD i) := by
      have hdi := (isDatasetConsistent_iff.mp hdata) i
      exact isOneStepFeasibleConservative_iff.mpr ⟨hdi.1, hdi.2.1, hdi.2.2.1⟩
    have hrad := eps_div_le_localFeasibilityRadius (L_f := 2) (by norm_num) (by norm_num)
      hXne hcons_i
    have hdist : dist x (xD i) ≤ (1 / 2 : ℝ) / 2 := by
      have h1 : dist x (xD i) ≤ (((1 / 2 : ℝ) / 2).toNNReal : ℝ) := by
        simpa [edist_dist] using hxy
      rwa [Real.coe_toNNReal _ (by norm_num)] at h1
    exact ⟨i, Metric.mem_closedBall.mpr (hdist.trans hrad)⟩
  refine ⟨isCompact_Icc, isCompact_Icc, fun _ _ _ _ ↦ abs_nonneg _, ?_, ?_, hshrunk, hbell,
    hpert, hlipJ, by norm_num, hdata, htraj, hcov, hcov_loc, ?_⟩
  · rw [isEquilibriumOrigin_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num [f]⟩
  · rw [isLipschitzDynamics_iff]
    refine ⟨by norm_num, by norm_num, fun x _ x' _ u _ u' _ ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsplit : f x u - f x' u' = 2 * (x - x') + (u - u') := by dsimp [f]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, one_mul])
  · intro hrec
    have hx_mem : (1 / 3 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
    have hfeas := isOneStepFeasible_iff.mp
      ((isRecursivelyFeasible_iff.mp hrec) (1 / 3) hx_mem)
    have hidx : nonparamIndex xD jD 4 (1 / 3) = 2 := by
      have hmin := nonparamIndex_le xD jD 4 (1 / 3) 2
      rw [hjD_val.2.2.1] at hmin
      dsimp [xD] at hmin
      rw [show |(1 / 3 - 0 : ℝ)| = 1 / 3 by norm_num] at hmin
      generalize hι : nonparamIndex xD jD 4 (1 / 3) = ι
      rw [hι] at hmin
      fin_cases ι
      · rw [hjD_val.1] at hmin; dsimp [xD] at hmin; norm_num at hmin
      · rw [hjD_val.2.1] at hmin; dsimp [xD] at hmin; norm_num at hmin
      · rfl
      · rw [hjD_val.2.2.2.1] at hmin; dsimp [xD] at hmin; norm_num at hmin
      · rw [hjD_val.2.2.2.2] at hmin; dsimp [xD] at hmin; norm_num at hmin
    have hpi : nonparamPolicy xD uD jD 4 (1 / 3) = 1 / 2 := by
      rw [nonparamPolicy_def, hidx]
    rw [hpi] at hfeas
    dsimp [f, X] at hfeas
    norm_num at hfeas

end Erratum2Proposition3

end Papers.arxiv_2511_13588
