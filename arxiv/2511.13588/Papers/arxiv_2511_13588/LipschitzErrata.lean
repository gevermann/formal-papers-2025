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
# Counterexamples for Proposition 1 and Theorem 1 Errata

Provides explicit counterexamples on canonical carriers witnessing the Lipschitz-related source
discrepancies documented in `README.md#formalization-notes`:

- `Papers.arxiv_2511_13588.prop1_counterexample`: state-constrained boundary jump showing
  Proposition 1 (`main.tex:265-270`) requires an invariance / feasibility-preservation assumption.
- `Papers.arxiv_2511_13588.thm1_counterexample`: trajectory-closed consistent dataset on
  `[-1, 1]` satisfying every standing assumption and stated Theorem 1 hypothesis (with `1`-Lipschitz
  stage cost `c(x, u) = |x - u|` violating `L_c + γ * L_J * L_f ≤ L_J`), where `jUb < policyCost`
  at `x = 1 / 3`.

## Source correspondence

- Proposition 1 (`main.tex:265-270`): `prop1_counterexample`.
- Theorem 1 (`main.tex:359-368`, proof step `main.tex:919`): `thm1_counterexample`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open PaperLib

namespace Papers.arxiv_2511_13588

section Erratum1Proposition1

private lemma p1_exact_values :
    let f : ℝ → ℝ → ℝ := fun x u ↦ (3 / 4 : ℝ) * x + (1 / 100 : ℝ) * u
    let c : ℝ → ℝ → ℝ := fun _ u ↦ |u|
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let U_set : Set ℝ := Set.Icc (-100 : ℝ) 100
    ∀ x ∈ X,
      conservativeCostInf f c (1 / 2) X U_set (1 / 2) x =
        ENNReal.ofReal (max 0 (75 * |x| - 50)) ∧
        optCostInf f c (1 / 2) X U_set x = 0 := by
  intro f c X U_set x hx
  have hx_bd : -1 ≤ x ∧ x ≤ 1 := hx
  let u_opt : ℕ → ℝ := fun t ↦ if t = 0 then
    (if 2 / 3 < x then 50 - 75 * x else if x < -2 / 3 then -50 - 75 * x else 0) else 0
  have hu0_mem : u_opt 0 ∈ U_set := by
    dsimp [u_opt]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hfx1_bd : f x (u_opt 0) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    dsimp [u_opt, f]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hadm_opt : IsInfAdmissible f (erodedSet X (1 / 2)) U_set x u_opt := by
    rw [isInfAdmissible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · cases t with
      | zero => exact hu0_mem
      | succ k => simp [u_opt, U_set]
    · have hbd : ∀ s : ℕ, Dynamics.stateRollout (fun _ ↦ f) x u_opt (s + 1) ∈
          Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        intro s
        induction s with
        | zero =>
          rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
          exact hfx1_bd
        | succ k ih =>
          have hstep : Dynamics.stateRollout (fun _ ↦ f) x u_opt ((k + 1) + 1) =
              f (Dynamics.stateRollout (fun _ ↦ f) x u_opt (k + 1)) (u_opt (k + 1)) :=
            Dynamics.stateRollout_succ _ _ _ (k + 1)
          have huk : u_opt (k + 1) = 0 := rfl
          rw [hstep, huk]
          have h1 : -1 / 2 ≤ Dynamics.stateRollout (fun _ ↦ f) x u_opt (k + 1) := ih.1
          have h2 : Dynamics.stateRollout (fun _ ↦ f) x u_opt (k + 1) ≤ 1 / 2 := ih.2
          change (3 / 4 : ℝ) * Dynamics.stateRollout (fun _ ↦ f) x u_opt (k + 1) +
            (1 / 100 : ℝ) * 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
          exact ⟨by linarith, by linarith⟩
      rw [mem_erodedSet_iff]
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, abs_sub_le_iff] at hy
      exact ⟨by linarith [(hbd t).1], by linarith [(hbd t).2]⟩
  have hu0_abs : |u_opt 0| = max 0 (75 * |x| - 50) := by
    dsimp [u_opt]
    split_ifs with h1 h2
    · have hax : |x| = x := abs_of_pos (by linarith)
      rw [hax, abs_of_neg (by linarith), max_eq_right (by linarith)]
      ring
    · have hax : |x| = -x := abs_of_neg (by linarith)
      rw [hax, abs_of_pos (by linarith), max_eq_right (by linarith)]
      ring
    · have ha : |x| ≤ 2 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_zero, max_eq_left (by linarith)]
  have hcost_opt : trajCostInf f c (1 / 2) x u_opt =
      ENNReal.ofReal (max 0 (75 * |x| - 50)) := by
    rw [trajCostInf_def, tsum_eq_single 0]
    · simp [c, hu0_abs]
    · intro b hb
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      simp [c, u_opt]
  have hlb : ENNReal.ofReal (max 0 (75 * |x| - 50)) ≤
      conservativeCostInf f c (1 / 2) X U_set (1 / 2) x := by
    rw [conservativeCostInf_def, optCostInf_def]
    refine le_sInf ?_
    rintro v ⟨u, hu, rfl⟩
    have hx1 := (isInfAdmissible_iff.mp hu).2 0
    rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, mem_erodedSet_iff] at hx1
    have hmem1 : f x (u 0) - 1 / 2 ∈ Metric.closedBall (f x (u 0)) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]; norm_num
    have hmem2 : f x (u 0) + 1 / 2 ∈ Metric.closedBall (f x (u 0)) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]; norm_num
    have hlo : -1 / 2 ≤ f x (u 0) := by linarith [(hx1 hmem1).1]
    have hhi : f x (u 0) ≤ 1 / 2 := by linarith [(hx1 hmem2).2]
    dsimp [f] at hlo hhi
    have hu_lb : max 0 (75 * |x| - 50) ≤ |u 0| := by
      refine max_le (abs_nonneg _) ?_
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
        have : 75 * x - 50 ≤ -(u 0) := by linarith
        exact this.trans (neg_le_abs (u 0))
      · rw [abs_of_nonpos hx0]
        linarith [le_abs_self (u 0)]
    rw [trajCostInf_def]
    have hterm0 : ENNReal.ofReal (max 0 (75 * |x| - 50)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ 0 *
        c (Dynamics.stateRollout (fun _ ↦ f) x u 0) (u 0)) := by
      simp only [pow_zero, one_mul, c]
      exact ENNReal.ofReal_le_ofReal hu_lb
    exact hterm0.trans (le_tsum (fun t : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ t *
      c (Dynamics.stateRollout (fun _ ↦ f) x u t) (u t))) 0)
  have hcons_eq : conservativeCostInf f c (1 / 2) X U_set (1 / 2) x =
      ENNReal.ofReal (max 0 (75 * |x| - 50)) := by
    refine le_antisymm ?_ hlb
    rw [conservativeCostInf_def, optCostInf_def]
    refine sInf_le ?_
    exact ⟨u_opt, hadm_opt, hcost_opt.symm⟩
  have hopt_eq : optCostInf f c (1 / 2) X U_set x = 0 := by
    rw [le_antisymm_iff]
    refine ⟨?_, zero_le⟩
    have hadm0 : IsInfAdmissible f X U_set x (fun _ ↦ 0) := by
      rw [isInfAdmissible_iff]
      refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
      have hbd : ∀ s : ℕ, Dynamics.stateRollout (fun _ ↦ f) x (fun _ ↦ 0) s ∈ X := by
        intro s
        induction s with
        | zero => rw [Dynamics.stateRollout_zero]; exact hx
        | succ k ih =>
          rw [Dynamics.stateRollout_succ]
          dsimp [f]
          exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
      exact hbd (t + 1)
    rw [optCostInf_def]
    have hadm0_mem : trajCostInf f c (1 / 2) x (fun _ ↦ 0) ∈
        {v | ∃ u, IsInfAdmissible f X U_set x u ∧ v = trajCostInf f c (1 / 2) x u} :=
      ⟨fun _ ↦ 0, hadm0, rfl⟩
    refine (sInf_le hadm0_mem).trans_eq ?_
    simp [trajCostInf_def, c]
  exact ⟨hcons_eq, hopt_eq⟩

/-- **Boundary-jump counterexample for conservative value Lipschitz continuity**:
on `X = [-1, 1]`, `U_set = [-100, 100]`, `f(x, u) = (3/4) x + (1/100) u`, `c(x, u) = |u|`,
`γ = 1/2`, `ε = 1/2`, all standing assumptions (`IsCompact`, `IsEquilibriumOrigin`,
`IsLipschitzDynamics`, `IsShrunkFeasible`, `IsStationaryBellman`, `IsPerturbLipschitz`,
`L_c`-Lipschitz `c` with `γ max{L_f, L_u} < 1`) hold without forward invariance of
`erodedSet X (1/2)`, yet `(conservativeCostInf ...).toReal` fails to be
`(L_c / (1 - γ max{L_f, L_u}))`-Lipschitz between `x = 1` and `x' = 2 / 3`. -/
theorem prop1_counterexample :
    let f : ℝ → ℝ → ℝ := fun x u ↦ (3 / 4 : ℝ) * x + (1 / 100 : ℝ) * u
    let c : ℝ → ℝ → ℝ := fun _ u ↦ |u|
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let U_set : Set ℝ := Set.Icc (-100 : ℝ) 100
    let J_0 := fun x ↦ (optCostInf f c (1 / 2) X U_set x).toReal
    let J_ε := fun x ↦ (conservativeCostInf f c (1 / 2) X U_set (1 / 2) x).toReal
    let π_ε : ℝ → ℝ := fun x ↦
      if 2 / 3 < x then 50 - 75 * x else if x < -2 / 3 then -50 - 75 * x else 0
    IsCompact X ∧ IsCompact U_set ∧
      (∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u) ∧
      IsEquilibriumOrigin f X U_set ∧
      IsLipschitzDynamics f X U_set (3 / 4) (1 / 100) ∧
      IsShrunkFeasible f X U_set (1 / 2) ∧
      IsStationaryBellman f c (1 / 2) X (erodedSet X (1 / 2)) U_set J_ε π_ε ∧
      IsPerturbLipschitz J_ε J_0 X (1 / 2) 50 ∧
      (∀ x ∈ X, ∀ x' ∈ X, ∀ u ∈ U_set, ∀ u' ∈ U_set,
        |c x u - c x' u'| ≤ 1 * (‖x - x'‖ + ‖u - u'‖)) ∧
      (1 / 2 : ℝ) * max (3 / 4) (1 / 100) < 1 ∧
      ¬ (∀ x₀ ∈ X, ∀ x₀' ∈ X, J_ε x₀ - J_ε x₀' ≤
        (1 / (1 - (1 / 2) * max (3 / 4) (1 / 100))) * ‖x₀ - x₀'‖) := by
  intro f c X U_set J_0 J_ε π_ε
  have hJ_formula : ∀ x ∈ X, J_ε x = max 0 (75 * |x| - 50) ∧ J_0 x = 0 := by
    intro x hx
    obtain ⟨hε, h0⟩ := p1_exact_values x hx
    dsimp [J_ε, J_0]
    rw [hε, h0, ENNReal.toReal_ofReal (le_max_left _ _), ENNReal.toReal_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨isCompact_Icc, isCompact_Icc, fun _ _ _ _ ↦ abs_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num, ?_⟩
  · rw [isEquilibriumOrigin_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num [f]⟩
  · rw [isLipschitzDynamics_iff]
    refine ⟨by norm_num, by norm_num, fun x _ x' _ u _ u' _ ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsplit : f x u - f x' u' = (3 / 4 : ℝ) * (x - x') + (1 / 100 : ℝ) * (u - u') := by
      dsimp [f]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, show |(3 / 4 : ℝ)| = 3 / 4 by norm_num,
        show |(1 / 100 : ℝ)| = 1 / 100 by norm_num])
  · rw [isShrunkFeasible_iff]
    refine ⟨by norm_num, fun x₀ hx₀ ↦ ⟨fun t ↦ if t = 0 then -75 * x₀ else 0, ?_⟩⟩
    rw [isInfAdmissible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · cases t with
      | zero =>
        simp only [↓reduceIte]
        exact ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
      | succ k => simp [U_set]
    · have hzero : ∀ s : ℕ, Dynamics.stateRollout (fun _ ↦ f) x₀
          (fun t ↦ if t = 0 then -75 * x₀ else 0) (s + 1) = 0 := by
        intro s
        induction s with
        | zero =>
          rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
          dsimp [f]; ring
        | succ s ih =>
          rw [Dynamics.stateRollout_succ, ih]
          dsimp [f]; norm_num
      rw [hzero t, mem_erodedSet_iff]
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy
      exact ⟨by linarith, by linarith⟩
  · rw [isStationaryBellman_iff]
    intro x hx
    have hu_mem : π_ε x ∈ U_set := by
      dsimp [π_ε]
      split_ifs <;> exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    have hfx_bd : f x (π_ε x) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      dsimp [π_ε, f]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hfx_er : f x (π_ε x) ∈ erodedSet X (1 / 2) := by
      rw [mem_erodedSet_iff]
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, abs_sub_le_iff] at hy
      exact ⟨by linarith [hfx_bd.1], by linarith [hfx_bd.2]⟩
    have hfx_X : f x (π_ε x) ∈ X := erodedSet_subset X (by norm_num) hfx_er
    have hJ_next : J_ε (f x (π_ε x)) = 0 := by
      rw [(hJ_formula (f x (π_ε x)) hfx_X).1]
      have hbd : |f x (π_ε x)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hfx_bd.1], by linarith [hfx_bd.2]⟩
      exact max_eq_left (by linarith)
    have hpi_abs : |π_ε x| = max 0 (75 * |x| - 50) := by
      dsimp [π_ε]
      split_ifs with h1 h2
      · rw [abs_of_pos (by linarith : 0 < x), abs_of_neg (by linarith : 50 - 75 * x < 0),
          max_eq_right (by linarith)]
        ring
      · rw [abs_of_neg (by linarith : x < 0), abs_of_pos (by linarith : 0 < -50 - 75 * x),
          max_eq_right (by linarith)]
        ring
      · have hax : |x| ≤ 2 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_zero, max_eq_left (by linarith)]
    refine ⟨hu_mem, hfx_er, ?_⟩
    rw [(hJ_formula x hx).1, hJ_next]
    dsimp [c]
    rw [hpi_abs]
    ring
  · rw [isPerturbLipschitz_iff]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    rw [(hJ_formula x hx).1, (hJ_formula x hx).2, sub_zero]
    have hax : |x| ≤ 1 := abs_le.mpr hx
    exact max_le (by norm_num) (by linarith)
  · intro x _ x' _ u _ u' _
    dsimp [c]
    linarith [abs_abs_sub_abs_le_abs_sub u u', abs_nonneg (x - x')]
  · intro hlip
    have hx1 : (1 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
    have hx2 : (2 / 3 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
    have hJ1 : J_ε 1 = 25 := by rw [(hJ_formula 1 hx1).1]; norm_num
    have hJ2 : J_ε (2 / 3) = 0 := by rw [(hJ_formula (2 / 3) hx2).1]; norm_num
    have hbound := hlip 1 hx1 (2 / 3) hx2
    rw [hJ1, hJ2, sub_zero, Real.norm_eq_abs] at hbound
    norm_num at hbound

end Erratum1Proposition1

section Erratum3Theorem1

/-- **Stage-cost Lipschitz counterexample for policy evaluation upper bound**:
on `X = [-1, 1]`, `U_set = [-1, 1]`, `f(x, u) = 0` (`L_f = 1/10`, `L_u = 1`), `c(x, u) = |x - u|`,
`γ = 1/2`, `ε = 1/2`, `J_ε ≡ 0` (`L_J = 1/100`), `lam = 1/2` (exceeding both
`((1 + γ L_f)/(1 - γ L_f)) L_J = 21/1900` and `L_J`), and trajectory-closed dataset
`{(0,0,0), (1,1,0), (-1,-1,0)}` forming a tightened `((lam - L_J)/(lam + L_J)) (ε / L_f)`-cover,
all standing assumptions and hypotheses of `recursivelyFeasible_nonparamPolicy_of_cover` hold,
yet at `x = 1 / 3 ∈ X`,
`policyCost f c (1/2) (nonparamPolicy xD uD jD (1/2)) (1/3) = 1/3 > 1/6 = jUb xD jD (1/2) (1/3)`.
-/
theorem thm1_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let c : ℝ → ℝ → ℝ := fun x u ↦ |x - u|
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let U_set : Set ℝ := Set.Icc (-1 : ℝ) 1
    let J_0 := fun x ↦ (optCostInf f c (1 / 2) X U_set x).toReal
    let J_ε := fun x ↦ (conservativeCostInf f c (1 / 2) X U_set (1 / 2) x).toReal
    let xD : Fin 3 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => -1
    let uD : Fin 3 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => -1
    let jD : Fin 3 → ℝ := fun i ↦ J_ε (xD i)
    let lam : ℝ := 1 / 2
    IsCompact X ∧ IsCompact U_set ∧
      (∀ x ∈ X, ∀ u ∈ U_set, 0 ≤ c x u) ∧
      IsEquilibriumOrigin f X U_set ∧
      IsLipschitzDynamics f X U_set (1 / 10) 1 ∧
      IsShrunkFeasible f X U_set (1 / 2) ∧
      IsStationaryBellman f c (1 / 2) X (erodedSet X (1 / 2)) U_set J_ε id ∧
      IsPerturbLipschitz J_ε J_0 X (1 / 2) 1 ∧
      IsValueLipschitz J_ε X (1 / 100) ∧
      (1 / 2 : ℝ) * (1 / 10) < 1 ∧
      ((1 + (1 / 2) * (1 / 10)) / (1 - (1 / 2) * (1 / 10))) * (1 / 100) ≤ lam ∧
      IsDatasetConsistent f c (1 / 2) X U_set (1 / 2) J_ε xD uD jD ∧
      (∀ i : Fin 3, ∃ j : Fin 3, xD j = f (xD i) (uD i)) ∧
      Metric.IsCover (Real.toNNReal (((lam - 1 / 100) / (lam + 1 / 100)) * ((1 / 2) / (1 / 10))))
        X (Set.range xD) ∧
      IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam) ∧
      (1 / 3 : ℝ) ∈ X ∧
      jUb xD jD lam (1 / 3) < policyCost f c (1 / 2) (nonparamPolicy xD uD jD lam) (1 / 3) := by
  intro f c X U_set J_0 J_ε xD uD jD lam
  have hadm_id : ∀ x ∈ X, IsInfAdmissible f (erodedSet X (1 / 2)) U_set x
      (fun t ↦ if t = 0 then x else 0) := by
    intro x hx
    rw [isInfAdmissible_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · cases t with
      | zero => exact hx
      | succ k => exact ⟨by norm_num, by norm_num⟩
    · have hx0 : Dynamics.stateRollout (fun _ ↦ f) x
          (fun t ↦ if t = 0 then x else 0) (t + 1) = 0 := by
        rw [Dynamics.stateRollout_succ]
      rw [hx0, mem_erodedSet_iff]
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy
      exact ⟨by linarith, by linarith⟩
  have hJ_zero : ∀ x ∈ X, J_ε x = 0 := by
    intro x hx
    have hcons0 : conservativeCostInf f c (1 / 2) X U_set (1 / 2) x = 0 := by
      rw [le_antisymm_iff]
      refine ⟨?_, zero_le⟩
      rw [conservativeCostInf_def, optCostInf_def]
      have hadm_mem : trajCostInf f c (1 / 2) x (fun t ↦ if t = 0 then x else 0) ∈
          {v | ∃ u, IsInfAdmissible f (erodedSet X (1 / 2)) U_set x u ∧
            v = trajCostInf f c (1 / 2) x u} :=
        ⟨fun t ↦ if t = 0 then x else 0, hadm_id x hx, rfl⟩
      refine (sInf_le hadm_mem).trans_eq ?_
      rw [trajCostInf_def, tsum_eq_single 0]
      · simp [c, Dynamics.stateRollout_zero]
      · intro b hb
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        rw [Dynamics.stateRollout_succ]
        simp [c, f]
    dsimp [J_ε]
    rw [hcons0, ENNReal.toReal_zero]
  have hxD_mem : ∀ i : Fin 3, xD i ∈ X := by
    intro i; fin_cases i <;> exact ⟨by norm_num [xD], by norm_num [xD]⟩
  have hjD_zero : ∀ i : Fin 3, jD i = 0 := fun i ↦ hJ_zero (xD i) (hxD_mem i)
  have hrec : IsRecursivelyFeasible f X U_set (nonparamPolicy xD uD jD lam) := by
    rw [isRecursivelyFeasible_iff]
    intro x hx
    rw [isOneStepFeasible_iff]
    refine ⟨hx, nonparamPolicy_mem (fun i ↦ ?_) jD lam x, ⟨by norm_num, by norm_num⟩⟩
    fin_cases i <;> exact ⟨by norm_num [uD], by norm_num [uD]⟩
  have hcov : Metric.IsCover
      (Real.toNNReal (((lam - 1 / 100) / (lam + 1 / 100)) * ((1 / 2) / (1 / 10))))
      X (Set.range xD) := by
    intro x hx
    have hpick : ∃ i : Fin 3, |x - xD i| ≤ 1 / 2 := by
      by_cases h1 : x ≤ -1 / 2
      · exact ⟨2, abs_le.mpr ⟨by linarith [hx.1], by linarith⟩⟩
      · by_cases h2 : x ≤ 1 / 2
        · exact ⟨0, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨1, abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩⟩
    obtain ⟨i, hi⟩ := hpick
    refine ⟨xD i, ⟨i, rfl⟩, ?_⟩
    change edist x (xD i) ≤ _
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, Real.norm_eq_abs]
    exact hi.trans (by norm_num [lam])
  refine ⟨isCompact_Icc, isCompact_Icc, fun _ _ _ _ ↦ abs_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num [lam], ?_, ?_, hcov, hrec, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [isEquilibriumOrigin_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, rfl⟩
  · rw [isLipschitzDynamics_iff]
    refine ⟨by norm_num, by norm_num, fun x _ x' _ u _ u' _ ↦ ?_⟩
    dsimp [f]
    rw [sub_self, abs_zero]
    positivity
  · rw [isShrunkFeasible_iff]
    exact ⟨by norm_num, fun x hx ↦ ⟨fun t ↦ if t = 0 then x else 0, hadm_id x hx⟩⟩
  · rw [isStationaryBellman_iff]
    intro x hx
    have h0_er : f x (id x) ∈ erodedSet X (1 / 2) := by
      rw [mem_erodedSet_iff]
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy
      exact ⟨by linarith, by linarith⟩
    have h0_X : (0 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
    refine ⟨hx, h0_er, ?_⟩
    rw [hJ_zero x hx, hJ_zero 0 h0_X]
    simp [c]
  · rw [isPerturbLipschitz_iff]
    refine ⟨zero_lt_one, fun x hx ↦ ?_⟩
    rw [hJ_zero x hx]
    have hJ0_nn : 0 ≤ J_0 x := ENNReal.toReal_nonneg
    linarith
  · rw [isValueLipschitz_iff]
    refine ⟨by norm_num, fun x hx x' hx' ↦ ?_⟩
    rw [hJ_zero x hx, hJ_zero x' hx', sub_self]
    positivity
  · rw [isDatasetConsistent_iff]
    intro i
    have h0_er : f (xD i) (uD i) ∈ erodedSet X (1 / 2) := by
      rw [mem_erodedSet_iff]
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hy
      exact ⟨by linarith, by linarith⟩
    have h0_X : (0 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
    refine ⟨hxD_mem i, ?_, h0_er, rfl, ?_⟩
    · fin_cases i <;> exact ⟨by norm_num [uD], by norm_num [uD]⟩
    · rw [hjD_zero i, hJ_zero 0 h0_X]
      fin_cases i <;> norm_num [c, xD, uD]
  · intro i
    exact ⟨0, rfl⟩
  · have hub_le : jUb xD jD lam (1 / 3) ≤ 1 / 6 := by
      have h0 := jUb_le xD jD lam (1 / 3) 0
      rw [hjD_zero 0] at h0
      dsimp [xD, lam] at h0
      linarith [show (0 : ℝ) + (1 / 2) * |1 / 3 - 0| = 1 / 6 by norm_num]
    have hidx_third : nonparamIndex xD jD lam (1 / 3) = 0 := by
      have hmin := nonparamIndex_le xD jD lam (1 / 3) 0
      rw [hjD_zero 0] at hmin
      dsimp [xD, lam] at hmin
      rw [show (0 : ℝ) + (1 / 2) * |1 / 3 - 0| = 1 / 6 by norm_num] at hmin
      generalize hι : nonparamIndex xD jD lam (1 / 3) = ι
      rw [hι] at hmin
      fin_cases ι
      · rfl
      · rw [hjD_zero 1] at hmin; dsimp [xD] at hmin; norm_num at hmin
      · rw [hjD_zero 2] at hmin; dsimp [xD] at hmin; norm_num at hmin
    have hidx_zero : nonparamIndex xD jD lam 0 = 0 := by
      have hmin := nonparamIndex_le xD jD lam 0 0
      rw [hjD_zero 0] at hmin
      dsimp [xD, lam] at hmin
      rw [show (0 : ℝ) + (1 / 2) * |0 - 0| = 0 by norm_num] at hmin
      generalize hι : nonparamIndex xD jD lam 0 = ι
      rw [hι] at hmin
      fin_cases ι
      · rfl
      · rw [hjD_zero 1] at hmin; dsimp [xD] at hmin; norm_num at hmin
      · rw [hjD_zero 2] at hmin; dsimp [xD] at hmin; norm_num at hmin
    have hpi_third : nonparamPolicy xD uD jD (1 / 2) (1 / 3) = 0 := by
      change nonparamPolicy xD uD jD lam (1 / 3) = 0
      rw [nonparamPolicy_def, hidx_third]
    have hpi_zero : nonparamPolicy xD uD jD (1 / 2) 0 = 0 := by
      change nonparamPolicy xD uD jD lam 0 = 0
      rw [nonparamPolicy_def, hidx_zero]
    have hcost_eq : policyCost f c (1 / 2) (nonparamPolicy xD uD jD lam) (1 / 3) = 1 / 3 := by
      rw [policyCost_def, tsum_eq_single 0]
      · rw [policyRollout_zero, hpi_third]
        simp [c]
      · intro b hb
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        rw [policyRollout_succ]
        dsimp [f]
        rw [hpi_zero]
        simp [c]
    linarith

end Erratum3Theorem1

end Papers.arxiv_2511_13588
