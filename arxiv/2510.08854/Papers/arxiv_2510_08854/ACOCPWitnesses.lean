module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet, Mohamed Naveed Gul Mohamed,
   Aayushman Sharma, Suman Chakravorty, "Optimal Control with Lyapunov Stability Guarantees for
   Space Applications", arXiv:2510.08854 (v1), https://arxiv.org/abs/2510.08854v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08854/README.md.
-/

public import Papers.arxiv_2510_08854.ACOCP
public import Papers.arxiv_2510_08854.SpaceApplications

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Semicontinuity.Basic

/-!
# AC-OCP Aerospace & 2D Joint Non-Vacuity Witnesses and Assumption 2 Nuance

Concrete instantiations and source-nuance witness for Section 2.2
and Assumption 2 of Abhijeet, Mohamed Naveed Gul Mohamed,
Aayushman Sharma, and Suman Chakravorty, *Optimal Control with Lyapunov Stability Guarantees for
Space Applications* (`arXiv:2510.08854v1`):

1. **Aerospace attitude pipeline (`attitude_acocp_pipeline_nonvacuous`)**: verifies DARE existence,
   `ihocpOptCost = linearTerminalCost P_∞`, discrete CLF, and global asymptotic stability on the
   linearized spacecraft attitude model (`attitudeInertiaDefault`).
2. **Joint 2D witness (`acocp_theorems_and_forwardInvariance_nonvacuous`)**: jointly instantiates
   Theorem 1 (`acocpOptCost_tendsto_ihocpOptCost`), Lemma 1 (`acocpOptCost_outer_bellman`,
   `acocpOptCost_exists_outer_bellman_policy`, `acocp_composite_isDiscreteGAS_of_contDiff`), and
   Assumption 4 (`ForwardInvarianceAssumption`,
   `acocp_composite_isDiscreteGAS_of_forwardInvariance`) on a 2D linear-quadratic system.
3. **Assumption 2 literal vs. interior nuance (`assumption2_literal_origin_mem_insufficient`)**:
   exhibits a globally asymptotically stable linear contraction `f x u = (1 / 2) • x` that satisfies
   `GlobalFiniteTimeControllable f` (with `(0 : n → ℝ) ∈ interior Ω`) yet cannot enter the
   origin-containing target `Ω = {0}` from any nonzero state in finite time.
-/

public section

open Filter Matrix
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2510_08854

private lemma posSemidef_quad_nonneg {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosSemidef) (v : k → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma continuous_linearTerminalCost {n : Type*} [Fintype n] (P : Matrix n n ℝ) :
    Continuous (linearTerminalCost P) := by
  have heq : linearTerminalCost P = fun x : n → ℝ ↦ x ⬝ᵥ (P *ᵥ x) :=
    funext (linearTerminalCost_def P)
  rw [heq]
  unfold dotProduct Matrix.mulVec
  fun_prop

/-! ### 1. End-to-end aerospace non-vacuity instantiation -/

section AerospaceNonVacuity

/-- **Concrete aerospace pipeline witness**: on the linearized spacecraft attitude control system
(`attitudeInertiaDefault = diag(4500, 2000, 7500)`, step size `dt = 1 / 10` s) with unit quadratic
weights `Q = 1` and `R = 1`, the system is controllable (`Matrix.IsControllable`), admits a unique
positive-definite stabilizing DARE solution `P_∞` (`Matrix.IsStabilizingDARE`), and realizes
`ihocpOptCost = linearTerminalCost P_∞` together with a discrete CLF and globally asymptotically
stable closed-loop controller. -/
theorem attitude_acocp_pipeline_nonvacuous :
    let dt : ℝ := 1 / 10
    let A := attitudeDiscreteLinearA attitudeInertiaDefault dt
    let B := attitudeDiscreteLinearB attitudeInertiaDefault dt
    let Q : Matrix (Fin 6) (Fin 6) ℝ := 1
    let R : Matrix (Fin 3) (Fin 3) ℝ := 1
    let f_att : (Fin 6 → ℝ) → (Fin 3 → ℝ) → (Fin 6 → ℝ) := fun x u ↦ A *ᵥ x + B *ᵥ u
    let c_att : (Fin 6 → ℝ) → (Fin 3 → ℝ) → ℝ := quadraticStageCost Q R
    Matrix.IsControllable A B ∧
      ∃ P : Matrix (Fin 6) (Fin 6) ℝ,
        Matrix.IsStabilizingDARE A B Q R P ∧
        P.PosDef ∧
        (∀ x, ihocpOptCost f_att c_att x = linearTerminalCost P x) ∧
        Dynamics.IsDiscreteCLF f_att (linearTerminalCost P) ∧
        Dynamics.IsDiscreteGAS (fun x ↦ f_att x (linearFeedbackPolicy A B R P x)) := by
  intro dt A B Q R f_att c_att
  have hdt : dt ≠ 0 := by norm_num [dt]
  have hctrl : Matrix.IsControllable A B :=
    attitudeDiscreteLinear_isControllable hdt attitudeInertiaDefault_isUnit
  have hobs : Matrix.IsObservable A (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    simpa using h0
  have hQ_eq : (1 : Matrix (Fin 6) (Fin 6) ℝ)ᵀ * (1 : Matrix (Fin 6) (Fin 6) ℝ) = Q := by
    simp [Q]
  have hex : ∃! P : Matrix (Fin 6) (Fin 6) ℝ, Matrix.IsStabilizingDARE A B Q R P ∧ P.PosDef := by
    rw [← hQ_eq]
    exact existsUnique_posDef_dare_of_isControllable Matrix.PosDef.one hctrl hobs
  obtain ⟨P, ⟨hP, hP_pos⟩, -⟩ := hex
  obtain ⟨hval, hB⟩ := linearInfiniteHorizonOptCost_eq_quad Matrix.PosDef.one Matrix.PosDef.one hP
  have hc_pos := quadraticStageCost_costPositiveDefinite
    (Matrix.PosDef.one (n := Fin 6)) (Matrix.PosDef.one (n := Fin 3))
  have hc_sep := quadraticStageCost_costRadiallySeparated
    (Matrix.PosDef.one (n := Fin 6)) (Matrix.PosDef.one (n := Fin 3))
  have hW0 : linearTerminalCost P 0 = 0 := by simp [linearTerminalCost_def]
  have hW_nn : ∀ x : Fin 6 → ℝ, 0 ≤ linearTerminalCost P x := fun x ↦ by
    rw [linearTerminalCost_def]
    exact posSemidef_quad_nonneg hP_pos.posSemidef x
  have hW_cont : ContinuousAt (linearTerminalCost P) 0 :=
    (continuous_linearTerminalCost P).continuousAt
  obtain ⟨hclf, hgas⟩ := suboptimalBellman_isDiscreteCLF_and_gas hc_pos hc_sep hW0 hW_nn hW_cont hB
  exact ⟨hctrl, P, hP, hP_pos, hval, hclf, hgas⟩

end AerospaceNonVacuity

/-! ### 2. Joint 2D non-vacuity witness for Theorem 1, Lemma 1, and Assumption 4 -/

section JointNonVacuityWitness

private noncomputable abbrev witness2DF (x u : Fin 2 → ℝ) : Fin 2 → ℝ := (1 / 2 : ℝ) • x + u

private abbrev witness2DC (x u : Fin 2 → ℝ) : ℝ :=
  quadraticStageCost (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) x u

private lemma dotProduct_self_nonneg_fin2 (v : Fin 2 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct, Fin.sum_univ_two]; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]

private lemma norm_sq_le_dotProduct_fin2 (v : Fin 2 → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have hle : ‖v‖ ≤ max |v 0| |v 1| := by
    rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
    intro i; fin_cases i <;> simp [Real.norm_eq_abs]
  rw [dotProduct, Fin.sum_univ_two]
  rcases max_cases |v 0| |v 1| with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax] at hle
  · have hsq : ‖v‖ ^ 2 ≤ |v 0| ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hle 2
    rw [sq_abs, sq] at hsq; nlinarith [mul_self_nonneg (v 1)]
  · have hsq : ‖v‖ ^ 2 ≤ |v 1| ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hle 2
    rw [sq_abs, sq] at hsq; nlinarith [mul_self_nonneg (v 0)]

private lemma dotProduct_le_two_mul_norm_fin2 (x y : Fin 2 → ℝ) :
    x ⬝ᵥ y ≤ 2 * ‖x‖ * ‖y‖ := by
  rw [dotProduct, Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2, x i * y i ≤ ‖x‖ * ‖y‖ := fun i ↦
    (le_abs_self _).trans <| by
      rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
  linarith [hterm 0, hterm 1]

private lemma witness2D_linearizedStateMatrix :
    linearizedStateMatrix witness2DF = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
  have hfun : (fun x ↦ witness2DF x 0) = ⇑L := by ext x i; simp [witness2DF, L]
  rw [linearizedStateMatrix_def, hfun, ContinuousLinearMap.fderiv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [L, LinearMap.toMatrix'_apply]

private lemma witness2D_linearizedInputMatrix :
    linearizedInputMatrix witness2DF = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
  have hfun : (fun u ↦ witness2DF 0 u) = ⇑L := by ext u i; simp [witness2DF, L]
  rw [linearizedInputMatrix_def, hfun, ContinuousLinearMap.fderiv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [L, LinearMap.toMatrix'_apply]

private lemma witness2D_linearizationControllable : LinearizationControllable witness2DF := by
  rw [linearizationControllable_def, witness2D_linearizedStateMatrix,
    witness2D_linearizedInputMatrix, Matrix.isControllable_iff_forall_exists_control_zero]
  exact fun y ↦ ⟨1, fun _ ↦ y, by simp [Matrix.controlTrajectory_succ,
    Matrix.controlTrajectory_zero]⟩

private lemma witness2D_globalFiniteTimeControllable : GlobalFiniteTimeControllable witness2DF := by
  rw [globalFiniteTimeControllable_def]
  intro x Ω hΩ
  refine ⟨(1, fun _ ↦ -(1 / 2 : ℝ) • x), ?_⟩
  rw [Dynamics.mem_hittingFeasible_iff, Dynamics.autonomousRollout_succ,
    Dynamics.autonomousRollout_zero]
  simpa [witness2DF] using interior_subset hΩ

private lemma witness2D_ihocpExtendedValue_ne_top (x : Fin 2 → ℝ) :
    ihocpExtendedValue witness2DF witness2DC x ≠ ⊤ := by
  have hc : CostPositiveDefinite witness2DC :=
    quadraticStageCost_costPositiveDefinite Matrix.PosDef.one Matrix.PosDef.one
  rw [ihocpExtendedValue_def, Dynamics.infiniteHorizonValue_ne_top_iff hc.nonneg]
  let u : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then -(1 / 2 : ℝ) • x else 0
  have hroll : ∀ t ≥ 1, Dynamics.autonomousRollout witness2DF x u t = 0 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
    induction k with
    | zero =>
      rw [Dynamics.autonomousRollout_succ, Dynamics.autonomousRollout_zero]
      simp [witness2DF, u]
    | succ k ih =>
      rw [Dynamics.autonomousRollout_succ, ih (Nat.succ_le_succ (Nat.zero_le k))]
      simp [witness2DF, u]
  refine ⟨u, summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := by simpa using ht
  rw [hroll t (Nat.one_le_iff_ne_zero.mpr ht0)]
  simp [witness2DC, u, ht0, quadraticStageCost_def]

private lemma witness2D_acocpOptCost_lowerSemicontinuous
    (P : Matrix (Fin 2) (Fin 2) ℝ) {M : ℝ} (hM : 0 < M) :
    LowerSemicontinuous (acocpOptCost witness2DF witness2DC P M) := by
  let W := linearTerminalCost P
  have hc : CostPositiveDefinite witness2DC :=
    quadraticStageCost_costPositiveDefinite Matrix.PosDef.one Matrix.PosDef.one
  have hfeas : ∀ z : Fin 2 → ℝ,
      (Dynamics.hittingFeasible witness2DF (Dynamics.hittingLevelSet W M) z).Nonempty := fun z ↦
    terminalEllipsoid_def P M ▸
      (globalFiniteTimeControllable_def witness2DF).mp witness2D_globalFiniteTimeControllable z
        (terminalEllipsoid P M) (zero_mem_interior_terminalEllipsoid P hM)
  intro x y hy
  let gx : ℝ := acocpOptCost witness2DF witness2DC P M x
  by_cases hx : x ∈ terminalEllipsoid P M
  · have hgx : gx = M := acocpOptCost_eq_M_of_mem hc P hx
    exact Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [acocpOptCost_def]
      exact lt_of_lt_of_le (hgx ▸ hy) (Dynamics.le_hittingLevelValue hc.nonneg (hfeas z))
  · have hopen : IsOpen (terminalEllipsoid P M)ᶜ := by
      have heq : (terminalEllipsoid P M)ᶜ = {z : Fin 2 → ℝ | M < W z} := by
        ext z; simp [mem_terminalEllipsoid_iff, W]
      rw [heq]; exact isOpen_lt continuous_const (continuous_linearTerminalCost P)
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen x hx
    have hgx_ge : M ≤ gx := by
      dsimp [gx]; rw [acocpOptCost_def]; exact Dynamics.le_hittingLevelValue hc.nonneg (hfeas x)
    let B : ℝ := 1 + gx
    have hB_pos : 0 < B := by linarith
    let K : ℝ := 4 * ‖x‖ + 2 * B + 1
    have hK_pos : 0 < K := by positivity
    let r : ℝ := min r₀ (min 1 ((gx - y) / (2 * K)))
    have hr_pos : 0 < r :=
      lt_min hr₀_pos (lt_min zero_lt_one (div_pos (sub_pos.mpr hy) (by positivity)))
    rw [Metric.eventually_nhds_iff]
    refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
    have hz_dist : ‖z - x‖ < r := by simpa [dist_eq_norm] using hz
    have hz_not : z ∉ terminalEllipsoid P M :=
      hr₀_sub (by simpa [Metric.mem_ball] using hz.trans_le (min_le_left _ _))
    have hz_le1 : ‖z - x‖ ≤ 1 :=
      (hz_dist.le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hK_bound : K * ‖z - x‖ ≤ (gx - y) / 2 := by
      have h1 : ‖z - x‖ ≤ (gx - y) / (2 * K) :=
        (hz_dist.le.trans (min_le_right _ _)).trans (min_le_right _ _)
      have hK_ne : K ≠ 0 := hK_pos.ne'
      calc K * ‖z - x‖ ≤ K * ((gx - y) / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = (gx - y) / 2 := by field_simp [hK_ne]
    refine lt_of_lt_of_le (by linarith : y < (gx + y) / 2) ?_
    rw [acocpOptCost_def]
    change (gx + y) / 2 ≤ Dynamics.hittingLevelValue witness2DF witness2DC W M z
    rw [Dynamics.hittingLevelValue_def]
    refine le_csInf ((hfeas z).image _) ?_
    rintro _ ⟨⟨T, u⟩, hTu, rfl⟩
    by_cases hge : gx ≤ Dynamics.hittingCost witness2DF witness2DC W M z T u
    · linarith
    · push Not at hge
      cases T with
      | zero =>
        rw [Dynamics.mem_hittingFeasible_iff, Dynamics.autonomousRollout_zero] at hTu
        exact (hz_not (terminalEllipsoid_def P M ▸ hTu)).elim
      | succ T' =>
        let d : Fin 2 → ℝ := (1 / 2 : ℝ) • (z - x)
        let u' : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then u 0 + d else u k
        have hstep : witness2DF x (u' 0) = witness2DF z (u 0) := by
          ext i; simp only [witness2DF, u', d, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul]; ring
        have htail : (fun t ↦ u' (t + 1)) = (fun t ↦ u (t + 1)) := by ext t i; simp [u']
        have hfeas' : (T' + 1, u') ∈
            Dynamics.hittingFeasible witness2DF (Dynamics.hittingLevelSet W M) x := by
          rw [Dynamics.mem_hittingFeasible_iff] at hTu ⊢
          have hroll_eq : Dynamics.autonomousRollout witness2DF x u' (T' + 1) =
              Dynamics.autonomousRollout witness2DF z u (T' + 1) := by
            rw [Nat.add_comm T' 1, Dynamics.autonomousRollout_add, Dynamics.autonomousRollout_add]
            have h1 : Dynamics.autonomousRollout witness2DF x u' 1 =
                Dynamics.autonomousRollout witness2DF z u 1 := by
              rw [Dynamics.autonomousRollout_succ, Dynamics.autonomousRollout_zero,
                Dynamics.autonomousRollout_succ, Dynamics.autonomousRollout_zero]
              exact hstep
            have hshift : (fun k ↦ u' (1 + k)) = (fun k ↦ u (1 + k)) := by
              ext k i; simp [u']
            rw [h1, hshift]
          rwa [hroll_eq]
        have hgx_le : gx ≤ Dynamics.hittingCost witness2DF witness2DC W M x (T' + 1) u' := by
          dsimp [gx]
          rw [acocpOptCost_def, Dynamics.hittingLevelValue_def]
          exact csInf_le (Dynamics.bddBelow_image_hittingCost hc.nonneg W M x)
            ⟨(T' + 1, u'), hfeas', rfl⟩
        have hcost_diff : Dynamics.hittingCost witness2DF witness2DC W M x (T' + 1) u' -
            Dynamics.hittingCost witness2DF witness2DC W M z (T' + 1) u =
            witness2DC x (u' 0) - witness2DC z (u 0) := by
          rw [Dynamics.hittingCost_succ, Dynamics.hittingCost_succ, hstep, htail]; ring
        have htail_nn : 0 ≤ Dynamics.hittingCost witness2DF witness2DC W M
            (witness2DF z (u 0)) T' (fun t ↦ u (t + 1)) := by
          rw [Dynamics.hittingCost_def]
          exact add_nonneg (Finset.sum_nonneg fun t _ ↦ hc.nonneg _ _)
            (hM.le.trans (le_max_right _ _))
        have hu0_dot : u 0 ⬝ᵥ u 0 ≤ gx := by
          have hc_le : witness2DC z (u 0) ≤
              Dynamics.hittingCost witness2DF witness2DC W M z (T' + 1) u := by
            rw [Dynamics.hittingCost_succ]; linarith
          have hc_eq : witness2DC z (u 0) = z ⬝ᵥ z + u 0 ⬝ᵥ u 0 := by
            simp [witness2DC, quadraticStageCost_def]
          linarith [dotProduct_self_nonneg_fin2 z]
        have hu0_norm : ‖u 0‖ ≤ B := by
          rw [pi_norm_le_iff_of_nonneg hB_pos.le]
          intro i; rw [Real.norm_eq_abs]
          have hi_sq : (u 0 i) ^ 2 ≤ u 0 ⬝ᵥ u 0 := by
            rw [dotProduct, Fin.sum_univ_two]
            fin_cases i <;> dsimp <;> nlinarith [mul_self_nonneg (u 0 0), mul_self_nonneg (u 0 1)]
          have habs : |u 0 i| ≤ 1 + (u 0 i) ^ 2 := by
            have h1 : (|u 0 i| - 1) ^ 2 ≥ 0 := sq_nonneg _
            rw [sub_sq, sq_abs] at h1; nlinarith
          linarith
        have hd_norm : ‖d‖ ≤ (1 / 2 : ℝ) * ‖z - x‖ := by
          dsimp [d]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hxdiff : x ⬝ᵥ x - z ⬝ᵥ z ≤ 4 * ‖x‖ * ‖z - x‖ := by
          have hid : x ⬝ᵥ x - z ⬝ᵥ z =
              -(2 * (x ⬝ᵥ (z - x))) - (z - x) ⬝ᵥ (z - x) := by
            simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]; ring
          have hcs := dotProduct_le_two_mul_norm_fin2 (-x) (z - x)
          rw [norm_neg, neg_dotProduct] at hcs
          linarith [dotProduct_self_nonneg_fin2 (z - x)]
        have hu0d : u 0 ⬝ᵥ d ≤ B * ‖z - x‖ :=
          (dotProduct_le_two_mul_norm_fin2 (u 0) d).trans <| by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hu0_norm zero_le_two) hd_norm
              (norm_nonneg d) (by positivity)
            linarith
        have hdd : d ⬝ᵥ d ≤ ‖z - x‖ :=
          (dotProduct_le_two_mul_norm_fin2 d d).trans <| by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hd_norm zero_le_two) hd_norm
              (norm_nonneg d) (by positivity)
            nlinarith [norm_nonneg (z - x)]
        have hcdiff_eq : witness2DC x (u' 0) - witness2DC z (u 0) =
            (x ⬝ᵥ x - z ⬝ᵥ z) + 2 * (u 0 ⬝ᵥ d) + d ⬝ᵥ d := by
          simp only [witness2DC, u', ↓reduceIte, quadraticStageCost_def, one_mulVec, dotProduct,
            Fin.sum_univ_two, Pi.add_apply]; ring
        have hcdiff_le : witness2DC x (u' 0) - witness2DC z (u 0) ≤ K * ‖z - x‖ := by
          rw [hcdiff_eq]; dsimp [K]; linarith
        linarith

private lemma witness2D_exists_outerBellman_policy
    (P : Matrix (Fin 2) (Fin 2) ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ π_out : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∀ x ∉ terminalEllipsoid P M,
        acocpOptCost witness2DF witness2DC P M x =
          ⨅ u : Fin 2 → ℝ, (witness2DC x u + acocpOptCost witness2DF witness2DC P M
            (witness2DF x u)) ∧
        witness2DC x (π_out x) + acocpOptCost witness2DF witness2DC P M
            (witness2DF x (π_out x)) ≤
          acocpOptCost witness2DF witness2DC P M x := by
  have hc : CostPositiveDefinite witness2DC :=
    quadraticStageCost_costPositiveDefinite Matrix.PosDef.one Matrix.PosDef.one
  have hlsc := witness2D_acocpOptCost_lowerSemicontinuous P hM
  have hf_cont : ∀ x, Continuous fun u : Fin 2 → ℝ ↦ witness2DF x u := fun _ ↦ by fun_prop
  have hc_cont : ∀ x, Continuous fun u : Fin 2 → ℝ ↦ witness2DC x u := fun x ↦ by
    have heq : (fun u : Fin 2 → ℝ ↦ witness2DC x u) = fun u ↦ x ⬝ᵥ x + u ⬝ᵥ u := by
      ext u; simp [witness2DC, quadraticStageCost_def]
    rw [heq]; unfold dotProduct; fun_prop
  have hcoerc : ∀ x (R : ℝ), ∃ B : ℝ, ∀ u : Fin 2 → ℝ, B ≤ ‖u‖ → R ≤ witness2DC x u :=
    fun x R ↦ ⟨max R 1, fun u hu ↦ by
      have h1 : 1 ≤ ‖u‖ := (le_max_right R 1).trans hu
      have hR : R ≤ ‖u‖ := (le_max_left R 1).trans hu
      have hsq : ‖u‖ ≤ ‖u‖ ^ 2 := by nlinarith
      have hcu : witness2DC x u = x ⬝ᵥ x + u ⬝ᵥ u := by simp [witness2DC, quadraticStageCost_def]
      linarith [dotProduct_self_nonneg_fin2 x, norm_sq_le_dotProduct_fin2 u]⟩
  obtain ⟨π_out, hπ_out⟩ := acocpOptCost_exists_outer_bellman_policy hc
    witness2D_globalFiniteTimeControllable P hM hf_cont hc_cont hlsc hcoerc
  refine ⟨π_out, fun x hx ↦ ⟨?_, (hπ_out x hx).le⟩⟩
  exact (acocpOptCost_outer_bellman hc witness2D_globalFiniteTimeControllable P hM hx).2

/-- **Non-degenerate 2D joint-hypothesis witness for Theorem 1, Lemma 1, and Assumption 4**:
on the two-dimensional system `f(x, u) = (1/2) x + u` on `Fin 2 → ℝ` with unit quadratic stage
cost `Q = R = 1`, all standing hypotheses of `acocpOptCost_tendsto_ihocpOptCost` (Theorem 1),
`acocpOptCost_outer_bellman` and `acocp_composite_isDiscreteGAS_of_contDiff` (Lemma 1), and
`ForwardInvarianceAssumption` / `acocp_composite_isDiscreteGAS_of_forwardInvariance` (Assumption 4)
are jointly satisfied, yielding `M → 0⁺` convergence to `ihocpOptCost`, an explicit attaining
outer Bellman policy with globally asymptotically stable composite LQR controller, and a
forward-invariant terminal region `{x | x ⬝ᵥ x ≤ 1}` under `π_loc = 0` (`M = δ = 1`) with globally
asymptotically stable composite controller. -/
theorem acocp_theorems_and_forwardInvariance_nonvacuous :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x u ↦ (1 / 2 : ℝ) • x + u
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := quadraticStageCost Q R
    let W : (Fin 2 → ℝ) → ℝ := fun x ↦ x ⬝ᵥ x
    let π_loc : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ 0
    f 0 0 = 0 ∧
      ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) ∧
      LinearizationControllable f ∧
      CostPositiveDefinite c ∧
      CostRadiallySeparated c ∧
      GlobalFiniteTimeControllable f ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.IsStabilizingDARE (linearizedStateMatrix f) (linearizedInputMatrix f) Q R P ∧
        P.PosDef ∧
        (∀ x : Fin 2 → ℝ,
          Tendsto (fun M : ℝ ↦ acocpOptCost f c P M x) (𝓝[>] 0) (𝓝 (ihocpOptCost f c x))) ∧
        ∃ M > 0, ∀ [DecidablePred (· ∈ terminalEllipsoid P M)],
          ∃ π_out : (Fin 2 → ℝ) → (Fin 2 → ℝ),
            (∀ x ∉ terminalEllipsoid P M,
              acocpOptCost f c P M x =
                ⨅ u : Fin 2 → ℝ, (c x u + acocpOptCost f c P M (f x u)) ∧
              c x (π_out x) + acocpOptCost f c P M (f x (π_out x)) ≤ acocpOptCost f c P M x) ∧
            Dynamics.IsDiscreteGAS
              (fun x ↦ f x (if x ∈ terminalEllipsoid P M then
                linearFeedbackPolicy (linearizedStateMatrix f) (linearizedInputMatrix f) R P x
                else π_out x))) ∧
      (ForwardInvarianceAssumption f c W 1 1 π_loc ∧
        ∀ [DecidablePred (· ∈ Dynamics.hittingLevelSet W 1)],
          ∃ π_out' : (Fin 2 → ℝ) → (Fin 2 → ℝ),
            (∀ x ∉ Dynamics.hittingLevelSet W 1,
              c x (π_out' x) + Dynamics.hittingLevelValue f c W 1 (f x (π_out' x)) ≤
                Dynamics.hittingLevelValue f c W 1 x) ∧
            Dynamics.IsDiscreteGAS
              (fun x ↦ f x (if x ∈ Dynamics.hittingLevelSet W 1 then π_loc x else π_out' x))) := by
  intro f Q R c W π_loc
  have hf0 : f 0 0 = 0 := by simp [f]
  have hfsmooth : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) :=
    (show ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 / 2 : ℝ) • p.1 + p.2) by
      fun_prop).contDiffAt
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hlin_ctrl : LinearizationControllable f := witness2D_linearizationControllable
  have hc : CostPositiveDefinite c := quadraticStageCost_costPositiveDefinite hQ hR
  have hc_sep : CostRadiallySeparated c := quadraticStageCost_costRadiallySeparated hQ hR
  have hctrl : GlobalFiniteTimeControllable f := witness2D_globalFiniteTimeControllable
  obtain ⟨P, ⟨hP, hP_pos, M₀, hM₀_pos, hgas_smooth⟩, -⟩ :=
    acocp_composite_isDiscreteGAS_of_contDiff hf0 hfsmooth hQ hR hlin_ctrl hc hc_sep hctrl
  -- Theorem 1 (`acocpOptCost_tendsto_ihocpOptCost`)
  have hf_eq_lin : f = fun x u ↦ linearizedStateMatrix f *ᵥ x + linearizedInputMatrix f *ᵥ u := by
    ext x u i
    rw [witness2D_linearizedStateMatrix, witness2D_linearizedInputMatrix, Matrix.smul_mulVec,
      one_mulVec, one_mulVec]
  have hihocp_eq : ihocpOptCost f c = linearTerminalCost P := by
    obtain ⟨hval, _⟩ := linearInfiniteHorizonOptCost_eq_quad hQ hR hP
    exact funext fun x ↦ by simpa [← hf_eq_lin] using hval x
  have hcont0 : ContinuousAt (ihocpOptCost f c) 0 :=
    hihocp_eq ▸ (continuous_linearTerminalCost P).continuousAt
  have hfin_loc : ∃ r₀ > 0, ∀ z : Fin 2 → ℝ, dist z 0 < r₀ → ihocpExtendedValue f c z ≠ ⊤ :=
    ⟨1, zero_lt_one, fun z _ ↦ witness2D_ihocpExtendedValue_ne_top z⟩
  have htendsto : ∀ x : Fin 2 → ℝ,
      Tendsto (fun M : ℝ ↦ acocpOptCost f c P M x) (𝓝[>] 0) (𝓝 (ihocpOptCost f c x)) := fun x ↦
    acocpOptCost_tendsto_ihocpOptCost hf0 hc hc_sep hP_pos hcont0 hfin_loc
      (witness2D_ihocpExtendedValue_ne_top x)
  -- Lemma 1 outer Bellman policy + smooth composite GAS
  obtain ⟨π_out, hπ_out⟩ := witness2D_exists_outerBellman_policy P hM₀_pos
  -- Assumption 4 (`ForwardInvarianceAssumption`) + forward-invariance composite GAS
  have hW_eq : W = linearTerminalCost (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext x; simp [W, linearTerminalCost_def]
  have hW_step : ∀ x : Fin 2 → ℝ, W (f x (π_loc x)) = (1 / 4 : ℝ) * W x := fun x ↦ by
    simp only [W, f, π_loc, add_zero, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hfi : ForwardInvarianceAssumption f c W 1 1 π_loc := by
    rw [forwardInvarianceAssumption_def]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx u ↦ ?_⟩
    · rw [Dynamics.mem_hittingLevelSet_iff] at hx ⊢
      linarith [hW_step x, dotProduct_self_nonneg_fin2 x]
    · rw [Dynamics.mem_hittingLevelSet_iff] at hx
      have hc_eq : c x (π_loc x) = W x := by simp [c, Q, R, W, π_loc, quadraticStageCost_def]
      linarith
    · rw [Dynamics.mem_hittingLevelSet_iff] at hx; push Not at hx
      have hc_eq : c x u = W x + u ⬝ᵥ u := by simp [c, Q, R, W, quadraticStageCost_def]
      linarith [dotProduct_self_nonneg_fin2 u]
  have h0_int : (0 : Fin 2 → ℝ) ∈ interior (Dynamics.hittingLevelSet W 1) :=
    hW_eq ▸ (terminalEllipsoid_def (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ▸
      zero_mem_interior_terminalEllipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) zero_lt_one)
  have hW_cont : ContinuousAt W 0 :=
    hW_eq ▸ (continuous_linearTerminalCost (1 : Matrix (Fin 2) (Fin 2) ℝ)).continuousAt
  have hW_nn : ∀ x ∈ Dynamics.hittingLevelSet W 1, 0 ≤ W x := fun x _ ↦
    dotProduct_self_nonneg_fin2 x
  have hW_pos : ∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W 1, r ≤ ‖x‖ → η ≤ W x :=
    fun r hr ↦ ⟨r ^ 2, sq_pos_of_pos hr, fun x _ hxr ↦
      (pow_le_pow_left₀ hr.le hxr 2).trans (norm_sq_le_dotProduct_fin2 x)⟩
  have hW_dec : ∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W 1, r ≤ ‖x‖ →
      η ≤ W x - W (f x (π_loc x)) := fun r hr ↦
    ⟨(3 / 4 : ℝ) * r ^ 2, mul_pos (by norm_num) (sq_pos_of_pos hr), fun x _ hxr ↦ by
      have hge : r ^ 2 ≤ W x := (pow_le_pow_left₀ hr.le hxr 2).trans (norm_sq_le_dotProduct_fin2 x)
      linarith [hW_step x]⟩
  obtain ⟨π_out', hπ_out'⟩ :=
    witness2D_exists_outerBellman_policy (1 : Matrix (Fin 2) (Fin 2) ℝ) zero_lt_one
  have hB_out' : ∀ x ∉ Dynamics.hittingLevelSet W 1,
      c x (π_out' x) + Dynamics.hittingLevelValue f c W 1 (f x (π_out' x)) ≤
        Dynamics.hittingLevelValue f c W 1 x := fun x hx ↦ by
    rw [hW_eq, ← terminalEllipsoid_def] at hx
    rw [hW_eq, ← acocpOptCost_def, ← acocpOptCost_def]
    exact (hπ_out' x hx).2
  refine ⟨hf0, hfsmooth, hlin_ctrl, hc, hc_sep, hctrl,
    ⟨P, hP, hP_pos, htendsto, M₀, hM₀_pos, fun [DecidablePred _] ↦
      ⟨π_out, hπ_out, hgas_smooth M₀ hM₀_pos le_rfl π_out fun x hx ↦ (hπ_out x hx).2⟩⟩,
    ⟨hfi, fun [DecidablePred _] ↦
      ⟨π_out', hB_out',
        acocp_composite_isDiscreteGAS_of_forwardInvariance rfl hc hctrl h0_int zero_lt_one hfi
          hf0 hW_cont (by simp [W]) hW_nn hW_pos hW_dec hB_out'⟩⟩⟩

end JointNonVacuityWitness

/-! ### 3. Case-1 source nuance witness for Assumption 2 -/

section Assumption2Nuance

/-- **Assumption 2 literal vs. interior nuance witness**: for any nontrivial finite-dimensional
state space `n → ℝ`, the globally asymptotically stable linear contraction `f x u = (1 / 2) • x`
satisfies `GlobalFiniteTimeControllable f` (requiring `(0 : n → ℝ) ∈ interior Ω`, as satisfied
by `terminalEllipsoid P M` for `M > 0`), yet for `Ω = {0}` (which contains `0` with empty
interior) no nonzero initial state can enter `Ω` in finite time under any control sequence. -/
theorem assumption2_literal_origin_mem_insufficient {n m : Type*}
    [Fintype n] [Nontrivial (n → ℝ)] :
    let f : (n → ℝ) → (m → ℝ) → (n → ℝ) := fun x _ ↦ (1 / 2 : ℝ) • x
    Dynamics.IsDiscreteGAS (fun x : n → ℝ ↦ (1 / 2 : ℝ) • x) ∧
      GlobalFiniteTimeControllable f ∧
      (0 : n → ℝ) ∈ ({0} : Set (n → ℝ)) ∧
      (∃ x₀ : n → ℝ, x₀ ≠ 0 ∧
        ∀ (T : ℕ) (u : ℕ → m → ℝ),
          Dynamics.autonomousRollout f x₀ u T ∉ ({0} : Set (n → ℝ))) ∧
      ¬ (∀ (x : n → ℝ) (Ω : Set (n → ℝ)), (0 : n → ℝ) ∈ Ω →
          (Dynamics.hittingFeasible f Ω x).Nonempty) := by
  intro f
  have hroll : ∀ (x : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ),
      Dynamics.autonomousRollout f x u t = ((1 / 2 : ℝ) ^ t) • x := by
    intro x u t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Dynamics.autonomousRollout_succ, ih]
      dsimp [f]
      rw [smul_smul, pow_succ']
  have hiter : ∀ (x : n → ℝ) (t : ℕ),
      (fun z : n → ℝ ↦ (1 / 2 : ℝ) • z)^[t] x = ((1 / 2 : ℝ) ^ t) • x := by
    intro x t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']
  have hgas : Dynamics.IsDiscreteGAS (fun x : n → ℝ ↦ (1 / 2 : ℝ) • x) := by
    rw [Dynamics.isDiscreteGAS_iff]
    refine ⟨by simp, ?_, fun x ↦ ?_⟩
    · rw [Dynamics.isDiscreteLyapunovStableAtZero_iff]
      intro ε hε
      refine ⟨ε, hε, fun x hx t ↦ ?_⟩
      rw [hiter, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        (1 / 2 : ℝ) ^ t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg x)
        _ = dist x 0 := by rw [one_mul, dist_zero_right]
        _ < ε := hx
    · simp_rw [hiter]
      have hpow : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.smul_const x
  have hctrl : GlobalFiniteTimeControllable f := by
    rw [globalFiniteTimeControllable_def]
    intro x Ω hΩ
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hΩ
    have htend : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * ‖x‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const ‖x‖
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend r hr_pos
    refine ⟨(T, fun _ _ ↦ 0), ?_⟩
    rw [Dynamics.mem_hittingFeasible_iff, hroll]
    refine interior_subset (hr ?_)
    have hdist : dist (((1 / 2 : ℝ) ^ T) • x) 0 < r := by
      have h0 := hT T le_rfl
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at h0
      rwa [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa [Metric.mem_ball] using hdist
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : n → ℝ)
  have hnever : ∀ (T : ℕ) (u : ℕ → m → ℝ),
      Dynamics.autonomousRollout f x₀ u T ∉ ({0} : Set (n → ℝ)) := fun T u hmem ↦ by
    rw [Set.mem_singleton_iff, hroll] at hmem
    exact smul_ne_zero (pow_ne_zero T (by norm_num)) hx₀ hmem
  refine ⟨hgas, hctrl, Set.mem_singleton 0, ⟨x₀, hx₀, hnever⟩, fun hlit ↦ ?_⟩
  obtain ⟨⟨T, u⟩, hTu⟩ := hlit x₀ {0} (Set.mem_singleton 0)
  exact hnever T u (Dynamics.mem_hittingFeasible_iff.mp hTu)

end Assumption2Nuance

end Papers.arxiv_2510_08854
