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

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 2 Source-Gap Counterexamples for `arXiv:2510.08854v1`

Case-1 sharpness counterexamples showing that each side hypothesis added in our formalization of
Section 2 of Abhijeet, Mohamed Naveed
Gul Mohamed, Aayushman Sharma, and Suman Chakravorty, *Optimal Control with Lyapunov Stability
Guarantees for Space Applications* (`arXiv:2510.08854v1`) is genuinely required:

1. **`without_radial_separation_false`**: without `CostRadiallySeparated c`, Corollary 1 and
Theorem 1 fail even under
   smoothness, controllability, positive-definite `c`, finite value, and continuity at `0`.
2. **`corollary1_without_continuity_at_zero_false`**: without `ContinuousAt (ihocpOptCost f c) 0`,
   Corollary 1 fails even when `f` is smooth with `f 0 0 = 0`, `c` is
   positive definite and radially separated, and `ihocpExtendedValue` is finite everywhere.
3. **`suboptimalBellman_without_nonneg_false`**: without `∀ x, 0 ≤ J_inf x`, the suboptimal
   Bellman stability claim (`\eqref{eq.suboptimal_bellman}`) fails even when `c` is positive
   definite and radially separated and `J_inf` is continuous at `0` with `J_inf 0 = 0`.
4. **`assumption4_forwardInvariance_without_lyapunov_false`**: without local Lyapunov decrease of
   `W` on `Ω_M`, Assumption 4 and outer Bellman optimality
   do not imply `Dynamics.IsDiscreteGAS` of the composite controller.
-/

public section

open Filter Matrix
open scoped Topology ENNReal NNReal Matrix

namespace Papers.arxiv_2510_08854

private lemma norm_fin1 (x : Fin 1 → ℝ) : ‖x‖ = |x 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg (x 0))).mpr fun i ↦ by
    fin_cases i; exact (Real.norm_eq_abs (x 0)).le)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0)

private lemma quad_fin1 (x u : Fin 1 → ℝ) :
    quadraticStageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) x u =
      (x 0) ^ 2 + (u 0) ^ 2 := by
  rw [quadraticStageCost_def]; simp [dotProduct, sq]

private lemma fin1_eq_of_zero {x y : Fin 1 → ℝ} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

/-! ### 1. Necessity of radial separation (`CostRadiallySeparated c`) -/

section WithoutRadialSeparation

private lemma exists_drop_step {s : ℕ → Fin 1 → ℝ} (hs0 : 2 ≤ |s 0 0|) {T : ℕ}
    (hsT : |s T 0| < 2) : ∃ k < T, 2 ≤ |s k 0| ∧ |s (k + 1) 0| < 2 := by
  have hex : ∃ k : ℕ, |s k 0| < 2 := ⟨T, hsT⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_lt : |s k₀ 0| < 2 := Nat.find_spec hex
  have hk₀_le : k₀ ≤ T := Nat.find_min' hex hsT
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by rw [h0] at hk₀_lt; linarith
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
  refine ⟨k, by omega, ?_, by rwa [← Nat.succ_eq_add_one, ← hk_eq]⟩
  by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega) hlt

private lemma ihocp_bound_at_two {f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : ∀ x u, f x u = (2 : ℝ) • x + u) {c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    (hc : ∀ x u, c x u = (x 0) ^ 2 / (1 + (x 0) ^ 4) + (u 0) ^ 2)
    (hc_nn : ∀ x u, 0 ≤ c x u) : ihocpOptCost f c ![2] ≤ 1 / 3 := by
  let u0 : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hroll : ∀ t : ℕ, Dynamics.autonomousRollout f ![2] u0 t = ((2 : ℝ) ^ t) • ![2] := fun t ↦ by
    induction t with | zero => simp | succ t ih =>
      rw [Dynamics.autonomousRollout_succ, ih, hf, add_zero, smul_smul, pow_succ']
  have hterm_le : ∀ t : ℕ,
      c (Dynamics.autonomousRollout f ![2] u0 t) (u0 t) ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t := by
    intro t; rw [hroll, hc]
    simp only [u0, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply]
    norm_num only; rw [add_zero, div_le_iff₀ (by positivity)]
    have h4 : (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hinv : (1 / 4 : ℝ) ^ t * (4 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
    have hdiv : (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t * ((2 : ℝ) ^ t * 2) ^ 4 = ((2 : ℝ) ^ t * 2) ^ 2 := by
      calc (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t * ((2 : ℝ) ^ t * 2) ^ 4
          = ((1 / 4 : ℝ) ^ t * (4 : ℝ) ^ t) * ((2 : ℝ) ^ t * 2) ^ 2 := by rw [h4]; ring
        _ = ((2 : ℝ) ^ t * 2) ^ 2 := by rw [hinv, one_mul]
    linarith [show 0 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t by positivity]
  have hgeom : Summable (fun t : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
  have hsum : Summable (fun t ↦ c (Dynamics.autonomousRollout f ![2] u0 t) (u0 t)) :=
    hgeom.of_nonneg_of_le (fun t ↦ hc_nn _ _) hterm_le
  rw [ihocpOptCost_def]
  exact (Dynamics.infiniteHorizonOptCost_le_tsum hc_nn hsum).trans
    ((hsum.tsum_le_tsum hterm_le hgeom).trans_eq <| by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

private lemma step_drop_cost_gt_four {f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : ∀ x u, f x u = (2 : ℝ) • x + u) {c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    (hc : ∀ x u, c x u = (x 0) ^ 2 / (1 + (x 0) ^ 4) + (u 0) ^ 2)
    {x u : Fin 1 → ℝ} (hx_ge : 2 ≤ |x 0|) (hfx_lt : |f x u 0| < 2) : 4 < c x u := by
  rw [hf] at hfx_lt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfx_lt
  have htri : 2 * |x 0| - |u 0| ≤ |2 * x 0 + u 0| := by
    have h1 := abs_sub_abs_le_abs_sub (2 * x 0) (-u 0)
    rwa [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (by norm_num)] at h1
  have hu_sq : 4 < (u 0) ^ 2 := by rw [← sq_abs (u 0)]; nlinarith
  rw [hc]; linarith [show 0 ≤ (x 0) ^ 2 / (1 + (x 0) ^ 4) by positivity]

/-- **Sharpness of `CostRadiallySeparated c` for Corollary 1 and Theorem 1**: on `Fin 1 → ℝ`,
`f x u = 2 • x + u` and `c x u = (x 0)^2 / (1 + (x 0)^4) + (u 0)^2` satisfy smoothness at
`(0, 0)`, linear and global finite-time controllability, `CostPositiveDefinite c`, everywhere
finite `ihocpExtendedValue`, and continuity of `ihocpOptCost` at `0`, yet
`¬ CostRadiallySeparated c` causes both Corollary 1 (`IsDiscreteGAS` of Bellman policies) and
Theorem 1 (`acocpOptCost` convergence as `M → 0⁺`) to fail at `x₀ = ![2]`. -/
theorem without_radial_separation_false :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x u ↦ (2 : ℝ) • x + u
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun x u ↦ (x 0) ^ 2 / (1 + (x 0) ^ 4) + (u 0) ^ 2
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    f 0 0 = 0 ∧ ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) ∧
      LinearizationControllable f ∧ GlobalFiniteTimeControllable f ∧
      CostPositiveDefinite c ∧ ContDiffAt ℝ 2 (Function.uncurry c) (0, 0) ∧
      (∀ z, ihocpExtendedValue f c z ≠ ⊤) ∧ ContinuousAt (ihocpOptCost f c) 0 ∧
      ¬ CostRadiallySeparated c ∧
      (∀ π : (Fin 1 → ℝ) → (Fin 1 → ℝ),
        Dynamics.IsBellmanPolicy f c (ihocpOptCost f c) π →
          ¬ Dynamics.IsDiscreteGAS (fun x ↦ f x (π x))) ∧
      (P.PosDef ∧ ¬ Tendsto (fun M : ℝ ↦ acocpOptCost f c P M ![2]) (𝓝[>] 0)
        (𝓝 (ihocpOptCost f c ![2]))) := by
  intro f c P
  have hf0 : f 0 0 = 0 := by simp [f]
  have hfsmooth : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) :=
    (by fun_prop : ContDiff ℝ 2 fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (2 : ℝ) • p.1 + p.2).contDiffAt
  have hlin_ctrl : LinearizationControllable f := by
    rw [linearizationControllable_def, Matrix.isControllable_iff_forall_exists_control_zero]
    have hB : linearizedInputMatrix f = 1 := by
      rw [linearizedInputMatrix_def, show (fun u : Fin 1 → ℝ ↦ f 0 u) =
        ContinuousLinearMap.id ℝ (Fin 1 → ℝ) by ext u i; simp [f], ContinuousLinearMap.fderiv]
      exact LinearMap.toMatrix'_id
    exact fun x ↦ ⟨1, fun _ ↦ x, by
      rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, hB, mulVec_zero, zero_add,
        one_mulVec]⟩
  have hctrl : GlobalFiniteTimeControllable f := by
    rw [globalFiniteTimeControllable_def]
    refine fun x Ω hΩ ↦ ⟨(1, fun _ ↦ (-2 : ℝ) • x), ?_⟩
    rw [Dynamics.mem_hittingFeasible_iff, Dynamics.autonomousRollout_succ,
      Dynamics.autonomousRollout_zero, show f x ((-2 : ℝ) • x) = 0 by ext i; simp [f]]
    exact interior_subset hΩ
  have hc_pos : CostPositiveDefinite c := by
    rw [costPositiveDefinite_def]; refine ⟨by simp [c], fun x u hne ↦ ?_⟩; dsimp [c]
    by_cases hx0 : x 0 = 0
    · have : 0 < (u 0) ^ 2 :=
        sq_pos_of_ne_zero fun h ↦ hne (Prod.ext (fin1_eq_of_zero hx0) (fin1_eq_of_zero h))
      positivity
    · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hx0) (by positivity)) (sq_nonneg _)
  have hc_pos_eq := (costPositiveDefinite_def c).mp hc_pos
  have hcsmooth : ContDiffAt ℝ 2 (Function.uncurry c) (0, 0) :=
    (((by fun_prop : ContDiff ℝ 2 fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0) ^ 2).div
      (by fun_prop) fun p ↦ by positivity).add (by fun_prop)).contDiffAt
  have hfin_bound : ∀ z : Fin 1 → ℝ,
      ihocpExtendedValue f c z ≠ ⊤ ∧ ihocpOptCost f c z ≤ 5 * (z 0) ^ 2 := by
    intro z; let u : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then (-2 : ℝ) • z else 0
    have hu_succ : ∀ k : ℕ, u (k + 1) = 0 := fun k ↦ by simp [u]
    have hroll_ge1 : ∀ k : ℕ, Dynamics.autonomousRollout f z u (k + 1) = 0 := fun k ↦ by
      induction k with
      | zero => rw [Dynamics.autonomousRollout_succ,
        Dynamics.autonomousRollout_zero]; ext i; simp [f, u]
      | succ k ih => rw [Dynamics.autonomousRollout_succ, ih, hu_succ, hf0]
    have hhas : HasSum (fun t ↦ c (Dynamics.autonomousRollout f z u t) (u t)) (c z ((-2 : ℝ) • z))
      :=
      hasSum_single 0 fun t ht ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht; rw [hroll_ge1 k, hu_succ, hc_pos_eq.1]
    have hle : ihocpOptCost f c z ≤ c z ((-2 : ℝ) • z) := ihocpOptCost_def f c z ▸
      (Dynamics.infiniteHorizonOptCost_le_tsum hc_pos.nonneg hhas.summable).trans_eq hhas.tsum_eq
    have h1 : (z 0) ^ 2 / (1 + (z 0) ^ 4) ≤ (z 0) ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith [show 0 ≤ (z 0) ^ 4 by positivity])
    have h2 : (((-2 : ℝ) • z) 0) ^ 2 = 4 * (z 0) ^ 2 := by simp; ring
    dsimp [c] at hle
    exact ⟨ihocpExtendedValue_def f c z ▸
      (Dynamics.infiniteHorizonValue_ne_top_iff hc_pos.nonneg z).mpr ⟨u, hhas.summable⟩,
        by linarith⟩
  have hcont0 : ContinuousAt (ihocpOptCost f c) 0 := by
    rw [Metric.continuousAt_iff]; intro ε hε
    have hJ0 : ihocpOptCost f c 0 = 0 :=
      ihocpOptCost_def f c 0 ▸ Dynamics.infiniteHorizonOptCost_zero hf0 hc_pos_eq.1
    refine ⟨Real.sqrt (ε / 5), Real.sqrt_pos.mpr (by positivity), fun {z} hz ↦ ?_⟩
    rw [dist_zero_right, norm_fin1] at hz
    have hsq : (z 0) ^ 2 < ε / 5 := by
      rw [← sq_abs (z 0)]
      have hlt := sq_lt_sq' (by linarith [abs_nonneg (z 0), Real.sqrt_nonneg (ε / 5)]) hz
      rwa [Real.sq_sqrt (by positivity)] at hlt
    rw [hJ0, Real.dist_0_eq_abs, abs_of_nonneg (ihocpOptCost_def f c z ▸
      Dynamics.infiniteHorizonOptCost_nonneg f c z)]
    linarith [(hfin_bound z).2]
  have hnot_sep : ¬ CostRadiallySeparated c := by
    rw [costRadiallySeparated_def]; intro hsep; obtain ⟨η, hη_pos, hη⟩ := hsep 1 zero_lt_one
    let K : ℝ := max 1 (1 / Real.sqrt η + 1)
    have hK_pos : 0 < K := by linarith [le_max_left (1 : ℝ) (1 / Real.sqrt η + 1)]
    have hle := hη ![K] 0 <| by
      rw [norm_fin1, Matrix.cons_val_zero, abs_of_pos hK_pos]; exact le_max_left _ _
    dsimp [c] at hle; norm_num only [Matrix.cons_val_zero, Pi.zero_apply] at hle
    have hinv : 1 / K < Real.sqrt η := by
      rw [div_lt_iff₀ hK_pos]; linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr hη_pos)).mp
        (lt_of_lt_of_le (by linarith) (le_max_right 1 (1 / Real.sqrt η + 1)))]
    have hinv_sq : 1 / K ^ 2 < η := by
      have h1 := sq_lt_sq' (by linarith [show 0 ≤ 1 / K by positivity, Real.sqrt_nonneg η]) hinv
      rwa [Real.sq_sqrt hη_pos.le, div_pow, one_pow] at h1
    have hlt_inv : K ^ 2 / (1 + K ^ 4) < 1 / K ^ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hJ2 : ihocpOptCost f c ![2] ≤ 1 / 3 :=
    ihocp_bound_at_two (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hc_pos.nonneg
  have hnot_gas : ∀ π : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      Dynamics.IsBellmanPolicy f c (ihocpOptCost f c) π →
        ¬ Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) := by
    intro π hB hgas; let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ f x (π x)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hgas.2.2 ![2]) 2 (by norm_num)
    obtain ⟨k, _, hk_ge, hk1_lt⟩ := exists_drop_step (s := fun t ↦ g^[t] ![2])
      (by norm_num) (by simpa [dist_zero_right, norm_fin1] using hT T le_rfl)
    have hcost_gt := step_drop_cost_gt_four (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk_ge
      (show |f (g^[k] ![2]) (π (g^[k] ![2])) 0| < 2 by
        change |g (g^[k] ![2]) 0| < 2; rw [← Function.iterate_succ_apply' g k ![2]]; exact hk1_lt)
    have hle_sum : c (g^[k] ![2]) (π (g^[k] ![2])) ≤
        ∑ t ∈ Finset.range (k + 1), c (g^[t] ![2]) (π (g^[t] ![2])) :=
      Finset.single_le_sum (f := fun t ↦ c (g^[t] ![2]) (π (g^[t] ![2])))
        (fun t _ ↦ hc_pos.nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have htel := hB.sum_stageCost_eq_sub ![2] (k + 1)
    have hJnn : 0 ≤ ihocpOptCost f c (g^[k + 1] ![2]) :=
      ihocpOptCost_def f c _ ▸ Dynamics.infiniteHorizonOptCost_nonneg f c _
    linarith
  have hnot_tend : P.PosDef ∧ ¬ Tendsto (fun M : ℝ ↦ acocpOptCost f c P M ![2]) (𝓝[>] 0)
      (𝓝 (ihocpOptCost f c ![2])) := by
    refine ⟨Matrix.PosDef.one, fun htend ↦ ?_⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp htend 3 (by norm_num)))
    let M : ℝ := min (1 / 2) (r / 2); have hM_pos : 0 < M := lt_min (by norm_num) (half_pos hr_pos)
    have hM_le1 : M ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hM_dist : dist M 0 < r := by
      rw [Real.dist_0_eq_abs,
        abs_of_pos hM_pos]; exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
    have hM_lt3 : acocpOptCost f c P M ![2] - ihocpOptCost f c ![2] < 3 :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hr hM_dist hM_pos)
    have hM_ge4 : 4 ≤ acocpOptCost f c P M ![2] := by
      rw [acocpOptCost_def, Dynamics.hittingLevelValue_def]
      have hfeas : (Dynamics.hittingFeasible f
          (Dynamics.hittingLevelSet (linearTerminalCost P) M) ![2]).Nonempty := by
        rw [← terminalEllipsoid_def]; exact (globalFiniteTimeControllable_def f).mp hctrl ![2]
          (terminalEllipsoid P M) (zero_mem_interior_terminalEllipsoid P hM_pos)
      refine le_csInf (hfeas.image _) ?_; rintro _ ⟨⟨T, u⟩, hTu, rfl⟩; dsimp only
      rw [Dynamics.mem_hittingFeasible_iff, Dynamics.mem_hittingLevelSet_iff,
        linearTerminalCost_def] at hTu
      have hW_T : (Dynamics.autonomousRollout f ![2] u T 0) ^ 2 ≤ M := by
        simpa [P, dotProduct, sq] using hTu
      have hT_abs : |Dynamics.autonomousRollout f ![2] u T 0| ≤ 1 := by
        rw [← sq_abs] at hW_T; nlinarith [abs_nonneg (Dynamics.autonomousRollout f ![2] u T 0)]
      obtain ⟨k, hk_lt, hk_ge, hk1_lt⟩ := exists_drop_step
        (s := Dynamics.autonomousRollout f ![2] u) (by norm_num) (hT_abs.trans_lt (by norm_num))
      have hcost_gt := step_drop_cost_gt_four (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hk_ge hk1_lt
      have hle_sum : c (Dynamics.autonomousRollout f ![2] u k) (u k) ≤
          ∑ t ∈ Finset.range T, c (Dynamics.autonomousRollout f ![2] u t) (u t) :=
        Finset.single_le_sum (fun t _ ↦ hc_pos.nonneg _ _) (Finset.mem_range.mpr hk_lt)
      rw [Dynamics.hittingCost_def]
      linarith [hM_pos.le.trans (le_max_right
        (linearTerminalCost P (Dynamics.autonomousRollout f ![2] u T)) M)]
    linarith
  exact ⟨hf0, hfsmooth, hlin_ctrl, hctrl, hc_pos, hcsmooth, fun z ↦ (hfin_bound z).1, hcont0,
    hnot_sep, hnot_gas, hnot_tend⟩

end WithoutRadialSeparation

/-! ### 2. Necessity of `ContinuousAt (ihocpOptCost f c) 0` in Corollary 1 -/

section WithoutContinuityAtZero

private lemma sum_range_four_pow (m : ℕ) (a : ℝ) :
    ∑ t ∈ Finset.range m, (4 : ℝ) ^ t * a = ((4 : ℝ) ^ m - 1) / 3 * a := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring

private lemma doubling_optCost_lt_ten {f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : ∀ x u, f x u = ![2 * x 0 + (x 0) ^ 2 * u 0]) {c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    (hc : ∀ x u, c x u = (x 0) ^ 2 + (u 0) ^ 2) (hc_nn : ∀ x u, 0 ≤ c x u)
    {x : Fin 1 → ℝ} (hx_pos : 0 < |x 0|) (hx_lt : |x 0| < 1) : ihocpOptCost f c x < 10 := by
  have hS : ∃ k : ℕ, 1 ≤ (2 : ℝ) ^ k * |x 0| := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / |x 0|) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, ((div_lt_iff₀ hx_pos).mp hk).le⟩
  let K : ℕ := Nat.find hS; have hK_ge : 1 ≤ (2 : ℝ) ^ K * |x 0| := Nat.find_spec hS
  have hK_ne : K ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, one_mul] at hK_ge; linarith
  obtain ⟨k₀, hk₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero hK_ne
  have hk₀_lt : (2 : ℝ) ^ k₀ * |x 0| < 1 := by
    by_contra hge; push Not at hge; exact Nat.find_min hS (by omega) hge
  let yK : ℝ := (2 : ℝ) ^ (k₀ + 1) * x 0
  have hyK_ne : yK ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (abs_pos.mp hx_pos)
  let u : ℕ → Fin 1 → ℝ := fun t ↦ if t = k₀ + 1 then ![-(2 / yK)] else 0
  have hu_ne : ∀ t, t ≠ k₀ + 1 → u t = 0 := fun t ht ↦ by simp [u, ht]
  have hroll_le : ∀ t ≤ k₀ + 1, Dynamics.autonomousRollout f x u t 0 = (2 : ℝ) ^ t * x 0 :=
    fun t ht ↦ by induction t with | zero => simp | succ t ih =>
      have ht_lt : t < k₀ + 1 := Nat.lt_of_succ_le ht
      rw [Dynamics.autonomousRollout_succ, hf, ih ht_lt.le,
        hu_ne t ht_lt.ne]; simp [pow_succ']; ring
  have hroll_ge : ∀ m : ℕ, Dynamics.autonomousRollout f x u (k₀ + 2 + m) = 0 := fun m ↦ by
    induction m with
    | zero =>
      rw [Dynamics.autonomousRollout_succ, hf, hroll_le (k₀ + 1) le_rfl]
      ext i; fin_cases i; dsimp [u]; simp only [↓reduceIte, Matrix.cons_val_zero]
      change 2 * yK + yK ^ 2 * -(2 / yK) = 0; field_simp [hyK_ne]; ring
    | succ m ih =>
      rw [← Nat.add_assoc, Dynamics.autonomousRollout_succ, ih, hf, hu_ne _ (by omega)]
      ext i; fin_cases i; simp
  have hhas : HasSum (fun t ↦ c (Dynamics.autonomousRollout f x u t) (u t))
      (∑ t ∈ Finset.range (k₀ + 2), c (Dynamics.autonomousRollout f x u t) (u t)) :=
    hasSum_sum_of_ne_finset_zero fun t ht ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp ht))
      rw [hroll_ge m, hu_ne _ (by omega), hc]; simp
  have hle_sum : ihocpOptCost f c x ≤
      ∑ t ∈ Finset.range (k₀ + 2), c (Dynamics.autonomousRollout f x u t) (u t) :=
    ihocpOptCost_def f c x ▸
      (Dynamics.infiniteHorizonOptCost_le_tsum hc_nn hhas.summable).trans_eq hhas.tsum_eq
  have hsplit : (∑ t ∈ Finset.range (k₀ + 2), c (Dynamics.autonomousRollout f x u t) (u t)) =
      (∑ t ∈ Finset.range (k₀ + 1), ((2 : ℝ) ^ t * x 0) ^ 2) + (yK ^ 2 + (-(2 / yK)) ^ 2) := by
    rw [Finset.sum_range_succ]; congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t < k₀ + 1 := Finset.mem_range.mp ht
      rw [hc, hroll_le t ht_lt.le, hu_ne t ht_lt.ne]; simp
    · rw [hc, hroll_le (k₀ + 1) le_rfl]; simp [u, yK]
  have hgeom_lt : (∑ t ∈ Finset.range (k₀ + 1), ((2 : ℝ) ^ t * x 0) ^ 2) < 4 / 3 := by
    rw [show (∑ t ∈ Finset.range (k₀ + 1), ((2 : ℝ) ^ t * x 0) ^ 2) =
        ∑ t ∈ Finset.range (k₀ + 1), (4 : ℝ) ^ t * (x 0) ^ 2 from Finset.sum_congr rfl fun t _ ↦ by
          rw [mul_pow, show ((2 : ℝ) ^ t) ^ 2 = (4 : ℝ) ^ t by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num], sum_range_four_pow]
    have hk₀_sq : (2 : ℝ) ^ (2 * k₀) * (x 0) ^ 2 < 1 := by
      have hsq := sq_lt_sq' (by linarith [show 0 ≤ (2 : ℝ) ^ k₀ * |x 0| by positivity]) hk₀_lt
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm k₀ 2] at hsq; simpa using hsq
    have h4pow : (4 : ℝ) ^ (k₀ + 1) * (x 0) ^ 2 = 4 * ((2 : ℝ) ^ (2 * k₀) * (x 0) ^ 2) := by
      rw [pow_succ', show (4 : ℝ) ^ k₀ = (2 : ℝ) ^ (2 * k₀) by rw [pow_mul]; norm_num]; ring
    nlinarith [sq_nonneg (x 0)]
  have hyK_abs_ge : 1 ≤ |yK| := by simpa [yK, hk₀_eq, abs_mul, abs_pow] using hK_ge
  have hyK_abs_lt : |yK| < 2 := by
    rw [show |yK| = 2 * ((2 : ℝ) ^ k₀ * |x 0|) by simp [yK, abs_mul, abs_pow, pow_succ']; ring]
    linarith
  have hyK_sq_ge : 1 ≤ yK ^ 2 := by rw [← sq_abs yK]; nlinarith
  have hyK_sq_lt : yK ^ 2 < 4 := by rw [← sq_abs yK]; nlinarith [abs_nonneg yK]
  have hinv_le : (-(2 / yK)) ^ 2 ≤ 4 := by
    rw [neg_sq, div_pow, show (2 : ℝ) ^ 2 =
      4 by norm_num]; exact div_le_self (by norm_num) hyK_sq_ge
  linarith

private lemma step_expand_of_small {f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (hf : ∀ x u, f x u = ![2 * x 0 + (x 0) ^ 2 * u 0])
    {x u : Fin 1 → ℝ} (hx_pos : 0 < |x 0|) (hx_lt : |x 0| < 1 / 4) (hu_lt : |u 0| < 4) :
    |x 0| < |f x u 0| := by
  have hfx : f x u 0 = x 0 * (2 + x 0 * u 0) := by rw [hf]; simp only [Matrix.cons_val_zero]; ring
  have hprod : |x 0 * u 0| < 1 := by
    rw [abs_mul]; linarith [mul_lt_mul'' hx_lt hu_lt (abs_nonneg _) (abs_nonneg _)]
  have hfac : 1 < 2 + x 0 * u 0 := by linarith [(abs_lt.mp hprod).1]
  rw [hfx, abs_mul, abs_of_pos (show 0 < 2 + x 0 * u 0 by linarith)]
  exact (lt_mul_iff_one_lt_right hx_pos).mpr hfac

/-- **Sharpness of `ContinuousAt (ihocpOptCost f c) 0` in Corollary 1**: on `Fin 1 → ℝ`,
`f x u = ![2 * x 0 + (x 0)^2 * u 0]` and `c = quadraticStageCost 1 1` satisfy `f 0 0 = 0`,
`ContDiffAt ℝ 2` at `(0, 0)`, `CostPositiveDefinite c`, `CostRadiallySeparated c`, and everywhere
finite `ihocpExtendedValue`, yet `ihocpOptCost f c` is discontinuous at `0` (`≥ 1 / 16` for
`0 < |x 0| < 1 / 4`) and every Bellman policy fails `IsDiscreteGAS` (remaining expanding on
`0 < |x 0| < 1 / 4`). -/
theorem corollary1_without_continuity_at_zero_false :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x u ↦ ![2 * x 0 + (x 0) ^ 2 * u 0]
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      quadraticStageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    f 0 0 = 0 ∧ ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) ∧
      CostPositiveDefinite c ∧ CostRadiallySeparated c ∧
      (∀ z, ihocpExtendedValue f c z ≠ ⊤) ∧ ¬ ContinuousAt (ihocpOptCost f c) 0 ∧
      ∀ π : (Fin 1 → ℝ) → (Fin 1 → ℝ),
        Dynamics.IsBellmanPolicy f c (ihocpOptCost f c) π →
          ¬ Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) := by
  intro f c
  have hf0 : f 0 0 = 0 := by ext i; fin_cases i; simp [f]
  have hfsmooth : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0) := by
    have heq : Function.uncurry f = fun (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (_ : Fin 1) ↦
        2 * p.1 0 + (p.1 0) ^ 2 * p.2 0 := by ext p i; fin_cases i; rfl
    rw [heq]; exact (contDiff_pi.mpr fun _ ↦ by fun_prop).contDiffAt
  have hc_pos : CostPositiveDefinite c :=
    quadraticStageCost_costPositiveDefinite Matrix.PosDef.one Matrix.PosDef.one
  have hc_pos_eq := (costPositiveDefinite_def c).mp hc_pos
  have hc_eq : ∀ x u : Fin 1 → ℝ, c x u = (x 0) ^ 2 + (u 0) ^ 2 := quad_fin1
  have hc_sep : CostRadiallySeparated c :=
    quadraticStageCost_costRadiallySeparated Matrix.PosDef.one Matrix.PosDef.one
  have hfin : ∀ z, ihocpExtendedValue f c z ≠ ⊤ := by
    intro z; rw [ihocpExtendedValue_def, Dynamics.infiniteHorizonValue_ne_top_iff hc_pos.nonneg]
    by_cases hz : z 0 = 0
    · refine ⟨fun _ ↦ 0, ?_⟩; obtain rfl : z = 0 := fin1_eq_of_zero hz
      have h0 : ∀ t, Dynamics.autonomousRollout f 0 (fun _ ↦ (0 : Fin 1 → ℝ)) t = 0 := fun t ↦ by
        induction t with | zero => rfl | succ t ih => rw [Dynamics.autonomousRollout_succ, ih, hf0]
      simp_rw [h0, hc_pos_eq.1]; exact summable_zero
    · let u : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then ![-(2 / z 0)] else 0
      have hu_succ : ∀ k : ℕ, u (k + 1) = 0 := fun k ↦ by simp [u]
      refine ⟨u, (hasSum_single 0 fun t ht ↦ ?_).summable⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      have hroll : ∀ k : ℕ, Dynamics.autonomousRollout f z u (k + 1) = 0 := fun k ↦ by
        induction k with
        | zero => rw [Dynamics.autonomousRollout_succ, Dynamics.autonomousRollout_zero]
                  ext i; fin_cases i; dsimp [f, u]; field_simp [hz]; ring
        | succ k ih => rw [Dynamics.autonomousRollout_succ, ih, hu_succ, hf0]
      rw [hroll k, hu_succ, hc_pos_eq.1]
  have hcost_ge : ∀ x : Fin 1 → ℝ, 0 < |x 0| → |x 0| < 1 / 4 →
      1 / 16 ≤ ihocpOptCost f c x := by
    intro x hx_pos hx_lt
    have hex := (Dynamics.infiniteHorizonValue_ne_top_iff hc_pos.nonneg x).mp
      (by simpa [ihocpExtendedValue_def] using hfin x)
    rw [ihocpOptCost_def, Dynamics.infiniteHorizonOptCost_eq_sInf hc_pos.nonneg hex]
    refine le_csInf (Set.Nonempty.image _ hex) ?_; rintro _ ⟨u, hu, rfl⟩; dsimp only
    by_contra hlt; push Not at hlt
    have hterm_lt : ∀ t : ℕ, c (Dynamics.autonomousRollout f x u t) (u t) < 1 / 16 := fun t ↦
      (hu.le_tsum t fun s _ ↦ hc_pos.nonneg _ _).trans_lt hlt
    have hx_mono : ∀ t : ℕ, |x 0| ≤ |Dynamics.autonomousRollout f x u t 0| := fun t ↦ by
      induction t with | zero => simp | succ t ih =>
        have hct := hterm_lt t; rw [hc_eq] at hct
        have hxt_lt : |Dynamics.autonomousRollout f x u t 0| < 1 / 4 := by
          have hsq : |Dynamics.autonomousRollout f x u t 0| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
            rw [sq_abs]; nlinarith [sq_nonneg (u t 0)]
          nlinarith [abs_nonneg (Dynamics.autonomousRollout f x u t 0)]
        have hut_lt : |u t 0| < 4 := by
          have hsq : |u t 0| ^ 2 < (4 : ℝ) ^ 2 := by
            rw [sq_abs]; nlinarith [sq_nonneg (Dynamics.autonomousRollout f x u t 0)]
          nlinarith [abs_nonneg (u t 0)]
        rw [Dynamics.autonomousRollout_succ]
        exact ih.trans (step_expand_of_small (fun _ _ ↦ rfl) (hx_pos.trans_le ih) hxt_lt hut_lt).le
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hu.tendsto_atTop_zero ((x 0) ^ 2)
      (sq_pos_of_ne_zero (abs_pos.mp hx_pos))
    have hT0 := hT T le_rfl; rw [Real.dist_0_eq_abs, abs_of_nonneg (hc_pos.nonneg _ _),
      hc_eq] at hT0
    have hsq : (x 0) ^ 2 ≤ (Dynamics.autonomousRollout f x u T 0) ^ 2 := by
      rw [← sq_abs (x 0), ← sq_abs (Dynamics.autonomousRollout f x u T 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx_mono T) 2
    linarith [sq_nonneg (u T 0)]
  have hnot_cont0 : ¬ ContinuousAt (ihocpOptCost f c) 0 := by
    intro hcont0
    have hJ0 : ihocpOptCost f c 0 = 0 :=
      ihocpOptCost_def f c 0 ▸ Dynamics.infiniteHorizonOptCost_zero hf0 hc_pos_eq.1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 (1 / 16) (by norm_num)
    let r : ℝ := min (1 / 8) (δ / 2); have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
    have hlt := hδ (x := ![r]) <| by
      rw [dist_zero_right, norm_fin1, Matrix.cons_val_zero, abs_of_pos hr_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    rw [hJ0, Real.dist_0_eq_abs, abs_of_nonneg (ihocpOptCost_def f c _ ▸
      Dynamics.infiniteHorizonOptCost_nonneg f c _)] at hlt
    have hr_lt : |((![r] : Fin 1 → ℝ)) 0| < 1 / 4 := by
      rw [Matrix.cons_val_zero, abs_of_pos hr_pos]; exact (min_le_left _ _).trans_lt (by norm_num)
    linarith [hcost_ge ![r] (by simpa using abs_pos.mpr hr_pos.ne') hr_lt]
  have hnot_gas : ∀ π : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      Dynamics.IsBellmanPolicy f c (ihocpOptCost f c) π →
        ¬ Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) := by
    intro π hB hgas; let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ f x (π x)
    obtain ⟨δ, hδ_pos, hδ⟩ := hgas.2.1 (1 / 4) (by norm_num)
    let r : ℝ := min (1 / 8) (δ / 2); have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
    let x₀ : Fin 1 → ℝ := ![r]
    have hx₀_dist : dist x₀ 0 < δ := by
      rw [dist_zero_right, norm_fin1]; dsimp [x₀]; rw [abs_of_pos hr_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hx₀_pos : 0 < |x₀ 0| := by dsimp [x₀]; rwa [abs_of_pos hr_pos]
    have htrap : ∀ t : ℕ, |g^[t] x₀ 0| < 1 / 4 := fun t ↦ by
      simpa [dist_zero_right, norm_fin1] using hδ x₀ hx₀_dist t
    have hgrow : ∀ t : ℕ, |x₀ 0| ≤ |g^[t] x₀ 0| := fun t ↦ by
      induction t with | zero => simp | succ t ih =>
        have hxt_pos : 0 < |g^[t] x₀ 0| := hx₀_pos.trans_le ih
        have hxt_lt : |g^[t] x₀ 0| < 1 / 4 := htrap t
        have hJ_lt := doubling_optCost_lt_ten (fun _ _ ↦ rfl) hc_eq hc_pos.nonneg hxt_pos
          (hxt_lt.trans (by norm_num))
        have hB_t := (hB (g^[t] x₀)).1
        have hJ_nn : 0 ≤ ihocpOptCost f c (f (g^[t] x₀) (π (g^[t] x₀))) :=
          ihocpOptCost_def f c _ ▸ Dynamics.infiniteHorizonOptCost_nonneg f c _
        have hc_lt : c (g^[t] x₀) (π (g^[t] x₀)) < 10 := by linarith
        rw [hc_eq] at hc_lt
        have hu_lt : |π (g^[t] x₀) 0| < 4 := by
          have hsq : |π (g^[t] x₀) 0| ^ 2 < (4 : ℝ) ^ 2 := by
            rw [sq_abs]; nlinarith [sq_nonneg (g^[t] x₀ 0)]
          nlinarith [abs_nonneg (π (g^[t] x₀) 0)]
        rw [Function.iterate_succ_apply']
        exact ih.trans (step_expand_of_small (fun _ _ ↦ rfl) hxt_pos hxt_lt hu_lt).le
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hgas.2.2 x₀) r hr_pos
    have hT_lt := hT T le_rfl; rw [dist_zero_right, norm_fin1] at hT_lt
    linarith [show r ≤ |g^[T] x₀ 0| by simpa [x₀, abs_of_pos hr_pos] using hgrow T]
  exact ⟨hf0, hfsmooth, hc_pos, hc_sep, hfin, hnot_cont0, hnot_gas⟩

end WithoutContinuityAtZero

/-! ### 3. Necessity of nonnegativity `0 ≤ J_inf` in `\eqref{eq.suboptimal_bellman}` -/

section SuboptimalWithoutNonneg

/-- **Sharpness of `0 ≤ J_inf` in `\eqref{eq.suboptimal_bellman}`**: on `Fin 1 → ℝ`, the
expanding system `f x u = √2 • x` with positive-definite radially separated quadratic cost
`c = quadraticStageCost 1 1` admits the negative Bellman solution `J_inf x = -(x ⬝ᵥ x)` and
`π x = 0`, satisfying `J_inf 0 = 0`, `ContinuousAt J_inf 0`, `IsBellmanPolicy f c J_inf π`, and
`J_inf x = ⨅ u, (c x u + J_inf (f x u))`, while failing `IsDiscreteGAS`. -/
theorem suboptimalBellman_without_nonneg_false :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ (Real.sqrt 2) • x
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      quadraticStageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let J_inf : (Fin 1 → ℝ) → ℝ := fun x ↦ -(x ⬝ᵥ x)
    let π : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
    CostPositiveDefinite c ∧ CostRadiallySeparated c ∧ J_inf 0 = 0 ∧ ContinuousAt J_inf 0 ∧
      Dynamics.IsBellmanPolicy f c J_inf π ∧
      (∀ x, J_inf x = ⨅ u, (c x u + J_inf (f x u))) ∧
      ¬ Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) := by
  intro f c J_inf π
  have hc_eq : ∀ x u : Fin 1 → ℝ, c x u = (x 0) ^ 2 + (u 0) ^ 2 := quad_fin1
  have hJ_cont : ContinuousAt J_inf 0 := by
    rw [show J_inf = fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2 by ext x; simp [J_inf, dotProduct, sq]]
    exact ((continuous_apply 0).pow 2).neg.continuousAt
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hstep_id : ∀ x u : Fin 1 → ℝ, c x u + J_inf (f x u) = J_inf x + (u 0) ^ 2 := fun x u ↦ by
    rw [hc_eq]; dsimp [J_inf, f]; simp only [dotProduct, Fin.sum_univ_one, Fin.isValue,
      Pi.smul_apply, smul_eq_mul]
    rw [show Real.sqrt 2 * x 0 * (Real.sqrt 2 * x 0) = Real.sqrt 2 ^ 2 * (x 0) ^ 2 by ring, hsq2]
    ring
  have hB : Dynamics.IsBellmanPolicy f c J_inf π := fun x ↦
    ⟨by rw [hstep_id]; simp [π], fun u ↦ by rw [hstep_id]; linarith [sq_nonneg (u 0)]⟩
  have hnot_gas : ¬ Dynamics.IsDiscreteGAS (fun x ↦ f x (π x)) := by
    intro hgas; let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ f x (π x)
    have hg_iter : ∀ t : ℕ, g^[t] ![1] = ((Real.sqrt 2) ^ t) • ![1] := fun t ↦ by
      induction t with | zero => simp | succ t ih =>
        rw [Function.iterate_succ_apply', ih]; dsimp [g, f]; rw [smul_smul, pow_succ']
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hgas.2.2 ![1]) 1 zero_lt_one
    have hlt := hT T le_rfl; rw [hg_iter T, dist_zero_right, norm_fin1, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one, abs_of_nonneg (by positivity)] at hlt
    linarith [one_le_pow₀ (show 1 ≤ Real.sqrt 2 by nlinarith [Real.sqrt_nonneg 2, hsq2]) (n := T)]
  exact ⟨quadraticStageCost_costPositiveDefinite Matrix.PosDef.one Matrix.PosDef.one,
    quadraticStageCost_costRadiallySeparated Matrix.PosDef.one Matrix.PosDef.one,
    by simp [J_inf], hJ_cont, hB, hB.isBellmanFunction.2, hnot_gas⟩

end SuboptimalWithoutNonneg

/-! ### 4. Necessity of local Lyapunov decrease in Assumption 4 -/

section Assumption4WithoutLyapunov

/-- **Sharpness of local Lyapunov decrease in Assumption 4**: on `Fin 1 → ℝ`, taking
`W x = x ⬝ᵥ x`, `M = 1`, `δ = 1`, `f x u = if x ∈ hittingLevelSet W 1 then x + u else u`,
`c = quadraticStageCost 1 1`, and `π_loc = π_out = 0` satisfies `CostPositiveDefinite c`,
`CostRadiallySeparated c`, `GlobalFiniteTimeControllable f`, `0 ∈ interior (hittingLevelSet W 1)`,
`ForwardInvarianceAssumption f c W 1 1 π_loc`, equilibrium/positivity/continuity of `W`, and the
outer Bellman inequality for `π_out`, yet `![1]` is a nonzero fixed point of the composite
closed-loop system, refuting `IsDiscreteGAS`. -/
theorem assumption4_forwardInvariance_without_lyapunov_false :
    let W : (Fin 1 → ℝ) → ℝ := fun x ↦ x ⬝ᵥ x
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := by
      classical exact fun x u ↦ if x ∈ Dynamics.hittingLevelSet W 1 then x + u else u
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      quadraticStageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let π_loc : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
    let π_out : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
    CostPositiveDefinite c ∧ CostRadiallySeparated c ∧ GlobalFiniteTimeControllable f ∧
      (0 : Fin 1 → ℝ) ∈ interior (Dynamics.hittingLevelSet W 1) ∧
      ForwardInvarianceAssumption f c W 1 1 π_loc ∧ f 0 (π_loc 0) = 0 ∧
      ContinuousAt W 0 ∧ W 0 = 0 ∧ (∀ x ∈ Dynamics.hittingLevelSet W 1, 0 ≤ W x) ∧
      (∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W 1, r ≤ ‖x‖ → η ≤ W x) ∧
      (∀ x ∉ Dynamics.hittingLevelSet W 1,
        c x (π_out x) + Dynamics.hittingLevelValue f c W 1 (f x (π_out x)) ≤
          Dynamics.hittingLevelValue f c W 1 x) ∧
      ∀ [DecidablePred (· ∈ Dynamics.hittingLevelSet W 1)],
        ¬ Dynamics.IsDiscreteGAS
          (fun x ↦ f x (if x ∈ Dynamics.hittingLevelSet W 1 then π_loc x else π_out x)) := by
  classical
  intro W f c π_loc π_out
  have hW_eq : W = linearTerminalCost (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext x; simp [W, linearTerminalCost_def]
  have hW_sq : ∀ x : Fin 1 → ℝ, W x = (x 0) ^ 2 := fun x ↦ by simp [W, dotProduct, sq]
  have hc_pos : CostPositiveDefinite c :=
    quadraticStageCost_costPositiveDefinite Matrix.PosDef.one Matrix.PosDef.one
  have hc_eq : ∀ x u : Fin 1 → ℝ, c x u = (x 0) ^ 2 + (u 0) ^ 2 := quad_fin1
  have hctrl : GlobalFiniteTimeControllable f := by
    rw [globalFiniteTimeControllable_def]; intro x Ω hΩ
    refine ⟨(1, fun _ ↦ if x ∈ Dynamics.hittingLevelSet W 1 then -x else 0), ?_⟩
    rw [Dynamics.mem_hittingFeasible_iff, Dynamics.autonomousRollout_succ,
      Dynamics.autonomousRollout_zero, show f x (if x ∈ Dynamics.hittingLevelSet W 1 then -x
        else 0) = 0 by dsimp [f]; split_ifs <;> simp]
    exact interior_subset hΩ
  have h0_int : (0 : Fin 1 → ℝ) ∈ interior (Dynamics.hittingLevelSet W 1) := by
    rw [hW_eq, ← terminalEllipsoid_def]
    exact zero_mem_interior_terminalEllipsoid (1 : Matrix (Fin 1) (Fin 1) ℝ) zero_lt_one
  have hfi : ForwardInvarianceAssumption f c W 1 1 π_loc := by
    rw [forwardInvarianceAssumption_def]
    refine ⟨fun x hx ↦ by dsimp [f, π_loc]; simp [hx], fun x hx ↦ ?_, fun x hx u ↦ ?_⟩
    · rw [Dynamics.mem_hittingLevelSet_iff] at hx; rw [hc_eq, ← hW_sq x]; simpa [π_loc] using hx
    · rw [Dynamics.mem_hittingLevelSet_iff] at hx; push Not at hx
      rw [hc_eq, ← hW_sq x]; linarith [sq_nonneg (u 0)]
  have hW_cont : ContinuousAt W 0 := by
    rw [show W = fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 from funext hW_sq]
    exact ((continuous_apply 0).pow 2).continuousAt
  have hW_pos : ∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W 1, r ≤ ‖x‖ → η ≤ W x :=
    fun r hr ↦ ⟨r ^ 2, sq_pos_of_pos hr, fun x _ hxr ↦ by
      rw [hW_sq, ← sq_abs (x 0)]; rw [norm_fin1] at hxr; exact pow_le_pow_left₀ hr.le hxr 2⟩
  have hB_out : ∀ x ∉ Dynamics.hittingLevelSet W 1,
      c x (π_out x) + Dynamics.hittingLevelValue f c W 1 (f x (π_out x)) ≤
        Dynamics.hittingLevelValue f c W 1 x := by
    intro x hx
    have hfx0 : f x (π_out x) = 0 := by dsimp [f, π_out]; simp [hx]
    rw [hfx0, Dynamics.hittingLevelValue_eq_of_mem hc_pos.nonneg (interior_subset h0_int),
      show c x (π_out x) = W x by simp [hc_eq, hW_sq, π_out]]
    have hfeas :=
      (globalFiniteTimeControllable_def f).mp hctrl x (Dynamics.hittingLevelSet W 1) h0_int
    rw [Dynamics.hittingLevelValue_def]; refine le_csInf (hfeas.image _) ?_
    rintro _ ⟨⟨T, u⟩, hTu, rfl⟩; dsimp only
    cases T with
    | zero => exact (hx hTu).elim
    | succ S =>
      rw [Dynamics.hittingCost_succ]
      have hcu : W x ≤ c x (u 0) := by rw [hc_eq, hW_sq]; linarith [sq_nonneg (u 0 0)]
      have htail : 1 ≤ Dynamics.hittingCost f c W 1 (f x (u 0)) S (fun t ↦ u (t + 1)) := by
        rw [Dynamics.hittingCost_def]
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.range S,
            c (Dynamics.autonomousRollout f (f x (u 0)) (fun t ↦ u (t + 1)) t) (u (t + 1)) :=
          Finset.sum_nonneg fun t _ ↦ hc_pos.nonneg _ _
        linarith [le_max_right
          (W (Dynamics.autonomousRollout f (f x (u 0)) (fun t ↦ u (t + 1)) S)) (1 : ℝ)]
      linarith
  have hnot_gas : ∀ [DecidablePred (· ∈ Dynamics.hittingLevelSet W 1)],
      ¬ Dynamics.IsDiscreteGAS
        (fun x ↦ f x (if x ∈ Dynamics.hittingLevelSet W 1 then π_loc x else π_out x)) := by
    intro _ hgas; let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun x ↦ f x (if x ∈ Dynamics.hittingLevelSet W 1 then π_loc x else π_out x)
    have h1_mem : (![1] : Fin 1 → ℝ) ∈ Dynamics.hittingLevelSet W 1 := by
      rw [Dynamics.mem_hittingLevelSet_iff, hW_sq]; norm_num
    have hg1 : g ![1] = ![1] := by dsimp [g, f, π_loc, π_out]; split_ifs <;> simp
    have hiter : ∀ t : ℕ, g^[t] ![1] = ![1] := fun t ↦ by
      induction t with | zero => rfl | succ t ih => rw [Function.iterate_succ_apply', ih, hg1]
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hgas.2.2 ![1]) 1 zero_lt_one
    have hlt := hT T le_rfl; rw [hiter T, dist_zero_right, norm_fin1, Matrix.cons_val_zero] at hlt
    norm_num at hlt
  exact ⟨hc_pos, quadraticStageCost_costRadiallySeparated Matrix.PosDef.one Matrix.PosDef.one,
    hctrl, h0_int, hfi, by simp [f, π_loc], hW_cont, by simp [W],
    fun x _ ↦ by rw [hW_sq]; positivity, hW_pos, hB_out, hnot_gas⟩

end Assumption4WithoutLyapunov

end Papers.arxiv_2510_08854
