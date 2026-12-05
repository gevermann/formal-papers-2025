module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravani Boddepalli, Prathamesh Kothavale,
   "Comparative Analysis of Discrete and Continuous Action Spaces in Reservoir Management and
   Inventory Control Problems", arXiv:2511.02093 (v1), https://arxiv.org/abs/2511.02093v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2511_02093.HybridMDP

/-!
# Benchmark Domains: Nonlinear Mars Rover and Two-Reservoir Water Management

This module formalizes the two continuous-action hybrid Markov decision process (CA-HMDP) benchmark
domains and their discrete-action counterparts:

1. **Nonlinear Continuous-Action Mars Rover** (`marsRoverHMDP : FactoredHMDP 1 1 1`): a hybrid
   boolean-continuous control problem with picture-status boolean `b`, continuous coordinate `x`,
   bounded step displacement `y ∈ [-10, 10]`, and piecewise quadratic reward `4 - x^2` on `[-2, 2]`
   when `!b`. We derive the exact closed-form piecewise quadratic value functions and greedy
   policies at horizons `1` and `2` (`marsRover_valueIterFrom_one_eq` and
   `marsRover_valueIterFrom_two_eq`), characterize their exact nonzero support up to `±12` and
   `±22` (`roverVal1Real_pos_iff` and `roverVal2Real_pos_iff`), and prove strict suboptimality of
   the boundary two-slice discretization `{-10, 10}` (`marsRover_twoSlice_lt_continuous`).
2. **Two-Reservoir Water Management** (`reservoirHMDP : FactoredHMDP 0 2 2`): a bivariate
   continuous-state, two-action (`drain(e)` and `no_drain(e)`) continuous-time control problem on
   the safe water-level box `[50, 4500]^2` with infeasible-transition penalty `⊥` (`-∞`). We prove
   equivalence with the linear constraint system, derive the exact closed-form horizon-1 value
   function and greedy policy (`reservoirHMDP_valueIter_one_eq`), prove the non-myopic horizon-2
   interleaving theorem at the high-downstream / low-upstream state `(4500, 50)`
   (`reservoirHMDP_valueIter_two_highLow`, uniquely attained by `no_drain(89 / 8)` followed by
   `drain(267 / 16)`), and establish uniform `O(1 / N)` discretization convergence over `N`-slice
   action grids (`reservoirHMDP_discValueIter_one_approx`).

## Main declarations

* `Papers.arxiv_2511_02093.roverBoolProb`, `Papers.arxiv_2511_02093.roverNextPos`,
  `Papers.arxiv_2511_02093.roverRewardReal`, `Papers.arxiv_2511_02093.marsRoverHMDP`, and
  `Papers.arxiv_2511_02093.marsRoverV0`: piecewise Bernoulli camera transition, bounded rover
  kinematics, quadratic reward, factored HMDP carrier, and terminal value initialization.
* `Papers.arxiv_2511_02093.roverVal1Real`, `Papers.arxiv_2511_02093.roverPolicy1`,
  `Papers.arxiv_2511_02093.roverVal2Real`, and `Papers.arxiv_2511_02093.roverPolicy2`:
  closed-form horizon-1 and horizon-2 value functions and optimal stage policies, verified in
  `marsRover_valueIterFrom_one_eq`, `marsRover_valueIterFrom_two_eq`, `roverVal1Real_pos_iff`,
  `roverVal2Real_pos_iff`, and `marsRover_twoSlice_lt_continuous`.
* `Papers.arxiv_2511_02093.inSafeReservoir`, `Papers.arxiv_2511_02093.reservoirReward`,
  `Papers.arxiv_2511_02093.reservoirContTrans`, and `Papers.arxiv_2511_02093.reservoirHMDP`:
  safe reservoir box `[50, 4500]^2`, linear feasibility equivalences `drainFeasible_iff` and
  `noDrainFeasible_iff`, extended-real reward, and factored HMDP carrier.
* `Papers.arxiv_2511_02093.reservoirMaxDrain`, `Papers.arxiv_2511_02093.reservoirPolicy1`,
  `Papers.arxiv_2511_02093.sHighLow`, and `Papers.arxiv_2511_02093.reservoirSliceGrid`:
  exact horizon-1 value function `reservoirHMDP_valueIter_one_eq`, non-myopic interleaving
  `reservoirHMDP_valueIter_two_highLow`, and uniform `O(1 / N)` grid convergence
  `reservoirHMDP_discValueIter_one_approx` and `reservoirHMDP_discValueIter_one_uniform_converges`.

## Source correspondence

* Nonlinear Continuous-Action Mars Rover dynamics, quadratic reward, exact horizon-1 and horizon-2
  closed-form value functions, support radii `±12` and `±22`, optimal piecewise policies, and
  2-slice boundary discretization `{-10, 10}` (`arXiv:2511.02093v1`, Section 5.1 `\label{results}`
  lines 1746–1818, Figure 8 `\label{fig:opt_graph}`, Figure 9 `\label{fig:opt_val_pol}`, and
  line 1857): `roverBoolProb`, `roverNextPos`, `roverRewardReal`, `marsRoverHMDP`, `marsRoverV0`,
  `marsRover_valueIterFrom_true_eq_zero`, `roverVal1Real`, `marsRover_valueIterFrom_one_eq`,
  `roverPolicy1`, `roverVal1Real_pos_iff`, `roverVal2Real`, `marsRover_valueIterFrom_two_eq`,
  `roverPolicy2`, `roverVal2Real_pos_iff`, `marsRover_twoSlice_lt_continuous`.
* Two-Reservoir Water Management piecewise linear dynamics, safe-level constraints, horizon-1
  closed-form drain policy, non-myopic multi-stage interleaving of `no_drain(e)` and `drain(e)`
  when `l₁` is high and `l₂` is low, and action-slice discretization convergence
  (`arXiv:2511.02093v1`, Section 5.1 lines 1819–1857 Equation (8) and Section 5.2 lines 1930–1983,
  Figure 14 `\label{fig:discreteplots}`, and Figure 15 `\label{fig:v2plots}`): `inSafeReservoir`,
  `drainFeasible_iff`, `noDrainFeasible_iff`, `reservoirReward`, `reservoirHMDP`,
  `reservoirMaxDrain`, `reservoirHMDP_valueIter_one_eq`, `sHighLow`,
  `reservoirHMDP_valueIter_one_highLow`, `reservoirHMDP_valueIter_two_highLow`,
  `reservoirSliceGrid`, `reservoirHMDP_discValueIter_one_approx`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_02093

/-! ### Domain 1: Nonlinear Continuous-Action Mars Rover -/

section MarsRover

/-- Conditional probability that the Mars Rover has taken its picture after the current step, given
prior picture indicator `b` and current rover coordinate `x`. -/
noncomputable def roverBoolProb (b : Bool) (x : ℝ) : ℝ :=
  if b ∨ (-2 ≤ x ∧ x ≤ 2) then 1 else 0

/-- Unfolding definition of `roverBoolProb`. -/
theorem roverBoolProb_def (b : Bool) (x : ℝ) :
    roverBoolProb b x = if b ∨ (-2 ≤ x ∧ x ≤ 2) then 1 else 0 := rfl

/-- Once `b = true`, the picture indicator remains `true` with probability `1`. -/
@[simp, grind =]
theorem roverBoolProb_true (x : ℝ) : roverBoolProb true x = 1 := by
  simp [roverBoolProb_def]

/-- Inside `[-2, 2]`, the camera triggers with probability `1`. -/
theorem roverBoolProb_of_mem_Icc (b : Bool) {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ 2) :
    roverBoolProb b x = 1 := by
  rw [roverBoolProb_def]; split_ifs with h
  · rfl
  · exact (h (Or.inr ⟨hx1, hx2⟩)).elim

/-- Outside `[-2, 2]` with `b = false`, the camera triggers with probability `0`. -/
theorem roverBoolProb_false_of_not_mem {x : ℝ} (hx : ¬(-2 ≤ x ∧ x ≤ 2)) :
    roverBoolProb false x = 0 := by
  simp [roverBoolProb_def, hx]

/-- `roverBoolProb` is always nonnegative. -/
theorem roverBoolProb_nonneg (b : Bool) (x : ℝ) : 0 ≤ roverBoolProb b x := by
  rw [roverBoolProb_def]; split_ifs <;> norm_num

/-- `roverBoolProb` never exceeds `1`. -/
theorem roverBoolProb_le_one (b : Bool) (x : ℝ) : roverBoolProb b x ≤ 1 := by
  rw [roverBoolProb_def]; split_ifs <;> norm_num

/-- Deterministic post-action continuous coordinate of the Mars Rover for current position `x` and
requested displacement `y` (valid on `[-10, 10]`, stationary outside `[-10, 10]`). -/
noncomputable def roverNextPos (x y : ℝ) : ℝ :=
  if -10 ≤ y ∧ y ≤ 10 then x + y else x

/-- Unfolding definition of `roverNextPos`. -/
theorem roverNextPos_def (x y : ℝ) :
    roverNextPos x y = if -10 ≤ y ∧ y ≤ 10 then x + y else x := rfl

/-- Zero displacement leaves the rover at position `x`. -/
@[simp, grind =]
theorem roverNextPos_zero (x : ℝ) : roverNextPos x 0 = x := by
  rw [roverNextPos_def]; split_ifs <;> norm_num

/-- Displacements inside `[-10, 10]` translate `x` to `x + y`. -/
theorem roverNextPos_of_mem_Icc (x : ℝ) {y : ℝ} (hy1 : -10 ≤ y) (hy2 : y ≤ 10) :
    roverNextPos x y = x + y := by
  rw [roverNextPos_def]; split_ifs with h
  · rfl
  · exact (h ⟨hy1, hy2⟩).elim

/-- Displacements outside `[-10, 10]` leave `x` unchanged. -/
theorem roverNextPos_of_not_mem (x : ℝ) {y : ℝ} (hy : ¬(-10 ≤ y ∧ y ≤ 10)) :
    roverNextPos x y = x := by
  rw [roverNextPos_def]; simp [hy]

private theorem abs_roverNextPos_ge (x y : ℝ) : |x| - 10 ≤ |roverNextPos x y| := by
  rw [roverNextPos_def]; split_ifs with hy
  · have hy_abs : |y| ≤ 10 := abs_le.mpr hy
    have htri : |x| ≤ |x + y| + |-y| := by simpa using abs_add_le (x + y) (-y)
    rw [abs_neg] at htri; linarith
  · linarith

/-- Real-valued immediate reward of the Mars Rover: `4 - x^2` when `!b` and `x ∈ [-2, 2]`, and `0`
otherwise. -/
noncomputable def roverRewardReal (b : Bool) (x : ℝ) : ℝ :=
  if !b ∧ -2 ≤ x ∧ x ≤ 2 then 4 - x ^ 2 else 0

/-- Unfolding definition of `roverRewardReal`. -/
theorem roverRewardReal_def (b : Bool) (x : ℝ) :
    roverRewardReal b x = if !b ∧ -2 ≤ x ∧ x ≤ 2 then 4 - x ^ 2 else 0 := rfl

/-- When the picture has already been taken (`b = true`), the immediate reward is `0`. -/
@[simp, grind =]
theorem roverRewardReal_true (x : ℝ) : roverRewardReal true x = 0 := by
  simp [roverRewardReal_def]

/-- When `b = false` and `x ∈ [-2, 2]`, the immediate reward equals `4 - x^2`. -/
theorem roverRewardReal_false_of_mem_Icc {x : ℝ} (hx1 : -2 ≤ x) (hx2 : x ≤ 2) :
    roverRewardReal false x = 4 - x ^ 2 := by
  rw [roverRewardReal_def]; split_ifs with h
  · rfl
  · exact (h ⟨by simp, hx1, hx2⟩).elim

/-- When `b = false` and `x ∉ [-2, 2]`, the immediate reward equals `0`. -/
theorem roverRewardReal_false_of_not_mem {x : ℝ} (hx : ¬(-2 ≤ x ∧ x ≤ 2)) :
    roverRewardReal false x = 0 := by
  rw [roverRewardReal_def]; split_ifs with h
  · exact (hx ⟨h.2.1, h.2.2⟩).elim
  · rfl

/-- `roverRewardReal` is nonnegative everywhere. -/
theorem roverRewardReal_nonneg (b : Bool) (x : ℝ) : 0 ≤ roverRewardReal b x := by
  rw [roverRewardReal_def]; split_ifs with h
  · nlinarith [h.2.1, h.2.2]
  · exact le_rfl

/-- `roverRewardReal` never exceeds `4`. -/
theorem roverRewardReal_le_four (b : Bool) (x : ℝ) : roverRewardReal b x ≤ 4 := by
  rw [roverRewardReal_def]; split_ifs
  · linarith [sq_nonneg x]
  · norm_num

/-- `roverRewardReal` is symmetric under negation of `x`. -/
theorem roverRewardReal_neg (b : Bool) (x : ℝ) :
    roverRewardReal b (-x) = roverRewardReal b x := by
  rw [roverRewardReal_def, roverRewardReal_def]
  split_ifs with h1 h2 h2
  · ring
  · exact (h2 ⟨h1.1, by linarith [h1.2.2], by linarith [h1.2.1]⟩).elim
  · exact (h1 ⟨h2.1, by linarith [h2.2.2], by linarith [h2.2.1]⟩).elim
  · rfl

/-- Factored hybrid MDP for the Nonlinear Continuous-Action Mars Rover (`n = 1` boolean camera
variable, `m = 1` continuous position variable, `p = 1` continuous displacement action, undiscounted
finite-horizon `discount = 1`). -/
noncomputable def marsRoverHMDP : FactoredHMDP 1 1 1 where
  paramDim := fun _ ↦ 1
  boolCPF := fun _ s _ ↦ roverBoolProb (s.1 0) (s.2 0)
  contTrans := fun s _ u _ ↦ roverNextPos (s.2 0) (u.2 ⟨0, Nat.zero_lt_one⟩)
  reward := fun s _ _ ↦ (roverRewardReal (s.1 0) (s.2 0) : EReal)
  discount := 1

/-- Unfolding definition of `marsRoverHMDP`. -/
theorem marsRoverHMDP_def :
    marsRoverHMDP =
      { paramDim := fun _ ↦ 1
        boolCPF := fun _ s _ ↦ roverBoolProb (s.1 0) (s.2 0)
        contTrans := fun s _ u _ ↦ roverNextPos (s.2 0) (u.2 ⟨0, Nat.zero_lt_one⟩)
        reward := fun s _ _ ↦ (roverRewardReal (s.1 0) (s.2 0) : EReal)
        discount := 1 } := rfl

/-- Action parameter dimension of `marsRoverHMDP` is `1`. -/
@[simp, grind =]
theorem marsRoverHMDP_paramDim (k : Fin 1) : marsRoverHMDP.paramDim k = 1 := rfl

/-- Boolean conditional probability of `marsRoverHMDP`. -/
@[simp, grind =]
theorem marsRoverHMDP_boolCPF (i : Fin 1) (s : HybridState 1 1)
    (u : ActionChoice 1 marsRoverHMDP.paramDim) :
    marsRoverHMDP.boolCPF i s u = roverBoolProb (s.1 0) (s.2 0) := rfl

/-- Continuous coordinate transition of `marsRoverHMDP`. -/
@[simp, grind =]
theorem marsRoverHMDP_contTrans (s : HybridState 1 1) (b' : Fin 1 → Bool)
    (u : ActionChoice 1 marsRoverHMDP.paramDim) (j : Fin 1) :
    marsRoverHMDP.contTrans s b' u j = roverNextPos (s.2 0) (u.2 ⟨0, Nat.zero_lt_one⟩) := rfl

/-- Immediate extended-real reward of `marsRoverHMDP`. -/
@[simp, grind =]
theorem marsRoverHMDP_reward (s s' : HybridState 1 1)
    (u : ActionChoice 1 marsRoverHMDP.paramDim) :
    marsRoverHMDP.reward s s' u = (roverRewardReal (s.1 0) (s.2 0) : EReal) := rfl

/-- Discount factor of `marsRoverHMDP` equals `1`. -/
@[simp, grind =]
theorem marsRoverHMDP_discount : marsRoverHMDP.discount = 1 := rfl

private abbrev roverIdx (k : Fin 1) : Fin (marsRoverHMDP.paramDim k) := ⟨0, Nat.zero_lt_one⟩

/-- `marsRoverHMDP` satisfies `IsStochasticHMDP`. -/
theorem marsRoverHMDP_isStochasticHMDP : marsRoverHMDP.IsStochasticHMDP := by
  rw [isStochasticHMDP_iff]
  refine ⟨by norm_num, by norm_num, fun _ s _ ↦ ?_⟩
  exact ⟨roverBoolProb_nonneg (s.1 0) (s.2 0), roverBoolProb_le_one (s.1 0) (s.2 0)⟩

/-- Horizon-0 value initialization `V^0(b, x) = R(b, x)` for the Mars Rover domain. -/
noncomputable def marsRoverV0 : HybridState 1 1 → EReal :=
  fun s ↦ (roverRewardReal (s.1 0) (s.2 0) : EReal)

/-- Unfolding definition of `marsRoverV0`. -/
theorem marsRoverV0_def :
    marsRoverV0 = fun s ↦ (roverRewardReal (s.1 0) (s.2 0) : EReal) := rfl

/-- Pointwise evaluation of `marsRoverV0`. -/
@[simp, grind =]
theorem marsRoverV0_apply (s : HybridState 1 1) :
    marsRoverV0 s = (roverRewardReal (s.1 0) (s.2 0) : EReal) := rfl

/-- Standard `0`-initialized value iteration at horizon `h + 1` agrees identically with
`valueIterFrom marsRoverV0 h`. -/
theorem marsRover_valueIter_succ_eq_valueIterFrom (h : ℕ) :
    marsRoverHMDP.valueIter (h + 1) = marsRoverHMDP.valueIterFrom marsRoverV0 h := by
  induction h with
  | zero =>
    ext s; rw [valueIter_succ, valueIterFrom_zero, marsRoverV0_apply]
    refine le_antisymm ?_ ?_
    · rw [bellmanBackup_le_iff]; intro k y
      rw [bellmanQ_one_bool, valueIter_zero, valueIter_zero]
      simp only [marsRoverHMDP_boolCPF, marsRoverHMDP_reward, marsRoverHMDP_discount,
        EReal.coe_one, mul_zero, add_zero]
      norm_cast; linarith
    · let y0 : Fin (marsRoverHMDP.paramDim 0) → ℝ := fun _ ↦ 0
      refine (le_bellmanBackup marsRoverHMDP _ 0 s y0).trans' ?_
      rw [bellmanQ_one_bool, valueIter_zero, valueIter_zero]
      simp only [marsRoverHMDP_boolCPF, marsRoverHMDP_reward, marsRoverHMDP_discount,
        EReal.coe_one, mul_zero, add_zero]
      norm_cast; linarith
  | succ h ih => rw [valueIter_succ, ih, valueIterFrom_succ]

/-- Whenever `s.1 0 = true` (picture already taken), `valueIterFrom marsRoverV0 h s = 0` at every
horizon `h`. -/
theorem marsRover_valueIterFrom_eq_zero_of_true (h : ℕ) {s : HybridState 1 1}
    (hs : s.1 0 = true) :
    marsRoverHMDP.valueIterFrom marsRoverV0 h s = 0 := by
  induction h generalizing s with
  | zero => simp [hs]
  | succ h ih =>
    have hstep : ∀ k y, marsRoverHMDP.bellmanQ
        (marsRoverHMDP.valueIterFrom marsRoverV0 h) k s y = 0 := by
      intro k y
      rw [bellmanQ_one_bool, ih rfl, marsRoverHMDP_boolCPF, marsRoverHMDP_reward,
        marsRoverHMDP_reward, marsRoverHMDP_discount, hs, roverBoolProb_true, roverRewardReal_true]
      simp
    rw [valueIterFrom_succ]; refine le_antisymm ?_ ?_
    · rw [bellmanBackup_le_iff]; exact fun k y ↦ (hstep k y).le
    · refine (le_bellmanBackup marsRoverHMDP _ 0 s (fun _ ↦ 0)).trans' ?_
      exact (hstep 0 (fun _ ↦ 0)).ge

/-- At `b = true`, Mars Rover value iteration from `marsRoverV0` vanishes identically for all `h`
and all coordinates `x`. -/
theorem marsRover_valueIterFrom_true_eq_zero (h : ℕ) (x : ℝ) :
    marsRoverHMDP.valueIterFrom marsRoverV0 h (fun _ ↦ true, fun _ ↦ x) = 0 :=
  marsRover_valueIterFrom_eq_zero_of_true h rfl

private theorem marsRover_bellmanQ_coe {V : HybridState 1 1 → EReal} (v : Bool → ℝ → ℝ)
    (hV : ∀ s', V s' = (v (s'.1 0) (s'.2 0) : EReal)) (hv_true : ∀ z, v true z = 0)
    (k : Fin 1) (s : HybridState 1 1) (y : Fin (marsRoverHMDP.paramDim k) → ℝ) :
    marsRoverHMDP.bellmanQ V k s y =
      ((if s.1 0 then 0
        else if |s.2 0| ≤ 2 then 4 - (s.2 0) ^ 2
        else v false (roverNextPos (s.2 0) (y (roverIdx k))) : ℝ) : EReal) := by
  rw [bellmanQ_one_bool, hV, hV]
  simp only [marsRoverHMDP_boolCPF, marsRoverHMDP_reward, marsRoverHMDP_discount,
    marsRoverHMDP_contTrans, hv_true, roverIdx]
  norm_cast
  cases hb : s.1 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hx
    · obtain ⟨hx1, hx2⟩ := abs_le.mp hx
      rw [roverBoolProb_of_mem_Icc false hx1 hx2, roverRewardReal_false_of_mem_Icc hx1 hx2]
      ring
    · have hnot : ¬(-2 ≤ s.2 0 ∧ s.2 0 ≤ 2) := fun h ↦ hx (abs_le.mpr h)
      rw [roverBoolProb_false_of_not_mem hnot, roverRewardReal_false_of_not_mem hnot]
      ring
  · simp

/-! #### Horizon-1 Closed-Form Value Function and Optimal Policy -/

/-- Closed-form horizon-1 optimal value function `V^1(b, x)` for the Mars Rover domain. -/
noncomputable def roverVal1Real (b : Bool) (x : ℝ) : ℝ :=
  if b then 0
  else if |x| ≤ 2 then 4 - x ^ 2
  else if |x| ≤ 10 then 4
  else if |x| ≤ 12 then 4 - (|x| - 10) ^ 2
  else 0

/-- Unfolding definition of `roverVal1Real`. -/
theorem roverVal1Real_def (b : Bool) (x : ℝ) :
    roverVal1Real b x =
      if b then 0
      else if |x| ≤ 2 then 4 - x ^ 2
      else if |x| ≤ 10 then 4
      else if |x| ≤ 12 then 4 - (|x| - 10) ^ 2
      else 0 := rfl

/-- At `b = true`, `roverVal1Real` evaluates to `0`. -/
@[simp, grind =]
theorem roverVal1Real_true (x : ℝ) : roverVal1Real true x = 0 := by
  simp [roverVal1Real_def]

/-- `roverVal1Real` is symmetric under coordinate negation. -/
theorem roverVal1Real_neg (b : Bool) (x : ℝ) :
    roverVal1Real b (-x) = roverVal1Real b x := by
  simp [roverVal1Real_def]

/-- `roverVal1Real` is nonnegative everywhere. -/
theorem roverVal1Real_nonneg (b : Bool) (x : ℝ) : 0 ≤ roverVal1Real b x := by
  rw [roverVal1Real_def]; split_ifs with hb h2 h10 h12
  · exact le_rfl
  · have hx := abs_le.mp h2; nlinarith
  · norm_num
  · nlinarith
  · exact le_rfl

/-- `roverVal1Real` never exceeds `4`. -/
theorem roverVal1Real_le_four (b : Bool) (x : ℝ) : roverVal1Real b x ≤ 4 := by
  rw [roverVal1Real_def]; split_ifs
  · norm_num
  · linarith [sq_nonneg x]
  · exact le_rfl
  · linarith [sq_nonneg (|x| - 10)]
  · norm_num

/-- Beyond `|x| ≥ 12`, `roverVal1Real false x` vanishes identically. -/
theorem roverVal1Real_eq_zero_of_twelfth_le {x : ℝ} (hx : 12 ≤ |x|) :
    roverVal1Real false x = 0 := by
  rw [roverVal1Real_def]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h2 h10 h12
  · linarith
  · linarith
  · have heq : |x| = 12 := le_antisymm h12 hx
    rw [heq]; norm_num
  · rfl

/-- Exact positivity locus of `roverVal1Real false`: the rover achieves strictly positive horizon-1
value if and only if `|x| < 12` and `|x| ≠ 2`. -/
theorem roverVal1Real_pos_iff (x : ℝ) :
    0 < roverVal1Real false x ↔ |x| < 12 ∧ |x| ≠ 2 := by
  rw [roverVal1Real_def]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h2 h10 h12
  · constructor
    · intro hpos
      have hne : |x| ≠ 2 := by
        intro heq; have hsq : x ^ 2 = 4 := by rw [← sq_abs, heq]; norm_num
        linarith
      exact ⟨by linarith, hne⟩
    · rintro ⟨_, hne⟩
      have hlt : |x| < 2 := lt_of_le_of_ne h2 hne
      have hsq : x ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
  · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by norm_num⟩
  · constructor
    · intro hpos
      have hlt : |x| < 12 := by
        by_contra hge; have heq : |x| = 12 := le_antisymm h12 (not_lt.mp hge)
        rw [heq] at hpos; norm_num at hpos
      exact ⟨hlt, by linarith⟩
    · rintro ⟨hlt, _⟩; nlinarith
  · exact ⟨fun hpos ↦ by norm_num at hpos, fun ⟨hlt, _⟩ ↦ by linarith⟩

/-- Optimal horizon-1 displacement clamping `-x` into `[-10, 10]`. -/
noncomputable def roverPolicy1Param (x : ℝ) : ℝ :=
  max (-10) (min 10 (-x))

/-- Unfolding definition of `roverPolicy1Param`. -/
theorem roverPolicy1Param_def (x : ℝ) :
    roverPolicy1Param x = max (-10) (min 10 (-x)) := rfl

/-- At `x = 0`, `roverPolicy1Param` chooses `0`. -/
@[simp, grind =]
theorem roverPolicy1Param_zero : roverPolicy1Param 0 = 0 := by
  rw [roverPolicy1Param_def]; norm_num

private theorem roverPolicy1Param_mem_Icc (x : ℝ) :
    -10 ≤ roverPolicy1Param x ∧ roverPolicy1Param x ≤ 10 := by
  rw [roverPolicy1Param_def]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Explicit optimal horizon-1 stage policy for `marsRoverHMDP`. -/
noncomputable def roverPolicy1 : marsRoverHMDP.StagePolicy :=
  fun s ↦ ⟨0, fun _ ↦ roverPolicy1Param (s.2 0)⟩

/-- Unfolding definition of `roverPolicy1`. -/
theorem roverPolicy1_def (s : HybridState 1 1) :
    roverPolicy1 s = ⟨0, fun _ ↦ roverPolicy1Param (s.2 0)⟩ := rfl

/-- Action index selected by `roverPolicy1` is `0`. -/
@[simp, grind =]
theorem roverPolicy1_fst (s : HybridState 1 1) : (roverPolicy1 s).1 = 0 := rfl

/-- Action parameter selected by `roverPolicy1` is `roverPolicy1Param (s.2 0)`. -/
@[simp, grind =]
theorem roverPolicy1_snd (s : HybridState 1 1) (j : Fin (marsRoverHMDP.paramDim 0)) :
    (roverPolicy1 s).2 j = roverPolicy1Param (s.2 0) := rfl

private theorem marsRover_bellmanQ_v0_le (k : Fin 1) (s : HybridState 1 1)
    (y : Fin (marsRoverHMDP.paramDim k) → ℝ) :
    marsRoverHMDP.bellmanQ marsRoverV0 k s y ≤
      (roverVal1Real (s.1 0) (s.2 0) : EReal) := by
  rw [marsRover_bellmanQ_coe roverRewardReal (fun s' ↦ marsRoverV0_apply s') roverRewardReal_true]
  refine EReal.coe_le_coe_iff.mpr ?_
  set x := s.2 0
  set yv := y (roverIdx k)
  cases hb : s.1 0
  · simp only [Bool.false_eq_true, ↓reduceIte, roverVal1Real_def]
    split_ifs with h2 h10 h12
    · exact le_rfl
    · exact roverRewardReal_le_four false (roverNextPos x yv)
    · have hge : |x| - 10 ≤ |roverNextPos x yv| := abs_roverNextPos_ge x yv
      have hval_nonneg : 0 ≤ 4 - (|x| - 10) ^ 2 := by nlinarith
      rw [roverRewardReal_def]
      split_ifs with hnext
      · have hsq : (|x| - 10) ^ 2 ≤ (roverNextPos x yv) ^ 2 := by
          rw [← sq_abs (roverNextPos x yv)]; nlinarith
        linarith
      · exact hval_nonneg
    · have hnot : ¬(-2 ≤ roverNextPos x yv ∧ roverNextPos x yv ≤ 2) := by
        rw [← abs_le]; linarith [abs_roverNextPos_ge x yv]
      rw [roverRewardReal_false_of_not_mem hnot]
  · simp

private theorem marsRover_policyStepEval_one_eq (s : HybridState 1 1) :
    marsRoverHMDP.policyStepEval roverPolicy1 marsRoverV0 s =
      (roverVal1Real (s.1 0) (s.2 0) : EReal) := by
  rw [policyStepEval_def,
    marsRover_bellmanQ_coe roverRewardReal (fun s' ↦ marsRoverV0_apply s') roverRewardReal_true]
  congr 1
  set x := s.2 0
  have hmem := roverPolicy1Param_mem_Icc x
  have hnext : roverNextPos x ((roverPolicy1 s).2 (roverIdx (roverPolicy1 s).1)) =
      x + roverPolicy1Param x :=
    roverNextPos_of_mem_Icc x hmem.1 hmem.2
  rw [hnext]
  cases hb : s.1 0
  · simp only [Bool.false_eq_true, ↓reduceIte, roverVal1Real_def]
    split_ifs with h2 h10 h12
    · rfl
    · have hx10 := abs_le.mp h10
      have hp : roverPolicy1Param x = -x := by
        rw [roverPolicy1Param_def, min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hp, add_neg_cancel, roverRewardReal_false_of_mem_Icc (by norm_num) (by norm_num)]
      norm_num
    · rcases le_or_gt 0 x with hx0 | hx0
      · have habsx : |x| = x := abs_of_nonneg hx0
        have hp : roverPolicy1Param x = -10 := by
          rw [roverPolicy1Param_def, min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hp, roverRewardReal_false_of_mem_Icc (by linarith) (by linarith), habsx]; ring
      · have habsx : |x| = -x := abs_of_neg hx0
        have hp : roverPolicy1Param x = 10 := by
          rw [roverPolicy1Param_def, min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hp, roverRewardReal_false_of_mem_Icc (by linarith) (by linarith), habsx]; ring
    · rcases le_or_gt 0 x with hx0 | hx0
      · have habsx : |x| = x := abs_of_nonneg hx0
        have hxgt12 : 12 < x := by linarith
        have hp : roverPolicy1Param x = -10 := by
          rw [roverPolicy1Param_def, min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hp, roverRewardReal_false_of_not_mem (fun h ↦ by linarith [h.2])]
      · have habsx : |x| = -x := abs_of_neg hx0
        have hxlt12 : x < -12 := by linarith
        have hp : roverPolicy1Param x = 10 := by
          rw [roverPolicy1Param_def, min_eq_left (by linarith), max_eq_right (by norm_num)]
        rw [hp, roverRewardReal_false_of_not_mem (fun h ↦ by linarith [h.1])]
  · simp

/-- Exact closed-form horizon-1 value function of `marsRoverHMDP` from `marsRoverV0`. -/
theorem marsRover_valueIterFrom_one_eq (s : HybridState 1 1) :
    marsRoverHMDP.valueIterFrom marsRoverV0 1 s =
      (roverVal1Real (s.1 0) (s.2 0) : EReal) := by
  rw [valueIterFrom_succ]; refine le_antisymm ?_ ?_
  · rw [bellmanBackup_le_iff]; exact fun k y ↦ marsRover_bellmanQ_v0_le k s y
  · rw [← marsRover_policyStepEval_one_eq s]
    exact policyStepEval_le_bellmanBackup marsRoverHMDP roverPolicy1 marsRoverV0 s

/-- `roverPolicy1` is stage-greedy with respect to `marsRoverV0`. -/
theorem roverPolicy1_isStageGreedy :
    marsRoverHMDP.IsStageGreedy marsRoverV0 roverPolicy1 := by
  rw [isStageGreedy_iff]; intro s
  rw [marsRover_policyStepEval_one_eq s, ← marsRover_valueIterFrom_one_eq s,
    valueIterFrom_succ, valueIterFrom_zero]

/-! #### Horizon-2 Closed-Form Value Function and Optimal Policy -/

/-- Closed-form horizon-2 optimal value function `V^2(b, x)` for the Mars Rover domain. -/
noncomputable def roverVal2Real (b : Bool) (x : ℝ) : ℝ :=
  if b then 0
  else if |x| ≤ 2 then 4 - x ^ 2
  else if |x| ≤ 20 then 4
  else if |x| ≤ 22 then 4 - (|x| - 20) ^ 2
  else 0

/-- Unfolding definition of `roverVal2Real`. -/
theorem roverVal2Real_def (b : Bool) (x : ℝ) :
    roverVal2Real b x =
      if b then 0
      else if |x| ≤ 2 then 4 - x ^ 2
      else if |x| ≤ 20 then 4
      else if |x| ≤ 22 then 4 - (|x| - 20) ^ 2
      else 0 := rfl

/-- At `b = true`, `roverVal2Real` evaluates to `0`. -/
@[simp, grind =]
theorem roverVal2Real_true (x : ℝ) : roverVal2Real true x = 0 := by
  simp [roverVal2Real_def]

/-- `roverVal2Real` is symmetric under coordinate negation. -/
theorem roverVal2Real_neg (b : Bool) (x : ℝ) :
    roverVal2Real b (-x) = roverVal2Real b x := by
  simp [roverVal2Real_def]

/-- `roverVal2Real` is nonnegative everywhere. -/
theorem roverVal2Real_nonneg (b : Bool) (x : ℝ) : 0 ≤ roverVal2Real b x := by
  rw [roverVal2Real_def]; split_ifs with hb h2 h20 h22
  · exact le_rfl
  · have hx := abs_le.mp h2; nlinarith
  · norm_num
  · nlinarith
  · exact le_rfl

/-- `roverVal2Real` never exceeds `4`. -/
theorem roverVal2Real_le_four (b : Bool) (x : ℝ) : roverVal2Real b x ≤ 4 := by
  rw [roverVal2Real_def]; split_ifs
  · norm_num
  · linarith [sq_nonneg x]
  · exact le_rfl
  · linarith [sq_nonneg (|x| - 20)]
  · norm_num

/-- Beyond `|x| ≥ 22`, `roverVal2Real false x` vanishes identically. -/
theorem roverVal2Real_eq_zero_of_twentyTwo_le {x : ℝ} (hx : 22 ≤ |x|) :
    roverVal2Real false x = 0 := by
  rw [roverVal2Real_def]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h2 h20 h22
  · linarith
  · linarith
  · have heq : |x| = 22 := le_antisymm h22 hx
    rw [heq]; norm_num
  · rfl

/-- Exact positivity locus of `roverVal2Real false`: the rover achieves strictly positive horizon-2
value if and only if `|x| < 22` and `|x| ≠ 2`. -/
theorem roverVal2Real_pos_iff (x : ℝ) :
    0 < roverVal2Real false x ↔ |x| < 22 ∧ |x| ≠ 2 := by
  rw [roverVal2Real_def]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h2 h20 h22
  · constructor
    · intro hpos
      have hne : |x| ≠ 2 := by
        intro heq; have hsq : x ^ 2 = 4 := by rw [← sq_abs, heq]; norm_num
        linarith
      exact ⟨by linarith, hne⟩
    · rintro ⟨_, hne⟩
      have hlt : |x| < 2 := lt_of_le_of_ne h2 hne
      have hsq : x ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      linarith
  · exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by norm_num⟩
  · constructor
    · intro hpos
      have hlt : |x| < 22 := by
        by_contra hge; have heq : |x| = 22 := le_antisymm h22 (not_lt.mp hge)
        rw [heq] at hpos; norm_num at hpos
      exact ⟨hlt, by linarith⟩
    · rintro ⟨hlt, _⟩; nlinarith
  · exact ⟨fun hpos ↦ by norm_num at hpos, fun ⟨hlt, _⟩ ↦ by linarith⟩

/-- Optimal horizon-2 displacement parameter avoiding the zero-reward camera boundary `±2` by
routing intermediate positions `10 < |x| ≤ 15` to `±5` and moving maximally toward `0` otherwise. -/
noncomputable def roverPolicy2Param (x : ℝ) : ℝ :=
  if |x| ≤ 10 then -x
  else if 0 ≤ x then max (-10) (5 - x)
  else min 10 (-5 - x)

/-- Unfolding definition of `roverPolicy2Param`. -/
theorem roverPolicy2Param_def (x : ℝ) :
    roverPolicy2Param x =
      if |x| ≤ 10 then -x
      else if 0 ≤ x then max (-10) (5 - x)
      else min 10 (-5 - x) := rfl

/-- At `x = 0`, `roverPolicy2Param` chooses `0`. -/
@[simp, grind =]
theorem roverPolicy2Param_zero : roverPolicy2Param 0 = 0 := by
  rw [roverPolicy2Param_def]; norm_num

private theorem roverPolicy2Param_of_abs_le {x : ℝ} (h : |x| ≤ 10) :
    roverPolicy2Param x = -x := by
  rw [roverPolicy2Param_def]; simp [h]

private theorem roverPolicy2Param_of_gt_ten {x : ℝ} (h : 10 < x) :
    roverPolicy2Param x = max (-10) (5 - x) := by
  rw [roverPolicy2Param_def]; split_ifs with h1 h2
  · linarith [le_abs_self x]
  · rfl
  · linarith

private theorem roverPolicy2Param_of_lt_neg_ten {x : ℝ} (h : x < -10) :
    roverPolicy2Param x = min 10 (-5 - x) := by
  rw [roverPolicy2Param_def]; split_ifs with h1 h2
  · linarith [neg_le_abs x]
  · linarith
  · rfl

private theorem roverPolicy2Param_mem_Icc (x : ℝ) :
    -10 ≤ roverPolicy2Param x ∧ roverPolicy2Param x ≤ 10 := by
  rcases le_or_gt |x| 10 with h10 | h10
  · rw [roverPolicy2Param_of_abs_le h10]
    have hx := abs_le.mp h10; exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt 0 x with hx0 | hx0
    · have hxgt : 10 < x := by linarith [abs_of_nonneg hx0]
      rw [roverPolicy2Param_of_gt_ten hxgt]
      exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    · have hxlt : x < -10 := by linarith [abs_of_neg hx0]
      rw [roverPolicy2Param_of_lt_neg_ten hxlt]
      exact ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

/-- Explicit optimal horizon-2 stage policy for `marsRoverHMDP`. -/
noncomputable def roverPolicy2 : marsRoverHMDP.StagePolicy :=
  fun s ↦ ⟨0, fun _ ↦ roverPolicy2Param (s.2 0)⟩

/-- Unfolding definition of `roverPolicy2`. -/
theorem roverPolicy2_def (s : HybridState 1 1) :
    roverPolicy2 s = ⟨0, fun _ ↦ roverPolicy2Param (s.2 0)⟩ := rfl

/-- Action index selected by `roverPolicy2` is `0`. -/
@[simp, grind =]
theorem roverPolicy2_fst (s : HybridState 1 1) : (roverPolicy2 s).1 = 0 := rfl

/-- Action parameter selected by `roverPolicy2` is `roverPolicy2Param (s.2 0)`. -/
@[simp, grind =]
theorem roverPolicy2_snd (s : HybridState 1 1) (j : Fin (marsRoverHMDP.paramDim 0)) :
    (roverPolicy2 s).2 j = roverPolicy2Param (s.2 0) := rfl

private theorem marsRover_bellmanQ_v1_le (k : Fin 1) (s : HybridState 1 1)
    (y : Fin (marsRoverHMDP.paramDim k) → ℝ) :
    marsRoverHMDP.bellmanQ (marsRoverHMDP.valueIterFrom marsRoverV0 1) k s y ≤
      (roverVal2Real (s.1 0) (s.2 0) : EReal) := by
  rw [marsRover_bellmanQ_coe roverVal1Real marsRover_valueIterFrom_one_eq roverVal1Real_true]
  refine EReal.coe_le_coe_iff.mpr ?_
  set x := s.2 0
  set yv := y (roverIdx k)
  cases hb : s.1 0
  · simp only [Bool.false_eq_true, ↓reduceIte, roverVal2Real_def]
    split_ifs with h2 h20 h22
    · exact le_rfl
    · exact roverVal1Real_le_four false (roverNextPos x yv)
    · have hge : |x| - 10 ≤ |roverNextPos x yv| := abs_roverNextPos_ge x yv
      have hval_nonneg : 0 ≤ 4 - (|x| - 20) ^ 2 := by nlinarith
      rw [roverVal1Real_def]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hn2 hn10 hn12
      · linarith
      · linarith
      · nlinarith
      · exact hval_nonneg
    · have hge12 : 12 ≤ |roverNextPos x yv| := by linarith [abs_roverNextPos_ge x yv]
      rw [roverVal1Real_eq_zero_of_twelfth_le hge12]
  · simp

private theorem marsRover_policyStepEval_two_eq (s : HybridState 1 1) :
    marsRoverHMDP.policyStepEval roverPolicy2 (marsRoverHMDP.valueIterFrom marsRoverV0 1) s =
      (roverVal2Real (s.1 0) (s.2 0) : EReal) := by
  rw [policyStepEval_def,
    marsRover_bellmanQ_coe roverVal1Real marsRover_valueIterFrom_one_eq roverVal1Real_true]
  congr 1
  set x := s.2 0
  have hmem := roverPolicy2Param_mem_Icc x
  have hnext : roverNextPos x ((roverPolicy2 s).2 (roverIdx (roverPolicy2 s).1)) =
      x + roverPolicy2Param x :=
    roverNextPos_of_mem_Icc x hmem.1 hmem.2
  rw [hnext]
  cases hb : s.1 0
  · simp only [Bool.false_eq_true, ↓reduceIte, roverVal2Real_def]
    split_ifs with h2 h20 h22
    · rfl
    · rcases le_or_gt |x| 10 with h10 | h10
      · rw [roverPolicy2Param_of_abs_le h10, add_neg_cancel, roverVal1Real_def]; norm_num
      · rcases le_or_gt 0 x with hx0 | hx0
        · have habsx : |x| = x := abs_of_nonneg hx0
          rw [roverPolicy2Param_of_gt_ten (by linarith)]
          rcases le_or_gt x 15 with hx15 | hx15
          · rw [max_eq_right (by linarith)]; ring_nf; rw [roverVal1Real_def]; norm_num
          · rw [max_eq_left (by linarith), roverVal1Real_def]
            have habs_next : |x + -10| = x - 10 := by rw [abs_of_nonneg (by linarith)]; ring
            simp only [Bool.false_eq_true, ↓reduceIte, habs_next]
            split_ifs <;> linarith
        · have habsx : |x| = -x := abs_of_neg hx0
          rw [roverPolicy2Param_of_lt_neg_ten (by linarith)]
          rcases le_or_gt (-15) x with hx15 | hx15
          · rw [min_eq_right (by linarith)]; ring_nf; rw [roverVal1Real_def]; norm_num
          · rw [min_eq_left (by linarith), roverVal1Real_def]
            have habs_next : |x + 10| = -(x + 10) := abs_of_neg (by linarith)
            simp only [Bool.false_eq_true, ↓reduceIte, habs_next]
            split_ifs <;> linarith
    · rcases le_or_gt 0 x with hx0 | hx0
      · have habsx : |x| = x := abs_of_nonneg hx0
        rw [roverPolicy2Param_of_gt_ten (by linarith), max_eq_left (by linarith),
          roverVal1Real_def, habsx]
        have habs_next : |x + -10| = x - 10 := by rw [abs_of_nonneg (by linarith)]; ring
        simp only [Bool.false_eq_true, ↓reduceIte, habs_next]
        split_ifs
        · linarith
        · linarith
        · ring
        · linarith
      · have habsx : |x| = -x := abs_of_neg hx0
        rw [roverPolicy2Param_of_lt_neg_ten (by linarith), min_eq_left (by linarith),
          roverVal1Real_def, habsx]
        have habs_next : |x + 10| = -x - 10 := by rw [abs_of_neg (by linarith)]; ring
        simp only [Bool.false_eq_true, ↓reduceIte, habs_next]
        split_ifs
        · linarith
        · linarith
        · ring
        · linarith
    · rcases le_or_gt 0 x with hx0 | hx0
      · have habsx : |x| = x := abs_of_nonneg hx0
        rw [roverPolicy2Param_of_gt_ten (by linarith), max_eq_left (by linarith),
          roverVal1Real_eq_zero_of_twelfth_le (by rw [abs_of_nonneg (by linarith)]; linarith)]
      · have habsx : |x| = -x := abs_of_neg hx0
        rw [roverPolicy2Param_of_lt_neg_ten (by linarith), min_eq_left (by linarith),
          roverVal1Real_eq_zero_of_twelfth_le (by rw [abs_of_neg (by linarith)]; linarith)]
  · simp

/-- Exact closed-form horizon-2 value function of `marsRoverHMDP` from `marsRoverV0`. -/
theorem marsRover_valueIterFrom_two_eq (s : HybridState 1 1) :
    marsRoverHMDP.valueIterFrom marsRoverV0 2 s =
      (roverVal2Real (s.1 0) (s.2 0) : EReal) := by
  change marsRoverHMDP.bellmanBackup (marsRoverHMDP.valueIterFrom marsRoverV0 1) s = _
  refine le_antisymm ?_ ?_
  · rw [bellmanBackup_le_iff]; exact fun k y ↦ marsRover_bellmanQ_v1_le k s y
  · rw [← marsRover_policyStepEval_two_eq s]
    exact policyStepEval_le_bellmanBackup marsRoverHMDP roverPolicy2
      (marsRoverHMDP.valueIterFrom marsRoverV0 1) s

/-- `roverPolicy2` is stage-greedy with respect to `marsRoverHMDP.valueIterFrom marsRoverV0 1`. -/
theorem roverPolicy2_isStageGreedy :
    marsRoverHMDP.IsStageGreedy (marsRoverHMDP.valueIterFrom marsRoverV0 1) roverPolicy2 := by
  rw [isStageGreedy_iff]; intro s
  rw [marsRover_policyStepEval_two_eq s, ← marsRover_valueIterFrom_two_eq s, valueIterFrom_succ]

/-- The two-stage nonstationary policy tuple `![roverPolicy2, roverPolicy1]` achieves the exact
horizon-2 value function `roverVal2Real` everywhere. -/
theorem marsRover_policyReturnFrom_two_eq (s : HybridState 1 1) :
    marsRoverHMDP.policyReturnFrom marsRoverV0 2 ![roverPolicy2, roverPolicy1] s =
      (roverVal2Real (s.1 0) (s.2 0) : EReal) := by
  rw [policyReturnFrom_eq_valueIterFrom_of_isStageGreedy marsRoverHMDP marsRoverV0 2
    ![roverPolicy2, roverPolicy1] _ s, marsRover_valueIterFrom_two_eq s]
  intro j; fin_cases j
  · simpa using roverPolicy2_isStageGreedy
  · simpa using roverPolicy1_isStageGreedy

/-! #### Two-Slice Discrete-Action Mars Rover Suboptimality -/

/-- Two-action boundary discretization `{-10, 10}` of the Mars Rover displacement space. -/
noncomputable def marsRoverTwoSlices :
    ∀ k : Fin 1, Finset (Fin (marsRoverHMDP.paramDim k) → ℝ) :=
  fun _ ↦ {fun _ ↦ (-10 : ℝ), fun _ ↦ (10 : ℝ)}

/-- Unfolding definition of `marsRoverTwoSlices`. -/
theorem marsRoverTwoSlices_def (k : Fin 1) :
    marsRoverTwoSlices k = {fun _ ↦ (-10 : ℝ), fun _ ↦ (10 : ℝ)} := rfl

/-- Simp evaluation of `marsRoverTwoSlices`. -/
@[simp, grind =]
theorem marsRoverTwoSlices_apply (k : Fin 1) :
    marsRoverTwoSlices k = {fun _ ↦ (-10 : ℝ), fun _ ↦ (10 : ℝ)} := rfl

/-- Benchmark hybrid state `(false, 5)` where optimal continuous displacement `y = -5` reaches the
camera peak `x' = 0` while boundary actions `±10` overshoot to `-5` and `15`. -/
def marsRoverMidState : HybridState 1 1 := (fun _ ↦ false, fun _ ↦ 5)

/-- Unfolding definition of `marsRoverMidState`. -/
theorem marsRoverMidState_def : marsRoverMidState = (fun _ ↦ false, fun _ ↦ 5) := rfl

/-- Boolean coordinate of `marsRoverMidState`. -/
@[simp, grind =]
theorem marsRoverMidState_fst (i : Fin 1) : marsRoverMidState.1 i = false := rfl

/-- Continuous coordinate of `marsRoverMidState`. -/
@[simp, grind =]
theorem marsRoverMidState_snd (j : Fin 1) : marsRoverMidState.2 j = 5 := rfl

/-- Under the two-slice boundary discretization `{-10, 10}`, horizon-1 value iteration at
`marsRoverMidState` achieves `0`. -/
theorem marsRover_discValueIterFrom_twoSlice_midState :
    marsRoverHMDP.discValueIterFrom marsRoverTwoSlices marsRoverV0 1 marsRoverMidState = 0 := by
  rw [discValueIterFrom_succ, discValueIterFrom_zero]
  refine le_antisymm ?_ ?_
  · rw [discBellmanBackup_le_iff]; intro k y hy
    have hk : k = 0 := Subsingleton.elim k 0; subst hk
    rw [marsRover_bellmanQ_coe roverRewardReal (fun s' ↦ marsRoverV0_apply s') roverRewardReal_true]
    rw [marsRoverTwoSlices_def] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp only [marsRoverMidState_fst, marsRoverMidState_snd, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h2
      · norm_num at h2
      · rw [roverNextPos_of_mem_Icc 5 (by norm_num) (by norm_num),
          roverRewardReal_false_of_not_mem (by norm_num)]; norm_num
    · simp only [marsRoverMidState_fst, marsRoverMidState_snd, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h2
      · norm_num at h2
      · rw [roverNextPos_of_mem_Icc 5 (by norm_num) (by norm_num),
          roverRewardReal_false_of_not_mem (by norm_num)]; norm_num
  · let y10 : Fin (marsRoverHMDP.paramDim 0) → ℝ := fun _ ↦ 10
    have hmem : y10 ∈ marsRoverTwoSlices 0 := by
      rw [marsRoverTwoSlices_def]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y10)
    refine (le_discBellmanBackup marsRoverHMDP marsRoverTwoSlices marsRoverV0
      hmem marsRoverMidState).trans' ?_
    rw [marsRover_bellmanQ_coe roverRewardReal (fun s' ↦ marsRoverV0_apply s') roverRewardReal_true]
    simp only [marsRoverMidState_fst, marsRoverMidState_snd, Bool.false_eq_true, ↓reduceIte, y10]
    split_ifs with h2
    · norm_num at h2
    · rw [roverNextPos_of_mem_Icc 5 (by norm_num) (by norm_num),
        roverRewardReal_false_of_not_mem (by norm_num)]; norm_num

/-- Strict suboptimality of the 2-slice Mars Rover discretization `{-10, 10}` compared to
continuous-action Mars Rover value iteration (`0 < 4` at `marsRoverMidState`). -/
theorem marsRover_twoSlice_lt_continuous :
    marsRoverHMDP.discValueIterFrom marsRoverTwoSlices marsRoverV0 1 marsRoverMidState <
      marsRoverHMDP.valueIterFrom marsRoverV0 1 marsRoverMidState := by
  rw [marsRover_discValueIterFrom_twoSlice_midState, marsRover_valueIterFrom_one_eq]
  simp only [marsRoverMidState_fst, marsRoverMidState_snd, roverVal1Real_def]
  norm_num

end MarsRover

/-! ### Domain 2: Two-Reservoir Water Management -/

section WaterReservoir

/-- Safe reservoir water-level box `[50, 4500]^2` avoiding underflow (`< 50`) and overflow
(`> 4500`) across both reservoirs. -/
def inSafeReservoir (l₁ l₂ : ℝ) : Prop :=
  50 ≤ l₁ ∧ l₁ ≤ 4500 ∧ 50 ≤ l₂ ∧ l₂ ≤ 4500

/-- Unfolding characterization of `inSafeReservoir`. -/
theorem inSafeReservoir_def (l₁ l₂ : ℝ) :
    inSafeReservoir l₁ l₂ ↔ 50 ≤ l₁ ∧ l₁ ≤ 4500 ∧ 50 ≤ l₂ ∧ l₂ ≤ 4500 := Iff.rfl

/-- Simp characterization of `inSafeReservoir`. -/
@[simp, grind =]
theorem inSafeReservoir_iff (l₁ l₂ : ℝ) :
    inSafeReservoir l₁ l₂ ↔ 50 ≤ l₁ ∧ l₁ ≤ 4500 ∧ 50 ≤ l₂ ∧ l₂ ≤ 4500 := Iff.rfl

/-- Classical decidability instance for `inSafeReservoir`. -/
noncomputable instance instDecidableInSafeReservoir (l₁ l₂ : ℝ) :
    Decidable (inSafeReservoir l₁ l₂) :=
  Classical.propDecidable _

/-- Algebraic simplification of the `drain(e)` reservoir transition rates (`+400 * e` rainfall
replenishment, `-700 * e` downstream outflow on `l₁`, and `500 * e` transfer from `l₂` to `l₁`). -/
theorem drainTransition_eq (l₁ l₂ e : ℝ) :
    400 * e + l₁ - 700 * e + 500 * e = l₁ + 200 * e ∧
      400 * e + l₂ - 500 * e = l₂ - 100 * e := by
  constructor <;> ring

/-- Algebraic simplification of the `no_drain(e)` reservoir transition rates (omitting the
`500 * e` inter-reservoir transfer term). -/
theorem noDrainTransition_eq (l₁ l₂ e : ℝ) :
    400 * e + l₁ - 700 * e = l₁ - 300 * e ∧
      400 * e + l₂ = l₂ + 400 * e := by
  constructor <;> ring

/-- Exact equivalence between post-`drain(e)` safety `inSafeReservoir (l₁ + 200 * e) (l₂ - 100 * e)`
and the linear inequality guard `50 - 200e ≤ l₁ ≤ 4500 - 200e` and
`50 + 100e ≤ l₂ ≤ 4500 + 100e`. -/
theorem drainFeasible_iff (l₁ l₂ e : ℝ) :
    inSafeReservoir (l₁ + 200 * e) (l₂ - 100 * e) ↔
      (50 - 200 * e ≤ l₁ ∧ l₁ ≤ 4500 - 200 * e) ∧
        (50 + 100 * e ≤ l₂ ∧ l₂ ≤ 4500 + 100 * e) := by
  simp only [inSafeReservoir_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For nonnegative elapsed time `0 ≤ e` starting from a safe state `inSafeReservoir l₁ l₂`,
`drain(e)` preserves safety if and only if `e ≤ (4500 - l₁) / 200` and `e ≤ (l₂ - 50) / 100`. -/
theorem drainFeasible_iff_le_bounds {l₁ l₂ e : ℝ} (he : 0 ≤ e) (hs : inSafeReservoir l₁ l₂) :
    inSafeReservoir (l₁ + 200 * e) (l₂ - 100 * e) ↔
      e ≤ (4500 - l₁) / 200 ∧ e ≤ (l₂ - 50) / 100 := by
  rw [inSafeReservoir_iff] at hs
  rw [drainFeasible_iff]
  constructor
  · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact equivalence between post-`no_drain(e)` safety
`inSafeReservoir (l₁ - 300 * e) (l₂ + 400 * e)` and the linear inequality guard
`50 + 300e ≤ l₁ ≤ 4500 + 300e` and `50 - 400e ≤ l₂ ≤ 4500 - 400e`. -/
theorem noDrainFeasible_iff (l₁ l₂ e : ℝ) :
    inSafeReservoir (l₁ - 300 * e) (l₂ + 400 * e) ↔
      (50 + 300 * e ≤ l₁ ∧ l₁ ≤ 4500 + 300 * e) ∧
        (50 - 400 * e ≤ l₂ ∧ l₂ ≤ 4500 - 400 * e) := by
  simp only [inSafeReservoir_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For nonnegative elapsed time `0 ≤ e` starting from a safe state `inSafeReservoir l₁ l₂`,
`no_drain(e)` preserves safety if and only if `e ≤ (l₁ - 50) / 300` and
`e ≤ (4500 - l₂) / 400`. -/
theorem noDrainFeasible_iff_le_bounds {l₁ l₂ e : ℝ} (he : 0 ≤ e) (hs : inSafeReservoir l₁ l₂) :
    inSafeReservoir (l₁ - 300 * e) (l₂ + 400 * e) ↔
      e ≤ (l₁ - 50) / 300 ∧ e ≤ (4500 - l₂) / 400 := by
  rw [inSafeReservoir_iff] at hs
  rw [noDrainFeasible_iff]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Extended-real immediate reward for the 2-reservoir domain: linear electricity generation `e`
under safe `drain(e)` (`k = 0`), `0` under safe `no_drain(e)` (`k = 1`), and `⊥` (`-∞`) whenever
`e < 0` or either pre- or post-transition water levels leave `[50, 4500]^2`. -/
noncomputable def reservoirReward (k : Fin 2) (l₁ l₂ l₁' l₂' e : ℝ) : EReal :=
  if 0 ≤ e ∧ inSafeReservoir l₁ l₂ ∧ inSafeReservoir l₁' l₂' then
    (if k = 0 then (e : EReal) else 0)
  else ⊥

/-- Unfolding definition of `reservoirReward`. -/
theorem reservoirReward_def (k : Fin 2) (l₁ l₂ l₁' l₂' e : ℝ) :
    reservoirReward k l₁ l₂ l₁' l₂' e =
      if 0 ≤ e ∧ inSafeReservoir l₁ l₂ ∧ inSafeReservoir l₁' l₂' then
        (if k = 0 then (e : EReal) else 0)
      else ⊥ := rfl

/-- At `e = 0` from any safe state `(l₁, l₂)` to itself, `reservoirReward` evaluates to `0`. -/
theorem reservoirReward_zero_elapsed (k : Fin 2) {l₁ l₂ : ℝ} (hs : inSafeReservoir l₁ l₂) :
    reservoirReward k l₁ l₂ l₁ l₂ 0 = 0 := by
  rw [reservoirReward_def]; split_ifs with h hk
  · simp
  · rfl
  · exact (h ⟨le_rfl, hs, hs⟩).elim

/-- Deterministic two-reservoir continuous state update for action `k : Fin 2` (`0 = drain`,
`1 = no_drain`), current levels `(l₁, l₂)`, and elapsed time `e`. -/
noncomputable def reservoirContTrans (k : Fin 2) (l₁ l₂ e : ℝ) : Fin 2 → ℝ :=
  if k = 0 then ![l₁ + 200 * e, l₂ - 100 * e] else ![l₁ - 300 * e, l₂ + 400 * e]

/-- Unfolding definition of `reservoirContTrans`. -/
theorem reservoirContTrans_def (k : Fin 2) (l₁ l₂ e : ℝ) :
    reservoirContTrans k l₁ l₂ e =
      if k = 0 then ![l₁ + 200 * e, l₂ - 100 * e] else ![l₁ - 300 * e, l₂ + 400 * e] := rfl

/-- Evaluation of `reservoirContTrans` for `drain` (`k = 0`). -/
@[simp, grind =]
theorem reservoirContTrans_zero (l₁ l₂ e : ℝ) :
    reservoirContTrans 0 l₁ l₂ e = ![l₁ + 200 * e, l₂ - 100 * e] := rfl

/-- Evaluation of `reservoirContTrans` for `no_drain` (`k = 1`). -/
@[simp, grind =]
theorem reservoirContTrans_one (l₁ l₂ e : ℝ) :
    reservoirContTrans 1 l₁ l₂ e = ![l₁ - 300 * e, l₂ + 400 * e] := by
  rw [reservoirContTrans_def]; split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- Factored hybrid MDP for the 2-Reservoir Water Management problem (`n = 0` boolean variables,
`m = 2` continuous water levels `(l₁, l₂)`, `p = 2` continuous-duration actions `drain(e)` and
`no_drain(e)`, undiscounted finite-horizon `discount = 1`). -/
noncomputable def reservoirHMDP : FactoredHMDP 0 2 2 where
  paramDim := fun _ ↦ 1
  boolCPF := Fin.elim0
  contTrans := fun s _ u ↦ reservoirContTrans u.1 (s.2 0) (s.2 1) (u.2 ⟨0, Nat.zero_lt_one⟩)
  reward := fun s s' u ↦
    reservoirReward u.1 (s.2 0) (s.2 1) (s'.2 0) (s'.2 1) (u.2 ⟨0, Nat.zero_lt_one⟩)
  discount := 1

/-- Unfolding definition of `reservoirHMDP`. -/
theorem reservoirHMDP_def :
    reservoirHMDP =
      { paramDim := fun _ ↦ 1
        boolCPF := Fin.elim0
        contTrans := fun s _ u ↦ reservoirContTrans u.1 (s.2 0) (s.2 1) (u.2 ⟨0, Nat.zero_lt_one⟩)
        reward := fun s s' u ↦
          reservoirReward u.1 (s.2 0) (s.2 1) (s'.2 0) (s'.2 1) (u.2 ⟨0, Nat.zero_lt_one⟩)
        discount := 1 } := rfl

/-- Action parameter dimension of `reservoirHMDP` is `1` for both `drain` and `no_drain`. -/
@[simp, grind =]
theorem reservoirHMDP_paramDim (k : Fin 2) : reservoirHMDP.paramDim k = 1 := rfl

/-- Continuous transition map of `reservoirHMDP`. -/
@[simp, grind =]
theorem reservoirHMDP_contTrans (s : HybridState 0 2) (b' : Fin 0 → Bool)
    (u : ActionChoice 2 reservoirHMDP.paramDim) :
    reservoirHMDP.contTrans s b' u =
      reservoirContTrans u.1 (s.2 0) (s.2 1) (u.2 ⟨0, Nat.zero_lt_one⟩) := rfl

/-- Extended-real reward of `reservoirHMDP`. -/
@[simp, grind =]
theorem reservoirHMDP_reward (s s' : HybridState 0 2)
    (u : ActionChoice 2 reservoirHMDP.paramDim) :
    reservoirHMDP.reward s s' u =
      reservoirReward u.1 (s.2 0) (s.2 1) (s'.2 0) (s'.2 1) (u.2 ⟨0, Nat.zero_lt_one⟩) := rfl

/-- Discount factor of `reservoirHMDP` equals `1`. -/
@[simp, grind =]
theorem reservoirHMDP_discount : reservoirHMDP.discount = 1 := rfl

private abbrev resIdx (k : Fin 2) : Fin (reservoirHMDP.paramDim k) := ⟨0, Nat.zero_lt_one⟩

/-- `reservoirHMDP` satisfies `IsStochasticHMDP`. -/
theorem reservoirHMDP_isStochasticHMDP : reservoirHMDP.IsStochasticHMDP := by
  rw [isStochasticHMDP_iff]
  exact ⟨by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩

/-! #### Exact Horizon-1 Closed-Form Value Function and Greedy Policy -/

/-- Maximum safe single-stage `drain(e)` duration from water levels `(l₁, l₂)`: limited jointly by
downstream headroom `(4500 - l₁) / 200` and upstream available reserve `(l₂ - 50) / 100`. -/
noncomputable def reservoirMaxDrain (l₁ l₂ : ℝ) : ℝ :=
  min ((4500 - l₁) / 200) ((l₂ - 50) / 100)

/-- Unfolding definition of `reservoirMaxDrain`. -/
theorem reservoirMaxDrain_def (l₁ l₂ : ℝ) :
    reservoirMaxDrain l₁ l₂ = min ((4500 - l₁) / 200) ((l₂ - 50) / 100) := rfl

/-- At `(4500, 50)`, `reservoirMaxDrain` evaluates to `0`. -/
@[simp, grind =]
theorem reservoirMaxDrain_highLow : reservoirMaxDrain 4500 50 = 0 := by
  rw [reservoirMaxDrain_def]; norm_num

/-- On `[50, 4500]^2`, `reservoirMaxDrain` is nonnegative. -/
theorem reservoirMaxDrain_nonneg {l₁ l₂ : ℝ} (hs : inSafeReservoir l₁ l₂) :
    0 ≤ reservoirMaxDrain l₁ l₂ := by
  rw [inSafeReservoir_iff] at hs
  rw [reservoirMaxDrain_def]; exact le_min (by linarith) (by linarith)

/-- On `[50, 4500]^2`, `reservoirMaxDrain` never exceeds `445 / 10` (`44.5`). -/
theorem reservoirMaxDrain_le_max {l₁ l₂ : ℝ} (hs : inSafeReservoir l₁ l₂) :
    reservoirMaxDrain l₁ l₂ ≤ 445 / 10 := by
  rw [inSafeReservoir_iff] at hs
  rw [reservoirMaxDrain_def]
  exact (min_le_right _ _).trans (by linarith)

/-- Explicit horizon-1 stage policy executing `drain(reservoirMaxDrain l₁ l₂)`. -/
noncomputable def reservoirPolicy1 : reservoirHMDP.StagePolicy :=
  fun s ↦ ⟨0, fun _ ↦ reservoirMaxDrain (s.2 0) (s.2 1)⟩

/-- Unfolding definition of `reservoirPolicy1`. -/
theorem reservoirPolicy1_def (s : HybridState 0 2) :
    reservoirPolicy1 s = ⟨0, fun _ ↦ reservoirMaxDrain (s.2 0) (s.2 1)⟩ := rfl

/-- Action index selected by `reservoirPolicy1` is `0` (`drain`). -/
@[simp, grind =]
theorem reservoirPolicy1_fst (s : HybridState 0 2) : (reservoirPolicy1 s).1 = 0 := rfl

/-- Elapsed time selected by `reservoirPolicy1` is `reservoirMaxDrain (s.2 0) (s.2 1)`. -/
@[simp, grind =]
theorem reservoirPolicy1_snd (s : HybridState 0 2) (j : Fin (reservoirHMDP.paramDim 0)) :
    (reservoirPolicy1 s).2 j = reservoirMaxDrain (s.2 0) (s.2 1) := rfl

private theorem reservoir_bellmanQ_zero_eq (k : Fin 2) (s : HybridState 0 2)
    (y : Fin (reservoirHMDP.paramDim k) → ℝ) :
    reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 0) k s y =
      reservoirReward k (s.2 0) (s.2 1)
        (reservoirContTrans k (s.2 0) (s.2 1) (y (resIdx k)) 0)
        (reservoirContTrans k (s.2 0) (s.2 1) (y (resIdx k)) 1)
        (y (resIdx k)) := by
  rw [bellmanQ_zero_bool, valueIter_zero, mul_zero, add_zero]
  rfl

private theorem reservoir_policyStepEval_one_eq (s : HybridState 0 2) :
    reservoirHMDP.policyStepEval reservoirPolicy1 (reservoirHMDP.valueIter 0) s =
      if inSafeReservoir (s.2 0) (s.2 1) then
        (reservoirMaxDrain (s.2 0) (s.2 1) : EReal)
      else ⊥ := by
  rw [policyStepEval_def, reservoir_bellmanQ_zero_eq]
  simp only [reservoirPolicy1_fst, reservoirPolicy1_snd, reservoirContTrans_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, reservoirReward_def, ↓reduceIte]
  by_cases hs : inSafeReservoir (s.2 0) (s.2 1)
  · have he_nonneg : 0 ≤ reservoirMaxDrain (s.2 0) (s.2 1) := reservoirMaxDrain_nonneg hs
    have hpost : inSafeReservoir (s.2 0 + 200 * reservoirMaxDrain (s.2 0) (s.2 1))
        (s.2 1 - 100 * reservoirMaxDrain (s.2 0) (s.2 1)) := by
      rw [drainFeasible_iff_le_bounds he_nonneg hs, reservoirMaxDrain_def]
      exact ⟨min_le_left _ _, min_le_right _ _⟩
    split_ifs with hfeas
    · rfl
    · exact (hfeas ⟨he_nonneg, hs, hpost⟩).elim
  · split_ifs with hfeas
    · exact (hs hfeas.2.1).elim
    · rfl

/-- Exact closed-form horizon-1 value function of `reservoirHMDP`: `reservoirMaxDrain l₁ l₂` on the
safe box `[50, 4500]^2` and `⊥` (`-∞`) outside `[50, 4500]^2`. -/
theorem reservoirHMDP_valueIter_one_eq (s : HybridState 0 2) :
    reservoirHMDP.valueIter 1 s =
      if inSafeReservoir (s.2 0) (s.2 1) then
        (reservoirMaxDrain (s.2 0) (s.2 1) : EReal)
      else ⊥ := by
  rw [valueIter_succ]; refine le_antisymm ?_ ?_
  · rw [bellmanBackup_le_iff]; intro k y
    rw [reservoir_bellmanQ_zero_eq, reservoirReward_def]
    by_cases hs : inSafeReservoir (s.2 0) (s.2 1)
    · split_ifs with hfeas hk
      · subst hk
        simp only [reservoirContTrans_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hfeas
        have hbds := (drainFeasible_iff_le_bounds hfeas.1 hs).mp hfeas.2.2
        exact EReal.coe_le_coe_iff.mpr (le_min hbds.1 hbds.2)
      · exact EReal.coe_nonneg.mpr (reservoirMaxDrain_nonneg hs)
      · exact bot_le
    · split_ifs with hfeas hk
      · exact (hs hfeas.2.1).elim
      · exact (hs hfeas.2.1).elim
      · exact bot_le
  · rw [← reservoir_policyStepEval_one_eq s]
    exact policyStepEval_le_bellmanBackup reservoirHMDP reservoirPolicy1
      (reservoirHMDP.valueIter 0) s

/-- `reservoirPolicy1` (`drain(reservoirMaxDrain l₁ l₂)`) is stage-greedy at horizon 1 across the
entire state space. -/
theorem reservoirPolicy1_isStageGreedy :
    reservoirHMDP.IsStageGreedy (reservoirHMDP.valueIter 0) reservoirPolicy1 := by
  rw [isStageGreedy_iff]; intro s
  rw [reservoir_policyStepEval_one_eq s, ← reservoirHMDP_valueIter_one_eq s, valueIter_succ]

/-! #### Non-Myopic Horizon-2 Interleaving at `sHighLow = (4500, 50)` -/

/-- Boundary safe state `(4500, 50)` where downstream reservoir `l₁ = 4500` is at full safe capacity
and upstream reservoir `l₂ = 50` is at minimum safe reserve. -/
def sHighLow : HybridState 0 2 := (Fin.elim0, ![4500, 50])

/-- Unfolding definition of `sHighLow`. -/
theorem sHighLow_def : sHighLow = (Fin.elim0, ![4500, 50]) := rfl

/-- Downstream water level `l₁` of `sHighLow` equals `4500`. -/
@[simp, grind =]
theorem sHighLow_snd_zero : sHighLow.2 0 = 4500 := rfl

/-- Upstream water level `l₂` of `sHighLow` equals `50`. -/
@[simp, grind =]
theorem sHighLow_snd_one : sHighLow.2 1 = 50 := rfl

private theorem safe_highLow_levels : inSafeReservoir 4500 50 := by
  rw [inSafeReservoir_iff]; norm_num

/-- `sHighLow` lies inside the safe reservoir box `[50, 4500]^2`. -/
theorem sHighLow_inSafeReservoir : inSafeReservoir (sHighLow.2 0) (sHighLow.2 1) :=
  safe_highLow_levels

/-- At `sHighLow = (4500, 50)`, horizon-1 optimal value is `0` because zero positive `drain` can be
executed without overflowing `l₁` and underflowing `l₂`. -/
theorem reservoirHMDP_valueIter_one_highLow :
    reservoirHMDP.valueIter 1 sHighLow = 0 := by
  rw [reservoirHMDP_valueIter_one_eq]
  split_ifs with hs
  · simp
  · exact (hs sHighLow_inSafeReservoir).elim

/-- Exact horizon-2 state-action quality of `drain(e)` (`k = 0`) at `sHighLow`: `0` when `e = 0` and
`⊥` (`-∞`) for every nonzero `e ≠ 0`. -/
theorem reservoirHMDP_bellmanQ_drain_highLow (e : ℝ) :
    reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) 0 sHighLow (fun _ ↦ e) =
      if e = 0 then 0 else ⊥ := by
  rw [bellmanQ_zero_bool]
  simp only [reservoirHMDP_reward, reservoirHMDP_contTrans, reservoirHMDP_discount,
    sHighLow_snd_zero, sHighLow_snd_one, reservoirContTrans_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, EReal.coe_one, one_mul]
  by_cases he : e = 0
  · subst he
    have hs' : (Fin.elim0, ![4500 + 200 * (0 : ℝ), 50 - 100 * (0 : ℝ)]) = sHighLow := by
      ext i <;> [exact Fin.elim0 i; (fin_cases i <;> simp)]
    rw [hs', reservoirHMDP_valueIter_one_highLow, add_zero]
    have h4500 : (4500 : ℝ) + 200 * 0 = 4500 := by ring
    have h50 : (50 : ℝ) - 100 * 0 = 50 := by ring
    rw [h4500, h50, reservoirReward_zero_elapsed 0 safe_highLow_levels]; simp
  · have hnot : ¬(0 ≤ e ∧ inSafeReservoir 4500 50 ∧
        inSafeReservoir (4500 + 200 * e) (50 - 100 * e)) := by
      rintro ⟨he0, _, hpost⟩
      have hbds := (drainFeasible_iff_le_bounds he0 safe_highLow_levels).mp hpost
      exact he (le_antisymm (by linarith [hbds.1]) he0)
    have hbot : reservoirReward 0 4500 50 (4500 + 200 * e) (50 - 100 * e) e = ⊥ := by
      rw [reservoirReward_def, ite_eq_right_iff.mpr (fun hf ↦ (hnot hf).elim)]
    rw [hbot, EReal.bot_add, ite_eq_right_iff.mpr (fun he0 ↦ (he he0).elim)]

/-- Every stage-1 `drain(e)` action at `sHighLow` achieves horizon-2 quality at most `0`. -/
theorem reservoirHMDP_bellmanQ_drain_highLow_le_zero (e : ℝ) :
    reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) 0 sHighLow (fun _ ↦ e) ≤ 0 := by
  rw [reservoirHMDP_bellmanQ_drain_highLow]; split_ifs
  · exact le_rfl
  · exact bot_le

/-- Exact horizon-2 state-action quality of `no_drain(e)` (`k = 1`) at `sHighLow = (4500, 50)`:
waiting `e ∈ [0, 89 / 8]` allows rainfall to replenish `l₂` to `50 + 400e` while `l₁` recedes to
`4500 - 300e`, unlocking stage-2 `drain` reward `(3 / 2) * e`, whereas `e ∉ [0, 89 / 8]` yields
`⊥`. -/
theorem reservoirHMDP_bellmanQ_noDrain_highLow (e : ℝ) :
    reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) 1 sHighLow (fun _ ↦ e) =
      if 0 ≤ e ∧ e ≤ 89 / 8 then ((3 / 2 * e : ℝ) : EReal) else ⊥ := by
  rw [bellmanQ_zero_bool]
  simp only [reservoirHMDP_reward, reservoirHMDP_contTrans, reservoirHMDP_discount,
    sHighLow_snd_zero, sHighLow_snd_one, reservoirContTrans_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, EReal.coe_one, one_mul]
  by_cases hbd : 0 ≤ e ∧ e ≤ 89 / 8
  · have hpost : inSafeReservoir (4500 - 300 * e) (50 + 400 * e) := by
      rw [noDrainFeasible_iff_le_bounds hbd.1 safe_highLow_levels]
      exact ⟨by linarith [hbd.2], by linarith [hbd.2]⟩
    have hrew : reservoirReward 1 4500 50 (4500 - 300 * e) (50 + 400 * e) e = 0 := by
      rw [reservoirReward_def]; split_ifs with hf hk
      · exact absurd hk (by decide)
      · rfl
      · exact (hf ⟨hbd.1, safe_highLow_levels, hpost⟩).elim
    rw [hrew, zero_add, reservoirHMDP_valueIter_one_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hbd, hpost, ↓reduceIte]
    congr 1
    rw [reservoirMaxDrain_def]
    have h1 : (4500 - (4500 - 300 * e)) / 200 = 3 / 2 * e := by ring
    have h2 : (50 + 400 * e - 50) / 100 = 4 * e := by ring
    rw [h1, h2, min_eq_left (by linarith [hbd.1])]
  · have hnot : ¬(0 ≤ e ∧ inSafeReservoir 4500 50 ∧
        inSafeReservoir (4500 - 300 * e) (50 + 400 * e)) := by
      rintro ⟨he0, _, hpost⟩
      have hbds := (noDrainFeasible_iff_le_bounds he0 safe_highLow_levels).mp hpost
      exact hbd ⟨he0, by linarith [hbds.2]⟩
    have hbot : reservoirReward 1 4500 50 (4500 - 300 * e) (50 + 400 * e) e = ⊥ := by
      rw [reservoirReward_def, ite_eq_right_iff.mpr (fun hf ↦ (hnot hf).elim)]
    rw [hbot, EReal.bot_add, ite_eq_right_iff.mpr (fun hbd0 ↦ (hbd hbd0).elim)]

/-- Non-myopic horizon-2 interleaving theorem at `sHighLow = (4500, 50)`: optimal two-stage control
achieves value `267 / 16` (`16.6875`) by executing `no_drain(89 / 8)` at stage 1 (replenishing `l₂`
from `50` to `4500` while `l₁` drops from `4500` to `2325 / 2`) followed by `drain(267 / 16)` at
stage 2. -/
theorem reservoirHMDP_valueIter_two_highLow :
    reservoirHMDP.valueIter 2 sHighLow = ((267 / 16 : ℝ) : EReal) := by
  rw [valueIter_succ]; refine le_antisymm ?_ ?_
  · rw [bellmanBackup_le_iff]; intro k y
    fin_cases k
    · have hy : y = fun _ ↦ y (resIdx 0) := funext fun i ↦ by fin_cases i; rfl
      rw [hy]
      exact (reservoirHMDP_bellmanQ_drain_highLow_le_zero _).trans (by norm_num)
    · have hy : y = fun _ ↦ y (resIdx 1) := funext fun i ↦ by fin_cases i; rfl
      have hsub : reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) 1 sHighLow
          (fun _ ↦ y (resIdx 1)) ≤ ((267 / 16 : ℝ) : EReal) := by
        rw [reservoirHMDP_bellmanQ_noDrain_highLow]
        split_ifs with hbd
        · exact EReal.coe_le_coe_iff.mpr (by linarith [hbd.2])
        · exact bot_le
      have hsub' : reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) 1 sHighLow y ≤
          ((267 / 16 : ℝ) : EReal) := by
        conv_lhs => rw [hy]
        exact hsub
      exact hsub'
  · let yOpt : Fin (reservoirHMDP.paramDim 1) → ℝ := fun _ ↦ 89 / 8
    refine (le_bellmanBackup reservoirHMDP (reservoirHMDP.valueIter 1) 1 sHighLow yOpt).trans' ?_
    rw [reservoirHMDP_bellmanQ_noDrain_highLow (89 / 8)]
    split_ifs with hbd
    · norm_num
    · exact (hbd ⟨by norm_num, le_rfl⟩).elim

/-- Uniqueness of the stage-1 non-myopic action at `sHighLow`: every action `(k, y)` other than
`no_drain(89 / 8)` achieves strictly smaller horizon-2 quality than `valueIter 2 sHighLow`. -/
theorem reservoirHMDP_bellmanQ_lt_two_highLow {k : Fin 2}
    {y : Fin (reservoirHMDP.paramDim k) → ℝ} (hne : ¬(k = 1 ∧ y ⟨0, Nat.zero_lt_one⟩ = 89 / 8)) :
    reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) k sHighLow y <
      reservoirHMDP.valueIter 2 sHighLow := by
  rw [reservoirHMDP_valueIter_two_highLow]
  fin_cases k
  · have hy : y = fun _ ↦ y (resIdx 0) := funext fun i ↦ by fin_cases i; rfl
    rw [hy]
    exact (reservoirHMDP_bellmanQ_drain_highLow_le_zero _).trans_lt (by norm_num)
  · have hy : y = fun _ ↦ y (resIdx 1) := funext fun i ↦ by fin_cases i; rfl
    have hsub : reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) 1 sHighLow
        (fun _ ↦ y (resIdx 1)) < ((267 / 16 : ℝ) : EReal) := by
      rw [reservoirHMDP_bellmanQ_noDrain_highLow]
      split_ifs with hbd
      · have hlt : y (resIdx 1) < 89 / 8 :=
          lt_of_le_of_ne hbd.2 fun heq ↦ hne ⟨rfl, heq⟩
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      · exact EReal.bot_lt_coe _
    have hsub' : reservoirHMDP.bellmanQ (reservoirHMDP.valueIter 1) 1 sHighLow y <
        ((267 / 16 : ℝ) : EReal) := by
      conv_lhs => rw [hy]
      exact hsub
    exact hsub'

/-- Strict multi-stage value improvement at `sHighLow` via interleaving `no_drain` with `drain`:
`0 = V^1(4500, 50) < V^2(4500, 50) = 267 / 16`. -/
theorem reservoirHMDP_valueIter_one_lt_two_highLow :
    reservoirHMDP.valueIter 1 sHighLow < reservoirHMDP.valueIter 2 sHighLow := by
  rw [reservoirHMDP_valueIter_one_highLow, reservoirHMDP_valueIter_two_highLow]
  norm_num

/-! #### Uniform Action-Grid Discretization Convergence for Reservoir Management -/

/-- Uniform `(N + 1)`-point action grid `{44.5 * i / N | 0 ≤ i ≤ N}` spanning the full feasible
elapsed-time interval `[0, 44.5]` on `[50, 4500]^2` (`(4500 - 50) / 100 = 445 / 10`). -/
noncomputable def reservoirSliceGrid (N : ℕ) : Finset (Fin 1 → ℝ) :=
  @Finset.image ℕ (Fin 1 → ℝ) (Classical.decEq _)
    (fun i ↦ fun _ ↦ (445 / 10 : ℝ) * (i : ℝ) / (N : ℝ)) (Finset.range (N + 1))

/-- Unfolding definition of `reservoirSliceGrid`. -/
theorem reservoirSliceGrid_def (N : ℕ) :
    reservoirSliceGrid N =
      @Finset.image ℕ (Fin 1 → ℝ) (Classical.decEq _)
        (fun i ↦ fun _ ↦ (445 / 10 : ℝ) * (i : ℝ) / (N : ℝ)) (Finset.range (N + 1)) := rfl

/-- `reservoirSliceGrid N` is nonempty for every `N : ℕ`. -/
@[simp]
theorem reservoirSliceGrid_nonempty (N : ℕ) : (reservoirSliceGrid N).Nonempty := by
  rw [reservoirSliceGrid_def]
  exact @Finset.Nonempty.image ℕ (Fin 1 → ℝ) (Classical.decEq _) _ (by simp) _

/-- Uniform `O(1 / N)` discretization convergence on `[50, 4500]^2`: for every `N ≥ 1` and every
safe water-level state `s`, discretized horizon-1 value iteration over `reservoirSliceGrid N`
evaluates to a finite real `r` within `(445 / 10) / N` below the continuous optimum
`reservoirMaxDrain (s.2 0) (s.2 1)`. -/
theorem reservoirHMDP_discValueIter_one_approx {N : ℕ} (hN : 1 ≤ N)
    {s : HybridState 0 2} (hs : inSafeReservoir (s.2 0) (s.2 1)) :
    ∃ r : ℝ,
      reservoirHMDP.discValueIter (fun _ ↦ reservoirSliceGrid N) 1 s = (r : EReal) ∧
      0 ≤ reservoirMaxDrain (s.2 0) (s.2 1) - r ∧
      reservoirMaxDrain (s.2 0) (s.2 1) - r ≤ (445 / 10 : ℝ) / (N : ℝ) := by
  set eStar := reservoirMaxDrain (s.2 0) (s.2 1)
  set Mmax : ℝ := 445 / 10
  have hMpos : 0 < Mmax := by norm_num [Mmax]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have heStar_nonneg : 0 ≤ eStar := reservoirMaxDrain_nonneg hs
  have heStar_le : eStar ≤ Mmax := reservoirMaxDrain_le_max hs
  set q : ℝ := eStar * (N : ℝ) / Mmax
  have hq_nonneg : 0 ≤ q := div_nonneg (mul_nonneg heStar_nonneg hNpos.le) hMpos.le
  have hq_le_N : q ≤ (N : ℝ) := by
    dsimp only [q]; rw [div_le_iff₀ hMpos]; nlinarith
  set idx : ℕ := ⌊q⌋₊
  have hidx_le_q : (idx : ℝ) ≤ q := Nat.floor_le hq_nonneg
  have hq_lt_succ : q < (idx : ℝ) + 1 := Nat.lt_floor_add_one q
  have hidx_le_N : idx ≤ N := Nat.cast_le.mp (hidx_le_q.trans hq_le_N)
  set eGrid : ℝ := Mmax * (idx : ℝ) / (N : ℝ)
  have heGrid_nonneg : 0 ≤ eGrid :=
    div_nonneg (mul_nonneg hMpos.le (Nat.cast_nonneg idx)) hNpos.le
  have hq_eq : Mmax * q = eStar * (N : ℝ) := by dsimp only [q]; field_simp [hMpos.ne']
  have heGrid_le_eStar : eGrid ≤ eStar := by
    dsimp only [eGrid]; rw [div_le_iff₀ hNpos]
    linarith [mul_le_mul_of_nonneg_left hidx_le_q hMpos.le]
  have heStar_sub_le : eStar - eGrid ≤ Mmax / (N : ℝ) := by
    dsimp only [eGrid]
    rw [le_div_iff₀ hNpos, sub_mul, div_mul_cancel₀ _ hNpos.ne']
    linarith [mul_le_mul_of_nonneg_left hq_lt_succ.le hMpos.le]
  let yGrid : Fin (reservoirHMDP.paramDim 0) → ℝ := fun _ ↦ eGrid
  let slices : ∀ k : Fin 2, Finset (Fin (reservoirHMDP.paramDim k) → ℝ) :=
    fun _ ↦ reservoirSliceGrid N
  have hyGrid_mem : yGrid ∈ slices 0 := by
    change yGrid ∈ reservoirSliceGrid N
    rw [reservoirSliceGrid_def]
    exact (@Finset.mem_image ℕ (Fin 1 → ℝ) (Classical.decEq _) _ _ _).mpr
      ⟨idx, Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le_N), rfl⟩
  have hpost : inSafeReservoir (s.2 0 + 200 * eGrid) (s.2 1 - 100 * eGrid) := by
    rw [drainFeasible_iff_le_bounds heGrid_nonneg hs]
    exact ⟨heGrid_le_eStar.trans (min_le_left _ _), heGrid_le_eStar.trans (min_le_right _ _)⟩
  have hlow : (eGrid : EReal) ≤ reservoirHMDP.discValueIter slices 1 s := by
    rw [discValueIter_succ]
    refine (le_discBellmanBackup reservoirHMDP slices
      (reservoirHMDP.discValueIter slices 0) hyGrid_mem s).trans' ?_
    rw [bellmanQ_zero_bool, discValueIter_zero, mul_zero, add_zero]
    simp only [reservoirHMDP_reward, reservoirHMDP_contTrans, reservoirContTrans_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, reservoirReward_def, ↓reduceIte, yGrid]
    split_ifs with hf
    · rfl
    · exact (hf ⟨heGrid_nonneg, hs, hpost⟩).elim
  have hhigh : reservoirHMDP.discValueIter slices 1 s ≤ (eStar : EReal) := by
    have hle := discValueIter_le_valueIter reservoirHMDP_isStochasticHMDP slices 1 s
    have hval1 : reservoirHMDP.valueIter 1 s = (eStar : EReal) := by
      rw [reservoirHMDP_valueIter_one_eq s, ite_eq_left_iff.mpr (fun hf ↦ (hf hs).elim)]
    exact hle.trans_eq hval1
  set v := reservoirHMDP.discValueIter slices 1 s
  have hv_ne_bot : v ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe eGrid).trans_le hlow)
  have hv_ne_top : v ≠ ⊤ := ne_of_lt (hhigh.trans_lt (EReal.coe_lt_top eStar))
  refine ⟨v.toReal, (EReal.coe_toReal hv_ne_top hv_ne_bot).symm, ?_, ?_⟩
  · have hle_real : v.toReal ≤ eStar :=
      EReal.coe_le_coe_iff.mp ((EReal.coe_toReal hv_ne_top hv_ne_bot).le.trans hhigh)
    linarith
  · have hge_real : eGrid ≤ v.toReal :=
      EReal.coe_le_coe_iff.mp (hlow.trans (EReal.coe_toReal hv_ne_top hv_ne_bot).ge)
    linarith

/-- Uniform `ε`-approximation corollary: for every tolerance `ε > 0`, there exists a slice-count
threshold `N₀ ≥ 1` such that for every `N ≥ N₀` and every safe reservoir state `(l₁, l₂)` in
`[50, 4500]^2`, `N`-slice discretized value iteration approximates `reservoirMaxDrain l₁ l₂` within
`< ε`. -/
theorem reservoirHMDP_discValueIter_one_uniform_converges {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ s : HybridState 0 2,
      inSafeReservoir (s.2 0) (s.2 1) →
      ∃ r : ℝ,
        reservoirHMDP.discValueIter (fun _ ↦ reservoirSliceGrid N) 1 s = (r : EReal) ∧
        |reservoirMaxDrain (s.2 0) (s.2 1) - r| < ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((445 / 10 : ℝ) / ε)
  have hN₀_pos : 1 ≤ N₀ := by
    by_contra hlt
    have h0 : N₀ = 0 := by omega
    subst h0; simp at hN₀
    have hpos : 0 < (445 / 10 : ℝ) / ε := div_pos (by norm_num) hε
    linarith
  refine ⟨N₀, hN₀_pos, fun N hN s hs ↦ ?_⟩
  obtain ⟨r, hr, hnonneg, hle⟩ := reservoirHMDP_discValueIter_one_approx (hN₀_pos.trans hN) hs
  refine ⟨r, hr, ?_⟩
  rw [abs_of_nonneg hnonneg]
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hN₀_pos.trans hN))
  have hN₀_le_N : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hstep : (445 / 10 : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (445 / 10 : ℝ) < ε * (N₀ : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN₀; linarith
    nlinarith
  exact hle.trans_lt hstep

end WaterReservoir

end Papers.arxiv_2511_02093
