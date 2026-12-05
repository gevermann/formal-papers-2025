module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Schaurecker, David Wozabal, Nils
   Löhndorf, Thorsten Staake, "High-frequency intraday trading for battery storages",
   arXiv:2504.06932 (v1), https://arxiv.org/abs/2504.06932, DOI:
   https://doi.org/10.1016/j.apenergy.2026.128550. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06932.BellmanDP
public import Papers.arxiv_2504_06932.OrderBook
public import Papers.arxiv_2504_06932.Errata

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid-Interpolated Dynamic Programming, Exact Reachable Grid, and Spread-Penalized Policy

Formalizes the value-function grid approximation and forward-pass execution of Algorithm 2, the
exactness-without-interpolation theorem (Proposition 1) with explicit reachable state grids
`G_t` and cumulative lot bounds `\mathcal{K}_t^\pm`, and the bid-ask spread-penalized rolling
intrinsic reward of Schaurecker, Wozabal, Löhndorf, and Staake (`arXiv:2504.06932v1`).

## Main declarations

- `Papers.arxiv_2504_06932.approxDPValueAux`,
  `Papers.arxiv_2504_06932.approxDPValue`,
  `Papers.arxiv_2504_06932.approxDPValue_of_ge`,
  `Papers.arxiv_2504_06932.approxDPValue_of_lt`: backward-induction approximate DP value
  function linearly interpolated along an `IntervalSubdivision 0 B.sBar` (`alg:DP_RI_algo`).
- `Papers.arxiv_2504_06932.IsValidDPForwardTrajectory`,
  `Papers.arxiv_2504_06932.isValidDPForwardTrajectory_feasible`,
  `Papers.arxiv_2504_06932.exists_isValidDPForwardTrajectory`: repaired forward pass of
  Algorithm 2 using `stateTransition` and physical feasibility along generated schedules.
- `Papers.arxiv_2504_06932.reachableStateSet`,
  `Papers.arxiv_2504_06932.reachableStateSet_subset_Icc`,
  `Papers.arxiv_2504_06932.approxDPValue_eq_reducedDPValue_of_grid_covers`: finite reachable
  storage states and exact coincidence of `approxDPValue` with `reducedDPValue` whenever the grid
  covers all reachable states (Proposition 1).
- `Papers.arxiv_2504_06932.explicitKPlusBound`,
  `Papers.arxiv_2504_06932.explicitKMinusBound`,
  `Papers.arxiv_2504_06932.explicitKPlus`,
  `Papers.arxiv_2504_06932.explicitKMinus`,
  `Papers.arxiv_2504_06932.explicitReachableGrid`,
  `Papers.arxiv_2504_06932.reachableStateSet_zero_subset_explicitReachableGrid`: explicit
  recurrence for `G_t` and `\mathcal{K}_t^\pm` in the `\kappa = 1`, `f^0 = 0` regime
  (`main.tex:438–449`).
- `Papers.arxiv_2504_06932.penalizedClearingReward`,
  `Papers.arxiv_2504_06932.penalizedClearingReward_le_of_nonneg`,
  `Papers.arxiv_2504_06932.penalizedClearingReward_anti_spread`: parametric bid-ask spread
  penalty `\hat{\pi}_t` (`main.tex:648`, Section 4.4).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.06932v1`):
- Value-function interpolation and Algorithm 2 (`main.tex:397–431`, `alg:DP_RI_algo`):
  `approxDPValue`, `IsValidDPForwardTrajectory`, `isValidDPForwardTrajectory_feasible`.
- Proposition 1 (`main.tex:434–450`): `reachableStateSet`,
  `approxDPValue_eq_reducedDPValue_of_grid_covers`, `explicitKPlusBound`, `explicitKMinusBound`,
  `explicitReachableGrid`, `reachableStateSet_zero_subset_explicitReachableGrid`.
- Section 4.4 (`main.tex:648`): `penalizedClearingReward` and its monotonicity/anti-spread
  properties.

## Formalization notes

Uses the repaired `(m - 1)` uniform-grid piecewise-linear interpolant and `stateTransition`
forward-pass state update documented under `## Formalization Notes` in
`Papers/arxiv_2504_06932/README.md` and `Papers/arxiv_2504_06932/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06932

/-! ### 1. Grid-Interpolated Approximate DP and Algorithm 2 (`main.tex:397–431`) -/

/-- Auxiliary backward-induction recursion for the grid-interpolated approximate dynamic program
(`alg:DP_RI_algo`, `main.tex:397–422`), indexed by remaining stages `rem`. For `rem ≥ 2`, the
continuation value is linearly interpolated along `G : IntervalSubdivision 0 B.sBar`. -/
def approxDPValueAux (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) (f0 : Fin T → ℝ)
    (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | rem + 1, s =>
    if h : T - (rem + 1) < T then
      let Vnext : ℝ → ℝ :=
        if rem = 0 then (fun _ ↦ 0)
        else G.piecewiseLinear (approxDPValueAux B T books f0 kappa G rem)
      if hne : (feasibleLotFinset B kappa s (f0 ⟨T - (rem + 1), h⟩)).Nonempty then
        (feasibleLotFinset B kappa s (f0 ⟨T - (rem + 1), h⟩)).sup' hne (fun k ↦
          (books ⟨T - (rem + 1), h⟩).clearingReward B ((k : ℝ) * B.unit) +
            Vnext (stateTransition B s (f0 ⟨T - (rem + 1), h⟩ + (k : ℝ) * B.unit)))
      else 0
    else 0

theorem approxDPValueAux_def (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) (rem : ℕ) (s : ℝ) :
    approxDPValueAux B T books f0 kappa G rem s =
      match rem with
      | 0 => 0
      | rem' + 1 =>
        if h : T - (rem' + 1) < T then
          let Vnext : ℝ → ℝ :=
            if rem' = 0 then (fun _ ↦ 0)
            else G.piecewiseLinear (approxDPValueAux B T books f0 kappa G rem')
          if hne : (feasibleLotFinset B kappa s (f0 ⟨T - (rem' + 1), h⟩)).Nonempty then
            (feasibleLotFinset B kappa s (f0 ⟨T - (rem' + 1), h⟩)).sup' hne (fun k ↦
              (books ⟨T - (rem' + 1), h⟩).clearingReward B ((k : ℝ) * B.unit) +
                Vnext (stateTransition B s (f0 ⟨T - (rem' + 1), h⟩ + (k : ℝ) * B.unit)))
          else 0
        else 0 := by
  cases rem <;> rfl

@[simp, grind =]
theorem approxDPValueAux_zero (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) (s : ℝ) :
    approxDPValueAux B T books f0 kappa G 0 s = 0 := by rfl

theorem approxDPValueAux_succ (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) (rem : ℕ) (s : ℝ) :
    approxDPValueAux B T books f0 kappa G (rem + 1) s =
      if h : T - (rem + 1) < T then
        let Vnext : ℝ → ℝ :=
          if rem = 0 then (fun _ ↦ 0)
          else G.piecewiseLinear (approxDPValueAux B T books f0 kappa G rem)
        if hne : (feasibleLotFinset B kappa s (f0 ⟨T - (rem + 1), h⟩)).Nonempty then
          (feasibleLotFinset B kappa s (f0 ⟨T - (rem + 1), h⟩)).sup' hne (fun k ↦
            (books ⟨T - (rem + 1), h⟩).clearingReward B ((k : ℝ) * B.unit) +
              Vnext (stateTransition B s (f0 ⟨T - (rem + 1), h⟩ + (k : ℝ) * B.unit)))
        else 0
      else 0 := by rfl

/-- Approximate value function `\tilde V_t(s)` of the grid-interpolated dynamic program
(`alg:DP_RI_algo`, `main.tex:397–422`) over `G : IntervalSubdivision 0 B.sBar` at stage `t : ℕ`,
with terminal boundary condition `\tilde V_t(s) = 0` for `t ≥ T`. -/
def approxDPValue (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook) (f0 : Fin T → ℝ)
    (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) (t : ℕ) (s : ℝ) : ℝ :=
  approxDPValueAux B T books f0 kappa G (T - t) s

theorem approxDPValue_def (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) (t : ℕ) (s : ℝ) :
    approxDPValue B T books f0 kappa G t s =
      approxDPValueAux B T books f0 kappa G (T - t) s := by rfl

/-- Terminal boundary condition `\tilde V_t(s) = 0` for `t ≥ T`. -/
@[simp]
theorem approxDPValue_of_ge (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) {t : ℕ} (ht : T ≤ t)
    (s : ℝ) :
    approxDPValue B T books f0 kappa G t s = 0 := by
  rw [approxDPValue_def, Nat.sub_eq_zero_of_le ht, approxDPValueAux_zero]

/-- Backward Bellman recursion for `approxDPValue` at any active stage `t < T`, interpolating the
next-stage value function via `G.piecewiseLinear` (`alg:DP_RI_algo`). -/
theorem approxDPValue_of_lt (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) {t : ℕ} (ht : t < T)
    (s : ℝ) :
    approxDPValue B T books f0 kappa G t s =
      let S := feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)
      if hne : S.Nonempty then
        S.sup' hne fun k : ℤ ↦
          (books ⟨t, ht⟩).clearingReward B ((k : ℝ) * B.unit) +
            G.piecewiseLinear (approxDPValue B T books f0 kappa G (t + 1))
              (stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit))
      else 0 := by
  have hsub1 : T - t = (T - (t + 1)) + 1 := by omega
  have hsub2 : T - ((T - (t + 1)) + 1) = t := by omega
  rw [approxDPValue_def, hsub1, approxDPValueAux_succ]
  have hlt1 : T - ((T - (t + 1)) + 1) < T := by omega
  have hfin : (⟨T - ((T - (t + 1)) + 1), hlt1⟩ : Fin T) = ⟨t, ht⟩ := Fin.ext hsub2
  simp only [hlt1, ↓reduceDIte, hfin]
  by_cases hrem : T - (t + 1) = 0
  · have hV : approxDPValue B T books f0 kappa G (t + 1) = fun _ ↦ 0 := by
      funext x
      rw [approxDPValue_def, hrem, approxDPValueAux_zero]
    simp only [hrem, ↓reduceIte, hV, IntervalSubdivision.piecewiseLinear_const]
  · simp only [hrem, ↓reduceIte]
    rfl

/-- On an `m`-point (`m ≥ 2`) uniform grid of `[0, s̄]` (`0 < s̄`), the interpolated continuation
value in `approxDPValue` agrees on every cell `i` with the repaired `(m - 1)` linear
interpolation formula from `Errata.lean`. -/
theorem approxDPValue_uniform_continuation_eq (B : BatteryParams) (T : ℕ)
    (books : Fin T → OrderBook) (f0 : Fin T → ℝ) (kappa : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hsBar : 0 < B.sBar) (t : ℕ) (i : Fin (m - 1)) {s : ℝ}
    (hs : s ∈ Set.Icc
      ((IntervalSubdivision.uniform hsBar.le (m - 1) (Nat.sub_pos_of_lt hm)).pts i.castSucc)
      ((IntervalSubdivision.uniform hsBar.le (m - 1) (Nat.sub_pos_of_lt hm)).pts i.succ)) :
    let G := IntervalSubdivision.uniform hsBar.le (m - 1) (Nat.sub_pos_of_lt hm)
    ((m - 1 : ℕ) * (G.pts i.succ - s) / B.sBar) *
        approxDPValue B T books f0 kappa G (t + 1) (G.pts i.castSucc) +
      ((m - 1 : ℕ) * (s - G.pts i.castSucc) / B.sBar) *
        approxDPValue B T books f0 kappa G (t + 1) (G.pts i.succ) =
      G.piecewiseLinear (approxDPValue B T books f0 kappa G (t + 1)) s :=
  repairedUniformInterp_eq_piecewiseLinear hm hsBar
    (approxDPValue B T books f0 kappa
      (IntervalSubdivision.uniform hsBar.le (m - 1) (Nat.sub_pos_of_lt hm)) (t + 1)) i hs

/-- Repaired forward pass of Algorithm 2 (`alg:DP_RI_algo`, `main.tex:424–430`): starting from
`sSeq 0 = s0`, each period `t : Fin T` selects a greedy optimal lot action
`kSeq t ∈ feasibleLotFinset B kappa (sSeq t.val) (f0 t)` and advances the state of charge via
`stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit)`. -/
def IsValidDPForwardTrajectory (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) (s0 : ℝ)
    (kSeq : Fin T → ℤ) (sSeq : ℕ → ℝ) : Prop :=
  sSeq 0 = s0 ∧
    ∀ t : Fin T,
      kSeq t ∈ feasibleLotFinset B kappa (sSeq t.val) (f0 t) ∧
      (∀ k ∈ feasibleLotFinset B kappa (sSeq t.val) (f0 t),
        (books t).clearingReward B ((k : ℝ) * B.unit) +
          (if t.val + 1 = T then 0
           else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
             (stateTransition B (sSeq t.val) (f0 t + (k : ℝ) * B.unit))) ≤
        (books t).clearingReward B ((kSeq t : ℝ) * B.unit) +
          (if t.val + 1 = T then 0
           else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
             (stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit)))) ∧
      sSeq (t.val + 1) = stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit)

theorem isValidDPForwardTrajectory_def (B : BatteryParams) (T : ℕ) (books : Fin T → OrderBook)
    (f0 : Fin T → ℝ) (kappa : ℕ) (G : IntervalSubdivision 0 B.sBar) (s0 : ℝ)
    (kSeq : Fin T → ℤ) (sSeq : ℕ → ℝ) :
    IsValidDPForwardTrajectory B T books f0 kappa G s0 kSeq sSeq =
      (sSeq 0 = s0 ∧
        ∀ t : Fin T,
          kSeq t ∈ feasibleLotFinset B kappa (sSeq t.val) (f0 t) ∧
          (∀ k ∈ feasibleLotFinset B kappa (sSeq t.val) (f0 t),
            (books t).clearingReward B ((k : ℝ) * B.unit) +
              (if t.val + 1 = T then 0
               else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
                 (stateTransition B (sSeq t.val) (f0 t + (k : ℝ) * B.unit))) ≤
            (books t).clearingReward B ((kSeq t : ℝ) * B.unit) +
              (if t.val + 1 = T then 0
               else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
                 (stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit)))) ∧
          sSeq (t.val + 1) = stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit)) := by
  rfl

@[simp, grind =]
theorem isValidDPForwardTrajectory_iff {B : BatteryParams} {T : ℕ}
    {books : Fin T → OrderBook} {f0 : Fin T → ℝ} {kappa : ℕ}
    {G : IntervalSubdivision 0 B.sBar} {s0 : ℝ} {kSeq : Fin T → ℤ} {sSeq : ℕ → ℝ} :
    IsValidDPForwardTrajectory B T books f0 kappa G s0 kSeq sSeq ↔
      sSeq 0 = s0 ∧
        ∀ t : Fin T,
          kSeq t ∈ feasibleLotFinset B kappa (sSeq t.val) (f0 t) ∧
          (∀ k ∈ feasibleLotFinset B kappa (sSeq t.val) (f0 t),
            (books t).clearingReward B ((k : ℝ) * B.unit) +
              (if t.val + 1 = T then 0
               else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
                 (stateTransition B (sSeq t.val) (f0 t + (k : ℝ) * B.unit))) ≤
            (books t).clearingReward B ((kSeq t : ℝ) * B.unit) +
              (if t.val + 1 = T then 0
               else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
                 (stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit)))) ∧
          sSeq (t.val + 1) = stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit) := by
  rw [isValidDPForwardTrajectory_def]

/-- Every updated position `f0 t + kSeq t * u` and subsequent state `sSeq (t.val + 1)` along a
valid Algorithm 2 forward trajectory satisfies the physical power limits `[f̲, f̄]` and storage
capacity limits `[0, s̄]`. -/
theorem isValidDPForwardTrajectory_feasible {B : BatteryParams} {T : ℕ}
    {books : Fin T → OrderBook} {f0 : Fin T → ℝ} {kappa : ℕ}
    {G : IntervalSubdivision 0 B.sBar} {s0 : ℝ} {kSeq : Fin T → ℤ} {sSeq : ℕ → ℝ}
    (h : IsValidDPForwardTrajectory B T books f0 kappa G s0 kSeq sSeq) (t : Fin T) :
    f0 t + (kSeq t : ℝ) * B.unit ∈ Set.Icc B.fUnder B.fBar ∧
      sSeq (t.val + 1) ∈ Set.Icc 0 B.sBar := by
  rw [isValidDPForwardTrajectory_iff] at h
  obtain ⟨_, hstep⟩ := h
  obtain ⟨hk, _, hs_eq⟩ := hstep t
  rw [mem_feasibleLotFinset_iff, feasibleLotActions_def, Set.mem_ofPred_eq] at hk
  obtain ⟨_, hf, hs⟩ := hk
  exact ⟨hf, hs_eq ▸ hs⟩

/-- Along any valid Algorithm 2 forward trajectory, the action `kSeq t` at stage `t : Fin T`
attains the approximate Bellman value `approxDPValue B T books f0 kappa G t.val (sSeq t.val)`. -/
theorem isValidDPForwardTrajectory_step_eq_approxDPValue {B : BatteryParams} {T : ℕ}
    {books : Fin T → OrderBook} {f0 : Fin T → ℝ} {kappa : ℕ}
    {G : IntervalSubdivision 0 B.sBar} {s0 : ℝ} {kSeq : Fin T → ℤ} {sSeq : ℕ → ℝ}
    (h : IsValidDPForwardTrajectory B T books f0 kappa G s0 kSeq sSeq) (t : Fin T) :
    (books t).clearingReward B ((kSeq t : ℝ) * B.unit) +
        (if t.val + 1 = T then 0
         else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
           (stateTransition B (sSeq t.val) (f0 t + (kSeq t : ℝ) * B.unit))) =
      approxDPValue B T books f0 kappa G t.val (sSeq t.val) := by
  rw [isValidDPForwardTrajectory_iff] at h
  obtain ⟨_, hstep⟩ := h
  obtain ⟨hk, hmax, _⟩ := hstep t
  have hne : (feasibleLotFinset B kappa (sSeq t.val) (f0 t)).Nonempty := ⟨kSeq t, hk⟩
  have hV_eq : ∀ k : ℤ,
      (if t.val + 1 = T then (0 : ℝ)
       else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
         (stateTransition B (sSeq t.val) (f0 t + (k : ℝ) * B.unit))) =
      G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
        (stateTransition B (sSeq t.val) (f0 t + (k : ℝ) * B.unit)) := by
    intro k
    split_ifs with heq
    · have hzero : approxDPValue B T books f0 kappa G (t.val + 1) = fun _ ↦ 0 := by
        funext x
        exact approxDPValue_of_ge B T books f0 kappa G (by omega) x
      rw [hzero, IntervalSubdivision.piecewiseLinear_const]
    · rfl
  have hfin : (⟨t.val, t.isLt⟩ : Fin T) = t := Fin.ext rfl
  rw [hV_eq, approxDPValue_of_lt B T books f0 kappa G t.isLt (sSeq t.val)]
  dsimp only
  simp only [hfin]
  split_ifs
  apply le_antisymm
  · exact Finset.le_sup' (fun k : ℤ ↦
      (books t).clearingReward B ((k : ℝ) * B.unit) +
        G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
          (stateTransition B (sSeq t.val) (f0 t + (k : ℝ) * B.unit))) hk
  · refine Finset.sup'_le hne _ fun k hk' ↦ ?_
    have hle := hmax k hk'
    rw [hV_eq k, hV_eq (kSeq t)] at hle
    exact hle

/-- Existence of a greedy optimal forward trajectory (`alg:DP_RI_algo`, `main.tex:424–429`)
whenever `s0 ∈ [0, s̄]` and every stage `t` admits at least one feasible lot action from every
physical storage state `s ∈ [0, s̄]`. -/
theorem exists_isValidDPForwardTrajectory (B : BatteryParams) (T : ℕ)
    (books : Fin T → OrderBook) (f0 : Fin T → ℝ) (kappa : ℕ)
    (G : IntervalSubdivision 0 B.sBar) {s0 : ℝ} (hs0 : s0 ∈ Set.Icc 0 B.sBar)
    (hne : ∀ (t : Fin T) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      (feasibleLotFinset B kappa s (f0 t)).Nonempty) :
    ∃ (kSeq : Fin T → ℤ) (sSeq : ℕ → ℝ),
      IsValidDPForwardTrajectory B T books f0 kappa G s0 kSeq sSeq := by
  classical
  let stageScore : Fin T → ℝ → ℤ → ℝ := fun t s k ↦
    (books t).clearingReward B ((k : ℝ) * B.unit) +
      (if t.val + 1 = T then 0
       else G.piecewiseLinear (approxDPValue B T books f0 kappa G (t.val + 1))
         (stateTransition B s (f0 t + (k : ℝ) * B.unit)))
  have hex : ∀ (t : Fin T) (s : ℝ) (hs : s ∈ Set.Icc 0 B.sBar),
      ∃ k ∈ feasibleLotFinset B kappa s (f0 t),
        ∀ k' ∈ feasibleLotFinset B kappa s (f0 t), stageScore t s k' ≤ stageScore t s k :=
    fun t s hs ↦ Finset.exists_max_image (feasibleLotFinset B kappa s (f0 t))
      (stageScore t s) (hne t s hs)
  let chooseK : ∀ (t : Fin T) (s : ℝ) (hs : s ∈ Set.Icc 0 B.sBar), ℤ :=
    fun t s hs ↦ Classical.choose (hex t s hs)
  have chooseK_spec :
      ∀ (t : Fin T) (s : ℝ) (hs : s ∈ Set.Icc 0 B.sBar),
        chooseK t s hs ∈ feasibleLotFinset B kappa s (f0 t) ∧
          ∀ k' ∈ feasibleLotFinset B kappa s (f0 t),
            stageScore t s k' ≤ stageScore t s (chooseK t s hs) :=
    fun t s hs ↦ Classical.choose_spec (hex t s hs)
  let sRec : ∀ n : ℕ, n ≤ T → { s : ℝ // s ∈ Set.Icc 0 B.sBar } :=
    Nat.rec (fun _ ↦ ⟨s0, hs0⟩) fun n ih hn ↦
      let prev := ih (Nat.le_of_succ_le hn)
      let k := chooseK ⟨n, hn⟩ prev.1 prev.2
      have hk_mem : k ∈ feasibleLotFinset B kappa prev.1 (f0 ⟨n, hn⟩) :=
        (chooseK_spec ⟨n, hn⟩ prev.1 prev.2).1
      have hs_mem :
          stateTransition B prev.1 (f0 ⟨n, hn⟩ + (k : ℝ) * B.unit) ∈ Set.Icc 0 B.sBar := by
        rw [mem_feasibleLotFinset_iff, feasibleLotActions_def, Set.mem_ofPred_eq] at hk_mem
        exact hk_mem.2.2
      ⟨stateTransition B prev.1 (f0 ⟨n, hn⟩ + (k : ℝ) * B.unit), hs_mem⟩
  let kSeq : Fin T → ℤ := fun t ↦ chooseK t (sRec t.val t.isLt.le).1 (sRec t.val t.isLt.le).2
  let sSeq : ℕ → ℝ := fun n ↦ if hn : n ≤ T then (sRec n hn).1 else 0
  refine ⟨kSeq, sSeq, ?_, ?_⟩
  · simp only [sSeq, Nat.zero_le, ↓reduceDIte]
    rfl
  · rintro ⟨tv, ht⟩
    have hs_t : sSeq tv = (sRec tv ht.le).1 := by
      simp only [sSeq, ht.le, ↓reduceDIte]
    have hs_succ :
        sSeq (tv + 1) =
          stateTransition B (sRec tv ht.le).1 (f0 ⟨tv, ht⟩ + (kSeq ⟨tv, ht⟩ : ℝ) * B.unit) := by
      simp only [sSeq, show tv + 1 ≤ T from ht, ↓reduceDIte]
      rfl
    rw [hs_t, hs_succ]
    have hsp := chooseK_spec ⟨tv, ht⟩ (sRec tv ht.le).1 (sRec tv ht.le).2
    exact ⟨hsp.1, hsp.2, rfl⟩

/-! ### 2. Proposition 1: Finite Reachable State Grid and Exactness (`main.tex:434–450`) -/

/-- Exact finite set of reachable storage states at stage `t : ℕ` starting from initial state
`s0` under baseline positions `f0 : Fin T → ℝ` and lot-step multiplier `kappa : ℕ`
(`main.tex:434–450`). -/
def reachableStateSet (B : BatteryParams) (T : ℕ) (f0 : Fin T → ℝ) (kappa : ℕ) (s0 : ℝ) :
    ℕ → Finset ℝ
  | 0 => {s0}
  | t + 1 =>
    if ht : t < T then
      (reachableStateSet B T f0 kappa s0 t).biUnion fun s ↦
        (feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)).image fun k : ℤ ↦
          stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit)
    else ∅

theorem reachableStateSet_def (B : BatteryParams) (T : ℕ) (f0 : Fin T → ℝ) (kappa : ℕ) (s0 : ℝ)
    (t : ℕ) :
    reachableStateSet B T f0 kappa s0 t =
      match t with
      | 0 => {s0}
      | t' + 1 =>
        if ht : t' < T then
          (reachableStateSet B T f0 kappa s0 t').biUnion fun s ↦
            (feasibleLotFinset B kappa s (f0 ⟨t', ht⟩)).image fun k : ℤ ↦
              stateTransition B s (f0 ⟨t', ht⟩ + (k : ℝ) * B.unit)
        else ∅ := by
  cases t <;> rfl

@[simp, grind =]
theorem reachableStateSet_zero (B : BatteryParams) (T : ℕ) (f0 : Fin T → ℝ) (kappa : ℕ) (s0 : ℝ) :
    reachableStateSet B T f0 kappa s0 0 = {s0} := by rfl

theorem reachableStateSet_succ (B : BatteryParams) (T : ℕ) (f0 : Fin T → ℝ) (kappa : ℕ) (s0 : ℝ)
    (t : ℕ) :
    reachableStateSet B T f0 kappa s0 (t + 1) =
      if ht : t < T then
        (reachableStateSet B T f0 kappa s0 t).biUnion fun s ↦
          (feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)).image fun k : ℤ ↦
            stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit)
      else ∅ := by rfl

theorem stateTransition_mem_reachableStateSet_succ (B : BatteryParams) (T : ℕ) (f0 : Fin T → ℝ)
    (kappa : ℕ) (s0 : ℝ) {t : ℕ} (ht : t < T) {s : ℝ}
    (hs : s ∈ reachableStateSet B T f0 kappa s0 t) {k : ℤ}
    (hk : k ∈ feasibleLotFinset B kappa s (f0 ⟨t, ht⟩)) :
    stateTransition B s (f0 ⟨t, ht⟩ + (k : ℝ) * B.unit) ∈
      reachableStateSet B T f0 kappa s0 (t + 1) := by
  rw [reachableStateSet_succ]
  split_ifs
  rw [Finset.mem_biUnion]
  exact ⟨s, hs, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩

/-- Every reachable storage state at every stage `t : ℕ` lies inside the physical storage
capacity interval `[0, s̄]` whenever `s0 ∈ [0, s̄]`. -/
theorem reachableStateSet_subset_Icc (B : BatteryParams) (T : ℕ) (f0 : Fin T → ℝ) (kappa : ℕ)
    {s0 : ℝ} (hs0 : s0 ∈ Set.Icc 0 B.sBar) (t : ℕ) {s : ℝ}
    (hs : s ∈ reachableStateSet B T f0 kappa s0 t) :
    s ∈ Set.Icc 0 B.sBar := by
  cases t with
  | zero =>
    rw [reachableStateSet_zero, Finset.mem_singleton] at hs
    exact hs ▸ hs0
  | succ t' =>
    rw [reachableStateSet_succ] at hs
    split_ifs at hs with ht
    · rw [Finset.mem_biUnion] at hs
      obtain ⟨sPrev, _, hsImg⟩ := hs
      rw [Finset.mem_image] at hsImg
      obtain ⟨k, hk, rfl⟩ := hsImg
      rw [mem_feasibleLotFinset_iff, feasibleLotActions_def, Set.mem_ofPred_eq] at hk
      exact hk.2.2
    · exact absurd hs (Finset.notMem_empty s)

/-- **Proposition 1 (Exactness without interpolation, `main.tex:434–436`)**: if every reachable
state at stages `1, ..., T` appears as a node of `G : IntervalSubdivision 0 B.sBar`, then
`approxDPValue` agrees identically with `reducedDPValue` on all reachable states at every stage
`t ≤ T`. -/
theorem approxDPValue_eq_reducedDPValue_of_grid_covers (B : BatteryParams) (T : ℕ)
    (books : Fin T → OrderBook) (f0 : Fin T → ℝ) (kappa : ℕ)
    (G : IntervalSubdivision 0 B.sBar) (s0 : ℝ)
    (hgrid : ∀ t : ℕ, ∀ _ht : t < T, ∀ s ∈ reachableStateSet B T f0 kappa s0 (t + 1),
      ∃ j : Fin (G.n + 1), G.pts j = s) :
    ∀ t ≤ T, ∀ s ∈ reachableStateSet B T f0 kappa s0 t,
      approxDPValue B T books f0 kappa G t s = reducedDPValue B T books f0 kappa t s := by
  suffices hrem : ∀ (rem t : ℕ), t ≤ T → T - t = rem →
      ∀ s ∈ reachableStateSet B T f0 kappa s0 t,
        approxDPValue B T books f0 kappa G t s = reducedDPValue B T books f0 kappa t s from
    fun t ht s hs ↦ hrem (T - t) t ht rfl s hs
  intro rem
  induction rem with
  | zero =>
    intro t ht hsub s _
    have hge : T ≤ t := by omega
    rw [approxDPValue_of_ge B T books f0 kappa G hge s,
      reducedDPValue_of_ge B T books f0 kappa hge s]
  | succ rem ih =>
    intro t ht hsub s hs
    have hlt : t < T := by omega
    have ht1 : t + 1 ≤ T := by omega
    have hsub1 : T - (t + 1) = rem := by omega
    rw [approxDPValue_of_lt B T books f0 kappa G hlt s,
      reducedDPValue_of_lt B T books f0 kappa hlt s]
    dsimp only
    split_ifs with hne
    · refine Finset.sup'_congr hne rfl fun k hk ↦ ?_
      set s' := stateTransition B s (f0 ⟨t, hlt⟩ + (k : ℝ) * B.unit)
      have hs' : s' ∈ reachableStateSet B T f0 kappa s0 (t + 1) :=
        stateTransition_mem_reachableStateSet_succ B T f0 kappa s0 hlt hs hk
      obtain ⟨j, hj⟩ := hgrid t hlt s' hs'
      have hinterp :
          G.piecewiseLinear (approxDPValue B T books f0 kappa G (t + 1)) s' =
            approxDPValue B T books f0 kappa G (t + 1) s' := by
        rw [← hj, G.piecewiseLinear_pts]
      rw [hinterp, ih (t + 1) ht1 hsub1 s' hs']
    · rfl

/-- Corollary of Proposition 1 at stage `t = 0`: when `G` covers all reachable storage states,
`approxDPValue B T books f0 kappa G 0 s0 = reducedDPValue B T books f0 kappa 0 s0`. -/
theorem approxDPValue_zero_eq_reducedDPValue_of_grid_covers (B : BatteryParams) (T : ℕ)
    (books : Fin T → OrderBook) (f0 : Fin T → ℝ) (kappa : ℕ)
    (G : IntervalSubdivision 0 B.sBar) (s0 : ℝ)
    (hgrid : ∀ t : ℕ, ∀ _ht : t < T, ∀ s ∈ reachableStateSet B T f0 kappa s0 (t + 1),
      ∃ j : Fin (G.n + 1), G.pts j = s) :
    approxDPValue B T books f0 kappa G 0 s0 = reducedDPValue B T books f0 kappa 0 s0 :=
  approxDPValue_eq_reducedDPValue_of_grid_covers B T books f0 kappa G s0 hgrid 0 (Nat.zero_le T) s0
    (by simp)

private theorem exists_intervalSubdivision_covering_finset (B : BatteryParams) (S : Finset ℝ)
    (hS : ∀ x ∈ S, x ∈ Set.Icc 0 B.sBar) :
    ∃ G : IntervalSubdivision 0 B.sBar, ∀ x ∈ S, ∃ j : Fin (G.n + 1), G.pts j = x := by
  let xs : List ℝ := S.sort (· ≤ ·)
  let L : List ℝ := 0 :: (xs ++ [B.sBar])
  have hlen : L.length = xs.length + 2 := by simp [L]
  have hpw_xs : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hpw_app : (xs ++ [B.sBar]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨hpw_xs, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    have haS : a ∈ S := (Finset.mem_sort (· ≤ ·)).mp ha
    have hbEq : b = B.sBar := List.mem_singleton.mp hb
    subst hbEq
    exact (hS a haS).2
  have hpw_L : L.Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpw_app⟩
    rcases List.mem_append.mp hy with hy_xs | hy_last
    · exact (hS y ((Finset.mem_sort (· ≤ ·)).mp hy_xs)).1
    · rw [List.mem_singleton.mp hy_last]
      exact B.sBar_nonneg
  let n : ℕ := xs.length + 1
  have hn_eq : n + 1 = L.length := by simp [n, hlen]
  let pts : Fin (n + 1) → ℝ := fun i ↦ L.get (i.cast hn_eq)
  have hmono : Monotone pts := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact List.pairwise_iff_get.mp hpw_L (i.cast hn_eq) (j.cast hn_eq) hlt
    · exact le_rfl
  have hzero : pts 0 = 0 := by
    simp [pts, L]
  have hlast : pts (Fin.last n) = B.sBar := by
    have hidx : ((Fin.last n).cast hn_eq).val = xs.length + 1 := rfl
    change L[((Fin.last n).cast hn_eq).val]'((Fin.last n).cast hn_eq).isLt = B.sBar
    simp only [L, List.getElem_cons_succ, hidx]
    rw [List.getElem_append_right (le_refl xs.length)]
    simp
  refine ⟨⟨n, Nat.succ_pos xs.length, pts, hmono, hzero, hlast⟩, fun x hx ↦ ?_⟩
  have hx_xs : x ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hx_L : x ∈ L := List.mem_cons_of_mem 0 (List.mem_append_left [B.sBar] hx_xs)
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hx_L
  refine ⟨k.cast hn_eq.symm, ?_⟩
  simpa [pts] using hk

/-- **Proposition 1 (Existence of an exact finite grid, `main.tex:434–436`)**: for any initial state
`s0 ∈ [0, s̄]`, there exists a finite subdivision `G : IntervalSubdivision 0 B.sBar` containing all
reachable storage states at stages `1, ..., T`, which eliminates interpolation error so that
`approxDPValue` equals `reducedDPValue` identically on all reachable states. -/
theorem exists_exact_grid_approxDPValue_eq_reducedDPValue (B : BatteryParams) (T : ℕ)
    (books : Fin T → OrderBook) (f0 : Fin T → ℝ) (kappa : ℕ) {s0 : ℝ}
    (hs0 : s0 ∈ Set.Icc 0 B.sBar) :
    ∃ G : IntervalSubdivision 0 B.sBar,
      (∀ t : ℕ, t < T → ∀ s ∈ reachableStateSet B T f0 kappa s0 (t + 1),
        ∃ j : Fin (G.n + 1), G.pts j = s) ∧
      (∀ t ≤ T, ∀ s ∈ reachableStateSet B T f0 kappa s0 t,
        approxDPValue B T books f0 kappa G t s = reducedDPValue B T books f0 kappa t s) := by
  let S : Finset ℝ :=
    (Finset.range T).biUnion fun t ↦ reachableStateSet B T f0 kappa s0 (t + 1)
  have hS : ∀ x ∈ S, x ∈ Set.Icc 0 B.sBar := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨t, _, hxt⟩ := hx
    exact reachableStateSet_subset_Icc B T f0 kappa hs0 (t + 1) hxt
  obtain ⟨G, hG⟩ := exists_intervalSubdivision_covering_finset B S hS
  have hgrid : ∀ t : ℕ, t < T → ∀ s ∈ reachableStateSet B T f0 kappa s0 (t + 1),
      ∃ j : Fin (G.n + 1), G.pts j = s := by
    intro t ht s hs
    exact hG s (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, hs⟩)
  exact ⟨G, hgrid, approxDPValue_eq_reducedDPValue_of_grid_covers B T books f0 kappa G s0 hgrid⟩

mutual
/-- Explicit upper bound `max(𝒦_t^+)` on cumulative charging lots at stage `t : ℕ` for `κ = 1` and
`f^0 = 0` (`main.tex:440–447`). -/
def explicitKPlusBound (B : BatteryParams) (s0 : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => Nat.floor (min ((B.sBar - s0) / B.etaPos) B.fBar / B.unit)
  | n + 2 =>
    Nat.floor
      (((B.sBar - s0) + ((explicitKMinusBound B s0 (n + 1) : ℝ) * B.unit) / B.etaNeg) /
        (B.unit * B.etaPos))

/-- Explicit upper bound `max(𝒦_t^-)` on cumulative discharging lots at stage `t : ℕ` for `κ = 1`
and `f^0 = 0` (`main.tex:440–447`). -/
def explicitKMinusBound (B : BatteryParams) (s0 : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => Nat.floor (min (s0 * B.etaNeg) (-B.fUnder) / B.unit)
  | n + 2 =>
    Nat.floor
      (B.etaNeg * (s0 + B.etaPos * B.unit * (explicitKPlusBound B s0 (n + 1) : ℝ)) / B.unit)
end

theorem explicitKPlusBound_def (B : BatteryParams) (s0 : ℝ) (t : ℕ) :
    explicitKPlusBound B s0 t =
      match t with
      | 0 => 0
      | 1 => Nat.floor (min ((B.sBar - s0) / B.etaPos) B.fBar / B.unit)
      | n + 2 =>
        Nat.floor
          (((B.sBar - s0) + ((explicitKMinusBound B s0 (n + 1) : ℝ) * B.unit) / B.etaNeg) /
            (B.unit * B.etaPos)) := by
  cases t with
  | zero => rfl
  | succ t' => cases t' <;> rfl

theorem explicitKMinusBound_def (B : BatteryParams) (s0 : ℝ) (t : ℕ) :
    explicitKMinusBound B s0 t =
      match t with
      | 0 => 0
      | 1 => Nat.floor (min (s0 * B.etaNeg) (-B.fUnder) / B.unit)
      | n + 2 =>
        Nat.floor
          (B.etaNeg * (s0 + B.etaPos * B.unit * (explicitKPlusBound B s0 (n +
            1) : ℝ)) / B.unit) := by
  cases t with
  | zero => rfl
  | succ t' => cases t' <;> rfl

@[simp, grind =]
theorem explicitKPlusBound_zero (B : BatteryParams) (s0 : ℝ) :
    explicitKPlusBound B s0 0 = 0 := by rfl

theorem explicitKPlusBound_one (B : BatteryParams) (s0 : ℝ) :
    explicitKPlusBound B s0 1 =
      Nat.floor (min ((B.sBar - s0) / B.etaPos) B.fBar / B.unit) := by rfl

theorem explicitKPlusBound_succ_succ (B : BatteryParams) (s0 : ℝ) (n : ℕ) :
    explicitKPlusBound B s0 (n + 2) =
      Nat.floor
        (((B.sBar - s0) + ((explicitKMinusBound B s0 (n + 1) : ℝ) * B.unit) / B.etaNeg) /
          (B.unit * B.etaPos)) := by rfl

@[simp, grind =]
theorem explicitKMinusBound_zero (B : BatteryParams) (s0 : ℝ) :
    explicitKMinusBound B s0 0 = 0 := by rfl

theorem explicitKMinusBound_one (B : BatteryParams) (s0 : ℝ) :
    explicitKMinusBound B s0 1 =
      Nat.floor (min (s0 * B.etaNeg) (-B.fUnder) / B.unit) := by rfl

theorem explicitKMinusBound_succ_succ (B : BatteryParams) (s0 : ℝ) (n : ℕ) :
    explicitKMinusBound B s0 (n + 2) =
      Nat.floor
        (B.etaNeg * (s0 + B.etaPos * B.unit * (explicitKPlusBound B s0 (n + 1) : ℝ)) / B.unit) := by
  rfl

private theorem explicitKBounds_step_le (B : BatteryParams) (s0 : ℝ) (t : ℕ) :
    explicitKPlusBound B s0 t ≤ explicitKPlusBound B s0 (t + 1) ∧
      explicitKMinusBound B s0 t ≤ explicitKMinusBound B s0 (t + 1) := by
  induction t with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [explicitKPlusBound_one, explicitKPlusBound_succ_succ]
        refine Nat.floor_mono ?_
        have hmin : min ((B.sBar - s0) / B.etaPos) B.fBar ≤ (B.sBar - s0) / B.etaPos :=
          min_le_left _ _
        have h1 : min ((B.sBar - s0) / B.etaPos) B.fBar / B.unit ≤
            ((B.sBar - s0) / B.etaPos) / B.unit :=
          div_le_div_of_nonneg_right hmin B.unit_pos.le
        have h2 : ((B.sBar - s0) / B.etaPos) / B.unit =
            (B.sBar - s0) / (B.unit * B.etaPos) := by
          rw [div_div, mul_comm]
        have hrem_nonneg : 0 ≤ ((explicitKMinusBound B s0 1 : ℝ) * B.unit) / B.etaNeg := by
          positivity [B.unit_pos.le, B.etaNeg_pos.le]
        have h3 : (B.sBar - s0) / (B.unit * B.etaPos) ≤
            ((B.sBar - s0) + ((explicitKMinusBound B s0 1 : ℝ) * B.unit) / B.etaNeg) /
              (B.unit * B.etaPos) :=
          div_le_div_of_nonneg_right (by linarith)
            (mul_pos B.unit_pos B.etaPos_pos).le
        linarith
      · rw [explicitKMinusBound_one, explicitKMinusBound_succ_succ]
        refine Nat.floor_mono ?_
        have hmin : min (s0 * B.etaNeg) (-B.fUnder) ≤ s0 * B.etaNeg := min_le_left _ _
        have h1 : min (s0 * B.etaNeg) (-B.fUnder) / B.unit ≤ (s0 * B.etaNeg) / B.unit :=
          div_le_div_of_nonneg_right hmin B.unit_pos.le
        have hrem_nonneg : 0 ≤ B.etaPos * B.unit * (explicitKPlusBound B s0 1 : ℝ) := by
          positivity [B.etaPos_pos.le, B.unit_pos.le]
        have h2 : s0 * B.etaNeg ≤
            B.etaNeg * (s0 + B.etaPos * B.unit * (explicitKPlusBound B s0 1 : ℝ)) := by
          nlinarith [B.etaNeg_pos]
        exact h1.trans (div_le_div_of_nonneg_right h2 B.unit_pos.le)
    | succ m =>
      obtain ⟨ihPlus, ihMinus⟩ := ih
      refine ⟨?_, ?_⟩
      · rw [explicitKPlusBound_succ_succ, explicitKPlusBound_succ_succ]
        refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ (mul_pos B.unit_pos B.etaPos_pos).le)
        have hcast : (explicitKMinusBound B s0 (m + 1) : ℝ) ≤
            (explicitKMinusBound B s0 (m + 2) : ℝ) := Nat.cast_le.mpr ihMinus
        have hmul : ((explicitKMinusBound B s0 (m + 1) : ℝ) * B.unit) / B.etaNeg ≤
            ((explicitKMinusBound B s0 (m + 2) : ℝ) * B.unit) / B.etaNeg :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast B.unit_pos.le)
            B.etaNeg_pos.le
        linarith
      · rw [explicitKMinusBound_succ_succ, explicitKMinusBound_succ_succ]
        refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ B.unit_pos.le)
        have hcast : (explicitKPlusBound B s0 (m + 1) : ℝ) ≤
            (explicitKPlusBound B s0 (m + 2) : ℝ) := Nat.cast_le.mpr ihPlus
        have hmul : B.etaPos * B.unit * (explicitKPlusBound B s0 (m + 1) : ℝ) ≤
            B.etaPos * B.unit * (explicitKPlusBound B s0 (m + 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hcast (mul_pos B.etaPos_pos B.unit_pos).le
        exact mul_le_mul_of_nonneg_left (by linarith) B.etaNeg_pos.le

/-- Finite index set `\mathcal{K}_t^+ = \{0, \dots, \max(\mathcal{K}_t^+)\}` of cumulative
charging lots at stage `t : ℕ` (`main.tex:440–446`). -/
def explicitKPlus (B : BatteryParams) (s0 : ℝ) (t : ℕ) : Finset ℕ :=
  Finset.Iic (explicitKPlusBound B s0 t)

theorem explicitKPlus_def (B : BatteryParams) (s0 : ℝ) (t : ℕ) :
    explicitKPlus B s0 t = Finset.Iic (explicitKPlusBound B s0 t) := by rfl

@[simp, grind =]
theorem mem_explicitKPlus_iff {B : BatteryParams} {s0 : ℝ} {t k : ℕ} :
    k ∈ explicitKPlus B s0 t ↔ k ≤ explicitKPlusBound B s0 t := by
  rw [explicitKPlus_def, Finset.mem_Iic]

/-- Finite index set `\mathcal{K}_t^- = \{0, \dots, \max(\mathcal{K}_t^-)\}` of cumulative
discharging lots at stage `t : ℕ` (`main.tex:440–447`). -/
def explicitKMinus (B : BatteryParams) (s0 : ℝ) (t : ℕ) : Finset ℕ :=
  Finset.Iic (explicitKMinusBound B s0 t)

theorem explicitKMinus_def (B : BatteryParams) (s0 : ℝ) (t : ℕ) :
    explicitKMinus B s0 t = Finset.Iic (explicitKMinusBound B s0 t) := by rfl

@[simp, grind =]
theorem mem_explicitKMinus_iff {B : BatteryParams} {s0 : ℝ} {t k : ℕ} :
    k ∈ explicitKMinus B s0 t ↔ k ≤ explicitKMinusBound B s0 t := by
  rw [explicitKMinus_def, Finset.mem_Iic]

/-- Explicit finite superset grid `G_t` of all reachable battery storage states at stage `t : ℕ`
when `\kappa = 1` and `f^0 \equiv 0` (`main.tex:439–443`). -/
def explicitReachableGrid (B : BatteryParams) (s0 : ℝ) (t : ℕ) : Finset ℝ :=
  if t = 0 then {s0}
  else
    ((explicitKPlus B s0 t ×ˢ explicitKMinus B s0 t).image (fun p ↦
      s0 + B.unit * (p.1 : ℝ) * B.etaPos - B.unit * (p.2 : ℝ) / B.etaNeg)).filter
        (fun s ↦ 0 ≤ s ∧ s ≤ B.sBar)

theorem explicitReachableGrid_def (B : BatteryParams) (s0 : ℝ) (t : ℕ) :
    explicitReachableGrid B s0 t =
      if t = 0 then {s0}
      else
        ((explicitKPlus B s0 t ×ˢ explicitKMinus B s0 t).image (fun p ↦
          s0 + B.unit * (p.1 : ℝ) * B.etaPos - B.unit * (p.2 : ℝ) / B.etaNeg)).filter
            (fun s ↦ 0 ≤ s ∧ s ≤ B.sBar) := by rfl

@[simp, grind =]
theorem explicitReachableGrid_zero (B : BatteryParams) (s0 : ℝ) :
    explicitReachableGrid B s0 0 = {s0} := by rfl

theorem explicitReachableGrid_of_ne_zero (B : BatteryParams) (s0 : ℝ) {t : ℕ} (ht : t ≠ 0) :
    explicitReachableGrid B s0 t =
      ((explicitKPlus B s0 t ×ˢ explicitKMinus B s0 t).image (fun p ↦
        s0 + B.unit * (p.1 : ℝ) * B.etaPos - B.unit * (p.2 : ℝ) / B.etaNeg)).filter
          (fun s ↦ 0 ≤ s ∧ s ≤ B.sBar) := by
  rw [explicitReachableGrid_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

private theorem mem_explicitReachableGrid_of_ne_zero {B : BatteryParams} {s0 : ℝ} {t : ℕ}
    (ht : t ≠ 0) {kPlus kMinus : ℕ} (hkPlus : kPlus ≤ explicitKPlusBound B s0 t)
    (hkMinus : kMinus ≤ explicitKMinusBound B s0 t) {s : ℝ}
    (hs_eq : s = s0 + B.unit * (kPlus : ℝ) * B.etaPos - B.unit * (kMinus : ℝ) / B.etaNeg)
    (hs_mem : s ∈ Set.Icc 0 B.sBar) :
    s ∈ explicitReachableGrid B s0 t := by
  rw [explicitReachableGrid_of_ne_zero B s0 ht, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨(kPlus, kMinus), ?_, hs_eq.symm⟩, hs_mem.1, hs_mem.2⟩
  rw [Finset.mem_product, mem_explicitKPlus_iff, mem_explicitKMinus_iff]
  exact ⟨hkPlus, hkMinus⟩

/-- **Proposition 1 (Explicit reachable grid inclusion, `main.tex:438–449`)**: when `s0 ∈ [0, s̄]`,
`\kappa = 1`, and `f^0 \equiv 0`, every reachable state at any stage `t ≤ T` belongs to the
explicit finite grid `explicitReachableGrid B s0 t`. -/
theorem reachableStateSet_zero_subset_explicitReachableGrid (B : BatteryParams) (T : ℕ)
    {s0 : ℝ} (hs0 : s0 ∈ Set.Icc 0 B.sBar) :
    ∀ t ≤ T, reachableStateSet B T (fun _ ↦ 0) 1 s0 t ⊆ explicitReachableGrid B s0 t := by
  intro t ht s hs
  induction t generalizing s with
  | zero =>
    rw [reachableStateSet_zero] at hs
    rw [explicitReachableGrid_zero]
    exact hs
  | succ t' ih =>
    have htlt : t' < T := Nat.lt_of_succ_le ht
    rw [reachableStateSet_succ] at hs
    split_ifs at hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨sPrev, hsPrev, hsImg⟩ := hs
    rw [Finset.mem_image] at hsImg
    obtain ⟨k, hk, rfl⟩ := hsImg
    have hk_act : k ∈ feasibleLotActions B 1 sPrev 0 :=
      (mem_feasibleLotFinset_iff B 1 sPrev 0 k).mp hk
    rw [feasibleLotActions_def, Set.mem_ofPred_eq] at hk_act
    obtain ⟨_, hf_mem, hsNext_mem⟩ := hk_act
    simp only [zero_add, Set.mem_Icc] at hf_mem
    cases t' with
    | zero =>
      rw [reachableStateSet_zero, Finset.mem_singleton] at hsPrev
      rcases le_or_gt 0 k with hk_nonneg | hk_neg
      · set kPlus : ℕ := k.toNat
        have hkPlus_cast : (kPlus : ℝ) = (k : ℝ) := by
          have h1 : (kPlus : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
          exact_mod_cast h1
        have hs_eq :
            stateTransition B sPrev (0 + (k : ℝ) * B.unit) =
              s0 + B.unit * (kPlus : ℝ) * B.etaPos - B.unit * ((0 : ℕ) : ℝ) / B.etaNeg := by
          rw [hsPrev, zero_add, ← hkPlus_cast]
          rcases Nat.eq_zero_or_pos kPlus with hk0 | hkpos
          · simp [hk0]
          · have hpos : 0 < (kPlus : ℝ) * B.unit :=
              mul_pos (Nat.cast_pos.mpr hkpos) B.unit_pos
            rw [stateTransition_pos B s0 hpos]
            simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
            ring
        have hkPlus_le : kPlus ≤ explicitKPlusBound B s0 1 := by
          rw [explicitKPlusBound_one,
            Nat.le_floor_iff (by positivity [sub_nonneg.mpr hs0.2, B.etaPos_pos.le,
              B.fBar_nonneg, B.unit_pos.le])]
          have hs_ub : s0 + B.unit * (kPlus : ℝ) * B.etaPos ≤ B.sBar := by
            have h2 := hsNext_mem.2
            rw [hs_eq] at h2
            simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero] at h2
            linarith
          have h1 : (kPlus : ℝ) * B.unit ≤ (B.sBar - s0) / B.etaPos := by
            rw [le_div_iff₀ B.etaPos_pos]
            linarith
          have h2 : (kPlus : ℝ) * B.unit ≤ B.fBar := by
            rw [hkPlus_cast]
            exact hf_mem.2
          rw [le_div_iff₀ B.unit_pos]
          exact le_min h1 h2
        exact mem_explicitReachableGrid_of_ne_zero (Nat.succ_ne_zero 0)
          hkPlus_le (Nat.zero_le _) hs_eq hsNext_mem
      · set kMinus : ℕ := (-k).toNat
        have hkMinus_cast : (kMinus : ℝ) = -(k : ℝ) := by
          have h1 : (kMinus : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          have h2 : ((kMinus : ℤ) : ℝ) = (-k : ℝ) := by exact_mod_cast h1
          simpa using h2
        have hk_real_neg : (k : ℝ) * B.unit < 0 :=
          mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hk_neg) B.unit_pos
        have hs_eq :
            stateTransition B sPrev (0 + (k : ℝ) * B.unit) =
              s0 + B.unit * ((0 : ℕ) : ℝ) * B.etaPos - B.unit * (kMinus : ℝ) / B.etaNeg := by
          rw [hsPrev, zero_add, stateTransition_nonpos B s0 hk_real_neg.le, hkMinus_cast]
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          ring
        have hkMinus_le : kMinus ≤ explicitKMinusBound B s0 1 := by
          have hfUnder_nonneg : 0 ≤ -B.fUnder := neg_nonneg.mpr B.fUnder_nonpos
          rw [explicitKMinusBound_one,
            Nat.le_floor_iff (by positivity [hs0.1, B.etaNeg_pos.le, hfUnder_nonneg,
              B.unit_pos.le])]
          have hs_lb : 0 ≤ s0 - B.unit * (kMinus : ℝ) / B.etaNeg := by
            have h1 := hsNext_mem.1
            rw [hs_eq] at h1
            simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h1
            linarith
          have h1 : (kMinus : ℝ) * B.unit ≤ s0 * B.etaNeg := by
            have hd : B.unit * (kMinus : ℝ) / B.etaNeg ≤ s0 := by linarith
            rw [div_le_iff₀ B.etaNeg_pos] at hd
            linarith
          have h2 : (kMinus : ℝ) * B.unit ≤ -B.fUnder := by
            have hf1 : B.fUnder ≤ -(kMinus : ℝ) * B.unit := by
              have : (k : ℝ) = -(kMinus : ℝ) := by linarith
              rw [this] at hf_mem
              exact hf_mem.1
            linarith
          rw [le_div_iff₀ B.unit_pos]
          exact le_min h1 h2
        exact mem_explicitReachableGrid_of_ne_zero (Nat.succ_ne_zero 0)
          (Nat.zero_le _) hkMinus_le hs_eq hsNext_mem
    | succ m =>
      have hsPrev_grid := ih (Nat.le_of_succ_le ht) hsPrev
      rw [explicitReachableGrid_of_ne_zero B s0 (Nat.succ_ne_zero m), Finset.mem_filter,
        Finset.mem_image] at hsPrev_grid
      obtain ⟨⟨⟨kPlus, kMinus⟩, hp_mem, hsPrev_eq⟩, _⟩ := hsPrev_grid
      rw [Finset.mem_product, mem_explicitKPlus_iff, mem_explicitKMinus_iff] at hp_mem
      obtain ⟨hkPlus_prev, hkMinus_prev⟩ := hp_mem
      dsimp only at hsPrev_eq hkPlus_prev hkMinus_prev
      obtain ⟨hstepPlus, hstepMinus⟩ := explicitKBounds_step_le B s0 (m + 1)
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · set d : ℕ := (-k).toNat
        have hd_cast : (d : ℝ) = -(k : ℝ) := by
          have h1 : (d : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          have h2 : ((d : ℤ) : ℝ) = (-k : ℝ) := by exact_mod_cast h1
          simpa using h2
        have hk_real_neg : (k : ℝ) * B.unit < 0 :=
          mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hk_neg) B.unit_pos
        have hs_eq :
            stateTransition B sPrev (0 + (k : ℝ) * B.unit) =
              s0 + B.unit * (kPlus : ℝ) * B.etaPos -
                B.unit * ((kMinus + d : ℕ) : ℝ) / B.etaNeg := by
          rw [zero_add, stateTransition_nonpos B sPrev hk_real_neg.le, ← hsPrev_eq, Nat.cast_add,
            hd_cast]
          ring
        have hkMinus_le : kMinus + d ≤ explicitKMinusBound B s0 (m + 2) := by
          rw [explicitKMinusBound_succ_succ,
            Nat.le_floor_iff (by positivity [B.etaNeg_pos.le, hs0.1, B.etaPos_pos.le,
              B.unit_pos.le])]
          have hs_lb : 0 ≤ s0 + B.unit * (kPlus : ℝ) * B.etaPos -
              B.unit * ((kMinus + d : ℕ) : ℝ) / B.etaNeg := by
            have h1 := hsNext_mem.1
            rw [hs_eq] at h1
            linarith
          have hdiv : B.unit * ((kMinus + d : ℕ) : ℝ) / B.etaNeg ≤
              s0 + B.unit * (kPlus : ℝ) * B.etaPos := by linarith
          rw [div_le_iff₀ B.etaNeg_pos] at hdiv
          have hkPlus_cast : (kPlus : ℝ) ≤ (explicitKPlusBound B s0 (m + 1) : ℝ) :=
            Nat.cast_le.mpr hkPlus_prev
          have hbound : B.unit * ((kMinus + d : ℕ) : ℝ) ≤
              B.etaNeg * (s0 + B.etaPos * B.unit * (explicitKPlusBound B s0 (m + 1) : ℝ)) := by
            have h1 : B.unit * (kPlus : ℝ) * B.etaPos ≤
                B.etaPos * B.unit * (explicitKPlusBound B s0 (m + 1) : ℝ) := by
              have hmul : (kPlus : ℝ) * (B.unit * B.etaPos) ≤
                  (explicitKPlusBound B s0 (m + 1) : ℝ) * (B.unit * B.etaPos) :=
                mul_le_mul_of_nonneg_right hkPlus_cast (mul_pos B.unit_pos B.etaPos_pos).le
              linarith
            nlinarith [B.etaNeg_pos]
          rw [le_div_iff₀ B.unit_pos]
          linarith
        exact mem_explicitReachableGrid_of_ne_zero (Nat.succ_ne_zero (m + 1))
          (hkPlus_prev.trans hstepPlus) hkMinus_le hs_eq hsNext_mem
      · have hs_eq :
            stateTransition B sPrev (0 + ((0 : ℤ) : ℝ) * B.unit) =
              s0 + B.unit * (kPlus : ℝ) * B.etaPos - B.unit * (kMinus : ℝ) / B.etaNeg := by
          simp [hsPrev_eq]
        exact mem_explicitReachableGrid_of_ne_zero (Nat.succ_ne_zero (m + 1))
          (hkPlus_prev.trans hstepPlus) (hkMinus_prev.trans hstepMinus) hs_eq hsNext_mem
      · set d : ℕ := k.toNat
        have hd_cast : (d : ℝ) = (k : ℝ) := by
          have h1 : (d : ℤ) = k := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h1
        have hk_real_pos : 0 < (k : ℝ) * B.unit :=
          mul_pos (Int.cast_pos.mpr hk_pos) B.unit_pos
        have hs_eq :
            stateTransition B sPrev (0 + (k : ℝ) * B.unit) =
              s0 + B.unit * ((kPlus + d : ℕ) : ℝ) * B.etaPos -
                B.unit * (kMinus : ℝ) / B.etaNeg := by
          rw [zero_add, stateTransition_pos B sPrev hk_real_pos, ← hsPrev_eq, Nat.cast_add, hd_cast]
          ring
        have hkPlus_le : kPlus + d ≤ explicitKPlusBound B s0 (m + 2) := by
          rw [explicitKPlusBound_succ_succ,
            Nat.le_floor_iff (by positivity [sub_nonneg.mpr hs0.2, B.unit_pos.le,
              B.etaNeg_pos.le, B.etaPos_pos.le])]
          have hs_ub : s0 + B.unit * ((kPlus + d : ℕ) : ℝ) * B.etaPos -
              B.unit * (kMinus : ℝ) / B.etaNeg ≤ B.sBar := by
            have h2 := hsNext_mem.2
            rw [hs_eq] at h2
            linarith
          have hkMinus_cast : (kMinus : ℝ) ≤ (explicitKMinusBound B s0 (m + 1) : ℝ) :=
            Nat.cast_le.mpr hkMinus_prev
          have hminus_le : B.unit * (kMinus : ℝ) / B.etaNeg ≤
              ((explicitKMinusBound B s0 (m + 1) : ℝ) * B.unit) / B.etaNeg :=
            div_le_div_of_nonneg_right
              (by nlinarith [B.unit_pos]) B.etaNeg_pos.le
          have hbound : ((kPlus + d : ℕ) : ℝ) * (B.unit * B.etaPos) ≤
              (B.sBar - s0) + ((explicitKMinusBound B s0 (m + 1) : ℝ) * B.unit) / B.etaNeg := by
            linarith
          rw [le_div_iff₀ (mul_pos B.unit_pos B.etaPos_pos)]
          exact hbound
        exact mem_explicitReachableGrid_of_ne_zero (Nat.succ_ne_zero (m + 1))
          hkPlus_le (hkMinus_prev.trans hstepMinus) hs_eq hsNext_mem

/-! ### 3. Parametric Spread-Penalty Rolling Intrinsic (`main.tex:648`, Section 4.4) -/

/-- Spread-penalized clearing reward `\hat{\pi}_t(f_t^0 - f_t) = \pi_t(f_t^0 - f_t) -
(\phi \cdot \delta) |f_t - f_t^0|` penalizing trades in wide-spread order books
(`main.tex:648`, Section 4.4). -/
def penalizedClearingReward (B : BatteryParams) (book : OrderBook) (ha : book.asks ≠ [])
    (hb : book.bids ≠ []) (phi deltaF : ℝ) : ℝ :=
  book.clearingReward B deltaF - (phi * book.bidAskSpread ha hb) * |deltaF|

theorem penalizedClearingReward_def (B : BatteryParams) (book : OrderBook) (ha : book.asks ≠ [])
    (hb : book.bids ≠ []) (phi deltaF : ℝ) :
    penalizedClearingReward B book ha hb phi deltaF =
      book.clearingReward B deltaF - (phi * book.bidAskSpread ha hb) * |deltaF| := by rfl

/-- Setting the spread-penalty weight `φ = 0` recovers the unpenalized clearing reward. -/
@[simp, grind =]
theorem penalizedClearingReward_zero_phi (B : BatteryParams) (book : OrderBook)
    (ha : book.asks ≠ []) (hb : book.bids ≠ []) (deltaF : ℝ) :
    penalizedClearingReward B book ha hb 0 deltaF = book.clearingReward B deltaF := by
  rw [penalizedClearingReward_def]
  simp

/-- A zero position change `deltaF = 0` incurs zero spread-penalized clearing reward. -/
@[simp, grind =]
theorem penalizedClearingReward_zero_deltaF (B : BatteryParams) (book : OrderBook)
    (ha : book.asks ≠ []) (hb : book.bids ≠ []) (phi : ℝ) :
    penalizedClearingReward B book ha hb phi 0 = 0 := by
  rw [penalizedClearingReward_def]
  simp

/-- On any uncrossed order book with nonnegative penalty weight `φ ≥ 0`, the spread-penalized
reward never exceeds the unpenalized clearing reward. -/
theorem penalizedClearingReward_le_of_nonneg (B : BatteryParams) (book : OrderBook)
    (hu : book.IsUncrossed) (ha : book.asks ≠ []) (hb : book.bids ≠ [])
    {phi : ℝ} (hphi : 0 ≤ phi) (deltaF : ℝ) :
    penalizedClearingReward B book ha hb phi deltaF ≤ book.clearingReward B deltaF := by
  rw [penalizedClearingReward_def]
  have hspread : 0 < book.bidAskSpread ha hb := book.bidAskSpread_pos hu ha hb
  have hpen : 0 ≤ (phi * book.bidAskSpread ha hb) * |deltaF| :=
    mul_nonneg (mul_nonneg hphi hspread.le) (abs_nonneg deltaF)
  linarith

/-- For `φ > 0` and any nonzero trade `deltaF ≠ 0`, a strictly wider bid-ask spread incurs a
strictly larger spread penalty relative to the unpenalized clearing reward (`main.tex:648`). -/
theorem penalizedClearingReward_anti_spread (B : BatteryParams)
    (book₁ book₂ : OrderBook) (ha₁ : book₁.asks ≠ []) (hb₁ : book₁.bids ≠ [])
    (ha₂ : book₂.asks ≠ []) (hb₂ : book₂.bids ≠ []) {phi deltaF : ℝ}
    (hphi : 0 < phi) (hdelta : deltaF ≠ 0)
    (hspread : book₁.bidAskSpread ha₁ hb₁ < book₂.bidAskSpread ha₂ hb₂) :
    penalizedClearingReward B book₂ ha₂ hb₂ phi deltaF - book₂.clearingReward B deltaF <
      penalizedClearingReward B book₁ ha₁ hb₁ phi deltaF - book₁.clearingReward B deltaF := by
  rw [penalizedClearingReward_def, penalizedClearingReward_def]
  have habs : 0 < |deltaF| := abs_pos.mpr hdelta
  have hmul : (phi * book₁.bidAskSpread ha₁ hb₁) * |deltaF| <
      (phi * book₂.bidAskSpread ha₂ hb₂) * |deltaF| :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hspread hphi) habs
  linarith

/-- On any uncrossed order book and nonzero trade `deltaF ≠ 0`, increasing the spread-penalty
weight `φ₁ < φ₂` strictly decreases the penalized clearing reward. -/
theorem penalizedClearingReward_anti_phi (B : BatteryParams) (book : OrderBook)
    (hu : book.IsUncrossed) (ha : book.asks ≠ []) (hb : book.bids ≠ [])
    {phi₁ phi₂ deltaF : ℝ} (hphi : phi₁ < phi₂) (hdelta : deltaF ≠ 0) :
    penalizedClearingReward B book ha hb phi₂ deltaF <
      penalizedClearingReward B book ha hb phi₁ deltaF := by
  rw [penalizedClearingReward_def, penalizedClearingReward_def]
  have hspread : 0 < book.bidAskSpread ha hb := book.bidAskSpread_pos hu ha hb
  have habs : 0 < |deltaF| := abs_pos.mpr hdelta
  have hmul : (phi₁ * book.bidAskSpread ha hb) * |deltaF| <
      (phi₂ * book.bidAskSpread ha hb) * |deltaF| :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hphi hspread) habs
  linarith

/-! ### 4. Full-Pipeline Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness on a non-degenerate `T = 2` horizon with the
benchmark battery `stdBatteryParams`, Figure 1 order book `figOneOrderBook`, interior initial
state `s0 = 5`, zero baseline schedule `f0 ≡ 0`, and step multiplier `κ = 1`. Jointly inhabits all
order-book, MILP/RI, Bellman DP, exact reachable grid, forward-pass, and spread-penalty
hypotheses across `OrderBook`, `IntrinsicDP`, `BellmanDP`, and `ExactGrid`. -/
theorem stdBatteryParams_figOne_full_pipeline_witness :
    let B := stdBatteryParams
    let books : Fin 2 → OrderBook := fun _ ↦ figOneOrderBook
    let f0 : Fin 2 → ℝ := fun _ ↦ 0
    let s0 : ℝ := 5
    ∃ (ha : figOneOrderBook.asks ≠ []) (hb : figOneOrderBook.bids ≠ [])
      (G : IntervalSubdivision 0 B.sBar)
      (st' : RollingIntrinsicState 2) (kSeq : Fin 2 → ℤ) (sSeq : ℕ → ℝ),
      s0 ∈ Set.Icc 0 B.sBar ∧
      0 < figOneOrderBook.bidAskSpread ha hb ∧
      (∀ t : Fin 2, (books t).IsWeaklyUncrossed) ∧
      (∀ t : Fin 2, (books t).IsAskSorted) ∧
      (∀ t : Fin 2, (books t).IsBidSorted) ∧
      (∀ t : Fin 2, (books t).IsUnitGranular B) ∧
      (∀ (t : Fin 2) (f : ℝ), f ∈ Set.Icc B.fUnder B.fBar →
        -(books t).totalBidQty ≤ f - f0 t ∧ f - f0 t ≤ (books t).totalAskQty) ∧
      (∀ (t : Fin 2) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
        ∃ (qAsk : Fin (books t).asks.length → ℝ) (qBid : Fin (books t).bids.length → ℝ)
          (kAsk : Fin (books t).asks.length → ℕ) (kBid : Fin (books t).bids.length → ℕ)
          (f i w s' : ℝ) (alpha : Bool),
          IsStageLongFeasible B (books t) s (f0 t) qAsk qBid kAsk kBid f i w s' alpha) ∧
      (∀ (t : Fin 2) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
        (feasibleLotFinset B 1 s (f0 t)).Nonempty) ∧
      IsValidRIStep B 2 s0 books ⟨f0, 0⟩ st' ∧
      (∀ t : ℕ, t < 2 → ∀ s ∈ reachableStateSet B 2 f0 1 s0 (t + 1),
        ∃ j : Fin (G.n + 1), G.pts j = s) ∧
      (∀ t ≤ 2, ∀ s ∈ reachableStateSet B 2 f0 1 s0 t,
        approxDPValue B 2 books f0 1 G t s = reducedDPValue B 2 books f0 1 t s) ∧
      IsValidDPForwardTrajectory B 2 books f0 1 G s0 kSeq sSeq := by
  intro B books f0 s0
  have ha : figOneOrderBook.asks ≠ [] := by rw [figOneOrderBook_asks]; simp
  have hb : figOneOrderBook.bids ≠ [] := by rw [figOneOrderBook_bids]; simp
  have hs0 : s0 ∈ Set.Icc 0 B.sBar := by
    simp only [s0, B, stdBatteryParams_sBar, Set.mem_Icc]
    norm_num
  have hf0 : ∀ t : Fin 2, f0 t ∈ Set.Icc B.fUnder B.fBar := by
    intro _
    simp only [f0, B, stdBatteryParams_fUnder, stdBatteryParams_fBar, Set.mem_Icc]
    norm_num
  have hbase : ∀ t : Fin 2, baselineStorage B 2 s0 f0 (t.val + 1) ∈ Set.Icc 0 B.sBar := by
    intro t
    have hconst : ∀ n : ℕ, baselineStorage B 2 s0 f0 n = s0 := by
      intro n
      induction n with
      | zero => exact baselineStorage_zero B 2 s0 f0
      | succ n ih =>
        rw [baselineStorage_succ]
        split_ifs
        · rw [ih]
          simp [f0]
        · exact ih
    rw [hconst]
    exact hs0
  obtain ⟨G, hG_cov, hG_eq⟩ :=
    exists_exact_grid_approxDPValue_eq_reducedDPValue B 2 books f0 1 hs0
  obtain ⟨st', hRI⟩ := exists_isValidRIStep B 2 s0 books ⟨f0, 0⟩ hs0 hf0 hbase
  have hne : ∀ (t : Fin 2) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      (feasibleLotFinset B 1 s (f0 t)).Nonempty := by
    intro t s hs
    refine feasibleLotFinset_nonempty 1 (hf0 t) ?_
    simpa [f0, stateTransition_zero] using hs
  obtain ⟨kSeq, sSeq, hfwd⟩ :=
    exists_isValidDPForwardTrajectory B 2 books f0 1 G hs0 hne
  have hstage_ne : ∀ (t : Fin 2) (s : ℝ), s ∈ Set.Icc 0 B.sBar →
      ∃ (qAsk : Fin (books t).asks.length → ℝ) (qBid : Fin (books t).bids.length → ℝ)
        (kAsk : Fin (books t).asks.length → ℕ) (kBid : Fin (books t).bids.length → ℕ)
        (f i w s' : ℝ) (alpha : Bool),
        IsStageLongFeasible B (books t) s (f0 t) qAsk qBid kAsk kBid f i w s' alpha := by
    intro t s hs
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, 0, 0, 0, s, true, ?_⟩
    rw [isStageLongFeasible_iff]
    refine ⟨fun j ↦ ⟨le_rfl, (((books t).asks.get j).qty_pos).le, by simp⟩,
      fun j ↦ ⟨le_rfl, (((books t).bids.get j).qty_pos).le, by simp⟩,
      by simp [f0], ?_, ?_, by simp, hs⟩
    · simp only [B, stdBatteryParams_fUnder, stdBatteryParams_fBar, Set.mem_Icc]
      norm_num
    · rw [binarySplitFeasible_iff]
      refine ⟨?_, by ring, le_rfl, ?_, le_rfl, by norm_num⟩
      · simp only [B, stdBatteryParams_fUnder, stdBatteryParams_fBar, Set.mem_Icc]
        norm_num
      · simp only [B, stdBatteryParams_fBar]
        norm_num
  have hdepth : ∀ (t : Fin 2) (f : ℝ), f ∈ Set.Icc B.fUnder B.fBar →
      -(books t).totalBidQty ≤ f - f0 t ∧ f - f0 t ≤ (books t).totalAskQty := by
    intro _ f hf
    simp only [Set.mem_Icc, B, stdBatteryParams_fUnder, stdBatteryParams_fBar] at hf
    simp only [books, f0, figOneOrderBook_totalBidQty, figOneOrderBook_totalAskQty]
    constructor <;> linarith
  refine ⟨ha, hb, G, st', kSeq, sSeq, hs0, ?_, ?_, ?_, ?_, ?_, hdepth, hstage_ne, hne, hRI,
    hG_cov, hG_eq, hfwd⟩
  · rw [figOneOrderBook_bidAskSpread]; norm_num
  · intro _
    rw [OrderBook.isWeaklyUncrossed_iff]
    intro a ha' b hb'
    exact (OrderBook.isUncrossed_iff.mp figOneOrderBook_isUncrossed a ha' b hb').le
  · intro _; exact figOneOrderBook_isAskSorted
  · intro _; exact figOneOrderBook_isBidSorted
  · intro _; exact figOneOrderBook_isUnitGranular

end Papers.arxiv_2504_06932
