module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.PhaseBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminating Runs, Scaling Invariance, and Phase-Iteration Counterexample (Section 5)

Defines complete terminating runs `AlgRun` of Algorithm 1, proves uniform positive scaling
invariance (`ArcticAuction.scale`, `AlgRun.scale`), and establishes the two discrepancy
witnesses for Section 5 of Vazirani (arXiv:2511.21637):

* `thm_time_rational_scaling_invariance`: uniform scaling `(m, u) ↦ (c * m, c * u)` preserves
  Algorithm 1 trajectories and phase counts 1:1 while allowing `∑ m_i ≤ 1` and `u_{ij} ≤ 1`,
  demonstrating that rational-input running times must depend on the rational bit-size `L`.
* `phase_iters_exceed_n_counterexample`: concrete non-degenerate `2`-buyer, `3`-good integer
  Arctic Auction where every `PhaseStep` from `initState` executes `iters = 3 > 2 = |B|`
  iterations (refuting the literal `iters ≤ n` claim of `main.tex:988, 1261` when `m > n`).

## Main results

* `Papers.«arxiv-2511.21637».AlgRun`
* `Papers.«arxiv-2511.21637».AlgRun.scale`
* `Papers.«arxiv-2511.21637».thm_time_rational_scaling_invariance`
* `Papers.«arxiv-2511.21637».phase_iters_exceed_n_counterexample`
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Cslib.WeightedCut Finset

/-! ### Complete Terminating Runs and Scaling Invariance -/

section AlgRunAndScaling

variable {B G : Type*}

/-- A complete terminating execution of Algorithm 1 starting from `initState hnd hB hG` and
halting after `K` phases at zero potential (`Φ = 0`, which yields an Arctic Auction equilibrium
by Theorem 3 `alg_termination_correctness`). -/
structure AlgRun [Fintype B] [Fintype G] [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) (hB : Nonempty B) (hG : Nonempty G) (K : ℕ) where
  /-- Sequence of states `st₀, st₁, ..., st_K`. -/
  sts : Fin (K + 1) → AlgState M
  /-- Sequence of balanced flows `f₀, f₁, ..., f_K`. -/
  fs : Fin (K + 1) → G → B → ℝ
  /-- Classification of each phase `t : Fin K`. -/
  kinds : Fin K → PhaseType
  /-- Initial state is `initState hnd hB hG`. -/
  start_eq : sts 0 = initState hnd hB hG
  /-- Initial flow is balanced. -/
  start_bal : IsBalancedFlow (sts 0).p (sts 0).capB (sts 0).edge (fs 0)
  /-- Each transition `t → t + 1` is a valid Algorithm 1 `PhaseStep`. -/
  steps : ∀ t : Fin K, PhaseStep (sts t.castSucc) (sts t.succ) (fs t.castSucc) (fs t.succ)
    (kinds t)
  /-- Final flow is balanced. -/
  end_bal : IsBalancedFlow (sts ⟨K, Nat.lt_succ_self K⟩).p (sts ⟨K, Nat.lt_succ_self K⟩).capB
    (sts ⟨K, Nat.lt_succ_self K⟩).edge (fs ⟨K, Nat.lt_succ_self K⟩)
  /-- Algorithm 1 terminates at zero potential (`Φ = 0`). -/
  end_pot_zero : potential (sts ⟨K, Nat.lt_succ_self K⟩).capB (fs ⟨K, Nat.lt_succ_self K⟩) = 0

/-- Total number of price-raising iterations across all `K` phases of an `AlgRun`. -/
def AlgRun.totalIters [Fintype B] [Fintype G] [DecidableEq B] [DecidableEq G]
    {M : ArcticAuction B G} {hnd : M.IsNonDegenerate} {hB : Nonempty B} {hG : Nonempty G}
    {K : ℕ} (run : AlgRun hnd hB hG K) : ℕ :=
  ∑ t : Fin K, (run.steps t).iters

/-- Every terminating run uses at most `K * m` iterations (and hence at most `n * m * K` max-flow
computations). -/
theorem AlgRun.totalIters_le [Fintype B] [Fintype G] [DecidableEq B] [DecidableEq G]
    {M : ArcticAuction B G} {hnd : M.IsNonDegenerate} {hB : Nonempty B} {hG : Nonempty G}
    {K : ℕ} (run : AlgRun hnd hB hG K) :
    run.totalIters ≤ K * Fintype.card G := by
  dsimp only [AlgRun.totalIters]
  calc ∑ t : Fin K, (run.steps t).iters
      ≤ ∑ _t : Fin K, Fintype.card G := Finset.sum_le_sum fun t _ => (run.steps t).iters_le_goods
    _ = K * Fintype.card G := by simp

/-- The terminal state and flow of an `AlgRun` define an Arctic Auction equilibrium (Theorem 3). -/
theorem AlgRun.end_isEquilibrium [Fintype B] [Fintype G] [DecidableEq B] [DecidableEq G]
    {M : ArcticAuction B G} {hnd : M.IsNonDegenerate} {hB : Nonempty B} {hG : Nonempty G}
    {K : ℕ} (run : AlgRun hnd hB hG K) :
    let st := run.sts ⟨K, Nat.lt_succ_self K⟩
    let f := run.fs ⟨K, Nat.lt_succ_self K⟩
    M.IsEquilibrium (fun i j => f j i / st.p j) st.r st.p := by
  intro st f
  have hsat : ∀ j : G, goodFlow f j = st.p j := fun j =>
    run.end_bal.isMaxFlow.goodFlow_eq st.price_nonneg st.capB_nonneg
      (st.capB_eq_leftover.symm ▸ st.invariant) j
  exact (alg_termination_correctness hnd st run.end_bal.1 hsat run.end_pot_zero).1

/-- Uniform positive scaling `(m_i, u_{ij}) ↦ (c * m_i, c * u_{ij})` of an Arctic Auction. -/
def ArcticAuction.scale (M : ArcticAuction B G) (c : ℝ) (hc : 0 < c) : ArcticAuction B G where
  budget i := c * M.budget i
  budget_nonneg i := mul_nonneg hc.le (M.budget_nonneg i)
  utility i j := c * M.utility i j
  utility_nonneg i j := mul_nonneg hc.le (M.utility_nonneg i j)

theorem ArcticAuction.scale_budget (M : ArcticAuction B G) (c : ℝ) (hc : 0 < c) (i : B) :
    (M.scale c hc).budget i = c * M.budget i := by rfl

theorem ArcticAuction.scale_utility (M : ArcticAuction B G) (c : ℝ) (hc : 0 < c) (i : B) (j : G) :
    (M.scale c hc).utility i j = c * M.utility i j := by rfl

theorem ArcticAuction.IsNonDegenerate.scale {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    {c : ℝ} (hc : 0 < c) : (M.scale c hc).IsNonDegenerate :=
  ⟨fun i => mul_pos hc (hnd.budget_pos i),
   fun i => let ⟨j, hj⟩ := hnd.buyer_nonsatiated i; ⟨j, mul_pos hc hj⟩,
   fun j => let ⟨i, hi⟩ := hnd.good_desired j; ⟨i, mul_pos hc hi⟩⟩

theorem ArcticAuction.bangPerBuck_scale (M : ArcticAuction B G) {c : ℝ} (hc : 0 < c)
    (p : G → ℝ) (i : B) (j : G) :
    (M.scale c hc).bangPerBuck (fun k => c * p k) i j = M.bangPerBuck p i j := by
  rw [bangPerBuck_eq, bangPerBuck_eq]
  change (c * M.utility i j) / (c * p j) = M.utility i j / p j
  exact mul_div_mul_left _ _ hc.ne'

theorem ArcticAuction.mbpb_scale [Fintype G] [Nonempty G] (M : ArcticAuction B G) {c : ℝ}
    (hc : 0 < c) (p : G → ℝ) (i : B) :
    (M.scale c hc).mbpb (fun k => c * p k) i = M.mbpb p i := by
  rw [ArcticAuction.mbpb_of_nonempty, ArcticAuction.mbpb_of_nonempty]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => M.bangPerBuck_scale hc p i j

theorem ArcticAuction.isMbpbGood_scale [Fintype G] (M : ArcticAuction B G) {c : ℝ} (hc : 0 < c)
    (p : G → ℝ) (i : B) (j : G) :
    (M.scale c hc).IsMbpbGood (fun k => c * p k) i j ↔ M.IsMbpbGood p i j := by
  have : Nonempty G := ⟨j⟩
  simp only [isMbpbGood_iff, M.bangPerBuck_scale hc, M.mbpb_scale hc]

private theorem worthG_scale (c : ℝ) (p : G → ℝ) (S : Finset G) :
    worthG (fun j => c * p j) S = c * worthG p S := by
  rw [worthG_eq_sum, worthG_eq_sum, Finset.mul_sum]

private theorem worthB_scale (c : ℝ) (capB : B → ℝ) (T : Finset B) :
    worthB (fun i => c * capB i) T = c * worthB capB T := by
  rw [worthB_eq_sum, worthB_eq_sum, Finset.mul_sum]

private theorem surplus_scale [Fintype G] (c : ℝ) (capB : B → ℝ) (f : G → B → ℝ) (i : B) :
    surplus (fun b => c * capB b) (fun j b => c * f j b) i = c * surplus capB f i := by
  rw [surplus_eq_sub_buyerFlow, surplus_eq_sub_buyerFlow, buyerFlow_eq_sum, buyerFlow_eq_sum,
    ← Finset.mul_sum]
  ring

private theorem potential_scale [Fintype B] [Fintype G] (c : ℝ) (capB : B → ℝ) (f : G → B → ℝ) :
    potential (fun b => c * capB b) (fun j b => c * f j b) = c ^ 2 * potential capB f := by
  rw [potential_eq_sum, potential_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [surplus_scale]; ring

private theorem isFeasibleBipFlow_scale [Fintype B] [Fintype G] {c : ℝ} (hc : 0 < c)
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop} {f : G → B → ℝ} :
    IsFeasibleBipFlow (fun j => c * p j) (fun i => c * capB i) E (fun j i => c * f j i) ↔
      IsFeasibleBipFlow p capB E f := by
  constructor
  · intro ⟨hnn, hsupp, hg, hb⟩
    refine ⟨fun j i => nonneg_of_mul_nonneg_right (hnn j i) hc,
      fun j i hnot => (mul_eq_zero.mp (hsupp j i hnot)).resolve_left hc.ne',
      fun j => ?_, fun i => ?_⟩
    · have h1 := hg j
      rw [goodFlow_eq_sum, ← Finset.mul_sum] at h1
      rw [goodFlow_eq_sum]; exact le_of_mul_le_mul_left h1 hc
    · have h1 := hb i
      rw [buyerFlow_eq_sum, ← Finset.mul_sum] at h1
      rw [buyerFlow_eq_sum]; exact le_of_mul_le_mul_left h1 hc
  · intro ⟨hnn, hsupp, hg, hb⟩
    refine ⟨fun j i => mul_nonneg hc.le (hnn j i), fun j i hnot => by simp [hsupp j i hnot],
      fun j => ?_, fun i => ?_⟩
    · rw [goodFlow_eq_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by rw [← goodFlow_eq_sum]; exact hg j) hc.le
    · rw [buyerFlow_eq_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by rw [← buyerFlow_eq_sum]; exact hb i) hc.le

private theorem isBalancedFlow_scale [Fintype B] [Fintype G] {c : ℝ} (hc : 0 < c)
    {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop} {f : G → B → ℝ}
    (hf : IsBalancedFlow p capB E f) :
    IsBalancedFlow (fun j => c * p j) (fun i => c * capB i) E (fun j i => c * f j i) := by
  refine ⟨(isFeasibleBipFlow_scale hc).mpr hf.1, fun g hg => ?_⟩
  let g' : G → B → ℝ := fun j i => c⁻¹ * g j i
  have hg_eq : (fun j i => c * g' j i) = g := by
    ext j i; dsimp only [g']; exact mul_inv_cancel_left₀ hc.ne' _
  have hg'_feas : IsFeasibleBipFlow p capB E g' :=
    (isFeasibleBipFlow_scale hc).mp (hg_eq.symm ▸ hg)
  have hpot := hf.2 g' hg'_feas
  rw [potential_scale, ← hg_eq, potential_scale]
  exact mul_le_mul_of_nonneg_left hpot (sq_nonneg c)

private theorem bipResAdj_scale {c : ℝ} (hc : 0 < c) {E : B → G → Prop} {f : G → B → ℝ}
    (u v : G ⊕ B) :
    BipResAdj E (fun j i => c * f j i) u v ↔ BipResAdj E f u v := by
  cases u <;> cases v <;>
    simp only [bipResAdj_inl_inl, bipResAdj_inl_inr, bipResAdj_inr_inl, bipResAdj_inr_inr,
      mul_pos_iff_of_pos_left hc]

private theorem reflTransGen_bipResAdj_scale {c : ℝ} (hc : 0 < c) {E : B → G → Prop}
    {f : G → B → ℝ} {u v : G ⊕ B} :
    Relation.ReflTransGen (BipResAdj E (fun j i => c * f j i)) u v ↔
      Relation.ReflTransGen (BipResAdj E f) u v := by
  have heq : BipResAdj E (fun j i => c * f j i) = BipResAdj E f := by
    ext x y; exact bipResAdj_scale hc x y
  rw [heq]

private theorem inf'_mul_left {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) : s.inf' hs (fun x => c * f x) = c * s.inf' hs f := by
  apply le_antisymm
  · obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hfx]; exact Finset.inf'_le (f := fun x => c * f x) hx
  · rw [Finset.le_inf'_iff hs]
    intro x hx; exact mul_le_mul_of_nonneg_left (Finset.inf'_le (f := f) hx) hc

private theorem sup'_mul_left {ι : Type*} {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) : s.sup' hs (fun x => c * f x) = c * s.sup' hs f := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff hs]
    intro x hx; exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) hx) hc
  · obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hfx]; exact Finset.le_sup' (f := fun x => c * f x) hx

/-- Scale an `AlgState M` by `c > 0` to obtain an `AlgState (M.scale c hc)`. -/
def AlgState.scale [Fintype B] [Fintype G] [Nonempty G] {M : ArcticAuction B G}
    (st : AlgState M) (c : ℝ) (hc : 0 < c) : AlgState (M.scale c hc) where
  p j := c * st.p j
  r i := c * st.r i
  active := st.active
  price_pos j := mul_pos hc (st.price_pos j)
  ret_nonneg i := mul_nonneg hc.le (st.ret_nonneg i)
  ret_le_budget i := mul_le_mul_of_nonneg_left (st.ret_le_budget i) hc.le
  inactive_full_ret i hi := by simp [ArcticAuction.scale, st.inactive_full_ret i hi]
  inactive_mbpb_le_one i hi := by
    rw [M.mbpb_scale hc]; exact st.inactive_mbpb_le_one i hi
  active_mbpb_ge_one i hi := by
    rw [M.mbpb_scale hc]; exact st.active_mbpb_ge_one i hi
  ret_pos_mbpb_eq_one i hi hpos := by
    rw [M.mbpb_scale hc]
    exact st.ret_pos_mbpb_eq_one i hi (pos_of_mul_pos_right hpos hc.le)
  invariant := by
    intro S
    have hE : arcticNetEdge (M.scale c hc) (fun j => c * st.p j) st.active = st.edge := by
      ext i j; simp only [AlgState.edge_iff, arcticNetEdge_iff, M.isMbpbGood_scale hc]
    have hcap : leftoverMoney (M.scale c hc) (fun i => c * st.r i) =
        fun i => c * st.capB i := by
      ext i; simp [leftoverMoney_eq, AlgState.capB_eq, ArcticAuction.scale]; ring
    rw [hE, hcap, worthG_scale, worthB_scale]
    have hinv := st.invariant S
    rw [← AlgState.capB_eq_leftover] at hinv
    exact mul_le_mul_of_nonneg_left hinv hc.le

private theorem AlgState.scale_edge [Fintype B] [Fintype G] [Nonempty G] {M : ArcticAuction B G}
    (st : AlgState M) {c : ℝ} (hc : 0 < c) : (st.scale c hc).edge = st.edge := by
  ext i j
  simp only [AlgState.edge_iff, AlgState.scale, M.isMbpbGood_scale hc]

private theorem AlgState.scale_capB [Fintype B] [Fintype G] [Nonempty G] {M : ArcticAuction B G}
    (st : AlgState M) {c : ℝ} (hc : 0 < c) :
    (st.scale c hc).capB = fun i => c * st.capB i := by
  ext i; simp [AlgState.capB_eq, AlgState.scale, ArcticAuction.scale]; ring

private theorem AlgState.ext_fields [Fintype B] [Fintype G] {M : ArcticAuction B G}
    {st₁ st₂ : AlgState M} (hp : st₁.p = st₂.p) (hr : st₁.r = st₂.r)
    (ha : st₁.active = st₂.active) : st₁ = st₂ := by
  cases st₁; cases st₂; simp only at hp hr ha; subst hp hr ha; rfl

private theorem initState_scale [Fintype B] [Fintype G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) (hB : Nonempty B) (hG : Nonempty G) {c : ℝ} (hc : 0 < c) :
    @AlgState.scale _ _ _ _ hG _ (initState hnd hB hG) c hc =
      initState (hnd.scale hc) hB hG := by
  classical
  have : Nonempty G := hG
  apply AlgState.ext_fields
  · ext j
    have hBne : (Finset.univ : Finset B).Nonempty := Finset.univ_nonempty
    have hGne : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
    set p₀ : ℝ := min (Finset.univ.inf' hBne M.budget / (Fintype.card G : ℝ))
      (Finset.univ.inf' hBne fun i => Finset.univ.sup' hGne (M.utility i)) / 2
    have hp₀_sc :
        min (Finset.univ.inf' hBne (M.scale c hc).budget / (Fintype.card G : ℝ))
          (Finset.univ.inf' hBne fun i => Finset.univ.sup' hGne ((M.scale c hc).utility i)) / 2 =
        c * p₀ := by
      dsimp only [ArcticAuction.scale, p₀]
      rw [inf'_mul_left hc.le]
      have huMax : (fun i => Finset.univ.sup' hGne (fun k => c * M.utility i k)) =
          fun i => c * Finset.univ.sup' hGne (M.utility i) := by
        ext i; exact sup'_mul_left hc.le _ _ _
      rw [huMax, inf'_mul_left hc.le, mul_div_assoc, ← mul_min_of_nonneg _ _ hc.le, mul_div_assoc]
    have hex_iff : (∃ i : B, (M.scale c hc).IsMbpbGood (fun _ => c * p₀) i j) ↔
        (∃ i : B, M.IsMbpbGood (fun _ => p₀) i j) := by
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, (M.isMbpbGood_scale hc _ i j).mp hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, (M.isMbpbGood_scale hc _ i j).mpr hi⟩
    have hp₀_def :
        min (Finset.univ.inf' hBne M.budget / (Fintype.card G : ℝ))
          (Finset.univ.inf' hBne fun i => Finset.univ.sup' hGne (M.utility i)) / 2 = p₀ := rfl
    dsimp only [AlgState.scale]
    rw [initState_p_eq hnd hB hG j, initState_p_eq (hnd.scale hc) hB hG j]
    simp only [hp₀_def, hp₀_sc]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (hex_iff.mpr h1)
    · exfalso; exact h1 (hex_iff.mp h2)
    · have hfn : (fun i : B => (M.scale c hc).utility i j /
          (M.scale c hc).mbpb (fun _ => c * p₀) i) =
          fun i : B => c * (M.utility i j / M.mbpb (fun _ => p₀) i) := by
        ext i
        rw [M.mbpb_scale hc]
        change (c * M.utility i j) / M.mbpb (fun _ => p₀) i = _
        rw [mul_div_assoc]
      rw [hfn, sup'_mul_left hc.le]
  · ext i
    dsimp only [AlgState.scale]
    rw [initState_r hnd hB hG, initState_r (hnd.scale hc) hB hG]
    simp
  · dsimp only [AlgState.scale]
    rw [initState_active hnd hB hG, initState_active (hnd.scale hc) hB hG]

/-- Scale a `NewEdgeIter` by `c > 0` (preserving `theta` and all sets). -/
def NewEdgeIter.scale [Fintype B] [Fintype G] [Nonempty G] [DecidableEq G] {M : ArcticAuction B G}
    {st st' : AlgState M} {f f' : G → B → ℝ} {I I' : Finset B}
    (hiter : NewEdgeIter st st' f f' I I') (c : ℝ) (hc : 0 < c) :
    NewEdgeIter (st.scale c hc) (st'.scale c hc) (fun j i => c * f j i) (fun j i => c * f' j i)
      I I' where
  theta := hiter.theta
  theta_gt_one := hiter.theta_gt_one
  price_eq := by
    ext j; rw [AlgState.scale_edge]
    dsimp only [AlgState.scale]
    rw [hiter.price_eq]; dsimp only
    split_ifs <;> ring
  active_sub := hiter.active_sub
  I_sub_active' := hiter.I_sub_active'
  ret_eq_on_active' i hi := by
    dsimp only [AlgState.scale]; rw [hiter.ret_eq_on_active' i hi]
  I_edge_keep i hi j hE := by
    rw [AlgState.scale_edge] at hE
    exact (M.isMbpbGood_scale hc st'.p i j).mpr (hiter.I_edge_keep i hi j hE)
  f_feas' := by
    rw [AlgState.scale_capB, AlgState.scale_edge]
    exact (isFeasibleBipFlow_scale hc).mpr hiter.f_feas'
  pot_f_le := by
    rw [AlgState.scale_capB, AlgState.scale_capB, potential_scale, potential_scale]
    exact mul_le_mul_of_nonneg_left hiter.pot_f_le (sq_nonneg c)
  f'_bal := by
    rw [AlgState.scale_capB, AlgState.scale_edge]
    exact isBalancedFlow_scale hc hiter.f'_bal
  I_sub_I' := hiter.I_sub_I'
  I'_sub_active' := hiter.I'_sub_active'
  I'_reach i' hi' := by
    rw [AlgState.scale_edge]
    obtain ⟨i, hi, hp⟩ := hiter.I'_reach i' hi'
    exact ⟨i, hi, (reflTransGen_bipResAdj_scale hc).mpr hp⟩
  I'_closed b hb i hi hp := by
    rw [AlgState.scale_edge] at hp
    exact hiter.I'_closed b hb i hi ((reflTransGen_bipResAdj_scale hc).mp hp)
  J_ssub := by rw [AlgState.scale_edge, AlgState.scale_edge]; exact hiter.J_ssub

/-- Scale an `IterChain` by `c > 0`. -/
def IterChain.scale [Fintype B] [Fintype G] [Nonempty G] [DecidableEq G] {M : ArcticAuction B G}
    {k : ℕ} {st₀ st₁ : AlgState M} {f₀ f₁ : G → B → ℝ} {I₀ I₁ : Finset B}
    (hchain : IterChain k st₀ f₀ I₀ st₁ f₁ I₁) (c : ℝ) (hc : 0 < c) :
    IterChain k (st₀.scale c hc) (fun j i => c * f₀ j i) I₀
      (st₁.scale c hc) (fun j i => c * f₁ j i) I₁ :=
  match hchain with
  | .nil st f I => .nil (st.scale c hc) (fun j i => c * f j i) I
  | .snoc ch it => .snoc (ch.scale c hc) (it.scale c hc)

/-- Scale a `PhaseStep` by `c > 0` (preserving `kind` and `iters`). -/
noncomputable def PhaseStep.scale [Fintype B] [Fintype G] [Nonempty G] [DecidableEq B]
    [DecidableEq G] {M : ArcticAuction B G} {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ}
    {kind : PhaseType} (hstep : PhaseStep st₀ stEnd f₀ fEnd kind) (c : ℝ) (hc : 0 < c) :
    PhaseStep (st₀.scale c hc) (stEnd.scale c hc)
      (fun j i => c * f₀ j i) (fun j i => c * fEnd j i) kind where
  iters := hstep.iters
  iters_pos := hstep.iters_pos
  iters_le_goods := hstep.iters_le_goods
  f₀_bal := by
    rw [AlgState.scale_capB, AlgState.scale_edge]; exact isBalancedFlow_scale hc hstep.f₀_bal
  pot₀_pos := by
    rw [AlgState.scale_capB, potential_scale]; exact mul_pos (sq_pos_of_pos hc) hstep.pot₀_pos
  fEnd_bal := by
    rw [AlgState.scale_capB, AlgState.scale_edge]; exact isBalancedFlow_scale hc hstep.fEnd_bal
  stPre := hstep.stPre.scale c hc
  fPre := fun j i => c * hstep.fPre j i
  IPre := hstep.IPre
  fPre_bal := by
    rw [AlgState.scale_capB, AlgState.scale_edge]; exact isBalancedFlow_scale hc hstep.fPre_bal
  IPre_ne := hstep.IPre_ne
  IPre_sub := hstep.IPre_sub
  IPre_closed b hb i hi hp := by
    rw [AlgState.scale_edge] at hp
    exact hstep.IPre_closed b hb i hi ((reflTransGen_bipResAdj_scale hc).mp hp)
  price_mono j := mul_le_mul_of_nonneg_left (hstep.price_mono j) hc.le
  ret_mono i := mul_le_mul_of_nonneg_left (hstep.ret_mono i) hc.le
  active_sub := hstep.active_sub
  pot_mono := by
    rw [AlgState.scale_capB, AlgState.scale_capB, potential_scale, potential_scale]
    exact mul_le_mul_of_nonneg_left hstep.pot_mono (sq_nonneg c)
  delta0 := c * hstep.delta0
  delta0_eq i := by
    rw [AlgState.scale_capB, surplus_scale]
    exact mul_le_mul_of_nonneg_left (hstep.delta0_eq i) hc.le
  delta0_pos := mul_pos hc hstep.delta0_pos
  delta0_achieved := by
    obtain ⟨i, hi, heq⟩ := hstep.delta0_achieved
    exact ⟨i, hi, by rw [AlgState.scale_capB, surplus_scale, heq]⟩
  deltaPre := c * hstep.deltaPre
  deltaPre_le i hi := by
    rw [AlgState.scale_capB, surplus_scale]
    exact mul_le_mul_of_nonneg_left (hstep.deltaPre_le i hi) hc.le
  deltaPre_achieved := by
    obtain ⟨i, hi, heq⟩ := hstep.deltaPre_achieved
    exact ⟨i, hi, by rw [AlgState.scale_capB, surplus_scale, heq]⟩
  chain := by
    classical
    have hfilt : (st₀.scale c hc).active.filter
          (fun i => surplus (st₀.scale c hc).capB (fun j b => c * f₀ j b) i = c * hstep.delta0) =
        st₀.active.filter (fun i => surplus st₀.capB f₀ i = hstep.delta0) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, AlgState.scale_capB, surplus_scale,
        mul_eq_mul_left_iff]
      simp [AlgState.scale, hc.ne']
    rw [hfilt]
    exact hstep.chain.scale c hc
  pre_drop := by
    rcases hstep.pre_drop with ⟨h1, h2, h3, h4⟩ | ⟨h2, hdrop⟩
    · left; refine ⟨h1, by rw [h2], by rw [h3], by rw [h4]⟩
    · right; refine ⟨h2, ?_⟩
      rw [AlgState.scale_capB, AlgState.scale_capB, potential_scale, potential_scale]
      have hmax : max 0 (c * hstep.delta0 - c * hstep.deltaPre) =
          c * max 0 (hstep.delta0 - hstep.deltaPre) := by
        rw [← mul_sub, mul_max_of_nonneg _ _ hc.le, mul_zero]
      rw [hmax, mul_div_assoc, mul_pow, ← mul_sub]
      exact mul_le_mul_of_nonneg_left hdrop (sq_nonneg c)
  final_event := by
    obtain ⟨θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hfPre_feasMid,
        hpotMid_f, hfMid, hrest⟩ := hstep.final_event
    refine ⟨θ, stMid.scale c hc, fun j i => c * fMid j i, hθ1, ?_, hactMid, hIMid,
      fun i hi => by dsimp only [AlgState.scale]; rw [hrMid i hi],
      fun i hi j hE => by
        rw [AlgState.scale_edge] at hE
        exact (M.isMbpbGood_scale hc stMid.p i j).mpr (hIkeep i hi j hE),
      fun U hU => by
        rw [AlgState.scale_edge] at hU ⊢
        rw [AlgState.scale_capB]
        change worthG (fun j => c * stMid.p j) U ≤ worthB (fun i => c * stMid.capB i) _
        rw [worthG_scale, worthB_scale]
        exact mul_le_mul_of_nonneg_left (hUinv U hU) hc.le,
      by rw [AlgState.scale_capB, AlgState.scale_edge]
         exact (isFeasibleBipFlow_scale hc).mpr hfPre_feasMid,
      by rw [AlgState.scale_capB, AlgState.scale_capB, potential_scale, potential_scale]
         exact mul_le_mul_of_nonneg_left hpotMid_f (sq_nonneg c),
      by rw [AlgState.scale_capB, AlgState.scale_edge]; exact isBalancedFlow_scale hc hfMid,
      ?_⟩
    · ext j; rw [AlgState.scale_edge]; dsimp only [AlgState.scale]; rw [hpMid]; dsimp only
      split_ifs <;> ring
    · cases kind with
      | typeI =>
        obtain ⟨hstE, hfE, S, hSJ, hSne, hStight⟩ := hrest
        refine ⟨by rw [hstE], by rw [hfE], S, by rw [AlgState.scale_edge]; exact hSJ, hSne, ?_⟩
        rw [AlgState.scale_edge, AlgState.scale_capB]
        change worthG (fun j => c * stMid.p j) S = worthB (fun i => c * stMid.capB i) _
        rw [worthG_scale, worthB_scale, hStight]
      | typeII =>
        obtain ⟨i₀, hi₀I, hα1, hpE, hactE, hrE⟩ := hrest
        refine ⟨i₀, hi₀I, by rw [AlgState.scale, M.mbpb_scale hc]; exact hα1,
          by ext j; dsimp only [AlgState.scale]; rw [hpE],
          hactE, by ext i; dsimp only [AlgState.scale, ArcticAuction.scale]; rw [hrE]
                    by_cases h : i = i₀ <;> simp [h]⟩
      | typeIII =>
        obtain ⟨i₀, hi₀I, hα1, hpE, hactE, β, S, T, hβp, hβl, hrE, hcl, hi₀n, hSn, hTt, hSt⟩ :=
          hrest
        refine ⟨i₀, hi₀I, by rw [AlgState.scale, M.mbpb_scale hc]; exact hα1,
          by ext j; dsimp only [AlgState.scale]; rw [hpE],
          hactE, c * β, S, T, mul_pos hc hβp,
          by rw [AlgState.scale_capB]; exact mul_le_mul_of_nonneg_left hβl hc.le,
          by ext i; dsimp only [AlgState.scale, ArcticAuction.scale]; rw [hrE]
             by_cases h : i = i₀ <;> simp [h, mul_sub],
          by rw [AlgState.scale_edge]; exact hcl,
          by rw [AlgState.scale_edge]; exact hi₀n, hSn,
          by rw [AlgState.scale_capB]
             change worthG (fun j => c * stEnd.p j) S = worthB (fun i => c * stEnd.capB i) T
             rw [worthG_scale, worthB_scale, hTt],
          by refine ⟨hSt.1, ?_⟩
             rw [AlgState.scale_capB, AlgState.scale_edge]
             change worthG (fun j => c * stEnd.p j) S =
               worthB (fun i => c * stEnd.capB i) (neighborG stEnd.edge S)
             rw [worthG_scale, worthB_scale, hSt.2]⟩

/-- Scale a complete terminating `AlgRun` by `c > 0` (preserving `K`, `kinds`, and `totalIters`). -/
noncomputable def AlgRun.scale [Fintype B] [Fintype G] [DecidableEq B] [DecidableEq G]
    {M : ArcticAuction B G} {hnd : M.IsNonDegenerate} {hB : Nonempty B} {hG : Nonempty G}
    {K : ℕ} (run : AlgRun hnd hB hG K) (c : ℝ) (hc : 0 < c) :
    AlgRun (hnd.scale hc) hB hG K :=
  { sts := fun t => @AlgState.scale _ _ _ _ hG _ (run.sts t) c hc
    fs := fun t j i => c * run.fs t j i
    kinds := run.kinds
    start_eq := by rw [run.start_eq, initState_scale]
    start_bal := by
      have : Nonempty G := hG
      rw [AlgState.scale_capB, AlgState.scale_edge]; exact isBalancedFlow_scale hc run.start_bal
    steps := fun t => @PhaseStep.scale _ _ _ _ hG _ _ _ _ _ _ _ _ (run.steps t) c hc
    end_bal := by
      have : Nonempty G := hG
      rw [AlgState.scale_capB, AlgState.scale_edge]; exact isBalancedFlow_scale hc run.end_bal
    end_pot_zero := by
      have : Nonempty G := hG
      rw [AlgState.scale_capB, potential_scale, run.end_pot_zero, mul_zero] }

/-- **Case-1 Discrepancy 3 scaling witness** (`main.tex:1152`): uniform positive scaling
`(m, u) ↦ (c * m, c * u)` preserves Algorithm 1 terminating runs (`K`, `kinds`, `totalIters`)
bijectively while allowing arbitrary shrinkage of `∑ m_i` and `max u_{ij}` below `1`, showing that
any rational-input phase bound must include the rational bit-size `L` (not only `M` and `U`). -/
theorem thm_time_rational_scaling_invariance [Fintype B] [Fintype G] [DecidableEq B]
    [DecidableEq G] {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (hB : Nonempty B) (hG : Nonempty G) {K : ℕ} (run : AlgRun hnd hB hG K) :
    ∃ (c : ℝ) (hc : 0 < c) (run' : AlgRun (hnd.scale hc) hB hG K),
      (∑ i : B, (M.scale c hc).budget i) ≤ 1 ∧
      (∀ i j, (M.scale c hc).utility i j ≤ 1) ∧
      run'.totalIters = run.totalIters := by
  set Btot : ℝ := (∑ i : B, M.budget i) + (∑ i : B, ∑ j : G, M.utility i j) + 1
  have hBtot_pos : 0 < Btot := by
    have h1 : 0 ≤ ∑ i : B, M.budget i := Finset.sum_nonneg fun i _ => M.budget_nonneg i
    have h2 : 0 ≤ ∑ i : B, ∑ j : G, M.utility i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => M.utility_nonneg i j
    dsimp only [Btot]; linarith
  set c : ℝ := 1 / Btot
  have hc : 0 < c := one_div_pos.mpr hBtot_pos
  refine ⟨c, hc, run.scale c hc, ?_, ?_, rfl⟩
  · dsimp only [ArcticAuction.scale]
    rw [← Finset.mul_sum, one_div_mul_eq_div, div_le_one hBtot_pos]
    have h2 : 0 ≤ ∑ i : B, ∑ j : G, M.utility i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => M.utility_nonneg i j
    dsimp only [Btot]; linarith
  · intro i j
    dsimp only [ArcticAuction.scale]
    rw [one_div_mul_eq_div, div_le_one hBtot_pos]
    have h1 : 0 ≤ ∑ b : B, M.budget b := Finset.sum_nonneg fun b _ => M.budget_nonneg b
    have h2 : M.utility i j ≤ ∑ b : B, ∑ g : G, M.utility b g :=
      (Finset.single_le_sum (fun g _ => M.utility_nonneg i g) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun g _ => M.utility_nonneg b g)
          (Finset.mem_univ i))
    dsimp only [Btot]; linarith

end AlgRunAndScaling

/-! ### Case-1 Counterexample to `iters ≤ n` (`main.tex:988, 1261`) -/

section PhaseItersCounterexample

/-- **Case-1 counterexample to `iters ≤ n`** (`main.tex:988, 1261`): on the non-degenerate
2-buyer, 3-good integer Arctic Auction `m = ![6, 1]`, `u₀ = ![6, 2, 1]`, `u₁ = ![1, 1, 1]`,
every Algorithm 1 phase starting from `initState` executes `iters = 3 > 2 = |B|` iterations
(showing the sharp iteration bound is `|G| = m`, not `|B| = n`). -/
theorem phase_iters_exceed_n_counterexample :
    ∃ (M : ArcticAuction (Fin 2) (Fin 3)) (hnd : M.IsNonDegenerate),
      let st₀ := initState hnd ⟨0⟩ ⟨0⟩
      ∀ (f₀ : Fin 3 → Fin 2 → ℝ), IsBalancedFlow st₀.p st₀.capB st₀.edge f₀ →
        ∀ (stEnd : AlgState M) (fEnd : Fin 3 → Fin 2 → ℝ) (kind : PhaseType)
          (hstep : PhaseStep st₀ stEnd f₀ fEnd kind),
          Fintype.card (Fin 2) < hstep.iters := by
  let M : ArcticAuction (Fin 2) (Fin 3) :=
    { budget := ![6, 1]
      budget_nonneg := fun i => by fin_cases i <;> norm_num
      utility := fun i => match i with
        | 0 => ![6, 2, 1]
        | 1 => ![1, 1, 1]
      utility_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num }
  have hnd : M.IsNonDegenerate :=
    ⟨fun i => by fin_cases i <;> norm_num [M],
     fun i => by fin_cases i <;> exact ⟨0, by norm_num [M]⟩,
     fun j => by fin_cases j <;> exact ⟨0, by norm_num [M]⟩⟩
  refine ⟨M, hnd, ?_⟩
  intro st₀ f₀ hf₀ stEnd fEnd kind hstep
  have hp₀ : ∀ j : Fin 3, st₀.p j = (1 : ℝ) / 6 := by
    have hBne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    have hGne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
    have hmMin : Finset.univ.inf' hBne M.budget = 1 := by
      apply le_antisymm
      · exact Finset.inf'_le (f := M.budget) (Finset.mem_univ (1 : Fin 2))
      · rw [Finset.le_inf'_iff hBne]; intro i _; fin_cases i <;> norm_num [M]
    have huMax0 : Finset.univ.sup' hGne (M.utility 0) = 6 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff hGne]; intro j _; fin_cases j <;> norm_num [M]
      · exact Finset.le_sup' (f := M.utility 0) (Finset.mem_univ (0 : Fin 3))
    have huMax1 : Finset.univ.sup' hGne (M.utility 1) = 1 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff hGne]; intro j _; fin_cases j <;> norm_num [M]
      · exact Finset.le_sup' (f := M.utility 1) (Finset.mem_univ (0 : Fin 3))
    have huMinMax : Finset.univ.inf' hBne (fun i => Finset.univ.sup' hGne (M.utility i)) = 1 := by
      apply le_antisymm
      · exact (Finset.inf'_le (f := fun i => Finset.univ.sup' hGne (M.utility i))
          (Finset.mem_univ (1 : Fin 2))).trans_eq huMax1
      · rw [Finset.le_inf'_iff hBne]; intro i _
        fin_cases i
        · rw [huMax0]; norm_num
        · rw [huMax1]
    have hpinit : min (Finset.univ.inf' hBne M.budget / (Fintype.card (Fin 3) : ℝ))
          (Finset.univ.inf' hBne (fun i => Finset.univ.sup' hGne (M.utility i))) / 2 =
        (1 : ℝ) / 6 := by
      rw [hmMin, huMinMax]; norm_num
    have hmbpb1 : ∀ j : Fin 3, M.IsMbpbGood (fun _ => (1 : ℝ) / 6) 1 j := by
      intro j
      rw [ArcticAuction.isMbpbGood_iff_forall_le]
      intro k
      rw [M.bangPerBuck_eq, M.bangPerBuck_eq]
      fin_cases j <;> fin_cases k <;> norm_num [M]
    intro j
    dsimp only [st₀]
    rw [initState_p_eq hnd ⟨0⟩ ⟨0⟩ j, hpinit, ite_eq_left ⟨1, hmbpb1 j⟩]
  have hr₀ : ∀ i : Fin 2, st₀.r i = 0 := fun i => by
    dsimp only [st₀]; rw [initState_r hnd ⟨0⟩ ⟨0⟩]; rfl
  have hact₀ : st₀.active = Finset.univ := initState_active hnd ⟨0⟩ ⟨0⟩
  have hcap₀ : ∀ i : Fin 2, st₀.capB i = M.budget i := fun i => by
    rw [AlgState.capB_eq, hr₀ i, sub_zero]
  have h0_edge : ∀ j : Fin 3, st₀.edge 0 j ↔ j = 0 := by
    intro j
    constructor
    · intro ⟨_, hmj⟩
      have hge := (ArcticAuction.isMbpbGood_iff_forall_le M st₀.p 0 j).mp hmj 0
      rw [M.bangPerBuck_eq, M.bangPerBuck_eq, hp₀ j, hp₀ 0] at hge
      fin_cases j
      · rfl
      · norm_num [M] at hge
      · norm_num [M] at hge
    · rintro rfl
      refine ⟨by rw [hact₀]; exact Finset.mem_univ 0, ?_⟩
      rw [ArcticAuction.isMbpbGood_iff_forall_le]
      intro k; rw [M.bangPerBuck_eq, M.bangPerBuck_eq, hp₀ 0, hp₀ k]
      fin_cases k <;> norm_num [M]
  have hsurp0_gt : 5 < surplus st₀.capB f₀ 0 := by
    rw [surplus_eq_sub_buyerFlow, hcap₀ 0, buyerFlow_eq_sum]
    have hbf : ∑ j : Fin 3, f₀ j 0 ≤ (1 : ℝ) / 6 := by
      have hf1 : f₀ 1 0 = 0 := hf₀.1.2.1 1 0 fun h => by
        have := (h0_edge 1).mp h; cases this
      have hf2 : f₀ 2 0 = 0 := hf₀.1.2.1 2 0 fun h => by
        have := (h0_edge 2).mp h; cases this
      have hf0_le : f₀ 0 0 ≤ st₀.p 0 :=
        (Finset.single_le_sum (fun b _ => hf₀.1.1 0 b) (Finset.mem_univ 0)).trans
          (by rw [← goodFlow_eq_sum]; exact hf₀.1.2.2.1 0)
      rw [hp₀ 0] at hf0_le
      rw [Fin.sum_univ_three, hf1, hf2]
      linarith
    have hm0 : M.budget 0 = 6 := by norm_num [M]
    linarith
  have hsurp1_le : surplus st₀.capB f₀ 1 ≤ 1 := by
    rw [surplus_eq_sub_buyerFlow, hcap₀ 1]
    have hbf_nn : 0 ≤ buyerFlow f₀ 1 := by
      rw [buyerFlow_eq_sum]; exact Finset.sum_nonneg fun j _ => hf₀.1.1 j 1
    have hm1 : M.budget 1 = 1 := by norm_num [M]
    linarith
  have hδ₀_eq : hstep.delta0 = surplus st₀.capB f₀ 0 := by
    obtain ⟨i, _, hi⟩ := hstep.delta0_achieved
    have hle := hstep.delta0_eq 0
    fin_cases i
    · exact hi.symm
    · simp at hi; linarith
  have hI₀_eq : (st₀.active.filter fun i => surplus st₀.capB f₀ i = hstep.delta0) = {0} := by
    ext i
    simp only [Finset.mem_filter, hact₀, Finset.mem_univ, true_and, Finset.mem_singleton, hδ₀_eq]
    fin_cases i
    · simp
    · simp; linarith
  have hJ₀_eq : neighborB st₀.edge {0} = {0} := by
    ext j
    simp only [mem_neighborB, Finset.mem_singleton, exists_eq_left, h0_edge j]
  by_contra hle2
  have hiters_cases : hstep.iters = 1 ∨ hstep.iters = 2 := by
    have h1 := hstep.iters_pos; simp at hle2; omega
  have hchain := hstep.chain
  rw [hI₀_eq] at hchain
  rcases hiters_cases with h1 | h2
  · have hsub0 : hstep.iters - 1 = 0 := by omega
    rw [hsub0] at hchain
    have hzero : ∀ {st' : AlgState M} {f' : Fin 3 → Fin 2 → ℝ} {I' : Finset (Fin 2)},
        IterChain 0 st₀ f₀ {0} st' f' I' → st' = st₀ ∧ I' = {0} := by
      intro _ _ _ ch; cases ch; exact ⟨rfl, rfl⟩
    obtain ⟨hstEq, hIEq⟩ := hzero hchain
    have hfe := hstep.final_event
    rw [hstEq, hIEq] at hfe
    obtain ⟨θ, stMid, fMid, hθ1, hpMid, _, hIMid, hrMid, hIkeep, _, _, _, _, hrest⟩ := hfe
    have h0I : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
    have h0_mbpb : M.IsMbpbGood stMid.p 0 0 := hIkeep 0 h0I 0 ((h0_edge 0).mpr rfl)
    have hpM0 : stMid.p 0 = θ * (1 / 6) := by
      rw [hpMid]; dsimp only; rw [hJ₀_eq, ite_eq_left (Finset.mem_singleton_self 0), hp₀ 0]
    have hpM1 : stMid.p 1 = 1 / 6 := by
      rw [hpMid]; dsimp only
      rw [hJ₀_eq, ite_eq_right (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))), hp₀ 1]
    have hθ_le3 : θ ≤ 3 := by
      have hge := (ArcticAuction.isMbpbGood_iff_forall_le M stMid.p 0 0).mp h0_mbpb 1
      rw [M.bangPerBuck_eq, M.bangPerBuck_eq, hpM0, hpM1] at hge
      have h1 : M.utility 0 0 = 6 := by norm_num [M]
      have h2 : M.utility 0 1 = 2 := by norm_num [M]
      rw [h1, h2] at hge
      have hθ_pos : 0 < θ := lt_of_lt_of_le one_pos hθ1
      have hmul : 2 / (1 / 6 : ℝ) * (θ * (1 / 6)) ≤ 6 := (le_div_iff₀ (by positivity)).mp hge
      linarith
    have hα0_gt1 : 1 < M.mbpb stMid.p 0 := by
      have hle := M.bangPerBuck_le_mbpb stMid.p 0 0
      rw [M.bangPerBuck_eq, hpM0] at hle
      have h1 : M.utility 0 0 = 6 := by norm_num [M]
      rw [h1] at hle
      have hθ_pos : 0 < θ := lt_of_lt_of_le one_pos hθ1
      have : (12 : ℝ) ≤ 6 / (θ * (1 / 6)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    cases kind with
    | typeI =>
      obtain ⟨_, _, S, hSJ, ⟨j, hjS⟩, hStight⟩ := hrest
      rw [hJ₀_eq] at hSJ
      have hj0 : j = 0 := Finset.mem_singleton.mp (hSJ hjS)
      have hSeq : S = {0} :=
        Finset.Subset.antisymm hSJ (Finset.singleton_subset_iff.mpr (hj0 ▸ hjS))
      have hnb : neighborG (fun i g => i ∈ ({0} : Finset (Fin 2)) ∧ st₀.edge i g) S = {0} := by
        ext i; simp only [mem_neighborG, hSeq, Finset.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨hi, _⟩; exact hi
        · rintro rfl; exact ⟨rfl, (h0_edge 0).mpr rfl⟩
      rw [hnb, hSeq, worthG_eq_sum, worthB_eq_sum, Finset.sum_singleton, Finset.sum_singleton,
        hpM0, AlgState.capB_eq, hrMid 0 (hIMid h0I), hr₀ 0] at hStight
      have hm0 : M.budget 0 = 6 := by norm_num [M]
      linarith
    | typeII =>
      obtain ⟨i₀, hi₀I, hα1, _, _, _⟩ := hrest
      have hi0 : i₀ = 0 := Finset.mem_singleton.mp hi₀I
      subst hi0; linarith
    | typeIII =>
      obtain ⟨i₀, hi₀I, hα1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hrest
      have hi0 : i₀ = 0 := Finset.mem_singleton.mp hi₀I
      subst hi0; linarith
  · have hsub1 : hstep.iters - 1 = 1 := by omega
    rw [hsub1] at hchain
    have hone : ∀ {st' : AlgState M} {f' : Fin 3 → Fin 2 → ℝ} {I' : Finset (Fin 2)},
        IterChain 1 st₀ f₀ {0} st' f' I' → Nonempty (NewEdgeIter st₀ st' f₀ f' {0} I') := by
      intro _ _ _ ch
      cases ch with
      | snoc ch0 hiter =>
        cases ch0; exact ⟨hiter⟩
    cases hone hchain with
    | intro hiter =>
      have h0I₀ : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := Finset.mem_singleton_self 0
      have h0_mbpb1 : M.IsMbpbGood hstep.stPre.p 0 0 :=
        hiter.I_edge_keep 0 h0I₀ 0 ((h0_edge 0).mpr rfl)
      have hp1_0 : hstep.stPre.p 0 = hiter.theta * (1 / 6) := by
        rw [hiter.price_eq]; dsimp only
        rw [hJ₀_eq, ite_eq_left (Finset.mem_singleton_self 0), hp₀ 0]
      have hp1_1 : hstep.stPre.p 1 = 1 / 6 := by
        rw [hiter.price_eq]; dsimp only
        rw [hJ₀_eq, ite_eq_right (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))), hp₀ 1]
      have hp1_2 : hstep.stPre.p 2 = 1 / 6 := by
        rw [hiter.price_eq]; dsimp only
        rw [hJ₀_eq, ite_eq_right (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3))), hp₀ 2]
      have hθ1_pos : 0 < hiter.theta := lt_of_lt_of_le one_pos hiter.theta_gt_one.le
      have hθ1_le3 : hiter.theta ≤ 3 := by
        have hge := (ArcticAuction.isMbpbGood_iff_forall_le M hstep.stPre.p 0 0).mp h0_mbpb1 1
        rw [M.bangPerBuck_eq, M.bangPerBuck_eq, hp1_0, hp1_1] at hge
        have h1 : M.utility 0 0 = 6 := by norm_num [M]
        have h2 : M.utility 0 1 = 2 := by norm_num [M]
        rw [h1, h2] at hge
        have hmul : 2 / (1 / 6 : ℝ) * (hiter.theta * (1 / 6)) ≤ 6 :=
          (le_div_iff₀ (by positivity)).mp hge
        linarith
      have h0_not2 : ¬ hstep.stPre.edge 0 2 := by
        intro ⟨_, hm2⟩
        have hge := (ArcticAuction.isMbpbGood_iff_forall_le M hstep.stPre.p 0 2).mp hm2 0
        rw [M.bangPerBuck_eq, M.bangPerBuck_eq, hp1_0, hp1_2] at hge
        have h1 : M.utility 0 0 = 6 := by norm_num [M]
        have h2 : M.utility 0 2 = 1 := by norm_num [M]
        rw [h1, h2] at hge
        have hmul : 6 ≤ 1 / (1 / 6 : ℝ) * (hiter.theta * (1 / 6)) :=
          (div_le_iff₀ (by positivity)).mp hge
        linarith
      have hsurp1_0 : 5 < surplus hstep.stPre.capB hstep.fPre 0 := by
        rw [surplus_eq_sub_buyerFlow, AlgState.capB_eq,
          hiter.ret_eq_on_active' 0 (hiter.I_sub_active' h0I₀), hr₀ 0, sub_zero, buyerFlow_eq_sum]
        have hf2 : hstep.fPre 2 0 = 0 := hstep.fPre_bal.1.2.1 2 0 h0_not2
        have hf0 : hstep.fPre 0 0 ≤ hstep.stPre.p 0 :=
          (Finset.single_le_sum (fun b _ => hstep.fPre_bal.1.1 0 b) (Finset.mem_univ 0)).trans
            (by rw [← goodFlow_eq_sum]; exact hstep.fPre_bal.1.2.2.1 0)
        have hf1 : hstep.fPre 1 0 ≤ hstep.stPre.p 1 :=
          (Finset.single_le_sum (fun b _ => hstep.fPre_bal.1.1 1 b) (Finset.mem_univ 0)).trans
            (by rw [← goodFlow_eq_sum]; exact hstep.fPre_bal.1.2.2.1 1)
        rw [Fin.sum_univ_three, hf2]
        have hm0 : M.budget 0 = 6 := by norm_num [M]
        linarith [hp1_0, hp1_1]
      have hsurp1_1 : surplus hstep.stPre.capB hstep.fPre 1 ≤ 1 := by
        rw [surplus_eq_sub_buyerFlow, AlgState.capB_eq]
        have hbf_nn : 0 ≤ buyerFlow hstep.fPre 1 := by
          rw [buyerFlow_eq_sum]; exact Finset.sum_nonneg fun j _ => hstep.fPre_bal.1.1 j 1
        have hm1 : M.budget 1 = 1 := by norm_num [M]
        linarith [hstep.stPre.ret_nonneg 1]
      have hI1_eq : hstep.IPre = {0} := by
        ext b
        simp only [Finset.mem_singleton]
        constructor
        · intro hb
          fin_cases b
          · rfl
          · exfalso
            obtain ⟨i, hi, hpath⟩ := hiter.I'_reach 1 hb
            have hi0 : i = 0 := Finset.mem_singleton.mp hi
            subst hi0
            exact hstep.fPre_bal.property1 1 0 (by linarith) hpath
        · rintro rfl; exact hiter.I_sub_I' h0I₀
      have hJ1_eq : neighborB hstep.stPre.edge hstep.IPre = {0, 1} := by
        have hss := hiter.J_ssub
        rw [hJ₀_eq] at hss
        have h2not : (2 : Fin 3) ∉ neighborB hstep.stPre.edge hstep.IPre := by
          intro hmem
          obtain ⟨i, hi, hEi2⟩ := mem_neighborB.mp hmem
          rw [hI1_eq, Finset.mem_singleton] at hi; subst hi
          exact h0_not2 hEi2
        have hsub01 : neighborB hstep.stPre.edge hstep.IPre ⊆ {0, 1} := by
          intro j hj
          fin_cases j
          · simp
          · simp
          · exact absurd hj h2not
        have h1in : (1 : Fin 3) ∈ neighborB hstep.stPre.edge hstep.IPre := by
          by_contra h1not
          have hsub0 : neighborB hstep.stPre.edge hstep.IPre ⊆ {0} := by
            intro j hj
            fin_cases j
            · simp
            · exact absurd hj h1not
            · exact absurd hj h2not
          exact hss.not_subset hsub0
        exact Finset.Subset.antisymm hsub01 (fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj1
          · exact hss.subset (Finset.mem_singleton_self 0)
          · exact (Finset.mem_singleton.mp hj1) ▸ h1in)
      have h01_edge : hstep.stPre.edge 0 1 := by
        have h1mem : (1 : Fin 3) ∈ neighborB hstep.stPre.edge hstep.IPre := by
          rw [hJ1_eq]; simp
        obtain ⟨i, hi, hE⟩ := mem_neighborB.mp h1mem
        rw [hI1_eq, Finset.mem_singleton] at hi; subst hi; exact hE
      obtain ⟨θ, stMid, fMid, hθ1, hpMid, _, hIMid, hrMid, hIkeep, _, _, _, _, hrest⟩ :=
        hstep.final_event
      have h0I1 : (0 : Fin 2) ∈ hstep.IPre := by rw [hI1_eq]; simp
      have h01_mbpb : M.IsMbpbGood stMid.p 0 1 := hIkeep 0 h0I1 1 h01_edge
      have hpM0 : stMid.p 0 = θ * hstep.stPre.p 0 := by
        rw [hpMid]; dsimp only; rw [hJ1_eq, ite_eq_left (by simp)]
      have hpM1 : stMid.p 1 = θ * (1 / 6) := by
        rw [hpMid]; dsimp only; rw [hJ1_eq, ite_eq_left (by simp), hp1_1]
      have hpM2 : stMid.p 2 = 1 / 6 := by
        rw [hpMid]; dsimp only
        rw [hJ1_eq, ite_eq_right (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))), hp1_2]
      have hθ_pos : 0 < θ := lt_of_lt_of_le one_pos hθ1
      have hθ_le2 : θ ≤ 2 := by
        have hge := (ArcticAuction.isMbpbGood_iff_forall_le M stMid.p 0 1).mp h01_mbpb 2
        rw [M.bangPerBuck_eq, M.bangPerBuck_eq, hpM1, hpM2] at hge
        have h1 : M.utility 0 1 = 2 := by norm_num [M]
        have h2 : M.utility 0 2 = 1 := by norm_num [M]
        rw [h1, h2] at hge
        have hmul : 1 / (1 / 6 : ℝ) * (θ * (1 / 6)) ≤ 2 := (le_div_iff₀ (by positivity)).mp hge
        linarith
      have hα0_gt1 : 1 < M.mbpb stMid.p 0 := by
        have hle := M.bangPerBuck_le_mbpb stMid.p 0 1
        rw [M.bangPerBuck_eq, hpM1] at hle
        have h1 : M.utility 0 1 = 2 := by norm_num [M]
        rw [h1] at hle
        have : (6 : ℝ) ≤ 2 / (θ * (1 / 6)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      cases kind with
      | typeI =>
        obtain ⟨_, _, S, hSJ, ⟨j, hjS⟩, hStight⟩ := hrest
        rw [hJ1_eq] at hSJ
        have hnb : neighborG (fun i g => i ∈ hstep.IPre ∧ hstep.stPre.edge i g) S = {0} := by
          ext i; simp only [mem_neighborG, Finset.mem_singleton]
          constructor
          · rintro ⟨_, _, hiI, _⟩; rw [hI1_eq] at hiI; exact Finset.mem_singleton.mp hiI
          · rintro rfl
            refine ⟨j, hjS, h0I1, ?_⟩
            rcases Finset.mem_insert.mp (hSJ hjS) with rfl | hj1
            · exact ⟨hiter.I_sub_active' h0I₀, h0_mbpb1⟩
            · exact (Finset.mem_singleton.mp hj1) ▸ h01_edge
        have hwS_le : worthG stMid.p S ≤ stMid.p 0 + stMid.p 1 := by
          rw [worthG_eq_sum]
          calc ∑ g ∈ S, stMid.p g
              ≤ ∑ g ∈ ({0, 1} : Finset (Fin 3)), stMid.p g :=
                Finset.sum_le_sum_of_subset_of_nonneg hSJ fun g _ _ => stMid.price_nonneg g
            _ = stMid.p 0 + stMid.p 1 := by simp
        rw [hnb, worthB_eq_sum, Finset.sum_singleton, AlgState.capB_eq,
          hrMid 0 (hIMid h0I1), hiter.ret_eq_on_active' 0 (hiter.I_sub_active' h0I₀), hr₀ 0]
          at hStight
        have hm0 : M.budget 0 = 6 := by norm_num [M]
        have hpM0_le : stMid.p 0 ≤ 1 := by nlinarith [hpM0, hp1_0]
        have hpM1_le : stMid.p 1 ≤ 1 / 3 := by linarith [hpM1]
        linarith
      | typeII =>
        obtain ⟨i₀, hi₀I, hα1, _, _, _⟩ := hrest
        rw [hI1_eq] at hi₀I; have hi0 := Finset.mem_singleton.mp hi₀I; subst hi0; linarith
      | typeIII =>
        obtain ⟨i₀, hi₀I, hα1, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hrest
        rw [hI1_eq] at hi₀I; have hi0 := Finset.mem_singleton.mp hi₀I; subst hi0; linarith

end PhaseItersCounterexample

end Papers.arxiv_2511_21637
