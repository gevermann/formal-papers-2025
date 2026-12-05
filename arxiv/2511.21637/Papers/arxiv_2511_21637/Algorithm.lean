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

public import Papers.arxiv_2511_21637.BalancedFlow
public import Papers.arxiv_2511_21637.ConvexProgram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1, Correctness (Theorem 3), and Price-Raising Step

Formalizes Algorithm 1 (`alg.one`), **Theorem 3** (`thm.return`), equilibrium domination bounds,
and the single-iteration price-raising step from Sections 4–5 of Vazirani (arXiv:2511.21637):

* `alg_init_literal_counterexample`: counterexample showing that the literal Step 1
  initialization `p_j = min_i m_i / m` (`main.tex:695, 787`) fails `α_i > 1` and Theorem 3 on
  `n = 1, m = 1, m₁ = 10, u₁₁ = 1`.
* `AlgState` and `initState`: invariant-preserving state of Algorithm 1 with repaired
  initialization `p₀ = min(min_i m_i / m, min_i max_j u_{ij}) / 2` and Step 4 price lowering.
* `alg_termination_correctness` (**Theorem 3**): at termination (`Φ = 0`), every buyer receives an
  optimal bundle satisfying all three items of Theorem 3 and forming an Arctic Auction equilibrium.
* `AlgState.price_le_equilibrium`, `AlgState.sum_ret_le_equilibrium`, and
  `AlgState.sum_price_gap_le_sum_surplus`: every reachable `AlgState` satisfies `p ≤ p*`,
  `∑ r_i ≤ ∑ s*_i`, and `∑ (p*_j - p_j) ≤ ∑ γ_i`.
* `full_return_potential_le` and `price_raise_step`: single-iteration price scaling and return
  potential monotonicity preserving the Algorithm 1 Invariant.

## Main results

* `Papers.«arxiv-2511.21637».alg_init_literal_counterexample`
* `Papers.«arxiv-2511.21637».initState`
* `Papers.«arxiv-2511.21637».alg_termination_correctness` (Theorem 3)
* `Papers.«arxiv-2511.21637».AlgState.price_le_equilibrium`
* `Papers.«arxiv-2511.21637».price_raise_step`
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Cslib.WeightedCut Finset

/-! ### Counterexample to Literal Step 1 Initialization (`main.tex:695, 787`) -/

section InitCounterexample

/-- **Counterexample to literal Step 1 initialization** (`main.tex:695, 787`):
on the non-degenerate 1-buyer, 1-good Arctic Auction `m₁ = 10, u₁₁ = 1`, setting
`p₁ = (min_i m_i) / m = 10` yields `α₁ = 1/10 < 1` (contradicting the claim `α_i > 1` in
`main.tex:787`), and the literal halt allocation `x₁₁ = 1, s₁ = 0` at `p₁ = 10` is not an
equilibrium (violating Theorem 3 Item 3). -/
theorem alg_init_literal_counterexample :
    ∃ M : ArcticAuction (Fin 1) (Fin 1),
      M.IsNonDegenerate ∧
      let p : Fin 1 → ℝ := fun _ => (M.budget 0) / (Fintype.card (Fin 1) : ℝ)
      M.mbpb p 0 < 1 ∧
      ¬ M.IsEquilibrium (fun _ _ => 1) (fun _ => 0) p := by
  let M : ArcticAuction (Fin 1) (Fin 1) :=
    { budget := fun _ => 10
      budget_nonneg := fun _ => by norm_num
      utility := fun _ _ => 1
      utility_nonneg := fun _ _ => by norm_num }
  have hnd : M.IsNonDegenerate :=
    ⟨fun _ => by norm_num, fun _ => ⟨0, by norm_num⟩, fun _ => ⟨0, by norm_num⟩⟩
  refine ⟨M, hnd, ?_, ?_⟩
  · have hmbpb : M.mbpb (fun _ => (M.budget 0) / (Fintype.card (Fin 1) : ℝ)) 0 = (1 : ℝ) / 10 := by
      rw [ArcticAuction.mbpb_of_nonempty]
      simp [M, ArcticAuction.bangPerBuck_eq]
    rw [hmbpb]; norm_num
  · intro heq
    have hopt := (heq.buyer_opt 0).2 (fun _ => 0) 10
      ⟨fun _ => le_rfl, by norm_num, by
        simp [ArcticAuction.bundleWorth_eq_sum, M]⟩
    simp only [linearUtility_eq_sum, Fin.sum_univ_one, mul_zero, mul_one, zero_add, add_zero,
      M] at hopt
    norm_num at hopt

end InitCounterexample

/-! ### Algorithm 1 State, Repaired Initialization, Correctness (Theorem 3), and Bounds -/

section AlgStateSection

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Invariant-preserving state `(p, r, active)` of Algorithm 1 on an Arctic Auction `M`. -/
structure AlgState (M : ArcticAuction B G) where
  /-- Current good prices `p_j > 0`. -/
  p : G → ℝ
  /-- Current money returned `r_i ∈ [0, m_i]`. -/
  r : B → ℝ
  /-- Active (non-removed) buyers in `N(p, r)`. -/
  active : Finset B
  /-- Prices remain strictly positive. -/
  price_pos : ∀ j : G, 0 < p j
  /-- Returned money is nonnegative. -/
  ret_nonneg : ∀ i : B, 0 ≤ r i
  /-- Returned money never exceeds budget. -/
  ret_le_budget : ∀ i : B, r i ≤ M.budget i
  /-- Removed buyers have all their money returned. -/
  inactive_full_ret : ∀ i : B, i ∉ active → r i = M.budget i
  /-- Removed buyers have `α_i ≤ 1`. -/
  inactive_mbpb_le_one : ∀ i : B, i ∉ active → M.mbpb p i ≤ 1
  /-- Active buyers have `α_i ≥ 1`. -/
  active_mbpb_ge_one : ∀ i : B, i ∈ active → 1 ≤ M.mbpb p i
  /-- Any active buyer with positive returned money has `α_i = 1`. -/
  ret_pos_mbpb_eq_one : ∀ i : B, i ∈ active → 0 < r i → M.mbpb p i = 1
  /-- Algorithm 1 Invariant: `({s}, G ∪ B ∪ {t})` is a min-cut in `N(p, r)`. -/
  invariant : SatisfiesInvariant p (leftoverMoney M r) (arcticNetEdge M p active)

/-- Shorthand for leftover money `m_i - r_i` of an `AlgState`. -/
def AlgState.capB {M : ArcticAuction B G} (st : AlgState M) : B → ℝ :=
  leftoverMoney M st.r

theorem AlgState.capB_eq_leftover {M : ArcticAuction B G} (st : AlgState M) :
    st.capB = leftoverMoney M st.r := by rfl

theorem AlgState.capB_eq {M : ArcticAuction B G} (st : AlgState M) (i : B) :
    st.capB i = M.budget i - st.r i := by
  rw [AlgState.capB, leftoverMoney_eq]

/-- Shorthand for active equality edges of an `AlgState`. -/
@[expose] def AlgState.edge {M : ArcticAuction B G} (st : AlgState M) : B → G → Prop :=
  arcticNetEdge M st.p st.active

theorem AlgState.edge_iff {M : ArcticAuction B G} (st : AlgState M) (i : B) (j : G) :
    st.edge i j ↔ i ∈ st.active ∧ M.IsMbpbGood st.p i j := Iff.rfl

theorem AlgState.edge_congr {M : ArcticAuction B G} {st₁ st₂ : AlgState M}
    (hp : st₁.p = st₂.p) (ha : st₁.active = st₂.active) : st₁.edge = st₂.edge := by
  ext i j; simp only [AlgState.edge_iff, hp, ha]

theorem AlgState.capB_nonneg {M : ArcticAuction B G} (st : AlgState M) (i : B) :
    0 ≤ st.capB i := by
  rw [AlgState.capB, leftoverMoney_eq]
  linarith [st.ret_le_budget i]

theorem AlgState.price_nonneg {M : ArcticAuction B G} (st : AlgState M) (j : G) :
    0 ≤ st.p j :=
  (st.price_pos j).le

theorem AlgState.mbpb_le_one_of_ret_pos {M : ArcticAuction B G} (st : AlgState M) {i : B}
    (hpos : 0 < st.r i) : M.mbpb st.p i ≤ 1 := by
  by_cases hi : i ∈ st.active
  · exact (st.ret_pos_mbpb_eq_one i hi hpos).le
  · exact st.inactive_mbpb_le_one i hi

/-- **Repaired Initialization (Steps 1–5 of Algorithm 1)**: sets initial price
`p₀ = min(min_i m_i / m, min_i max_j u_{ij}) / 2` (ensuring `α_i ≥ 2 > 1` for every buyer), then
executes Step 4 (`p_j ← max_i (u_{ij} / α_i)` for every zero-degree good `j`), yielding a valid
`AlgState M` with `r = 0`, `active = univ`, and `Φ_init ≤ (∑ m_i)²`. -/
noncomputable def initState {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (hB : Nonempty B) (hG : Nonempty G) : AlgState M := by
  classical
  have hBne : (Finset.univ : Finset B).Nonempty := Finset.univ_nonempty
  have hGne : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  let mMin : ℝ := Finset.univ.inf' hBne M.budget
  have hmMin_pos : 0 < mMin := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hBne M.budget
    simpa [mMin, hi] using hnd.budget_pos i
  let uMax : B → ℝ := fun i => Finset.univ.sup' hGne (M.utility i)
  have huMax_pos : ∀ i : B, 0 < uMax i := fun i => by
    obtain ⟨j, hj⟩ := hnd.buyer_nonsatiated i
    exact hj.trans_le (Finset.le_sup' (f := M.utility i) (Finset.mem_univ j))
  let uMinMax : ℝ := Finset.univ.inf' hBne uMax
  have huMinMax_pos : 0 < uMinMax := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hBne uMax
    simpa [uMinMax, hi] using huMax_pos i
  have hm_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let p₀ : ℝ := min (mMin / (Fintype.card G : ℝ)) uMinMax / 2
  have hp₀_pos : 0 < p₀ := half_pos (lt_min (div_pos hmMin_pos hm_pos) huMinMax_pos)
  let pInit : G → ℝ := fun _ => p₀
  have hα₀_eq : ∀ i : B, M.mbpb pInit i = uMax i / p₀ := by
    intro i
    apply le_antisymm
    · apply M.mbpb_le_of_forall pInit i (div_nonneg (huMax_pos i).le hp₀_pos.le)
      intro j
      rw [M.bangPerBuck_eq]
      exact div_le_div_of_nonneg_right (Finset.le_sup' (f := M.utility i) (Finset.mem_univ j))
        hp₀_pos.le
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hGne (M.utility i)
      have h1 : M.utility i j / p₀ ≤ M.mbpb pInit i := by
        simpa only [pInit, M.bangPerBuck_eq] using M.bangPerBuck_le_mbpb pInit i j
      simpa [uMax, hj] using h1
  have hα₀_ge2 : ∀ i : B, 2 ≤ M.mbpb pInit i := fun i => by
    rw [hα₀_eq i, le_div_iff₀ hp₀_pos]
    have h1 : p₀ ≤ uMinMax / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h2 : uMinMax ≤ uMax i := Finset.inf'_le (f := uMax) (Finset.mem_univ i)
    linarith
  have hα₀_pos : ∀ i : B, 0 < M.mbpb pInit i := fun i => by linarith [hα₀_ge2 i]
  let p₁ : G → ℝ := fun j =>
    if ∃ i : B, M.IsMbpbGood pInit i j then p₀
    else Finset.univ.sup' hBne fun i => M.utility i j / M.mbpb pInit i
  have hp₁_pos : ∀ j : G, 0 < p₁ j := by
    intro j
    dsimp only [p₁]
    split_ifs
    · exact hp₀_pos
    · obtain ⟨i, hi⟩ := hnd.good_desired j
      exact (div_pos hi (hα₀_pos i)).trans_le
        (Finset.le_sup' (f := fun k => M.utility k j / M.mbpb pInit k) (Finset.mem_univ i))
  have hp₁_le_p₀ : ∀ j : G, p₁ j ≤ p₀ := by
    intro j
    dsimp only [p₁]
    split_ifs
    · exact le_rfl
    · rw [Finset.sup'_le_iff]
      intro i _
      have h1 : M.utility i j / p₀ ≤ M.mbpb pInit i := by
        simpa only [pInit, M.bangPerBuck_eq] using M.bangPerBuck_le_mbpb pInit i j
      exact (div_le_iff₀ (hα₀_pos i)).mpr
        (by have := (div_le_iff₀ hp₀_pos).mp h1; linarith)
  have hmbpb₁ : ∀ i : B, M.mbpb p₁ i = M.mbpb pInit i := by
    intro i
    apply le_antisymm
    · apply M.mbpb_le_of_forall p₁ i (hα₀_pos i).le
      intro j
      rw [M.bangPerBuck_eq, div_le_iff₀ (hp₁_pos j)]
      dsimp only [p₁]
      split_ifs
      · have h1 : M.utility i j / p₀ ≤ M.mbpb pInit i := by
          simpa only [pInit, M.bangPerBuck_eq] using M.bangPerBuck_le_mbpb pInit i j
        have := (div_le_iff₀ hp₀_pos).mp h1
        linarith
      · have hsup : M.utility i j / M.mbpb pInit i ≤
            Finset.univ.sup' hBne (fun k => M.utility k j / M.mbpb pInit k) :=
          Finset.le_sup' (f := fun k => M.utility k j / M.mbpb pInit k) (Finset.mem_univ i)
        have := (div_le_iff₀ (hα₀_pos i)).mp hsup
        linarith
    · obtain ⟨j, hj⟩ := @ArcticAuction.exists_mbpb_good _ _ _ hG M pInit i
      have hp₁j : p₁ j = p₀ := ite_eq_left ⟨i, hj⟩
      have h1 := M.bangPerBuck_le_mbpb p₁ i j
      rw [M.bangPerBuck_eq, hp₁j] at h1
      rw [← hj, M.bangPerBuck_eq]
      exact h1
  have hdeg : ∀ j : G, ∃ i : B, M.IsMbpbGood p₁ i j := by
    intro j
    by_cases hex : ∃ i : B, M.IsMbpbGood pInit i j
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      have hp₁j : p₁ j = p₀ := ite_eq_left ⟨i, hi⟩
      rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq, hp₁j, hmbpb₁ i]
      simpa only [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq, pInit] using hi
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hBne
        (fun k => M.utility k j / M.mbpb pInit k)
      have hp₁j : p₁ j = M.utility i j / M.mbpb pInit i := by
        simpa [p₁, hex] using hi
      refine ⟨i, ?_⟩
      rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq, hp₁j, hmbpb₁ i]
      have hpos_p1 := hp₁_pos j
      rw [hp₁j] at hpos_p1
      have hu_ne : M.utility i j ≠ 0 := fun h => by simp [h] at hpos_p1
      field_simp [hu_ne, (hα₀_pos i).ne']
  have hinv : SatisfiesInvariant p₁ (leftoverMoney M 0) (arcticNetEdge M p₁ Finset.univ) := by
    intro S
    rw [worthG_eq_sum, worthB_eq_sum]
    rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀S⟩
    · simp only [Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ => by simp [leftoverMoney_eq, M.budget_nonneg i]
    · obtain ⟨i₀, hi₀⟩ := hdeg j₀
      have hi₀_mem : i₀ ∈ neighborG (arcticNetEdge M p₁ Finset.univ) S :=
        mem_neighborG.mpr ⟨j₀, hj₀S, Finset.mem_univ i₀, hi₀⟩
      have h1 : ∑ j ∈ S, p₁ j ≤ (S.card : ℝ) * p₀ := by
        calc ∑ j ∈ S, p₁ j ≤ ∑ _j ∈ S, p₀ := Finset.sum_le_sum fun j _ => hp₁_le_p₀ j
          _ = (S.card : ℝ) * p₀ := by simp
      have h2 : (S.card : ℝ) * p₀ ≤ mMin := by
        have hScard : (S.card : ℝ) ≤ (Fintype.card G : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_univ S)
        have hp₀_le : p₀ ≤ mMin / (Fintype.card G : ℝ) :=
          (half_le_self (lt_min (div_pos hmMin_pos hm_pos) huMinMax_pos).le).trans (min_le_left _ _)
        calc (S.card : ℝ) * p₀ ≤ (Fintype.card G : ℝ) * (mMin / (Fintype.card G : ℝ)) :=
              mul_le_mul hScard hp₀_le hp₀_pos.le hm_pos.le
          _ = mMin := mul_div_cancel₀ mMin hm_pos.ne'
      have h3 : mMin ≤ M.budget i₀ := Finset.inf'_le (f := M.budget) (Finset.mem_univ i₀)
      have h4 : M.budget i₀ ≤ ∑ i ∈ neighborG (arcticNetEdge M p₁ Finset.univ) S,
          leftoverMoney M 0 i := by
        have heq : leftoverMoney M 0 i₀ = M.budget i₀ := by simp [leftoverMoney_eq]
        rw [← heq]
        exact Finset.single_le_sum
          (fun i _ => by simp [leftoverMoney_eq, M.budget_nonneg i]) hi₀_mem
      linarith
  exact
    { p := p₁
      r := 0
      active := Finset.univ
      price_pos := hp₁_pos
      ret_nonneg := fun _ => le_rfl
      ret_le_budget := fun i => M.budget_nonneg i
      inactive_full_ret := fun i hi => absurd (Finset.mem_univ i) hi
      inactive_mbpb_le_one := fun i hi => absurd (Finset.mem_univ i) hi
      active_mbpb_ge_one := fun i _ => by rw [hmbpb₁ i]; linarith [hα₀_ge2 i]
      ret_pos_mbpb_eq_one := fun i _ h => absurd h (by simp)
      invariant := hinv }

theorem initState_r {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (hB : Nonempty B) (hG : Nonempty G) : (initState hnd hB hG).r = 0 := by rfl

theorem initState_active {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (hB : Nonempty B) (hG : Nonempty G) : (initState hnd hB hG).active = Finset.univ := by rfl

theorem initState_p_eq {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (hB : Nonempty B) (hG : Nonempty G) (j : G) :
    let hBne : (Finset.univ : Finset B).Nonempty := Finset.univ_nonempty
    let hGne : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
    let p₀ : ℝ := min (Finset.univ.inf' hBne M.budget / (Fintype.card G : ℝ))
      (Finset.univ.inf' hBne fun i => Finset.univ.sup' hGne (M.utility i)) / 2
    (initState hnd hB hG).p j =
      @ite _ (∃ i : B, M.IsMbpbGood (fun _ => p₀) i j) (Classical.propDecidable _) p₀
        (Finset.univ.sup' hBne fun i => M.utility i j / M.mbpb (fun _ => p₀) i) := by
  dsimp only [initState]
  split_ifs <;> rfl

theorem initState_potential_le {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (hB : Nonempty B) (hG : Nonempty G) {f : G → B → ℝ}
    (hf : IsFeasibleBipFlow (initState hnd hB hG).p (initState hnd hB hG).capB
      (initState hnd hB hG).edge f) :
    potential (initState hnd hB hG).capB f ≤ (∑ i : B, M.budget i) ^ 2 := by
  have hle_m : ∀ i : B, surplus (initState hnd hB hG).capB f i ≤ M.budget i := fun i => by
    rw [surplus_eq_sub_buyerFlow]
    have hbf_nn : 0 ≤ buyerFlow f i := by
      rw [buyerFlow_eq_sum]; exact Finset.sum_nonneg fun j _ => hf.1 j i
    have hcap : (initState hnd hB hG).capB i = M.budget i := by
      simp [AlgState.capB, leftoverMoney_eq, initState]
    linarith
  have hsq_le : potential (initState hnd hB hG).capB f ≤ ∑ i : B, (M.budget i) ^ 2 := by
    rw [potential_eq_sum]
    exact Finset.sum_le_sum fun i _ => by
      have h0 := surplus_nonneg hf i
      nlinarith [hle_m i]
  have hsum_sq : ∑ i : B, (M.budget i) ^ 2 ≤ (∑ i : B, M.budget i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun b _ => M.budget_nonneg b) (Finset.mem_univ i)) (M.budget_nonneg i)
  linarith

/-- **Theorem 3** (`thm.return`): When an `AlgState M` reaches zero potential (`Φ = 0`,
equivalently `({s} ∪ G ∪ B, {t})` is a min-cut), the allocation `x_{ij} = f(j, i) / p_j` and
returned money `s_i = r_i` satisfy all three clauses of Theorem 3 and constitute an Arctic Auction
equilibrium `(x, s, p)`. -/
theorem alg_termination_correctness {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (st : AlgState M) {f : G → B → ℝ} (hf : IsFeasibleBipFlow st.p st.capB st.edge f)
    (hsat : ∀ j : G, goodFlow f j = st.p j) (hpot0 : potential st.capB f = 0) :
    let x : B → G → ℝ := fun i j => f j i / st.p j
    let s : B → ℝ := st.r
    M.IsEquilibrium x s st.p ∧
    (∀ i : B, 1 < M.mbpb st.p i →
      s i = 0 ∧ (∀ j : G, 0 < x i j → M.IsMbpbGood st.p i j) ∧
      expenditure st.p (x i) = M.budget i) ∧
    (∀ i : B, M.mbpb st.p i = 1 →
      (∀ j : G, 0 < x i j → M.IsMbpbGood st.p i j) ∧
      ArcticAuction.bundleWorth st.p (x i) (s i) = M.budget i) ∧
    (∀ i : B, M.mbpb st.p i < 1 → s i = M.budget i ∧ ∀ j : G, x i j = 0) := by
  intro x s
  have hsurp0 : ∀ i : B, surplus st.capB f i = 0 := fun i => by
    rw [potential_eq_sum] at hpot0
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hpot0 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  have hbf_eq : ∀ i : B, buyerFlow f i = M.budget i - st.r i := fun i => by
    have h := hsurp0 i
    rw [surplus_eq_sub_buyerFlow, AlgState.capB, leftoverMoney_eq] at h
    linarith
  have hx_nn : ∀ i j, 0 ≤ x i j := fun i j => div_nonneg (hf.1 j i) (st.price_pos j).le
  have hs_nn : ∀ i, 0 ≤ s i := st.ret_nonneg
  have hgoods : ∀ j : G, ∑ i : B, x i j = 1 := fun j => by
    simp only [x, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← goodFlow_eq_sum, hsat j, mul_inv_cancel₀ (st.price_pos j).ne']
  have hexp : ∀ i : B, expenditure st.p (x i) = M.budget i - st.r i := fun i => by
    rw [expenditure_eq_sum, ← hbf_eq i, buyerFlow_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [x]
    exact mul_div_cancel₀ (f j i) (st.price_pos j).ne'
  have hworth : ∀ i : B, ArcticAuction.bundleWorth st.p (x i) (s i) = M.budget i := fun i => by
    rw [ArcticAuction.bundleWorth_eq_add, hexp i]
    dsimp only [s]; ring
  have hmbpb_of_pos : ∀ i j, 0 < x i j → i ∈ st.active ∧ M.IsMbpbGood st.p i j := by
    intro i j hxij
    have hfpos : 0 < f j i := (div_pos_iff_of_pos_right (st.price_pos j)).mp hxij
    by_contra hnot
    linarith [hf.2.1 j i hnot]
  have hU_eq : ∀ i : B, M.totalUtility x s i = max (M.mbpb st.p i) 1 * M.budget i := by
    intro i
    have hgoodsU : M.goodsUtility x i = M.mbpb st.p i * expenditure st.p (x i) := by
      rw [ArcticAuction.goodsUtility_eq_sum, expenditure_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (hx_nn i j).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hmj := (hmbpb_of_pos i j hpos).2
        rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmj
        have : M.utility i j = M.mbpb st.p i * st.p j :=
          (div_eq_iff (st.price_pos j).ne').mp hmj
        rw [this]; ring
    rw [ArcticAuction.totalUtility_eq_add, hgoodsU, hexp i]
    by_cases hgt : 1 < M.mbpb st.p i
    · have hi_act : i ∈ st.active := by
        by_contra hnot; linarith [st.inactive_mbpb_le_one i hnot]
      have hri : st.r i = 0 := by
        by_contra hne
        have hpos : 0 < st.r i := lt_of_le_of_ne (st.ret_nonneg i) (Ne.symm hne)
        linarith [st.ret_pos_mbpb_eq_one i hi_act hpos]
      rw [max_eq_left hgt.le]
      simp [s, hri]
    · push Not at hgt
      rw [max_eq_right hgt, one_mul]
      rcases hgt.eq_or_lt with h1 | hlt
      · rw [h1]; dsimp only [s]; ring
      · have hi_not : i ∉ st.active := fun h => by linarith [st.active_mbpb_ge_one i h]
        have hri : st.r i = M.budget i := st.inactive_full_ret i hi_not
        simp [s, hri]
  have hU_pos : ∀ i : B, 0 < M.totalUtility x s i := fun i => by
    rw [hU_eq i]
    exact mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (hnd.budget_pos i)
  have hkkt : M.IsArcticKKT x s st.p 1 := by
    refine ⟨⟨⟨hx_nn, hs_nn, fun j => (hgoods j).le⟩, hU_pos⟩, st.price_nonneg,
      fun j _ => hgoods j, le_rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [hU_eq i]
      have h1 : M.utility i j / st.p j ≤ max (M.mbpb st.p i) 1 := by
        rw [← M.bangPerBuck_eq]
        exact (M.bangPerBuck_le_mbpb st.p i j).trans (le_max_left _ _)
      have h2 := (div_le_iff₀ (st.price_pos j)).mp h1
      have h3 := mul_le_mul_of_nonneg_left h2 (M.budget_nonneg i)
      linarith
    · intro i j hxij
      obtain ⟨hi_act, hmj⟩ := hmbpb_of_pos i j hxij
      have hge1 : 1 ≤ M.mbpb st.p i := st.active_mbpb_ge_one i hi_act
      rw [hU_eq i, max_eq_left hge1]
      rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmj
      have : M.utility i j = M.mbpb st.p i * st.p j :=
        (div_eq_iff (st.price_pos j).ne').mp hmj
      rw [this]; ring
    · intro i
      rw [div_le_one (hU_pos i), hU_eq i]
      nlinarith [le_max_right (M.mbpb st.p i) 1, M.budget_nonneg i]
    · intro i hsi
      have hle1 : M.mbpb st.p i ≤ 1 := st.mbpb_le_one_of_ret_pos hsi
      rw [hU_eq i, max_eq_right hle1, one_mul, div_self (hnd.budget_pos i).ne']
  have heq : M.IsEquilibrium x s st.p := hkkt.isEquilibrium hnd.budget_pos hnd.good_desired
  refine ⟨heq, ?_, ?_, ?_⟩
  · intro i hgt
    have hi_act : i ∈ st.active := by
      by_contra hnot; linarith [st.inactive_mbpb_le_one i hnot]
    have hri : st.r i = 0 := by
      by_contra hne
      have hpos : 0 < st.r i := lt_of_le_of_ne (st.ret_nonneg i) (Ne.symm hne)
      linarith [st.ret_pos_mbpb_eq_one i hi_act hpos]
    exact ⟨hri, fun j hxij => (hmbpb_of_pos i j hxij).2, by rw [hexp i, hri, sub_zero]⟩
  · intro i _
    exact ⟨fun j hxij => (hmbpb_of_pos i j hxij).2, hworth i⟩
  · intro i hlt
    have hi_not : i ∉ st.active := fun h => by linarith [st.active_mbpb_ge_one i h]
    have hri : st.r i = M.budget i := st.inactive_full_ret i hi_not
    refine ⟨hri, fun j => ?_⟩
    have hf0 : f j i = 0 := hf.2.1 j i fun h => hi_not h.1
    simp [x, hf0]

/-- **Equilibrium price upper bound**: at every `AlgState M`, current prices are weakly bounded
above by equilibrium prices (`st.p j ≤ p* j`). -/
theorem AlgState.price_le_equilibrium {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (st : AlgState M) {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar) (j₀ : G) :
    st.p j₀ ≤ pStar j₀ := by
  classical
  have hGne : (Finset.univ : Finset G).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  set ρ : ℝ := Finset.univ.sup' hGne fun j => st.p j / pStar j
  have hρ_le : ∀ j : G, st.p j / pStar j ≤ ρ := fun j =>
    Finset.le_sup' (f := fun k => st.p k / pStar k) (Finset.mem_univ j)
  suffices hρ1 : ρ ≤ 1 by
    have h1 := (hρ_le j₀).trans hρ1
    exact (div_le_one (heq.price_pos j₀)).mp h1
  by_contra hρ_gt
  push Not at hρ_gt
  let S : Finset G := Finset.univ.filter fun j => st.p j / pStar j = ρ
  have hS_ne : S.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hGne fun k => st.p k / pStar k
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  let T : Finset B := neighborG st.edge S
  have hfacts := heq.facts hnd.budget_pos
  have hx_nn : ∀ i j, 0 ≤ xStar i j := fun i => (heq.buyer_opt i).1.1
  -- Every `i ∈ T` has `α_i(p*) > 1` (hence `s*_i = 0`) and buys ONLY goods in `S` at equilibrium.
  have hT_prop : ∀ i ∈ T, sStar i = 0 ∧ ∀ k ∉ S, xStar i k = 0 := by
    intro i hiT
    obtain ⟨j, hjS, hi_act, hmbpb_ij⟩ := mem_neighborG.mp hiT
    have hj_eq : st.p j = ρ * pStar j :=
      (div_eq_iff (heq.price_pos j).ne').mp (Finset.mem_filter.mp hjS).2
    have hα_ge1 : 1 ≤ M.mbpb st.p i := st.active_mbpb_ge_one i hi_act
    have hbpb_j : M.utility i j / pStar j = ρ * M.mbpb st.p i := by
      rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmbpb_ij
      have hu : M.utility i j = M.mbpb st.p i * st.p j :=
        (div_eq_iff (st.price_pos j).ne').mp hmbpb_ij
      rw [hu, hj_eq]
      field_simp [(heq.price_pos j).ne']
    have hαStar_ge : ρ * M.mbpb st.p i ≤ M.mbpb pStar i := by
      rw [← hbpb_j, ← M.bangPerBuck_eq]
      exact M.bangPerBuck_le_mbpb pStar i j
    have hαStar_gt1 : 1 < M.mbpb pStar i := by nlinarith
    have hs0 : sStar i = 0 := by
      by_contra hne
      have hpos : 0 < sStar i := lt_of_le_of_ne (heq.buyer_opt i).1.2.1 (Ne.symm hne)
      by_cases hex : ∃ g : G, 0 < xStar i g
      · linarith [(hfacts.2.1 i hpos hex).1]
      · push Not at hex
        have hx0 : ∀ g, xStar i g = 0 := fun g => le_antisymm (hex g) (hx_nn i g)
        linarith [(hfacts.2.2 i hx0).2]
    refine ⟨hs0, fun k hkS => ?_⟩
    by_contra hne
    have hxk_pos : 0 < xStar i k := lt_of_le_of_ne (hx_nn i k) (Ne.symm hne)
    have hmk := (hfacts.1 i k hxk_pos).1
    have hge1_k := (hfacts.1 i k hxk_pos).2.2
    rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmk
    have hu_k_pos : 0 < M.utility i k := by
      have : 1 ≤ M.utility i k / pStar k := by rw [hmk]; exact hge1_k
      have := (le_div_iff₀ (heq.price_pos k)).mp this
      linarith [heq.price_pos k]
    have hlt_ρ : st.p k / pStar k < ρ :=
      lt_of_le_of_ne (hρ_le k) fun h => hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    have hpk_lt : st.p k < ρ * pStar k := (div_lt_iff₀ (heq.price_pos k)).mp hlt_ρ
    have h1 : M.utility i k / st.p k ≤ M.mbpb st.p i := by
      rw [← M.bangPerBuck_eq]; exact M.bangPerBuck_le_mbpb st.p i k
    have h2 : M.utility i k ≤ M.mbpb st.p i * st.p k := (div_le_iff₀ (st.price_pos k)).mp h1
    have h3 : M.utility i k < ρ * M.mbpb st.p i * pStar k := by nlinarith
    have h4 : M.utility i k / pStar k < ρ * M.mbpb st.p i :=
      (div_lt_iff₀ (heq.price_pos k)).mpr (by linarith)
    linarith
  have hsum_T : worthB st.capB T ≤ ∑ j ∈ S, pStar j := by
    rw [worthB_eq_sum]
    calc ∑ i ∈ T, st.capB i
        ≤ ∑ i ∈ T, M.budget i := Finset.sum_le_sum fun i _ => by
          rw [AlgState.capB, leftoverMoney_eq]; linarith [st.ret_nonneg i]
      _ = ∑ i ∈ T, ∑ j ∈ S, pStar j * xStar i j := by
          refine Finset.sum_congr rfl fun i hiT => ?_
          have hm := heq.money_clear i
          rw [ArcticAuction.bundleWorth_eq_sum, (hT_prop i hiT).1, add_zero] at hm
          rw [← hm]
          exact (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS => by
            simp [(hT_prop i hiT).2 k hkS]).symm
      _ = ∑ j ∈ S, pStar j * ∑ i ∈ T, xStar i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j ∈ S, pStar j * ∑ i : B, xStar i j := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun i _ _ => hx_nn i j)
            (heq.price_pos j).le
      _ = ∑ j ∈ S, pStar j := by simp [heq.goods_clear]
  have hS_worth : worthG st.p S = ρ * ∑ j ∈ S, pStar j := by
    rw [worthG_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hjS =>
      (div_eq_iff (heq.price_pos j).ne').mp (Finset.mem_filter.mp hjS).2
  have hS_pos : 0 < ∑ j ∈ S, pStar j :=
    Finset.sum_pos (fun j _ => heq.price_pos j) hS_ne
  have hinv := st.invariant S
  change worthG st.p S ≤ worthB st.capB T at hinv
  nlinarith

/-- **Equilibrium total-return upper bound**: at every `AlgState M`, total returned money never
exceeds equilibrium total returned money (`∑ st.r i ≤ ∑ s* i`). -/
theorem AlgState.sum_ret_le_equilibrium {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (st : AlgState M) {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar) :
    ∑ i : B, st.r i ≤ ∑ i : B, sStar i := by
  classical
  have hle_p : ∀ j : G, st.p j ≤ pStar j := st.price_le_equilibrium hnd heq
  have hfacts := heq.facts hnd.budget_pos
  have hx_nn : ∀ i j, 0 ≤ xStar i j := fun i => (heq.buyer_opt i).1.1
  let Seq : Finset G := Finset.univ.filter fun j => st.p j = pStar j
  let T : Finset B := neighborG st.edge Seq
  let R : Finset B := Finset.univ.filter fun i => 0 < st.r i
  -- No buyer in `T ∪ R` buys any good outside `Seq` at equilibrium.
  have hx0_out : ∀ i ∈ T ∪ R, ∀ k ∉ Seq, xStar i k = 0 := by
    intro i hi k hk
    have hpk_lt : st.p k < pStar k :=
      lt_of_le_of_ne (hle_p k) fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    by_contra hne
    have hxk_pos : 0 < xStar i k := lt_of_le_of_ne (hx_nn i k) (Ne.symm hne)
    have hmk := (hfacts.1 i k hxk_pos).1
    have hge1_k := (hfacts.1 i k hxk_pos).2.2
    rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmk
    have hu_pos : 0 < M.utility i k := by
      have : 1 ≤ M.utility i k / pStar k := by rw [hmk]; exact hge1_k
      have := (le_div_iff₀ (heq.price_pos k)).mp this
      linarith [heq.price_pos k]
    rcases Finset.mem_union.mp hi with hiT | hiR
    · obtain ⟨j, hjSeq, _, hmj⟩ := mem_neighborG.mp hiT
      have hpj : st.p j = pStar j := (Finset.mem_filter.mp hjSeq).2
      have h1 : M.utility i k / pStar k < M.utility i k / st.p k :=
        div_lt_div_of_pos_left hu_pos (st.price_pos k) hpk_lt
      have h2 : M.utility i k / st.p k ≤ M.utility i j / st.p j := by
        rw [← M.bangPerBuck_eq, ← M.bangPerBuck_eq, hmj]
        exact M.bangPerBuck_le_mbpb st.p i k
      have h3 : M.utility i j / pStar j ≤ M.mbpb pStar i := by
        rw [← M.bangPerBuck_eq]; exact M.bangPerBuck_le_mbpb pStar i j
      rw [hpj] at h2
      linarith
    · have hri_pos : 0 < st.r i := (Finset.mem_filter.mp hiR).2
      have hle1 : M.mbpb st.p i ≤ 1 := st.mbpb_le_one_of_ret_pos hri_pos
      have h1 : M.utility i k / st.p k ≤ 1 := by
        rw [← M.bangPerBuck_eq]; exact (M.bangPerBuck_le_mbpb st.p i k).trans hle1
      have h2 : M.utility i k / pStar k < M.utility i k / st.p k :=
        div_lt_div_of_pos_left hu_pos (st.price_pos k) hpk_lt
      linarith
  have hpart1 : ∑ j ∈ Seq, pStar j ≤ worthB st.capB T := by
    have heqS : ∑ j ∈ Seq, pStar j = worthG st.p Seq := by
      rw [worthG_eq_sum]
      exact Finset.sum_congr rfl fun j hj => ((Finset.mem_filter.mp hj).2).symm
    rw [heqS]
    exact st.invariant Seq
  have hpart2 : ∑ k ∈ Finset.univ \ Seq, pStar k ≤ worthB st.capB (Finset.univ \ (T ∪ R)) := by
    rw [worthB_eq_sum]
    calc ∑ k ∈ Finset.univ \ Seq, pStar k
        = ∑ k ∈ Finset.univ \ Seq, pStar k * ∑ i ∈ Finset.univ \ (T ∪ R), xStar i k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkNot : k ∉ Seq := (Finset.mem_sdiff.mp hk).2
          have hclear : ∑ i ∈ Finset.univ \ (T ∪ R), xStar i k = 1 := by
            rw [← heq.goods_clear k]
            exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
              hx0_out i (by
                by_contra hnot
                exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)) k hkNot
          rw [hclear, mul_one]
      _ = ∑ i ∈ Finset.univ \ (T ∪ R), ∑ k ∈ Finset.univ \ Seq, pStar k * xStar i k := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.univ \ (T ∪ R), M.budget i := Finset.sum_le_sum fun i _ => by
          have hm := heq.money_clear i
          rw [ArcticAuction.bundleWorth_eq_sum] at hm
          have hsub : ∑ k ∈ Finset.univ \ Seq, pStar k * xStar i k ≤
              ∑ k : G, pStar k * xStar i k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
              mul_nonneg (heq.price_pos k).le (hx_nn i k)
          linarith [(heq.buyer_opt i).1.2.1]
      _ = ∑ i ∈ Finset.univ \ (T ∪ R), st.capB i := Finset.sum_congr rfl fun i hi => by
          have hiR : i ∉ R := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right T h)
          have hri0 : st.r i = 0 := le_antisymm (by
            by_contra hpos; push Not at hpos
            exact hiR (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (st.ret_nonneg i)
          simp [AlgState.capB, leftoverMoney_eq, hri0]
  have hdisj : Disjoint T (Finset.univ \ (T ∪ R)) :=
    Finset.disjoint_left.mpr fun i hiT hi2 =>
      (Finset.mem_sdiff.mp hi2).2 (Finset.mem_union_left R hiT)
  have hsum_pStar : ∑ j : G, pStar j ≤ ∑ i : B, st.capB i := by
    have hsplitG : (∑ k ∈ Finset.univ \ Seq, pStar k) + ∑ j ∈ Seq, pStar j = ∑ j : G, pStar j :=
      Finset.sum_sdiff (Finset.subset_univ Seq)
    have hsumB : worthB st.capB T + worthB st.capB (Finset.univ \ (T ∪ R)) ≤
        ∑ i : B, st.capB i := by
      simp only [worthB_eq_sum, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        st.capB_nonneg i
    linarith
  have hwalras : (∑ j : G, pStar j) + ∑ i : B, sStar i = ∑ i : B, M.budget i := by
    have h1 : ∑ j : G, pStar j = ∑ j : G, ∑ i : B, pStar j * xStar i j :=
      Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, heq.goods_clear j, mul_one]
    rw [h1, Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← ArcticAuction.bundleWorth_eq_sum]; exact heq.money_clear i
  have hcap_sum : ∑ i : B, st.capB i = (∑ i : B, M.budget i) - ∑ i : B, st.r i := by
    simp [AlgState.capB, leftoverMoney_eq, Finset.sum_sub_distrib]
  linarith

/-- Total equilibrium price gap `∑ (p*_j - st.p_j)` is bounded by total surplus `∑ γ_i(f)`. -/
theorem AlgState.sum_price_gap_le_sum_surplus {M : ArcticAuction B G} (hnd : M.IsNonDegenerate)
    (st : AlgState M) {xStar : B → G → ℝ} {sStar : B → ℝ} {pStar : G → ℝ}
    (heq : M.IsEquilibrium xStar sStar pStar) {f : G → B → ℝ}
    (hsat : ∀ j : G, goodFlow f j = st.p j) :
    ∑ j : G, (pStar j - st.p j) ≤ ∑ i : B, surplus st.capB f i := by
  have hret := st.sum_ret_le_equilibrium hnd heq
  have hwalras : (∑ j : G, pStar j) + ∑ i : B, sStar i = ∑ i : B, M.budget i := by
    have h1 : ∑ j : G, pStar j = ∑ j : G, ∑ i : B, pStar j * xStar i j :=
      Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, heq.goods_clear j, mul_one]
    rw [h1, Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← ArcticAuction.bundleWorth_eq_sum]; exact heq.money_clear i
  have hsurp_sum : ∑ i : B, surplus st.capB f i =
      (∑ i : B, M.budget i) - (∑ i : B, st.r i) - ∑ j : G, st.p j := by
    simp only [surplus_eq_sub_buyerFlow, AlgState.capB, leftoverMoney_eq, Finset.sum_sub_distrib]
    rw [← flowValue_eq_sum_buyerFlow, flowValue_eq_sum_goodFlow,
      Finset.sum_congr rfl fun j _ => hsat j]
  rw [Finset.sum_sub_distrib]
  linarith

end AlgStateSection

/-! ### Price-Raising Step and Potential Helpers -/

section PhaseAnalysis

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Helper: Cauchy–Schwarz on a finite sum `(∑ i, a i)² ≤ card ι * ∑ i, (a i)²`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (a i - a j) ^ 2 =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, a i ^ 2 - (∑ i : ι, a i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Monotonicity of maximum surplus under the Invariant (saturating balanced flow `f`). -/
theorem max_surplus_le_of_feasible_sat {p : G → ℝ} {capB : B → ℝ} {E : B → G → Prop}
    {f g : G → B → ℝ} (hf : IsBalancedFlow p capB E f) (hsat : ∀ j, goodFlow f j = p j)
    (hg : IsFeasibleBipFlow p capB E g) {δ : ℝ} (hδ : ∀ i : B, surplus capB g i ≤ δ) (i₀ : B) :
    surplus capB f i₀ ≤ δ := by
  classical
  by_contra hlt
  push Not at hlt
  set c : ℝ := surplus capB f i₀
  let Ac : Finset B := Finset.univ.filter fun i => c ≤ surplus capB f i
  have hi₀Ac : i₀ ∈ Ac := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  let Rc : G ⊕ B → Prop := fun v =>
    ∃ i ∈ Ac, Relation.ReflTransGen (BipResAdj E f) v (.inr i)
  let Sc : Finset G := Finset.univ.filter fun j => Rc (.inl j)
  have hprop1 := hf.property1
  have hRc_B : ∀ b : B, Rc (.inr b) ↔ b ∈ Ac := by
    intro b
    constructor
    · rintro ⟨i, hiAc, hpath⟩
      have hci : c ≤ surplus capB f i := (Finset.mem_filter.mp hiAc).2
      have hge : surplus capB f i ≤ surplus capB f b := by
        by_contra h; push Not at h; exact hprop1 b i h hpath
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci.trans hge⟩
    · intro hb; exact ⟨b, hb, Relation.ReflTransGen.refl⟩
  have hf_out : ∀ j ∈ Sc, ∀ b ∉ Ac, f j b = 0 := by
    intro j hj b hb
    by_contra hne
    have hpos : 0 < f j b := lt_of_le_of_ne (hf.1.1 j b) (Ne.symm hne)
    obtain ⟨i, hiAc, hpath⟩ := (Finset.mem_filter.mp hj).2
    have hstep : BipResAdj E f (.inr b) (.inl j) := hpos
    exact hb ((hRc_B b).mp ⟨i, hiAc, Relation.ReflTransGen.head hstep hpath⟩)
  have hnoE_in : ∀ j ∉ Sc, ∀ b ∈ Ac, ¬ E b j := fun j hj b hb hE =>
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, Relation.ReflTransGen.single hE⟩)
  have hf_sum : ∑ b ∈ Ac, buyerFlow f b = worthG p Sc := by
    calc ∑ b ∈ Ac, buyerFlow f b
        = ∑ b ∈ Ac, ∑ j ∈ Sc, f j b := by
          refine Finset.sum_congr rfl fun b hb => by
            rw [buyerFlow_eq_sum]
            exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hjSc =>
              hf.1.2.1 j b (hnoE_in j hjSc b hb)).symm
      _ = ∑ j ∈ Sc, ∑ b ∈ Ac, f j b := Finset.sum_comm
      _ = ∑ j ∈ Sc, goodFlow f j := by
          refine Finset.sum_congr rfl fun j hj => by
            rw [goodFlow_eq_sum]
            exact Finset.sum_subset (Finset.subset_univ _) fun b _ hbAc => hf_out j hj b hbAc
      _ = worthG p Sc := by rw [worthG_eq_sum]; exact Finset.sum_congr rfl fun j _ => hsat j
  have hg_sum : ∑ b ∈ Ac, buyerFlow g b ≤ worthG p Sc := by
    calc ∑ b ∈ Ac, buyerFlow g b
        = ∑ b ∈ Ac, ∑ j ∈ Sc, g j b := by
          refine Finset.sum_congr rfl fun b hb => by
            rw [buyerFlow_eq_sum]
            exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hjSc =>
              hg.2.1 j b (hnoE_in j hjSc b hb)).symm
      _ = ∑ j ∈ Sc, ∑ b ∈ Ac, g j b := Finset.sum_comm
      _ ≤ ∑ j ∈ Sc, goodFlow g j := Finset.sum_le_sum fun j _ => by
          rw [goodFlow_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ac) fun b _ _ => hg.1 j b
      _ ≤ worthG p Sc := by rw [worthG_eq_sum]; exact Finset.sum_le_sum fun j _ => hg.2.2.1 j
  have hsum_le : ∑ b ∈ Ac, surplus capB f b ≤ ∑ b ∈ Ac, surplus capB g b := by
    simp only [surplus_eq_sub_buyerFlow, Finset.sum_sub_distrib]; linarith
  have hsum_lt : ∑ b ∈ Ac, surplus capB g b < ∑ b ∈ Ac, surplus capB f b :=
    Finset.sum_lt_sum (fun b hb => (hδ b).trans (hlt.le.trans (Finset.mem_filter.mp hb).2))
      ⟨i₀, hi₀Ac, (hδ i₀).trans_lt hlt⟩
  linarith

/-- Full return of buyer `i₀` (Type II, Step 9(c)(iii)(A)) decreases potential by at least
`(surplus capB f i₀)²` (by zeroing out column `i₀` of `f`). -/
theorem full_return_potential_le [DecidableEq B] {p : G → ℝ} {capB : B → ℝ} {E E' : B → G → Prop}
    {i₀ : B} (hE_sub : ∀ b j, b ≠ i₀ → E b j → E' b j)
    {f f' : G → B → ℝ} (hf : IsFeasibleBipFlow p capB E f)
    (hf' : IsBalancedFlow p (Function.update capB i₀ 0) E' f') :
    potential (Function.update capB i₀ 0) f' ≤ potential capB f - (surplus capB f i₀) ^ 2 := by
  let capB' := Function.update capB i₀ 0
  let h : G → B → ℝ := fun j b => if b = i₀ then 0 else f j b
  have hh_feas : IsFeasibleBipFlow p capB' E' h := by
    refine ⟨fun j b => by dsimp only [h]; split_ifs; exacts [le_rfl, hf.1 j b],
      fun j b hnotE => by
        dsimp only [h]; split_ifs with hb
        · rfl
        · exact hf.2.1 j b fun hE => hnotE (hE_sub b j hb hE),
      fun j => by
        have hfj := hf.2.2.1 j
        rw [goodFlow_eq_sum] at hfj ⊢
        exact (Finset.sum_le_sum fun b _ => by
          dsimp only [h]; split_ifs; exacts [hf.1 j b, le_rfl]).trans hfj,
      fun b => ?_⟩
    by_cases hb : b = i₀
    · subst hb; simp [buyerFlow_eq_sum, h, capB']
    · have : buyerFlow h b = buyerFlow f b := by simp [buyerFlow_eq_sum, h, hb]
      simp [capB', hb, this, hf.2.2.2 b]
  have hpot_h : potential capB' h = potential capB f - (surplus capB f i₀) ^ 2 := by
    simp only [potential_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : surplus capB' h i₀ = 0 := by
      simp [surplus_eq_sub_buyerFlow, buyerFlow_eq_sum, h, capB']
    have hrest : ∑ b ∈ Finset.univ.erase i₀, (surplus capB' h b) ^ 2 =
        ∑ b ∈ Finset.univ.erase i₀, (surplus capB f b) ^ 2 :=
      Finset.sum_congr rfl fun b hb => by
        have hne : b ≠ i₀ := (Finset.mem_erase.mp hb).1
        simp [surplus_eq_sub_buyerFlow, buyerFlow_eq_sum, h, capB', hne]
    rw [h0, hrest]; ring
  linarith [hf'.2 h hh_feas]

/-- One price-raising event during an iteration of Algorithm 1 starting from `(st, f, I)`:
prices of `J = Γ(I)` scale by `θ ≥ 1`, zero-degree buyers hitting `α_i < 1` are removed,
`f` remains feasible in the new network, and the Invariant is preserved. -/
theorem price_raise_step [DecidableEq G] {M : ArcticAuction B G} (st : AlgState M)
    {f : G → B → ℝ} (hf : IsBalancedFlow st.p st.capB st.edge f)
    (I : Finset B) (hI_ne : I.Nonempty) (hI_sub : I ⊆ st.active)
    (hno_res : ∀ b ∉ I, ∀ i ∈ I, ¬ Relation.ReflTransGen (BipResAdj st.edge f) (.inr b) (.inr i)) :
    let J := neighborB st.edge I
    ∃ (θ : ℝ) (st' : AlgState M),
      1 ≤ θ ∧
      st'.p = (fun j => if j ∈ J then θ * st.p j else st.p j) ∧
      st'.active ⊆ st.active ∧ I ⊆ st'.active ∧
      (∀ i ∈ st'.active, st'.r i = st.r i) ∧
      (∀ i ∈ I, ∀ j : G, st.edge i j → M.IsMbpbGood st'.p i j) ∧
      (∀ U ⊆ J, worthG st'.p U ≤
        worthB st'.capB (neighborG (fun i j => i ∈ I ∧ st.edge i j) U)) ∧
      IsFeasibleBipFlow st'.p st'.capB st'.edge f ∧
      potential st'.capB f ≤ potential st.capB f ∧
      ( (1 < θ ∧ ∃ i ∈ I, ∃ j ∉ J, M.IsMbpbGood st'.p i j) ∨
        (∃ S ⊆ J, S.Nonempty ∧
          worthG st'.p S = worthB st'.capB (neighborG (fun i j => i ∈ I ∧ st.edge i j) S)) ∨
        (∃ i ∈ I, M.mbpb st'.p i = 1) ) := by
  classical
  intro J
  have hsat : ∀ j : G, goodFlow f j = st.p j := fun j =>
    hf.isMaxFlow.goodFlow_eq st.price_nonneg st.capB_nonneg st.invariant j
  -- Every `i ∈ I` has an mbpb good (`G` is nonempty since `1 ≤ α_i`), hence `J` is nonempty.
  have hGne : Nonempty G := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨i, hiI⟩ := hI_ne
    have h0 : M.mbpb st.p i ≤ 0 := M.mbpb_le_of_forall st.p i le_rfl fun j => isEmptyElim j
    linarith [st.active_mbpb_ge_one i (hI_sub hiI)]
  have hI_has_J : ∀ i ∈ I, ∃ j ∈ J, st.edge i j := by
    intro i hiI
    obtain ⟨j, hj⟩ := @ArcticAuction.exists_mbpb_good _ _ _ hGne M st.p i
    have hE : st.edge i j := ⟨hI_sub hiI, hj⟩
    exact ⟨j, mem_neighborB.mpr ⟨i, hiI, hE⟩, hE⟩
  have hJ_ne : J.Nonempty := by
    obtain ⟨i, hiI⟩ := hI_ne
    obtain ⟨j, hjJ, _⟩ := hI_has_J i hiI
    exact ⟨j, hjJ⟩
  -- `f` sends zero flow from `J` to `B \ I` and zero flow from `G \ J` to `I`.
  have hf_J_out : ∀ j ∈ J, ∀ b ∉ I, f j b = 0 := fun j hj b hb =>
    flow_zero_from_neighborB_of_no_resPath hf.1 I hno_res hj hb
  have hf_notJ_in : ∀ j ∉ J, ∀ i ∈ I, f j i = 0 := fun j hj i hi =>
    hf.1.2.1 j i fun hE => hj (mem_neighborB.mpr ⟨i, hi, hE⟩)
  -- Restricted edge relation on `I × J`.
  let E_I : B → G → Prop := fun i j => i ∈ I ∧ st.edge i j
  -- Threshold 1: tight set in `(I, J)`.
  let nonemptySubJ : Finset (Finset G) := J.powerset.filter Finset.Nonempty
  have hSubJ_ne : nonemptySubJ.Nonempty :=
    ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self J, hJ_ne⟩⟩
  have hS_ratio_ge1 : ∀ S ∈ nonemptySubJ,
      1 ≤ worthB st.capB (neighborG E_I S) / worthG st.p S := by
    intro S hS
    obtain ⟨hSJ, hSne⟩ := Finset.mem_filter.mp hS
    have hSJ' : S ⊆ J := Finset.mem_powerset.mp hSJ
    have hwS_pos : 0 < worthG st.p S := by
      rw [worthG_eq_sum]; exact Finset.sum_pos (fun j _ => st.price_pos j) hSne
    rw [one_le_div hwS_pos, worthG_eq_sum, worthB_eq_sum]
    calc ∑ j ∈ S, st.p j
        = ∑ j ∈ S, goodFlow f j := Finset.sum_congr rfl fun j _ => (hsat j).symm
      _ = ∑ j ∈ S, ∑ i ∈ neighborG E_I S, f j i := by
          refine Finset.sum_congr rfl fun j hjS => by
            rw [goodFlow_eq_sum]
            refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
            by_cases hiI : i ∈ I
            · exact hf.1.2.1 j i fun hE => hi (mem_neighborG.mpr ⟨j, hjS, hiI, hE⟩)
            · exact hf_J_out j (hSJ' hjS) i hiI
      _ = ∑ i ∈ neighborG E_I S, ∑ j ∈ S, f j i := Finset.sum_comm
      _ ≤ ∑ i ∈ neighborG E_I S, buyerFlow f i := Finset.sum_le_sum fun i _ => by
          rw [buyerFlow_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hf.1.1 j i
      _ ≤ ∑ i ∈ neighborG E_I S, st.capB i := Finset.sum_le_sum fun i _ => hf.1.2.2.2 i
  set θ_tight : ℝ := nonemptySubJ.inf' hSubJ_ne fun S =>
    worthB st.capB (neighborG E_I S) / worthG st.p S
  have hθ_tight_ge1 : 1 ≤ θ_tight :=
    (Finset.le_inf'_iff hSubJ_ne _).mpr hS_ratio_ge1
  -- Threshold 2: `α_i` reaches `1` for some `i ∈ I`.
  set θ_ret : ℝ := I.inf' hI_ne fun i => M.mbpb st.p i
  have hθ_ret_ge1 : 1 ≤ θ_ret :=
    (Finset.le_inf'_iff hI_ne _).mpr fun i hi => st.active_mbpb_ge_one i (hI_sub hi)
  -- Threshold 3: new mbpb edge `(i, j)` with `i ∈ I`, `j ∉ J`, `u_{ij} > 0`.
  let candPairs : Finset (B × G) :=
    (I ×ˢ (Finset.univ \ J)).filter fun p => 0 < M.utility p.1 p.2
  let θ_edge : ℝ :=
    if hne : candPairs.Nonempty then
      candPairs.inf' hne fun p => M.mbpb st.p p.1 * st.p p.2 / M.utility p.1 p.2
    else max θ_tight θ_ret + 1
  have hθ_edge_gt1 : 1 < θ_edge := by
    dsimp only [θ_edge]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro ⟨i, j⟩ hp
      have hp' := Finset.mem_filter.mp hp
      have hij := Finset.mem_product.mp hp'.1
      have hiI : i ∈ I := hij.1
      have hjNotJ : j ∉ J := (Finset.mem_sdiff.mp hij.2).2
      have hu_pos : 0 < M.utility i j := hp'.2
      have hlt : M.utility i j / st.p j < M.mbpb st.p i := by
        have hle : M.utility i j / st.p j ≤ M.mbpb st.p i := by
          rw [← M.bangPerBuck_eq]; exact M.bangPerBuck_le_mbpb st.p i j
        refine lt_of_le_of_ne hle fun heq => hjNotJ ?_
        exact mem_neighborB.mpr ⟨i, hiI, hI_sub hiI, by
          rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq]; exact heq⟩
      rw [one_lt_div hu_pos]
      exact (div_lt_iff₀ (st.price_pos j)).mp hlt
    · linarith [le_max_left θ_tight θ_ret]
  set θ : ℝ := min θ_tight (min θ_ret θ_edge)
  have hθ_ge1 : 1 ≤ θ := le_min hθ_tight_ge1 (le_min hθ_ret_ge1 hθ_edge_gt1.le)
  have hθ_pos : 0 < θ := lt_of_lt_of_le one_pos hθ_ge1
  have hθ_tight_le : θ ≤ θ_tight := min_le_left _ _
  have hθ_ret_le : θ ≤ θ_ret := (min_le_right _ _).trans (min_le_left _ _)
  have hθ_edge_le : θ ≤ θ_edge := (min_le_right _ _).trans (min_le_right _ _)
  let p' : G → ℝ := fun j => if j ∈ J then θ * st.p j else st.p j
  have hp'_pos : ∀ j : G, 0 < p' j := fun j => by
    dsimp only [p']; split_ifs; exacts [mul_pos hθ_pos (st.price_pos j), st.price_pos j]
  have hp_le_p' : ∀ j : G, st.p j ≤ p' j := fun j => by
    dsimp only [p']; split_ifs; exacts [by nlinarith [st.price_pos j], le_rfl]
  have hmbpb_le : ∀ i : B, M.mbpb p' i ≤ M.mbpb st.p i := fun i => by
    have hα_nn : 0 ≤ M.mbpb st.p i := by
      obtain ⟨j⟩ := hGne
      exact (div_nonneg (M.utility_nonneg i j) (st.price_pos j).le).trans
        (by rw [← M.bangPerBuck_eq]; exact M.bangPerBuck_le_mbpb st.p i j)
    apply M.mbpb_le_of_forall p' i hα_nn
    intro j
    rw [M.bangPerBuck_eq]
    calc M.utility i j / p' j ≤ M.utility i j / st.p j :=
          div_le_div_of_nonneg_left (M.utility_nonneg i j) (st.price_pos j) (hp_le_p' j)
      _ ≤ M.mbpb st.p i := by rw [← M.bangPerBuck_eq]; exact M.bangPerBuck_le_mbpb st.p i j
  -- For every `i ∈ I`, `M.mbpb p' i = M.mbpb st.p i / θ ≥ 1`, and all old mbpb edges stay mbpb!
  have hmbpb_I : ∀ i ∈ I, M.mbpb p' i = M.mbpb st.p i / θ := by
    intro i hiI
    apply le_antisymm
    · apply M.mbpb_le_of_forall p' i
        (div_nonneg (zero_le_one.trans (st.active_mbpb_ge_one i (hI_sub hiI))) hθ_pos.le)
      intro j
      rw [M.bangPerBuck_eq]
      by_cases hj : j ∈ J
      · dsimp only [p']; rw [ite_eq_left hj, ← div_div, div_right_comm]
        exact div_le_div_of_nonneg_right
          (by rw [← M.bangPerBuck_eq]; exact M.bangPerBuck_le_mbpb st.p i j) hθ_pos.le
      · dsimp only [p']; rw [ite_eq_right hj]
        rcases (M.utility_nonneg i j).eq_or_lt with hu0 | hupos
        · rw [← hu0, zero_div]
          exact div_nonneg (zero_le_one.trans (st.active_mbpb_ge_one i (hI_sub hiI))) hθ_pos.le
        · have hmem : (i, j) ∈ candPairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hiI, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩, hupos⟩
          have hne : candPairs.Nonempty := ⟨(i, j), hmem⟩
          have hle : θ ≤ M.mbpb st.p i * st.p j / M.utility i j := by
            refine hθ_edge_le.trans ?_
            simp only [θ_edge, hne, dite_eq_left]
            exact Finset.inf'_le (f := fun p : B × G => M.mbpb st.p p.1 * st.p p.2 /
              M.utility p.1 p.2) hmem
          have h1 : θ * M.utility i j ≤ M.mbpb st.p i * st.p j := (le_div_iff₀ hupos).mp hle
          rw [div_le_div_iff₀ (st.price_pos j) hθ_pos]
          linarith
    · obtain ⟨j, hjJ, _, hmj⟩ := hI_has_J i hiI
      have h1 := M.bangPerBuck_le_mbpb p' i j
      rw [M.bangPerBuck_eq] at h1
      dsimp only [p'] at h1
      rw [ite_eq_left hjJ, ← div_div, div_right_comm] at h1
      rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmj
      simpa [hmj] using h1
  have hmbpb_I_ge1 : ∀ i ∈ I, 1 ≤ M.mbpb p' i := fun i hiI => by
    rw [hmbpb_I i hiI, one_le_div hθ_pos]
    exact hθ_ret_le.trans (Finset.inf'_le (f := fun b => M.mbpb st.p b) hiI)
  have hI_edge_keep : ∀ i ∈ I, ∀ j : G, st.edge i j → M.IsMbpbGood p' i j := by
    intro i hiI j hE
    have hjJ : j ∈ J := mem_neighborB.mpr ⟨i, hiI, hE⟩
    rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq, hmbpb_I i hiI]
    dsimp only [p']
    rw [ite_eq_left hjJ, ← div_div, div_right_comm]
    have hmj := hE.2
    rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmj
    rw [hmj]
  -- Define `active'` and `r'`: remove `i ∈ st.active` whose `α_i(p') < 1` (necessarily in `Z`).
  let active' : Finset B := st.active.filter fun i => 1 ≤ M.mbpb p' i
  let r' : B → ℝ := fun i => if i ∈ active' then st.r i else M.budget i
  have hact_sub : active' ⊆ st.active := Finset.filter_subset _ _
  have hI_sub_act' : I ⊆ active' := fun i hiI =>
    Finset.mem_filter.mpr ⟨hI_sub hiI, hmbpb_I_ge1 i hiI⟩
  -- Any buyer `i ∉ I` carrying flow from `j ∉ J` keeps `j` mbpb and stays in `active'`.
  have hnotI_keep : ∀ j ∉ J, ∀ i ∉ I, st.edge i j →
      i ∈ active' ∧ M.IsMbpbGood p' i j := by
    intro j hjNotJ i _ hE
    have h1 : M.mbpb st.p i ≤ M.mbpb p' i := by
      have hmj := hE.2
      rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq] at hmj
      have h2 := M.bangPerBuck_le_mbpb p' i j
      rw [M.bangPerBuck_eq] at h2
      dsimp only [p'] at h2
      rw [ite_eq_right hjNotJ, hmj] at h2
      exact h2
    have hmeq : M.mbpb p' i = M.mbpb st.p i := le_antisymm (hmbpb_le i) h1
    refine ⟨Finset.mem_filter.mpr ⟨hE.1, hmeq.symm ▸ st.active_mbpb_ge_one i hE.1⟩, ?_⟩
    rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq, hmeq]
    dsimp only [p']; rw [ite_eq_right hjNotJ, ← M.bangPerBuck_eq]
    exact hE.2
  -- Verify `f` is feasible in `(p', leftoverMoney M r', arcticNetEdge M p' active')`!
  have hf_feas' : IsFeasibleBipFlow p' (leftoverMoney M r') (arcticNetEdge M p' active') f := by
    refine ⟨hf.1.1, fun j i hnotE => ?_, fun j => (hf.1.2.2.1 j).trans (hp_le_p' j), fun i => ?_⟩
    · by_contra hne
      have hE : st.edge i j := by
        by_contra h; exact hne (hf.1.2.1 j i h)
      by_cases hiI : i ∈ I
      · exact hnotE ⟨hI_sub_act' hiI, hI_edge_keep i hiI j hE⟩
      · by_cases hjJ : j ∈ J
        · exact hne (hf_J_out j hjJ i hiI)
        · exact hnotE (hnotI_keep j hjJ i hiI hE)
    · by_cases hi : i ∈ active'
      · have : leftoverMoney M r' i = st.capB i := by
          simp [leftoverMoney_eq, AlgState.capB, r', hi]
        rw [this]; exact hf.1.2.2.2 i
      · have hzero : buyerFlow f i = 0 := by
          rw [buyerFlow_eq_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hiNotI : i ∉ I := fun h => hi (hI_sub_act' h)
          by_cases hjJ : j ∈ J
          · exact hf_J_out j hjJ i hiNotI
          · by_contra hne
            have hE : st.edge i j := by by_contra h; exact hne (hf.1.2.1 j i h)
            exact hi (hnotI_keep j hjJ i hiNotI hE).1
        simp [hzero, leftoverMoney_eq, r', hi]
  -- Potential of `f` can only decrease under `r' ≥ st.r`.
  have hpot_f : potential (leftoverMoney M r') f ≤ potential st.capB f := by
    simp only [potential_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ surplus (leftoverMoney M r') f i := surplus_nonneg hf_feas' i
    have hle : surplus (leftoverMoney M r') f i ≤ surplus st.capB f i := by
      simp only [surplus_eq_sub_buyerFlow, AlgState.capB, leftoverMoney_eq, r']
      split_ifs
      · exact le_rfl
      · linarith [st.ret_le_budget i]
    nlinarith
  -- Prove `SatisfiesInvariant` on `(p', leftoverMoney M r', arcticNetEdge M p' active')`
  -- by gluing a saturating flow `f₁` on `J × I` with `f` on `(G \ J) × (active' \ I)`.
  have hinv' : SatisfiesInvariant p' (leftoverMoney M r') (arcticNetEdge M p' active') := by
    let p_J : G → ℝ := fun j => if j ∈ J then p' j else 0
    let cap_I : B → ℝ := fun i => if i ∈ I then st.capB i else 0
    let E_IJ : B → G → Prop := fun i j => i ∈ I ∧ j ∈ J ∧ st.edge i j
    have hp_J : ∀ j, 0 ≤ p_J j := fun j => by
      dsimp only [p_J]; split_ifs; exacts [(hp'_pos j).le, le_rfl]
    have hcap_I : ∀ i, 0 ≤ cap_I i := fun i => by
      dsimp only [cap_I]; split_ifs; exacts [st.capB_nonneg i, le_rfl]
    have hinv_IJ : SatisfiesInvariant p_J cap_I E_IJ := by
      intro S
      let S₁ : Finset G := S ∩ J
      have hwS : worthG p_J S = θ * worthG st.p S₁ := by
        rw [worthG_eq_sum, worthG_eq_sum, Finset.mul_sum]
        have h1 : ∑ j ∈ S, p_J j = ∑ j ∈ S₁, p' j := by
          rw [← Finset.sum_filter]
          have hfilt : S.filter (· ∈ J) = S₁ := by ext j; simp [S₁]
          rw [hfilt]
        rw [h1]
        exact Finset.sum_congr rfl fun j hj => by
          have hjJ : j ∈ J := (Finset.mem_inter.mp hj).2
          simp [p', hjJ]
      have hnb : neighborG E_I S₁ ⊆ neighborG E_IJ S := fun i hi => by
        obtain ⟨j, hjS₁, hiI, hE⟩ := mem_neighborG.mp hi
        obtain ⟨hjS, hjJ⟩ := Finset.mem_inter.mp hjS₁
        exact mem_neighborG.mpr ⟨j, hjS, hiI, hjJ, hE⟩
      have hwT : worthB st.capB (neighborG E_I S₁) ≤ worthB cap_I (neighborG E_IJ S) := by
        rw [worthB_eq_sum, worthB_eq_sum]
        calc ∑ i ∈ neighborG E_I S₁, st.capB i
            = ∑ i ∈ neighborG E_I S₁, cap_I i := Finset.sum_congr rfl fun i hi => by
              obtain ⟨_, _, hiI, _⟩ := mem_neighborG.mp hi
              simp [cap_I, hiI]
          _ ≤ ∑ i ∈ neighborG E_IJ S, cap_I i :=
              Finset.sum_le_sum_of_subset_of_nonneg hnb fun i _ _ => hcap_I i
      rcases S₁.eq_empty_or_nonempty with hS₁e | hS₁ne
      · rw [hwS, worthG_eq_sum, hS₁e, Finset.sum_empty, mul_zero]
        rw [worthB_eq_sum]; exact Finset.sum_nonneg fun i _ => hcap_I i
      · have hmem : S₁ ∈ nonemptySubJ :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hS₁ne⟩
        have hwS₁_pos : 0 < worthG st.p S₁ := by
          rw [worthG_eq_sum]; exact Finset.sum_pos (fun j _ => st.price_pos j) hS₁ne
        have hle : θ ≤ worthB st.capB (neighborG E_I S₁) / worthG st.p S₁ :=
          hθ_tight_le.trans (Finset.inf'_le (f := fun U =>
            worthB st.capB (neighborG E_I U) / worthG st.p U) hmem)
        have hmul := (le_div_iff₀ hwS₁_pos).mp hle
        linarith
    obtain ⟨f₁, hf₁, hf₁_sat⟩ :=
      (satisfiesInvariant_iff_exists_saturating_flow hp_J hcap_I).mp hinv_IJ
    let fGlue : G → B → ℝ := fun j i => if j ∈ J then f₁ j i else f j i
    refine (satisfiesInvariant_iff_exists_saturating_flow
      (fun j => (hp'_pos j).le) (fun i => by
        rw [leftoverMoney_eq]; dsimp only [r']; split_ifs
        · linarith [st.ret_le_budget i]
        · linarith)).mpr
      ⟨fGlue, ?_, ?_⟩
    · refine ⟨fun j i => by dsimp only [fGlue]; split_ifs; exacts [hf₁.1 j i, hf.1.1 j i],
        fun j i hnotE => ?_, fun j => ?_, fun i => ?_⟩
      · dsimp only [fGlue]
        split_ifs with hjJ
        · exact hf₁.2.1 j i fun ⟨hiI, _, hE⟩ => hnotE ⟨hI_sub_act' hiI, hI_edge_keep i hiI j hE⟩
        · exact hf_feas'.2.1 j i hnotE
      · rw [goodFlow_eq_sum]
        by_cases hjJ : j ∈ J
        · have h1 : (∑ i : B, fGlue j i) = goodFlow f₁ j := by
            rw [goodFlow_eq_sum]; exact Finset.sum_congr rfl fun i _ => by simp [fGlue, hjJ]
          rw [h1, hf₁_sat j]; simp [p_J, hjJ]
        · have h1 : (∑ i : B, fGlue j i) = goodFlow f j := by
            rw [goodFlow_eq_sum]; exact Finset.sum_congr rfl fun i _ => by simp [fGlue, hjJ]
          rw [h1, hsat j]; simp [p', hjJ]
      · rw [buyerFlow_eq_sum]
        by_cases hiI : i ∈ I
        · have h1 : (∑ j : G, fGlue j i) = buyerFlow f₁ i := by
            rw [buyerFlow_eq_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjJ : j ∈ J
            · simp [fGlue, hjJ]
            · have hf10 : f₁ j i = 0 := hf₁.2.1 j i fun h => hjJ h.2.1
              simp [fGlue, hjJ, hf_notJ_in j hjJ i hiI, hf10]
          have hcap_eq : leftoverMoney M r' i = cap_I i := by
            simp [leftoverMoney_eq, AlgState.capB, cap_I, r', hiI, hI_sub_act' hiI]
          rw [h1, hcap_eq]; exact hf₁.2.2.2 i
        · have h1 : (∑ j : G, fGlue j i) = buyerFlow f i := by
            rw [buyerFlow_eq_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjJ : j ∈ J
            · have hf10 : f₁ j i = 0 := hf₁.2.1 j i fun h => hiI h.1
              simp [fGlue, hjJ, hf_J_out j hjJ i hiI, hf10]
            · simp [fGlue, hjJ]
          rw [h1]; exact hf_feas'.2.2.2 i
    · intro j
      rw [goodFlow_eq_sum]
      by_cases hjJ : j ∈ J
      · have h1 : (∑ i : B, fGlue j i) = goodFlow f₁ j := by
          rw [goodFlow_eq_sum]; exact Finset.sum_congr rfl fun i _ => by simp [fGlue, hjJ]
        rw [h1, hf₁_sat j]; simp [p_J, hjJ]
      · have h1 : (∑ i : B, fGlue j i) = goodFlow f j := by
          rw [goodFlow_eq_sum]; exact Finset.sum_congr rfl fun i _ => by simp [fGlue, hjJ]
        rw [h1, hsat j]; simp [p', hjJ]
  -- Assemble `st' : AlgState M`.
  let st' : AlgState M :=
    { p := p'
      r := r'
      active := active'
      price_pos := hp'_pos
      ret_nonneg := fun i => by
        dsimp only [r']; split_ifs; exacts [st.ret_nonneg i, M.budget_nonneg i]
      ret_le_budget := fun i => by dsimp only [r']; split_ifs; exacts [st.ret_le_budget i, le_rfl]
      inactive_full_ret := fun i hi => by simp [r', hi]
      inactive_mbpb_le_one := fun i hi => by
        by_cases hact : i ∈ st.active
        · have hlt : M.mbpb p' i < 1 := by
            by_contra hge; push Not at hge
            exact hi (Finset.mem_filter.mpr ⟨hact, hge⟩)
          exact hlt.le
        · exact (hmbpb_le i).trans (st.inactive_mbpb_le_one i hact)
      active_mbpb_ge_one := fun i hi => (Finset.mem_filter.mp hi).2
      ret_pos_mbpb_eq_one := fun i hi hpos => by
        have hri : r' i = st.r i := ite_eq_left hi
        rw [hri] at hpos
        have h1 : 1 ≤ M.mbpb p' i := (Finset.mem_filter.mp hi).2
        have h2 : M.mbpb p' i ≤ 1 :=
          (hmbpb_le i).trans (st.ret_pos_mbpb_eq_one i (hact_sub hi) hpos).le
        linarith
      invariant := hinv' }
  have hU_inv : ∀ U ⊆ J, worthG st'.p U ≤
      worthB st'.capB (neighborG (fun i j => i ∈ I ∧ st.edge i j) U) := by
    intro U hUJ
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · rw [worthG_eq_sum, Finset.sum_empty, worthB_eq_sum]
      exact Finset.sum_nonneg fun i _ => st'.capB_nonneg i
    · have hmem : U ∈ nonemptySubJ :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUJ, hUne⟩
      have hwU_pos : 0 < worthG st.p U := by
        rw [worthG_eq_sum]; exact Finset.sum_pos (fun j _ => st.price_pos j) hUne
      have hle : θ ≤ worthB st.capB (neighborG E_I U) / worthG st.p U :=
        hθ_tight_le.trans (Finset.inf'_le (f := fun V =>
          worthB st.capB (neighborG E_I V) / worthG st.p V) hmem)
      have hmul := (le_div_iff₀ hwU_pos).mp hle
      have hw_p' : worthG st'.p U = θ * worthG st.p U := by
        rw [worthG_eq_sum, worthG_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by simp [st', p', hUJ hj]
      have hw_T : worthB st'.capB (neighborG E_I U) = worthB st.capB (neighborG E_I U) := by
        rw [worthB_eq_sum, worthB_eq_sum]
        exact Finset.sum_congr rfl fun i hi => by
          obtain ⟨_, _, hiI, _⟩ := mem_neighborG.mp hi
          simp [AlgState.capB, leftoverMoney_eq, st', r', hI_sub_act' hiI]
      change worthG st'.p U ≤ worthB st'.capB (neighborG E_I U)
      linarith
  refine ⟨θ, st', hθ_ge1, rfl, hact_sub, hI_sub_act', fun i hi => ite_eq_left hi,
    hI_edge_keep, hU_inv, hf_feas', hpot_f, ?_⟩
  -- Which of the 3 thresholds achieved `θ = min θ_tight (min θ_ret θ_edge)`?
  rcases min_cases θ_tight (min θ_ret θ_edge) with ⟨hθeq, _⟩ | ⟨hθeq, _⟩
  · -- Tight set in `(I, J)`!
    right; left
    obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_inf' hSubJ_ne
      fun U => worthB st.capB (neighborG E_I U) / worthG st.p U
    obtain ⟨hSJ, hSne⟩ := Finset.mem_filter.mp hSmem
    have hSJ' : S ⊆ J := Finset.mem_powerset.mp hSJ
    have hwS_pos : 0 < worthG st.p S := by
      rw [worthG_eq_sum]; exact Finset.sum_pos (fun j _ => st.price_pos j) hSne
    have hθ_eq_div : θ = worthB st.capB (neighborG E_I S) / worthG st.p S := by
      rw [show θ = θ_tight from hθeq]; exact hSeq
    refine ⟨S, hSJ', hSne, ?_⟩
    have hw_p' : worthG st'.p S = θ * worthG st.p S := by
      rw [worthG_eq_sum, worthG_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by simp [st', p', hSJ' hj]
    have hw_T : worthB st'.capB (neighborG E_I S) = worthB st.capB (neighborG E_I S) := by
      rw [worthB_eq_sum, worthB_eq_sum]
      exact Finset.sum_congr rfl fun i hi => by
        obtain ⟨_, _, hiI, _⟩ := mem_neighborG.mp hi
        simp [AlgState.capB, leftoverMoney_eq, st', r', hI_sub_act' hiI]
    rw [hw_p', hw_T, hθ_eq_div, div_mul_cancel₀ _ hwS_pos.ne']
  · rcases min_cases θ_ret θ_edge with ⟨hθeq2, _⟩ | ⟨hθeq2, hle_ret⟩
    · -- `α_i = 1` for some `i ∈ I`!
      right; right
      obtain ⟨i₀, hi₀I, hi₀eq⟩ := Finset.exists_mem_eq_inf' hI_ne fun i => M.mbpb st.p i
      refine ⟨i₀, hi₀I, ?_⟩
      change M.mbpb p' i₀ = 1
      rw [hmbpb_I i₀ hi₀I, show θ = θ_ret from hθeq.trans hθeq2, ← hi₀eq, div_self]
      linarith [st.active_mbpb_ge_one i₀ (hI_sub hi₀I)]
    · -- New edge from `I` to `G \ J`!
      left
      have hne : candPairs.Nonempty := by
        by_contra hempty
        have h1 : θ_edge = max θ_tight θ_ret + 1 := by simp [θ_edge, hempty]
        linarith [le_max_right θ_tight θ_ret]
      obtain ⟨⟨i₀, j₀⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' hne
        fun p : B × G => M.mbpb st.p p.1 * st.p p.2 / M.utility p.1 p.2
      have hmem' := Finset.mem_filter.mp hmem
      have hij := Finset.mem_product.mp hmem'.1
      have hi₀I : i₀ ∈ I := hij.1
      have hj₀NotJ : j₀ ∉ J := (Finset.mem_sdiff.mp hij.2).2
      have hu_pos : 0 < M.utility i₀ j₀ := hmem'.2
      have hθ_is_edge : θ = θ_edge := hθeq.trans hθeq2
      refine ⟨by linarith [hθ_is_edge, hθ_edge_gt1], i₀, hi₀I, j₀, hj₀NotJ, ?_⟩
      change M.IsMbpbGood p' i₀ j₀
      rw [ArcticAuction.isMbpbGood_iff, M.bangPerBuck_eq, hmbpb_I i₀ hi₀I]
      dsimp only [p']
      rw [ite_eq_right hj₀NotJ]
      have hθ_val : θ = M.mbpb st.p i₀ * st.p j₀ / M.utility i₀ j₀ := by
        rw [hθ_is_edge]
        simpa [θ_edge, hne] using heq
      rw [hθ_val]
      have hα_pos : 0 < M.mbpb st.p i₀ :=
        lt_of_lt_of_le one_pos (st.active_mbpb_ge_one i₀ (hI_sub hi₀I))
      field_simp [hu_pos.ne', (st.price_pos j₀).ne', hα_pos.ne']

end PhaseAnalysis

end Papers.arxiv_2511_21637
