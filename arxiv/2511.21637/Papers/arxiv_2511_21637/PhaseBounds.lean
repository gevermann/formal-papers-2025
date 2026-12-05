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

public import Papers.arxiv_2511_21637.Algorithm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Phase Execution and Potential Drop Bounds (Lemmas 6–8)

Formalizes complete phases of Algorithm 1 (`PhaseType`, `NewEdgeIter`, `IterChain`, `PhaseStep`),
proves that every non-halted `AlgState` executes a valid phase in at most `m = |G|` iterations
(`exists_phaseStep`), and establishes the three phase-counting and potential-drop bounds of
Section 5 of Vazirani (arXiv:2511.21637):

* **Lemma 6** (`lem.No-I-phases`): `typeI_phase_potential_drop` proves the unconditional factor
  `1 - 1 / (4 * n * max n m²)` (and `1 - 1 / (4 * n³)` whenever `m ≤ n`, matching
  `main.tex:1208`), while `typeI_phase_potential_drop_zero_surplus` proves the sharper
  `1 - 1 / (n * m²)` (and `1 - 1 / n³` when `m ≤ n`, matching `main.tex:1032`) when a buyer in
  the final set `I` reaches zero surplus.
* **Lemma 7** (`lem.TypeII-count`): `typeII_phase_count_le` proves that any finite execution trace
  contains at most `n = |B|` Type II phases.
* **Lemma 8** (`lem.No-III-phases`): `typeIII_phase_potential_drop` proves the factor
  `1 - 1 / (4 * n * m²)` for all `n, m ≥ 1` (and `1 - 1 / (4 * n³)` for `1 ≤ m ≤ n`, matching
  `main.tex:1128`).

## Main results

* `Papers.«arxiv-2511.21637».PhaseStep`
* `Papers.«arxiv-2511.21637».exists_phaseStep`
* `Papers.«arxiv-2511.21637».typeI_phase_potential_drop` (Lemma 6)
* `Papers.«arxiv-2511.21637».typeII_phase_count_le` (Lemma 7)
* `Papers.«arxiv-2511.21637».typeIII_phase_potential_drop` (Lemma 8)
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Cslib.WeightedCut Finset

section PhaseExecution

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Phase termination classification (Section 5). -/
inductive PhaseType
  | typeI
  | typeII
  | typeIII
  deriving DecidableEq

/-- Complete trace of one **new-edge iteration** within a phase of Algorithm 1:
`(st, f, I)` transitions via `price_raise_step` with `1 < θ` to `(st', f', I')`, expanding
`I' = I ∪ reachTo I` and strictly enlarging `J = neighborB st.edge I ⊂ neighborB st'.edge I'`. -/
structure NewEdgeIter [DecidableEq G] {M : ArcticAuction B G}
    (st st' : AlgState M) (f f' : G → B → ℝ) (I I' : Finset B) where
  /-- Scaling factor `θ > 1` on `J = Γ(I)`. -/
  theta : ℝ
  theta_gt_one : 1 < theta
  price_eq : st'.p = fun j => if j ∈ neighborB st.edge I then theta * st.p j else st.p j
  active_sub : st'.active ⊆ st.active
  I_sub_active' : I ⊆ st'.active
  ret_eq_on_active' : ∀ i ∈ st'.active, st'.r i = st.r i
  I_edge_keep : ∀ i ∈ I, ∀ j : G, st.edge i j → M.IsMbpbGood st'.p i j
  f_feas' : IsFeasibleBipFlow st'.p st'.capB st'.edge f
  pot_f_le : potential st'.capB f ≤ potential st.capB f
  f'_bal : IsBalancedFlow st'.p st'.capB st'.edge f'
  I_sub_I' : I ⊆ I'
  I'_sub_active' : I' ⊆ st'.active
  I'_reach : ∀ i' ∈ I', ∃ i ∈ I, Relation.ReflTransGen (BipResAdj st'.edge f') (.inr i') (.inr i)
  I'_closed : ∀ b ∉ I', ∀ i ∈ I', ¬ Relation.ReflTransGen (BipResAdj st'.edge f') (.inr b) (.inr i)
  J_ssub : neighborB st.edge I ⊂ neighborB st'.edge I'

/-- A chain of `k` consecutive new-edge iterations inside a single phase of Algorithm 1. -/
inductive IterChain [DecidableEq G] {M : ArcticAuction B G} :
    ℕ → AlgState M → (G → B → ℝ) → Finset B →
      AlgState M → (G → B → ℝ) → Finset B → Type _
  | nil (st : AlgState M) (f : G → B → ℝ) (I : Finset B) :
      IterChain 0 st f I st f I
  | snoc {k : ℕ} {st₀ st₁ st₂ : AlgState M} {f₀ f₁ f₂ : G → B → ℝ} {I₀ I₁ I₂ : Finset B} :
      IterChain k st₀ f₀ I₀ st₁ f₁ I₁ →
      NewEdgeIter st₁ st₂ f₁ f₂ I₁ I₂ →
      IterChain (k + 1) st₀ f₀ I₀ st₂ f₂ I₂

/-- A single complete **phase** of Algorithm 1 from `(st₀, f₀)` (with `0 < Φ(f₀)`) to
`(stEnd, fEnd)`, recording the chain of `iters - 1` new-edge iterations, the final Type I / II /
III event, and the surplus-drop invariants needed for Lemmas 6–8 and Theorem 4. -/
structure PhaseStep [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    (st₀ stEnd : AlgState M) (f₀ fEnd : G → B → ℝ) (kind : PhaseType) where
  /-- Number of iterations in this phase (`1 ≤ iters ≤ m`). -/
  iters : ℕ
  iters_pos : 1 ≤ iters
  iters_le_goods : iters ≤ Fintype.card G
  /-- Initial balanced flow `f₀` has positive potential. -/
  f₀_bal : IsBalancedFlow st₀.p st₀.capB st₀.edge f₀
  pot₀_pos : 0 < potential st₀.capB f₀
  /-- Final balanced flow `fEnd`. -/
  fEnd_bal : IsBalancedFlow stEnd.p stEnd.capB stEnd.edge fEnd
  /-- State before the final event (`iters - 1` new-edge iterations from `(st₀, f₀)`). -/
  stPre : AlgState M
  /-- Balanced flow immediately before the final event. -/
  fPre : G → B → ℝ
  /-- Active maximum-surplus buyer set immediately before the final event. -/
  IPre : Finset B
  fPre_bal : IsBalancedFlow stPre.p stPre.capB stPre.edge fPre
  IPre_ne : IPre.Nonempty
  IPre_sub : IPre ⊆ stPre.active
  IPre_closed : ∀ b ∉ IPre, ∀ i ∈ IPre,
    ¬ Relation.ReflTransGen (BipResAdj stPre.edge fPre) (.inr b) (.inr i)
  /-- Monotonicity of prices, returned money, active set, and potential across the phase. -/
  price_mono : ∀ j : G, st₀.p j ≤ stEnd.p j
  ret_mono : ∀ i : B, st₀.r i ≤ stEnd.r i
  active_sub : stEnd.active ⊆ st₀.active
  pot_mono : potential stEnd.capB fEnd ≤ potential st₀.capB f₀
  /-- Maximum initial surplus `δ₀ = max_i γ_i(f₀) > 0`. -/
  delta0 : ℝ
  delta0_eq : ∀ i : B, surplus st₀.capB f₀ i ≤ delta0
  delta0_pos : 0 < delta0
  delta0_achieved : ∃ i ∈ st₀.active, surplus st₀.capB f₀ i = delta0
  /-- Minimum pre-final surplus `δPre = min_{i ∈ IPre} γ_i(fPre)`. -/
  deltaPre : ℝ
  deltaPre_le : ∀ i ∈ IPre, deltaPre ≤ surplus stPre.capB fPre i
  deltaPre_achieved : ∃ i ∈ IPre, surplus stPre.capB fPre i = deltaPre
  /-- Exact chain of `iters - 1` new-edge iterations from `(st₀, f₀, I₀)` to
  `(stPre, fPre, IPre)`. -/
  chain :
    IterChain (iters - 1) st₀ f₀
      (@Finset.filter B (fun i => surplus st₀.capB f₀ i = delta0) (Classical.decPred _) st₀.active)
      stPre fPre IPre
  /-- Either `iters = 1` (so `stPre = st₀, fPre = f₀, deltaPre = delta0`) or the new-edge
  iterations reduced `Φ` by at least `(max 0 (delta0 - deltaPre) / (iters - 1))²`. -/
  pre_drop : (iters = 1 ∧ stPre = st₀ ∧ fPre = f₀ ∧ deltaPre = delta0) ∨
    (2 ≤ iters ∧
      potential stPre.capB fPre ≤
        potential st₀.capB f₀ - (max 0 (delta0 - deltaPre) / ((iters - 1 : ℕ) : ℝ)) ^ 2)
  /-- Event-specific outcome of the final iteration `iters`. -/
  final_event :
    ∃ (θ : ℝ) (stMid : AlgState M) (fMid : G → B → ℝ),
      1 ≤ θ ∧
      stMid.p = (fun j => if j ∈ neighborB stPre.edge IPre then θ * stPre.p j else stPre.p j) ∧
      stMid.active ⊆ stPre.active ∧ IPre ⊆ stMid.active ∧
      (∀ i ∈ stMid.active, stMid.r i = stPre.r i) ∧
      (∀ i ∈ IPre, ∀ j : G, stPre.edge i j → M.IsMbpbGood stMid.p i j) ∧
      (∀ U ⊆ neighborB stPre.edge IPre, worthG stMid.p U ≤
        worthB stMid.capB (neighborG (fun i j => i ∈ IPre ∧ stPre.edge i j) U)) ∧
      IsFeasibleBipFlow stMid.p stMid.capB stMid.edge fPre ∧
      potential stMid.capB fPre ≤ potential stPre.capB fPre ∧
      IsBalancedFlow stMid.p stMid.capB stMid.edge fMid ∧
      match kind with
      | .typeI =>
          stEnd = stMid ∧ fEnd = fMid ∧
          ∃ S ⊆ neighborB stPre.edge IPre, S.Nonempty ∧
            worthG stMid.p S =
              worthB stMid.capB (neighborG (fun i j => i ∈ IPre ∧ stPre.edge i j) S)
      | .typeII =>
          ∃ i₀ ∈ IPre, M.mbpb stMid.p i₀ = 1 ∧
          stEnd.p = stMid.p ∧
          stEnd.active = stMid.active.erase i₀ ∧
          stEnd.r = Function.update stMid.r i₀ (M.budget i₀)
      | .typeIII =>
          ∃ i₀ ∈ IPre, M.mbpb stMid.p i₀ = 1 ∧
          stEnd.p = stMid.p ∧
          stEnd.active = stMid.active ∧
          ∃ (β : ℝ) (S : Finset G) (T : Finset B),
            0 < β ∧ β ≤ stMid.capB i₀ ∧
            stEnd.r = Function.update stMid.r i₀ (M.budget i₀ - β) ∧
            neighborG stMid.edge S ⊆ T ∧ i₀ ∈ neighborG stMid.edge S ∧
            S.Nonempty ∧ worthG stEnd.p S = worthB stEnd.capB T ∧
            IsTightSet stEnd.p stEnd.capB stEnd.edge S

/-- Helper finishing a Type II or Type III return event when some `i₀ ∈ I` reaches `α_{i₀} = 1`. -/
private theorem finish_return_event [DecidableEq B] {M : ArcticAuction B G}
    (stMid : AlgState M) {fMid : G → B → ℝ}
    (hfMid : IsBalancedFlow stMid.p stMid.capB stMid.edge fMid)
    {i₀ : B} (hi₀_act : i₀ ∈ stMid.active) (hα1 : M.mbpb stMid.p i₀ = 1) :
    (∃ (stEnd : AlgState M) (fEnd : G → B → ℝ),
      IsBalancedFlow stEnd.p stEnd.capB stEnd.edge fEnd ∧
      stEnd.p = stMid.p ∧
      stEnd.active = stMid.active.erase i₀ ∧
      stEnd.r = Function.update stMid.r i₀ (M.budget i₀) ∧
      (∀ i : B, stMid.r i ≤ stEnd.r i) ∧
      potential stEnd.capB fEnd ≤ potential stMid.capB fMid) ∨
    (∃ (stEnd : AlgState M) (fEnd : G → B → ℝ) (β : ℝ) (S : Finset G) (T : Finset B),
      IsBalancedFlow stEnd.p stEnd.capB stEnd.edge fEnd ∧
      stEnd.p = stMid.p ∧
      stEnd.active = stMid.active ∧
      0 < β ∧ β ≤ stMid.capB i₀ ∧
      stEnd.r = Function.update stMid.r i₀ (M.budget i₀ - β) ∧
      (∀ i : B, stMid.r i ≤ stEnd.r i) ∧
      potential stEnd.capB fEnd ≤ potential stMid.capB fMid ∧
      neighborG stMid.edge S ⊆ T ∧ i₀ ∈ neighborG stMid.edge S ∧
      S.Nonempty ∧ worthG stEnd.p S = worthB stEnd.capB T ∧
      IsTightSet stEnd.p stEnd.capB stEnd.edge S) := by
  classical
  let capB' := Function.update stMid.capB i₀ 0
  have hcap' : ∀ i, 0 ≤ capB' i := fun i => by
    dsimp only [capB']; by_cases h : i = i₀ <;> simp [h, stMid.capB_nonneg i]
  by_cases hinv_full : SatisfiesInvariant stMid.p capB' stMid.edge
  · left
    let stEnd : AlgState M :=
      { p := stMid.p
        r := Function.update stMid.r i₀ (M.budget i₀)
        active := stMid.active.erase i₀
        price_pos := stMid.price_pos
        ret_nonneg := fun i => by
          by_cases h : i = i₀
          · subst h; simp [M.budget_nonneg i]
          · simp [h, stMid.ret_nonneg i]
        ret_le_budget := fun i => by
          by_cases h : i = i₀
          · subst h; simp
          · simp [h, stMid.ret_le_budget i]
        inactive_full_ret := fun i hi => by
          by_cases h : i = i₀
          · subst h; simp
          · simp only [Finset.mem_erase, ne_eq, h, not_false_eq_true, true_and] at hi
            simp [h, stMid.inactive_full_ret i hi]
        inactive_mbpb_le_one := fun i hi => by
          by_cases h : i = i₀
          · subst h; exact hα1.le
          · simp only [Finset.mem_erase, ne_eq, h, not_false_eq_true, true_and] at hi
            exact stMid.inactive_mbpb_le_one i hi
        active_mbpb_ge_one := fun i hi =>
          stMid.active_mbpb_ge_one i (Finset.mem_of_mem_erase hi)
        ret_pos_mbpb_eq_one := fun i hi hpos => by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp only [Function.update_of_ne hne] at hpos
          exact stMid.ret_pos_mbpb_eq_one i (Finset.mem_of_mem_erase hi) hpos
        invariant := by
          intro S
          have h1 := hinv_full S
          have hcap_eq : leftoverMoney M (Function.update stMid.r i₀ (M.budget i₀)) = capB' := by
            ext i; by_cases h : i = i₀
            · subst h; simp [capB', leftoverMoney_eq]
            · simp [capB', AlgState.capB_eq, leftoverMoney_eq, h]
          rw [hcap_eq]
          rw [worthB_eq_sum] at h1 ⊢
          refine h1.trans_eq ?_
          have hsub : neighborG (arcticNetEdge M stMid.p (stMid.active.erase i₀)) S ⊆
              neighborG stMid.edge S := fun i hi => by
            obtain ⟨j, hj, hiact, hmj⟩ := mem_neighborG.mp hi
            exact mem_neighborG.mpr ⟨j, hj, Finset.mem_of_mem_erase hiact, hmj⟩
          exact (Finset.sum_subset hsub fun i hi hnot => by
            by_cases h : i = i₀
            · subst h; simp [capB']
            · exfalso
              obtain ⟨j, hj, hiact, hmj⟩ := mem_neighborG.mp hi
              exact hnot (mem_neighborG.mpr ⟨j, hj, Finset.mem_erase.mpr ⟨h, hiact⟩, hmj⟩)).symm }
    obtain ⟨fEnd, hfEnd⟩ :=
      exists_isBalancedFlow stEnd.edge stEnd.price_nonneg stEnd.capB_nonneg
    have hcap_eq : stEnd.capB = capB' := by
      ext i; by_cases h : i = i₀
      · subst h; simp [stEnd, AlgState.capB_eq, capB']
      · simp [stEnd, AlgState.capB_eq, capB', h]
    have hpot_End : potential stEnd.capB fEnd ≤ potential stMid.capB fMid := by
      have hfEnd' : IsBalancedFlow stMid.p capB' stEnd.edge fEnd := by
        simpa only [hcap_eq] using hfEnd
      have hdrop := full_return_potential_le (i₀ := i₀)
        (fun b j hb hE => ⟨Finset.mem_erase.mpr ⟨hb, hE.1⟩, hE.2⟩) hfMid.1 hfEnd'
      rw [hcap_eq]; nlinarith [sq_nonneg (surplus stMid.capB fMid i₀)]
    refine ⟨stEnd, fEnd, hfEnd, rfl, rfl, rfl, fun i => ?_, hpot_End⟩
    by_cases h : i = i₀
    · subst h; simp [stEnd, stMid.ret_le_budget i]
    · simp [stEnd, h]
  · right
    have hbreak : minRealCutBetween (netCap stMid.p capB' stMid.edge
        (bigCap stMid.p capB')) .source .sink < ∑ j : G, stMid.p j := by
      have hle : minRealCutBetween (netCap stMid.p capB' stMid.edge
          (bigCap stMid.p capB')) .source .sink ≤ ∑ j : G, stMid.p j := by
        rw [← cutWeight_singleton_source stMid.p capB' stMid.edge (bigCap stMid.p capB')]
        exact minRealCutBetween_le_cutWeight _ (by simp) (by simp)
      exact lt_of_le_of_ne hle fun heq =>
        hinv_full ((satisfiesInvariant_iff_source_minCut stMid.price_nonneg hcap').mpr heq)
    obtain ⟨Xmax, hs, ht, hXmin, _⟩ :=
      exists_maximal_minCut stMid.edge stMid.price_nonneg hcap'
    obtain ⟨hβ_pos, hβ_le, hi₀T, hSne, hinv'', hStight, hTtight⟩ :=
      inv_partial_return stMid.price_nonneg stMid.capB_nonneg
        (stMid.capB_eq_leftover.symm ▸ stMid.invariant) i₀ hbreak hs ht hXmin
    set S := Finset.univ.filter fun j : G => .good j ∈ Xmax
    set T := Finset.univ.filter fun i : B => .buyer i ∈ Xmax
    set β := worthG stMid.p S - worthB capB' T
    have hclosed : neighborG stMid.edge S ⊆ T :=
      (minCut_closed stMid.price_nonneg hcap' hs ht hXmin).1
    have hi₀_nb : i₀ ∈ neighborG stMid.edge S := by
      by_contra hnot
      have h1 : worthB capB' (neighborG stMid.edge S) =
          worthB stMid.capB (neighborG stMid.edge S) := by
        simp only [worthB_eq_sum]
        exact Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ i₀ := fun h => hnot (h ▸ hi)
          simp [capB', hne]
      have h2 : worthB capB' (neighborG stMid.edge S) ≤ worthB capB' T := by
        simp only [worthB_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hclosed fun i _ _ => hcap' i
      have h3 : worthG stMid.p S ≤ worthB stMid.capB (neighborG stMid.edge S) := by
        rw [AlgState.capB_eq_leftover]; exact stMid.invariant S
      dsimp only [β] at hβ_pos
      linarith
    let rEnd : B → ℝ := Function.update stMid.r i₀ (M.budget i₀ - β)
    have hcap_eq : leftoverMoney M rEnd = Function.update stMid.capB i₀ β := by
      ext i; by_cases h : i = i₀
      · subst h; simp [rEnd, leftoverMoney_eq]
      · simp [rEnd, AlgState.capB_eq, leftoverMoney_eq, h]
    have hret_le_end : stMid.r i₀ ≤ M.budget i₀ - β := by
      rw [AlgState.capB_eq] at hβ_le; linarith
    let stEnd : AlgState M :=
      { p := stMid.p
        r := rEnd
        active := stMid.active
        price_pos := stMid.price_pos
        ret_nonneg := fun i => by
          dsimp only [rEnd]; by_cases h : i = i₀
          · subst h; simp; linarith [stMid.ret_nonneg i]
          · simp [h, stMid.ret_nonneg i]
        ret_le_budget := fun i => by
          dsimp only [rEnd]; by_cases h : i = i₀
          · subst h; simp; linarith
          · simp [h, stMid.ret_le_budget i]
        inactive_full_ret := fun i hi => by
          have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀_act)
          simp [rEnd, hne, stMid.inactive_full_ret i hi]
        inactive_mbpb_le_one := stMid.inactive_mbpb_le_one
        active_mbpb_ge_one := stMid.active_mbpb_ge_one
        ret_pos_mbpb_eq_one := fun i hi hpos => by
          dsimp only [rEnd] at hpos
          by_cases h : i = i₀
          · subst h; exact hα1
          · simp only [Function.update_of_ne h] at hpos
            exact stMid.ret_pos_mbpb_eq_one i hi hpos
        invariant := hcap_eq.symm ▸ hinv'' }
    obtain ⟨fEnd, hfEnd⟩ :=
      exists_isBalancedFlow stEnd.edge stEnd.price_nonneg stEnd.capB_nonneg
    have hcap_stEnd : stEnd.capB = Function.update stMid.capB i₀ β := by
      rw [AlgState.capB_eq_leftover]; exact hcap_eq
    have hedge_stEnd : stEnd.edge = stMid.edge := AlgState.edge_congr rfl rfl
    have hpot_End : potential stEnd.capB fEnd ≤ potential stMid.capB fMid := by
      have hfEnd' : IsBalancedFlow stMid.p (Function.update stMid.capB i₀ β) stMid.edge fEnd := by
        simpa only [stEnd, hedge_stEnd, hcap_stEnd] using hfEnd
      have hdrop := partial_return_potential_le stMid.price_nonneg stMid.capB_nonneg
        hβ_pos hβ_le hinv'' hclosed hi₀T hTtight hfMid.1 hfEnd'
      rw [hcap_stEnd]; nlinarith [sq_nonneg (surplus stMid.capB fMid i₀)]
    refine ⟨stEnd, fEnd, β, S, T, hfEnd, rfl, rfl, hβ_pos, hβ_le, rfl, fun i => ?_, hpot_End,
      hclosed, hi₀_nb, hSne, by simpa only [stEnd, hcap_stEnd] using hTtight,
      by simpa only [stEnd, hedge_stEnd, hcap_stEnd] using hStight⟩
    dsimp only [stEnd, rEnd]
    by_cases h : i = i₀
    · subst h; simp [hret_le_end]
    · simp [h]

/-- **Existence of the next Algorithm 1 phase**: from any `AlgState M` with balanced flow `f₀`
having `0 < potential st₀.capB f₀`, Algorithm 1 executes at most `m = |G|` iterations and
reaches a valid next `AlgState M` with balanced flow `fEnd` via a Type I, II, or III `PhaseStep`. -/
theorem exists_phaseStep [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    (st₀ : AlgState M) {f₀ : G → B → ℝ} (hf₀ : IsBalancedFlow st₀.p st₀.capB st₀.edge f₀)
    (hpot₀ : 0 < potential st₀.capB f₀) :
    ∃ (stEnd : AlgState M) (fEnd : G → B → ℝ) (kind : PhaseType),
      Nonempty (PhaseStep st₀ stEnd f₀ fEnd kind) := by
  classical
  have hBne : (Finset.univ : Finset B).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : potential st₀.capB f₀ = 0 := by simp [potential_eq_sum, h]
    linarith
  set δ : ℝ := Finset.univ.sup' hBne (surplus st₀.capB f₀)
  have hδ_ge : ∀ i : B, surplus st₀.capB f₀ i ≤ δ := fun i =>
    Finset.le_sup' (f := surplus st₀.capB f₀) (Finset.mem_univ i)
  obtain ⟨iMax, -, hiMax_eq⟩ := Finset.exists_mem_eq_sup' hBne (surplus st₀.capB f₀)
  have hδ_pos : 0 < δ := by
    by_contra hle; push Not at hle
    have h0 : ∀ i : B, surplus st₀.capB f₀ i = 0 := fun i =>
      le_antisymm ((hδ_ge i).trans hle) (surplus_nonneg hf₀.1 i)
    have : potential st₀.capB f₀ = 0 := by simp [potential_eq_sum, h0]
    linarith
  have hiMax_act : iMax ∈ st₀.active := by
    by_contra hnot
    have hcap0 : st₀.capB iMax = 0 := by
      simp [AlgState.capB_eq, st₀.inactive_full_ret iMax hnot]
    have hbf0 : buyerFlow f₀ iMax = 0 := by
      rw [buyerFlow_eq_sum]
      exact Finset.sum_eq_zero fun j _ => hf₀.1.2.1 j iMax fun h => hnot h.1
    have : surplus st₀.capB f₀ iMax = 0 := by simp [surplus_eq_sub_buyerFlow, hcap0, hbf0]
    linarith
  have hGne : Nonempty G := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : M.mbpb st₀.p iMax ≤ 0 :=
      M.mbpb_le_of_forall st₀.p iMax le_rfl fun j => isEmptyElim j
    linarith [st₀.active_mbpb_ge_one iMax hiMax_act]
  let I₀ : Finset B := st₀.active.filter fun i => surplus st₀.capB f₀ i = δ
  have hI₀_ne : I₀.Nonempty := ⟨iMax, Finset.mem_filter.mpr ⟨hiMax_act, hiMax_eq.symm⟩⟩
  have hI₀_sub : I₀ ⊆ st₀.active := Finset.filter_subset _ _
  have hI₀_closed : ∀ b ∉ I₀, ∀ i ∈ I₀,
      ¬ Relation.ReflTransGen (BipResAdj st₀.edge f₀) (.inr b) (.inr i) := by
    intro b hb i hi hpath
    have hi_eq : surplus st₀.capB f₀ i = δ := (Finset.mem_filter.mp hi).2
    have hb_lt : surplus st₀.capB f₀ b < δ := by
      refine lt_of_le_of_ne (hδ_ge b) fun heq => hb ?_
      have hb_act : b ∈ st₀.active := by
        by_contra hnot
        have hcap0 : st₀.capB b = 0 := by
          simp [AlgState.capB_eq, st₀.inactive_full_ret b hnot]
        have hbf0 : buyerFlow f₀ b = 0 := by
          rw [buyerFlow_eq_sum]
          exact Finset.sum_eq_zero fun j _ => hf₀.1.2.1 j b fun h => hnot h.1
        have : surplus st₀.capB f₀ b = 0 := by simp [surplus_eq_sub_buyerFlow, hcap0, hbf0]
        linarith
      exact Finset.mem_filter.mpr ⟨hb_act, heq⟩
    exact hf₀.property1 b i (by linarith) hpath
  suffices hloop : ∀ (rem : ℕ) (k : ℕ) (st : AlgState M) (f : G → B → ℝ) (I : Finset B)
      (δk : ℝ),
      Fintype.card G - (neighborB st.edge I).card ≤ rem →
      1 ≤ k → k ≤ (neighborB st.edge I).card →
      IsBalancedFlow st.p st.capB st.edge f →
      I.Nonempty → I ⊆ st.active →
      (∀ b ∉ I, ∀ i ∈ I, ¬ Relation.ReflTransGen (BipResAdj st.edge f) (.inr b) (.inr i)) →
      (∀ j : G, st₀.p j ≤ st.p j) →
      (∀ i : B, st₀.r i ≤ st.r i) →
      st.active ⊆ st₀.active →
      potential st.capB f ≤ potential st₀.capB f₀ →
      (∀ i ∈ I, δk ≤ surplus st.capB f i) →
      (∃ i ∈ I, surplus st.capB f i = δk) →
      IterChain (k - 1) st₀ f₀ I₀ st f I →
      ((k = 1 ∧ st = st₀ ∧ f = f₀ ∧ δk = δ) ∨
        (2 ≤ k ∧ potential st.capB f ≤
          potential st₀.capB f₀ - (max 0 (δ - δk) / ((k - 1 : ℕ) : ℝ)) ^ 2)) →
      ∃ (stEnd : AlgState M) (fEnd : G → B → ℝ) (kind : PhaseType),
        Nonempty (PhaseStep st₀ stEnd f₀ fEnd kind) by
    have hJ₀_pos : 1 ≤ (neighborB st₀.edge I₀).card := by
      obtain ⟨i, hiI₀⟩ := hI₀_ne
      obtain ⟨j, hj⟩ := @ArcticAuction.exists_mbpb_good _ _ _ hGne M st₀.p i
      exact Finset.one_le_card.mpr ⟨j, mem_neighborB.mpr ⟨i, hiI₀, hI₀_sub hiI₀, hj⟩⟩
    exact hloop (Fintype.card G - (neighborB st₀.edge I₀).card) 1 st₀ f₀ I₀ δ
      le_rfl le_rfl hJ₀_pos hf₀ hI₀_ne hI₀_sub hI₀_closed (fun _ => le_rfl) (fun _ => le_rfl)
      subset_rfl le_rfl (fun i hi => (Finset.mem_filter.mp hi).2.ge)
      ⟨iMax, Finset.mem_filter.mpr ⟨hiMax_act, hiMax_eq.symm⟩, hiMax_eq.symm⟩
      (IterChain.nil st₀ f₀ I₀) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  intro rem
  induction rem with
  | zero =>
    intro k st f I δk hrem hk1 hkJ hf hI_ne hI_sub hI_closed hp_mono hr_mono hact_sub hpot_le
      hδk_le hδk_ach hchain hpre
    have hJ_univ : neighborB st.edge I = Finset.univ :=
      Finset.eq_univ_of_card _ (by have := Finset.card_le_univ (neighborB st.edge I); omega)
    obtain ⟨θ, stMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
        hevent⟩ := price_raise_step st hf I hI_ne hI_sub hI_closed
    obtain ⟨fMid, hfMid⟩ := exists_isBalancedFlow stMid.edge stMid.price_nonneg stMid.capB_nonneg
    have hp_st_Mid : ∀ j : G, st.p j ≤ stMid.p j := fun j => by
      rw [hpMid]; dsimp only; split_ifs; exacts [by nlinarith [st.price_pos j], le_rfl]
    have hr_st_Mid : ∀ i : B, st.r i ≤ stMid.r i := fun i => by
      by_cases hi : i ∈ stMid.active
      · rw [hrMid i hi]
      · rw [stMid.inactive_full_ret i hi]; exact st.ret_le_budget i
    have hpot_Mid_le : potential stMid.capB fMid ≤ potential st.capB f :=
      (hfMid.2 f hf_feasMid).trans hpotMid_f
    rcases hevent with ⟨_, _, _, j, hjNotJ, _⟩ | ⟨S, hSJ, hSne, hStight⟩ | ⟨i₀, hi₀I, hα1⟩
    · exact absurd (hJ_univ.symm ▸ Finset.mem_univ j) hjNotJ
    · refine ⟨stMid, fMid, .typeI, ⟨⟨k, hk1, hkJ.trans (Finset.card_le_univ _), hf₀, hpot₀, hfMid,
        st, f, I, hf, hI_ne, hI_sub, hI_closed,
        fun j => (hp_mono j).trans (hp_st_Mid j), fun i => (hr_mono i).trans (hr_st_Mid i),
        hactMid.trans hact_sub, hpot_Mid_le.trans hpot_le,
        δ, hδ_ge, hδ_pos, ⟨iMax, hiMax_act, hiMax_eq.symm⟩, δk, hδk_le, hδk_ach, hchain, hpre,
        θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
        hfMid, rfl, rfl, S, hSJ, hSne, hStight⟩⟩⟩
    · rcases finish_return_event stMid hfMid (hIMid hi₀I) hα1 with
        ⟨stEnd, fEnd, hfEnd, hpE, hactE, hrE, hr_le, hpotE⟩ |
        ⟨stEnd, fEnd, β, S, T, hfEnd, hpE, hactE, hβp, hβl, hrE, hr_le, hpotE, hcl, hi₀n, hSn,
          hTt, hSt⟩
      · refine ⟨stEnd, fEnd, .typeII, ⟨⟨k, hk1, hkJ.trans (Finset.card_le_univ _), hf₀, hpot₀,
          hfEnd, st, f, I, hf, hI_ne, hI_sub, hI_closed,
          fun j => (hp_mono j).trans ((hp_st_Mid j).trans (le_of_eq (congrFun hpE j).symm)),
          fun i => (hr_mono i).trans ((hr_st_Mid i).trans (hr_le i)),
          by rw [hactE]; exact (Finset.erase_subset _ _).trans (hactMid.trans hact_sub),
          (hpotE.trans hpot_Mid_le).trans hpot_le,
          δ, hδ_ge, hδ_pos, ⟨iMax, hiMax_act, hiMax_eq.symm⟩, δk, hδk_le, hδk_ach, hchain, hpre,
          θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
          hfMid, i₀, hi₀I, hα1, hpE, hactE, hrE⟩⟩⟩
      · refine ⟨stEnd, fEnd, .typeIII, ⟨⟨k, hk1, hkJ.trans (Finset.card_le_univ _), hf₀, hpot₀,
          hfEnd, st, f, I, hf, hI_ne, hI_sub, hI_closed,
          fun j => (hp_mono j).trans ((hp_st_Mid j).trans (le_of_eq (congrFun hpE j).symm)),
          fun i => (hr_mono i).trans ((hr_st_Mid i).trans (hr_le i)),
          by rw [hactE]; exact hactMid.trans hact_sub,
          (hpotE.trans hpot_Mid_le).trans hpot_le,
          δ, hδ_ge, hδ_pos, ⟨iMax, hiMax_act, hiMax_eq.symm⟩, δk, hδk_le, hδk_ach, hchain, hpre,
          θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
          hfMid, i₀, hi₀I, hα1, hpE, hactE, β, S, T, hβp, hβl, hrE, hcl, hi₀n, hSn, hTt, hSt⟩⟩⟩
  | succ rem ih =>
    intro k st f I δk hrem hk1 hkJ hf hI_ne hI_sub hI_closed hp_mono hr_mono hact_sub hpot_le
      hδk_le hδk_ach hchain hpre
    obtain ⟨θ, stMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
        hevent⟩ := price_raise_step st hf I hI_ne hI_sub hI_closed
    obtain ⟨fMid, hfMid⟩ := exists_isBalancedFlow stMid.edge stMid.price_nonneg stMid.capB_nonneg
    have hp_st_Mid : ∀ j : G, st.p j ≤ stMid.p j := fun j => by
      rw [hpMid]; dsimp only; split_ifs; exacts [by nlinarith [st.price_pos j], le_rfl]
    have hr_st_Mid : ∀ i : B, st.r i ≤ stMid.r i := fun i => by
      by_cases hi : i ∈ stMid.active
      · rw [hrMid i hi]
      · rw [stMid.inactive_full_ret i hi]; exact st.ret_le_budget i
    have hpot_Mid_le : potential stMid.capB fMid ≤ potential st.capB f :=
      (hfMid.2 f hf_feasMid).trans hpotMid_f
    rcases hevent with ⟨hθgt1, iNew, hiNewI, jNew, hjNewNotJ, hmbpbNew⟩ |
        ⟨S, hSJ, hSne, hStight⟩ | ⟨i₀, hi₀I, hα1⟩
    · -- New edge iteration: expand `I` to `I'` and recurse!
      let I' : Finset B := stMid.active.filter fun b =>
        ∃ i ∈ I, Relation.ReflTransGen (BipResAdj stMid.edge fMid) (.inr b) (.inr i)
      have hI_sub_I' : I ⊆ I' := fun i hiI =>
        Finset.mem_filter.mpr ⟨hIMid hiI, i, hiI, Relation.ReflTransGen.refl⟩
      have hI'_ne : I'.Nonempty := hI_ne.mono hI_sub_I'
      have hI'_sub : I' ⊆ stMid.active := Finset.filter_subset _ _
      have hI'_reach : ∀ i' ∈ I', ∃ i ∈ I,
          Relation.ReflTransGen (BipResAdj stMid.edge fMid) (.inr i') (.inr i) :=
        fun _ hi' => (Finset.mem_filter.mp hi').2
      have hI'_closed : ∀ b ∉ I', ∀ i ∈ I',
          ¬ Relation.ReflTransGen (BipResAdj stMid.edge fMid) (.inr b) (.inr i) := by
        intro b hb i hi hpath
        obtain ⟨i₁, hi₁I, hpath₁⟩ := (Finset.mem_filter.mp hi).2
        have hfull : Relation.ReflTransGen (BipResAdj stMid.edge fMid) (.inr b) (.inr i₁) :=
          hpath.trans hpath₁
        have hb_act : b ∈ stMid.active := by
          rcases Relation.ReflTransGen.cases_head hfull with hrefl | ⟨w, hbw, _⟩
          · have hbi : b = i₁ := Sum.inr.inj hrefl
            exact hbi ▸ hIMid hi₁I
          · cases w with
            | inr _ => exact False.elim hbw
            | inl j =>
              have hpos : 0 < fMid j b := hbw
              by_contra hnot
              linarith [hfMid.1.2.1 j b fun h => hnot h.1]
        exact hb (Finset.mem_filter.mpr ⟨hb_act, i₁, hi₁I, hfull⟩)
      have hJ_sub_J' : neighborB st.edge I ⊆ neighborB stMid.edge I' := by
        intro j hj
        obtain ⟨i, hiI, hEij⟩ := mem_neighborB.mp hj
        exact mem_neighborB.mpr
          ⟨i, hI_sub_I' hiI, hIMid hiI, hIkeep i hiI j hEij⟩
      have hjNew_in_J' : jNew ∈ neighborB stMid.edge I' :=
        mem_neighborB.mpr ⟨iNew, hI_sub_I' hiNewI, hIMid hiNewI, hmbpbNew⟩
      have hJ_ssub : neighborB st.edge I ⊂ neighborB stMid.edge I' :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨hJ_sub_J', fun heq => hjNewNotJ (heq ▸ hjNew_in_J')⟩
      have hJ_card_lt : (neighborB st.edge I).card < (neighborB stMid.edge I').card :=
        Finset.card_lt_card hJ_ssub
      have hiter : NewEdgeIter st stMid f fMid I I' :=
        ⟨θ, hθgt1, hpMid, hactMid, hIMid, hrMid, hIkeep, hf_feasMid, hpotMid_f, hfMid,
          hI_sub_I', hI'_sub, hI'_reach, hI'_closed, hJ_ssub⟩
      have hchain' : IterChain ((k + 1) - 1) st₀ f₀ I₀ stMid fMid I' := by
        have hksub : (k + 1) - 1 = (k - 1) + 1 := by omega
        rw [hksub]
        exact IterChain.snoc hchain hiter
      set δ' : ℝ := I'.inf' hI'_ne (surplus stMid.capB fMid)
      have hδ'_le : ∀ b ∈ I', δ' ≤ surplus stMid.capB fMid b := fun b hb =>
        Finset.inf'_le (f := surplus stMid.capB fMid) hb
      obtain ⟨bMin, hbMinI', hbMin_eq⟩ := Finset.exists_mem_eq_inf' hI'_ne (surplus stMid.capB fMid)
      obtain ⟨iMin, hiMinI, hpathMin⟩ := (Finset.mem_filter.mp hbMinI').2
      have hiMin_le : surplus stMid.capB fMid iMin ≤ δ' := by
        by_contra hlt; push Not at hlt
        exact hfMid.property1 bMin iMin (by linarith) hpathMin
      have hiMin_eq : surplus stMid.capB fMid iMin = δ' :=
        le_antisymm hiMin_le (hδ'_le iMin (hI_sub_I' hiMinI))
      have hsurp_eq_iMin : surplus stMid.capB f iMin = surplus st.capB f iMin := by
        simp [surplus_eq_sub_buyerFlow, AlgState.capB_eq, hrMid iMin (hIMid hiMinI)]
      have hdrop_b : potential stMid.capB fMid ≤
          potential st.capB f - (max 0 (δk - δ')) ^ 2 := by
        rcases le_or_gt (δk - δ') 0 with hle0 | hpos
        · rw [max_eq_left hle0]; simp [hpot_Mid_le]
        · rw [max_eq_right hpos.le]
          have hσ : surplus stMid.capB fMid iMin =
              surplus stMid.capB f iMin - (surplus st.capB f iMin - δ') := by
            rw [hsurp_eq_iMin, hiMin_eq]; ring
          have hL4 := surplus_decrease_potential_le hf_feasMid hfMid hσ
          have hge : δk - δ' ≤ surplus st.capB f iMin - δ' := by linarith [hδk_le iMin hiMinI]
          nlinarith [hpotMid_f]
      have hpre' : 2 ≤ k + 1 ∧ potential stMid.capB fMid ≤
          potential st₀.capB f₀ - (max 0 (δ - δ') / (((k + 1) - 1 : ℕ) : ℝ)) ^ 2 := by
        refine ⟨by omega, ?_⟩
        simp only [Nat.add_sub_cancel]
        rcases hpre with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hk2, hpre_drop⟩
        · simp only [Nat.cast_one, div_one]; exact hdrop_b
        · set a : ℝ := max 0 (δ - δk)
          set b : ℝ := max 0 (δk - δ')
          set c : ℝ := max 0 (δ - δ')
          have ha_nn : 0 ≤ a := le_max_left _ _
          have hb_nn : 0 ≤ b := le_max_left _ _
          have hc_nn : 0 ≤ c := le_max_left _ _
          have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            have : (k - 1) + 1 = k := by omega
            exact_mod_cast this
          have hc_le : c ≤ a + b := max_le (add_nonneg ha_nn hb_nn)
            (by linarith [le_max_right 0 (δ - δk), le_max_right 0 (δk - δ')])
          set Mmax : ℝ := max (a / ((k - 1 : ℕ) : ℝ)) b
          have hM_nn : 0 ≤ Mmax := le_trans hb_nn (le_max_right _ _)
          have hck_le : c / (k : ℝ) ≤ Mmax := by
            rw [div_le_iff₀ hk_pos]
            have h1 : a ≤ ((k - 1 : ℕ) : ℝ) * Mmax := by
              have := (div_le_iff₀ hk1_pos).mp (le_max_left (a / ((k - 1 : ℕ) : ℝ)) b)
              linarith
            have h2 : b ≤ Mmax := le_max_right _ _
            nlinarith
          have hsq_le : (c / (k : ℝ)) ^ 2 ≤ Mmax ^ 2 := by
            nlinarith [div_nonneg hc_nn hk_pos.le]
          rcases le_total (a / ((k - 1 : ℕ) : ℝ)) b with hle | hle
          · have hMeq : Mmax = b := max_eq_right hle
            rw [hMeq] at hsq_le
            linarith [hdrop_b, hpot_le]
          · have hMeq : Mmax = a / ((k - 1 : ℕ) : ℝ) := max_eq_left hle
            rw [hMeq] at hsq_le
            linarith [hpre_drop, hpot_Mid_le]
      exact ih (k + 1) stMid fMid I' δ' (by omega) (by omega) (by omega) hfMid hI'_ne hI'_sub
        hI'_closed (fun j => (hp_mono j).trans (hp_st_Mid j))
        (fun i => (hr_mono i).trans (hr_st_Mid i)) (hactMid.trans hact_sub)
        (hpot_Mid_le.trans hpot_le) hδ'_le ⟨bMin, hbMinI', hbMin_eq.symm⟩ hchain' (Or.inr hpre')
    · refine ⟨stMid, fMid, .typeI, ⟨⟨k, hk1, hkJ.trans (Finset.card_le_univ _), hf₀, hpot₀, hfMid,
        st, f, I, hf, hI_ne, hI_sub, hI_closed,
        fun j => (hp_mono j).trans (hp_st_Mid j), fun i => (hr_mono i).trans (hr_st_Mid i),
        hactMid.trans hact_sub, hpot_Mid_le.trans hpot_le,
        δ, hδ_ge, hδ_pos, ⟨iMax, hiMax_act, hiMax_eq.symm⟩, δk, hδk_le, hδk_ach, hchain, hpre,
        θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
        hfMid, rfl, rfl, S, hSJ, hSne, hStight⟩⟩⟩
    · rcases finish_return_event stMid hfMid (hIMid hi₀I) hα1 with
        ⟨stEnd, fEnd, hfEnd, hpE, hactE, hrE, hr_le, hpotE⟩ |
        ⟨stEnd, fEnd, β, S, T, hfEnd, hpE, hactE, hβp, hβl, hrE, hr_le, hpotE, hcl, hi₀n, hSn,
          hTt, hSt⟩
      · refine ⟨stEnd, fEnd, .typeII, ⟨⟨k, hk1, hkJ.trans (Finset.card_le_univ _), hf₀, hpot₀,
          hfEnd, st, f, I, hf, hI_ne, hI_sub, hI_closed,
          fun j => (hp_mono j).trans ((hp_st_Mid j).trans (le_of_eq (congrFun hpE j).symm)),
          fun i => (hr_mono i).trans ((hr_st_Mid i).trans (hr_le i)),
          by rw [hactE]; exact (Finset.erase_subset _ _).trans (hactMid.trans hact_sub),
          (hpotE.trans hpot_Mid_le).trans hpot_le,
          δ, hδ_ge, hδ_pos, ⟨iMax, hiMax_act, hiMax_eq.symm⟩, δk, hδk_le, hδk_ach, hchain, hpre,
          θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
          hfMid, i₀, hi₀I, hα1, hpE, hactE, hrE⟩⟩⟩
      · refine ⟨stEnd, fEnd, .typeIII, ⟨⟨k, hk1, hkJ.trans (Finset.card_le_univ _), hf₀, hpot₀,
          hfEnd, st, f, I, hf, hI_ne, hI_sub, hI_closed,
          fun j => (hp_mono j).trans ((hp_st_Mid j).trans (le_of_eq (congrFun hpE j).symm)),
          fun i => (hr_mono i).trans ((hr_st_Mid i).trans (hr_le i)),
          by rw [hactE]; exact hactMid.trans hact_sub,
          (hpotE.trans hpot_Mid_le).trans hpot_le,
          δ, hδ_ge, hδ_pos, ⟨iMax, hiMax_act, hiMax_eq.symm⟩, δk, hδk_le, hδk_ach, hchain, hpre,
          θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, hIkeep, hUinv, hf_feasMid, hpotMid_f,
          hfMid, i₀, hi₀I, hα1, hpE, hactE, β, S, T, hβp, hβl, hrE, hcl, hi₀n, hSn, hTt, hSt⟩⟩⟩

end PhaseExecution

/-! ### Lemmas 6, 7, and 8: Phase Potential Drop and Count Bounds -/

section PhasePotentialBounds

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Helper: `potential st₀.capB f₀ ≤ n * delta0²` whenever `∀ i, surplus st₀.capB f₀ i ≤ delta0`. -/
private theorem pot_le_card_mul_delta_sq {M : ArcticAuction B G} {st₀ : AlgState M}
    {f₀ : G → B → ℝ} (hf₀ : IsFeasibleBipFlow st₀.p st₀.capB st₀.edge f₀) {δ : ℝ}
    (hδ : ∀ i : B, surplus st₀.capB f₀ i ≤ δ) :
    potential st₀.capB f₀ ≤ (Fintype.card B : ℝ) * δ ^ 2 := by
  rw [potential_eq_sum]
  calc ∑ i : B, (surplus st₀.capB f₀ i) ^ 2
      ≤ ∑ _i : B, δ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h0 := surplus_nonneg hf₀ i
        nlinarith [hδ i]
    _ = (Fintype.card B : ℝ) * δ ^ 2 := by simp

private theorem PhaseStep.card_buyers_pos [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ} {kind : PhaseType}
    (hstep : PhaseStep st₀ stEnd f₀ fEnd kind) :
    (0 : ℝ) < (Fintype.card B : ℝ) := by
  have hle := pot_le_card_mul_delta_sq hstep.f₀_bal.1 hstep.delta0_eq
  by_contra h
  push Not at h
  have hz : (Fintype.card B : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
  nlinarith [hstep.pot₀_pos]

/-- **Lemma 6** (`lem.No-I-phases`, unconditional version handling arbitrary `n, m ≥ 1` and
possible `Z`-absorption): every Type I phase decreases the potential by at least a factor of
`1 - 1 / (4 * n * max n m²)`. -/
theorem typeI_phase_potential_drop [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ}
    (hstep : PhaseStep st₀ stEnd f₀ fEnd .typeI) :
    potential stEnd.capB fEnd ≤
      potential st₀.capB f₀ * (1 - 1 /
        (4 * (Fintype.card B : ℝ) * max (Fintype.card B : ℝ) ((Fintype.card G : ℝ) ^ 2))) := by
  classical
  set n : ℝ := (Fintype.card B : ℝ)
  set m : ℝ := (Fintype.card G : ℝ)
  set δ : ℝ := hstep.delta0
  set δp : ℝ := hstep.deltaPre
  have hpot_le_nδ : potential st₀.capB f₀ ≤ n * δ ^ 2 :=
    pot_le_card_mul_delta_sq hstep.f₀_bal.1 hstep.delta0_eq
  have hn_pos : 0 < n := hstep.card_buyers_pos
  have hm_pos : 0 < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (hstep.iters_pos.trans hstep.iters_le_goods))
  have hM_pos : 0 < max n (m ^ 2) := lt_of_lt_of_le hn_pos (le_max_left _ _)
  have hden_pos : 0 < 4 * n * max n (m ^ 2) := by positivity
  obtain ⟨θ, stMid, fMid, hθ1, hpMid, hactMid, hIMid, hrMid, _, _, hfPre_feasMid, hpotMid_f,
      hfMid, hstEq, hfEq, S, hSJ, hSne, hStight⟩ := hstep.final_event
  rw [hstEq, hfEq]
  have hpot_End_le_Pre : potential stMid.capB fMid ≤ potential hstep.stPre.capB hstep.fPre :=
    (hfMid.2 hstep.fPre hfPre_feasMid).trans hpotMid_f
  suffices hdrop : potential st₀.capB f₀ / (4 * n * max n (m ^ 2)) ≤
      potential st₀.capB f₀ - potential stMid.capB fMid by
    have : potential st₀.capB f₀ * (1 - 1 / (4 * n * max n (m ^ 2))) =
        potential st₀.capB f₀ - potential st₀.capB f₀ / (4 * n * max n (m ^ 2)) := by ring
    linarith
  by_cases hhalf : δp ≤ δ / 2
  · -- Subcase A: `δPre ≤ δ / 2`, so the `iters - 1` new-edge iterations already dropped `Φ`.
    rcases hstep.pre_drop with ⟨_, _, _, hδeq⟩ | ⟨hk2, hpre_drop⟩
    · linarith [hstep.delta0_pos]
    · have hk1_pos : (0 : ℝ) < ((hstep.iters - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_le_m : ((hstep.iters - 1 : ℕ) : ℝ) ≤ m :=
        Nat.cast_le.mpr (by have := hstep.iters_le_goods; omega)
      have hdiff_ge : δ / 2 ≤ max 0 (δ - δp) :=
        (by linarith : δ / 2 ≤ δ - δp).trans (le_max_right _ _)
      have hratio : δ / (2 * m) ≤ max 0 (δ - δp) / ((hstep.iters - 1 : ℕ) : ℝ) := by
        calc δ / (2 * m) = (δ / 2) / m := by ring
          _ ≤ (δ / 2) / ((hstep.iters - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by linarith [hstep.delta0_pos]) hk1_pos hk1_le_m
          _ ≤ max 0 (δ - δp) / ((hstep.iters - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hdiff_ge hk1_pos.le
      have hsq : δ ^ 2 / (4 * m ^ 2) ≤ (max 0 (δ - δp) / ((hstep.iters - 1 : ℕ) : ℝ)) ^ 2 := by
        have h1 : (δ / (2 * m)) ^ 2 ≤ (max 0 (δ - δp) / ((hstep.iters - 1 : ℕ) : ℝ)) ^ 2 := by
          nlinarith [div_nonneg hstep.delta0_pos.le (by positivity : (0 : ℝ) ≤ 2 * m)]
        have h2 : (δ / (2 * m)) ^ 2 = δ ^ 2 / (4 * m ^ 2) := by ring
        linarith
      have hpot_div : potential st₀.capB f₀ / (4 * n * max n (m ^ 2)) ≤ δ ^ 2 / (4 * m ^ 2) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        have h1 : m ^ 2 ≤ max n (m ^ 2) := le_max_right _ _
        have h2 : 4 * n * δ ^ 2 * m ^ 2 ≤ 4 * n * δ ^ 2 * max n (m ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith [hpot_le_nδ, sq_nonneg m]
      linarith
  · -- Subcase B: `δ / 2 < δPre`; total price increase on `S` is `≥ δPre > δ / 2`, so by
    -- `potential_add_sq_le` + Cauchy–Schwarz, `Φ` drops by at least `(δ / 2)² / n = δ² / (4 n)`.
    push Not at hhalf
    let E_I : B → G → Prop := fun i j => i ∈ hstep.IPre ∧ hstep.stPre.edge i j
    let T : Finset B := neighborG E_I S
    obtain ⟨j₀, hj₀S⟩ := hSne
    obtain ⟨i₀, hi₀I, hE₀⟩ := mem_neighborB.mp (hSJ hj₀S)
    have hi₀T : i₀ ∈ T := mem_neighborG.mpr ⟨j₀, hj₀S, hi₀I, hE₀⟩
    have hsatPre : ∀ j : G, goodFlow hstep.fPre j = hstep.stPre.p j := fun j =>
      hstep.fPre_bal.isMaxFlow.goodFlow_eq hstep.stPre.price_nonneg hstep.stPre.capB_nonneg
        (hstep.stPre.capB_eq_leftover.symm ▸ hstep.stPre.invariant) j
    have hsatMid : ∀ j : G, goodFlow fMid j = stMid.p j := fun j =>
      hfMid.isMaxFlow.goodFlow_eq stMid.price_nonneg stMid.capB_nonneg
        (stMid.capB_eq_leftover.symm ▸ stMid.invariant) j
    have hfPre_out : ∀ j ∈ neighborB hstep.stPre.edge hstep.IPre, ∀ b ∉ hstep.IPre,
        hstep.fPre j b = 0 := fun j hj b hb =>
      flow_zero_from_neighborB_of_no_resPath hstep.fPre_bal.1 hstep.IPre hstep.IPre_closed hj hb
    have hwPre_le : worthG hstep.stPre.p S ≤
        worthB hstep.stPre.capB T - ∑ i ∈ T, surplus hstep.stPre.capB hstep.fPre i := by
      have hsum_surp : worthB hstep.stPre.capB T - ∑ i ∈ T, surplus hstep.stPre.capB hstep.fPre i =
          ∑ i ∈ T, buyerFlow hstep.fPre i := by
        rw [worthB_eq_sum]
        simp only [surplus_eq_sub_buyerFlow, Finset.sum_sub_distrib]
        ring
      rw [hsum_surp, worthG_eq_sum]
      calc ∑ j ∈ S, hstep.stPre.p j
          = ∑ j ∈ S, goodFlow hstep.fPre j := Finset.sum_congr rfl fun j _ => (hsatPre j).symm
        _ = ∑ j ∈ S, ∑ i ∈ T, hstep.fPre j i := by
            refine Finset.sum_congr rfl fun j hjS => by
              rw [goodFlow_eq_sum]
              refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
              by_cases hiI : i ∈ hstep.IPre
              · exact hstep.fPre_bal.1.2.1 j i fun hE =>
                  hi (mem_neighborG.mpr ⟨j, hjS, hiI, hE⟩)
              · exact hfPre_out j (hSJ hjS) i hiI
        _ = ∑ i ∈ T, ∑ j ∈ S, hstep.fPre j i := Finset.sum_comm
        _ ≤ ∑ i ∈ T, buyerFlow hstep.fPre i := Finset.sum_le_sum fun i _ => by
            rw [buyerFlow_eq_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun j _ _ => hstep.fPre_bal.1.1 j i
    have hwT_eq : worthB stMid.capB T = worthB hstep.stPre.capB T := by
      rw [worthB_eq_sum, worthB_eq_sum]
      exact Finset.sum_congr rfl fun i hi => by
        obtain ⟨_, _, hiI, _⟩ := mem_neighborG.mp hi
        simp [AlgState.capB_eq, hrMid i (hIMid hiI)]
    have hsurp_T_ge : δp ≤ ∑ i ∈ T, surplus hstep.stPre.capB hstep.fPre i :=
      (hstep.deltaPre_le i₀ hi₀I).trans
        (Finset.single_le_sum (fun i _ => surplus_nonneg hstep.fPre_bal.1 i) hi₀T)
    have hprice_diff_S : δp ≤ worthG stMid.p S - worthG hstep.stPre.p S := by
      linarith [hStight, hwT_eq, hwPre_le, hsurp_T_ge]
    have hp_le_Mid : ∀ j : G, hstep.stPre.p j ≤ stMid.p j := fun j => by
      rw [hpMid]; dsimp only; split_ifs; exacts [by nlinarith [hstep.stPre.price_pos j], le_rfl]
    have hsum_diff_eq : ∑ i : B, (surplus stMid.capB hstep.fPre i - surplus stMid.capB fMid i) =
        ∑ j : G, (stMid.p j - hstep.stPre.p j) := by
      have h1 : ∀ i : B, surplus stMid.capB hstep.fPre i - surplus stMid.capB fMid i =
          buyerFlow fMid i - buyerFlow hstep.fPre i := fun i => by
        simp only [surplus_eq_sub_buyerFlow]; ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← flowValue_eq_sum_buyerFlow, ← flowValue_eq_sum_buyerFlow,
        flowValue_eq_sum_goodFlow, flowValue_eq_sum_goodFlow,
        Finset.sum_congr rfl (fun j _ => hsatMid j), Finset.sum_congr rfl (fun j _ => hsatPre j),
        Finset.sum_sub_distrib]
    have hsum_ge : δ / 2 ≤
        ∑ i : B, (surplus stMid.capB hstep.fPre i - surplus stMid.capB fMid i) := by
      rw [hsum_diff_eq]
      have hS_le : worthG stMid.p S - worthG hstep.stPre.p S ≤
          ∑ j : G, (stMid.p j - hstep.stPre.p j) := by
        rw [worthG_eq_sum, worthG_eq_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun j _ _ => by linarith [hp_le_Mid j]
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq
      (fun i : B => surplus stMid.capB hstep.fPre i - surplus stMid.capB fMid i)
    have hsum_sq_eq : ∑ i : B, (surplus stMid.capB fMid i - surplus stMid.capB hstep.fPre i) ^ 2 =
        ∑ i : B, (surplus stMid.capB hstep.fPre i - surplus stMid.capB fMid i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hbal_drop := hfMid.potential_add_sq_le hfPre_feasMid
    have hpot_Pre_le_0 : potential hstep.stPre.capB hstep.fPre ≤ potential st₀.capB f₀ := by
      rcases hstep.pre_drop with ⟨_, hstP, hfP, _⟩ | ⟨_, hpd⟩
      · rw [hstP, hfP]
      · nlinarith [sq_nonneg (max 0 (δ - δp) / ((hstep.iters - 1 : ℕ) : ℝ))]
    have hsq_ge : δ ^ 2 / (4 * n) ≤
        ∑ i : B, (surplus stMid.capB fMid i - surplus stMid.capB hstep.fPre i) ^ 2 := by
      rw [hsum_sq_eq, div_le_iff₀ (by positivity)]
      have h1 : (δ / 2) ^ 2 ≤
          (∑ i : B, (surplus stMid.capB hstep.fPre i - surplus stMid.capB fMid i)) ^ 2 := by
        nlinarith [hstep.delta0_pos]
      nlinarith
    have hpot_div : potential st₀.capB f₀ / (4 * n * max n (m ^ 2)) ≤ δ ^ 2 / (4 * n) := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h1 : n ≤ max n (m ^ 2) := le_max_left _ _
      have h2 : 4 * n * δ ^ 2 * n ≤ 4 * n * δ ^ 2 * max n (m ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith [hpot_le_nδ, hn_pos]
    linarith [hbal_drop, hpotMid_f, hpot_Pre_le_0, hsq_ge, hpot_div]

/-- **Lemma 6** (`lem.No-I-phases`, `m ≤ n` specialization matching `main.tex:1208`): when
`m ≤ n`, every Type I phase decreases `Φ` by at least a factor of `1 - 1 / (4 * n³)`. -/
theorem typeI_phase_potential_drop_of_le [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ}
    (hstep : PhaseStep st₀ stEnd f₀ fEnd .typeI) (hmn : Fintype.card G ≤ Fintype.card B) :
    potential stEnd.capB fEnd ≤
      potential st₀.capB f₀ * (1 - 1 / (4 * (Fintype.card B : ℝ) ^ 3)) := by
  have hbase := typeI_phase_potential_drop hstep
  set n : ℝ := (Fintype.card B : ℝ)
  set m : ℝ := (Fintype.card G : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (hstep.iters_pos.trans hstep.iters_le_goods)
  have hm_le_n : m ≤ n := Nat.cast_le.mpr hmn
  have hn_ge1 : (1 : ℝ) ≤ n := hm_ge1.trans hm_le_n
  have hmax_le : max n (m ^ 2) ≤ n ^ 2 := max_le (by nlinarith) (by nlinarith)
  have hden_le : 4 * n * max n (m ^ 2) ≤ 4 * n ^ 3 := by nlinarith
  have hdiv : 1 / (4 * n ^ 3) ≤ 1 / (4 * n * max n (m ^ 2)) :=
    one_div_le_one_div_of_le (by positivity) hden_le
  nlinarith [hstep.pot₀_pos]

/-- **Lemma 6** (`lem.No-I-phases`, sharper `Z`-free case matching `main.tex:1032`): whenever some
buyer in `IPre` reaches zero surplus at the end of a Type I phase, `Φ` decreases by at least a
factor of `1 - 1 / (n * m²)` (hence `1 - 1 / n³` when `m ≤ n`). -/
theorem typeI_phase_potential_drop_zero_surplus [DecidableEq B] [DecidableEq G]
    {M : ArcticAuction B G} {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ}
    (hstep : PhaseStep st₀ stEnd f₀ fEnd .typeI)
    (hzero : ∃ i ∈ hstep.IPre, surplus stEnd.capB fEnd i = 0) :
    potential stEnd.capB fEnd ≤
      potential st₀.capB f₀ * (1 - 1 / ((Fintype.card B : ℝ) * (Fintype.card G : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card B : ℝ) := hstep.card_buyers_pos
  have hpot_le_nδ : potential st₀.capB f₀ ≤ (Fintype.card B : ℝ) * hstep.delta0 ^ 2 :=
    pot_le_card_mul_delta_sq hstep.f₀_bal.1 hstep.delta0_eq
  set n : ℝ := (Fintype.card B : ℝ)
  set m : ℝ := (Fintype.card G : ℝ)
  set δ : ℝ := hstep.delta0
  set δp : ℝ := hstep.deltaPre
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (hstep.iters_pos.trans hstep.iters_le_goods)
  obtain ⟨θ, stMid, fMid, _, _, _, hIMid, hrMid, _, _, hfPre_feasMid, hpotMid_f, hfMid,
      hstEq, hfEq, _, _, _, _⟩ := hstep.final_event
  rw [hstEq, hfEq]
  obtain ⟨i₁, hi₁I, hi₁_zero⟩ := hzero
  rw [hstEq, hfEq] at hi₁_zero
  have hsurp_eq : surplus stMid.capB hstep.fPre i₁ = surplus hstep.stPre.capB hstep.fPre i₁ := by
    simp [surplus_eq_sub_buyerFlow, AlgState.capB_eq, hrMid i₁ (hIMid hi₁I)]
  have hσ : surplus stMid.capB fMid i₁ =
      surplus stMid.capB hstep.fPre i₁ - surplus hstep.stPre.capB hstep.fPre i₁ := by
    rw [hi₁_zero, hsurp_eq, sub_self]
  have hL4 := surplus_decrease_potential_le hfPre_feasMid hfMid hσ
  have hδp_le : δp ≤ surplus hstep.stPre.capB hstep.fPre i₁ := hstep.deltaPre_le i₁ hi₁I
  have hδp_nn : 0 ≤ δp := by
    obtain ⟨i', _, hi'eq⟩ := hstep.deltaPre_achieved
    dsimp only [δp]; rw [← hi'eq]; exact surplus_nonneg hstep.fPre_bal.1 i'
  have hdrop_last : potential stMid.capB fMid ≤ potential hstep.stPre.capB hstep.fPre - δp ^ 2 := by
    nlinarith [hpotMid_f]
  suffices hdrop : potential st₀.capB f₀ / (n * m ^ 2) ≤
      potential st₀.capB f₀ - potential stMid.capB fMid by
    have : potential st₀.capB f₀ * (1 - 1 / (n * m ^ 2)) =
        potential st₀.capB f₀ - potential st₀.capB f₀ / (n * m ^ 2) := by ring
    linarith
  have hpot_div : potential st₀.capB f₀ / (n * m ^ 2) ≤ δ ^ 2 / m ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpot_le_nδ]
  rcases hstep.pre_drop with ⟨_, hstPre, hfPre, hδeq⟩ | ⟨hk2, hpre_drop⟩
  · have hδeq' : δp = δ := hδeq
    rw [hstPre, hfPre, hδeq'] at hdrop_last
    have h1 : δ ^ 2 / m ^ 2 ≤ δ ^ 2 :=
      div_le_self (sq_nonneg δ) (by nlinarith)
    linarith [hdrop_last, h1, hpot_div]
  · set a : ℝ := max 0 (δ - δp)
    have ha_nn : 0 ≤ a := le_max_left _ _
    have hk1_pos : (0 : ℝ) < ((hstep.iters - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (hstep.iters : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_eq : ((hstep.iters - 1 : ℕ) : ℝ) + 1 = (hstep.iters : ℝ) := by
      have : (hstep.iters - 1) + 1 = hstep.iters := by omega
      exact_mod_cast this
    have hk_le_m : (hstep.iters : ℝ) ≤ m := Nat.cast_le.mpr hstep.iters_le_goods
    set Mmax : ℝ := max (a / ((hstep.iters - 1 : ℕ) : ℝ)) δp
    have hM_nn : 0 ≤ Mmax := le_trans hδp_nn (le_max_right _ _)
    have hδ_le_kM : δ ≤ (hstep.iters : ℝ) * Mmax := by
      have h1 : a ≤ ((hstep.iters - 1 : ℕ) : ℝ) * Mmax := by
        have := (div_le_iff₀ hk1_pos).mp (le_max_left (a / ((hstep.iters - 1 : ℕ) : ℝ)) δp)
        linarith
      have h2 : δp ≤ Mmax := le_max_right _ _
      have h3 : δ - δp ≤ a := le_max_right _ _
      nlinarith
    have hδ_div : δ / m ≤ Mmax := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsq_le : δ ^ 2 / m ^ 2 ≤ Mmax ^ 2 := by
      have h1 : (δ / m) ^ 2 ≤ Mmax ^ 2 := by
        nlinarith [div_nonneg hstep.delta0_pos.le (by positivity : (0 : ℝ) ≤ m)]
      have h2 : (δ / m) ^ 2 = δ ^ 2 / m ^ 2 := by ring
      linarith
    have hpot_Pre_le_0 : potential hstep.stPre.capB hstep.fPre ≤ potential st₀.capB f₀ := by
      nlinarith [sq_nonneg (a / ((hstep.iters - 1 : ℕ) : ℝ))]
    have hpot_End_le_Pre : potential stMid.capB fMid ≤ potential hstep.stPre.capB hstep.fPre := by
      nlinarith [sq_nonneg δp]
    rcases le_total (a / ((hstep.iters - 1 : ℕ) : ℝ)) δp with hle | hle
    · dsimp only [Mmax] at hsq_le; rw [max_eq_right hle] at hsq_le; linarith
    · dsimp only [Mmax] at hsq_le; rw [max_eq_left hle] at hsq_le; linarith

/-- Helper: active buyers are monotonically non-increasing along any `IterChain`. -/
theorem IterChain.active_sub [DecidableEq G] {M : ArcticAuction B G} {k : ℕ}
    {st₀ st₁ : AlgState M} {f₀ f₁ : G → B → ℝ} {I₀ I₁ : Finset B}
    (hchain : IterChain k st₀ f₀ I₀ st₁ f₁ I₁) :
    st₁.active ⊆ st₀.active := by
  induction hchain with
  | nil _ _ _ => exact subset_rfl
  | snoc _ hiter ih => exact hiter.active_sub.trans ih

/-- **Lemma 7** (`lem.TypeII-count`): in any finite execution trace of `K` phases of Algorithm 1,
the number of Type II phases is at most `n = |B|` (each Type II phase strictly removes an active
buyer and no phase ever adds an active buyer). -/
theorem typeII_phase_count_le [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {K : ℕ} (sts : Fin (K + 1) → AlgState M) (fs : Fin (K + 1) → G → B → ℝ)
    (kinds : Fin K → PhaseType)
    (hsteps : ∀ t : Fin K, PhaseStep (sts t.castSucc) (sts t.succ) (fs t.castSucc) (fs t.succ)
      (kinds t)) :
    (Finset.univ.filter fun t : Fin K => kinds t = .typeII).card ≤ Fintype.card B := by
  have hcard_drop : ∀ t : Fin K,
      (sts t.succ).active.card + (if kinds t = .typeII then 1 else 0) ≤
        (sts t.castSucc).active.card := by
    intro t
    have hst := hsteps t
    split_ifs with hII
    · rw [hII] at hst
      obtain ⟨_, stMid, _, _, _, hactMid, hIMid, _, _, _, _, _, _, i₀, hi₀I, _, _, hactE, _⟩ :=
        hst.final_event
      have hmem : i₀ ∈ stMid.active := hIMid hi₀I
      have h1 : (sts t.succ).active.card + 1 = stMid.active.card := by
        rw [hactE, Finset.card_erase_add_one hmem]
      have h2 : stMid.active.card ≤ hst.stPre.active.card := Finset.card_le_card hactMid
      have h3 : hst.stPre.active.card ≤ (sts t.castSucc).active.card :=
        Finset.card_le_card hst.chain.active_sub
      omega
    · exact Finset.card_le_card hst.active_sub
  have htel : ∀ m : ℕ, ∀ (hm : m ≤ K),
      (sts ⟨m, Nat.lt_succ_of_le hm⟩).active.card +
        (Finset.univ.filter fun t : Fin K => t.1 < m ∧ kinds t = .typeII).card ≤
      (sts ⟨0, Nat.zero_lt_succ K⟩).active.card := by
    intro m
    induction m with
    | zero =>
      intro _
      have hempty : (Finset.univ.filter fun t : Fin K => t.1 < 0 ∧ kinds t = .typeII) = ∅ := by
        ext t; simp
      rw [hempty, Finset.card_empty, add_zero]
    | succ m ih =>
      intro hm
      have hlt : m < K := hm
      let t₀ : Fin K := ⟨m, hlt⟩
      have hdrop := hcard_drop t₀
      have hih := ih (Nat.le_of_lt hlt)
      have hfilt : (Finset.univ.filter fun t : Fin K => t.1 < m + 1 ∧ kinds t = .typeII).card =
          (Finset.univ.filter fun t : Fin K => t.1 < m ∧ kinds t = .typeII).card +
            (if kinds t₀ = .typeII then 1 else 0) := by
        split_ifs with hII
        · have heq : (Finset.univ.filter fun t : Fin K => t.1 < m + 1 ∧ kinds t = .typeII) =
              insert t₀ (Finset.univ.filter fun t : Fin K => t.1 < m ∧ kinds t = .typeII) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, t₀]
            constructor
            · rintro ⟨hlt', hk⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
              · exact Or.inr ⟨h, hk⟩
              · exact Or.inl h
            · rintro (rfl | ⟨h, hk⟩)
              · exact ⟨Nat.lt_succ_self _, hII⟩
              · exact ⟨Nat.lt_succ_of_lt h, hk⟩
          rw [heq, Finset.card_insert_of_notMem (by simp [t₀])]
        · rw [add_zero]
          congr 1; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt', hk⟩
            refine ⟨?_, hk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
            · exact h
            · exfalso; exact hII (by have : t = t₀ := Fin.ext h; rwa [← this])
          · rintro ⟨h, hk⟩; exact ⟨Nat.lt_succ_of_lt h, hk⟩
      rw [hfilt]
      change (sts t₀.succ).active.card + _ ≤ _
      have hcast : sts ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ = sts t₀.castSucc := rfl
      rw [hcast] at hih
      omega
  have hfull := htel K le_rfl
  have heq : (Finset.univ.filter fun t : Fin K => t.1 < K ∧ kinds t = .typeII) =
      (Finset.univ.filter fun t : Fin K => kinds t = .typeII) := by
    ext t; simp
  rw [heq] at hfull
  have hleB : (sts ⟨0, Nat.zero_lt_succ K⟩).active.card ≤ Fintype.card B := Finset.card_le_univ _
  omega

/-- **Lemma 8** (`lem.No-III-phases`): every Type III phase decreases the potential by at least
a factor of `1 - 1 / (4 * n * m²)` for all `n, m ≥ 1`. -/
theorem typeIII_phase_potential_drop [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ}
    (hstep : PhaseStep st₀ stEnd f₀ fEnd .typeIII) :
    potential stEnd.capB fEnd ≤
      potential st₀.capB f₀ * (1 - 1 / (4 * (Fintype.card B : ℝ) * (Fintype.card G : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card B : ℝ) := hstep.card_buyers_pos
  have hpot_le_nδ : potential st₀.capB f₀ ≤ (Fintype.card B : ℝ) * hstep.delta0 ^ 2 :=
    pot_le_card_mul_delta_sq hstep.f₀_bal.1 hstep.delta0_eq
  set n : ℝ := (Fintype.card B : ℝ)
  set m : ℝ := (Fintype.card G : ℝ)
  set δ : ℝ := hstep.delta0
  set δp : ℝ := hstep.deltaPre
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (hstep.iters_pos.trans hstep.iters_le_goods)
  obtain ⟨θ, stMid, fMid, _, _, _, hIMid, hrMid, _, _, hfPre_feasMid, hpotMid_f, hfMid,
      i₀, hi₀I, _, hpE, hactE, β, S, T, hβp, hβl, hrE, hclosed, hi₀_nb, _, hTtight, _⟩ :=
    hstep.final_event
  have hcap_eq : stEnd.capB = Function.update stMid.capB i₀ β := by
    ext i; rw [AlgState.capB_eq, hrE]
    by_cases h : i = i₀
    · subst h; simp
    · simp [AlgState.capB_eq, h]
  have hedge_eq : stEnd.edge = stMid.edge := AlgState.edge_congr hpE hactE
  have hinv'' : SatisfiesInvariant stMid.p (Function.update stMid.capB i₀ β) stMid.edge := by
    have h := stEnd.invariant
    rw [← AlgState.capB_eq_leftover, hcap_eq, hpE, hactE] at h
    exact h
  have hfEnd' : IsBalancedFlow stMid.p (Function.update stMid.capB i₀ β) stMid.edge fEnd := by
    have h := hstep.fEnd_bal
    rw [hcap_eq, hpE, hedge_eq] at h
    exact h
  have hTtight' : worthG stMid.p S = worthB (Function.update stMid.capB i₀ β) T := by
    simpa only [hpE, hcap_eq] using hTtight
  have hdrop_part : potential stEnd.capB fEnd ≤
      potential stMid.capB fMid - (surplus stMid.capB fMid i₀) ^ 2 := by
    rw [hcap_eq]
    exact partial_return_potential_le stMid.price_nonneg stMid.capB_nonneg hβp hβl hinv''
      hclosed (hclosed hi₀_nb) hTtight' hfMid.1 hfEnd'
  set γ : ℝ := surplus stMid.capB fMid i₀
  have hγ_nn : 0 ≤ γ := surplus_nonneg hfMid.1 i₀
  have hpot_Mid_le_Pre : potential stMid.capB fMid ≤ potential hstep.stPre.capB hstep.fPre :=
    (hfMid.2 hstep.fPre hfPre_feasMid).trans hpotMid_f
  have hsurp_eq : surplus stMid.capB hstep.fPre i₀ = surplus hstep.stPre.capB hstep.fPre i₀ := by
    simp [surplus_eq_sub_buyerFlow, AlgState.capB_eq, hrMid i₀ (hIMid hi₀I)]
  have hdrop_mid : potential stMid.capB fMid ≤
      potential hstep.stPre.capB hstep.fPre - (max 0 (δp - γ)) ^ 2 := by
    rcases le_or_gt (δp - γ) 0 with hle0 | hpos
    · rw [max_eq_left hle0]; simp [hpot_Mid_le_Pre]
    · rw [max_eq_right hpos.le]
      have hσ : surplus stMid.capB fMid i₀ =
          surplus stMid.capB hstep.fPre i₀ - (surplus hstep.stPre.capB hstep.fPre i₀ - γ) := by
        rw [hsurp_eq]; ring
      have hL4 := surplus_decrease_potential_le hfPre_feasMid hfMid hσ
      have hge : δp - γ ≤ surplus hstep.stPre.capB hstep.fPre i₀ - γ := by
        linarith [hstep.deltaPre_le i₀ hi₀I]
      nlinarith [hpotMid_f]
  suffices hdrop : potential st₀.capB f₀ / (4 * n * m ^ 2) ≤
      potential st₀.capB f₀ - potential stEnd.capB fEnd by
    have : potential st₀.capB f₀ * (1 - 1 / (4 * n * m ^ 2)) =
        potential st₀.capB f₀ - potential st₀.capB f₀ / (4 * n * m ^ 2) := by ring
    linarith
  have hpot_div : potential st₀.capB f₀ / (4 * n * m ^ 2) ≤ δ ^ 2 / (4 * m ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpot_le_nδ]
  set b : ℝ := max 0 (δp - γ)
  have hb_nn : 0 ≤ b := le_max_left _ _
  have hpot_End_le_Mid : potential stEnd.capB fEnd ≤ potential stMid.capB fMid := by
    nlinarith [sq_nonneg γ]
  rcases hstep.pre_drop with ⟨_, hstPre, hfPre, hδeq⟩ | ⟨hk2, hpre_drop⟩
  · -- `iters = 1`, so `δp = δ` and `δ ≤ b + γ ≤ 2 * max b γ`.
    have hδeq' : δp = δ := hδeq
    rw [hstPre, hfPre] at hpot_Mid_le_Pre hdrop_mid
    set Mmax : ℝ := max b γ
    have hM_nn : 0 ≤ Mmax := le_trans hγ_nn (le_max_right _ _)
    have hδ_le : δ ≤ 2 * Mmax := by
      have h1 : δ - γ ≤ b := by rw [← hδeq']; exact le_max_right _ _
      linarith [le_max_left b γ, le_max_right b γ]
    have hsq_le : δ ^ 2 / (4 * m ^ 2) ≤ Mmax ^ 2 := by
      have h1 : δ ^ 2 / 4 ≤ Mmax ^ 2 := by nlinarith [hstep.delta0_pos]
      have h2 : δ ^ 2 / (4 * m ^ 2) ≤ δ ^ 2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num) (by nlinarith)
      linarith
    rcases le_total b γ with hle | hle
    · dsimp only [Mmax] at hsq_le; rw [max_eq_right hle] at hsq_le
      linarith [hdrop_part, hpot_Mid_le_Pre, hpot_div]
    · dsimp only [Mmax] at hsq_le; rw [max_eq_left hle] at hsq_le
      linarith [hdrop_mid, hpot_End_le_Mid, hpot_div]
  · -- `2 ≤ iters ≤ m`, so `(iters - 1) + 1 + 1 = iters + 1 ≤ 2 * m`.
    set a : ℝ := max 0 (δ - δp)
    have ha_nn : 0 ≤ a := le_max_left _ _
    have hk1_pos : (0 : ℝ) < ((hstep.iters - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_eq : ((hstep.iters - 1 : ℕ) : ℝ) + 2 = (hstep.iters : ℝ) + 1 := by
      have : (hstep.iters - 1) + 2 = hstep.iters + 1 := by omega
      exact_mod_cast this
    have hk_le_2m : (hstep.iters : ℝ) + 1 ≤ 2 * m := by
      have : (hstep.iters : ℝ) ≤ m := Nat.cast_le.mpr hstep.iters_le_goods
      linarith
    set Mmax : ℝ := max (a / ((hstep.iters - 1 : ℕ) : ℝ)) (max b γ)
    have hM_nn : 0 ≤ Mmax := le_trans hγ_nn ((le_max_right b γ).trans (le_max_right _ _))
    have hδ_le : δ ≤ 2 * m * Mmax := by
      have h1 : a ≤ ((hstep.iters - 1 : ℕ) : ℝ) * Mmax := by
        have := (div_le_iff₀ hk1_pos).mp (le_max_left (a / ((hstep.iters - 1 : ℕ) : ℝ)) (max b γ))
        linarith
      have h2 : b ≤ Mmax := (le_max_left b γ).trans (le_max_right _ _)
      have h3 : γ ≤ Mmax := (le_max_right b γ).trans (le_max_right _ _)
      have h4 : δ ≤ a + b + γ := by
        linarith [le_max_right 0 (δ - δp), le_max_right 0 (δp - γ)]
      nlinarith
    have hsq_le : δ ^ 2 / (4 * m ^ 2) ≤ Mmax ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hstep.delta0_pos]
    have hpot_Pre_le_0 : potential hstep.stPre.capB hstep.fPre ≤ potential st₀.capB f₀ := by
      nlinarith [sq_nonneg (a / ((hstep.iters - 1 : ℕ) : ℝ))]
    rcases le_total (a / ((hstep.iters - 1 : ℕ) : ℝ)) (max b γ) with hle1 | hle1
    · dsimp only [Mmax] at hsq_le; rw [max_eq_right hle1] at hsq_le
      rcases le_total b γ with hle2 | hle2
      · rw [max_eq_right hle2] at hsq_le
        linarith [hdrop_part, hpot_Mid_le_Pre, hpot_Pre_le_0, hpot_div]
      · rw [max_eq_left hle2] at hsq_le
        linarith [hdrop_mid, hpot_End_le_Mid, hpot_Pre_le_0, hpot_div]
    · dsimp only [Mmax] at hsq_le; rw [max_eq_left hle1] at hsq_le
      linarith [hpre_drop, hpot_Mid_le_Pre, hpot_End_le_Mid, hpot_div]

/-- **Lemma 8** (`lem.No-III-phases`, `m ≤ n` specialization matching `main.tex:1128`): when
`m ≤ n`, every Type III phase decreases `Φ` by at least a factor of `1 - 1 / (4 * n³)`. -/
theorem typeIII_phase_potential_drop_of_le [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {st₀ stEnd : AlgState M} {f₀ fEnd : G → B → ℝ}
    (hstep : PhaseStep st₀ stEnd f₀ fEnd .typeIII) (hmn : Fintype.card G ≤ Fintype.card B) :
    potential stEnd.capB fEnd ≤
      potential st₀.capB f₀ * (1 - 1 / (4 * (Fintype.card B : ℝ) ^ 3)) := by
  have hbase := typeIII_phase_potential_drop hstep
  set n : ℝ := (Fintype.card B : ℝ)
  set m : ℝ := (Fintype.card G : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (hstep.iters_pos.trans hstep.iters_le_goods)
  have hm_le_n : m ≤ n := Nat.cast_le.mpr hmn
  have hn_ge1 : (1 : ℝ) ≤ n := hm_ge1.trans hm_le_n
  have hden_le : 4 * n * m ^ 2 ≤ 4 * n ^ 3 := by
    have hsq : m ^ 2 ≤ n ^ 2 := by nlinarith
    nlinarith
  have hdiv : 1 / (4 * n ^ 3) ≤ 1 / (4 * n * m ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hden_le
  nlinarith [hstep.pot₀_pos]

end PhasePotentialBounds

end Papers.arxiv_2511_21637
