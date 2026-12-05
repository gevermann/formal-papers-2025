module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.AuxTree
public import Papers.arxiv_2504_17887.QPTAS

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Parameterized Algorithm (`Lemma costofthesolution`, `Theorem parametrizedAlgorithm`)

Implements Algorithm 1 (`\textsc{CreateDecisionTree}`, `main.tex:250-285`) as `createDecisionTree`
and its top-level wrapper **`parametrizedSearchDT`** in `Cslib.Algorithms.Lean.TimeM ℕ`.

Proves:
* **`costOfTheSolution`** (**Lemma `costofthesolution`**, `main.tex:443-476`):
  `COST_D(𝒯) ≤ (4d + 2) · OPT(T)` at remaining recursion depth `d`.
* **`parametrizedAlgorithm`** (**Theorem `parametrizedAlgorithm`**, `main.tex:479-503`):
  an `O(log log n)`-approximation algorithm for the Tree Search Problem running in
  `k^{O(log k)} · poly(n)` time for every finite tree with positive `k`-up-modular vertex costs
  (plus `parametrizedAlgorithm_of_four_le` for `n ≥ 4`, where `log₂ log₂ n ≥ 1`).
* **`nondegenerate_witness_k2_nonmonotonic`**: an unconditional concrete 5-vertex `k = 2`
  non-monotonic tree witness jointly inhabiting the hypotheses of the main theorems.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section ListTimeHelpers

universe u

variable {V : Type u}

/-- Execute a timed computation `f` on every element of a list `l`, collecting results and
summing running times in `TimeM ℕ`. -/
noncomputable def mapListM {α β : Type*} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => TimeM.pure []
  | a :: rest =>
    f a >>= fun b =>
    mapListM f rest >>= fun bs =>
    TimeM.pure (b :: bs)

private theorem mapListM_ret {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (mapListM f l).ret = l.map (fun a ↦ (f a).ret) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [mapListM, TimeM.ret_bind, List.map_cons, ← ih]
    rfl

private theorem mapListM_time {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (mapListM f l).time = (l.map (fun a ↦ (f a).time)).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [mapListM, TimeM.time_bind, List.map_cons, List.sum_cons, ← ih]
    have hp : (TimeM.pure ((f a).ret :: (mapListM f rest).ret) : TimeM ℕ (List β)).time = 0 := rfl
    omega

private theorem list_map_attach {α β : Type*} (l : List α) (g : α → β) :
    l.attach.map (fun x ↦ g x.1) = l.map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private theorem list_sum_map_le_mul {α : Type*} (l : List α) (f g : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ g a * B) :
    (l.map f).sum ≤ (l.map g).sum * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

private theorem sum_attach_toList_compSets_card [DecidableEq V] (T : SimpleGraph V) (A : Finset V) :
    ((compSets T A).toList.attach.map (fun K ↦ K.1.card)).sum = A.card := by
  rw [list_map_attach, ← sum_card_compSets T A, ← Multiset.sum_coe, ← Multiset.map_coe,
    Finset.coe_toList]
  rfl

private theorem mem_foldr_union_iff [DecidableEq V] {items : List (Finset V × SearchTree V)}
    {x : V} :
    x ∈ items.foldr (fun p acc ↦ p.2.verts ∪ acc) ∅ ↔ ∃ p ∈ items, x ∈ p.2.verts := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private theorem verts_union_compSets_eq [DecidableEq V] {T : SimpleGraph V} {S A : Finset V}
    (hAS : A ⊆ S) {items : List (Finset V × SearchTree V)}
    (hverts : ∀ p ∈ items, p.2.verts = p.1)
    (hmem : ∀ K, K ∈ compSets T (S \ A) ↔ ∃ p ∈ items, p.1 = K) :
    A ∪ items.foldr (fun p acc ↦ p.2.verts ∪ acc) ∅ = S := by
  ext x
  rw [Finset.mem_union, mem_foldr_union_iff]
  constructor
  · rintro (hxA | ⟨p, hp, hxp⟩)
    · exact hAS hxA
    · have hpK : p.1 ∈ compSets T (S \ A) := (hmem p.1).mpr ⟨p, hp, rfl⟩
      exact (Finset.mem_sdiff.mp (subset_of_mem_compSets hpK (hverts p hp ▸ hxp))).1
  · intro hxS
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · right
      have hxD : x ∈ S \ A := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
      have hKm : compOf T (S \ A) x ∈ compSets T (S \ A) := mem_compSets_iff.mpr ⟨x, hxD, rfl⟩
      obtain ⟨p, hp, hpEq⟩ := (hmem _).mp hKm
      exact ⟨p, hp, by rw [hverts p hp, hpEq]; exact mem_compOf_self hxD⟩

/-- Positive scaling of vertex costs preserves `k`-up-modularity. -/
theorem isKUpModular_div_of_pos [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {c : V → ℝ}
    {k : ℕ} (hk : IsKUpModular T S c k) {α : ℝ} (hα : 0 < α) :
    IsKUpModular T S (fun v ↦ c v / α) k := by
  classical
  rw [isKUpModular_iff] at hk ⊢
  obtain ⟨t, ht0, htEq⟩ := exists_upModularityAt_eq T S (fun v ↦ c v / α)
  rw [← htEq, upModularityAt_eq_card, heavyModules_eq_compSets]
  have hflt : (S.filter fun v ↦ t < c v / α) = S.filter fun v ↦ t * α < c v := by
    ext v
    simp only [Finset.mem_filter, lt_div_iff₀ hα]
  rw [hflt, ← heavyModules_eq_compSets, ← upModularityAt_eq_card]
  exact le_trans (upModularityAt_le_upModularity T S c (mul_nonneg ht0 (le_of_lt hα))) hk

/-- For every `x ≥ 1`, `log₂ x ≤ x`. -/
private theorem logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)]
  let m : ℕ := Nat.floor x
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt : x < 1 := by simpa [m, h0] using Nat.lt_floor_add_one x
    linarith)
  have hnat : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · have h1 := ih (Nat.one_le_iff_ne_zero.mpr hk0)
        rw [Nat.pow_succ]; omega
  have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h2m : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m : ℝ) := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat m hm1
    push_cast at h1
    rwa [← Real.rpow_natCast] at h1
  have hrpow : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ x :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
  linarith

end ListTimeHelpers

section MainAlgorithmDef

universe u

variable {V : Type u}

/-- **Algorithm 1 (`\textsc{CreateDecisionTree}`, `main.tex:250-285`)** in `TimeM ℕ`:
given a finite tree `T`, a subtree `S`, vertex costs `c`, remaining recursion depth `d`, and
interval lower threshold `a`:
1. If `d = 0` or every vertex of `S` is heavy (`∀ v ∈ S, a < c v`), runs `rankingBasedDT`.
2. Otherwise, if `heavyModules T S c a` is nonempty, constructs `Z = auxSetZ T hT S c a`, runs
   `qptasDT` with `ε = 1` on `auxTreeGraph T hT Z` to obtain a partial decision tree `D_Z`, solves
   each component `S' ∈ compSets T (S \ Z)` (either directly recursively if it has no heavy
   vertices, or via `rankingBasedDT` on its unique heavy module `H'` plus recursive calls on
   `compSets T (S' \ H')` attached to `D_H`), and attaches all `(S', D_{S'})` onto `D_Z`.
3. Otherwise (no heavy modules in `S`), recurses directly on `(S, a / 2)` at depth `d - 1`. -/
noncomputable def createDecisionTree [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (c : V → ℝ) :
    (d : ℕ) → (S : Finset V) → IsSubtreeSet T S → ℝ → TimeM ℕ (SearchTree V)
  | 0, S, hS, _ => rankingBasedDT T hT S hS
  | d + 1, S, hS, a => by
    classical
    exact if ∀ v ∈ S, a < c v then
      rankingBasedDT T hT S hS
    else if hH : (heavyModules T S c a).Nonempty then
      let Z := auxSetZ T hT S c a
      have hZne : Z.Nonempty :=
        (auxSetX_nonempty_iff.mpr hH).mono
          ((auxSetX_subset_auxSetY T S c a).trans (auxSetY_subset_auxSetZ T hT S c a))
      have hTZ : (auxTreeGraph T hT Z).IsTree :=
        isTree_auxTreeGraph hT hZne (isMedianClosed_auxSetZ hT hH)
      have hUniv : IsSubtreeSet (auxTreeGraph T hT Z) Finset.univ := isSubtreeSet_univ hTZ
      do
        TimeM.tick (S.card * S.card)
        let D_Z_aux ← qptasDT (auxTreeGraph T hT Z) hTZ Finset.univ hUniv (fun z ↦ c z.1) 1
        let D_Z := D_Z_aux.map Subtype.val
        let compsZ := (compSets T (S \ Z)).toList.attach
        let itemsS' ← mapListM (fun (S' : { x // x ∈ (compSets T (S \ Z)).toList }) ↦
          have hS'mem : S'.1 ∈ compSets T (S \ Z) := Finset.mem_toList.mp S'.2
          have hS'tree : IsSubtreeSet T S'.1 := isSubtreeSet_of_mem_compSets hS'mem
          let H' := S'.1.filter fun v ↦ a < c v
          if hH'tree : IsSubtreeSet T H' then
            do
              let D_H ← rankingBasedDT T hT H' hH'tree
              let compsL := (compSets T (S'.1 \ H')).toList.attach
              let itemsL ← mapListM (fun (L : { x // x ∈ (compSets T (S'.1 \ H')).toList }) ↦
                have hLtree : IsSubtreeSet T L.1 :=
                  isSubtreeSet_of_mem_compSets (Finset.mem_toList.mp L.2)
                do
                  let D_L ← createDecisionTree T hT c d L.1 hLtree (a / 2)
                  TimeM.pure (L.1, D_L)) compsL
              TimeM.tick (S'.1.card * S'.1.card)
              TimeM.pure (S'.1, attachSubtreeList T S'.1 D_H itemsL)
          else
            do
              let D_S' ← createDecisionTree T hT c d S'.1 hS'tree (a / 2)
              TimeM.pure (S'.1, D_S')) compsZ
        TimeM.tick (S.card * S.card)
        TimeM.pure (attachSubtreeList T S D_Z itemsS')
    else
      do
        TimeM.tick 1
        createDecisionTree T hT c d S hS (a / 2)

/-- Pure arithmetic bound for the QPTAS call time on an auxiliary tree of size `≤ 4 * k`. -/
private theorem qptas_aux_time_le {z k t : ℕ} (hz : z ≤ 4 * k)
    (ht : (t : ℝ) ≤ (max (z : ℝ) 2) ^
      ((300000 : ℝ) * (Real.logb 2 (max (z : ℝ) 2) + 1) / (1 : ℝ) ^ 2)) :
    t ≤ Nat.ceil ((max (4 * (k : ℝ)) 2) ^
      ((300000 : ℝ) * (Real.logb 2 (max (4 * (k : ℝ)) 2) + 1))) := by
  set mZ : ℝ := max (z : ℝ) 2
  set mK : ℝ := max (4 * (k : ℝ)) 2
  have hmZ2 : (2 : ℝ) ≤ mZ := le_max_right _ _
  have hmZ_le : mZ ≤ mK := max_le_max_right 2 (by exact_mod_cast hz)
  have hmZ_pos : (0 : ℝ) < mZ := by linarith
  have hmK_ge1 : (1 : ℝ) ≤ mK := by linarith
  have hlog_le : Real.logb 2 mZ ≤ Real.logb 2 mK :=
    Real.logb_le_logb_of_le (by norm_num) hmZ_pos hmZ_le
  have hlogZ_nonneg : 0 ≤ Real.logb 2 mZ :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hexp_le : (300000 : ℝ) * (Real.logb 2 mZ + 1) ≤ (300000 : ℝ) * (Real.logb 2 mK + 1) := by
    linarith
  have h1 : (t : ℝ) ≤ mZ ^ ((300000 : ℝ) * (Real.logb 2 mZ + 1)) := by simpa using ht
  have h2 : mZ ^ ((300000 : ℝ) * (Real.logb 2 mZ + 1)) ≤
      mK ^ ((300000 : ℝ) * (Real.logb 2 mZ + 1)) :=
    Real.rpow_le_rpow (le_of_lt hmZ_pos) hmZ_le (by positivity)
  have h3 : mK ^ ((300000 : ℝ) * (Real.logb 2 mZ + 1)) ≤
      mK ^ ((300000 : ℝ) * (Real.logb 2 mK + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hmK_ge1 hexp_le
  exact_mod_cast le_trans h1 (le_trans h2 (le_trans h3 (Nat.le_ceil _)))

/-- **Joint correctness, cost, and time specification of `createDecisionTree`**:
for a normalized `k`-up-modular instance on `S_T` (`|S_T| ≥ 2`) and any subtree `S ⊆ S_T` with
`∀ v ∈ S, c v ≤ b`, `0 < a`, `b ≤ 2 * a`, and `a ≤ 2^d / (2 * log₂ |S_T|)`:
1. `res.ret` is a valid decision tree for `(T, S)`.
2. `res.ret.cost c ≤ (4 * d + 2) * optCost T S_T c`.
3. `res.time ≤ (d + 1) * S.card * (Q(k) + 3 * S_T.card^2 + 35)`. -/
theorem createDecisionTree_spec [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S_T : Finset V} (hS_T : IsSubtreeSet T S_T) (hn : 2 ≤ S_T.card)
    {c : V → ℝ} (hc_pos : ∀ v ∈ S_T, 0 < c v) (hc_le1 : ∀ v ∈ S_T, c v ≤ 1)
    (hc_max : ∃ v ∈ S_T, c v = 1) {k : ℕ} (hk : IsKUpModular T S_T c k) :
    ∀ (d : ℕ) (S : Finset V) (hS : IsSubtreeSet T S) (_hsub : S ⊆ S_T)
      (a b : ℝ) (_ha : 0 < a) (_h2a : b ≤ 2 * a) (_hcb : ∀ v ∈ S, c v ≤ b)
      (_had : a ≤ (2 : ℝ) ^ d / (2 * Real.logb 2 (S_T.card : ℝ))),
      let res := createDecisionTree T hT c d S hS a
      let Q := Nat.ceil ((max (4 * (k : ℝ)) 2) ^
        ((300000 : ℝ) * (Real.logb 2 (max (4 * (k : ℝ)) 2) + 1)))
      let B := Q + 3 * S_T.card * S_T.card + 35
      IsDecisionTree T S res.ret ∧
      res.ret.cost c ≤ (4 * (d : ℝ) + 2) * optCost T S_T c ∧
      res.time ≤ (d + 1) * S.card * B := by
  classical
  have hc_nonneg : ∀ v ∈ S_T, 0 ≤ c v := fun v hv ↦ le_of_lt (hc_pos v hv)
  have hopt_ge1 : (1 : ℝ) ≤ optCost T S_T c :=
    (basicBoundsOnCost hT hS_T hc_pos hc_le1 hc_max).1
  have hopt_nonneg : (0 : ℝ) ≤ optCost T S_T c := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (S_T.card : ℝ) := by
    have h2 : (2 : ℝ) ≤ (S_T.card : ℝ) := by exact_mod_cast hn
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hlog_pos : (0 : ℝ) < Real.logb 2 (S_T.card : ℝ) := by linarith
  set Q := Nat.ceil ((max (4 * (k : ℝ)) 2) ^
    ((300000 : ℝ) * (Real.logb 2 (max (4 * (k : ℝ)) 2) + 1)))
  set B := Q + 3 * S_T.card * S_T.card + 35
  intro d
  induction d with
  | zero =>
    intro S hS hsub a b ha h2a hcb had
    dsimp only [createDecisionTree]
    obtain ⟨hdt, _, _, htime⟩ := rankingBasedDT_spec hT hS (le_of_lt ha)
    have hb_small : b ≤ 1 / Real.logb 2 (S_T.card : ℝ) := by
      have had0 : a ≤ 1 / (2 * Real.logb 2 (S_T.card : ℝ)) := by simpa using had
      have hmul : 2 * a ≤ 2 * (1 / (2 * Real.logb 2 (S_T.card : ℝ))) := by linarith
      have heq : 2 * (1 / (2 * Real.logb 2 (S_T.card : ℝ))) =
          1 / Real.logb 2 (S_T.card : ℝ) := by field_simp
      linarith
    have hcost := baseOfRecursion hT hS_T hS hsub hn hc_pos hc_le1 hc_max ha h2a hcb
      (Or.inl hb_small)
    refine ⟨hdt, by simpa using hcost, ?_⟩
    have h30 : 30 ≤ B := by dsimp [B]; omega
    calc (rankingBasedDT T hT S hS).time ≤ 30 * S.card := htime
      _ = S.card * 30 := Nat.mul_comm _ _
      _ ≤ S.card * B := Nat.mul_le_mul_left S.card h30
      _ = (0 + 1) * S.card * B := by ring
  | succ d ih =>
    intro S hS hsub a b ha h2a hcb had
    have hS_card_le : S.card ≤ S_T.card := Finset.card_le_card hsub
    have hS_pos : 1 ≤ S.card := hS.nonempty.card_pos
    have ha_half_pos : 0 < a / 2 := by linarith
    have ha_half_2a : a ≤ 2 * (a / 2) := by linarith
    have ha_half_d : a / 2 ≤ (2 : ℝ) ^ d / (2 * Real.logb 2 (S_T.card : ℝ)) := by
      have hpow : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ']
      rw [hpow] at had
      have heq : 2 * (2 : ℝ) ^ d / (2 * Real.logb 2 (S_T.card : ℝ)) =
          2 * ((2 : ℝ) ^ d / (2 * Real.logb 2 (S_T.card : ℝ))) := by ring
      linarith
    unfold createDecisionTree
    dsimp only
    split_ifs with hall_heavy hH
    · -- Branch 1: all vertices of `S` are heavy (`∀ v ∈ S, a < c v`).
      obtain ⟨hdt, _, _, htime⟩ := rankingBasedDT_spec hT hS (le_of_lt ha)
      have hcost := baseOfRecursion hT hS_T hS hsub hn hc_pos hc_le1 hc_max ha h2a hcb
        (Or.inr hall_heavy)
      refine ⟨hdt, ?_, ?_⟩
      · push_cast
        linarith [mul_nonneg (show (0 : ℝ) ≤ 4 * ((d : ℝ) + 1) by positivity) hopt_nonneg]
      · have h30 : 30 ≤ (d + 1 + 1) * B := by
          have : 30 ≤ B := by dsimp [B]; omega
          exact le_trans this (Nat.le_mul_of_pos_left B (by omega))
        calc (rankingBasedDT T hT S hS).time ≤ 30 * S.card := htime
          _ = S.card * 30 := Nat.mul_comm _ _
          _ ≤ S.card * ((d + 1 + 1) * B) := Nat.mul_le_mul_left S.card h30
          _ = (d + 1 + 1) * S.card * B := by ring
    · -- Branch 2: `heavyModules T S c a` is nonempty (`hH`).
      set Z := auxSetZ T hT S c a
      have hZne : Z.Nonempty :=
        (auxSetX_nonempty_iff.mpr hH).mono
          ((auxSetX_subset_auxSetY T S c a).trans (auxSetY_subset_auxSetZ T hT S c a))
      have hZsub : Z ⊆ S := auxSetZ_subset hT hS hH
      have hTZ : (auxTreeGraph T hT Z).IsTree :=
        isTree_auxTreeGraph hT hZne (isMedianClosed_auxSetZ hT hH)
      have hUniv : IsSubtreeSet (auxTreeGraph T hT Z) Finset.univ := isSubtreeSet_univ hTZ
      set resQ := qptasDT (auxTreeGraph T hT Z) hTZ Finset.univ hUniv (fun z ↦ c z.1) 1
      have hQ_spec := qptasDT_spec hTZ hUniv
        (fun z _ ↦ hc_nonneg z.1 (hsub (hZsub z.2))) (by norm_num : (0 : ℝ) < 1) (le_refl 1)
      obtain ⟨hDZ_aux_dt, hDZ_aux_cost, hDZ_aux_time⟩ := hQ_spec
      set D_Z := resQ.ret.map Subtype.val
      obtain ⟨hDZ_part, hDZ_cost_eq, _⟩ := costDZinTObservation hT hS hH hDZ_aux_dt
      have hDZ_verts : D_Z.verts = Z := by
        rw [SearchTree.map_verts, hDZ_aux_dt.verts_eq]
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
          exists_eq_right]
      have hDZ_cost : D_Z.cost c ≤ 2 * optCost T S_T c := by
        have haux := auxTreeCostLemma hT hS (fun v hv ↦ hc_nonneg v (hsub hv)) hH
        have hopt := subtreeOptLemma hT hS_T hS hsub hc_nonneg
        linarith
      have hk_S : IsKUpModular T S c k := by
        rw [isKUpModular_iff] at hk ⊢
        exact le_trans (subtreeKUpModularity hT hS hsub c) hk
      have hZ_card : Z.card ≤ 4 * k := by
        have h1 : Z.card ≤ 4 * k - 3 :=
          auxTreeSizeLemma_of_isKUpModular hT (le_of_lt ha) hk_S hH
        omega
      have hresQ_time : resQ.time ≤ Q := by
        have huc : (Finset.univ : Finset Z).card = Z.card := by
          rw [Finset.card_univ, Fintype.card_coe]
        rw [huc] at hDZ_aux_time
        exact qptas_aux_time_le hZ_card hDZ_aux_time
      -- Define the per-component computation on `compsZ` to keep proofs clean and fast.
      set compsZ := (compSets T (S \ Z)).toList.attach
      set fS' : { x // x ∈ (compSets T (S \ Z)).toList } →
          TimeM ℕ (Finset V × SearchTree V) := fun S' ↦
        have hS'mem : S'.1 ∈ compSets T (S \ Z) := Finset.mem_toList.mp S'.2
        have hS'tree : IsSubtreeSet T S'.1 := isSubtreeSet_of_mem_compSets hS'mem
        let H' := S'.1.filter fun v ↦ a < c v
        if hH'tree : IsSubtreeSet T H' then
          do
            let D_H ← rankingBasedDT T hT H' hH'tree
            let compsL := (compSets T (S'.1 \ H')).toList.attach
            let itemsL ← mapListM (fun (L : { x // x ∈ (compSets T (S'.1 \ H')).toList }) ↦
              have hLtree : IsSubtreeSet T L.1 :=
                isSubtreeSet_of_mem_compSets (Finset.mem_toList.mp L.2)
              do
                let D_L ← createDecisionTree T hT c d L.1 hLtree (a / 2)
                TimeM.pure (L.1, D_L)) compsL
            TimeM.tick (S'.1.card * S'.1.card)
            TimeM.pure (S'.1, attachSubtreeList T S'.1 D_H itemsL)
        else
          do
            let D_S' ← createDecisionTree T hT c d S'.1 hS'tree (a / 2)
            TimeM.pure (S'.1, D_S')
      -- Verify every component `S' ∈ compsZ`: DT, cost `≤ (4d + 4) * opt`, time `≤ (d+1)|S'|B`.
      have hfS'_spec : ∀ S' ∈ compsZ,
          (fS' S').ret.1 = S'.1 ∧
          IsDecisionTree T S'.1 (fS' S').ret.2 ∧
          (fS' S').ret.2.cost c ≤ (4 * (d : ℝ) + 4) * optCost T S_T c ∧
          (fS' S').time ≤ S'.1.card * ((d + 1) * B) := by
        intro S' _
        have hS'mem : S'.1 ∈ compSets T (S \ Z) := Finset.mem_toList.mp S'.2
        have hS'tree : IsSubtreeSet T S'.1 := isSubtreeSet_of_mem_compSets hS'mem
        have hS'subS : S'.1 ⊆ S := (subset_of_mem_compSets hS'mem).trans Finset.sdiff_subset
        have hS'subT : S'.1 ⊆ S_T := hS'subS.trans hsub
        have hS'_card_le : S'.1.card ≤ S_T.card := Finset.card_le_card hS'subT
        obtain ⟨hH'_dich, _, hL_light⟩ := auxTree_comp_atMostOneHeavy hT hS hH hS'mem
        set H' := S'.1.filter fun v ↦ a < c v
        dsimp only [fS']
        split_ifs with hH'tree
        · -- Subcase 2a: `S'` has a unique nonempty heavy module `H'`.
          set resH := rankingBasedDT T hT H' hH'tree
          obtain ⟨hDH_dt, _, _, hDH_time⟩ := rankingBasedDT_spec hT hH'tree (le_of_lt ha)
          have hH'_sub : H' ⊆ S'.1 := Finset.filter_subset _ _
          have hDH_part : IsPartialDecisionTree T S'.1 resH.ret :=
            subtreePartialDt hT hS'tree hH'tree hH'_sub hDH_dt
          have hDH_cost : resH.ret.cost c ≤ 2 * optCost T S_T c := by
            have h1 := heavyGroupCostLemma hT hS'tree hH'tree hH'_sub
              (fun v hv ↦ hc_nonneg v (hS'subT hv)) ha h2a
              (fun v hv ↦ (Finset.mem_filter.mp hv).2)
              (fun v hv ↦ hcb v (hS'subS (Finset.mem_filter.mp hv).1))
            have h2 := subtreeOptLemma hT hS_T hS'tree hS'subT hc_nonneg
            linarith
          set compsL := (compSets T (S'.1 \ H')).toList.attach
          set fL : { x // x ∈ (compSets T (S'.1 \ H')).toList } →
              TimeM ℕ (Finset V × SearchTree V) := fun L ↦
            have hLtree : IsSubtreeSet T L.1 :=
              isSubtreeSet_of_mem_compSets (Finset.mem_toList.mp L.2)
            do
              let D_L ← createDecisionTree T hT c d L.1 hLtree (a / 2)
              TimeM.pure (L.1, D_L)
          have hfL_spec : ∀ L ∈ compsL,
              (fL L).ret.1 = L.1 ∧
              IsDecisionTree T L.1 (fL L).ret.2 ∧
              (fL L).ret.2.cost c ≤ (4 * (d : ℝ) + 2) * optCost T S_T c ∧
              (fL L).time ≤ L.1.card * ((d + 1) * B) := by
            intro L _
            have hLmem : L.1 ∈ compSets T (S'.1 \ H') := Finset.mem_toList.mp L.2
            have hLtree : IsSubtreeSet T L.1 := isSubtreeSet_of_mem_compSets hLmem
            have hLsubT : L.1 ⊆ S_T :=
              ((subset_of_mem_compSets hLmem).trans Finset.sdiff_subset).trans hS'subT
            obtain ⟨hdtL, hcostL, htimeL⟩ :=
              ih L.1 hLtree hLsubT (a / 2) a ha_half_pos ha_half_2a
                (hL_light L.1 hLmem) ha_half_d
            have hretL : (fL L).ret = (L.1, (createDecisionTree T hT c d L.1 hLtree (a / 2)).ret) :=
              by simp only [fL, TimeM.ret_bind]; rfl
            have htL : (fL L).time = (createDecisionTree T hT c d L.1 hLtree (a / 2)).time := by
              simp only [fL, TimeM.time_bind]
              have hp : (TimeM.pure (L.1, (createDecisionTree T hT c d L.1 hLtree (a / 2)).ret) :
                TimeM ℕ (Finset V × SearchTree V)).time = 0 := rfl
              omega
            refine ⟨by rw [hretL], by rw [hretL]; exact hdtL, by rw [hretL]; exact hcostL, ?_⟩
            rw [htL]
            calc (createDecisionTree T hT c d L.1 hLtree (a / 2)).time
                ≤ (d + 1) * L.1.card * B := htimeL
              _ = L.1.card * ((d + 1) * B) := by ring
          set itemsL := (mapListM fL compsL).ret
          have hitemsL_eq : itemsL = compsL.map (fun L ↦ (fL L).ret) := mapListM_ret fL compsL
          have hL_comps : ∀ p ∈ itemsL, p.1 ∈ compSets T (S'.1 \ resH.ret.verts) := by
            intro p hp
            rw [hitemsL_eq, List.mem_map] at hp
            obtain ⟨L, hLm, rfl⟩ := hp
            rw [(hfL_spec L hLm).1, hDH_dt.verts_eq]
            exact Finset.mem_toList.mp L.2
          have hL_valid : ∀ p ∈ itemsL, IsPartialDecisionTree T p.1 p.2 := by
            intro p hp
            rw [hitemsL_eq, List.mem_map] at hp
            obtain ⟨L, hLm, rfl⟩ := hp
            have hLtree : IsSubtreeSet T L.1 :=
              isSubtreeSet_of_mem_compSets (Finset.mem_toList.mp L.2)
            rw [(hfL_spec L hLm).1]
            exact subtreePartialDt hT hLtree hLtree Finset.Subset.rfl (hfL_spec L hLm).2.1
          have hL_nd : (itemsL.map Prod.fst).Nodup := by
            have hmap : itemsL.map Prod.fst = (compSets T (S'.1 \ H')).toList := by
              rw [hitemsL_eq, List.map_map]
              have hfun : (fun L ↦ (fL L).ret.1) = (fun L ↦ L.1) := by
                funext L
                simp only [fL, TimeM.ret_bind]; rfl
              change (compsL.map (fun L ↦ (fL L).ret.1)) = _
              rw [hfun]
              exact (list_map_attach _ id).trans (List.map_id _)
            rw [hmap]
            exact Finset.nodup_toList _
          obtain ⟨hDS'_part, hDS'_verts, hDS'_old, hDS'_new⟩ :=
            attachSubtreeList_spec hS'tree hDH_part c itemsL hL_comps hL_valid hL_nd
          have hDS'_verts_eq : (attachSubtreeList T S'.1 resH.ret itemsL).verts = S'.1 := by
            rw [hDS'_verts, hDH_dt.verts_eq]
            refine verts_union_compSets_eq (T := T) hH'_sub ?_ ?_
            · intro p hp
              rw [hitemsL_eq, List.mem_map] at hp
              obtain ⟨L, hLm, rfl⟩ := hp
              rw [(hfL_spec L hLm).1]
              exact (hfL_spec L hLm).2.1.verts_eq
            · intro K
              constructor
              · intro hKm
                refine ⟨(fL ⟨K, Finset.mem_toList.mpr hKm⟩).ret, ?_, ?_⟩
                · rw [hitemsL_eq]
                  exact List.mem_map.mpr ⟨_, List.mem_attach _ _, rfl⟩
                · exact (hfL_spec _ (List.mem_attach _ _)).1
              · rintro ⟨p, hp, rfl⟩
                have := hL_comps p hp
                rwa [hDH_dt.verts_eq] at this
          have hDS'_dt : IsDecisionTree T S'.1 (attachSubtreeList T S'.1 resH.ret itemsL) :=
            isDecisionTree_of_isPartialDecisionTree_of_verts_eq hDS'_part hDS'_verts_eq
          have hDS'_cost :
              (attachSubtreeList T S'.1 resH.ret itemsL).cost c ≤
                (4 * (d : ℝ) + 4) * optCost T S_T c := by
            rw [SearchTree.cost_le_iff]
            intro x hx
            rw [hDS'_verts, Finset.mem_union, mem_foldr_union_iff] at hx
            rcases hx with hxH | ⟨p, hp, hxp⟩
            · rw [hDS'_old x hxH]
              have h1 := resH.ret.pathCost_le_cost (c := c) hxH
              linarith [mul_nonneg (show (0 : ℝ) ≤ 4 * (d : ℝ) + 2 by positivity) hopt_nonneg]
            · have h1 := hDS'_new p hp x hxp
              rw [hitemsL_eq, List.mem_map] at hp
              obtain ⟨L, hLm, rfl⟩ := hp
              have h2 := (hfL_spec L hLm).2.2.1
              linarith
          have hret_eq :
              (do
                let D_H ← resH
                let itemsL_m ← mapListM fL compsL
                TimeM.tick (S'.1.card * S'.1.card)
                TimeM.pure (S'.1, attachSubtreeList T S'.1 D_H itemsL_m)).ret =
                (S'.1, attachSubtreeList T S'.1 resH.ret itemsL) := by
            simp only [TimeM.ret_bind]; rfl
          have htime_eq :
              (do
                let D_H ← resH
                let itemsL_m ← mapListM fL compsL
                TimeM.tick (S'.1.card * S'.1.card)
                TimeM.pure (S'.1, attachSubtreeList T S'.1 D_H itemsL_m)).time =
                resH.time + (mapListM fL compsL).time + S'.1.card * S'.1.card := by
            simp only [TimeM.time_bind, TimeM.time_tick]
            have hp : (TimeM.pure (S'.1, attachSubtreeList T S'.1 resH.ret
                (mapListM fL compsL).ret) : TimeM ℕ (Finset V × SearchTree V)).time = 0 := rfl
            omega
          refine ⟨by rw [hret_eq], by rw [hret_eq]; exact hDS'_dt,
            by rw [hret_eq]; exact hDS'_cost, ?_⟩
          rw [htime_eq, mapListM_time]
          have hsumL : (compsL.map (fun L ↦ (fL L).time)).sum ≤
              (S'.1 \ H').card * ((d + 1) * B) := by
            have h1 := list_sum_map_le_mul compsL (fun L ↦ (fL L).time) (fun L ↦ L.1.card)
              ((d + 1) * B) (fun L hL ↦ (hfL_spec L hL).2.2.2)
            rwa [sum_attach_toList_compSets_card T (S'.1 \ H')] at h1
          have hH'_pos : 1 ≤ H'.card := hH'tree.nonempty.card_pos
          have hS'_sq : S'.1.card * S'.1.card ≤ H'.card * (S_T.card * S_T.card) :=
            le_trans (Nat.mul_le_mul hS'_card_le hS'_card_le)
              (Nat.le_mul_of_pos_left _ hH'_pos)
          have hH'_work : resH.time + S'.1.card * S'.1.card ≤ H'.card * ((d + 1) * B) := by
            have h30 : 30 + S_T.card * S_T.card ≤ B := by
              have h3m : 3 * S_T.card * S_T.card = 3 * (S_T.card * S_T.card) := by ring
              dsimp [B]; omega
            have hB_le : B ≤ (d + 1) * B := Nat.le_mul_of_pos_left B (by omega)
            calc resH.time + S'.1.card * S'.1.card
                ≤ 30 * H'.card + H'.card * (S_T.card * S_T.card) := Nat.add_le_add hDH_time hS'_sq
              _ = H'.card * (30 + S_T.card * S_T.card) := by ring
              _ ≤ H'.card * B := Nat.mul_le_mul_left H'.card h30
              _ ≤ H'.card * ((d + 1) * B) := Nat.mul_le_mul_left H'.card hB_le
          have hsplit : (S'.1 \ H').card + H'.card = S'.1.card :=
            Finset.card_sdiff_add_card_eq_card hH'_sub
          calc resH.time + (compsL.map (fun L ↦ (fL L).time)).sum + S'.1.card * S'.1.card
              = (resH.time + S'.1.card * S'.1.card) +
                  (compsL.map (fun L ↦ (fL L).time)).sum := by ring
            _ ≤ H'.card * ((d + 1) * B) + (S'.1 \ H').card * ((d + 1) * B) :=
                Nat.add_le_add hH'_work hsumL
            _ = ((S'.1 \ H').card + H'.card) * ((d + 1) * B) := by ring
            _ = S'.1.card * ((d + 1) * B) := by rw [hsplit]
        · -- Subcase 2b: `H' = ∅`, so all vertices of `S'` are light (`c v ≤ a`).
          have hH'_emp : H' = ∅ := hH'_dich.resolve_right hH'tree
          have hS'_light : ∀ v ∈ S'.1, c v ≤ a := by
            intro v hv
            by_contra hgt
            push Not at hgt
            have hmem : v ∈ H' := Finset.mem_filter.mpr ⟨hv, hgt⟩
            rw [hH'_emp] at hmem
            simp at hmem
          obtain ⟨hdtS', hcostS', htimeS'⟩ :=
            ih S'.1 hS'tree hS'subT (a / 2) a ha_half_pos ha_half_2a hS'_light ha_half_d
          have hret_eq :
              (do
                let D_S' ← createDecisionTree T hT c d S'.1 hS'tree (a / 2)
                TimeM.pure (S'.1, D_S')).ret =
                (S'.1, (createDecisionTree T hT c d S'.1 hS'tree (a / 2)).ret) := by
            simp only [TimeM.ret_bind]; rfl
          have htime_eq :
              (do
                let D_S' ← createDecisionTree T hT c d S'.1 hS'tree (a / 2)
                TimeM.pure (S'.1, D_S')).time =
                (createDecisionTree T hT c d S'.1 hS'tree (a / 2)).time := by
            simp only [TimeM.time_bind]
            have hp : (TimeM.pure (S'.1, (createDecisionTree T hT c d S'.1 hS'tree (a / 2)).ret) :
              TimeM ℕ (Finset V × SearchTree V)).time = 0 := rfl
            omega
          refine ⟨by rw [hret_eq], by rw [hret_eq]; exact hdtS', ?_, ?_⟩
          · rw [hret_eq]; linarith
          · rw [htime_eq]
            calc (createDecisionTree T hT c d S'.1 hS'tree (a / 2)).time
                ≤ (d + 1) * S'.1.card * B := htimeS'
              _ = S'.1.card * ((d + 1) * B) := by ring
      -- Attach all `(S', D_{S'})` onto `D_Z`.
      set itemsS' := (mapListM fS' compsZ).ret
      have hitemsS'_eq : itemsS' = compsZ.map (fun S' ↦ (fS' S').ret) := mapListM_ret fS' compsZ
      have hS'_comps : ∀ p ∈ itemsS', p.1 ∈ compSets T (S \ D_Z.verts) := by
        intro p hp
        rw [hitemsS'_eq, List.mem_map] at hp
        obtain ⟨S', hS'm, rfl⟩ := hp
        rw [(hfS'_spec S' hS'm).1, hDZ_verts]
        exact Finset.mem_toList.mp S'.2
      have hS'_valid : ∀ p ∈ itemsS', IsPartialDecisionTree T p.1 p.2 := by
        intro p hp
        rw [hitemsS'_eq, List.mem_map] at hp
        obtain ⟨S', hS'm, rfl⟩ := hp
        have hS'tree : IsSubtreeSet T S'.1 :=
          isSubtreeSet_of_mem_compSets (Finset.mem_toList.mp S'.2)
        rw [(hfS'_spec S' hS'm).1]
        exact subtreePartialDt hT hS'tree hS'tree Finset.Subset.rfl (hfS'_spec S' hS'm).2.1
      have hS'_nd : (itemsS'.map Prod.fst).Nodup := by
        have hmap : itemsS'.map Prod.fst = (compSets T (S \ Z)).toList := by
          rw [hitemsS'_eq, List.map_map]
          have hfun : (fun S' ↦ (fS' S').ret.1) = (fun S' ↦ S'.1) := by
            funext S'
            exact (hfS'_spec S' (List.mem_attach _ _)).1
          change (compsZ.map (fun S' ↦ (fS' S').ret.1)) = _
          rw [hfun]
          exact (list_map_attach _ id).trans (List.map_id _)
        rw [hmap]
        exact Finset.nodup_toList _
      obtain ⟨hD_part, hD_verts, hD_old, hD_new⟩ :=
        attachSubtreeList_spec hS hDZ_part c itemsS' hS'_comps hS'_valid hS'_nd
      have hD_verts_eq : (attachSubtreeList T S D_Z itemsS').verts = S := by
        rw [hD_verts, hDZ_verts]
        refine verts_union_compSets_eq (T := T) hZsub ?_ ?_
        · intro p hp
          rw [hitemsS'_eq, List.mem_map] at hp
          obtain ⟨S', hS'm, rfl⟩ := hp
          rw [(hfS'_spec S' hS'm).1]
          exact (hfS'_spec S' hS'm).2.1.verts_eq
        · intro K
          constructor
          · intro hKm
            refine ⟨(fS' ⟨K, Finset.mem_toList.mpr hKm⟩).ret, ?_, ?_⟩
            · rw [hitemsS'_eq]
              exact List.mem_map.mpr ⟨_, List.mem_attach _ _, rfl⟩
            · exact (hfS'_spec _ (List.mem_attach _ _)).1
          · rintro ⟨p, hp, rfl⟩
            have := hS'_comps p hp
            rwa [hDZ_verts] at this
      have hD_dt : IsDecisionTree T S (attachSubtreeList T S D_Z itemsS') :=
        isDecisionTree_of_isPartialDecisionTree_of_verts_eq hD_part hD_verts_eq
      have hD_cost :
          (attachSubtreeList T S D_Z itemsS').cost c ≤
            (4 * ((d + 1 : ℕ) : ℝ) + 2) * optCost T S_T c := by
        rw [SearchTree.cost_le_iff]
        intro x hx
        rw [hD_verts, Finset.mem_union, mem_foldr_union_iff] at hx
        rcases hx with hxZ | ⟨p, hp, hxp⟩
        · rw [hD_old x hxZ]
          have h1 := D_Z.pathCost_le_cost (c := c) hxZ
          push_cast
          linarith [mul_nonneg (show (0 : ℝ) ≤ 4 * ((d : ℝ) + 1) by positivity) hopt_nonneg]
        · have h1 := hD_new p hp x hxp
          rw [hitemsS'_eq, List.mem_map] at hp
          obtain ⟨S', hS'm, rfl⟩ := hp
          have h2 := (hfS'_spec S' hS'm).2.2.1
          push_cast
          linarith
      have hret_tot :
          (do
            TimeM.tick (S.card * S.card)
            let D_Z_aux ← resQ
            let itemsS'_m ← mapListM fS' compsZ
            TimeM.tick (S.card * S.card)
            TimeM.pure (attachSubtreeList T S (D_Z_aux.map Subtype.val) itemsS'_m)).ret =
            attachSubtreeList T S D_Z itemsS' := by
        simp only [TimeM.ret_bind]; rfl
      have htime_tot :
          (do
            TimeM.tick (S.card * S.card)
            let D_Z_aux ← resQ
            let itemsS'_m ← mapListM fS' compsZ
            TimeM.tick (S.card * S.card)
            TimeM.pure (attachSubtreeList T S (D_Z_aux.map Subtype.val) itemsS'_m)).time =
            S.card * S.card + resQ.time + (mapListM fS' compsZ).time + S.card * S.card := by
        simp only [TimeM.time_bind, TimeM.time_tick]
        have hp : (TimeM.pure (attachSubtreeList T S (resQ.ret.map Subtype.val)
            (mapListM fS' compsZ).ret) : TimeM ℕ (SearchTree V)).time = 0 := rfl
        omega
      refine ⟨by rw [hret_tot]; exact hD_dt, by rw [hret_tot]; exact hD_cost, ?_⟩
      rw [htime_tot, mapListM_time]
      have hsumS' : (compsZ.map (fun S' ↦ (fS' S').time)).sum ≤
          (S \ Z).card * ((d + 1) * B) := by
        have h1 := list_sum_map_le_mul compsZ (fun S' ↦ (fS' S').time) (fun S' ↦ S'.1.card)
          ((d + 1) * B) (fun S' hS' ↦ (hfS'_spec S' hS').2.2.2)
        rwa [sum_attach_toList_compSets_card T (S \ Z)] at h1
      have hZ_pos : 1 ≤ Z.card := hZne.card_pos
      have hZ_work : S.card * S.card + resQ.time + S.card * S.card ≤ Z.card * ((d + 1) * B) := by
        have hS_sq : S.card * S.card ≤ S_T.card * S_T.card := Nat.mul_le_mul hS_card_le hS_card_le
        have hleB : S.card * S.card + resQ.time + S.card * S.card ≤ B := by
          have h3m : 3 * S_T.card * S_T.card = 3 * (S_T.card * S_T.card) := by ring
          dsimp [B]; omega
        exact le_trans hleB (le_trans (Nat.le_mul_of_pos_left B (by omega))
          (Nat.le_mul_of_pos_left ((d + 1) * B) hZ_pos))
      have hsplit : (S \ Z).card + Z.card = S.card := Finset.card_sdiff_add_card_eq_card hZsub
      calc S.card * S.card + resQ.time + (compsZ.map (fun S' ↦ (fS' S').time)).sum +
            S.card * S.card
          = (S.card * S.card + resQ.time + S.card * S.card) +
              (compsZ.map (fun S' ↦ (fS' S').time)).sum := by ring
        _ ≤ Z.card * ((d + 1) * B) + (S \ Z).card * ((d + 1) * B) :=
            Nat.add_le_add hZ_work hsumS'
        _ = ((S \ Z).card + Z.card) * ((d + 1) * B) := by ring
        _ = S.card * ((d + 1) * B) := by rw [hsplit]
        _ ≤ S.card * ((d + 1 + 1) * B) :=
            Nat.mul_le_mul_left S.card (Nat.mul_le_mul_right B (by omega))
        _ = (d + 1 + 1) * S.card * B := by ring
    · -- Branch 3: `heavyModules T S c a` is empty, so `∀ v ∈ S, c v ≤ a`.
      have hS_light : ∀ v ∈ S, c v ≤ a := by
        intro v hv
        by_contra hgt
        push Not at hgt
        apply hH
        exact ⟨compOf T (S.filter fun u ↦ a < c u) v,
          mem_heavyModules_iff.mpr (mem_compSets_iff.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hgt⟩, rfl⟩)⟩
      obtain ⟨hdt, hcost, htime⟩ :=
        ih S hS hsub (a / 2) a ha_half_pos ha_half_2a hS_light ha_half_d
      refine ⟨by simpa [TimeM.ret_bind] using hdt, ?_, ?_⟩
      · simp only [TimeM.ret_bind]
        push_cast
        linarith
      · simp only [TimeM.time_bind, TimeM.time_tick]
        have h1B : 1 ≤ S.card * B := by
          have : 1 ≤ B := by dsimp [B]; omega
          exact le_trans this (Nat.le_mul_of_pos_left B hS_pos)
        calc 1 + (createDecisionTree T hT c d S hS (a / 2)).time
            ≤ S.card * B + (d + 1) * S.card * B := Nat.add_le_add h1B htime
          _ = (d + 1 + 1) * S.card * B := by ring

/-- **Lemma `costofthesolution` (`main.tex:443-476`)**:
At remaining recursion depth `d`, the decision tree `D = (createDecisionTree T hT c d S hS a).ret`
for any subtree `S ⊆ S_T` satisfies `D.cost c ≤ (4 * d + 2) * optCost T S_T c`. -/
theorem costOfTheSolution [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S_T S : Finset V} (hS_T : IsSubtreeSet T S_T) (hS : IsSubtreeSet T S) (hsub : S ⊆ S_T)
    (hn : 2 ≤ S_T.card) {c : V → ℝ}
    (hc_pos : ∀ v ∈ S_T, 0 < c v) (hc_le1 : ∀ v ∈ S_T, c v ≤ 1) (hc_max : ∃ v ∈ S_T, c v = 1)
    {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (h2a : b ≤ 2 * a) (hcb : ∀ v ∈ S, c v ≤ b)
    (had : a ≤ (2 : ℝ) ^ d / (2 * Real.logb 2 (S_T.card : ℝ))) :
    IsDecisionTree T S (createDecisionTree T hT c d S hS a).ret ∧
    (createDecisionTree T hT c d S hS a).ret.cost c ≤ (4 * (d : ℝ) + 2) * optCost T S_T c := by
  have hk : IsKUpModular T S_T c S_T.card := by
    rw [isKUpModular_iff]
    obtain ⟨t, _, htEq⟩ := exists_upModularityAt_eq T S_T c
    rw [← htEq]
    exact upModularityAt_le_card T S_T c t
  obtain ⟨hdt, hcost, _⟩ :=
    createDecisionTree_spec hT hS_T hn hc_pos hc_le1 hc_max hk d S hS hsub a b ha h2a hcb had
  exact ⟨hdt, hcost⟩

/-- Top-level parameterized tree-search algorithm (**Theorem `parametrizedAlgorithm`**) in
`TimeM ℕ`: handles `|S_T| ≤ 1` directly via `rankingBasedDT`, and for `|S_T| ≥ 2` normalizes
positive vertex costs by `cMax = max_{v ∈ S_T} c(v)` and invokes `createDecisionTree` with
`d = ⌈log₂(log₂ |S_T|)⌉₊` and `a₀ = 2^d / (2 * log₂ |S_T|)`. -/
noncomputable def parametrizedSearchDT [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (S_T : Finset V) (hS_T : IsSubtreeSet T S_T)
    (c : V → ℝ) : TimeM ℕ (SearchTree V) :=
  if S_T.card ≤ 1 then
    rankingBasedDT T hT S_T hS_T
  else
    let cMax := S_T.sup' hS_T.nonempty c
    let cNorm : V → ℝ := fun v ↦ c v / cMax
    let d := Nat.ceil (Real.logb 2 (Real.logb 2 (S_T.card : ℝ)))
    let a₀ := (2 : ℝ) ^ d / (2 * Real.logb 2 (S_T.card : ℝ))
    do
      TimeM.tick S_T.card
      createDecisionTree T hT cNorm d S_T hS_T a₀

/-- Pure real arithmetic bound reducing `(d + 1) * n * (Q(k) + 3n^2 + 35) + n` to
`(max k 2) ^ (2700010 * (log₂ (max k 2) + 1)) * n ^ 4`. -/
private theorem parametrized_time_algebra {n k d time : ℕ} (hn : 2 ≤ n)
    (hd : d = Nat.ceil (Real.logb 2 (Real.logb 2 (n : ℝ))))
    (htime : time ≤ n + (d + 1) * n * (Nat.ceil ((max (4 * (k : ℝ)) 2) ^
      ((300000 : ℝ) * (Real.logb 2 (max (4 * (k : ℝ)) 2) + 1))) + 3 * n * n + 35)) :
    (time : ℝ) ≤ (max (k : ℝ) 2) ^ ((2700010 : ℝ) * (Real.logb 2 (max (k : ℝ) 2) + 1)) *
      (n : ℝ) ^ (4 : ℝ) := by
  set mk : ℝ := max (k : ℝ) 2
  set mK : ℝ := max (4 * (k : ℝ)) 2
  set L : ℝ := Real.logb 2 mk + 1
  set Q := Nat.ceil (mK ^ ((300000 : ℝ) * (Real.logb 2 mK + 1)))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmk2 : (2 : ℝ) ≤ mk := le_max_right _ _
  have hmk_pos : (0 : ℝ) < mk := by linarith
  have hmK2 : (2 : ℝ) ≤ mK := le_max_right _ _
  have hmK_pos : (0 : ℝ) < mK := by linarith
  have hlogmk_ge1 : (1 : ℝ) ≤ Real.logb 2 mk := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hmk2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hL_ge2 : (2 : ℝ) ≤ L := by dsimp [L]; linarith
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hn2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hlogn_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := logb_two_le_self (by linarith)
  have hllogn_le : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (n : ℝ) :=
    le_trans (logb_two_le_self hlogn_ge1) hlogn_le
  have hd_le : (d : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    rw [hd]
    have hceil_le : (Nat.ceil (Real.logb 2 (Real.logb 2 (n : ℝ))) : ℝ) ≤ (n : ℝ) + 1 := by
      by_cases h0 : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ))
      · linarith [Nat.ceil_lt_add_one h0]
      · push Not at h0
        have : Nat.ceil (Real.logb 2 (Real.logb 2 (n : ℝ))) = 0 :=
          Nat.ceil_eq_zero.mpr (le_of_lt h0)
        rw [this]; push_cast; linarith
    linarith
  have hmK_le_4mk : mK ≤ 4 * mk := by
    dsimp [mK, mk]
    exact max_le (by linarith [le_max_left (k : ℝ) 2]) (by linarith [le_max_right (k : ℝ) 2])
  have hmK_le_cube : mK ≤ mk ^ (3 : ℝ) := by
    have h4 : (4 : ℝ) ≤ mk ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have hmul : 4 * mk ≤ mk ^ (2 : ℝ) * mk := mul_le_mul_of_nonneg_right h4 (le_of_lt hmk_pos)
    have hpow : mk ^ (2 : ℝ) * mk = mk ^ (3 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]; ring
    exact le_trans hmK_le_4mk (hpow ▸ hmul)
  have hlogmK_le : Real.logb 2 mK + 1 ≤ 3 * L := by
    have h1 : Real.logb 2 mK ≤ Real.logb 2 (4 * mk) :=
      Real.logb_le_logb_of_le (by norm_num) hmK_pos hmK_le_4mk
    have h2 : Real.logb 2 (4 * mk) = Real.logb 2 4 + Real.logb 2 mk :=
      Real.logb_mul (by norm_num) (ne_of_gt hmk_pos)
    have h3 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    dsimp [L]; linarith
  have hlogmK_nonneg : 0 ≤ Real.logb 2 mK := Real.logb_nonneg (by norm_num) (by linarith)
  have hQ_base_le : mK ^ ((300000 : ℝ) * (Real.logb 2 mK + 1)) ≤ mk ^ ((2700000 : ℝ) * L) := by
    calc mK ^ ((300000 : ℝ) * (Real.logb 2 mK + 1))
        ≤ (mk ^ (3 : ℝ)) ^ ((300000 : ℝ) * (Real.logb 2 mK + 1)) :=
          Real.rpow_le_rpow (le_of_lt hmK_pos) hmK_le_cube (by positivity)
      _ = mk ^ ((3 : ℝ) * ((300000 : ℝ) * (Real.logb 2 mK + 1))) :=
          (Real.rpow_mul (le_of_lt hmk_pos) _ _).symm
      _ ≤ mk ^ ((2700000 : ℝ) * L) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set P : ℝ := mk ^ ((2700000 : ℝ) * L)
  have hP_ge1 : (1 : ℝ) ≤ P := Real.one_le_rpow (by linarith) (by positivity)
  have hQ_le : (Q : ℝ) ≤ P + 1 := by
    have hlt : (Q : ℝ) < mK ^ ((300000 : ℝ) * (Real.logb 2 mK + 1)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hB_le : (Q : ℝ) + 3 * (n : ℝ) * (n : ℝ) + 35 ≤ P * (40 * (n : ℝ) ^ 2) := by
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h36 : (36 : ℝ) ≤ 36 * (n : ℝ) ^ 2 := by linarith
    have h39 : 3 * (n : ℝ) * (n : ℝ) + 36 ≤ 39 * (n : ℝ) ^ 2 := by nlinarith
    have h1 : (Q : ℝ) + 3 * (n : ℝ) * (n : ℝ) + 35 ≤ P + 39 * (n : ℝ) ^ 2 := by linarith
    have h2 : 39 * (n : ℝ) ^ 2 ≤ P * (39 * (n : ℝ) ^ 2) :=
      le_mul_of_one_le_left (by positivity) hP_ge1
    have h3 : P ≤ P * ((n : ℝ) ^ 2) := le_mul_of_one_le_right (by positivity) hn2_ge1
    linarith
  have htimeR : (time : ℝ) ≤ (n : ℝ) + ((d : ℝ) + 1) * (n : ℝ) *
      ((Q : ℝ) + 3 * (n : ℝ) * (n : ℝ) + 35) := by
    exact_mod_cast htime
  have hprod_le : ((d : ℝ) + 1) * (n : ℝ) * ((Q : ℝ) + 3 * (n : ℝ) * (n : ℝ) + 35) ≤
      (2 * (n : ℝ)) * (n : ℝ) * (P * (40 * (n : ℝ) ^ 2)) := by
    have h1 : ((d : ℝ) + 1) * (n : ℝ) ≤ (2 * (n : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hd_le (le_of_lt hn_pos)
    exact mul_le_mul h1 hB_le (by positivity) (by positivity)
  have hn_le_P4 : (n : ℝ) ≤ P * (n : ℝ) ^ 4 := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
      nlinarith
    exact le_trans h1 (le_mul_of_one_le_left (by positivity) hP_ge1)
  have h81_le : (81 : ℝ) ≤ mk ^ (7 : ℝ) := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h27 : (2 : ℝ) ^ 7 ≤ mk ^ 7 := by gcongr
    linarith [show (2 : ℝ) ^ 7 = 128 by norm_num]
  have htot : (time : ℝ) ≤ P * (81 * (n : ℝ) ^ 4) := by linarith
  calc (time : ℝ)
      ≤ P * (81 * (n : ℝ) ^ 4) := htot
    _ = (P * 81) * (n : ℝ) ^ 4 := by ring
    _ ≤ (P * mk ^ (7 : ℝ)) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h81_le (by positivity)) (by positivity)
    _ = mk ^ ((2700000 : ℝ) * L + 7) * (n : ℝ) ^ 4 := by
        dsimp [P]; rw [← Real.rpow_add hmk_pos]
    _ ≤ mk ^ ((2700010 : ℝ) * L) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
    _ = mk ^ ((2700010 : ℝ) * L) * (n : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Explicit specification of `parametrizedSearchDT` for any finite tree `T[S_T]` with positive
`k`-up-modular vertex costs `c`. -/
theorem parametrizedSearchDT_spec [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S_T : Finset V} (hS_T : IsSubtreeSet T S_T) {c : V → ℝ}
    (hc_pos : ∀ v ∈ S_T, 0 < c v) {k : ℕ} (hk : IsKUpModular T S_T c k) :
    let res := parametrizedSearchDT T hT S_T hS_T c
    let mk : ℝ := max (k : ℝ) 2
    IsDecisionTree T S_T res.ret ∧
    res.ret.cost c ≤
      (4 * max (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) 0 + 6) * optCost T S_T c ∧
    (res.time : ℝ) ≤ mk ^ ((2700010 : ℝ) * (Real.logb 2 mk + 1)) * (S_T.card : ℝ) ^ (4 : ℝ) := by
  set mk : ℝ := max (k : ℝ) 2
  have hmk2 : (2 : ℝ) ≤ mk := le_max_right _ _
  have hlogmk_ge1 : (1 : ℝ) ≤ Real.logb 2 mk := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hmk2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  unfold parametrizedSearchDT
  dsimp only
  split_ifs with hcard1
  · -- Base case: `|S_T| = 1`.
    have hcard_eq : S_T.card = 1 := by have := hS_T.nonempty.card_pos; omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard_eq
    obtain ⟨hdt, _, _, htime⟩ := rankingBasedDT_spec hT hS_T (le_refl 0)
    have hD_cost : (rankingBasedDT T hT {u} hS_T).ret.cost c = c u := by
      have h1 := (rankingBasedDT T hT {u} hS_T).ret.cost_le_depth_mul_max (c := c) (M := c u)
        hdt.nodupVerts
        (fun v hv ↦ by
          rw [hdt.verts_eq, Finset.mem_singleton] at hv; exact le_of_eq (congrArg c hv))
        (le_of_lt (hc_pos u (Finset.mem_singleton_self u)))
      have hdep1 : (rankingBasedDT T hT {u} hS_T).ret.depth ≤ 1 := by
        have := SearchTree.depth_le_card hdt.nodupVerts
        rw [hdt.verts_eq, Finset.card_singleton] at this; exact this
      have hdep_eq : (rankingBasedDT T hT {u} hS_T).ret.depth = 1 := by
        have := (rankingBasedDT T hT {u} hS_T).ret.one_le_depth; omega
      have hup : (rankingBasedDT T hT {u} hS_T).ret.cost c ≤ c u := by
        rw [hdep_eq] at h1; simpa using h1
      have hlo : c u ≤ (rankingBasedDT T hT {u} hS_T).ret.cost c := by
        have hmem : u ∈ (rankingBasedDT T hT {u} hS_T).ret.verts := by
          rw [hdt.verts_eq]; exact Finset.mem_singleton_self u
        refine le_trans ?_ ((rankingBasedDT T hT {u} hS_T).ret.pathCost_le_cost hmem)
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
          (((rankingBasedDT T hT {u} hS_T).ret.queryPath_isSome_iff u).mpr hmem)
        obtain ⟨hsub, hnd, hup', _⟩ :=
          (rankingBasedDT T hT {u} hS_T).ret.queryPath_mem_verts_and_nodup hdt.nodupVerts hp
        rw [SearchTree.pathCost_of_queryPath hp, SearchTree.foldr_add_eq_finset_sum c hnd]
        exact Finset.single_le_sum (fun x hx ↦ le_of_lt (hc_pos x (hdt.verts_eq ▸ hsub x
          (List.mem_toFinset.mp hx)))) (List.mem_toFinset.mpr hup')
      linarith
    have hopt_ge : c u ≤ optCost T {u} c :=
      le_optCost_of_mem hS_T.nonempty (fun v hv ↦ le_of_lt (hc_pos v hv))
        (Finset.mem_singleton_self u)
    have hcu_pos : 0 < c u := hc_pos u (Finset.mem_singleton_self u)
    refine ⟨hdt, ?_, ?_⟩
    · have hm0 : (0 : ℝ) ≤ max (Real.logb 2 (Real.logb 2 (({u} : Finset V).card : ℝ))) 0 :=
        le_max_right _ _
      nlinarith
    · rw [Finset.card_singleton] at htime ⊢
      have htR : ((rankingBasedDT T hT {u} hS_T).time : ℝ) ≤ 30 := by exact_mod_cast htime
      have h30_le : (30 : ℝ) ≤ mk ^ (5 : ℝ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h25 : (2 : ℝ) ^ 5 ≤ mk ^ 5 := by gcongr
        linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
      have hpow : mk ^ (5 : ℝ) ≤ mk ^ ((2700010 : ℝ) * (Real.logb 2 mk + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      simpa using le_trans htR (le_trans h30_le hpow)
  · -- Main case: `|S_T| ≥ 2`.
    have hn : 2 ≤ S_T.card := by omega
    set cMax := S_T.sup' hS_T.nonempty c
    obtain ⟨vMax, hvMax, hcMax_eq⟩ := Finset.exists_mem_eq_sup' hS_T.nonempty c
    have hcMax_pos : 0 < cMax := by dsimp [cMax]; rw [hcMax_eq]; exact hc_pos vMax hvMax
    set cNorm : V → ℝ := fun v ↦ c v / cMax
    have hcn_pos : ∀ v ∈ S_T, 0 < cNorm v := fun v hv ↦ div_pos (hc_pos v hv) hcMax_pos
    have hcn_le1 : ∀ v ∈ S_T, cNorm v ≤ 1 := fun v hv ↦
      (div_le_one hcMax_pos).mpr (Finset.le_sup' c hv)
    have hcn_max : ∃ v ∈ S_T, cNorm v = 1 :=
      ⟨vMax, hvMax, by dsimp [cNorm]; rw [← hcMax_eq, div_self (ne_of_gt hcMax_pos)]⟩
    have hk_norm : IsKUpModular T S_T cNorm k := isKUpModular_div_of_pos hk hcMax_pos
    set d := Nat.ceil (Real.logb 2 (Real.logb 2 (S_T.card : ℝ)))
    set a₀ := (2 : ℝ) ^ d / (2 * Real.logb 2 (S_T.card : ℝ))
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (S_T.card : ℝ) := by
      have h2 : (2 : ℝ) ≤ (S_T.card : ℝ) := by exact_mod_cast hn
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    have hlog_pos : (0 : ℝ) < Real.logb 2 (S_T.card : ℝ) := by linarith
    have ha₀_pos : 0 < a₀ := div_pos (pow_pos (by norm_num) d) (by linarith)
    have h1_le_2a₀ : (1 : ℝ) ≤ 2 * a₀ := by
      have hpow : Real.logb 2 (S_T.card : ℝ) ≤ (2 : ℝ) ^ d := by
        rw [← Real.rpow_natCast]
        rw [← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hlog_pos]
        exact Nat.le_ceil _
      have heq : 2 * a₀ = (2 : ℝ) ^ d / Real.logb 2 (S_T.card : ℝ) := by
        dsimp [a₀]; field_simp
      rw [heq]
      exact (one_le_div hlog_pos).mpr hpow
    obtain ⟨hdt, hcost_norm, htime_nat⟩ :=
      createDecisionTree_spec hT hS_T hn hcn_pos hcn_le1 hcn_max hk_norm
        d S_T hS_T Finset.Subset.rfl a₀ 1 ha₀_pos h1_le_2a₀ hcn_le1 le_rfl
    have hret_eq :
        (do TimeM.tick S_T.card; createDecisionTree T hT cNorm d S_T hS_T a₀).ret =
          (createDecisionTree T hT cNorm d S_T hS_T a₀).ret := by
      simp only [TimeM.ret_bind]
    have htime_eq :
        (do TimeM.tick S_T.card; createDecisionTree T hT cNorm d S_T hS_T a₀).time =
          S_T.card + (createDecisionTree T hT cNorm d S_T hS_T a₀).time := by
      simp only [TimeM.time_bind, TimeM.time_tick]
    refine ⟨by rw [hret_eq]; exact hdt, ?_, ?_⟩
    · rw [hret_eq]
      set D := (createDecisionTree T hT cNorm d S_T hS_T a₀).ret
      have hD_scale : D.cost c = cMax * D.cost cNorm := by
        have hc_eq : c = fun v ↦ cMax * cNorm v := by
          funext v; dsimp [cNorm]; exact (mul_div_cancel₀ _ (ne_of_gt hcMax_pos)).symm
        conv_lhs => rw [hc_eq]
        exact SearchTree.cost_scale (c := cNorm) (α := cMax) (le_of_lt hcMax_pos) D
      have hopt_scale : cMax * optCost T S_T cNorm ≤ optCost T S_T c := by
        obtain ⟨Dopt, hDopt_dt, hDopt_eq⟩ := exists_optimal_decisionTree T S_T hS_T.nonempty c
        have hDopt_scale : Dopt.cost c = cMax * Dopt.cost cNorm := by
          have hc_eq : c = fun v ↦ cMax * cNorm v := by
            funext v; dsimp [cNorm]; exact (mul_div_cancel₀ _ (ne_of_gt hcMax_pos)).symm
          conv_lhs => rw [hc_eq]
          exact SearchTree.cost_scale (c := cNorm) (α := cMax) (le_of_lt hcMax_pos) Dopt
        rw [← hDopt_eq, hDopt_scale]
        exact mul_le_mul_of_nonneg_left (optCost_le_cost hDopt_dt) (le_of_lt hcMax_pos)
      have hd_le_max : (d : ℝ) ≤ max (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) 0 + 1 := by
        dsimp [d]
        by_cases h0 : 0 ≤ Real.logb 2 (Real.logb 2 (S_T.card : ℝ))
        · have h1 := Nat.ceil_lt_add_one h0
          linarith [le_max_left (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) 0]
        · push Not at h0
          have hz : Nat.ceil (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) = 0 :=
            Nat.ceil_eq_zero.mpr (le_of_lt h0)
          rw [hz]; push_cast
          linarith [le_max_right (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) 0]
      have hopt_norm_nonneg : 0 ≤ optCost T S_T cNorm :=
        le_trans (by norm_num) (basicBoundsOnCost hT hS_T hcn_pos hcn_le1 hcn_max).1
      have hfactor : 4 * (d : ℝ) + 2 ≤
          4 * max (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) 0 + 6 := by linarith
      calc D.cost c = cMax * D.cost cNorm := hD_scale
        _ ≤ cMax * ((4 * (d : ℝ) + 2) * optCost T S_T cNorm) :=
            mul_le_mul_of_nonneg_left hcost_norm (le_of_lt hcMax_pos)
        _ = (4 * (d : ℝ) + 2) * (cMax * optCost T S_T cNorm) := by ring
        _ ≤ (4 * (d : ℝ) + 2) * optCost T S_T c :=
            mul_le_mul_of_nonneg_left hopt_scale (by positivity)
        _ ≤ (4 * max (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) 0 + 6) * optCost T S_T c :=
            mul_le_mul_of_nonneg_right hfactor
              (le_trans (mul_nonneg (le_of_lt hcMax_pos) hopt_norm_nonneg) hopt_scale)
    · rw [htime_eq]
      exact parametrized_time_algebra hn rfl (Nat.add_le_add_left htime_nat S_T.card)

/-- **Theorem `parametrizedAlgorithm` (`main.tex:479-503`)**:
There exists an `O(log log n)`-approximation algorithm (`parametrizedSearchDT`) for the Tree
Search Problem running in `k^{O(log k)} · poly(n)` time on every finite tree with positive
`k`-up-modular vertex costs. -/
theorem parametrizedAlgorithm :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
        (S_T : Finset V) (hS_T : IsSubtreeSet T S_T) (c : V → ℝ),
        (∀ v ∈ S_T, 0 < c v) →
        ∀ k : ℕ, IsKUpModular T S_T c k →
          let res := parametrizedSearchDT T hT S_T hS_T c
          let mk : ℝ := max (k : ℝ) 2
          IsDecisionTree T S_T res.ret ∧
          res.ret.cost c ≤
            (4 * max (Real.logb 2 (Real.logb 2 (S_T.card : ℝ))) 0 + 6) * optCost T S_T c ∧
          (res.time : ℝ) ≤ mk ^ (C * (Real.logb 2 mk + 1)) * (S_T.card : ℝ) ^ E :=
  ⟨2700010, 4, by norm_num, by norm_num,
    fun _ _ _ _ hT _ hS_T _ hc_pos _ hk ↦ parametrizedSearchDT_spec hT hS_T hc_pos hk⟩

/-- Corollary of `parametrizedAlgorithm` for trees with `|S_T| ≥ 4` (where `log₂ log₂ |S_T| ≥ 1`),
giving the verbatim bound `(4 * log₂ log₂ n + 6) * OPT(T)` from `main.tex:489`. -/
theorem parametrizedAlgorithm_of_four_le [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {S_T : Finset V} (hS_T : IsSubtreeSet T S_T) (hn4 : 4 ≤ S_T.card)
    {c : V → ℝ} (hc_pos : ∀ v ∈ S_T, 0 < c v) {k : ℕ} (hk : IsKUpModular T S_T c k) :
    let res := parametrizedSearchDT T hT S_T hS_T c
    let mk : ℝ := max (k : ℝ) 2
    IsDecisionTree T S_T res.ret ∧
    res.ret.cost c ≤ (4 * Real.logb 2 (Real.logb 2 (S_T.card : ℝ)) + 6) * optCost T S_T c ∧
    (res.time : ℝ) ≤ mk ^ ((2700010 : ℝ) * (Real.logb 2 mk + 1)) * (S_T.card : ℝ) ^ (4 : ℝ) := by
  have hspec := parametrizedSearchDT_spec hT hS_T hc_pos hk
  have hlog2_ge2 : (2 : ℝ) ≤ Real.logb 2 (S_T.card : ℝ) := by
    have h4 : (4 : ℝ) ≤ (S_T.card : ℝ) := by exact_mod_cast hn4
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4
    have h4eq : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith
  have hllog_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (S_T.card : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  simpa [max_eq_left hllog_nonneg] using hspec

end MainAlgorithmDef

section ConcreteWitness

/-- The 5-vertex path graph `0 - 1 - 2 - 3 - 4` on `Fin 5`. -/
def pathFiveGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j ↦ i.1 + 1 = j.1

private instance : DecidableRel pathFiveGraph.Adj := by
  unfold pathFiveGraph
  infer_instance

/-- Normalized non-monotonic `2`-up-modular vertex cost function `(1, 1/2, 1/4, 1/2, 3/4)` on
`pathFiveGraph`. -/
noncomputable def pathFiveCost : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 1 / 4
  | ⟨3, _⟩ => 1 / 2
  | ⟨4, _⟩ => 3 / 4

private theorem pathFiveGraph_adj_iff (i j : Fin 5) :
    pathFiveGraph.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  simp only [pathFiveGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun heq ↦ ?_, h⟩
    subst heq; omega

private theorem pathFiveGraph_isTree : pathFiveGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 5, pathFiveGraph.Reachable ⟨0, by omega⟩ x := by
      intro x
      have h01 : pathFiveGraph.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
        (pathFiveGraph_adj_iff _ _).mpr (Or.inl rfl)
      have h12 : pathFiveGraph.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
        (pathFiveGraph_adj_iff _ _).mpr (Or.inl rfl)
      have h23 : pathFiveGraph.Adj ⟨2, by omega⟩ ⟨3, by omega⟩ :=
        (pathFiveGraph_adj_iff _ _).mpr (Or.inl rfl)
      have h34 : pathFiveGraph.Adj ⟨3, by omega⟩ ⟨4, by omega⟩ :=
        (pathFiveGraph_adj_iff _ _).mpr (Or.inl rfl)
      fin_cases x
      · exact SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
    exact (h0 u).symm.trans (h0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    decide

/-- **Unconditional non-degenerate joint-hypothesis witness**:
`pathFiveGraph` on `Fin 5` with `pathFiveCost = (1, 1/2, 1/4, 1/2, 3/4)` is a 5-vertex tree
(`n = 5 ≥ 4`) with normalized positive vertex costs, exact `2`-up-modularity (`IsKUpModular` for
`k = 2`), genuine non-monotonicity (`¬ IsUpMonotonic`), and nonempty heavy modules at `a = 1/2`. -/
theorem nondegenerate_witness_k2_nonmonotonic :
    ∃ (T : SimpleGraph (Fin 5)) (hT : T.IsTree) (S : Finset (Fin 5)) (c : Fin 5 → ℝ),
      IsSubtreeSet T S ∧
      4 ≤ S.card ∧
      (∀ v ∈ S, 0 < c v) ∧
      (∀ v ∈ S, c v ≤ 1) ∧
      (∃ v ∈ S, c v = 1) ∧
      IsKUpModular T S c 2 ∧
      ¬ IsUpMonotonic T hT S c ∧
      (heavyModules T S c (1 / 2)).Nonempty := by
  refine ⟨pathFiveGraph, pathFiveGraph_isTree, Finset.univ, pathFiveCost,
    isSubtreeSet_univ pathFiveGraph_isTree, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _; fin_cases v <;> norm_num [pathFiveCost]
  · intro v _; fin_cases v <;> norm_num [pathFiveCost]
  · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by norm_num [pathFiveCost]⟩
  · -- Show `IsKUpModular pathFiveGraph univ pathFiveCost 2`.
    rw [isKUpModular_iff]
    obtain ⟨t, _, htEq⟩ := exists_upModularityAt_eq pathFiveGraph Finset.univ pathFiveCost
    rw [← htEq, upModularityAt_eq_card, heavyModules_eq_compSets]
    set A := (Finset.univ : Finset (Fin 5)).filter fun v ↦ t < pathFiveCost v
    have hcard_le_A : (compSets pathFiveGraph A).card ≤ A.card := by
      have hsub : compSets pathFiveGraph A ⊆ A.image (compOf pathFiveGraph A) := by
        intro K hK
        obtain ⟨v, hv, rfl⟩ := mem_compSets_iff.mp hK
        exact Finset.mem_image_of_mem _ hv
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    by_cases ht1 : (1 : ℝ) ≤ t
    · have hemp : A = ∅ := by
        ext v; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]
        fin_cases v <;> norm_num [pathFiveCost] <;> linarith
      have hc0 : compSets pathFiveGraph A = ∅ := by
        ext K; rw [hemp]; simp [mem_compSets_iff]
      rw [hc0]; simp
    · by_cases ht34 : (3 / 4 : ℝ) ≤ t
      · have hsub : A ⊆ {0} := by
          intro v hv
          have hgt := (Finset.mem_filter.mp hv).2
          fin_cases v <;> simp [pathFiveCost] at hgt ⊢ <;> linarith
        exact le_trans hcard_le_A (le_trans (Finset.card_le_card hsub) (by simp))
      · by_cases ht12 : (1 / 2 : ℝ) ≤ t
        · have hsub : A ⊆ {0, 4} := by
            intro v hv
            have hgt := (Finset.mem_filter.mp hv).2
            fin_cases v <;> simp [pathFiveCost] at hgt ⊢ <;> linarith
          exact le_trans hcard_le_A (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
        · by_cases ht14 : (1 / 4 : ℝ) ≤ t
          · have hAeq : A = {0, 1, 3, 4} := by
              ext v
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              fin_cases v <;> simp [pathFiveCost] <;> linarith
            have h0A : (0 : Fin 5) ∈ A := by rw [hAeq]; simp
            have h1A : (1 : Fin 5) ∈ A := by rw [hAeq]; simp
            have h3A : (3 : Fin 5) ∈ A := by rw [hAeq]; simp
            have h4A : (4 : Fin 5) ∈ A := by rw [hAeq]; simp
            have h01 : (1 : Fin 5) ∈ compOf pathFiveGraph A 0 :=
              mem_compOf_iff.mpr ⟨h0A, h1A,
                SimpleGraph.Adj.reachable ((pathFiveGraph_adj_iff _ _).mpr (Or.inl rfl))⟩
            have h34 : (4 : Fin 5) ∈ compOf pathFiveGraph A 3 :=
              mem_compOf_iff.mpr ⟨h3A, h4A,
                SimpleGraph.Adj.reachable ((pathFiveGraph_adj_iff _ _).mpr (Or.inl rfl))⟩
            have hcsub : compSets pathFiveGraph A ⊆
                {compOf pathFiveGraph A 0, compOf pathFiveGraph A 3} := by
              intro K hK
              obtain ⟨v, hvA, rfl⟩ := mem_compSets_iff.mp hK
              rw [hAeq] at hvA
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvA ⊢
              rcases hvA with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inl (compOf_eq_of_mem h01)
              · exact Or.inr rfl
              · exact Or.inr (compOf_eq_of_mem h34)
            exact le_trans (Finset.card_le_card hcsub) Finset.card_le_two
          · have hAeq : A = Finset.univ := by
              ext v
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              fin_cases v <;> norm_num [pathFiveCost] <;> linarith
            have htree := isSubtreeSet_univ pathFiveGraph_isTree
            rw [hAeq, compSets_eq_singleton_of_isSubtreeSet htree]
            simp
  · -- Show `¬ IsUpMonotonic` via `isKUpModular_one_iff_isUpMonotonic` at threshold `t = 1/2`.
    have hc_pos : ∀ v ∈ (Finset.univ : Finset (Fin 5)), 0 < pathFiveCost v := fun v _ ↦ by
      fin_cases v <;> norm_num [pathFiveCost]
    rw [← isKUpModular_one_iff_isUpMonotonic pathFiveGraph_isTree
      (isSubtreeSet_univ pathFiveGraph_isTree) hc_pos]
    intro hk1
    have hle1 : (compSets pathFiveGraph
        ((Finset.univ : Finset (Fin 5)).filter fun v ↦ (1 / 2 : ℝ) < pathFiveCost v)).card ≤ 1 := by
      have h1 := le_trans (upModularityAt_le_upModularity pathFiveGraph Finset.univ pathFiveCost
        (by norm_num : (0 : ℝ) ≤ 1 / 2)) (isKUpModular_iff.mp hk1)
      rwa [upModularityAt_eq_card, heavyModules_eq_compSets] at h1
    set A := (Finset.univ : Finset (Fin 5)).filter fun v ↦ (1 / 2 : ℝ) < pathFiveCost v
    have hAeq : A = {0, 4} := by
      ext v
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases v <;> norm_num [pathFiveCost]
    have h0A : (0 : Fin 5) ∈ A := by rw [hAeq]; simp
    have h4A : (4 : Fin 5) ∈ A := by rw [hAeq]; simp
    have hne : compOf pathFiveGraph A 0 ≠ compOf pathFiveGraph A 4 := by
      intro heq
      have h4in : (4 : Fin 5) ∈ compOf pathFiveGraph A 0 := by
        rw [heq]; exact mem_compOf_self h4A
      obtain ⟨_, _, ⟨w⟩⟩ := mem_compOf_iff.mp h4in
      cases w with
      | @cons _ y _ hadj _ =>
        set u : Fin 5 := y.1
        have huA : u ∈ A := y.2
        rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at huA
        have hadjT : pathFiveGraph.Adj 0 u := hadj
        rw [pathFiveGraph_adj_iff] at hadjT
        rcases huA with h | h <;> rw [h] at hadjT <;> omega
    have hsub2 : {compOf pathFiveGraph A 0, compOf pathFiveGraph A 4} ⊆
        compSets pathFiveGraph A := by
      intro K hK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      · exact mem_compSets_iff.mpr ⟨0, h0A, rfl⟩
      · exact mem_compSets_iff.mpr ⟨4, h4A, rfl⟩
    have hcard2 : ({compOf pathFiveGraph A 0,
        compOf pathFiveGraph A 4} : Finset (Finset (Fin 5))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    have hge2 : 2 ≤ (compSets pathFiveGraph A).card := hcard2 ▸ Finset.card_le_card hsub2
    omega
  · -- Nonempty heavy modules at `a = 1/2` (contains `compOf ... 0`).
    refine ⟨compOf pathFiveGraph
        ((Finset.univ : Finset (Fin 5)).filter fun v ↦ (1 / 2 : ℝ) < pathFiveCost v) ⟨0, by omega⟩,
      mem_heavyModules_iff.mpr (mem_compSets_iff.mpr ⟨⟨0, by omega⟩, ?_, rfl⟩)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    norm_num [pathFiveCost]

end ConcreteWitness

end Papers.arxiv_2504_17887
