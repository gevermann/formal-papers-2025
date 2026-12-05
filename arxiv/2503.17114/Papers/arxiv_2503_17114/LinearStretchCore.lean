module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
public import Papers.arxiv_2503_17114.CircuitSupportPolyTime
public import Papers.arxiv_2503_17114.Defs
public import Papers.arxiv_2503_17114.SignedCyclesReduce
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Linear-Stretch `Mon-NC⁰₃-Avoid` Algorithm and Soundness Core

This module defines the deterministic linear-stretch range-avoidance algorithm `solveMonNC03Avoid`
for monotone `3`-local circuits (`m > n`), together with the monotone-to-`Maj_3` reduction
(`monToMajElim`) and the two-intersection forcing claim (`claim_2_inter`), and proves their
complete mathematical soundness unconditionally under standard Lean axioms.

The polynomial-time (`FP`) proofs and headline theorems (`thm_improvedmonavoid`, `thm_monavoid`,
`thm_mon_to_maj`, `thm_2_inter`) live in `LinearStretch.lean`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits

/-! ### 1. Three-Variable Monotone Truth Tables and Gate Extraction -/

/-- `3`-variable truth table `((f000, f001), (f010, f011)), ((f100, f101), (f110, f111))`. -/
abbrev TT3 := ((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool))

/-- Extracted `3`-local gate `(outIdx, (u, (v, w)), tt)`. -/
abbrev Gate3 := (ℕ × (ℕ × (ℕ × ℕ))) × TT3

/-- Evaluate a `3`-variable truth table on `(a, b, d)`. -/
@[expose]
def evalTT3 (tt : TT3) (a b d : Bool) : Bool :=
  let half := if a then tt.2 else tt.1
  let quarter := if b then half.2 else half.1
  if d then quarter.2 else quarter.1

/-- Canonical `Maj_3` truth table (`true` iff at least two of `a, b, d` are `true`). -/
@[expose]
def maj3TT : TT3 :=
  (((false, false), (false, true)), ((false, true), (true, true)))

/-- Explicit Boolean formula for `evalTT3 maj3TT`. -/
theorem evalTT3_maj3TT (a b d : Bool) :
    evalTT3 maj3TT a b d = ((a && b) || (a && d) || (b && d)) := by
  cases a <;> cases b <;> cases d <;> rfl

/-- Monotonicity predicate on `TT3`. -/
@[expose]
def IsMonoTT3 (tt : TT3) : Prop :=
  ∀ a₁ b₁ d₁ a₂ b₂ d₂ : Bool,
    a₁ ≤ a₂ → b₁ ≤ b₂ → d₁ ≤ d₂ → evalTT3 tt a₁ b₁ d₁ ≤ evalTT3 tt a₂ b₂ d₂

/-- Extract the `3`-local gate descriptor of output `j` from a monotone circuit code and its
support list `supps`. -/
@[expose]
def extractGate3 (n : ℕ) (code : List (Monotone.signature.Op × List ℕ) × List ℕ)
    (supps : List (List ℕ)) (j : ℕ) : Gate3 :=
  let s := supps.getD j []
  let u := s.getD 0 0
  let v := s.getD 1 0
  let w := s.getD 2 0
  let ev (a b d : Bool) : Bool :=
    (evalOutputs Monotone.interpretation false code
      (boolListOfAssign n [(u, a), (v, b), (w, d)])).getD j false
  ((j, (u, (v, w))),
    (((ev false false false, ev false false true), (ev false true false, ev false true true)),
     ((ev true false false, ev true false true), (ev true true false, ev true true true))))

/-- Extract all `m` output `Gate3` descriptors from a multi-output monotone circuit. -/
@[expose]
def extractAllGate3 (c : MultiMonotoneCircuit) : List Gate3 :=
  let supps := outputSupportsCode c.1 c.2.2.code
  (List.range c.2.1).map (extractGate3 c.1 c.2.2.code supps)

/-- `extractAllGate3` produces one `Gate3` per circuit output. -/
@[simp] theorem length_extractAllGate3 (c : MultiMonotoneCircuit) :
    (extractAllGate3 c).length = c.2.1 := by
  simp [extractAllGate3]

/-- The output indices of `extractAllGate3 c` are `List.range c.2.1`. -/
theorem map_outIdx_extractAllGate3 (c : MultiMonotoneCircuit) :
    (extractAllGate3 c).map (fun g => g.1.1) = List.range c.2.1 := by
  simp [extractAllGate3, extractGate3, List.map_map, Function.comp_def]

theorem evalTT3_extractGate3 (c : MultiMonotoneCircuit) (hn : 0 < c.1)
    (hnc : IsMonNC0 3 c.2.2) (j : Fin c.2.1) :
    let g := extractGate3 c.1 c.2.2.code (outputSupportsCode c.1 c.2.2.code) j.val
    g.1.1 = j.val ∧
      IsMonoTT3 g.2 ∧
      ∃ (hu : g.1.2.1 < c.1) (hv : g.1.2.2.1 < c.1) (hw : g.1.2.2.2 < c.1),
        ∀ x : Fin c.1 → Bool,
          c.2.2.eval Monotone.interpretation x j =
            evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv⟩) (x ⟨g.1.2.2.2, hw⟩) := by
  obtain ⟨_, hnd, hmem, hlen⟩ := outputSupportsCode_spec c.2.2
  set supps := outputSupportsCode c.1 c.2.2.code
  set s := supps.getD j.val []
  have hs_nd : s.Nodup := hnd j
  have hs_le : s.length ≤ 3 := by rw [hlen j]; exact hnc j
  have hs_lt : ∀ w ∈ s, w < c.1 := fun w hw => ((hmem j w).mp hw).1
  set u := s.getD 0 0
  set v := s.getD 1 0
  set w := s.getD 2 0
  have hget_lt : ∀ idx, s.getD idx 0 < c.1 := fun idx => by
    by_cases h : idx < s.length
    · rw [List.getD_eq_getElem _ _ h]; exact hs_lt _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact hn
  have hu : u < c.1 := hget_lt 0
  have hv : v < c.1 := hget_lt 1
  have hw : w < c.1 := hget_lt 2
  have hev_fn : ∀ a b d : Bool,
      let x' : Fin c.1 → Bool := fun i =>
        (boolListOfAssign c.1 [(u, a), (v, b), (w, d)]).getD i.val false
      (evalOutputs Monotone.interpretation false c.2.2.code
        (boolListOfAssign c.1 [(u, a), (v, b), (w, d)])).getD j.val false =
        c.2.2.eval Monotone.interpretation x' j := by
    intro a b d x'
    have hx'_list : List.ofFn x' = boolListOfAssign c.1 [(u, a), (v, b), (w, d)] := by
      apply List.ext_getElem (by simp)
      intro i _ hi2
      simp only [List.getElem_ofFn, x', List.getD_eq_getElem _ _ hi2]
    rw [← hx'_list, Circuit.evalOutputs_code, List.getD_eq_getElem _ _ (by simp [j.isLt]),
      List.getElem_ofFn]
  have hmono_tt : IsMonoTT3 (extractGate3 c.1 c.2.2.code supps j.val).2 := by
    intro a₁ b₁ d₁ a₂ b₂ d₂ ha hb hd
    have hpt : ∀ (a b d : Bool),
        evalTT3 (extractGate3 c.1 c.2.2.code supps j.val).2 a b d =
          c.2.2.eval Monotone.interpretation
            (fun i => (boolListOfAssign c.1 [(u, a), (v, b), (w, d)]).getD i.val false) j := by
      intro a b d
      rw [← hev_fn a b d]
      cases a <;> cases b <;> cases d <;> rfl
    rw [hpt, hpt]
    apply circuit_eval_monotone c.2.2
    intro i
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), getElem_boolListOfAssign i.isLt,
      List.getD_eq_getElem _ _ (by simp [i.isLt]), getElem_boolListOfAssign i.isLt]
    simp only [List.find?_cons]
    by_cases h1 : (u == i.val) = true
    · simp [h1, ha]
    · simp only [Bool.eq_false_iff.mpr h1]
      by_cases h2 : (v == i.val) = true
      · simp [h2, hb]
      · simp only [Bool.eq_false_iff.mpr h2]
        by_cases h3 : (w == i.val) = true
        · simp [h3, hd]
        · simp [Bool.eq_false_iff.mpr h3]
  refine ⟨rfl, hmono_tt, hu, hv, hw, fun x => ?_⟩
  set a := x ⟨u, hu⟩
  set b := x ⟨v, hv⟩
  set d := x ⟨w, hw⟩
  let x' : Fin c.1 → Bool := fun i =>
    (boolListOfAssign c.1 [(u, a), (v, b), (w, d)]).getD i.val false
  have hagree : ∀ k ∈ c.2.2.program.wireSupport (c.2.2.outputs j), x k = x' k := by
    intro k hk
    have hk_mem : k.val ∈ s := (hmem j k.val).mpr ⟨k.isLt, hk⟩
    have hx'_k : x' k = (([(u, a), (v, b), (w, d)] : List (ℕ × Bool)).find?
        fun p => p.1 == k.val).elim false Prod.snd := by
      dsimp only [x']
      rw [List.getD_eq_getElem _ _ (by simp [k.isLt]), getElem_boolListOfAssign k.isLt]
    rw [hx'_k]
    cases hs : s with
    | nil => simp [hs] at hk_mem
    | cons s0 r1 =>
      have hu_eq : u = s0 := by simp [u, hs]
      cases r1 with
      | nil =>
        rw [hs, List.mem_singleton] at hk_mem
        have hk_u : k.val = u := hk_mem.trans hu_eq.symm
        simp only [List.find?_cons, hk_u, beq_self_eq_true, Option.elim_some, a]
        congr 1; exact Fin.ext hk_u
      | cons s1 r2 =>
        have hv_eq : v = s1 := by simp [v, hs]
        cases r2 with
        | nil =>
          have hne01 : u ≠ v := by
            rw [hs] at hs_nd; rw [hu_eq, hv_eq]
            simpa using (List.nodup_cons.mp hs_nd).1
          rw [hs] at hk_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
          rcases hk_mem with h0 | h1
          · have hk_u : k.val = u := h0.trans hu_eq.symm
            simp only [List.find?_cons, hk_u, beq_self_eq_true, Option.elim_some, a]
            congr 1; exact Fin.ext hk_u
          · have hk_v : k.val = v := h1.trans hv_eq.symm
            simp only [List.find?_cons, hk_v, beq_false_of_ne hne01,
              beq_self_eq_true, Option.elim_some, b]
            exact congrArg x (Fin.ext hk_v)
        | cons s2 r3 =>
          cases r3 with
          | nil =>
            have hw_eq : w = s2 := by simp [w, hs]
            rw [hs] at hs_nd hk_mem
            have hnd1 := List.nodup_cons.mp hs_nd
            have hnd2 := List.nodup_cons.mp hnd1.2
            have hne01 : u ≠ v := by rw [hu_eq, hv_eq]; intro h; exact hnd1.1 (by simp [h])
            have hne02 : u ≠ w := by rw [hu_eq, hw_eq]; intro h; exact hnd1.1 (by simp [h])
            have hne12 : v ≠ w := by rw [hv_eq, hw_eq]; intro h; exact hnd2.1 (by simp [h])
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
            rcases hk_mem with h0 | h1 | h2
            · have hk_u : k.val = u := h0.trans hu_eq.symm
              simp only [List.find?_cons, hk_u, beq_self_eq_true, Option.elim_some, a]
              exact congrArg x (Fin.ext hk_u)
            · have hk_v : k.val = v := h1.trans hv_eq.symm
              simp only [List.find?_cons, hk_v, beq_false_of_ne hne01,
                beq_self_eq_true, Option.elim_some, b]
              exact congrArg x (Fin.ext hk_v)
            · have hk_w : k.val = w := h2.trans hw_eq.symm
              simp only [List.find?_cons, hk_w, beq_false_of_ne hne02,
                beq_false_of_ne hne12, beq_self_eq_true, Option.elim_some, d]
              exact congrArg x (Fin.ext hk_w)
          | cons _ _ => rw [hs] at hs_le; simp at hs_le; omega
  have htr := c.2.2.program.trace_congr Monotone.interpretation x x' (c.2.2.outputs j) hagree
  change c.2.2.program.trace Monotone.interpretation x (c.2.2.outputs j) = _
  rw [htr]
  have htr' : c.2.2.program.trace Monotone.interpretation x' (c.2.2.outputs j) =
      c.2.2.eval Monotone.interpretation x' j := rfl
  rw [htr', ← hev_fn a b d]
  change _ = evalTT3 (extractGate3 c.1 c.2.2.code supps j.val).2 a b d
  cases a <;> cases b <;> cases d <;> rfl

/-! ### 2. Signed-Literal Variable Map and Substitution Algebra -/

/-- Partial variable entry: `(false, (b, 0))` represents fixed constant `b`;
`(true, (pol, r))` represents signed literal `(x_r == pol)` pointing to active root `r`. -/
abbrev VarVal := Bool × (Bool × ℕ)

/-- Evaluate a `VarVal` entry under a truth assignment `x : Fin n → Bool`. -/
@[expose]
def evalVarVal {n : ℕ} (x : Fin n → Bool) (e : VarVal) : Bool :=
  if e.1 then
    if h : e.2.2 < n then (x ⟨e.2.2, h⟩ == e.2.1) else false
  else e.2.1

/-- Branch formula for `evalVarVal`. -/
theorem evalVarVal_eq_ite {n : ℕ} (x : Fin n → Bool) (e : VarVal) :
    evalVarVal x e =
      if e.1 then (if h : e.2.2 < n then (x ⟨e.2.2, h⟩ == e.2.1) else false) else e.2.1 := rfl

/-- Check whether `r` is currently an active root in `varMap`. -/
@[expose]
def isActiveRoot (varMap : List VarVal) (r : ℕ) : Bool :=
  let e := varMap.getD r (false, (false, 0))
  e.1 && e.2.1 && (e.2.2 == r)

/-- Active root indices `< varMap.length`. -/
@[expose]
def activeRoots (varMap : List VarVal) : List ℕ :=
  (List.range varMap.length).filter (isActiveRoot varMap)

/-- Filter formula for `activeRoots`. -/
theorem activeRoots_eq_filter (varMap : List VarVal) :
    activeRoots varMap = (List.range varMap.length).filter (isActiveRoot varMap) := rfl

/-- Fix active root `r` to constant `val`, substituting through all entries pointing to `r`. -/
@[expose]
def setRootConst (varMap : List VarVal) (r : ℕ) (val : Bool) : List VarVal :=
  varMap.map fun e => if e.1 && e.2.2 == r then (false, (val == e.2.1, 0)) else e

/-- `setRootConst` preserves the length of `varMap`. -/
@[simp] theorem length_setRootConst (varMap : List VarVal) (r : ℕ) (val : Bool) :
    (setRootConst varMap r val).length = varMap.length := by simp [setRootConst]

/-- Identify active root `r₂` with `(x_{r₁} == pol)` (`r₁ ≠ r₂`), substituting through all entries
pointing to `r₂`. -/
@[expose]
def setRootEquiv (varMap : List VarVal) (r₂ : ℕ) (pol : Bool) (r₁ : ℕ) : List VarVal :=
  varMap.map fun e => if e.1 && e.2.2 == r₂ then (true, (e.2.1 == pol, r₁)) else e

/-- `setRootEquiv` preserves the length of `varMap`. -/
@[simp] theorem length_setRootEquiv (varMap : List VarVal) (r₂ : ℕ) (pol : Bool) (r₁ : ℕ) :
    (setRootEquiv varMap r₂ pol r₁).length = varMap.length := by simp [setRootEquiv]

/-- Well-formedness of a `varMap` of length `n`: every alive entry points to a current active
root `< n`. -/
@[expose]
def ValidVarMap (n : ℕ) (varMap : List VarVal) : Prop :=
  varMap.length = n ∧
    ∀ i, i < n →
      let e := varMap.getD i (false, (false, 0))
      e.1 = true → e.2.2 < n ∧ varMap.getD e.2.2 (false, (false, 0)) = (true, (true, e.2.2))

/-- Consistency of a Boolean input `x : Fin n → Bool` with `varMap`. -/
@[expose]
def VarMapSatisfied {n : ℕ} (varMap : List VarVal) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, x i = evalVarVal x (varMap.getD i.val (false, (false, 0)))

theorem validVarMap_init (n : ℕ) :
    ValidVarMap n ((List.range n).map fun i => (true, (true, i))) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp only [List.getElem_map, List.getElem_range]
  intro _
  refine ⟨hi, ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

theorem varMapSatisfied_init {n : ℕ} (x : Fin n → Bool) :
    VarMapSatisfied ((List.range n).map fun i => (true, (true, i))) x := by
  intro i
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
  simp [evalVarVal, i.isLt]

theorem isActiveRoot_iff {n : ℕ} {varMap : List VarVal} (_hv : ValidVarMap n varMap)
    {r : ℕ} (_hr : r < n) :
    isActiveRoot varMap r = true ↔ varMap.getD r (false, (false, 0)) = (true, (true, r)) := by
  unfold isActiveRoot
  rcases h : varMap.getD r (false, (false, 0)) with ⟨a, ⟨b, k⟩⟩
  cases a <;> cases b <;> simp

theorem mem_activeRoots_iff {n : ℕ} {varMap : List VarVal} (hv : ValidVarMap n varMap)
    {r : ℕ} :
    r ∈ activeRoots varMap ↔ r < n ∧ varMap.getD r (false, (false, 0)) = (true, (true, r)) := by
  unfold activeRoots
  rw [List.mem_filter, List.mem_range, hv.1]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (isActiveRoot_iff hv h1).mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, (isActiveRoot_iff hv h1).mpr h2⟩⟩

theorem getD_setRootConst {n : ℕ} {varMap : List VarVal} (hv : ValidVarMap n varMap)
    (r : ℕ) (val : Bool) {i : ℕ} (hi : i < n) :
    (setRootConst varMap r val).getD i (false, (false, 0)) =
      let e := varMap.getD i (false, (false, 0))
      if e.1 && e.2.2 == r then (false, (val == e.2.1, 0)) else e := by
  have hlen : i < (setRootConst varMap r val).length := by simp [setRootConst, hv.1, hi]
  rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ (by rw [hv.1]; exact hi)]
  simp [setRootConst]

theorem getD_setRootEquiv {n : ℕ} {varMap : List VarVal} (hv : ValidVarMap n varMap)
    (r₂ : ℕ) (pol : Bool) (r₁ : ℕ) {i : ℕ} (hi : i < n) :
    (setRootEquiv varMap r₂ pol r₁).getD i (false, (false, 0)) =
      let e := varMap.getD i (false, (false, 0))
      if e.1 && e.2.2 == r₂ then (true, (e.2.1 == pol, r₁)) else e := by
  have hlen : i < (setRootEquiv varMap r₂ pol r₁).length := by simp [setRootEquiv, hv.1, hi]
  rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ (by rw [hv.1]; exact hi)]
  simp [setRootEquiv]

theorem validVarMap_setRootConst {n : ℕ} {varMap : List VarVal}
    (hv : ValidVarMap n varMap) {r : ℕ} (hr : r ∈ activeRoots varMap) (val : Bool) :
    ValidVarMap n (setRootConst varMap r val) ∧
      (activeRoots (setRootConst varMap r val)).length + 1 = (activeRoots varMap).length := by
  obtain ⟨hr_lt, hr_root⟩ := (mem_activeRoots_iff hv).mp hr
  have hv' : ValidVarMap n (setRootConst varMap r val) := by
    refine ⟨by simp [setRootConst, hv.1], fun i hi => ?_⟩
    rw [getD_setRootConst hv r val hi]
    dsimp only
    split_ifs with hc
    · intro h; simp at h
    · intro h1
      obtain ⟨hlt, hrt⟩ := hv.2 i hi h1
      have hne : (varMap.getD i (false, (false, 0))).2.2 ≠ r := by
        intro heq; apply hc; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨h1, heq⟩
      refine ⟨hlt, ?_⟩
      rw [getD_setRootConst hv r val hlt]
      dsimp only; rw [hrt]; simp only [Bool.true_and, beq_false_of_ne hne, Bool.false_eq_true,
        ↓reduceIte]
  refine ⟨hv', ?_⟩
  have hflt : activeRoots (setRootConst varMap r val) = (activeRoots varMap).filter (· != r) := by
    unfold activeRoots
    rw [hv'.1, hv.1, List.filter_filter]
    refine List.filter_congr fun i hi => ?_
    have hi_lt : i < n := List.mem_range.mp hi
    by_cases hir : i = r
    · subst hir
      have : isActiveRoot (setRootConst varMap i val) i = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [isActiveRoot_iff hv' hi_lt, getD_setRootConst hv i val hi_lt, hr_root] at h
        simp at h
      simp [this]
    · have hne_b : (i != r) = true := bne_iff_ne.mpr hir
      rw [hne_b, Bool.true_and]
      by_cases ha : isActiveRoot varMap i = true
      · have hrt := (isActiveRoot_iff hv hi_lt).mp ha
        rw [ha, (isActiveRoot_iff hv' hi_lt).mpr]
        rw [getD_setRootConst hv r val hi_lt, hrt]
        simp [beq_false_of_ne hir]
      · have haf : isActiveRoot varMap i = false := Bool.eq_false_iff.mpr ha
        rw [haf, Bool.eq_false_iff]; intro h
        rw [isActiveRoot_iff hv' hi_lt, getD_setRootConst hv r val hi_lt] at h
        dsimp only at h
        split_ifs at h
        · simp at h
        · exact ha ((isActiveRoot_iff hv hi_lt).mpr h)
  rw [hflt]
  have hnd : (activeRoots varMap).Nodup := List.nodup_range.filter _
  have hcnt : ((activeRoots varMap).filter (· == r)).length = 1 := by
    rw [← List.count_eq_length_filter, List.Nodup.count hnd]; simp [hr]
  have hp := length_filter_compl (activeRoots varMap) (· != r)
  have hn : (activeRoots varMap).filter (fun i => !(i != r)) =
      (activeRoots varMap).filter (· == r) := List.filter_congr fun i _ => by simp [bne]
  rw [hn, hcnt] at hp; exact hp

theorem varMapSatisfied_setRootConst {n : ℕ} {varMap : List VarVal} {x : Fin n → Bool}
    (hv : ValidVarMap n varMap) (hs : VarMapSatisfied varMap x)
    {r : ℕ} (hr : r < n) {val : Bool} (hxr : x ⟨r, hr⟩ = val) :
    VarMapSatisfied (setRootConst varMap r val) x := by
  intro i
  rw [getD_setRootConst hv r val i.isLt]
  have hi := hs i
  dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [hi]; unfold evalVarVal
    rw [hc.1, hc.2]; simp [hr, hxr]
  · exact hi

theorem validVarMap_setRootEquiv {n : ℕ} {varMap : List VarVal}
    (hv : ValidVarMap n varMap) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ∈ activeRoots varMap) (hr₂ : r₂ ∈ activeRoots varMap) (hne : r₁ ≠ r₂)
    (pol : Bool) :
    ValidVarMap n (setRootEquiv varMap r₂ pol r₁) ∧
      (activeRoots (setRootEquiv varMap r₂ pol r₁)).length + 1 = (activeRoots varMap).length ∧
      ∀ r ∈ activeRoots varMap, r ≠ r₂ → r ∈ activeRoots (setRootEquiv varMap r₂ pol r₁) := by
  obtain ⟨hr1_lt, hr1_root⟩ := (mem_activeRoots_iff hv).mp hr₁
  obtain ⟨hr2_lt, hr2_root⟩ := (mem_activeRoots_iff hv).mp hr₂
  have hv' : ValidVarMap n (setRootEquiv varMap r₂ pol r₁) := by
    refine ⟨by simp [setRootEquiv, hv.1], fun i hi => ?_⟩
    rw [getD_setRootEquiv hv r₂ pol r₁ hi]
    dsimp only
    split_ifs with hc
    · intro _
      refine ⟨hr1_lt, ?_⟩
      rw [getD_setRootEquiv hv r₂ pol r₁ hr1_lt, hr1_root]
      simp [beq_false_of_ne hne]
    · intro h1
      obtain ⟨hlt, hrt⟩ := hv.2 i hi h1
      have hne2 : (varMap.getD i (false, (false, 0))).2.2 ≠ r₂ := by
        intro heq; apply hc; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨h1, heq⟩
      refine ⟨hlt, ?_⟩
      rw [getD_setRootEquiv hv r₂ pol r₁ hlt]
      dsimp only; rw [hrt]; simp only [Bool.true_and, beq_false_of_ne hne2, Bool.false_eq_true,
        ↓reduceIte]
  have hflt : activeRoots (setRootEquiv varMap r₂ pol r₁) =
      (activeRoots varMap).filter (· != r₂) := by
    unfold activeRoots
    rw [hv'.1, hv.1, List.filter_filter]
    refine List.filter_congr fun i hi => ?_
    have hi_lt : i < n := List.mem_range.mp hi
    by_cases hir : i = r₂
    · subst hir
      have : isActiveRoot (setRootEquiv varMap i pol r₁) i = false := by
        rw [Bool.eq_false_iff]; intro h
        rw [isActiveRoot_iff hv' hi_lt, getD_setRootEquiv hv i pol r₁ hi_lt, hr2_root] at h
        simp [hne] at h
      simp [this]
    · have hne_b : (i != r₂) = true := bne_iff_ne.mpr hir
      rw [hne_b, Bool.true_and]
      by_cases ha : isActiveRoot varMap i = true
      · have hrt := (isActiveRoot_iff hv hi_lt).mp ha
        rw [ha, (isActiveRoot_iff hv' hi_lt).mpr]
        rw [getD_setRootEquiv hv r₂ pol r₁ hi_lt, hrt]
        simp [beq_false_of_ne hir]
      · have haf : isActiveRoot varMap i = false := Bool.eq_false_iff.mpr ha
        rw [haf, Bool.eq_false_iff]; intro h
        rw [isActiveRoot_iff hv' hi_lt, getD_setRootEquiv hv r₂ pol r₁ hi_lt] at h
        dsimp only at h
        split_ifs at h with hc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          have hi1 : i = r₁ := (congrArg (fun e : VarVal => e.2.2) h).symm
          subst hi1
          have := hc.2
          rw [hr1_root] at this; exact hne this
        · exact ha ((isActiveRoot_iff hv hi_lt).mpr h)
  refine ⟨hv', ?_, fun r hr hne2 => by
    rw [hflt]; exact List.mem_filter.mpr ⟨hr, by simp [hne2]⟩⟩
  rw [hflt]
  have hnd : (activeRoots varMap).Nodup := List.nodup_range.filter _
  have hcnt : ((activeRoots varMap).filter (· == r₂)).length = 1 := by
    rw [← List.count_eq_length_filter, List.Nodup.count hnd]; simp [hr₂]
  have hp := length_filter_compl (activeRoots varMap) (· != r₂)
  have hn : (activeRoots varMap).filter (fun i => !(i != r₂)) =
      (activeRoots varMap).filter (· == r₂) := List.filter_congr fun i _ => by simp [bne]
  rw [hn, hcnt] at hp; exact hp

theorem varMapSatisfied_setRootEquiv {n : ℕ} {varMap : List VarVal} {x : Fin n → Bool}
    (hv : ValidVarMap n varMap) (hs : VarMapSatisfied varMap x)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < n) (hr₂ : r₂ < n) {pol : Bool}
    (hxeq : x ⟨r₂, hr₂⟩ = (x ⟨r₁, hr₁⟩ == pol)) :
    VarMapSatisfied (setRootEquiv varMap r₂ pol r₁) x := by
  intro i
  rw [getD_setRootEquiv hv r₂ pol r₁ i.isLt]
  have hi := hs i
  dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [hi]; unfold evalVarVal
    rw [hc.1, hc.2]; simp only [hr₁, hr₂, ↓reduceIte, ↓reduceDIte, hxeq]
    cases x ⟨r₁, hr₁⟩ <;> cases pol <;> cases (varMap.getD i.val (false, (false, 0))).2.1 <;> rfl
  · exact hi

/-! ### 3. Gate Substitution, Classification, and Elimination Step -/

/-- Distinct active roots appearing among the three inputs of gate `g` under `varMap`. -/
@[expose]
def gateRoots (varMap : List VarVal) (g : Gate3) : List ℕ :=
  let eu := varMap.getD g.1.2.1 (false, (false, 0))
  let ev := varMap.getD g.1.2.2.1 (false, (false, 0))
  let ew := varMap.getD g.1.2.2.2 (false, (false, 0))
  dedupNat (([eu, ev, ew].filter Prod.fst).map fun e => e.2.2)

/-- List formula for `gateRoots`. -/
theorem gateRoots_eq_dedupNat (varMap : List VarVal) (g : Gate3) :
    gateRoots varMap g =
      dedupNat (([varMap.getD g.1.2.1 (false, (false, 0)),
        varMap.getD g.1.2.2.1 (false, (false, 0)),
        varMap.getD g.1.2.2.2 (false, (false, 0))].filter Prod.fst).map fun e => e.2.2) := rfl

/-- Evaluate a `VarVal` entry under a `3`-bit assignment `(a0, a1, a2)` to `(r0, r1, r2)`. -/
@[expose]
def evalEntryAt3 (r0 r1 _r2 : ℕ) (a0 a1 a2 : Bool) (e : VarVal) : Bool :=
  if !e.1 then e.2.1
  else
    let base := if e.2.2 == r0 then a0 else if e.2.2 == r1 then a1 else a2
    base == e.2.1

/-- Branch formula for `evalEntryAt3`. -/
theorem evalEntryAt3_eq_ite (r0 r1 r2 : ℕ) (a0 a1 a2 : Bool) (e : VarVal) :
    evalEntryAt3 r0 r1 r2 a0 a1 a2 e =
      if !e.1 then e.2.1
      else ((if e.2.2 == r0 then a0 else if e.2.2 == r1 then a1 else a2) == e.2.1) := rfl

/-- Evaluate gate `g` under `varMap` on a `3`-bit assignment `(a0, a1, a2)` to `gateRoots`. -/
@[expose]
def evalGateUnder (varMap : List VarVal) (g : Gate3) (a0 a1 a2 : Bool) : Bool :=
  let rs := gateRoots varMap g
  let r0 := rs.getD 0 0
  let r1 := rs.getD 1 0
  let r2 := rs.getD 2 0
  let eu := varMap.getD g.1.2.1 (false, (false, 0))
  let ev := varMap.getD g.1.2.2.1 (false, (false, 0))
  let ew := varMap.getD g.1.2.2.2 (false, (false, 0))
  evalTT3 g.2 (evalEntryAt3 r0 r1 r2 a0 a1 a2 eu)
    (evalEntryAt3 r0 r1 r2 a0 a1 a2 ev)
    (evalEntryAt3 r0 r1 r2 a0 a1 a2 ew)

/-- Expansion of `evalGateUnder`. -/
theorem evalGateUnder_eq (varMap : List VarVal) (g : Gate3) (a0 a1 a2 : Bool) :
    evalGateUnder varMap g a0 a1 a2 =
      let rs := gateRoots varMap g
      evalTT3 g.2
        (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2
          (varMap.getD g.1.2.1 (false, (false, 0))))
        (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2
          (varMap.getD g.1.2.2.1 (false, (false, 0))))
        (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2
          (varMap.getD g.1.2.2.2 (false, (false, 0)))) := rfl

/-- All eight `3`-bit Boolean triples. -/
@[expose]
def allTriplesBool : List (Bool × (Bool × Bool)) :=
  [(false, (false, false)), (false, (false, true)),
   (false, (true, false)), (false, (true, true)),
   (true, (false, false)), (true, (false, true)),
   (true, (true, false)), (true, (true, true))]

/-- Every Boolean triple belongs to `allTriplesBool`. -/
theorem mem_allTriplesBool (b0 b1 b2 : Bool) : (b0, (b1, b2)) ∈ allTriplesBool := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [allTriplesBool]

/-- If some output bit `b` is unreachable by `g` under `varMap`, return `some b`. -/
@[expose]
def gate3Unreachable (varMap : List VarVal) (g : Gate3) : Option Bool :=
  if !(allTriplesBool.any fun t => evalGateUnder varMap g t.1 t.2.1 t.2.2 == false) then
    some false
  else if !(allTriplesBool.any fun t => evalGateUnder varMap g t.1 t.2.1 t.2.2 == true) then
    some true
  else none

/-- Branch formula for `gate3Unreachable`. -/
theorem gate3Unreachable_eq_ite (varMap : List VarVal) (g : Gate3) :
    gate3Unreachable varMap g =
      if !(allTriplesBool.any fun t => evalGateUnder varMap g t.1 t.2.1 t.2.2 == false) then
        some false
      else if !(allTriplesBool.any fun t => evalGateUnder varMap g t.1 t.2.1 t.2.2 == true) then
        some true
      else none := rfl

/-- Candidate `(outBit, (rootPos, forcedVal))` triples for `3`-local single-variable forcing. -/
@[expose]
def forcing3Cands : List (Bool × (ℕ × Bool)) :=
  [(false, (0, false)), (false, (0, true)), (true, (0, false)), (true, (0, true)),
   (false, (1, false)), (false, (1, true)), (true, (1, false)), (true, (1, true)),
   (false, (2, false)), (false, (2, true)), (true, (2, false)), (true, (2, true))]

/-- Membership characterization for `forcing3Cands`. -/
theorem mem_forcing3Cands_iff {c : Bool × (ℕ × Bool)} :
    c ∈ forcing3Cands ↔ c.2.1 = 0 ∨ c.2.1 = 1 ∨ c.2.1 = 2 := by
  rcases c with ⟨a, p, b⟩
  cases a <;> cases b <;> simp [forcing3Cands]

/-- Extract the `pos`-th coordinate (`0, 1, 2`) of a Boolean triple `t`. -/
@[expose]
def tripleCoord (t : Bool × (Bool × Bool)) (pos : ℕ) : Bool :=
  if pos == 0 then t.1 else if pos == 1 then t.2.1 else t.2.2

/-- Coordinate `0` of `tripleCoord`. -/
@[simp] theorem tripleCoord_zero (t : Bool × (Bool × Bool)) : tripleCoord t 0 = t.1 := rfl
/-- Coordinate `1` of `tripleCoord`. -/
@[simp] theorem tripleCoord_one (t : Bool × (Bool × Bool)) : tripleCoord t 1 = t.2.1 := rfl
/-- Coordinate `2` of `tripleCoord`. -/
@[simp] theorem tripleCoord_two (t : Bool × (Bool × Bool)) : tripleCoord t 2 = t.2.2 := rfl

/-- If setting `g` to `outB` forces an active root `r ∈ gateRoots varMap g` to `valB`, return
`some (outB, (r, valB))`. -/
@[expose]
def gate3Forcing (varMap : List VarVal) (g : Gate3) : Option (Bool × (ℕ × Bool)) :=
  let rs := gateRoots varMap g
  (forcing3Cands.find? fun cand =>
    (cand.2.1 < rs.length) &&
      allTriplesBool.all fun t =>
        if evalGateUnder varMap g t.1 t.2.1 t.2.2 == cand.1 then
          tripleCoord t cand.2.1 == cand.2.2
        else true).map fun cand =>
    (cand.1, (rs.getD cand.2.1 0, cand.2.2))

/-- Search formula for `gate3Forcing`. -/
theorem gate3Forcing_eq_find (varMap : List VarVal) (g : Gate3) :
    gate3Forcing varMap g =
      let rs := gateRoots varMap g
      (forcing3Cands.find? fun cand =>
        (cand.2.1 < rs.length) &&
          allTriplesBool.all fun t =>
            if evalGateUnder varMap g t.1 t.2.1 t.2.2 == cand.1 then
              tripleCoord t cand.2.1 == cand.2.2
            else true).map fun cand =>
        (cand.1, (rs.getD cand.2.1 0, cand.2.2)) := rfl

/-- Key `3`-variable monotone classification lemma: if `g.2` is monotone and neither
`gate3Unreachable` nor `gate3Forcing` triggers for `g` under a valid `varMap`, then all three
inputs of `g` are alive on pairwise distinct active roots, and `g.2 = maj3TT`. -/
theorem gate3_is_signed_maj3_of_no_elim {varMap : List VarVal}
    {g : Gate3} (hmono : IsMonoTT3 g.2)
    (hunr : gate3Unreachable varMap g = none) (hfrc : gate3Forcing varMap g = none) :
    let eu := varMap.getD g.1.2.1 (false, (false, 0))
    let ev := varMap.getD g.1.2.2.1 (false, (false, 0))
    let ew := varMap.getD g.1.2.2.2 (false, (false, 0))
    eu.1 = true ∧ ev.1 = true ∧ ew.1 = true ∧
      eu.2.2 ≠ ev.2.2 ∧ eu.2.2 ≠ ew.2.2 ∧ ev.2.2 ≠ ew.2.2 ∧
      g.2 = maj3TT := by
  -- Reduce to finite `Bool` reasoning over the three inputs and `evalGateUnder`.
  set eu := varMap.getD g.1.2.1 (false, (false, 0))
  set ev := varMap.getD g.1.2.2.1 (false, (false, 0))
  set ew := varMap.getD g.1.2.2.2 (false, (false, 0))
  set rs := gateRoots varMap g
  have hhasF : ∃ t ∈ allTriplesBool, evalGateUnder varMap g t.1 t.2.1 t.2.2 = false := by
    unfold gate3Unreachable at hunr
    by_cases hf :
        (!(allTriplesBool.any fun t => evalGateUnder varMap g t.1 t.2.1 t.2.2 == false)) = true
    · simp only [hf, ↓reduceIte] at hunr; cases hunr
    · simp only [Bool.not_eq_true', List.any_eq_false] at hf
      push Not at hf
      obtain ⟨t, ht, hteq⟩ := hf
      exact ⟨t, ht, beq_iff_eq.mp hteq⟩
  have hhasT : ∃ t ∈ allTriplesBool, evalGateUnder varMap g t.1 t.2.1 t.2.2 = true := by
    unfold gate3Unreachable at hunr
    by_cases hf :
        (!(allTriplesBool.any fun t => evalGateUnder varMap g t.1 t.2.1 t.2.2 == false)) = true
    · simp only [hf, ↓reduceIte] at hunr; cases hunr
    · by_cases ht :
          (!(allTriplesBool.any fun t => evalGateUnder varMap g t.1 t.2.1 t.2.2 == true)) = true
      · simp only [hf, ht, ↓reduceIte] at hunr; cases hunr
      · simp only [Bool.not_eq_true', List.any_eq_false] at ht
        push Not at ht
        obtain ⟨t, ht, hteq⟩ := ht
        exact ⟨t, ht, beq_iff_eq.mp hteq⟩
  have hnoFrc : ∀ (outB : Bool) (pos : ℕ) (valB : Bool), pos < rs.length → pos < 3 →
      ∃ t ∈ allTriplesBool, evalGateUnder varMap g t.1 t.2.1 t.2.2 = outB ∧
        tripleCoord t pos ≠ valB := by
    intro outB pos valB hpos hpos3
    have hmem_c : (outB, (pos, valB)) ∈ forcing3Cands := by
      interval_cases pos <;> cases outB <;> cases valB <;> simp [forcing3Cands]
    unfold gate3Forcing at hfrc
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at hfrc
    have hbad := hfrc (outB, (pos, valB)) hmem_c
    change ¬(((pos < rs.length) && allTriplesBool.all fun t =>
        if evalGateUnder varMap g t.1 t.2.1 t.2.2 == outB then
          tripleCoord t pos == valB
        else true) = true) at hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq, hpos, true_and, List.all_eq_true] at hbad
    push Not at hbad
    obtain ⟨t, ht, hte⟩ := hbad
    by_cases hev : evalGateUnder varMap g t.1 t.2.1 t.2.2 = outB
    · simp only [hev, beq_self_eq_true, ↓reduceIte] at hte
      exact ⟨t, ht, hev, fun h => hte (beq_iff_eq.mpr h)⟩
    · simp [beq_false_of_ne hev] at hte
  -- Step A: show `rs.length = 3` (forces alive inputs and pairwise distinct roots).
  have hrs_le3 : rs.length ≤ 3 := by
    have hsub_len : ∀ l : List ℕ, (dedupNat l).length ≤ l.length := fun l => by
      have hnd := nodup_dedupNat l
      have h1 : ∀ x ∈ dedupNat l, x ∈ l := fun x hx => mem_dedupNat.mp hx
      calc (dedupNat l).length = (dedupNat l).toFinset.card :=
            (List.toFinset_card_of_nodup hnd).symm
        _ ≤ l.toFinset.card := Finset.card_le_card fun x hx =>
            List.mem_toFinset.mpr (h1 x (List.mem_toFinset.mp hx))
        _ ≤ l.length := List.toFinset_card_le l
    have h2 : (([eu, ev, ew].filter Prod.fst).map fun e => e.2.2).length ≤ 3 := by
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    exact (hsub_len _).trans h2
  -- First rule out `rs.length = 0, 1, 2`.
  have hrs3 : rs.length = 3 := by
    by_contra hne3
    have hcase : rs.length = 0 ∨ rs.length = 1 ∨ rs.length = 2 := by omega
    rcases hcase with h0 | h1 | h2
    · -- `rs.length = 0`: all three entries are constant (`!e.1`), so `evalGateUnder` is constant!
      have hconst : ∀ e ∈ [eu, ev, ew], e.1 = false := by
        intro e he
        by_contra ht
        have he1 : e.1 = true := Bool.eq_true_of_not_eq_false ht
        have hmem : e.2.2 ∈ rs := mem_dedupNat.mpr
          (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, he1⟩, rfl⟩)
        rw [List.eq_nil_of_length_eq_zero h0] at hmem; cases hmem
      have heu : eu.1 = false := hconst eu (by simp)
      have hev : ev.1 = false := hconst ev (by simp)
      have hew : ew.1 = false := hconst ew (by simp)
      obtain ⟨t1, -, ht1⟩ := hhasF
      obtain ⟨t2, -, ht2⟩ := hhasT
      have hsame : evalGateUnder varMap g t1.1 t1.2.1 t1.2.2 =
          evalGateUnder varMap g t2.1 t2.2.1 t2.2.2 := by
        change evalTT3 g.2
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) t1.1 t1.2.1 t1.2.2 eu)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) t1.1 t1.2.1 t1.2.2 ev)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) t1.1 t1.2.1 t1.2.2 ew) =
          evalTT3 g.2
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) t2.1 t2.2.1 t2.2.2 eu)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) t2.1 t2.2.1 t2.2.2 ev)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) t2.1 t2.2.1 t2.2.2 ew)
        simp only [evalEntryAt3, heu, hev, hew, Bool.not_false, ↓reduceIte]
      rw [ht1, ht2] at hsame; cases hsame
    · -- `rs.length = 1`: `evalGateUnder` depends ONLY on `a0`!
      have hdep : ∀ a0 a1 a2 a1' a2',
          evalGateUnder varMap g a0 a1 a2 = evalGateUnder varMap g a0 a1' a2' := by
        intro a0 a1 a2 a1' a2'
        have hin : ∀ e ∈ [eu, ev, ew], e.1 = true → e.2.2 = rs.getD 0 0 := by
          intro e he he1
          have hmem : e.2.2 ∈ rs := mem_dedupNat.mpr
            (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, he1⟩, rfl⟩)
          cases hrs_eq : rs with
          | nil => simp [hrs_eq] at h1
          | cons r0 tail =>
            cases tail with
            | nil =>
              rw [hrs_eq, List.mem_singleton] at hmem; simp [hmem]
            | cons _ _ => simp [hrs_eq] at h1
        have hent : ∀ e ∈ [eu, ev, ew],
            evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 e =
            evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1' a2' e := by
          intro e he
          unfold evalEntryAt3
          cases he1 : e.1
          · simp
          · simp [hin e he he1]
        change evalTT3 g.2
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 eu)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 ev)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 ew) =
          evalTT3 g.2
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1' a2' eu)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1' a2' ev)
          (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1' a2' ew)
        rw [hent eu (by simp), hent ev (by simp), hent ew (by simp)]
      -- Since both `false` and `true` occur, `f false ≠ f true`, so `outB = false` forces `a0`.
      obtain ⟨t1, -, ht1⟩ := hhasF
      obtain ⟨t2, -, ht2⟩ := hhasT
      have hneq : evalGateUnder varMap g false false false ≠
          evalGateUnder varMap g true false false := by
        intro heq
        have h1' : evalGateUnder varMap g t1.1 false false = false :=
          (hdep t1.1 false false t1.2.1 t1.2.2).trans ht1
        have h2' : evalGateUnder varMap g t2.1 false false = true :=
          (hdep t2.1 false false t2.2.1 t2.2.2).trans ht2
        cases ht1a : t1.1 <;> cases ht2a : t2.1
        · rw [ht1a] at h1'; rw [ht2a] at h2'; rw [h1'] at h2'; cases h2'
        · rw [ht1a] at h1'; rw [ht2a] at h2'; rw [← heq, h1'] at h2'; cases h2'
        · rw [ht1a] at h1'; rw [ht2a] at h2'; rw [heq, h1'] at h2'; cases h2'
        · rw [ht1a] at h1'; rw [ht2a] at h2'; rw [h1'] at h2'; cases h2'
      obtain ⟨tf, -, htf_ev, htf_c⟩ := hnoFrc false 0 false (by omega) (by omega)
      obtain ⟨tt, -, htt_ev, htt_c⟩ := hnoFrc false 0 true (by omega) (by omega)
      have htf_a : tf.1 = true := by
        simp only [tripleCoord, beq_self_eq_true, ↓reduceIte] at htf_c
        exact Bool.eq_true_of_not_eq_false htf_c
      have htt_a : tt.1 = false := by
        simp only [tripleCoord, beq_self_eq_true, ↓reduceIte] at htt_c
        exact Bool.eq_false_of_not_eq_true htt_c
      have hf0 : evalGateUnder varMap g false false false = false :=
        (by rw [htt_a] : evalGateUnder varMap g false false false =
          evalGateUnder varMap g tt.1 false false).trans
          ((hdep tt.1 false false tt.2.1 tt.2.2).trans htt_ev)
      have hf1 : evalGateUnder varMap g true false false = false :=
        (by rw [htf_a] : evalGateUnder varMap g true false false =
          evalGateUnder varMap g tf.1 false false).trans
          ((hdep tf.1 false false tf.2.1 tf.2.2).trans htf_ev)
      exact hneq (hf0.trans hf1.symm)
    · -- `rs.length = 2`: `evalGateUnder` depends only on `(a0, a1)` and is unate in at least one
      -- of `a0` or `a1`!
      have hrs_nd : rs.Nodup := nodup_dedupNat _
      cases hrs_eq : rs with
      | nil => simp [hrs_eq] at h2
      | cons r0 tail =>
        cases tail with
        | nil => simp [hrs_eq] at h2
        | cons r1 tail2 =>
          cases tail2 with
          | cons _ _ => simp [hrs_eq] at h2
          | nil =>
            have hr01 : r0 ≠ r1 := by
              rw [hrs_eq] at hrs_nd; simpa using (List.nodup_cons.mp hrs_nd).1
            have hin : ∀ e ∈ [eu, ev, ew], e.1 = true → e.2.2 = r0 ∨ e.2.2 = r1 := by
              intro e he he1
              have hmem : e.2.2 ∈ rs := mem_dedupNat.mpr
                (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, he1⟩, rfl⟩)
              rw [hrs_eq] at hmem; simpa using hmem
            have hdep : ∀ a0 a1 a2 a2',
                evalGateUnder varMap g a0 a1 a2 = evalGateUnder varMap g a0 a1 a2' := by
              intro a0 a1 a2 a2'
              have hent : ∀ e ∈ [eu, ev, ew],
                  evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 e =
                  evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2' e := by
                intro e he; unfold evalEntryAt3
                cases he1 : e.1
                · simp
                · rcases hin e he he1 with h | h <;> simp [hrs_eq, h, beq_false_of_ne hr01.symm]
              change evalTT3 g.2
                (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 eu)
                (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 ev)
                (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 ew) =
                evalTT3 g.2
                (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2' eu)
                (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2' ev)
                (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2' ew)
              rw [hent eu (by simp), hent ev (by simp), hent ew (by simp)]
            -- Let `h a0 a1 := evalGateUnder varMap g a0 a1 false`.
            let h (a0 a1 : Bool) : Bool := evalGateUnder varMap g a0 a1 false
            have hcnt_sum : (([eu, ev, ew].filter fun e => e.1 && e.2.2 == r0).length) +
                (([eu, ev, ew].filter fun e => e.1 && e.2.2 == r1).length) ≤ 3 := by
              have haux : ∀ (l : List VarVal),
                  (l.filter fun e => e.1 && e.2.2 == r0).length +
                  (l.filter fun e => e.1 && e.2.2 == r1).length ≤ l.length := by
                intro l; induction l with
                | nil => simp
                | cons e l ihl =>
                  simp only [List.filter_cons, List.length_cons]
                  by_cases h0e : (e.1 && e.2.2 == r0) = true
                  · have h1e : (e.1 && e.2.2 == r1) = false := by
                      simp only [Bool.and_eq_true, beq_iff_eq] at h0e
                      simp [h0e.2, beq_false_of_ne hr01]
                    simp [h0e, h1e]; omega
                  · simp only [Bool.eq_false_iff.mpr h0e, Bool.false_eq_true, ↓reduceIte]
                    by_cases h1e : (e.1 && e.2.2 == r1) = true <;> simp [h1e] <;> omega
              exact haux [eu, ev, ew]
            have hxor2 : h false false = h true true ∧ h false true = h true false ∧
                h false false ≠ h false true := by
              have hf_ex : ∀ outB pos valB, pos < 2 →
                  ∃ a0 a1 : Bool, h a0 a1 = outB ∧ (if pos = 0 then a0 else a1) ≠ valB := by
                intro outB pos valB hpos
                obtain ⟨t, -, htev, htc⟩ := hnoFrc outB pos valB (by omega) (by omega)
                refine ⟨t.1, t.2.1, (hdep t.1 t.2.1 false t.2.2).trans htev, ?_⟩
                interval_cases pos <;> simpa [tripleCoord] using htc
              have hfin : ∀ (f : Bool → Bool → Bool),
                  (∀ outB pos valB, pos < 2 →
                    ∃ a0 a1 : Bool, f a0 a1 = outB ∧ (if pos = 0 then a0 else a1) ≠ valB) →
                  f false false = f true true ∧ f false true = f true false ∧
                    f false false ≠ f false true := by
                intro f hf
                have h00_0 := hf false 0 false (by omega)
                have h00_1 := hf false 0 true (by omega)
                have h10_0 := hf true 0 false (by omega)
                have h10_1 := hf true 0 true (by omega)
                have h01_0 := hf false 1 false (by omega)
                have h01_1 := hf false 1 true (by omega)
                cases hf00 : f false false <;> cases hf01 : f false true <;>
                  cases hf10 : f true false <;> cases hf11 : f true true
                all_goals
                  first
                  | exact ⟨rfl, rfl, by decide⟩
                  | (exfalso; first
                      | (obtain ⟨a0, a1, ha, hb⟩ := h00_0; cases a0 <;> cases a1 <;>
                          simp only [hf00, hf01, hf10, hf11, ↓reduceIte] at ha hb <;>
                          first | exact Bool.noConfusion ha | exact hb rfl)
                      | (obtain ⟨a0, a1, ha, hb⟩ := h00_1; cases a0 <;> cases a1 <;>
                          simp only [hf00, hf01, hf10, hf11, ↓reduceIte] at ha hb <;>
                          first | exact Bool.noConfusion ha | exact hb rfl)
                      | (obtain ⟨a0, a1, ha, hb⟩ := h10_0; cases a0 <;> cases a1 <;>
                          simp only [hf00, hf01, hf10, hf11, ↓reduceIte] at ha hb <;>
                          first | exact Bool.noConfusion ha | exact hb rfl)
                      | (obtain ⟨a0, a1, ha, hb⟩ := h10_1; cases a0 <;> cases a1 <;>
                          simp only [hf00, hf01, hf10, hf11, ↓reduceIte] at ha hb <;>
                          first | exact Bool.noConfusion ha | exact hb rfl)
                      | (obtain ⟨a0, a1, ha, hb⟩ := h01_0; cases a0 <;> cases a1 <;>
                          simp only [hf00, hf01, hf10, hf11] at ha hb <;>
                          first | exact Bool.noConfusion ha | exact hb rfl)
                      | (obtain ⟨a0, a1, ha, hb⟩ := h01_1; cases a0 <;> cases a1 <;>
                          simp only [hf00, hf01, hf10, hf11] at ha hb <;>
                          first | exact Bool.noConfusion ha | exact hb rfl))
              exact hfin h hf_ex
            have hmono_var : ∀ (isR0 : Bool),
                ([eu, ev, ew].filter fun e => e.1 && e.2.2 == (if isR0 then r0 else r1)).length ≤
                  1 → False := by
              intro isR0 hle1
              set rStar := if isR0 then r0 else r1
              let occs := [eu, ev, ew].filter fun e => e.1 && e.2.2 == rStar
              have hpol_const : ∃ p : Bool, ∀ e ∈ [eu, ev, ew],
                  e.1 = true → e.2.2 = rStar → e.2.1 = p := by
                cases hoc : occs with
                | nil =>
                  refine ⟨true, fun e he he1 her => ?_⟩
                  have : e ∈ occs := List.mem_filter.mpr ⟨he, by simp [he1, her]⟩
                  rw [hoc] at this; cases this
                | cons e0 tail =>
                  cases tail with
                  | nil =>
                    refine ⟨e0.2.1, fun e he he1 her => ?_⟩
                    have : e ∈ occs := List.mem_filter.mpr ⟨he, by simp [he1, her]⟩
                    rw [hoc, List.mem_singleton] at this; rw [this]
                  | cons _ _ => change occs.length ≤ 1 at hle1; rw [hoc] at hle1; simp at hle1
              obtain ⟨p, hp⟩ := hpol_const
              have hle_ent : ∀ e ∈ [eu, ev, ew], ∀ (other : Bool),
                  evalEntryAt3 r0 r1 (rs.getD 2 0)
                    (if isR0 then !p else other) (if isR0 then other else !p) false e ≤
                  evalEntryAt3 r0 r1 (rs.getD 2 0)
                    (if isR0 then p else other) (if isR0 then other else p) false e := by
                intro e he other
                unfold evalEntryAt3
                cases he1 : e.1
                · simp
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rcases hin e he he1 with hr | hr
                  · cases isR0
                    · simp [hr]
                    · have hep := hp e he he1 hr
                      simp [hr, hep]
                  · cases isR0
                    · have hep := hp e he he1 hr
                      simp [hr, beq_false_of_ne hr01.symm, hep]
                    · simp [hr, beq_false_of_ne hr01.symm]
              have hstep : ∀ other : Bool,
                  h (if isR0 then !p else other) (if isR0 then other else !p) ≤
                  h (if isR0 then p else other) (if isR0 then other else p) := by
                intro other
                dsimp only [h, evalGateUnder]
                have hr0' : rs.getD 0 0 = r0 := by simp [hrs_eq]
                have hr1' : rs.getD 1 0 = r1 := by simp [hrs_eq]
                rw [hr0', hr1']
                exact hmono _ _ _ _ _ _
                  (hle_ent eu (by simp) other) (hle_ent ev (by simp) other)
                  (hle_ent ew (by simp) other)
              have h1 := hstep false
              have h2 := hstep true
              rcases hxor2 with ⟨hx1, hx2, hx3⟩
              cases isR0 <;> cases p <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Bool.not_true] at h1 h2 <;>
                (revert h1 h2 hx1 hx2 hx3
                 generalize h false false = b00
                 generalize h false true = b01
                 generalize h true false = b10
                 generalize h true true = b11
                 cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> decide)
            by_cases h0le : ([eu, ev, ew].filter fun e => e.1 && e.2.2 == r0).length ≤ 1
            · exact hmono_var true h0le
            · have h1le : ([eu, ev, ew].filter fun e => e.1 && e.2.2 == r1).length ≤ 1 := by omega
              exact hmono_var false h1le
  -- Now `rs.length = 3`, so `eu, ev, ew` are ALL alive and have pairwise distinct roots!
  have hall_alive : eu.1 = true ∧ ev.1 = true ∧ ew.1 = true := by
    have hfl_le : ([eu, ev, ew].filter Prod.fst).length ≤ 3 :=
    (List.length_filter_le _ _).trans (by simp)
    have hsub_len : ∀ l : List ℕ, (dedupNat l).length ≤ l.length := fun l =>
    (List.toFinset_card_of_nodup (nodup_dedupNat l)).symm.le.trans
        ((Finset.card_le_card fun x hx =>
          List.mem_toFinset.mpr (mem_dedupNat.mp (List.mem_toFinset.mp hx))).trans
          (List.toFinset_card_le l))
    have hfl3 : ([eu, ev, ew].filter Prod.fst).length = 3 := by
      have := hsub_len (([eu, ev, ew].filter Prod.fst).map fun e => e.2.2)
      rw [List.length_map] at this; change rs.length ≤ _ at this; omega
    have hall := List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist hfl3)
    exact ⟨hall eu (by simp), hall ev (by simp), hall ew (by simp)⟩
  obtain ⟨heu1, hev1, hew1⟩ := hall_alive
  have hrs_eq : rs = dedupNat [eu.2.2, ev.2.2, ew.2.2] := by
    change dedupNat (([eu, ev, ew].filter Prod.fst).map fun e => e.2.2) = _
    simp [heu1, hev1, hew1]
  have hcard_rs : rs.toFinset.card = 3 := by
    have hnd_rs : rs.Nodup := nodup_dedupNat _
    rw [List.toFinset_card_of_nodup hnd_rs, hrs3]
  have hne_uv : eu.2.2 ≠ ev.2.2 := by
    intro h
    have hsub : rs.toFinset ⊆ {eu.2.2, ew.2.2} := fun x hx => by
      have hm := mem_dedupNat.mp (hrs_eq ▸ List.mem_toFinset.mp hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inl h.symm; exact Or.inr rfl]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  have hne_uw : eu.2.2 ≠ ew.2.2 := by
    intro h
    have hsub : rs.toFinset ⊆ {eu.2.2, ev.2.2} := fun x hx => by
      have hm := mem_dedupNat.mp (hrs_eq ▸ List.mem_toFinset.mp hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl h.symm]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  have hne_vw : ev.2.2 ≠ ew.2.2 := by
    intro h
    have hsub : rs.toFinset ⊆ {eu.2.2, ev.2.2} := fun x hx => by
      have hm := mem_dedupNat.mp (hrs_eq ▸ List.mem_toFinset.mp hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr h.symm]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  have hrs_list : rs = [eu.2.2, ev.2.2, ew.2.2] := by
    rw [hrs_eq, dedupNat_of_nodup (by simp [hne_uv, hne_uw, hne_vw])]
  -- Evaluate `evalGateUnder` directly in terms of `evalTT3 g.2`!
  have hev_eq : ∀ a0 a1 a2 : Bool,
      evalGateUnder varMap g a0 a1 a2 =
        evalTT3 g.2 (a0 == eu.2.1) (a1 == ev.2.1) (a2 == ew.2.1) := by
    intro a0 a1 a2
    change evalTT3 g.2
      (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 eu)
      (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 ev)
      (evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0) a0 a1 a2 ew) = _
    rw [hrs_list]
    simp [evalEntryAt3, heu1, hev1, hew1, beq_false_of_ne hne_uv.symm,
      beq_false_of_ne hne_uw.symm, beq_false_of_ne hne_vw.symm]
  refine ⟨heu1, hev1, hew1, hne_uv, hne_uw, hne_vw, ?_⟩
  -- Every monotone `3`-var truth table with no forcing and not constant MUST equal `maj3TT`!
  have hno_frc_tt : ∀ (outB : Bool) (pos : ℕ) (valB : Bool), pos < 3 →
      ∃ a0 a1 a2 : Bool, evalTT3 g.2 a0 a1 a2 = outB ∧
        tripleCoord (a0, (a1, a2)) pos ≠ valB := by
    intro outB pos valB hpos
    set want : Bool := if pos == 0 then (valB == eu.2.1) else
      if pos == 1 then (valB == ev.2.1) else (valB == ew.2.1)
    obtain ⟨t, -, htev, htc⟩ := hnoFrc outB pos want (by omega) hpos
    rw [hev_eq] at htev
    refine ⟨t.1 == eu.2.1, t.2.1 == ev.2.1, t.2.2 == ew.2.1, htev, ?_⟩
    rcases (by omega : pos = 0 ∨ pos = 1 ∨ pos = 2) with rfl | rfl | rfl
    · simp only [tripleCoord, want, beq_self_eq_true, ↓reduceIte] at htc ⊢
      revert htc; cases t.1 <;> cases eu.2.1 <;> cases valB <;> decide
    · simp only [tripleCoord, want, show (1 == 0) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte] at htc ⊢
      revert htc; cases t.2.1 <;> cases ev.2.1 <;> cases valB <;> decide
    · simp only [tripleCoord, want, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at htc ⊢
      revert htc; cases t.2.2 <;> cases ew.2.1 <;> cases valB <;> decide
  -- Check each of the 8 entries of `g.2` against `maj3TT` using `hmono` and `hno_frc_tt`!
  have h000 : evalTT3 g.2 false false false = false := by
    by_contra h
    have ht : evalTT3 g.2 false false false = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨a0, a1, a2, hf, -⟩ := hno_frc_tt false 0 false (by omega)
    have hle := hmono false false false a0 a1 a2
      (Bool.false_le _) (Bool.false_le _) (Bool.false_le _)
    rw [ht, hf] at hle; exact absurd hle (by decide)
  have h111 : evalTT3 g.2 true true true = true := by
    by_contra h
    have hf : evalTT3 g.2 true true true = false := Bool.eq_false_of_not_eq_true h
    obtain ⟨a0, a1, a2, ht, -⟩ := hno_frc_tt true 0 false (by omega)
    have hle := hmono a0 a1 a2 true true true (Bool.le_true _) (Bool.le_true _) (Bool.le_true _)
    rw [ht, hf] at hle; exact absurd hle (by decide)
  have h001 : evalTT3 g.2 false false true = false := by
    by_contra h
    have ht : evalTT3 g.2 false false true = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨a0, a1, a2, hf, ha2⟩ := hno_frc_tt false 2 false (by omega)
    have ha2' : a2 = true := Bool.eq_true_of_not_eq_false (by simpa [tripleCoord] using ha2)
    have hle := hmono false false true a0 a1 a2 (Bool.false_le _) (Bool.false_le _) (by simp [ha2'])
    rw [ht, hf] at hle; exact absurd hle (by decide)
  have h010 : evalTT3 g.2 false true false = false := by
    by_contra h
    have ht : evalTT3 g.2 false true false = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨a0, a1, a2, hf, ha1⟩ := hno_frc_tt false 1 false (by omega)
    have ha1' : a1 = true := Bool.eq_true_of_not_eq_false (by simpa [tripleCoord] using ha1)
    have hle := hmono false true false a0 a1 a2 (Bool.false_le _) (by simp [ha1']) (Bool.false_le _)
    rw [ht, hf] at hle; exact absurd hle (by decide)
  have h100 : evalTT3 g.2 true false false = false := by
    by_contra h
    have ht : evalTT3 g.2 true false false = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨a0, a1, a2, hf, ha0⟩ := hno_frc_tt false 0 false (by omega)
    have ha0' : a0 = true := Bool.eq_true_of_not_eq_false (by simpa [tripleCoord] using ha0)
    have hle := hmono true false false a0 a1 a2 (by simp [ha0']) (Bool.false_le _) (Bool.false_le _)
    rw [ht, hf] at hle; exact absurd hle (by decide)
  have h011 : evalTT3 g.2 false true true = true := by
    by_contra h
    have hf : evalTT3 g.2 false true true = false := Bool.eq_false_of_not_eq_true h
    obtain ⟨a0, a1, a2, ht, ha0⟩ := hno_frc_tt true 0 true (by omega)
    have ha0' : a0 = false := Bool.eq_false_of_not_eq_true (by simpa [tripleCoord] using ha0)
    have hle := hmono a0 a1 a2 false true true (by simp [ha0']) (Bool.le_true _) (Bool.le_true _)
    rw [ht, hf] at hle; exact absurd hle (by decide)
  have h101 : evalTT3 g.2 true false true = true := by
    by_contra h
    have hf : evalTT3 g.2 true false true = false := Bool.eq_false_of_not_eq_true h
    obtain ⟨a0, a1, a2, ht, ha1⟩ := hno_frc_tt true 1 true (by omega)
    have ha1' : a1 = false := Bool.eq_false_of_not_eq_true (by simpa [tripleCoord] using ha1)
    have hle := hmono a0 a1 a2 true false true (Bool.le_true _) (by simp [ha1']) (Bool.le_true _)
    rw [ht, hf] at hle; exact absurd hle (by decide)
  have h110 : evalTT3 g.2 true true false = true := by
    by_contra h
    have hf : evalTT3 g.2 true true false = false := Bool.eq_false_of_not_eq_true h
    obtain ⟨a0, a1, a2, ht, ha2⟩ := hno_frc_tt true 2 true (by omega)
    have ha2' : a2 = false := Bool.eq_false_of_not_eq_true (by simpa [tripleCoord] using ha2)
    have hle := hmono a0 a1 a2 true true false (Bool.le_true _) (Bool.le_true _) (by simp [ha2'])
    rw [ht, hf] at hle; exact absurd hle (by decide)
  rcases g with ⟨_, ⟨⟨⟨f000, f001⟩, ⟨f010, f011⟩⟩, ⟨⟨f100, f101⟩, ⟨f110, f111⟩⟩⟩⟩
  simp only [evalTT3] at h000 h001 h010 h011 h100 h101 h110 h111
  subst h000 h001 h010 h011 h100 h101 h110 h111
  rfl

/-! ### 4. Bipartite Signed-Cycle Construction and Full Linear-Stretch Algorithm -/

/-- Build the bipartite `{1, 3}`-weighted incidence graph `G` from `varMap` and `active` gates
(variable roots `r < n` have color `false`; gate vertices `n + g.1.1` have color `true`). -/
@[expose]
def buildMaj3WGraph (n m : ℕ) (varMap : List VarVal) (active : List Gate3) : WGraph :=
  let roots := activeRoots varMap
  let gVerts := active.map fun g => n + g.1.1
  let verts := roots ++ gVerts
  let color := List.replicate n false ++ List.replicate m true
  let edges := active.flatMap fun g =>
    let eu := varMap.getD g.1.2.1 (false, (false, 0))
    let ev := varMap.getD g.1.2.2.1 (false, (false, 0))
    let ew := varMap.getD g.1.2.2.2 (false, (false, 0))
    let gv := n + g.1.1
    [(eu.2.2, (gv, eu.2.1)), (ev.2.2, (gv, ev.2.1)), (ew.2.2, (gv, ew.2.1))]
  (verts, color, edges)

/-- Vertex list of `buildMaj3WGraph`. -/
theorem buildMaj3WGraph_fst (n m : ℕ) (varMap : List VarVal) (active : List Gate3) :
    (buildMaj3WGraph n m varMap active).1 = activeRoots varMap ++ active.map fun g => n + g.1.1 :=
  rfl

/-- Bipartite color array of `buildMaj3WGraph`. -/
theorem buildMaj3WGraph_color (n m : ℕ) (varMap : List VarVal) (active : List Gate3) :
    (buildMaj3WGraph n m varMap active).2.1 = List.replicate n false ++ List.replicate m true :=
  rfl

/-- Edge list of `buildMaj3WGraph`. -/
theorem buildMaj3WGraph_edges (n m : ℕ) (varMap : List VarVal) (active : List Gate3) :
    (buildMaj3WGraph n m varMap active).2.2 =
      active.flatMap fun g =>
        let eu := varMap.getD g.1.2.1 (false, (false, 0))
        let ev := varMap.getD g.1.2.2.1 (false, (false, 0))
        let ew := varMap.getD g.1.2.2.2 (false, (false, 0))
        let gv := n + g.1.1
        [(eu.2.2, (gv, eu.2.1)), (ev.2.2, (gv, ev.2.1)), (ew.2.2, (gv, ew.2.1))] := rfl

/-- Given an alternating cycle `[x_0, g_0, x_1, g_1, …, x_{L-1}, g_{L-1}]` (starting at a variable
root `x_0 < n`) and edge weights in `G`, extract the `L` step records
`((j_k, b_k), ((x_k, c_k), (u_k, d_k)))` for `k = 0, …, L - 1`. -/
@[expose]
def cycleStepRecords (n : ℕ) (varMap : List VarVal) (active : List Gate3) (cyc : List ℕ) :
    List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) :=
  let cyc' := if cyc.headD 0 < n then cyc else rotateLeft cyc 1
  let L := cyc'.length / 2
  -- Fold over `k = 0, …, L - 1` carrying `(c_k, acc)`.
  ((List.range L).foldl
    (fun (st : Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) (k : ℕ) =>
      let ck := st.1
      let xk := cyc'.getD (2 * k) 0
      let gk := cyc'.getD (2 * k + 1) 0
      let xNext := cyc'.getD ((2 * k + 2) % cyc'.length) 0
      let jk := gk - n
      let g := (active.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT)
      let eu := varMap.getD g.1.2.1 (false, (false, 0))
      let ev := varMap.getD g.1.2.2.1 (false, (false, 0))
      let ew := varMap.getD g.1.2.2.2 (false, (false, 0))
      let lits := [eu, ev, ew]
      let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
      let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
      let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD (false, (false, 0))
      let bk := !(sk == ck)
      let cNext := !(ck == (sk == tk))
      let uk := third.2.2
      let dk := (bk == third.2.1)
      (cNext, st.2 ++ [((jk, bk), ((xk, ck), (uk, dk)))]))
    (true, [])).2

/-- State `((varMap, active), (outAssign, done))` of the linear-stretch `Mon-NC⁰₃-Avoid` solver. -/
abbrev LSState := (List VarVal × List Gate3) × (List (ℕ × Bool) × Bool)

/-- Apply the forced variable identifications `x_k = (x_0 == c_k)` (`k ≥ 1`) and constants
`u_k = d_k` (`k ≥ 0`) from `cycleStepRecords`, setting `done := true` on any contradiction. -/
@[expose]
def applyCycleForcing (varMap : List VarVal)
    (recs : List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) : List VarVal × Bool :=
  let x0 := (recs.head?.elim 0 fun r => r.2.1.1)
  let vm1 := (recs.drop 1).foldl (fun vm r => setRootEquiv vm r.2.1.1 r.2.1.2 x0) varMap
  recs.foldl
    (fun (st : List VarVal × Bool) r =>
      if st.2 then st
      else
        let e := st.1.getD r.2.2.1 (false, (false, 0))
        if !e.1 then
          if e.2.1 == r.2.2.2 then st else (st.1, true)
        else
          (setRootConst st.1 e.2.2 (r.2.2.2 == e.2.1), false))
    (vm1, false)

/-- Fold formula for `applyCycleForcing`. -/
theorem applyCycleForcing_eq_foldl (varMap : List VarVal)
    (recs : List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) :
    applyCycleForcing varMap recs =
      let x0 := (recs.head?.elim 0 fun r => r.2.1.1)
      let vm1 := (recs.drop 1).foldl (fun vm r => setRootEquiv vm r.2.1.1 r.2.1.2 x0) varMap
      recs.foldl
        (fun (st : List VarVal × Bool) r =>
          if st.2 then st
          else
            let e := st.1.getD r.2.2.1 (false, (false, 0))
            if !e.1 then (if e.2.1 == r.2.2.2 then st else (st.1, true))
            else (setRootConst st.1 e.2.2 (r.2.2.2 == e.2.1), false))
        (vm1, false) := rfl

/-- One round of the linear-stretch `Mon-NC⁰₃-Avoid` solver:
1. Constant/unreachable gate → immediate avoiding assignment (`done := true`).
2. Single-variable forcing gate → fix 1 active root, drop 1 gate (`n' < m'` preserved).
3. All active gates are signed `Maj_3` on 3 distinct roots → call `findZeroMod4Cycle`, force the
   cycle variables and third-variables, eliminating `L ≥ 2` gates and `≥ L` active roots (or
   hitting an immediate contradiction). -/
@[expose]
def lsStep (n m : ℕ) (st : LSState) : LSState :=
  if st.2.2 then st
  else
    let vm := st.1.1
    let active := st.1.2
    let outAssign := st.2.1
    match active.find? fun g => (gate3Unreachable vm g).isSome with
    | some g =>
      let b := (gate3Unreachable vm g).getD false
      let active' := active.filter fun h => h.1.1 != g.1.1
      ((vm, active'), ((g.1.1, b) :: outAssign, true))
    | none =>
      match active.find? fun g => (gate3Forcing vm g).isSome with
      | some g =>
        let f := (gate3Forcing vm g).getD (false, (0, false))
        let vm' := setRootConst vm f.2.1 f.2.2
        let active' := active.filter fun h => h.1.1 != g.1.1
        ((vm', active'), ((g.1.1, f.1) :: outAssign, false))
      | none =>
        let G := buildMaj3WGraph n m vm active
        match findZeroMod4Cycle G with
        | none => st
        | some cyc =>
          if cyc.length ≤ active.length * 2 && cyc.all (fun v => decide (v < n + m)) then
            let recs := cycleStepRecords n vm active cyc
            let (vm', conflict) := applyCycleForcing vm recs
            let usedIds := recs.map fun r => r.1.1
            let active' := active.filter fun h => !usedIds.contains h.1.1
            let newAssign := (recs.map Prod.fst) ++ outAssign
            ((vm', active'), (newAssign, conflict))
          else ((vm, active), (outAssign, true))

/-- Done branch (`st.2.2 = true`) of `lsStep`. -/
theorem lsStep_of_done {n m : ℕ} {st : LSState} (h : st.2.2 = true) :
    lsStep n m st = st := by simp [lsStep, h]

/-- Active branch (`st.2.2 = false`) of `lsStep`. -/
theorem lsStep_of_not_done {n m : ℕ} {st : LSState} (h : st.2.2 = false) :
    lsStep n m st =
      match st.1.2.find? fun g => (gate3Unreachable st.1.1 g).isSome with
      | some g =>
        ((st.1.1, st.1.2.filter fun h => h.1.1 != g.1.1),
          ((g.1.1, (gate3Unreachable st.1.1 g).getD false) :: st.2.1, true))
      | none =>
        match st.1.2.find? fun g => (gate3Forcing st.1.1 g).isSome with
        | some g =>
          let f := (gate3Forcing st.1.1 g).getD (false, (0, false))
          ((setRootConst st.1.1 f.2.1 f.2.2, st.1.2.filter fun h => h.1.1 != g.1.1),
            ((g.1.1, f.1) :: st.2.1, false))
        | none =>
          match findZeroMod4Cycle (buildMaj3WGraph n m st.1.1 st.1.2) with
          | none => st
          | some cyc =>
            if cyc.length ≤ st.1.2.length * 2 && cyc.all (fun v => decide (v < n + m)) then
              let recs := cycleStepRecords n st.1.1 st.1.2 cyc
              let res := applyCycleForcing st.1.1 recs
              let usedIds := recs.map fun r => r.1.1
              ((res.1, st.1.2.filter fun h => !usedIds.contains h.1.1),
                ((recs.map Prod.fst) ++ st.2.1, res.2))
            else ((st.1.1, st.1.2), (st.2.1, true)) := by
  simp [lsStep, h]

/-- Full deterministic linear-stretch range-avoidance solver for `Mon-NC⁰₃` (`m > n`). -/
@[expose]
def solveMonNC03Avoid (c : MultiMonotoneCircuit) : List Bool :=
  if c.1 == 0 then
    bruteForceAvoid 1 Monotone.interpretation c
  else
    let initVM := (List.range c.1).map fun i => (true, (true, i))
    let init : LSState := ((initVM, extractAllGate3 c), ([], false))
    let st := (lsStep c.1 c.2.1)^[c.2.1] init
    boolListOfAssign c.2.1 st.2.1

/-- Branch formula for `solveMonNC03Avoid`. -/
theorem solveMonNC03Avoid_eq_ite (c : MultiMonotoneCircuit) :
    solveMonNC03Avoid c =
      if c.1 == 0 then bruteForceAvoid 1 Monotone.interpretation c
      else
        let initVM := (List.range c.1).map fun i => (true, (true, i))
        let init : LSState := ((initVM, extractAllGate3 c), ([], false))
        boolListOfAssign c.2.1 ((lsStep c.1 c.2.1)^[c.2.1] init).2.1 := rfl

/-! ### 5. `Claim \ref{claim:2-inter}` (Exact Paper Statement) -/

/-- A partial variable map on `Fin n` has at most one alive variable when all alive entries
share a single representative root `x₀`. -/
@[expose]
def AtMostOneAlive (_n : ℕ) (varMap : List VarVal) : Prop :=
  (activeRoots varMap).length ≤ 1

/-- **Claim (`claim:2-inter`)**: Given any well-formed partial assignment `varMap` on `Fin n`
having at most one alive variable (`AtMostOneAlive n varMap`), and any `Maj_3` gate on three
distinct inputs `{z₁, z₂, y}` (`z₁, z₂, y < n`) where `y` is a fresh unfixed variable not
identified with `z₁, z₂` (i.e. `varMap[y]` is its own root distinct from the roots of `z₁, z₂`
when they are alive, or equivalently `varMap` restricted to `I(𝒪)` has at most one alive root
and `y ∉ I(𝒪)`), there exist a target output bit `b_g : Bool` and an extension `varMap'` of
`varMap` (assigning `y` and possibly fixing the single alive variable) such that either:
1. `Maj_3(z₁, z₂, y) = b_g` is already unsatisfiable under `varMap`, OR
2. every input `x` consistent with `varMap` and `Maj_3(x z₁, x z₂, x y) = b_g` satisfies `varMap'`,
   `varMap'` is valid, and `varMap'` still has at most one alive variable! -/
theorem claim_2_inter {n : ℕ} {varMap : List VarVal} (hv : ValidVarMap n varMap)
    {z₁ z₂ y : Fin n} (_hz12 : z₁ ≠ z₂) (_hzy1 : y ≠ z₁) (_hzy2 : y ≠ z₂)
    (hy_fresh : varMap.getD y.val (false, (false, 0)) = (true, (true, y.val)))
    (h1_alive : ∀ r ∈ activeRoots varMap, r ≠ y.val →
      ∀ r' ∈ activeRoots varMap, r' ≠ y.val → r = r')
    (hz1_ne_y : (varMap.getD z₁.val (false, (false, 0))).1 = true →
      (varMap.getD z₁.val (false, (false, 0))).2.2 ≠ y.val)
    (hz2_ne_y : (varMap.getD z₂.val (false, (false, 0))).1 = true →
      (varMap.getD z₂.val (false, (false, 0))).2.2 ≠ y.val) :
    ∃ (bg : Bool) (varMap' : List VarVal),
      ValidVarMap n varMap' ∧
      ((∀ x : Fin n → Bool, VarMapSatisfied varMap x →
          evalTT3 maj3TT (x z₁) (x z₂) (x y) ≠ bg) ∨
       (AtMostOneAlive n varMap' ∧
        ∀ x : Fin n → Bool, VarMapSatisfied varMap x →
          evalTT3 maj3TT (x z₁) (x z₂) (x y) = bg → VarMapSatisfied varMap' x)) := by
  have hy_ar : y.val ∈ activeRoots varMap := (mem_activeRoots_iff hv).mpr ⟨y.isLt, hy_fresh⟩
  have hnd_ar : (activeRoots varMap).Nodup := List.nodup_range.filter _
  have hcard_le2 : (activeRoots varMap).length ≤ 2 := by
    by_cases hex : ∃ r₀ ∈ activeRoots varMap, r₀ ≠ y.val
    · obtain ⟨r₀, hr₀, hr₀_ne⟩ := hex
      have hsub : (activeRoots varMap).toFinset ⊆ {y.val, r₀} := by
        intro r hr
        have hrm := List.mem_toFinset.mp hr
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hry : r = y.val
        · exact Or.inl hry
        · exact Or.inr (h1_alive r hrm hry r₀ hr₀ hr₀_ne)
      rw [← List.toFinset_card_of_nodup hnd_ar]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · push Not at hex
      have hsub : (activeRoots varMap).toFinset ⊆ {y.val} := fun r hr =>
        Finset.mem_singleton.mpr (hex r (List.mem_toFinset.mp hr))
      rw [← List.toFinset_card_of_nodup hnd_ar]
      exact (Finset.card_le_card hsub).trans (by simp)
  set e1 := varMap.getD z₁.val (false, (false, 0))
  set e2 := varMap.getD z₂.val (false, (false, 0))
  cases he1 : e1.1 with
  | false =>
    cases he2 : e2.1 with
    | false =>
      by_cases hbb : e1.2.1 = e2.2.1
      · refine ⟨!e1.2.1, varMap, hv, Or.inl fun x hs => ?_⟩
        have hx1 : x z₁ = e1.2.1 := by
          have h := hs z₁; change x z₁ = evalVarVal x e1 at h
          simp only [evalVarVal, he1, Bool.false_eq_true, ↓reduceIte] at h; exact h
        have hx2 : x z₂ = e1.2.1 := by
          have h := hs z₂; change x z₂ = evalVarVal x e2 at h
          simp only [evalVarVal, he2, Bool.false_eq_true, ↓reduceIte] at h; rw [h, hbb]
        rw [hx1, hx2]; cases e1.2.1 <;> cases x y <;> decide
      · obtain ⟨hv', hlen'⟩ := validVarMap_setRootConst hv hy_ar e1.2.1
        refine ⟨e1.2.1, setRootConst varMap y.val e1.2.1, hv',
          Or.inr ⟨by unfold AtMostOneAlive; omega, fun x hs hmaj => ?_⟩⟩
        have hx1 : x z₁ = e1.2.1 := by
          have h := hs z₁; change x z₁ = evalVarVal x e1 at h
          simp only [evalVarVal, he1, Bool.false_eq_true, ↓reduceIte] at h; exact h
        have hx2 : x z₂ = e2.2.1 := by
          have h := hs z₂; change x z₂ = evalVarVal x e2 at h
          simp only [evalVarVal, he2, Bool.false_eq_true, ↓reduceIte] at h; exact h
        have hxy : x y = e1.2.1 := by
          rw [hx1, hx2] at hmaj
          revert hmaj hbb
          generalize e1.2.1 = b1; generalize e2.2.1 = b2; generalize x y = by_
          cases b1 <;> cases b2 <;> cases by_ <;> decide
        exact varMapSatisfied_setRootConst hv hs y.isLt hxy
    | true =>
      obtain ⟨hr2_lt, hr2_rt⟩ := hv.2 z₂.val z₂.isLt he2
      have hr2_ar : e2.2.2 ∈ activeRoots varMap := (mem_activeRoots_iff hv).mpr ⟨hr2_lt, hr2_rt⟩
      have hr2_ne_y : e2.2.2 ≠ y.val := hz2_ne_y he2
      obtain ⟨hv1, hlen1⟩ := validVarMap_setRootConst hv hy_ar (!e1.2.1)
      have hr2_ar1 : e2.2.2 ∈ activeRoots (setRootConst varMap y.val (!e1.2.1)) := by
        rw [mem_activeRoots_iff hv1]
        refine ⟨hr2_lt, ?_⟩
        rw [getD_setRootConst hv y.val (!e1.2.1) hr2_lt]
        change (if (varMap.getD e2.2.2 _).1 && (varMap.getD e2.2.2 _).2.2 == y.val
          then _ else _) = _
        rw [show varMap.getD e2.2.2 (false, (false, 0)) = (true, (true, e2.2.2)) from hr2_rt]
        simp [beq_false_of_ne hr2_ne_y]
      obtain ⟨hv2, hlen2⟩ := validVarMap_setRootConst hv1 hr2_ar1 (!e1.2.1 == e2.2.1)
      refine ⟨!e1.2.1,
        setRootConst (setRootConst varMap y.val (!e1.2.1)) e2.2.2 (!e1.2.1 == e2.2.1),
        hv2, Or.inr ⟨by unfold AtMostOneAlive; omega, fun x hs hmaj => ?_⟩⟩
      have hx1 : x z₁ = e1.2.1 := by
        have h := hs z₁; change x z₁ = evalVarVal x e1 at h
        simp only [evalVarVal, he1, Bool.false_eq_true, ↓reduceIte] at h; exact h
      have hx2 : x z₂ = (x ⟨e2.2.2, hr2_lt⟩ == e2.2.1) := by
        have h := hs z₂; change x z₂ = evalVarVal x e2 at h
        have hlt2 : e2.2.2 < n := hr2_lt
        simp only [evalVarVal, he2, hlt2, ↓reduceIte, ↓reduceDIte] at h; exact h
      have hboth : x y = !e1.2.1 ∧ x ⟨e2.2.2, hr2_lt⟩ = (!e1.2.1 == e2.2.1) := by
        rw [hx1, hx2] at hmaj
        revert hmaj
        generalize e1.2.1 = b1; generalize e2.2.1 = b2
        generalize x y = by_; generalize x ⟨e2.2.2, hr2_lt⟩ = br
        cases b1 <;> cases b2 <;> cases by_ <;> cases br <;> decide
      have hs1 := varMapSatisfied_setRootConst hv hs y.isLt hboth.1
      exact varMapSatisfied_setRootConst hv1 hs1 hr2_lt hboth.2
  | true =>
    cases he2 : e2.1 with
    | false =>
      obtain ⟨hr1_lt, hr1_rt⟩ := hv.2 z₁.val z₁.isLt he1
      have hr1_ar : e1.2.2 ∈ activeRoots varMap := (mem_activeRoots_iff hv).mpr ⟨hr1_lt, hr1_rt⟩
      have hr1_ne_y : e1.2.2 ≠ y.val := hz1_ne_y he1
      obtain ⟨hv1, hlen1⟩ := validVarMap_setRootConst hv hy_ar (!e2.2.1)
      have hr1_ar1 : e1.2.2 ∈ activeRoots (setRootConst varMap y.val (!e2.2.1)) := by
        rw [mem_activeRoots_iff hv1]
        refine ⟨hr1_lt, ?_⟩
        rw [getD_setRootConst hv y.val (!e2.2.1) hr1_lt]
        change (if (varMap.getD e1.2.2 _).1 && (varMap.getD e1.2.2 _).2.2 == y.val
          then _ else _) = _
        rw [show varMap.getD e1.2.2 (false, (false, 0)) = (true, (true, e1.2.2)) from hr1_rt]
        simp [beq_false_of_ne hr1_ne_y]
      obtain ⟨hv2, hlen2⟩ := validVarMap_setRootConst hv1 hr1_ar1 (!e2.2.1 == e1.2.1)
      refine ⟨!e2.2.1,
        setRootConst (setRootConst varMap y.val (!e2.2.1)) e1.2.2 (!e2.2.1 == e1.2.1),
        hv2, Or.inr ⟨by unfold AtMostOneAlive; omega, fun x hs hmaj => ?_⟩⟩
      have hx2 : x z₂ = e2.2.1 := by
        have h := hs z₂; change x z₂ = evalVarVal x e2 at h
        simp only [evalVarVal, he2, Bool.false_eq_true, ↓reduceIte] at h; exact h
      have hx1 : x z₁ = (x ⟨e1.2.2, hr1_lt⟩ == e1.2.1) := by
        have h := hs z₁; change x z₁ = evalVarVal x e1 at h
        have hlt1 : e1.2.2 < n := hr1_lt
        simp only [evalVarVal, he1, hlt1, ↓reduceIte, ↓reduceDIte] at h; exact h
      have hboth : x y = !e2.2.1 ∧ x ⟨e1.2.2, hr1_lt⟩ = (!e2.2.1 == e1.2.1) := by
        rw [hx1, hx2] at hmaj
        revert hmaj
        generalize e2.2.1 = b2; generalize e1.2.1 = b1
        generalize x y = by_; generalize x ⟨e1.2.2, hr1_lt⟩ = br
        cases b2 <;> cases b1 <;> cases by_ <;> cases br <;> decide
      have hs1 := varMapSatisfied_setRootConst hv hs y.isLt hboth.1
      exact varMapSatisfied_setRootConst hv1 hs1 hr1_lt hboth.2
    | true =>
      obtain ⟨hr1_lt, hr1_rt⟩ := hv.2 z₁.val z₁.isLt he1
      obtain ⟨hr2_lt, hr2_rt⟩ := hv.2 z₂.val z₂.isLt he2
      have hr1_ar : e1.2.2 ∈ activeRoots varMap := (mem_activeRoots_iff hv).mpr ⟨hr1_lt, hr1_rt⟩
      have hr2_ar : e2.2.2 ∈ activeRoots varMap := (mem_activeRoots_iff hv).mpr ⟨hr2_lt, hr2_rt⟩
      have hr_eq : e1.2.2 = e2.2.2 := h1_alive _ hr1_ar (hz1_ne_y he1) _ hr2_ar (hz2_ne_y he2)
      have hx12 : ∀ x : Fin n → Bool, VarMapSatisfied varMap x →
          x z₁ = (x ⟨e1.2.2, hr1_lt⟩ == e1.2.1) ∧ x z₂ = (x ⟨e1.2.2, hr1_lt⟩ == e2.2.1) := by
        intro x hs
        have h1 := hs z₁; change x z₁ = evalVarVal x e1 at h1
        have h2 := hs z₂; change x z₂ = evalVarVal x e2 at h2
        have hlt1 : e1.2.2 < n := hr1_lt; have hlt2 : e2.2.2 < n := hr2_lt
        simp only [evalVarVal, he1, he2, hlt1, hlt2, ↓reduceIte, ↓reduceDIte] at h1 h2
        exact ⟨h1, by rw [h2]; congr 1; exact congrArg x (Fin.ext hr_eq.symm)⟩
      by_cases hpol : e1.2.1 = e2.2.1
      · obtain ⟨hv', hlen'⟩ := validVarMap_setRootConst hv hr1_ar (!e1.2.1)
        refine ⟨false, setRootConst varMap e1.2.2 (!e1.2.1), hv',
          Or.inr ⟨by unfold AtMostOneAlive; omega, fun x hs hmaj => ?_⟩⟩
        obtain ⟨hx1, hx2⟩ := hx12 x hs
        rw [hx1, hx2, ← hpol] at hmaj
        have hxr : x ⟨e1.2.2, hr1_lt⟩ = !e1.2.1 := by
          revert hmaj; generalize e1.2.1 = b1; generalize x ⟨e1.2.2, hr1_lt⟩ = br
          generalize x y = by_; cases b1 <;> cases br <;> cases by_ <;> decide
        exact varMapSatisfied_setRootConst hv hs hr1_lt hxr
      · obtain ⟨hv', hlen'⟩ := validVarMap_setRootConst hv hy_ar false
        refine ⟨false, setRootConst varMap y.val false, hv',
          Or.inr ⟨by unfold AtMostOneAlive; omega, fun x hs hmaj => ?_⟩⟩
        obtain ⟨hx1, hx2⟩ := hx12 x hs
        rw [hx1, hx2] at hmaj
        have hxy : x y = false := by
          revert hmaj hpol; generalize e1.2.1 = b1; generalize e2.2.1 = b2
          generalize x ⟨e1.2.2, hr1_lt⟩ = br; generalize x y = by_
          cases b1 <;> cases b2 <;> cases br <;> cases by_ <;> decide
        exact varMapSatisfied_setRootConst hv hs y.isLt hxy

end Papers.arxiv_2503_17114
