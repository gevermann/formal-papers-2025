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

public import Papers.arxiv_2504_17887.QPTASPlans

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf Constructors and Split-Combination Operators for the QPTAS

Defines:
1. `isDecisionTree_interleavePrefix`: prefix interleaving of a 1-boundary spine into an
   arbitrary `applySteps sM contM` decision tree, automatically certifying validity of the
   remaining suffix plan `sE_suf` on the surviving boundary component `C_ext_suf`.
2. Empty and leaf constructors (`Plan1.leafBefore`, `Plan1.leafAfter`, `Plan2.emptyBeforeA`,
   `Plan2.leafSplit`, `Plan2.leafBeforeA`) with `ValidPlan*` and `Plan*CostOK` proofs.
3. `cluster1SplitPlan` (all 3 fork modes) and `cluster2SplitPlan` (`mIsFork`, `leftFirst`, and
   `rightFirst` via `Plan2.swap`) with structural validity and `+ 4 * Δ` slack preservation.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section PrefixInterleavingAndLeaves

universe u

variable {V : Type u}

/-- Helper: every vertex in `cont.verts` lies in `(applySteps s cont).verts`. -/
theorem subset_verts_applySteps [DecidableEq V] (s : List (SpineStep V)) (cont : SearchTree V) :
    cont.verts ⊆ (applySteps s cont).verts := by
  induction s with
  | nil => exact Finset.Subset.rfl
  | cons st rest ih =>
    intro x hx
    rw [applySteps_cons, SearchTree.mem_verts_node_iff]
    exact Or.inr ⟨applySteps rest cont, List.mem_append_right _ List.mem_cons_self, ih hx⟩

/-- **Prefix Interleaving Theorem (`isDecisionTree_interleavePrefix`)**. -/
theorem isDecisionTree_interleavePrefix [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} {b : V}
    (hT_main : IsSubtreeSet T C_main) (hT_ext : IsSubtreeSet T (insert b C_ext))
    (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b)
    {sM sE_pre sE_suf s_merged : List (SpineStep V)} {contM : SearchTree V}
    {afterE : List (SearchTree V)}
    (hint : Interleaves sM sE_pre s_merged)
    (hmain : IsDecisionTree T C_main (applySteps sM contM))
    (hb_cont : b ∈ contM.verts) (hsM_ne : ∀ st ∈ sM, st.q ≠ b)
    (hext : ValidSpine1 T C_ext b (sE_pre ++ sE_suf) afterE) :
    ∃ C_ext_suf : Finset V,
      C_ext_suf ⊆ C_ext ∧
      IsSubtreeSet T (insert b C_ext_suf) ∧
      ValidSpine1 T C_ext_suf b sE_suf afterE ∧
      (∀ contM' : SearchTree V, IsDecisionTree T (contM.verts ∪ C_ext_suf) contM' →
        IsDecisionTree T (C_main ∪ C_ext) (applySteps s_merged contM')) := by
  induction hint generalizing C_main C_ext with
  | nil =>
    simp only [List.nil_append, applySteps_nil] at hmain hext ⊢
    refine ⟨C_ext, Finset.Subset.rfl, hT_ext, hext, fun contM' hcont' ↦ ?_⟩
    rwa [hmain.verts_eq] at hcont'
  | left st hint ih =>
    rename_i restM restE restMerged
    have hq_ne : st.q ≠ b := hsM_ne st List.mem_cons_self
    have hb_main : b ∈ C_main :=
      hmain.verts_eq ▸ subset_verts_applySteps (st :: restM) contM hb_cont
    rw [applySteps_cons] at hmain
    have hmain_n := isDecisionTree_node_iff.mp hmain
    have hrest_ch := hmain_n.2.1 _ (List.mem_append_right _ List.mem_cons_self)
    set C_main' := (applySteps restM contM).verts
    have hT_main' : IsSubtreeSet T C_main' := isSubtreeSet_of_mem_compSets hrest_ch.1
    have hC_main'_sub : C_main' ⊆ C_main :=
      (subset_of_mem_compSets hrest_ch.1).trans (Finset.erase_subset _ _)
    obtain ⟨C_suf, hCsuf_sub, hT_suf, hVsuf, hbuild⟩ :=
      ih hT_main' hT_ext (hdisj.mono_left hC_main'_sub)
        (fun u hu v hv ↦ hadj_ext u hu v (hC_main'_sub hv))
        hrest_ch.2 (fun s hs ↦ hsM_ne s (List.mem_cons_of_mem _ hs)) hext
    refine ⟨C_suf, hCsuf_sub, hT_suf, hVsuf, fun contM' hcont' ↦ ?_⟩
    rw [applySteps_cons]
    exact isDecisionTree_replaceChildAtBoundary hT_ext hb_main hq_ne hdisj hadj_ext hmain
      (subset_verts_applySteps restM contM hb_cont) (hbuild contM' hcont')
  | right st hint ih =>
    rename_i restM restE restMerged
    have hb_main : b ∈ C_main := hmain.verts_eq ▸ subset_verts_applySteps restM contM hb_cont
    rw [List.cons_append] at hext
    obtain ⟨hrestE, hT_ext', hCext'_sub, hwrap⟩ :=
      isDecisionTree_prependExtStep hT_main hb_main hdisj hadj_ext hext
    set C_ext' := (compOf T ((insert b C_ext).erase st.q) b).erase b
    obtain ⟨C_suf, hCsuf_sub, hT_suf, hVsuf, hbuild⟩ :=
      ih hT_main hT_ext' (hdisj.mono_right hCext'_sub)
        (fun u hu v hv ↦ hadj_ext u (hCext'_sub hu) v hv) hmain hsM_ne hrestE
    refine ⟨C_suf, hCsuf_sub.trans hCext'_sub, hT_suf, hVsuf, fun contM' hcont' ↦ ?_⟩
    rw [applySteps_cons]
    exact hwrap _ (hbuild contM' hcont')

/-- `Plan1.empty` is valid for `∅` at any boundary `a`. -/
theorem validPlan1_empty [DecidableEq V] {K : ℕ} (T : SimpleGraph V) (a : V) :
    ValidPlan1 T ∅ a (Plan1.empty K) := by
  have hall : (Plan1.empty (V := V) K).allSteps = [] := Plan1.empty_allSteps K
  refine validPlan1_iff.mpr ⟨by simp [hall], ?_⟩
  rw [Plan1.compile_eq, hall, applySteps_nil, Plan1.empty_after]
  change IsDecisionTree T {a} (.node a [])
  rw [isDecisionTree_node_iff]
  simp only [Finset.mem_singleton_self, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    List.map_nil, List.nodup_nil, Finset.erase_singleton, true_and]
  intro K hK
  obtain ⟨x, hx, _⟩ := mem_compSets_iff.mp hK
  simp at hx

/-- `Plan1.empty` satisfies `Plan1CostOK` whenever `rA.1 * Δ + w a ≤ W`. -/
theorem plan1CostOK_empty {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a : V} {rA : Fin K}
    (ha : rA.1 * Δ + w a ≤ W) :
    Plan1CostOK w W Δ h a rA (fun _ ↦ 0) (fun _ ↦ 0) (Plan1.empty K) := by
  refine plan1CostOK_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩, rfl,
    fun _ _ hc ↦ by simp [Plan1.empty_small] at hc,
    fun _ _ hc ↦ by simp [Plan1.empty_big] at hc, ?_⟩
  simp only [Plan1.empty_after, listNatCost_nil, add_zero]
  omega

/-- Leaf 1-boundary plan placing `u` in slot `r₀` (before `a`), either small or big. -/
@[expose] def Plan1.leafBefore {K : ℕ} (u : V) (r₀ : Fin K) (isBig : Bool) : Plan1 V K where
  small r := if !isBig && r = r₀ then [⟨u, []⟩] else []
  big r := if isBig && r = r₀ then some ⟨u, []⟩ else none
  after := []

/-- Leaf 1-boundary plan placing `u` in `after` (after `a`). -/
@[expose] def Plan1.leafAfter (K : ℕ) (u : V) : Plan1 V K where
  small _ := []
  big _ := none
  after := [.node u []]

private theorem Plan1.leafBefore_allSteps {K : ℕ} (u : V) (r₀ : Fin K) (isBig : Bool) :
    (Plan1.leafBefore u r₀ isBig).allSteps = [⟨u, []⟩] := by
  let st : SpineStep V := ⟨u, []⟩
  rw [Plan1.allSteps_eq]; dsimp only [Plan1.leafBefore]
  conv_lhs => rw [finRange_split3 r₀]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hlt : ((List.finRange K).filter fun r ↦ r < r₀).flatMap
      (fun r ↦ (if (!isBig && decide (r = r₀)) = true then [st] else []) ++
        (if (isBig && decide (r = r₀)) = true then some st else none).toList) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    have hne : r ≠ r₀ := ne_of_lt (by simpa using (List.mem_filter.mp hr).2)
    simp [hne]
  have hgt : ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
      (fun r ↦ (if (!isBig && decide (r = r₀)) = true then [st] else []) ++
        (if (isBig && decide (r = r₀)) = true then some st else none).toList) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    have hne : r ≠ r₀ := ne_of_gt (by simpa using (List.mem_filter.mp hr).2)
    simp [hne]
  change _ ++ _ ++ _ = [st]
  rw [hlt, hgt, List.nil_append, List.append_nil]
  cases isBig <;> simp [st]

/-- Helper: decision tree on a 2-element set `{x, y}` (`x ≠ y`) querying `x` then `y`. -/
theorem isDecisionTree_pair [DecidableEq V] (T : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    IsDecisionTree T {x, y} (.node x [.node y []]) := by
  have herase : ({x, y} : Finset V).erase x = {y} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzx, rfl | rfl⟩
      · exact absurd rfl hzx
      · rfl
    · rintro rfl; exact ⟨hxy.symm, Or.inr rfl⟩
  have hcomp_sing : ∀ z : V, compOf T {z} z = {z} := fun z ↦ by
    ext q
    constructor
    · intro h; exact (mem_compOf_iff.mp h).2.1
    · intro h
      have hqz : q = z := Finset.mem_singleton.mp h
      subst hqz
      exact mem_compOf_self (Finset.mem_singleton_self q)
  have hcomp : compSets T {y} = {{y}} := by
    ext K
    rw [mem_compSets_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Finset.mem_singleton] at hz; subst hz
      exact hcomp_sing z
    · rintro rfl
      exact ⟨y, Finset.mem_singleton_self y, hcomp_sing y⟩
  have hsing : IsDecisionTree T {y} (.node y []) := by
    rw [isDecisionTree_node_iff]
    simp only [Finset.mem_singleton_self, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.map_nil, List.nodup_nil, Finset.erase_singleton, true_and]
    intro K hK; obtain ⟨z, hz, _⟩ := mem_compSets_iff.mp hK; simp at hz
  rw [isDecisionTree_node_iff, herase, hcomp]
  refine ⟨Finset.mem_insert_self x {y}, ?_, by simp, ?_⟩
  · intro d hd; rw [List.mem_singleton] at hd; subst hd
    simpa [hsing.verts_eq] using hsing
  · intro K hK; rw [Finset.mem_singleton] at hK; subst hK
    exact ⟨.node y [], List.mem_singleton.mpr rfl, hsing.verts_eq⟩

theorem validPlan1_leafBefore [DecidableEq V] {K : ℕ} (T : SimpleGraph V) {u a : V} (hua : u ≠ a)
    (r₀ : Fin K) (isBig : Bool) : ValidPlan1 T {u} a (Plan1.leafBefore u r₀ isBig) := by
  have hall := Plan1.leafBefore_allSteps (K := K) u r₀ isBig
  refine validPlan1_iff.mpr ⟨by rw [hall]; simp, ?_⟩
  rw [Plan1.compile_eq, hall, applySteps_cons, applySteps_nil, List.nil_append]
  have hpair : insert a ({u} : Finset V) = {u, a} := Finset.pair_comm a u
  rw [hpair]
  exact isDecisionTree_pair T hua

theorem validPlan1_leafAfter [DecidableEq V] {K : ℕ} (T : SimpleGraph V) {u a : V} (hua : u ≠ a) :
    ValidPlan1 T {u} a (Plan1.leafAfter K u) := by
  have hall : (Plan1.leafAfter K u).allSteps = [] := by
    rw [Plan1.allSteps_eq]; dsimp only [Plan1.leafAfter]
    rw [List.flatMap_eq_nil_iff]; intro _ _; rfl
  refine validPlan1_iff.mpr ⟨by simp [hall], ?_⟩
  rw [Plan1.compile_eq, hall, applySteps_nil, Plan1.leafAfter]
  exact isDecisionTree_pair T hua.symm

theorem plan1CostOK_leafBefore {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {u a : V} {rA r₀ : Fin K}
    {isBig : Bool} (hr : if isBig then r₀.1 < rA.1 else r₀.1 ≤ rA.1)
    (hu : r₀.1 * Δ + w u ≤ W) (ha : rA.1 * Δ + w a ≤ W) :
    Plan1CostOK w W Δ h a rA
      (fun r ↦ if !isBig && r = r₀ then w u else 0)
      (fun r ↦ if isBig && r = r₀ then w u else 0)
      (Plan1.leafBefore u r₀ isBig) := by
  refine plan1CostOK_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simp only [Plan1.leafBefore]
    split_ifs
    · simp [stepsWeight_cons, stepsWeight_nil]
    · simp [stepsWeight_nil]
  · intro r
    simp only [Plan1.leafBefore]
    split_ifs <;> simp
  · intro r hgt
    have hne : r ≠ r₀ := by
      intro heq; subst heq; cases isBig <;> simp at hr <;> omega
    simp [Plan1.leafBefore, hne]
  · cases isBig with
    | false => simp [Plan1.leafBefore]
    | true =>
      simp only [↓reduceIte] at hr
      have hne : rA ≠ r₀ := fun h ↦ by subst h; omega
      simp [Plan1.leafBefore, hne]
  · intro r st hst
    simp only [Plan1.leafBefore] at hst
    split_ifs at hst with hc
    · rw [List.mem_singleton] at hst; subst hst
      have hrEq : r = r₀ := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        exact hc.2
      subst hrEq
      simp only [SpineStep.branchCost_eq, listNatCost_nil, add_zero]
      omega
    · simp at hst
  · intro r st hst
    simp only [Plan1.leafBefore] at hst
    split_ifs at hst with hc
    · simp only [Option.mem_def, Option.some.injEq] at hst; subst hst
      have hrEq : r = r₀ := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2
      subst hrEq
      simp only [SpineStep.branchCost_eq, listNatCost_nil, add_zero]
      omega
    · simp at hst
  · simp only [Plan1.leafBefore, listNatCost_nil, add_zero]
    omega

theorem plan1CostOK_leafAfter {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {u a : V} {rA : Fin K}
    (hua : rA.1 * Δ + w a + w u ≤ W) :
    Plan1CostOK w W Δ h a rA (fun _ ↦ 0) (fun _ ↦ 0) (Plan1.leafAfter K u) := by
  refine plan1CostOK_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩, rfl,
    fun _ _ hc ↦ by simp [Plan1.leafAfter] at hc,
    fun _ _ hc ↦ by simp [Plan1.leafAfter] at hc, ?_⟩
  simp only [Plan1.leafAfter, listNatCost_cons, listNatCost_nil, SearchTree.natCost_node,
    List.foldr_nil, add_zero]
  omega

/-- Empty 2-boundary plan (for `C = ∅` when `T.Adj a b`) in mode `beforeA`. -/
@[expose] def Plan2.emptyBeforeA {K : ℕ} (rA : Fin K) : Plan2 V K :=
  ⟨.beforeA, rA, Plan1.empty K, none, Plan1.empty K, Plan1.empty K⟩

theorem validPlan2_emptyBeforeA [DecidableEq V] {K : ℕ} (T : SimpleGraph V) {a b : V}
    (hab : a ≠ b) (rA : Fin K) : ValidPlan2 T ∅ a b (Plan2.emptyBeforeA rA) := by
  have hall : (Plan1.empty (V := V) K).allSteps = [] := Plan1.empty_allSteps K
  refine validPlan2_iff.mpr ⟨by simp [Plan2.emptyBeforeA, hall], by simp [Plan2.emptyBeforeA, hall],
    by simp [Plan2.emptyBeforeA, hall], ⟨rfl, hall⟩, ?_⟩
  simp only [Plan2.compile_eq, Plan2.emptyBeforeA, Plan1.compile_eq, hall, applySteps_nil]
  change IsDecisionTree T {a, b} (.node a [.node b []])
  exact isDecisionTree_pair T hab

theorem plan2CostOK_emptyBeforeA {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a b : V} {rA rB : Fin K}
    (hAB : rA.1 ≤ rB.1) (ha : rA.1 * Δ + w a ≤ W) (hb : rB.1 * Δ + w b ≤ W) :
    Plan2CostOK w W Δ h a b rA rB rA (w a)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (Plan2.emptyBeforeA rA) := by
  refine plan2CostOK_iff.mpr ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩, rfl,
    fun _ _ hc ↦ by simp [Plan2.emptyBeforeA, Plan1.empty_small] at hc,
    fun _ _ hc ↦ by simp [Plan2.emptyBeforeA, Plan1.empty_big] at hc,
    plan1CostOK_empty ha, plan1CostOK_empty hb,
    fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, hAB, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- Leaf 2-boundary plan (`C = {u}`, `T.Adj a u`, `T.Adj b u`): `u` splits `a` and `b` at `rF`. -/
@[expose] def Plan2.leafSplit {K : ℕ} (u : V) (rF : Fin K) : Plan2 V K :=
  ⟨.splitInC, rF, Plan1.empty K, some ⟨u, []⟩, Plan1.empty K, Plan1.empty K⟩

/-- Leaf 2-boundary plan (`C = {u}`): `a` queried before `b` at `rA`, with `postB` a leaf plan
for `u` at boundary `b`. -/
@[expose] def Plan2.leafBeforeA {K : ℕ} (rA : Fin K) (pB : Plan1 V K) : Plan2 V K :=
  ⟨.beforeA, rA, Plan1.empty K, none, Plan1.empty K, pB⟩

theorem validPlan2_leafSplit [DecidableEq V] {K : ℕ} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {a b u : V} (hC : IsCluster2 T S a b {u}) (rF : Fin K) :
    ValidPlan2 T {u} a b (Plan2.leafSplit u rF) := by
  obtain ⟨_, _, hab, _, _, ⟨u1, hu1, hadj_a⟩, ⟨u2, hu2, hadj_b⟩, _⟩ := isCluster2_iff.mp hC
  rw [Finset.mem_singleton] at hu1 hu2
  subst u1; subst u2
  have hua : u ≠ a := hadj_a.ne.symm
  have hub : u ≠ b := hadj_b.ne.symm
  have hnot_ab : ¬ T.Adj a b := by
    intro hadj_ab
    let w1 : T.Walk a b := Walk.cons hadj_ab Walk.nil
    let w2 : T.Walk a b := Walk.cons hadj_a (Walk.cons hadj_b.symm Walk.nil)
    have hp1 : w1.IsPath := by
      rw [Walk.isPath_def]; simp [w1, hab]
    have hp2 : w2.IsPath := by
      rw [Walk.isPath_def]; simp [w2, hab, hua.symm, hub]
    have heq := (hT.uniquePath_eq_of_isPath hp1).trans (hT.uniquePath_eq_of_isPath hp2).symm
    have hlen := congrArg Walk.length heq
    simp [w1, w2] at hlen
  have hall : (Plan1.empty (V := V) K).allSteps = [] := Plan1.empty_allSteps K
  refine validPlan2_iff.mpr ⟨by simp [Plan2.leafSplit, hall], by simp [Plan2.leafSplit, hall],
    by simp [Plan2.leafSplit, hall], ⟨⟨u, []⟩, rfl, Finset.mem_singleton_self u⟩, ?_⟩
  simp only [Plan2.compile_eq, Plan2.leafSplit, Plan1.compile_eq, hall, applySteps_nil,
    List.nil_append]
  have herase : (insert a (insert b ({u} : Finset V))).erase u = {a, b} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzu, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hzu
    · rintro (rfl | rfl)
      · exact ⟨hua.symm, Or.inl rfl⟩
      · exact ⟨hub.symm, Or.inr (Or.inl rfl)⟩
  have hcomp_a : compOf T {a, b} a = {a} := by
    ext q
    constructor
    · intro h
      obtain ⟨_, _, ⟨w⟩⟩ := mem_compOf_iff.mp h
      cases w with
      | nil => exact Finset.mem_singleton_self a
      | @cons _ p₂ _ hadj _ =>
        have hadj' : T.Adj a p₂.1 := hadj
        rcases Finset.mem_insert.mp p₂.2 with h1 | h2
        · rw [h1] at hadj'; exact absurd hadj' (T.loopless.irrefl _)
        · rw [Finset.mem_singleton] at h2; rw [h2] at hadj'; exact absurd hadj' hnot_ab
    · intro h; rw [Finset.mem_singleton] at h; subst h
      exact mem_compOf_self (Finset.mem_insert_self q {b})
  have hcomp_b : compOf T {a, b} b = {b} := by
    ext q
    constructor
    · intro h
      obtain ⟨_, _, ⟨w⟩⟩ := mem_compOf_iff.mp h
      cases w with
      | nil => exact Finset.mem_singleton_self b
      | @cons _ p₂ _ hadj _ =>
        have hadj' : T.Adj b p₂.1 := hadj
        rcases Finset.mem_insert.mp p₂.2 with h1 | h2
        · rw [h1] at hadj'; exact absurd hadj'.symm hnot_ab
        · rw [Finset.mem_singleton] at h2
          rw [h2] at hadj'
          exact absurd hadj' (T.loopless.irrefl _)
    · intro h; rw [Finset.mem_singleton] at h; subst h
      exact mem_compOf_self (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hcomps : compSets T {a, b} = {{a}, {b}} := by
    ext K; rw [mem_compSets_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact Or.inl hcomp_a
      · rw [Finset.mem_singleton] at h; subst h; exact Or.inr hcomp_b
    · rintro (rfl | rfl)
      · exact ⟨a, Finset.mem_insert_self a {b}, hcomp_a⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hcomp_b⟩
  have hsing : ∀ x : V, IsDecisionTree T {x} (.node x []) := fun x ↦ by
    rw [isDecisionTree_node_iff]
    simp only [Finset.mem_singleton_self, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      List.map_nil, List.nodup_nil, Finset.erase_singleton, true_and]
    intro K hK; obtain ⟨z, hz, _⟩ := mem_compSets_iff.mp hK; simp at hz
  change IsDecisionTree T (insert a (insert b {u})) (.node u [.node a [], .node b []])
  rw [isDecisionTree_node_iff, herase, hcomps]
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
    ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · simpa [(hsing a).verts_eq] using hsing a
    · rw [List.mem_singleton] at hd'; subst hd'
      simpa [(hsing b).verts_eq] using hsing b
  · simp [(hsing a).verts_eq, (hsing b).verts_eq, hab]
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK'
    · exact ⟨.node a [], List.mem_cons_self, (hsing a).verts_eq⟩
    · rw [Finset.mem_singleton] at hK'; subst hK'
      exact ⟨.node b [], List.mem_cons_of_mem _ List.mem_cons_self, (hsing b).verts_eq⟩

theorem validPlan2_leafBeforeA [DecidableEq V] {K : ℕ} {T : SimpleGraph V} {S : Finset V}
    {a b u : V} (hC : IsCluster2 T S a b {u}) (rA : Fin K) {pB : Plan1 V K}
    (hpB : ValidPlan1 T {u} b pB) : ValidPlan2 T {u} a b (Plan2.leafBeforeA rA pB) := by
  obtain ⟨_, _, hab, _, _, ⟨u1, hu1, hadj_a⟩, ⟨u2, hu2, hadj_b⟩, _⟩ := isCluster2_iff.mp hC
  rw [Finset.mem_singleton] at hu1 hu2
  subst u1; subst u2
  have hua : u ≠ a := hadj_a.ne.symm
  have hall : (Plan1.empty (V := V) K).allSteps = [] := Plan1.empty_allSteps K
  obtain ⟨hpB_q, hpB_dt⟩ := validPlan1_iff.mp hpB
  refine validPlan2_iff.mpr ⟨by simp [Plan2.leafBeforeA, hall], by simp [Plan2.leafBeforeA, hall],
    hpB_q, ⟨rfl, hall⟩, ?_⟩
  simp only [Plan2.compile_eq, Plan2.leafBeforeA, hall, applySteps_nil]
  have herase : (insert a (insert b ({u} : Finset V))).erase a = insert b {u} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hza, rfl | rfl | rfl⟩
      · exact absurd rfl hza
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hua, Or.inr (Or.inr rfl)⟩
  have hconn : IsSubtreeSet T (insert b {u}) := by
    set U := insert b ({u} : Finset V)
    have : Nonempty (U : Set V) := ⟨⟨b, Finset.mem_insert_self b {u}⟩⟩
    refine isSubtreeSet_iff.mpr
      ⟨⟨b, Finset.mem_insert_self b {u}⟩, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hreach : ∀ z (hz : z ∈ U),
        (T.induce (U : Set V)).Reachable ⟨z, hz⟩ ⟨b, Finset.mem_insert_self b {u}⟩ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact Reachable.refl _
      · rw [Finset.mem_singleton] at h; subst h
        exact Adj.reachable hadj_b.symm
    exact (hreach x hx).trans (hreach y hy).symm
  have hcomp_eq : compSets T (insert b {u}) = {insert b {u}} := by
    ext K; rw [mem_compSets_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Finset.Subset.antisymm (compOf_subset x) fun y hy ↦
        mem_compOf_iff.mpr ⟨hx, hy, hconn.connected ⟨x, hx⟩ ⟨y, hy⟩⟩
    · rintro rfl
      refine ⟨b, Finset.mem_insert_self b {u}, Finset.Subset.antisymm (compOf_subset b)
        fun y hy ↦ mem_compOf_iff.mpr ⟨Finset.mem_insert_self b {u}, hy,
          hconn.connected ⟨b, Finset.mem_insert_self b {u}⟩ ⟨y, hy⟩⟩⟩
  change IsDecisionTree T (insert a (insert b {u})) (.node a [pB.compile b])
  rw [isDecisionTree_node_iff, herase, hcomp_eq]
  refine ⟨Finset.mem_insert_self a _, ?_, by simp, ?_⟩
  · intro d hd; rw [List.mem_singleton] at hd; subst hd
    simpa [hpB_dt.verts_eq] using hpB_dt
  · intro K hK; rw [Finset.mem_singleton] at hK; subst hK
    exact ⟨pB.compile b, List.mem_singleton.mpr rfl, hpB_dt.verts_eq⟩

theorem plan2CostOK_leafSplit {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a b u : V} {rA rB rF : Fin K}
    (hFA : rF.1 ≤ rA.1) (hFB : rF.1 ≤ rB.1)
    (hu : rF.1 * Δ + w u ≤ W) (ha : rA.1 * Δ + w a ≤ W) (hb : rB.1 * Δ + w b ≤ W) :
    Plan2CostOK w W Δ h a b rA rB rF (w u)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (Plan2.leafSplit u rF) := by
  refine plan2CostOK_iff.mpr ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩, rfl,
    fun _ _ hc ↦ by simp [Plan2.leafSplit, Plan1.empty_small] at hc,
    fun _ _ hc ↦ by simp [Plan2.leafSplit, Plan1.empty_big] at hc,
    plan1CostOK_empty ha, plan1CostOK_empty hb,
    fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hFA, hFB, ⟨u, []⟩, rfl, rfl, by
      simp only [SpineStep.branchCost_eq, listNatCost_nil, add_zero]; omega⟩⟩

theorem plan2CostOK_leafBeforeA {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a b : V} {rA rB : Fin K}
    {sB bB : Fin K → ℕ} {pB : Plan1 V K}
    (hAB : rA.1 ≤ rB.1) (ha : rA.1 * Δ + w a ≤ W)
    (hpB : Plan1CostOK w W Δ h b rB sB bB pB)
    (hlt : ∀ r : Fin K, r.1 < rA.1 → pB.small r = [] ∧ pB.big r = none)
    (hbigA : Δ ≤ w a → pB.small rA = [] ∧ pB.big rA = none) :
    Plan2CostOK w W Δ h a b rA rB rA (w a)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) sB bB
      (Plan2.leafBeforeA rA pB) := by
  refine plan2CostOK_iff.mpr ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩, rfl,
    fun _ _ hc ↦ by simp [Plan2.leafBeforeA, Plan1.empty_small] at hc,
    fun _ _ hc ↦ by simp [Plan2.leafBeforeA, Plan1.empty_big] at hc,
    plan1CostOK_empty ha, hpB,
    fun _ _ ↦ ⟨rfl, rfl⟩, hlt,
    fun hda ↦ ⟨rfl, rfl, (hbigA hda).1, (hbigA hda).2⟩,
    ⟨rfl, hAB, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩⟩

end PrefixInterleavingAndLeaves

section SplitCombinators

universe u

variable {V : Type u}

/-- Combine a 2-boundary plan `pM` for `(M, a, b)` and a 1-boundary plan `pR` for `(R, b)` across
split vertex `b`, producing a 1-boundary plan for `(insert b (M ∪ R), a)`. -/
@[expose] def cluster1SplitPlan {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b : V)
    (pM : Plan2 V K) (pR : Plan1 V K) : Plan1 V K :=
  match pM.mode with
  | .beforeB =>
    let rB := pM.rFork
    let bStep : SpineStep V := ⟨b, pM.postB.after ++ pR.after⟩
    { small := fun r ↦
        if r < rB then pM.pre.small r ++ pR.small r
        else if r = rB then
          if w b < Δ then pM.pre.small rB ++ pR.small rB ++ [bStep] ++ pM.postA.small rB
          else pM.pre.small rB ++ pR.small rB
        else pM.postA.small r
      big := fun r ↦
        if r < rB then (match pM.pre.big r with | some st => some st | none => pR.big r)
        else if r = rB then
          if w b < Δ then pM.postA.big rB else some bStep
        else pM.postA.big r
      after := pM.postA.after }
  | .splitInC =>
    match pM.forkStep with
    | none => Plan1.empty K
    | some st =>
      let rF := pM.rFork
      let isBig : Bool := decide (Δ ≤ w st.q)
      let pR_pre := pR.prefixSmall rF isBig
      let pR_suf := pR.suffixFrom rF isBig
      let T_b := (Plan1.merge pM.postB pR_suf).compile b
      let forkStep' : SpineStep V := ⟨st.q, st.offSpine ++ [T_b]⟩
      { small := fun r ↦
          if r < rF then pM.pre.small r ++ pR_pre.small r
          else if r = rF then
            if !isBig then pM.pre.small rF ++ [forkStep'] ++ pM.postA.small rF
            else pM.pre.small rF ++ pR_pre.small rF
          else pM.postA.small r
        big := fun r ↦
          if r < rF then (match pM.pre.big r with | some s => some s | none => pR_pre.big r)
          else if r = rF then
            if !isBig then pM.postA.big rF else some forkStep'
          else pM.postA.big r
        after := pM.postA.after }
  | .beforeA =>
    let rA := pM.rFork
    let isBig : Bool := decide (Δ ≤ w a)
    let pR_pre := pR.prefixSmall rA isBig
    let pR_suf := pR.suffixFrom rA isBig
    let T_after := (Plan1.merge pM.postB pR_suf).compile b
    { small := fun r ↦
        if r < rA then pM.pre.small r ++ pR_pre.small r
        else if r = rA then pM.pre.small rA ++ pR_pre.small rA
        else []
      big := fun r ↦
        if r < rA then (match pM.pre.big r with | some s => some s | none => pR_pre.big r)
        else none
      after := pM.postA.after ++ [T_after] }

theorem cluster1SplitPlan_beforeB {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b : V)
    (pM : Plan2 V K) (pR : Plan1 V K) (hm : pM.mode = .beforeB) :
    cluster1SplitPlan w Δ a b pM pR =
      let rB := pM.rFork
      let bStep : SpineStep V := ⟨b, pM.postB.after ++ pR.after⟩
      { small := fun r ↦
          if r < rB then pM.pre.small r ++ pR.small r
          else if r = rB then
            if w b < Δ then pM.pre.small rB ++ pR.small rB ++ [bStep] ++ pM.postA.small rB
            else pM.pre.small rB ++ pR.small rB
          else pM.postA.small r
        big := fun r ↦
          if r < rB then (match pM.pre.big r with | some st => some st | none => pR.big r)
          else if r = rB then
            if w b < Δ then pM.postA.big rB else some bStep
          else pM.postA.big r
        after := pM.postA.after } := by
  unfold cluster1SplitPlan; rw [hm]

theorem cluster1SplitPlan_splitInC {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b : V)
    (pM : Plan2 V K) (pR : Plan1 V K) (hm : pM.mode = .splitInC) {st : SpineStep V}
    (hst : pM.forkStep = some st) :
    cluster1SplitPlan w Δ a b pM pR =
      let rF := pM.rFork
      let isBig : Bool := decide (Δ ≤ w st.q)
      let pR_pre := pR.prefixSmall rF isBig
      let pR_suf := pR.suffixFrom rF isBig
      let T_b := (Plan1.merge pM.postB pR_suf).compile b
      let forkStep' : SpineStep V := ⟨st.q, st.offSpine ++ [T_b]⟩
      { small := fun r ↦
          if r < rF then pM.pre.small r ++ pR_pre.small r
          else if r = rF then
            if !isBig then pM.pre.small rF ++ [forkStep'] ++ pM.postA.small rF
            else pM.pre.small rF ++ pR_pre.small rF
          else pM.postA.small r
        big := fun r ↦
          if r < rF then (match pM.pre.big r with | some s => some s | none => pR_pre.big r)
          else if r = rF then
            if !isBig then pM.postA.big rF else some forkStep'
          else pM.postA.big r
        after := pM.postA.after } := by
  unfold cluster1SplitPlan; rw [hm, hst]

theorem cluster1SplitPlan_splitInC_none {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b : V)
    (pM : Plan2 V K) (pR : Plan1 V K) (hm : pM.mode = .splitInC) (hf : pM.forkStep = none) :
    cluster1SplitPlan w Δ a b pM pR = Plan1.empty K := by
  unfold cluster1SplitPlan; rw [hm, hf]

theorem cluster1SplitPlan_beforeA {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b : V)
    (pM : Plan2 V K) (pR : Plan1 V K) (hm : pM.mode = .beforeA) :
    cluster1SplitPlan w Δ a b pM pR =
      let rA := pM.rFork
      let isBig : Bool := decide (Δ ≤ w a)
      let pR_pre := pR.prefixSmall rA isBig
      let pR_suf := pR.suffixFrom rA isBig
      let T_after := (Plan1.merge pM.postB pR_suf).compile b
      { small := fun r ↦
          if r < rA then pM.pre.small r ++ pR_pre.small r
          else if r = rA then pM.pre.small rA ++ pR_pre.small rA
          else []
        big := fun r ↦
          if r < rA then (match pM.pre.big r with | some s => some s | none => pR_pre.big r)
          else none
        after := pM.postA.after ++ [T_after] } := by
  unfold cluster1SplitPlan; rw [hm]

/-- Helper: flattening `(Plan1.merge p₁ p₂)` when `p₁` and `p₂` are empty after `r₀` and have
`big r₀ = none`. -/
theorem interleaves_prefix_merge {K : ℕ} (r₀ : Fin K) (p₁ p₂ : Plan1 V K)
    (h1gt : ∀ r : Fin K, r₀ < r → p₁.small r = [] ∧ p₁.big r = none)
    (h2gt : ∀ r : Fin K, r₀ < r → p₂.small r = [] ∧ p₂.big r = none)
    (h1big : p₁.big r₀ = none) (h2big : p₂.big r₀ = none)
    (hdisj : ∀ r : Fin K, r < r₀ → p₁.big r = none ∨ p₂.big r = none) :
    Interleaves p₁.allSteps p₂.allSteps (Plan1.merge p₁ p₂).allSteps := by
  apply Interleaves.flatMap
  intro r
  have hsm := Interleaves.append_right (p₁.small r) (p₂.small r)
  have hbg : Interleaves (p₁.big r).toList (p₂.big r).toList
      ((Plan1.merge p₁ p₂).big r).toList := by
    rcases lt_trichotomy r r₀ with hlt | rfl | hgt
    · rcases hdisj r hlt with h1 | h2
      · rw [Plan1.merge_big]; simp only [h1, Option.toList_none]
        cases p₂.big r with
        | none => exact .nil
        | some st => exact .right st .nil
      · rw [Plan1.merge_big]; simp only [h2, Option.toList_none]
        cases p₁.big r with
        | none => exact .nil
        | some st => exact .left st .nil
    · simp only [Plan1.merge_big, h1big, h2big, Option.toList_none]; exact .nil
    · simp only [Plan1.merge_big, (h1gt r hgt).2, (h2gt r hgt).2, Option.toList_none]; exact .nil
  exact hsm.append hbg

/-- Helper: `allSteps` of a spliced plan around slot `r₀` with a middle step `midStep` (small if
`!isBig`, big if `isBig`). -/
theorem allSteps_splice_around {K : ℕ} (r₀ : Fin K) (isBig : Bool)
    (pre₁ pre₂ post : Plan1 V K) (midStep : SpineStep V)
    (h1gt : ∀ r : Fin K, r₀ < r → pre₁.small r = [] ∧ pre₁.big r = none)
    (h2gt : ∀ r : Fin K, r₀ < r → pre₂.small r = [] ∧ pre₂.big r = none)
    (h1big : pre₁.big r₀ = none) (h2big : pre₂.big r₀ = none)
    (hplt : ∀ r : Fin K, r < r₀ → post.small r = [] ∧ post.big r = none)
    (hpbig : isBig → post.small r₀ = [] ∧ post.big r₀ = none) :
    let P : Plan1 V K :=
      { small := fun r ↦
          if r < r₀ then pre₁.small r ++ pre₂.small r
          else if r = r₀ then
            if !isBig then pre₁.small r₀ ++ pre₂.small r₀ ++ [midStep] ++ post.small r₀
            else pre₁.small r₀ ++ pre₂.small r₀
          else post.small r
        big := fun r ↦
          if r < r₀ then (match pre₁.big r with | some st => some st | none => pre₂.big r)
          else if r = r₀ then
            if !isBig then post.big r₀ else some midStep
          else post.big r
        after := post.after }
    P.allSteps = (Plan1.merge pre₁ pre₂).allSteps ++ [midStep] ++ post.allSteps := by
  intro P
  have hfr := finRange_split3 r₀
  have hP : P.allSteps =
      ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ (pre₁.small r ++ pre₂.small r) ++
          (match pre₁.big r with | some st => some st | none => pre₂.big r).toList) ++
      (pre₁.small r₀ ++ pre₂.small r₀ ++ [midStep] ++ post.small r₀ ++ (post.big r₀).toList) ++
      ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ post.small r ++ (post.big r).toList) := by
    rw [Plan1.allSteps_eq]
    conv_lhs => rw [hfr]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlt : ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ P.small r ++ (P.big r).toList) =
        ((List.finRange K).filter fun r ↦ r < r₀).flatMap
          (fun r ↦ (pre₁.small r ++ pre₂.small r) ++
            (match pre₁.big r with | some st => some st | none => pre₂.big r).toList) := by
      apply List.flatMap_congr; intro r hr
      have hrl : r < r₀ := by simpa using (List.mem_filter.mp hr).2
      simp [P, hrl]
    have hgt : ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ P.small r ++ (P.big r).toList) =
        ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
          (fun r ↦ post.small r ++ (post.big r).toList) := by
      apply List.flatMap_congr; intro r hr
      have hrg : r₀ < r := by simpa using (List.mem_filter.mp hr).2
      simp [P, not_lt.mpr (le_of_lt hrg), ne_of_gt hrg]
    have hmid : P.small r₀ ++ (P.big r₀).toList =
        pre₁.small r₀ ++ pre₂.small r₀ ++ [midStep] ++ post.small r₀ ++ (post.big r₀).toList := by
      cases isBig with
      | false =>
        simp [P, List.append_assoc]
      | true =>
        obtain ⟨hp1, hp2⟩ := hpbig rfl
        simp [P, hp1, hp2, List.append_assoc]
    rw [hlt, hgt, hmid]
  have hM : (Plan1.merge pre₁ pre₂).allSteps =
      ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ (pre₁.small r ++ pre₂.small r) ++
          (match pre₁.big r with | some st => some st | none => pre₂.big r).toList) ++
      (pre₁.small r₀ ++ pre₂.small r₀) := by
    rw [Plan1.allSteps_eq]
    conv_lhs => rw [hfr]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hgt : ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ (Plan1.merge pre₁ pre₂).small r ++ ((Plan1.merge pre₁ pre₂).big r).toList) =
        [] := by
      rw [List.flatMap_eq_nil_iff]; intro r hr
      have hrg : r₀ < r := by simpa using (List.mem_filter.mp hr).2
      simp [Plan1.merge_small, Plan1.merge_big, (h1gt r hrg).1, (h1gt r hrg).2,
        (h2gt r hrg).1, (h2gt r hrg).2]
    have hlt_eq : ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ (Plan1.merge pre₁ pre₂).small r ++ ((Plan1.merge pre₁ pre₂).big r).toList) =
        ((List.finRange K).filter fun r ↦ r < r₀).flatMap
          (fun r ↦ (pre₁.small r ++ pre₂.small r) ++
            (match pre₁.big r with | some st => some st | none => pre₂.big r).toList) := by
      apply List.flatMap_congr; intro r _
      simp only [Plan1.merge_small, Plan1.merge_big]
      cases pre₁.big r <;> rfl
    rw [hgt, List.append_nil, hlt_eq]
    simp [Plan1.merge_small, Plan1.merge_big, h1big, h2big]
  have hPost : post.allSteps =
      (post.small r₀ ++ (post.big r₀).toList) ++
      ((List.finRange K).filter fun r ↦ r₀ < r).flatMap
        (fun r ↦ post.small r ++ (post.big r).toList) := by
    rw [Plan1.allSteps_eq]
    conv_lhs => rw [hfr]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlt : ((List.finRange K).filter fun r ↦ r < r₀).flatMap
        (fun r ↦ post.small r ++ (post.big r).toList) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro r hr
      have hrl : r < r₀ := by simpa using (List.mem_filter.mp hr).2
      simp [(hplt r hrl).1, (hplt r hrl).2]
    rw [hlt, List.nil_append]
  rw [hP, hM, hPost]
  simp [List.append_assoc]

/-- Helper: `x ∈ l` in an interleaving implies `x ∈ l₁ ∨ x ∈ l₂`. -/
theorem Interleaves.mem_or {α : Type*} {l₁ l₂ l : List α} (h : Interleaves l₁ l₂ l) :
    ∀ x ∈ l, x ∈ l₁ ∨ x ∈ l₂ := by
  induction h with
  | nil => intro _ hx; simp at hx
  | left a _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl List.mem_cons_self
    · exact (ih x hx').imp (List.mem_cons_of_mem _) id
  | right a _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inr List.mem_cons_self
    · exact (ih x hx').imp id (List.mem_cons_of_mem _)

/-- Helper: continuation of a valid `applySteps` decision tree is a valid decision tree. -/
theorem isDecisionTree_cont_of_applySteps [DecidableEq V] {T : SimpleGraph V}
    (l : List (SpineStep V)) {S_sub : Finset V} {cont : SearchTree V}
    (h : IsDecisionTree T S_sub (applySteps l cont)) : IsDecisionTree T cont.verts cont := by
  induction l generalizing S_sub with
  | nil =>
    rw [applySteps_nil] at h
    exact h.verts_eq.symm ▸ h
  | cons s r ih =>
    rw [applySteps_cons, isDecisionTree_node_iff] at h
    exact ih (h.2.1 _ (List.mem_append_right _ List.mem_cons_self)).2

/-- Helper: every step query in `l` appears in `(applySteps l cont).verts`. -/
theorem mem_verts_applySteps_of_mem [DecidableEq V] (l : List (SpineStep V)) (cont : SearchTree V)
    {s : SpineStep V} (hs : s ∈ l) : s.q ∈ (applySteps l cont).verts := by
  induction l with
  | nil => simp at hs
  | cons s' r ih =>
    rw [applySteps_cons, SearchTree.mem_verts_node_iff]
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact Or.inl rfl
    · exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, ih hs'⟩

private theorem cluster1Split_disj_adj [DecidableEq V] {T : SimpleGraph V} {a b : V}
    {M R : Finset V} (haR : a ∉ R) (hbR : b ∉ R) (hdisjMR : Disjoint M R)
    (hno_edge_MR : ∀ u ∈ M, ∀ v ∈ R, ¬ T.Adj u v) (hno_edge_aR : ∀ v ∈ R, ¬ T.Adj a v) :
    Disjoint (insert a (insert b M)) R ∧
    (∀ u ∈ R, ∀ v ∈ insert a (insert b M), T.Adj u v → v = b) ∧
    insert a (insert b M) ∪ R = insert a (insert b (M ∪ R)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxR
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact haR hxR
    · rcases Finset.mem_insert.mp hx' with rfl | hxM
      · exact hbR hxR
      · exact Finset.disjoint_left.mp hdisjMR hxM hxR
  · intro u hu v hv hadj
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd hadj.symm (hno_edge_aR u hu)
    · rcases Finset.mem_insert.mp hv' with rfl | hvM
      · rfl
      · exact absurd hadj.symm (hno_edge_MR v hvM u hu)
  · ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private theorem validPlan1_cluster1Split_beforeB [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {w : V → ℕ} {W Δ hM hR : ℕ} {a b : V} {M R : Finset V}
    {rA rB rF : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB sR bR : Fin K → ℕ}
    {pM : Plan2 V K} {pR : Plan1 V K}
    (hT_M : IsSubtreeSet T (insert a (insert b M)))
    (hT_R : IsSubtreeSet T (insert b R))
    (hbM : b ∉ M) (haR : a ∉ R) (hbR : b ∉ R)
    (hdisjMR : Disjoint M R)
    (hno_edge_MR : ∀ u ∈ M, ∀ v ∈ R, ¬ T.Adj u v)
    (hno_edge_aR : ∀ v ∈ R, ¬ T.Adj a v)
    (hVM : ValidPlan2 T M a b pM) (hVR : ValidPlan1 T R b pR)
    (hCM : Plan2CostOK w W Δ hM a b rA rB rF forkW preS preB postAS postAB postBS postBB pM)
    (hCR : Plan1CostOK w W Δ hR b rB sR bR pR)
    (hbig_pre : ∀ r : Fin K, r < rF → pM.pre.big r = none ∨ pR.big r = none)
    (hm : pM.mode = .beforeB) :
    ValidPlan1 T (insert b (M ∪ R)) a (cluster1SplitPlan w Δ a b pM pR) := by
  obtain ⟨hpreM, hpAM, _, hmodeM, hdtM⟩ := validPlan2_iff.mp hVM
  obtain ⟨hrF, _, _, hpgt, hpbigF, _, _, _, _, hpAlt, _, hbigF, hmodeC⟩ :=
    plan2CostOK_iff.mp hCM
  obtain ⟨_, _, hRgt, hRbigB, _, _, _⟩ := plan1CostOK_iff.mp hCR
  obtain ⟨hVR_q, hVR_dt⟩ := validPlan1_iff.mp hVR
  subst hrF
  obtain ⟨hdisj_MR_main, hadj_R_main, hU_eq⟩ :=
    cluster1Split_disj_adj haR hbR hdisjMR hno_edge_MR hno_edge_aR
  simp only [hm] at hmodeM hmodeC hdtM
  obtain ⟨_, _⟩ := hmodeM
  obtain ⟨hrFB, _, hwB, _⟩ := hmodeC
  subst hrFB
  have hall : (cluster1SplitPlan w Δ a b pM pR).allSteps =
      (Plan1.merge pM.pre pR).allSteps ++ [⟨b, pM.postB.after ++ pR.after⟩] ++
        pM.postA.allSteps := by
    have h := allSteps_splice_around pM.rFork (decide (Δ ≤ w b)) pM.pre pR pM.postA
      ⟨b, pM.postB.after ++ pR.after⟩ hpgt hRgt hpbigF hRbigB hpAlt
      (fun hdb ↦ by
        have hle : Δ ≤ w b := by simpa using hdb
        exact ⟨(hbigF (hwB ▸ hle)).1, (hbigF (hwB ▸ hle)).2.1⟩)
    by_cases hwb : w b < Δ
    · have hdec : decide (Δ ≤ w b) = false := decide_eq_false (not_le.mpr hwb)
      simpa [cluster1SplitPlan, hm, hwb, hdec] using h
    · have hdec : decide (Δ ≤ w b) = true := decide_eq_true (not_lt.mp hwb)
      simpa [cluster1SplitPlan, hm, hwb, hdec] using h
  have hint := interleaves_prefix_merge pM.rFork pM.pre pR hpgt hRgt hpbigF hRbigB hbig_pre
  have hsM_ne : ∀ st ∈ pM.pre.allSteps, st.q ≠ b := fun st hst h ↦ hbM (h ▸ hpreM st hst)
  have hb_cont : b ∈ (SearchTree.node b (pM.postB.after ++ [pM.postA.compile a])).verts :=
    SearchTree.root_mem_verts _
  have hdtM' : IsDecisionTree T (insert a (insert b M))
      (applySteps pM.pre.allSteps (.node b (pM.postB.after ++ [pM.postA.compile a]))) := by
    simpa [Plan2.compile_eq, hm] using hdtM
  have hVR_sp : ValidSpine1 T R b (pR.allSteps ++ []) pR.after := by
    rw [List.append_nil]; exact validSpine1_iff.mpr ⟨hVR_q, hVR_dt⟩
  obtain ⟨C_suf, hCsuf_sub, _, hVsuf, hbuild⟩ :=
    isDecisionTree_interleavePrefix hT_M hT_R hdisj_MR_main hadj_R_main hint
      hdtM' hb_cont hsM_ne hVR_sp
  have hcont_dt : IsDecisionTree T
      ((SearchTree.node b (pM.postB.after ++ [pM.postA.compile a])).verts ∪ C_suf)
      (.node b ((pM.postB.after ++ pR.after) ++ [pM.postA.compile a])) := by
    have hcont_orig := isDecisionTree_cont_of_applySteps pM.pre.allSteps hdtM'
    have hsub_M : (SearchTree.node b (pM.postB.after ++ [pM.postA.compile a])).verts ⊆
        insert a (insert b M) :=
      hdtM'.verts_eq ▸ subset_verts_applySteps pM.pre.allSteps _
    have hatt := isDecisionTree_attachAtBoundary hb_cont
      (hdisj_MR_main.mono hsub_M hCsuf_sub)
      (fun u hu v hv ↦ hadj_R_main u (hCsuf_sub hu) v (hsub_M hv)) hcont_orig hVsuf
    rw [isDecisionTree_node_iff] at hatt ⊢
    obtain ⟨hb1, hch, hnd, hcov⟩ := hatt
    refine ⟨hb1, ?_, ?_, ?_⟩
    · intro d hd
      apply hch d
      simp only [List.mem_append, List.mem_singleton] at hd ⊢
      rcases hd with (h1 | h2) | rfl
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
      · exact Or.inl (Or.inr rfl)
    · simp only [List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton,
        List.mem_append, List.mem_singleton, true_and] at hnd ⊢
      refine ⟨⟨hnd.1.1, hnd.2.1, fun x hx y hy ↦ hnd.2.2 x (Or.inl hx) y hy⟩, fun x hx y hy ↦ ?_⟩
      subst hy
      rcases hx with hx1 | hx2
      · exact hnd.1.2 x hx1 _ rfl
      · exact Ne.symm (hnd.2.2 _ (Or.inr rfl) x hx2)
    · intro K hK
      obtain ⟨d, hd, hdv⟩ := hcov K hK
      refine ⟨d, ?_, hdv⟩
      simp only [List.mem_append, List.mem_singleton] at hd ⊢
      rcases hd with (h1 | rfl) | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h2)
  refine validPlan1_iff.mpr ⟨?_, ?_⟩
  · intro st hst
    rw [hall] at hst
    simp only [List.mem_append, List.mem_singleton] at hst
    rcases hst with (h1 | rfl) | h2
    · rcases hint.mem_or st h1 with hM' | hR'
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpreM st hM'))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hVR_q st hR'))
    · exact Finset.mem_insert_self b (M ∪ R)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpAM st h2))
  · rw [Plan1.compile_eq, hall, applySteps_append, applySteps_append, applySteps_cons,
      applySteps_nil, ← hU_eq]
    have hcl_aft : (cluster1SplitPlan w Δ a b pM pR).after = pM.postA.after := by
      simp [cluster1SplitPlan, hm]
    rw [hcl_aft]
    exact hbuild _ hcont_dt

private theorem validPlan1_cluster1Split_splitInC [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {w : V → ℕ} {W Δ hM : ℕ} {a b : V} {M R : Finset V}
    {rA rB rF : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB : Fin K → ℕ}
    {pM : Plan2 V K} {pR : Plan1 V K}
    (hT_M : IsSubtreeSet T (insert a (insert b M)))
    (hT_R : IsSubtreeSet T (insert b R))
    (hbM : b ∉ M) (haR : a ∉ R) (hbR : b ∉ R)
    (hdisjMR : Disjoint M R)
    (hno_edge_MR : ∀ u ∈ M, ∀ v ∈ R, ¬ T.Adj u v)
    (hno_edge_aR : ∀ v ∈ R, ¬ T.Adj a v)
    (hVM : ValidPlan2 T M a b pM) (hVR : ValidPlan1 T R b pR)
    (hCM : Plan2CostOK w W Δ hM a b rA rB rF forkW preS preB postAS postAB postBS postBB pM)
    (hbig_pre : ∀ r : Fin K, r < rF → pM.pre.big r = none ∨ pR.big r = none)
    (hbig_post : ∀ r : Fin K, rF ≤ r → pM.postB.big r = none ∨ pR.big r = none)
    (hm : pM.mode = .splitInC) :
    ValidPlan1 T (insert b (M ∪ R)) a (cluster1SplitPlan w Δ a b pM pR) := by
  obtain ⟨hpreM, hpAM, hpBM, hmodeM, hdtM⟩ := validPlan2_iff.mp hVM
  obtain ⟨hrF, _, _, hpgt, hpbigF, _, _, _, _, hpAlt, hpBlt, hbigF, hmodeC⟩ :=
    plan2CostOK_iff.mp hCM
  obtain ⟨hVR_q, hVR_dt⟩ := validPlan1_iff.mp hVR
  subst hrF
  obtain ⟨hdisj_MR_main, hadj_R_main, hU_eq⟩ :=
    cluster1Split_disj_adj haR hbR hdisjMR hno_edge_MR hno_edge_aR
  simp only [hm] at hmodeM hmodeC hdtM
  obtain ⟨st, hst, hstM⟩ := hmodeM
  obtain ⟨_, _, st', hst', hwF, _⟩ := hmodeC
  rw [hst] at hst'; cases hst'
  set isBig : Bool := decide (Δ ≤ w st.q)
  set pR_pre := pR.prefixSmall pM.rFork isBig
  set pR_suf := pR.suffixFrom pM.rFork isBig
  set T_b := (Plan1.merge pM.postB pR_suf).compile b
  set forkStep' : SpineStep V := ⟨st.q, st.offSpine ++ [T_b]⟩
  have hpR_pre_gt : ∀ r : Fin K, pM.rFork < r → pR_pre.small r = [] ∧ pR_pre.big r = none := by
    intro r hr
    simp [pR_pre, Plan1.prefixSmall_small, Plan1.prefixSmall_big,
      not_lt.mpr (le_of_lt hr), ne_of_gt hr]
  have hpR_pre_big : pR_pre.big pM.rFork = none := by simp [pR_pre, Plan1.prefixSmall_big]
  have hall : (cluster1SplitPlan w Δ a b pM pR).allSteps =
      (Plan1.merge pM.pre pR_pre).allSteps ++ [forkStep'] ++ pM.postA.allSteps := by
    have h := allSteps_splice_around pM.rFork isBig pM.pre pR_pre pM.postA forkStep'
      hpgt hpR_pre_gt hpbigF hpR_pre_big hpAlt
      (fun hdb ↦ ⟨(hbigF (by
        have : Δ ≤ w st.q := by simpa [isBig] using hdb
        omega)).1, (hbigF (by
        have : Δ ≤ w st.q := by simpa [isBig] using hdb
        omega)).2.1⟩)
    have heq_plan : cluster1SplitPlan w Δ a b pM pR =
        { small := fun r ↦
            if r < pM.rFork then pM.pre.small r ++ pR_pre.small r
            else if r = pM.rFork then
              if !isBig then pM.pre.small pM.rFork ++ pR_pre.small pM.rFork ++
                [forkStep'] ++ pM.postA.small pM.rFork
              else pM.pre.small pM.rFork ++ pR_pre.small pM.rFork
            else pM.postA.small r
          big := fun r ↦
            if r < pM.rFork then
              (match pM.pre.big r with | some s => some s | none => pR_pre.big r)
            else if r = pM.rFork then
              if !isBig then pM.postA.big pM.rFork else some forkStep'
            else pM.postA.big r
          after := pM.postA.after } := by
      unfold cluster1SplitPlan
      simp only [hm, hst]
      congr 1
      funext r
      by_cases hlt : r < pM.rFork
      · simp [hlt, isBig, pR_pre]
      · by_cases heq : r = pM.rFork
        · subst heq
          cases hb : isBig with
          | false =>
            have h0 : (pR.prefixSmall pM.rFork false).small pM.rFork = [] := by
              simp [Plan1.prefixSmall_small]
            simp only [lt_irrefl, ↓reduceIte, hb, Bool.not_false, isBig, pR_pre, pR_suf,
              T_b, forkStep', h0, List.append_nil]
          | true =>
            simp only [lt_irrefl, ↓reduceIte, hb, Bool.not_true, Bool.false_eq_true,
              isBig, pR_pre]
        · simp [hlt, heq]
    rw [heq_plan]
    exact h
  have hint := interleaves_prefix_merge pM.rFork pM.pre pR_pre hpgt hpR_pre_gt hpbigF hpR_pre_big
    (fun r hr ↦ by
      rcases hbig_pre r hr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simp [pR_pre, Plan1.prefixSmall_big, hr, h2]))
  have hsM_ne : ∀ s ∈ pM.pre.allSteps, s.q ≠ b := fun s hs h ↦ hbM (h ▸ hpreM s hs)
  have hb_in_pb : b ∈ (pM.postB.compile b).verts :=
    subset_verts_applySteps pM.postB.allSteps _ (SearchTree.root_mem_verts _)
  have hb_cont : b ∈ (SearchTree.node st.q
      (st.offSpine ++ [pM.postA.compile a, pM.postB.compile b])).verts := by
    rw [SearchTree.mem_verts_node_iff]
    exact Or.inr ⟨pM.postB.compile b,
      List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hb_in_pb⟩
  have hsplitR : pR.allSteps = pR_pre.allSteps ++ pR_suf.allSteps :=
    Plan1.allSteps_eq_prefix_append_suffix pR pM.rFork isBig
  have hdtM' : IsDecisionTree T (insert a (insert b M))
      (applySteps pM.pre.allSteps
        (.node st.q (st.offSpine ++ [pM.postA.compile a, pM.postB.compile b]))) := by
    simpa [Plan2.compile_eq, hm, hst] using hdtM
  have hVR_sp : ValidSpine1 T R b (pR_pre.allSteps ++ pR_suf.allSteps) pR.after := by
    rw [← hsplitR]; exact validSpine1_iff.mpr ⟨hVR_q, hVR_dt⟩
  obtain ⟨C_suf, hCsuf_sub, hT_suf, hVsuf, hbuild⟩ :=
    isDecisionTree_interleavePrefix hT_M hT_R hdisj_MR_main hadj_R_main hint
      hdtM' hb_cont hsM_ne hVR_sp
  have hcont_orig := isDecisionTree_cont_of_applySteps pM.pre.allSteps hdtM'
  have hsub_M : (SearchTree.node st.q
      (st.offSpine ++ [pM.postA.compile a, pM.postB.compile b])).verts ⊆
      insert a (insert b M) :=
    hdtM'.verts_eq ▸ subset_verts_applySteps pM.pre.allSteps _
  have hpb_ch := (isDecisionTree_node_iff.mp hcont_orig).2.1 (pM.postB.compile b)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set C_pb := (pM.postB.compile b).verts.erase b
  have hpb_ins : insert b C_pb = (pM.postB.compile b).verts := Finset.insert_erase hb_in_pb
  have hT_pb : IsSubtreeSet T (insert b C_pb) := hpb_ins ▸ isSubtreeSet_of_mem_compSets hpb_ch.1
  have hpb_sub_M : C_pb ⊆ M := by
    intro x hx
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hx_in : x ∈ insert a (insert b M) := hsub_M (by
      rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨pM.postB.compile b,
        List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Finset.mem_of_mem_erase hx⟩)
    have hxa : x ≠ a := by
      intro hxa'
      rw [hxa'] at hx
      have ha_in_pa : a ∈ (pM.postA.compile a).verts :=
        subset_verts_applySteps pM.postA.allSteps _ (SearchTree.root_mem_verts _)
      have hpa_ch := (isDecisionTree_node_iff.mp hcont_orig).2.1 (pM.postA.compile a)
        (List.mem_append_right _ List.mem_cons_self)
      have hnd := (isDecisionTree_node_iff.mp hcont_orig).2.2.1
      rw [List.map_append, List.map_cons, List.map_singleton, List.nodup_append,
        List.nodup_cons, List.mem_singleton] at hnd
      exact Finset.disjoint_left.mp
        (disjoint_of_mem_compSets hpa_ch.1 hpb_ch.1 hnd.2.1.1) ha_in_pa
        (Finset.mem_of_mem_erase hx)
    rcases Finset.mem_insert.mp hx_in with h | h
    · exact absurd h hxa
    · exact (Finset.mem_insert.mp h).resolve_left hxb
  have hVpb : ValidPlan1 T C_pb b pM.postB := validPlan1_iff.mpr
    ⟨fun s hs ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hbM (h ▸ hpBM s hs), mem_verts_applySteps_of_mem pM.postB.allSteps _ hs⟩,
     hpb_ins.symm ▸ hpb_ch.2⟩
  have hTb_dt : IsDecisionTree T ((pM.postB.compile b).verts ∪ C_suf) T_b := by
    have hU_pb : insert b (C_pb ∪ C_suf) = (pM.postB.compile b).verts ∪ C_suf := by
      rw [← hpb_ins]; ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    rw [← hU_pb]
    have hVsuf_plan : ValidPlan1 T C_suf b pR_suf := by
      refine validPlan1_iff.mpr ?_
      have haft_eq : pR_suf.after = pR.after := rfl
      rw [Plan1.compile_eq, haft_eq]
      exact validSpine1_iff.mp hVsuf
    exact (validPlan1_iff.mp (validPlan1_merge hT_pb hT_suf (hdisjMR.mono hpb_sub_M hCsuf_sub)
      (Finset.notMem_erase b _) (fun h ↦ hbR (hCsuf_sub h))
      (fun u hu v hv ↦ hno_edge_MR u (hpb_sub_M hu) v (hCsuf_sub hv))
      (fun r ↦ by
        by_cases hlt : r < pM.rFork
        · exact Or.inl (hpBlt r hlt).2
        · rcases hbig_post r (not_lt.mp hlt) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by simp [pR_suf, Plan1.suffixFrom_big, h2]))
      hVpb hVsuf_plan)).2
  have hls : st.offSpine ++ [pM.postA.compile a, pM.postB.compile b] =
      (st.offSpine ++ [pM.postA.compile a]) ++ [pM.postB.compile b] := by simp
  have hcont_orig' : IsDecisionTree T
      (SearchTree.node st.q
        (st.offSpine ++ [pM.postA.compile a, pM.postB.compile b])).verts
      (.node st.q ((st.offSpine ++ [pM.postA.compile a]) ++ [pM.postB.compile b])) := by
    rwa [← hls]
  have hrep := isDecisionTree_replaceChildAtBoundary hT_suf hb_cont (fun h ↦ hbM (h ▸ hstM))
    (hdisj_MR_main.mono hsub_M hCsuf_sub)
    (fun u hu v hv ↦ hadj_R_main u (hCsuf_sub hu) v (hsub_M hv))
    hcont_orig' hb_in_pb hTb_dt
  have hcont_dt : IsDecisionTree T
      ((SearchTree.node st.q (st.offSpine ++ [pM.postA.compile a, pM.postB.compile b])).verts ∪
        C_suf)
      (.node st.q ((st.offSpine ++ [T_b]) ++ [pM.postA.compile a])) := by
    rw [isDecisionTree_node_iff] at hrep ⊢
    obtain ⟨hq1, hch, hnd, hcov⟩ := hrep
    refine ⟨hq1, ?_, ?_, ?_⟩
    · intro d hd
      apply hch d
      simp only [List.mem_append, List.mem_singleton] at hd ⊢
      rcases hd with (h1 | rfl) | rfl
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl)
    · simp only [List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton,
        List.mem_append, List.mem_singleton, true_and] at hnd ⊢
      refine ⟨⟨hnd.1.1, fun x hx y hy ↦ by subst hy; exact hnd.2 x (Or.inl hx) _ rfl⟩,
        fun x hx y hy ↦ ?_⟩
      subst hy
      rcases hx with hx1 | hx2
      · exact hnd.1.2 x hx1 _ rfl
      · subst hx2; exact Ne.symm (hnd.2 _ (Or.inr rfl) _ rfl)
    · intro K hK
      obtain ⟨d, hd, hdv⟩ := hcov K hK
      refine ⟨d, ?_, hdv⟩
      simp only [List.mem_append, List.mem_singleton] at hd ⊢
      rcases hd with (h1 | rfl) | rfl
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl)
  refine validPlan1_iff.mpr ⟨?_, ?_⟩
  · intro s hs
    rw [hall] at hs
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with (h1 | rfl) | h2
    · rcases hint.mem_or s h1 with hM' | hR'
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpreM s hM'))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (hVR_q s (hsplitR ▸ List.mem_append_left _ hR')))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hstM)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpAM s h2))
  · rw [Plan1.compile_eq, hall, applySteps_append, applySteps_append, applySteps_cons,
      applySteps_nil, ← hU_eq]
    have hcl_aft : (cluster1SplitPlan w Δ a b pM pR).after = pM.postA.after := by
      simp [cluster1SplitPlan, hm, hst]
    rw [hcl_aft]
    exact hbuild _ hcont_dt

private theorem validPlan1_cluster1Split_beforeA [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {w : V → ℕ} {W Δ hM : ℕ} {a b : V} {M R : Finset V}
    {rA rB rF : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB : Fin K → ℕ}
    {pM : Plan2 V K} {pR : Plan1 V K}
    (hT_M : IsSubtreeSet T (insert a (insert b M)))
    (hT_R : IsSubtreeSet T (insert b R))
    (hab : a ≠ b) (hbM : b ∉ M) (haR : a ∉ R) (hbR : b ∉ R)
    (hdisjMR : Disjoint M R)
    (hno_edge_MR : ∀ u ∈ M, ∀ v ∈ R, ¬ T.Adj u v)
    (hno_edge_aR : ∀ v ∈ R, ¬ T.Adj a v)
    (hVM : ValidPlan2 T M a b pM) (hVR : ValidPlan1 T R b pR)
    (hCM : Plan2CostOK w W Δ hM a b rA rB rF forkW preS preB postAS postAB postBS postBB pM)
    (hbig_pre : ∀ r : Fin K, r < rF → pM.pre.big r = none ∨ pR.big r = none)
    (hbig_post : ∀ r : Fin K, rF ≤ r → pM.postB.big r = none ∨ pR.big r = none)
    (hm : pM.mode = .beforeA) :
    ValidPlan1 T (insert b (M ∪ R)) a (cluster1SplitPlan w Δ a b pM pR) := by
  obtain ⟨hpreM, _, hpBM, hmodeM, hdtM⟩ := validPlan2_iff.mp hVM
  obtain ⟨hrF, _, _, hpgt, hpbigF, _, _, _, _, _, hpBlt, _, hmodeC⟩ :=
    plan2CostOK_iff.mp hCM
  obtain ⟨hVR_q, hVR_dt⟩ := validPlan1_iff.mp hVR
  subst hrF
  obtain ⟨hdisj_MR_main, hadj_R_main, hU_eq⟩ :=
    cluster1Split_disj_adj haR hbR hdisjMR hno_edge_MR hno_edge_aR
  simp only [hm] at hmodeM hmodeC hdtM
  obtain ⟨_, _⟩ := hmodeM
  obtain ⟨hrFA, _, _, _⟩ := hmodeC
  subst hrFA
  set isBig : Bool := decide (Δ ≤ w a)
  set pR_pre := pR.prefixSmall pM.rFork isBig
  set pR_suf := pR.suffixFrom pM.rFork isBig
  set T_after := (Plan1.merge pM.postB pR_suf).compile b
  have hpR_pre_gt : ∀ r : Fin K, pM.rFork < r → pR_pre.small r = [] ∧ pR_pre.big r = none := by
    intro r hr
    simp [pR_pre, Plan1.prefixSmall_small, Plan1.prefixSmall_big,
      not_lt.mpr (le_of_lt hr), ne_of_gt hr]
  have hpR_pre_big : pR_pre.big pM.rFork = none := by simp [pR_pre, Plan1.prefixSmall_big]
  have hall : (cluster1SplitPlan w Δ a b pM pR).allSteps =
      (Plan1.merge pM.pre pR_pre).allSteps := by
    rw [Plan1.allSteps_eq, Plan1.allSteps_eq]
    unfold cluster1SplitPlan
    simp only [hm, Plan1.merge_small, Plan1.merge_big]
    apply List.flatMap_congr; intro r _
    rcases lt_trichotomy r pM.rFork with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, isBig, pR_pre]; cases pM.pre.big r <;> rfl
    · simp [hpbigF, hpR_pre_big, isBig, pR_pre]
    · simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, (hpgt r hgt).1, (hpgt r hgt).2,
        (hpR_pre_gt r hgt).1, (hpR_pre_gt r hgt).2, isBig, pR_pre]
  have hint := interleaves_prefix_merge pM.rFork pM.pre pR_pre hpgt hpR_pre_gt hpbigF hpR_pre_big
    (fun r hr ↦ by
      rcases hbig_pre r hr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simp [pR_pre, Plan1.prefixSmall_big, hr, h2]))
  have hsM_ne : ∀ s ∈ pM.pre.allSteps, s.q ≠ b := fun s hs h ↦ hbM (h ▸ hpreM s hs)
  have hb_in_pb : b ∈ (pM.postB.compile b).verts :=
    subset_verts_applySteps pM.postB.allSteps _ (SearchTree.root_mem_verts _)
  have hb_cont : b ∈ (SearchTree.node a (pM.postA.after ++ [pM.postB.compile b])).verts := by
    rw [SearchTree.mem_verts_node_iff]
    exact Or.inr ⟨pM.postB.compile b, List.mem_append_right _ List.mem_cons_self, hb_in_pb⟩
  have hsplitR : pR.allSteps = pR_pre.allSteps ++ pR_suf.allSteps :=
    Plan1.allSteps_eq_prefix_append_suffix pR pM.rFork isBig
  have hdtM' : IsDecisionTree T (insert a (insert b M))
      (applySteps pM.pre.allSteps (.node a (pM.postA.after ++ [pM.postB.compile b]))) := by
    simpa [Plan2.compile_eq, hm] using hdtM
  have hVR_sp : ValidSpine1 T R b (pR_pre.allSteps ++ pR_suf.allSteps) pR.after := by
    rw [← hsplitR]; exact validSpine1_iff.mpr ⟨hVR_q, hVR_dt⟩
  obtain ⟨C_suf, hCsuf_sub, hT_suf, hVsuf, hbuild⟩ :=
    isDecisionTree_interleavePrefix hT_M hT_R hdisj_MR_main hadj_R_main hint
      hdtM' hb_cont hsM_ne hVR_sp
  have hcont_orig := isDecisionTree_cont_of_applySteps pM.pre.allSteps hdtM'
  have hsub_M : (SearchTree.node a (pM.postA.after ++ [pM.postB.compile b])).verts ⊆
      insert a (insert b M) :=
    hdtM'.verts_eq ▸ subset_verts_applySteps pM.pre.allSteps _
  have hpb_ch := (isDecisionTree_node_iff.mp hcont_orig).2.1 (pM.postB.compile b)
    (List.mem_append_right _ List.mem_cons_self)
  set C_pb := (pM.postB.compile b).verts.erase b
  have hpb_ins : insert b C_pb = (pM.postB.compile b).verts := Finset.insert_erase hb_in_pb
  have hT_pb : IsSubtreeSet T (insert b C_pb) := hpb_ins ▸ isSubtreeSet_of_mem_compSets hpb_ch.1
  have hpb_sub_M : C_pb ⊆ M := by
    intro x hx
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp
      (subset_of_mem_compSets hpb_ch.1 (Finset.mem_of_mem_erase hx))).1
    have hx_in : x ∈ insert a (insert b M) := hsub_M (by
      rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨pM.postB.compile b, List.mem_append_right _ List.mem_cons_self,
        Finset.mem_of_mem_erase hx⟩)
    rcases Finset.mem_insert.mp hx_in with h | h
    · exact absurd h hxa
    · exact (Finset.mem_insert.mp h).resolve_left hxb
  have hVpb : ValidPlan1 T C_pb b pM.postB := validPlan1_iff.mpr
    ⟨fun s hs ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hbM (h ▸ hpBM s hs), mem_verts_applySteps_of_mem pM.postB.allSteps _ hs⟩,
     hpb_ins.symm ▸ hpb_ch.2⟩
  have hTb_dt : IsDecisionTree T ((pM.postB.compile b).verts ∪ C_suf) T_after := by
    have hU_pb : insert b (C_pb ∪ C_suf) = (pM.postB.compile b).verts ∪ C_suf := by
      rw [← hpb_ins]; ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    rw [← hU_pb]
    have hVsuf_plan : ValidPlan1 T C_suf b pR_suf := by
      refine validPlan1_iff.mpr ?_
      have haft_eq : pR_suf.after = pR.after := rfl
      rw [Plan1.compile_eq, haft_eq]
      exact validSpine1_iff.mp hVsuf
    exact (validPlan1_iff.mp (validPlan1_merge hT_pb hT_suf (hdisjMR.mono hpb_sub_M hCsuf_sub)
      (Finset.notMem_erase b _) (fun h ↦ hbR (hCsuf_sub h))
      (fun u hu v hv ↦ hno_edge_MR u (hpb_sub_M hu) v (hCsuf_sub hv))
      (fun r ↦ by
        by_cases hlt : r < pM.rFork
        · exact Or.inl (hpBlt r hlt).2
        · rcases hbig_post r (not_lt.mp hlt) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by simp [pR_suf, Plan1.suffixFrom_big, h2]))
      hVpb hVsuf_plan)).2
  have hrep := isDecisionTree_replaceChildAtBoundary hT_suf hb_cont hab
    (hdisj_MR_main.mono hsub_M hCsuf_sub)
    (fun u hu v hv ↦ hadj_R_main u (hCsuf_sub hu) v (hsub_M hv))
    hcont_orig hb_in_pb hTb_dt
  refine validPlan1_iff.mpr ⟨?_, ?_⟩
  · intro s hs
    rw [hall] at hs
    rcases hint.mem_or s hs with hM' | hR'
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hpreM s hM'))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (hVR_q s (hsplitR ▸ List.mem_append_left _ hR')))
  · rw [Plan1.compile_eq, hall, ← hU_eq]
    have hcl_aft : (cluster1SplitPlan w Δ a b pM pR).after = pM.postA.after ++ [T_after] := by
      simp [cluster1SplitPlan, hm, isBig, pR_suf, T_after]
    rw [hcl_aft]
    exact hbuild _ hrep

/-- Structural validity of `cluster1SplitPlan` across all 3 modes of `pM`! -/
theorem validPlan1_cluster1Split [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {w : V → ℕ} {W Δ hM hR : ℕ} {a b : V} {M R : Finset V}
    {rA rB rF : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB sR bR : Fin K → ℕ}
    {pM : Plan2 V K} {pR : Plan1 V K}
    (hT_M : IsSubtreeSet T (insert a (insert b M)))
    (hT_R : IsSubtreeSet T (insert b R))
    (hab : a ≠ b) (hbM : b ∉ M) (haR : a ∉ R) (hbR : b ∉ R)
    (hdisjMR : Disjoint M R)
    (hno_edge_MR : ∀ u ∈ M, ∀ v ∈ R, ¬ T.Adj u v)
    (hno_edge_aR : ∀ v ∈ R, ¬ T.Adj a v)
    (hVM : ValidPlan2 T M a b pM) (hVR : ValidPlan1 T R b pR)
    (hCM : Plan2CostOK w W Δ hM a b rA rB rF forkW preS preB postAS postAB postBS postBB pM)
    (hCR : Plan1CostOK w W Δ hR b rB sR bR pR)
    (hbig_pre : ∀ r : Fin K, r < rF → pM.pre.big r = none ∨ pR.big r = none)
    (hbig_post : ∀ r : Fin K, rF ≤ r → pM.postB.big r = none ∨ pR.big r = none) :
    ValidPlan1 T (insert b (M ∪ R)) a (cluster1SplitPlan w Δ a b pM pR) := by
  cases hm : pM.mode with
  | beforeB =>
    exact validPlan1_cluster1Split_beforeB hT_M hT_R hbM haR hbR hdisjMR hno_edge_MR
      hno_edge_aR hVM hVR hCM hCR hbig_pre hm
  | splitInC =>
    exact validPlan1_cluster1Split_splitInC hT_M hT_R hbM haR hbR hdisjMR hno_edge_MR
      hno_edge_aR hVM hVR hCM hbig_pre hbig_post hm
  | beforeA =>
    exact validPlan1_cluster1Split_beforeA hT_M hT_R hab hbM haR hbR hdisjMR hno_edge_MR
      hno_edge_aR hVM hVR hCM hbig_pre hbig_post hm

end SplitCombinators

end Papers.arxiv_2504_17887
