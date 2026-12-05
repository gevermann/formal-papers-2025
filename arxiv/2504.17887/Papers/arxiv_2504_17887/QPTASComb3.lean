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

public import Papers.arxiv_2504_17887.QPTASComb2

import Mathlib.Tactic.Linarith

/-!
# Left-First and Right-First 2-Boundary Split Combinators

Provides `cluster2SplitPlan_leftFirst` (when the first queried vertex on `P(a, b)` lies in
`P(a, m) \ {m}`) and its symmetric counterpart `cluster2SplitPlan_rightFirst` via `Plan2.swap`,
together with structural validity (`ValidPlan2`) and `+ 4 * Δ` slack preservation (`Plan2CostOK`).

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section LeftRightFirstCombinators

universe u

variable {V : Type u}

/-- Fork weight extractor for a `Plan2`. -/
@[expose] def Plan2.forkWeight {K : ℕ} (w : V → ℕ) (a b : V) (p : Plan2 V K) : ℕ :=
  match p.mode with
  | .beforeA => w a
  | .beforeB => w b
  | .splitInC => match p.forkStep with | some st => w st.q | none => 0

/-- 2-boundary split combinator B (`v_split ∈ P(a, m) \ {m}`, `pL.mode ∈ {.beforeA, .splitInC}`):
defers `pR` and `pS` past `rF := pL.rFork` and merges `(pL.postB, pS_suf, pR_suf)` into a single
1-boundary plan at `b` via `cluster1SplitPlan`. -/
@[expose] def cluster2SplitPlan_leftFirst {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b m : V)
    (pL pR : Plan2 V K) (pS : Plan1 V K) : Plan2 V K :=
  let rF := pL.rFork
  let isBig : Bool := decide (Δ ≤ pL.forkWeight w a m)
  let pS_pre := pS.prefixSmall rF isBig
  let pS_suf := pS.suffixFrom rF isBig
  let pR_pre := pR.pre.prefixSmall rF isBig
  let pR_suf : Plan2 V K := { pR with pre := pR.pre.suffixFrom rF isBig }
  ⟨pL.mode, rF, Plan1.merge (Plan1.merge pL.pre pS_pre) pR_pre, pL.forkStep, pL.postA,
    cluster1SplitPlan w Δ b m pR_suf.swap (Plan1.merge pL.postB pS_suf)⟩

/-- Helper: `Plan2.forkWeight` equals `forkW` under `Plan2CostOK`. -/
theorem Plan2.forkWeight_eq {K : ℕ} {w : V → ℕ} {W Δ h : ℕ} {a b : V}
    {rA rB rF : Fin K} {forkW : ℕ}
    {preS preB postAS postAB postBS postBB : Fin K → ℕ} {p : Plan2 V K}
    (hp : Plan2CostOK w W Δ h a b rA rB rF forkW preS preB postAS postAB postBS postBB p) :
    p.forkWeight w a b = forkW := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmode⟩ := plan2CostOK_iff.mp hp
  unfold Plan2.forkWeight
  cases hm : p.mode with
  | beforeA => simp only [hm] at hmode; exact hmode.2.2.1.symm
  | beforeB => simp only [hm] at hmode; exact hmode.2.2.1.symm
  | splitInC =>
    simp only [hm] at hmode
    obtain ⟨_, _, st, hst, hw, _⟩ := hmode
    simp [hst, hw]

/-- Explicit continuation tree of `p.compile a b` after `p.pre.allSteps`. -/
private def Plan2.cont {K : ℕ} (a b : V) (p : Plan2 V K) : SearchTree V :=
  match p.mode with
  | .beforeA => .node a (p.postA.after ++ [p.postB.compile b])
  | .beforeB => .node b (p.postB.after ++ [p.postA.compile a])
  | .splitInC =>
    match p.forkStep with
    | none => .node a []
    | some st => .node st.q (st.offSpine ++ [p.postA.compile a, p.postB.compile b])

private theorem Plan2.compile_eq_applySteps_cont [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {C : Finset V} {a b : V} {p : Plan2 V K} (hV : ValidPlan2 T C a b p) :
    p.compile a b = applySteps p.pre.allSteps (p.cont a b) := by
  obtain ⟨_, _, _, hmode, _⟩ := validPlan2_iff.mp hV
  rw [Plan2.compile_eq]; unfold Plan2.cont
  cases hm : p.mode with
  | beforeA => rfl
  | beforeB => rfl
  | splitInC =>
    simp only [hm] at hmode
    obtain ⟨st, hfs, _⟩ := hmode
    simp [hfs]

private theorem Plan2.mem_cont_verts [DecidableEq V] {K : ℕ} {T : SimpleGraph V} {C : Finset V}
    {a b : V} {p : Plan2 V K} (hV : ValidPlan2 T C a b p) :
    a ∈ (p.cont a b).verts ∧ b ∈ (p.cont a b).verts := by
  obtain ⟨_, _, _, hmode, _⟩ := validPlan2_iff.mp hV
  have ha_pa : a ∈ (p.postA.compile a).verts :=
    subset_verts_applySteps p.postA.allSteps _ (SearchTree.root_mem_verts _)
  have hb_pb : b ∈ (p.postB.compile b).verts :=
    subset_verts_applySteps p.postB.allSteps _ (SearchTree.root_mem_verts _)
  unfold Plan2.cont
  cases hm : p.mode with
  | beforeA =>
    refine ⟨SearchTree.root_mem_verts _, ?_⟩
    rw [SearchTree.mem_verts_node_iff]
    exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, hb_pb⟩
  | beforeB =>
    refine ⟨?_, SearchTree.root_mem_verts _⟩
    rw [SearchTree.mem_verts_node_iff]
    exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, ha_pa⟩
  | splitInC =>
    simp only [hm] at hmode
    obtain ⟨st, hfs, _⟩ := hmode
    simp only [hfs]
    constructor
    · rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, ha_pa⟩
    · rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hb_pb⟩

/-- Helper: validity of a `Plan2` after restricting its `pre` spine to `R_suf`. -/
private theorem validPlan2_of_suffixPre [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {R C_R_suf : Finset V} {m b : V} {pR : Plan2 V K} {r₀ : Fin K} {isBig : Bool}
    (hbm : b ≠ m) (hmR : m ∉ R) (hbR : b ∉ R)
    (hVR : ValidPlan2 T R m b pR)
    (hCRsuf_sub : C_R_suf ⊆ insert b R)
    (hdt_suf : IsDecisionTree T (insert m C_R_suf)
      (applySteps (pR.pre.suffixFrom r₀ isBig).allSteps (pR.cont m b))) :
    let R_suf := C_R_suf.erase b
    b ∈ C_R_suf ∧ insert b R_suf = C_R_suf ∧ R_suf ⊆ R ∧
    ValidPlan2 T R_suf m b { pR with pre := pR.pre.suffixFrom r₀ isBig } := by
  obtain ⟨hpreR, hpAR, hpBR, hmodeVR, _⟩ := validPlan2_iff.mp hVR
  have hmb := Plan2.mem_cont_verts hVR
  set pR_suf : Plan2 V K := { pR with pre := pR.pre.suffixFrom r₀ isBig }
  have hcomp_eq : pR_suf.compile m b = applySteps pR_suf.pre.allSteps (pR.cont m b) := by
    have hV' : pR.mode = .splitInC → ∃ st, pR.forkStep = some st := fun hm ↦ by
      simp only [hm] at hmodeVR; obtain ⟨st, hfs, _⟩ := hmodeVR; exact ⟨st, hfs⟩
    rw [Plan2.compile_eq]; dsimp only [pR_suf]; unfold Plan2.cont
    cases hrm : pR.mode with
    | beforeA => rfl
    | beforeB => rfl
    | splitInC => obtain ⟨st, hfs⟩ := hV' hrm; simp [hfs]
  have hb_CR : b ∈ C_R_suf := by
    have hb_in : b ∈ insert m C_R_suf :=
      hdt_suf.verts_eq ▸ subset_verts_applySteps pR_suf.pre.allSteps (pR.cont m b) hmb.2
    exact (Finset.mem_insert.mp hb_in).resolve_left hbm
  set R_suf := C_R_suf.erase b
  have hRsuf_ins : insert b R_suf = C_R_suf := Finset.insert_erase hb_CR
  have hRsuf_sub : R_suf ⊆ R := fun x hx ↦
    (Finset.mem_insert.mp (hCRsuf_sub (Finset.mem_of_mem_erase hx))).resolve_left
      (Finset.mem_erase.mp hx).1
  have hsplitR : pR.pre.allSteps =
      (pR.pre.prefixSmall r₀ isBig).allSteps ++ pR_suf.pre.allSteps :=
    Plan1.allSteps_eq_prefix_append_suffix pR.pre r₀ isBig
  have hmem_Rsuf : ∀ {x : V}, x ∈ R → x ∈ (applySteps pR_suf.pre.allSteps (pR.cont m b)).verts →
      x ∈ R_suf := by
    intro x hxR hxV
    rw [hdt_suf.verts_eq] at hxV
    exact Finset.mem_erase.mpr ⟨fun h ↦ hbR (h ▸ hxR),
      (Finset.mem_insert.mp hxV).resolve_left (fun h ↦ hmR (h ▸ hxR))⟩
  refine ⟨hb_CR, hRsuf_ins, hRsuf_sub, validPlan2_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro st hst
    exact hmem_Rsuf (hpreR st (hsplitR ▸ List.mem_append_right _ hst))
      (mem_verts_applySteps_of_mem pR_suf.pre.allSteps _ hst)
  · intro st hst
    refine hmem_Rsuf (hpAR st hst) (subset_verts_applySteps _ _ ?_)
    unfold Plan2.cont
    cases hrm : pR.mode with
    | beforeA =>
      simp only [hrm] at hmodeVR; rw [hmodeVR.2] at hst; simp at hst
    | beforeB =>
      rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self,
        mem_verts_applySteps_of_mem pR.postA.allSteps _ hst⟩
    | splitInC =>
      simp only [hrm] at hmodeVR; obtain ⟨stF, hfs, _⟩ := hmodeVR
      simp only [hfs, SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self,
        mem_verts_applySteps_of_mem pR.postA.allSteps _ hst⟩
  · intro st hst
    refine hmem_Rsuf (hpBR st hst) (subset_verts_applySteps _ _ ?_)
    unfold Plan2.cont
    cases hrm : pR.mode with
    | beforeB =>
      simp only [hrm] at hmodeVR; rw [hmodeVR.2] at hst; simp at hst
    | beforeA =>
      rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self,
        mem_verts_applySteps_of_mem pR.postB.allSteps _ hst⟩
    | splitInC =>
      simp only [hrm] at hmodeVR; obtain ⟨stF, hfs, _⟩ := hmodeVR
      simp only [hfs, SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
        mem_verts_applySteps_of_mem pR.postB.allSteps _ hst⟩
  · cases hrm : pR.mode with
    | beforeA => simpa [pR_suf, hrm] using hmodeVR
    | beforeB => simpa [pR_suf, hrm] using hmodeVR
    | splitInC =>
      simp only [pR_suf, hrm] at hmodeVR ⊢
      obtain ⟨stF, hfs, hstR⟩ := hmodeVR
      refine ⟨stF, hfs, hmem_Rsuf hstR (subset_verts_applySteps _ _ ?_)⟩
      simp only [Plan2.cont, hrm, hfs]
      exact SearchTree.root_mem_verts _
  · rwa [hcomp_eq, hRsuf_ins]

/-- Helper: extracts the root `qL` and non-`m` children `csL` of `pL.cont a m` when
`pL.mode ≠ .beforeB`, together with `C_pb ⊆ L`. -/
private theorem extract_leftFirst_cont [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {L : Finset V} {a m : V} {pL : Plan2 V K}
    (ham : a ≠ m) (hmL : m ∉ L) (hVL : ValidPlan2 T L a m pL) (hmodeL_ne : pL.mode ≠ .beforeB) :
    ∃ (qL : V) (csL : List (SearchTree V)),
      qL ≠ m ∧
      pL.compile a m = applySteps pL.pre.allSteps (.node qL (csL ++ [pL.postB.compile m])) ∧
      (∀ (b : V) (pre' : Plan1 V K) (postB' : Plan1 V K),
        Plan2.compile a b ⟨pL.mode, pL.rFork, pre', pL.forkStep, pL.postA, postB'⟩ =
          applySteps pre'.allSteps (.node qL (csL ++ [postB'.compile b]))) ∧
      (pL.postB.compile m).verts.erase m ⊆ L := by
  obtain ⟨_, _, _, hmodeVL, hdtL⟩ := validPlan2_iff.mp hVL
  cases hm : pL.mode with
  | beforeB => exact absurd hm hmodeL_ne
  | beforeA =>
    have hdtL' : IsDecisionTree T (insert a (insert m L))
        (applySteps pL.pre.allSteps (.node a (pL.postA.after ++ [pL.postB.compile m]))) := by
      simpa [Plan2.compile_eq, hm] using hdtL
    have hcont_o := isDecisionTree_cont_of_applySteps pL.pre.allSteps hdtL'
    have hsub_L : (SearchTree.node a (pL.postA.after ++ [pL.postB.compile m])).verts ⊆
        insert a (insert m L) := hdtL'.verts_eq ▸ subset_verts_applySteps pL.pre.allSteps _
    have hpb_ch := (isDecisionTree_node_iff.mp hcont_o).2.1 (pL.postB.compile m)
      (List.mem_append_right _ List.mem_cons_self)
    refine ⟨a, pL.postA.after, ham, by simp [Plan2.compile_eq, hm],
      fun b pre' postB' ↦ by simp only [Plan2.compile_eq], fun x hx ↦ ?_⟩
    have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp
      (subset_of_mem_compSets hpb_ch.1 (Finset.mem_of_mem_erase hx))).1
    have hx_in : x ∈ insert a (insert m L) := hsub_L (by
      rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, Finset.mem_of_mem_erase hx⟩)
    rcases Finset.mem_insert.mp hx_in with h | h
    · exact absurd h hxa
    · exact (Finset.mem_insert.mp h).resolve_left hxm
  | splitInC =>
    simp only [hm] at hmodeVL
    obtain ⟨st, hst, hstL⟩ := hmodeVL
    have hls : ∀ d : SearchTree V, st.offSpine ++ [pL.postA.compile a, d] =
        (st.offSpine ++ [pL.postA.compile a]) ++ [d] := fun _ ↦ by simp
    have hdtL' : IsDecisionTree T (insert a (insert m L))
        (applySteps pL.pre.allSteps
          (.node st.q ((st.offSpine ++ [pL.postA.compile a]) ++ [pL.postB.compile m]))) := by
      simp only [Plan2.compile_eq, hm, hst] at hdtL
      rwa [← hls]
    have hcont_o := isDecisionTree_cont_of_applySteps pL.pre.allSteps hdtL'
    have hsub_L : (SearchTree.node st.q
        ((st.offSpine ++ [pL.postA.compile a]) ++ [pL.postB.compile m])).verts ⊆
        insert a (insert m L) := hdtL'.verts_eq ▸ subset_verts_applySteps pL.pre.allSteps _
    have hpb_ch := (isDecisionTree_node_iff.mp hcont_o).2.1 (pL.postB.compile m)
      (List.mem_append_right _ List.mem_cons_self)
    refine ⟨st.q, st.offSpine ++ [pL.postA.compile a], fun h ↦ hmL (h ▸ hstL),
      by simp only [Plan2.compile_eq, hm, hst]; rw [hls],
      fun b pre' postB' ↦ by simp only [Plan2.compile_eq, hst]; rw [hls], fun x hx ↦ ?_⟩
    have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
    have hx_in : x ∈ insert a (insert m L) := hsub_L (by
      rw [SearchTree.mem_verts_node_iff]
      exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, Finset.mem_of_mem_erase hx⟩)
    have hxa : x ≠ a := by
      intro hxa'; rw [hxa'] at hx
      have ha_in : a ∈ (pL.postA.compile a).verts :=
        subset_verts_applySteps pL.postA.allSteps _ (SearchTree.root_mem_verts _)
      have hpa_ch := (isDecisionTree_node_iff.mp hcont_o).2.1 (pL.postA.compile a)
        (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      have hnd := (isDecisionTree_node_iff.mp hcont_o).2.2.1
      rw [List.map_append, List.map_singleton, List.nodup_append] at hnd
      have hne_v : (pL.postA.compile a).verts ≠ (pL.postB.compile m).verts :=
        hnd.2.2 _ (List.mem_map.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩)
          _ List.mem_cons_self
      exact Finset.disjoint_left.mp (disjoint_of_mem_compSets hpa_ch.1 hpb_ch.1 hne_v)
        ha_in (Finset.mem_of_mem_erase hx)
    rcases Finset.mem_insert.mp hx_in with h | h
    · exact absurd h hxa
    · exact (Finset.mem_insert.mp h).resolve_left hxm

/-- Step 1 of `validPlan2_cluster2Split_leftFirst`: interleaves `pL.pre` with `pS_pre` and merges
`pL.postB` with the surviving suffix `pS_suf` at boundary `m`. -/
private theorem leftFirst_step1 [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {w : V → ℕ} {W Δ hL : ℕ} {a m : V} {L S : Finset V}
    {rA rM rFL : Fin K} {forkWL : ℕ}
    {preSL preBL postASL postABL postBSL postBBL : Fin K → ℕ}
    {pL : Plan2 V K} {pS : Plan1 V K} {qL : V} {csL : List (SearchTree V)}
    (hT_L : IsSubtreeSet T (insert a (insert m L)))
    (hT_S : IsSubtreeSet T (insert m S))
    (hmL : m ∉ L) (haS : a ∉ S) (hmS : m ∉ S) (hdisjLS : Disjoint L S)
    (hno_LS : ∀ u ∈ L, ∀ v ∈ S, ¬ T.Adj u v) (hno_aS : ∀ v ∈ S, ¬ T.Adj a v)
    (hVL : ValidPlan2 T L a m pL) (hVS : ValidPlan1 T S m pS)
    (hCL : Plan2CostOK w W Δ hL a m rA rM rFL forkWL
      preSL preBL postASL postABL postBSL postBBL pL)
    (hqLm : qL ≠ m)
    (hcompL : pL.compile a m = applySteps pL.pre.allSteps (.node qL (csL ++ [pL.postB.compile m])))
    (hCpb_sub_L : (pL.postB.compile m).verts.erase m ⊆ L)
    (hbig_LS_pre : ∀ r : Fin K, r < rFL → pL.pre.big r = none ∨ pS.big r = none)
    (hbig_LS_post : ∀ r : Fin K, rFL ≤ r → pL.postB.big r = none ∨ pS.big r = none) :
    let isBig := decide (Δ ≤ pL.forkWeight w a m)
    let pS_pre := pS.prefixSmall pL.rFork isBig
    let pS_suf := pS.suffixFrom pL.rFork isBig
    let pLS_post := Plan1.merge pL.postB pS_suf
    let C_pb := (pL.postB.compile m).verts.erase m
    ∃ S_suf : Finset V,
      S_suf ⊆ S ∧
      Interleaves pL.pre.allSteps pS_pre.allSteps (pL.pre.merge pS_pre).allSteps ∧
      ValidPlan1 T (C_pb ∪ S_suf) m pLS_post ∧
      IsDecisionTree T (insert a (insert m L) ∪ S)
        (applySteps (pL.pre.merge pS_pre).allSteps (.node qL (csL ++ [pLS_post.compile m]))) := by
  obtain ⟨hpreL, _, hpBL, _, hdtL⟩ := validPlan2_iff.mp hVL
  obtain ⟨hVS_q, hVS_dt⟩ := validPlan1_iff.mp hVS
  obtain ⟨hrFL_eq, _, _, hLgt, hLbigF, _, _, _, _, _, hpBLlt, _, _⟩ := plan2CostOK_iff.mp hCL
  subst hrFL_eq
  set isBig : Bool := decide (Δ ≤ pL.forkWeight w a m)
  set pS_pre := pS.prefixSmall pL.rFork isBig
  set pS_suf := pS.suffixFrom pL.rFork isBig
  set pLS_post := Plan1.merge pL.postB pS_suf
  set contL : SearchTree V := .node qL (csL ++ [pL.postB.compile m])
  have hdtL' : IsDecisionTree T (insert a (insert m L)) (applySteps pL.pre.allSteps contL) :=
    hcompL ▸ hdtL
  have hm_pb : m ∈ (pL.postB.compile m).verts :=
    subset_verts_applySteps pL.postB.allSteps _ (SearchTree.root_mem_verts _)
  have hm_contL : m ∈ contL.verts := by
    rw [SearchTree.mem_verts_node_iff]
    exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, hm_pb⟩
  have hpS_pre_gt : ∀ r : Fin K, pL.rFork < r → pS_pre.small r = [] ∧ pS_pre.big r = none := by
    intro r hr
    simp [pS_pre, Plan1.prefixSmall_small, Plan1.prefixSmall_big,
      not_lt.mpr (le_of_lt hr), ne_of_gt hr]
  have hpS_pre_big : pS_pre.big pL.rFork = none := by simp [pS_pre, Plan1.prefixSmall_big]
  have hintLS := interleaves_prefix_merge pL.rFork pL.pre pS_pre hLgt hpS_pre_gt hLbigF hpS_pre_big
    (fun r hr ↦ by
      rcases hbig_LS_pre r hr with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simp [pS_pre, Plan1.prefixSmall_big, hr, h2]))
  have hdisj_L_S : Disjoint (insert a (insert m L)) S := by
    rw [Finset.disjoint_left]; intro x hx1 hxS
    rcases Finset.mem_insert.mp hx1 with hxa | hx1'
    · exact haS (hxa ▸ hxS)
    · rcases Finset.mem_insert.mp hx1' with hxm | hxL
      · exact hmS (hxm ▸ hxS)
      · exact Finset.disjoint_left.mp hdisjLS hxL hxS
  have hadj_S_L : ∀ u ∈ S, ∀ v ∈ insert a (insert m L), T.Adj u v → v = m := by
    intro u hu v hv hadj
    rcases Finset.mem_insert.mp hv with hva | hv'
    · exact absurd (hva ▸ hadj).symm (hno_aS u hu)
    · rcases Finset.mem_insert.mp hv' with hvm | hvL
      · exact hvm
      · exact absurd hadj.symm (hno_LS v hvL u hu)
  have hsplitS : pS.allSteps = pS_pre.allSteps ++ pS_suf.allSteps :=
    Plan1.allSteps_eq_prefix_append_suffix pS pL.rFork isBig
  have hS_sp : ValidSpine1 T S m (pS_pre.allSteps ++ pS_suf.allSteps) pS.after := by
    rw [← hsplitS]; exact validSpine1_iff.mpr ⟨hVS_q, hVS_dt⟩
  obtain ⟨S_suf, hSsuf_sub, hT_Ssuf, hVS_suf, hbuild₁⟩ :=
    isDecisionTree_interleavePrefix hT_L hT_S hdisj_L_S hadj_S_L hintLS hdtL' hm_contL
      (fun st hst h ↦ hmL (h ▸ hpreL st hst)) hS_sp
  have hcontL_orig := isDecisionTree_cont_of_applySteps pL.pre.allSteps hdtL'
  have hcontL_sub : contL.verts ⊆ insert a (insert m L) :=
    hdtL'.verts_eq ▸ subset_verts_applySteps pL.pre.allSteps _
  have hpb_ch := (isDecisionTree_node_iff.mp hcontL_orig).2.1 (pL.postB.compile m)
    (List.mem_append_right _ List.mem_cons_self)
  set C_pb := (pL.postB.compile m).verts.erase m
  have hpb_ins : insert m C_pb = (pL.postB.compile m).verts := Finset.insert_erase hm_pb
  have hT_pb : IsSubtreeSet T (insert m C_pb) := hpb_ins ▸ isSubtreeSet_of_mem_compSets hpb_ch.1
  have hVpb : ValidPlan1 T C_pb m pL.postB := validPlan1_iff.mpr
    ⟨fun s hs ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hmL (h ▸ hpBL s hs), mem_verts_applySteps_of_mem pL.postB.allSteps _ hs⟩,
     hpb_ins.symm ▸ hpb_ch.2⟩
  have hVSsuf_plan : ValidPlan1 T S_suf m pS_suf := by
    refine validPlan1_iff.mpr ?_
    have haft : pS_suf.after = pS.after := rfl
    rw [Plan1.compile_eq, haft]
    exact validSpine1_iff.mp hVS_suf
  have hV_LS_post : ValidPlan1 T (C_pb ∪ S_suf) m pLS_post :=
    validPlan1_merge hT_pb hT_Ssuf (hdisjLS.mono hCpb_sub_L hSsuf_sub)
      (Finset.notMem_erase m _) (fun h ↦ hmS (hSsuf_sub h))
      (fun u hu v hv ↦ hno_LS u (hCpb_sub_L hu) v (hSsuf_sub hv))
      (fun r ↦ by
        by_cases hlt : r < pL.rFork
        · exact Or.inl (hpBLlt r hlt).2
        · rcases hbig_LS_post r (not_lt.mp hlt) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by simp [pS_suf, Plan1.suffixFrom_big, h2]))
      hVpb hVSsuf_plan
  have hU_pbS : insert m (C_pb ∪ S_suf) = (pL.postB.compile m).verts ∪ S_suf := by
    rw [← hpb_ins]; ext x; simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (rfl | h1 | h2)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · rintro ((rfl | h1) | h2)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  have hdt_LS_post : IsDecisionTree T ((pL.postB.compile m).verts ∪ S_suf) (pLS_post.compile m) :=
    hU_pbS ▸ (validPlan1_iff.mp hV_LS_post).2
  have hcont₁ : IsDecisionTree T (contL.verts ∪ S_suf) (.node qL (csL ++ [pLS_post.compile m])) :=
    isDecisionTree_replaceChildAtBoundary hT_Ssuf hm_contL hqLm
      (hdisj_L_S.mono hcontL_sub hSsuf_sub)
      (fun u hu v hv ↦ hadj_S_L u (hSsuf_sub hu) v (hcontL_sub hv))
      hcontL_orig hm_pb hdt_LS_post
  exact ⟨S_suf, hSsuf_sub, hintLS, hV_LS_post, hbuild₁ _ hcont₁⟩

/-- Structural validity of `cluster2SplitPlan_leftFirst` (when `pL.mode ≠ .beforeB`). -/
theorem validPlan2_cluster2Split_leftFirst [DecidableEq V] {K : ℕ} {T : SimpleGraph V}
    {w : V → ℕ} {W Δ hL hR hS : ℕ} {a b m : V} {L R S : Finset V}
    {rA rB rM rFL rFR : Fin K} {forkWL forkWR : ℕ}
    {preSL preBL postASL postABL postBSL postBBL : Fin K → ℕ}
    {preSR preBR postASR postABR postBSR postBBR sS bS : Fin K → ℕ}
    {pL pR : Plan2 V K} {pS : Plan1 V K}
    (hT_L : IsSubtreeSet T (insert a (insert m L)))
    (hT_R : IsSubtreeSet T (insert m (insert b R)))
    (hT_S : IsSubtreeSet T (insert m S))
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m)
    (hmL : m ∉ L) (hbL : b ∉ L)
    (haR : a ∉ R) (hmR : m ∉ R) (hbR : b ∉ R)
    (haS : a ∉ S) (hmS : m ∉ S) (hbS : b ∉ S)
    (hdisjLR : Disjoint L R) (hdisjLS : Disjoint L S) (hdisjRS : Disjoint R S)
    (hno_LR : ∀ u ∈ L, ∀ v ∈ R, ¬ T.Adj u v)
    (hno_LS : ∀ u ∈ L, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_RS : ∀ u ∈ R, ∀ v ∈ S, ¬ T.Adj u v)
    (hno_aR : ∀ v ∈ R, ¬ T.Adj a v) (hno_aS : ∀ v ∈ S, ¬ T.Adj a v)
    (hno_bL : ∀ u ∈ L, ¬ T.Adj b u) (hno_bS : ∀ v ∈ S, ¬ T.Adj b v)
    (hno_ab : ¬ T.Adj a b)
    (hVL : ValidPlan2 T L a m pL) (hVR : ValidPlan2 T R m b pR) (hVS : ValidPlan1 T S m pS)
    (hCL : Plan2CostOK w W Δ hL a m rA rM rFL forkWL
      preSL preBL postASL postABL postBSL postBBL pL)
    (hCR : Plan2CostOK w W Δ hR m b rM rB rFR forkWR
      preSR preBR postASR postABR postBSR postBBR pR)
    (hCS : Plan1CostOK w W Δ hS m rM sS bS pS)
    (hmodeL_ne : pL.mode ≠ .beforeB)
    (hbig_LS_pre : ∀ r : Fin K, r < rFL → pL.pre.big r = none ∨ pS.big r = none)
    (hbig_LSR_pre : ∀ r : Fin K, r < rFL →
      (pL.pre.big r = none ∧ pS.big r = none) ∨ pR.pre.big r = none)
    (hbig_LS_post : ∀ r : Fin K, rFL ≤ r → pL.postB.big r = none ∨ pS.big r = none)
    (hbig_R_post : ∀ r : Fin K, rFL ≤ r → r < rFR →
      pR.pre.big r = none ∨ (pL.postB.big r = none ∧ pS.big r = none))
    (hbig_R_after : ∀ r : Fin K, rFR ≤ r →
      pR.postA.big r = none ∨ (pL.postB.big r = none ∧ pS.big r = none)) :
    ValidPlan2 T (insert m (L ∪ R ∪ S)) a b (cluster2SplitPlan_leftFirst w Δ a b m pL pR pS) := by
  obtain ⟨hpreL, hpAL, _, hmodeVL, _⟩ := validPlan2_iff.mp hVL
  obtain ⟨hpreR, _, _, _, hdtR⟩ := validPlan2_iff.mp hVR
  obtain ⟨hVS_q, _⟩ := validPlan1_iff.mp hVS
  obtain ⟨hrFL_eq, _, _, hLgt, hLbigF, _, _, _, hpBL_ok, _, hpBLlt, _, _⟩ :=
    plan2CostOK_iff.mp hCL
  obtain ⟨hrFR_eq, _, _, _, _, _, _, _, _, _, _, _, _⟩ := plan2CostOK_iff.mp hCR
  subst hrFL_eq; subst hrFR_eq
  obtain ⟨qL, csL, hqLm, hcompL, hcomp_out, hCpb_sub_L⟩ :=
    extract_leftFirst_cont ham hmL hVL hmodeL_ne
  obtain ⟨S_suf, hSsuf_sub, hintLS, hV_LS_post, hdt₁⟩ :=
    leftFirst_step1 hT_L hT_S hmL haS hmS hdisjLS hno_LS hno_aS hVL hVS hCL hqLm hcompL
      hCpb_sub_L hbig_LS_pre hbig_LS_post
  set isBig : Bool := decide (Δ ≤ pL.forkWeight w a m)
  set pS_pre := pS.prefixSmall pL.rFork isBig
  set pS_suf := pS.suffixFrom pL.rFork isBig
  set pR_pre := pR.pre.prefixSmall pL.rFork isBig
  set pR_suf : Plan2 V K := { pR with pre := pR.pre.suffixFrom pL.rFork isBig }
  set pLS_post := Plan1.merge pL.postB pS_suf
  set postB_new := cluster1SplitPlan w Δ b m pR_suf.swap pLS_post
  set C_pb := (pL.postB.compile m).verts.erase m
  set cont₁ : SearchTree V := .node qL (csL ++ [pLS_post.compile m])
  have hpS_pre_gt : ∀ r : Fin K, pL.rFork < r → pS_pre.small r = [] ∧ pS_pre.big r = none := by
    intro r hr
    simp [pS_pre, Plan1.prefixSmall_small, Plan1.prefixSmall_big,
      not_lt.mpr (le_of_lt hr), ne_of_gt hr]
  have hpS_pre_big : pS_pre.big pL.rFork = none := by simp [pS_pre, Plan1.prefixSmall_big]
  have hpR_pre_gt : ∀ r : Fin K, pL.rFork < r → pR_pre.small r = [] ∧ pR_pre.big r = none := by
    intro r hr
    simp [pR_pre, Plan1.prefixSmall_small, Plan1.prefixSmall_big,
      not_lt.mpr (le_of_lt hr), ne_of_gt hr]
  have hpR_pre_big : pR_pre.big pL.rFork = none := by simp [pR_pre, Plan1.prefixSmall_big]
  have hLS_gt : ∀ r : Fin K, pL.rFork < r →
      (pL.pre.merge pS_pre).small r = [] ∧ (pL.pre.merge pS_pre).big r = none := by
    intro r hr
    simp [Plan1.merge_small, Plan1.merge_big, (hLgt r hr).1, (hLgt r hr).2,
      (hpS_pre_gt r hr).1, (hpS_pre_gt r hr).2]
  have hLS_big : (pL.pre.merge pS_pre).big pL.rFork = none := by
    simp [Plan1.merge_big, hLbigF, hpS_pre_big]
  have hintLSR := interleaves_prefix_merge pL.rFork (pL.pre.merge pS_pre) pR_pre hLS_gt hpR_pre_gt
    hLS_big hpR_pre_big (fun r hr ↦ by
      rcases hbig_LSR_pre r hr with ⟨h1, h2⟩ | h3
      · exact Or.inl (by simp [Plan1.merge_big, h1, pS_pre, Plan1.prefixSmall_big, hr, h2])
      · exact Or.inr (by simp [pR_pre, Plan1.prefixSmall_big, hr, h3]))
  have hsplitS : pS.allSteps = pS_pre.allSteps ++ pS_suf.allSteps :=
    Plan1.allSteps_eq_prefix_append_suffix pS pL.rFork isBig
  have hT_LS : IsSubtreeSet T (insert a (insert m L) ∪ S) := by
    set U := insert a (insert m L) ∪ S
    have hmU : m ∈ U :=
      Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self m L))
    have : Nonempty (U : Set V) := ⟨⟨m, hmU⟩⟩
    refine isSubtreeSet_iff.mpr ⟨⟨m, hmU⟩, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hreach : ∀ z (hz : z ∈ U), (T.induce (U : Set V)).Reachable ⟨z, hz⟩ ⟨m, hmU⟩ := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨w⟩ := hT_L.connected ⟨z, hz1⟩
          ⟨m, Finset.mem_insert_of_mem (Finset.mem_insert_self m L)⟩
        exact ⟨w.map (⟨fun p ↦ ⟨p.1, Finset.mem_union_left _ p.2⟩, fun h ↦ h⟩ :
          T.induce ((insert a (insert m L) : Finset V) : Set V) →g T.induce (U : Set V))⟩
      · obtain ⟨w⟩ := hT_S.connected ⟨z, Finset.mem_insert_of_mem hz2⟩
          ⟨m, Finset.mem_insert_self m S⟩
        exact ⟨w.map (⟨fun p ↦ ⟨p.1, by
          rcases Finset.mem_insert.mp p.2 with hpm | hp
          · rw [hpm]; exact hmU
          · exact Finset.mem_union_right _ hp⟩, fun h ↦ h⟩ :
          T.induce ((insert m S : Finset V) : Set V) →g T.induce (U : Set V))⟩
    exact (hreach x hx).trans (hreach y hy).symm
  have hdisj_LS_bR : Disjoint (insert a (insert m L) ∪ S) (insert b R) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_insert.mp hx2 with hx_b | hxR
    · rcases Finset.mem_union.mp hx1 with hxL' | hxS
      · rcases Finset.mem_insert.mp hxL' with hx_a | hxL''
        · exact hab (hx_a.symm.trans hx_b)
        · rcases Finset.mem_insert.mp hxL'' with hx_m | hxL
          · exact hbm (hx_b.symm.trans hx_m)
          · exact hbL (hx_b ▸ hxL)
      · exact hbS (hx_b ▸ hxS)
    · rcases Finset.mem_union.mp hx1 with hxL' | hxS
      · rcases Finset.mem_insert.mp hxL' with hx_a | hxL''
        · exact haR (hx_a ▸ hxR)
        · rcases Finset.mem_insert.mp hxL'' with hx_m | hxL
          · exact hmR (hx_m ▸ hxR)
          · exact Finset.disjoint_left.mp hdisjLR hxL hxR
      · exact Finset.disjoint_left.mp hdisjRS hxR hxS
  have hadj_bR_LS : ∀ u ∈ insert b R, ∀ v ∈ insert a (insert m L) ∪ S, T.Adj u v → v = m := by
    intro u hu v hv hadj
    rcases Finset.mem_insert.mp hu with hu_b | huR
    · rcases Finset.mem_union.mp hv with hv1 | hvS
      · rcases Finset.mem_insert.mp hv1 with hv_a | hv1'
        · exact absurd (hu_b ▸ hv_a ▸ hadj).symm hno_ab
        · rcases Finset.mem_insert.mp hv1' with hv_m | hvL
          · exact hv_m
          · exact absurd (hu_b ▸ hadj) (hno_bL v hvL)
      · exact absurd (hu_b ▸ hadj) (hno_bS v hvS)
    · rcases Finset.mem_union.mp hv with hv1 | hvS
      · rcases Finset.mem_insert.mp hv1 with hv_a | hv1'
        · exact absurd (hv_a ▸ hadj).symm (hno_aR u huR)
        · rcases Finset.mem_insert.mp hv1' with hv_m | hvL
          · exact hv_m
          · exact absurd hadj.symm (hno_LR v hvL u huR)
      · exact absurd hadj (hno_RS u huR v hvS)
  have hmb_contR := Plan2.mem_cont_verts hVR
  have hsplitR : pR.pre.allSteps = pR_pre.allSteps ++ pR_suf.pre.allSteps :=
    Plan1.allSteps_eq_prefix_append_suffix pR.pre pL.rFork isBig
  have hm_LS_post : m ∈ (pLS_post.compile m).verts :=
    subset_verts_applySteps pLS_post.allSteps _ (SearchTree.root_mem_verts _)
  have hm_cont₁ : m ∈ cont₁.verts := by
    rw [SearchTree.mem_verts_node_iff]
    exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, hm_LS_post⟩
  have hsLS_ne : ∀ st ∈ (pL.pre.merge pS_pre).allSteps, st.q ≠ m := fun st hst h ↦ by
    rcases hintLS.mem_or st hst with h1 | h2
    · exact hmL (h ▸ hpreL st h1)
    · exact hmS (h ▸ hVS_q st (hsplitS ▸ List.mem_append_left _ h2))
  obtain ⟨C_R_suf, hCRsuf_sub, hT_CRsuf, _, hdt_Rsuf, hbuild₂⟩ :=
    isDecisionTree_interleaveTwoSpines hT_LS hT_R hdisj_LS_bR hadj_bR_LS hintLSR hdt₁ hm_cont₁
      hsLS_ne hmb_contR.1
      (fun st hst ↦ Finset.mem_insert_of_mem (hpreR st (hsplitR ▸ hst)))
      (by rwa [← hsplitR, ← Plan2.compile_eq_applySteps_cont hVR])
  obtain ⟨_, hRsuf_ins, hRsuf_sub, hV_Rsuf⟩ :=
    validPlan2_of_suffixPre hbm hmR hbR hVR hCRsuf_sub hdt_Rsuf
  set R_suf := C_R_suf.erase b
  have hT_Rsuf_swap : IsSubtreeSet T (insert b (insert m R_suf)) := by
    rw [Finset.insert_comm, hRsuf_ins]
    exact hT_CRsuf
  have hcont₁_orig := isDecisionTree_cont_of_applySteps (pL.pre.merge pS_pre).allSteps hdt₁
  have hT_LS_post : IsSubtreeSet T (insert m (C_pb ∪ S_suf)) := by
    have hch := (isDecisionTree_node_iff.mp hcont₁_orig).2.1 (pLS_post.compile m)
      (List.mem_append_right _ List.mem_cons_self)
    rw [← (validPlan1_iff.mp hV_LS_post).2.verts_eq]
    exact isSubtreeSet_of_mem_compSets hch.1
  have hC_LS_post := plan1CostOK_merge (fun r ↦ by
      by_cases hlt : r < pL.rFork
      · exact Or.inl (hpBLlt r hlt).2
      · rcases hbig_LS_post r (not_lt.mp hlt) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [Plan1.suffixFrom_big, h2]))
    hpBL_ok (plan1CostOK_suffixFrom (r₀ := pL.rFork) isBig hCS)
  have hV_postB_new : ValidPlan1 T (insert m (R_suf ∪ (C_pb ∪ S_suf))) b postB_new :=
    validPlan1_cluster1Split hT_Rsuf_swap hT_LS_post hbm
      (fun h ↦ hmR (hRsuf_sub h))
      (fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hbL (hCpb_sub_L h1)
        · exact hbS (hSsuf_sub h2))
      (fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.notMem_erase m _ h1
        · exact hmS (hSsuf_sub h2))
      (Finset.disjoint_union_right.mpr ⟨hdisjLR.symm.mono hRsuf_sub hCpb_sub_L,
        hdisjRS.mono hRsuf_sub hSsuf_sub⟩)
      (fun u hu v hv ↦ by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact fun h ↦ hno_LR v (hCpb_sub_L hv1) u (hRsuf_sub hu) h.symm
        · exact hno_RS u (hRsuf_sub hu) v (hSsuf_sub hv2))
      (fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact hno_bL v (hCpb_sub_L hv1)
        · exact hno_bS v (hSsuf_sub hv2))
      (validPlan2_swap hV_Rsuf) hV_LS_post
      (plan2CostOK_swap (plan2CostOK_suffixPre (r₀ := pL.rFork) isBig hCR)) hC_LS_post
      (fun r hr ↦ by
        by_cases hlt : r < pL.rFork
        · exact Or.inl (by simp [Plan2.swap_pre, pR_suf, Plan1.suffixFrom_big, not_le.mpr hlt])
        · rcases hbig_R_post r (not_lt.mp hlt) hr with h1 | ⟨h2, h3⟩
          · exact Or.inl (by simp [Plan2.swap_pre, pR_suf, Plan1.suffixFrom_big, h1])
          · exact Or.inr (by simp [pLS_post, Plan1.merge_big, h2, pS_suf,
              Plan1.suffixFrom_big, h3]))
      (fun r hr ↦ by
        rcases hbig_R_after r hr with h1 | ⟨h2, h3⟩
        · exact Or.inl (by simpa [Plan2.swap_postB, pR_suf] using h1)
        · exact Or.inr (by simp [pLS_post, Plan1.merge_big, h2, pS_suf,
            Plan1.suffixFrom_big, h3]))
  have hcont₁_sub : cont₁.verts ⊆ insert a (insert m L) ∪ S :=
    hdt₁.verts_eq ▸ subset_verts_applySteps (pL.pre.merge pS_pre).allSteps _
  have hU_postB : (pLS_post.compile m).verts ∪ C_R_suf =
      insert b (insert m (R_suf ∪ (C_pb ∪ S_suf))) := by
    rw [(validPlan1_iff.mp hV_LS_post).2.verts_eq, ← hRsuf_ins]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | h1 | h2) | (rfl | h3))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl h3))
    · rintro (rfl | rfl | h3 | h1 | h2)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr h3)
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inl (Or.inr (Or.inr h2))
  have hcont₂ : IsDecisionTree T (cont₁.verts ∪ C_R_suf)
      (.node qL (csL ++ [postB_new.compile b])) :=
    isDecisionTree_replaceChildAtBoundary hT_CRsuf hm_cont₁ hqLm
      (hdisj_LS_bR.mono hcont₁_sub hCRsuf_sub)
      (fun u hu v hv ↦ hadj_bR_LS u (hCRsuf_sub hu) v (hcont₁_sub hv))
      hcont₁_orig hm_LS_post (hU_postB ▸ (validPlan1_iff.mp hV_postB_new).2)
  have hdt_final := hbuild₂ _ hcont₂
  have hU_eq : (insert a (insert m L) ∪ S) ∪ insert b R =
      insert a (insert b (insert m (L ∪ R ∪ S))) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (((rfl | rfl | hxL) | hxS) | (rfl | hxR))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hxL))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hxS)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hxR))))
    · rintro (rfl | rfl | rfl | ((hxL | hxR) | hxS))
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr hxL)))
      · exact Or.inr (Or.inr hxR)
      · exact Or.inl (Or.inr hxS)
  refine validPlan2_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st hst
    rcases hintLSR.mem_or st hst with hLS | hR
    · rcases hintLS.mem_or st hLS with hL | hS
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _ (hpreL st hL)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (hVS_q st (hsplitS ▸ List.mem_append_left _ hS)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (hpreR st (hsplitR ▸ List.mem_append_left _ hR))))
  · intro st hst
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hpAL st hst)))
  · intro st hst
    have hq := (validPlan1_iff.mp hV_postB_new).1 st hst
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_union.mp hq' with h1 | h2
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (hRsuf_sub h1)))
      · rcases Finset.mem_union.mp h2 with h3 | h4
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
            (hCpb_sub_L h3)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hSsuf_sub h4))
  · cases hm : pL.mode with
    | beforeB => exact absurd hm hmodeL_ne
    | beforeA => simpa [cluster2SplitPlan_leftFirst, hm] using hmodeVL
    | splitInC =>
      simp only [cluster2SplitPlan_leftFirst, hm] at hmodeVL ⊢
      obtain ⟨st, hst, hstL⟩ := hmodeVL
      exact ⟨st, hst, Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ hstL))⟩
  · dsimp only [cluster2SplitPlan_leftFirst]
    rw [hcomp_out, ← hU_eq]
    exact hdt_final

/-- Helper: `cluster1SplitPlan` is empty at any slot `r < pM.rFork` where both `pM.pre` and `pR`
are empty. -/
private theorem cluster1SplitPlan_empty_of_lt {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b : V)
    (pM : Plan2 V K) (pR : Plan1 V K) {r : Fin K} (hr : r < pM.rFork)
    (hM : pM.pre.small r = [] ∧ pM.pre.big r = none)
    (hR : pR.small r = [] ∧ pR.big r = none) :
    (cluster1SplitPlan w Δ a b pM pR).small r = [] ∧
    (cluster1SplitPlan w Δ a b pM pR).big r = none := by
  cases hm : pM.mode with
  | beforeB =>
    rw [cluster1SplitPlan_beforeB _ _ _ _ _ _ hm]
    simp [hr, hM.1, hM.2, hR.1, hR.2]
  | beforeA =>
    rw [cluster1SplitPlan_beforeA _ _ _ _ _ _ hm]
    simp [hr, Plan1.prefixSmall_small, Plan1.prefixSmall_big, hM.1, hM.2, hR.1, hR.2]
  | splitInC =>
    cases hf : pM.forkStep with
    | none =>
      rw [cluster1SplitPlan_splitInC_none _ _ _ _ _ _ hm hf]
      simp [Plan1.empty_small, Plan1.empty_big]
    | some st =>
      rw [cluster1SplitPlan_splitInC _ _ _ _ _ _ hm hf]
      simp [hr, Plan1.prefixSmall_small, Plan1.prefixSmall_big, hM.1, hM.2, hR.1, hR.2]

/-- Cost preservation of `cluster2SplitPlan_leftFirst`. -/
theorem plan2CostOK_cluster2Split_leftFirst {K : ℕ} {w : V → ℕ} (hw : ∀ v, 1 ≤ w v)
    {W Δ hL hR hS : ℕ} {a b m : V}
    {rA rB rM rFL rFR : Fin K} {forkWL forkWR : ℕ}
    {preSL preBL postASL postABL postBSL postBBL : Fin K → ℕ}
    {preSR preBR postASR postABR postBSR postBBR sS bS : Fin K → ℕ}
    {pL pR : Plan2 V K} {pS : Plan1 V K}
    (hCL : Plan2CostOK w W Δ hL a m rA rM rFL forkWL
      preSL preBL postASL postABL postBSL postBBL pL)
    (hCR : Plan2CostOK w W Δ hR m b rM rB rFR forkWR
      preSR preBR postASR postABR postBSR postBBR pR)
    (hCS : Plan1CostOK w W Δ hS m rM sS bS pS)
    (hmodeL_ne : pL.mode ≠ .beforeB)
    (hrFL_le_FR : rFL.1 ≤ rFR.1)
    (hrFL_lt_FR_big : Δ ≤ forkWL → rFL.1 < rFR.1)
    (hrFL_le_B : rFL.1 ≤ rB.1)
    (hbig_LS_pre : ∀ r : Fin K, r < rFL → pL.pre.big r = none ∨ pS.big r = none)
    (hbig_LSR_pre : ∀ r : Fin K, r < rFL →
      (pL.pre.big r = none ∧ pS.big r = none) ∨ pR.pre.big r = none)
    (hbig_LS_post : ∀ r : Fin K, rFL ≤ r → pL.postB.big r = none ∨ pS.big r = none)
    (hbig_R_post : ∀ r : Fin K, rFL ≤ r → r < rFR →
      pR.pre.big r = none ∨ (pL.postB.big r = none ∧ pS.big r = none))
    (hbig_R_after : ∀ r : Fin K, rFR ≤ r →
      pR.postA.big r = none ∨ (pL.postB.big r = none ∧ pS.big r = none))
    (hbig_lt_B : Δ ≤ forkWR → pR.mode ≠ .beforeB → rFR.1 < rB.1)
    (hbig_lt_M : Δ ≤ forkWR → pR.mode ≠ .beforeA → rFR.1 < rM.1)
    (hLSbig_FR : Δ ≤ forkWR → pR.mode ≠ .beforeA → pL.postB.big rFR = none ∧ pS.big rFR = none)
    (hRprebig_FL : Δ ≤ forkWL → pR.pre.big rFL = none)
    (hSbig_FL : Δ ≤ forkWL → pS.big rFL = none)
    (hsmall_lt : pR.mode ≠ .beforeA → ∀ r : Fin K,
      postASR r + suffixSmallWeights rFR (decide (Δ ≤ forkWR))
        (fun j ↦ postBSL j + suffixSmallWeights rFL (decide (Δ ≤ forkWL)) sS j) r < 2 * Δ)
    (hpref : pR.mode ≠ .beforeA → ∀ r : Fin K, rFR.1 ≤ r.1 → r.1 ≤ rM.1 →
      (Δ ≤ forkWR → rFR.1 < r.1) →
      (0 < postASR r + suffixSmallWeights rFR (decide (Δ ≤ forkWR))
          (fun i ↦ postBSL i + suffixSmallWeights rFL (decide (Δ ≤ forkWL)) sS i) r ∨
       0 < postABR r + suffixBigWeights rFR
          (fun i ↦ postBBL i + suffixBigWeights rFL bS i) r ∨ r = rM) →
      (if Δ ≤ forkWR then forkWR else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ rFR.1 ≤ j.1 ∧ j.1 < r.1),
          ((postASR j + suffixSmallWeights rFR (decide (Δ ≤ forkWR))
              (fun i ↦ postBSL i + suffixSmallWeights rFL (decide (Δ ≤ forkWL)) sS i) j) +
           (postABR j + suffixBigWeights rFR
              (fun i ↦ postBBL i + suffixBigWeights rFL bS i) j))) <
        (r.1 - rFR.1 + 1) * Δ) :
    let isBigL := decide (Δ ≤ forkWL)
    let outPreS := fun r ↦ preSL r + prefixSmallWeights rFL isBigL sS r +
      prefixSmallWeights rFL isBigL preSR r
    let outPreB := fun r ↦ preBL r + prefixBigWeights rFL bS r + prefixBigWeights rFL preBR r
    let outPostBS := cluster1SplitOutS Δ pR.swap.mode rFR forkWR
      (suffixSmallWeights rFL isBigL preSR) postBSR
      (fun r ↦ postBSL r + suffixSmallWeights rFL isBigL sS r)
    let outPostBB := cluster1SplitOutB Δ pR.swap.mode rFR forkWR
      (suffixBigWeights rFL preBR) postBBR
      (fun r ↦ postBBL r + suffixBigWeights rFL bS r)
    Plan2CostOK w W Δ (max (max hL hR) hS + 1) a b rA rB rFL forkWL
      outPreS outPreB postASL postABL outPostBS outPostBB
      (cluster2SplitPlan_leftFirst w Δ a b m pL pR pS) := by
  have hfwL : pL.forkWeight w a m = forkWL := Plan2.forkWeight_eq hCL
  obtain ⟨hrFL_eq, hpsL, hpbL, hpgtL, hpbigL, hpsmL, hpbgL, hpAL, hpBL, hpALlt, hpBLlt,
    hbigFL, hmodeL⟩ := plan2CostOK_iff.mp hCL
  obtain ⟨hrFR_eq, hpsR, hpbR, _, _, hpsmR, hpbgR, _, _, _, _, _, _⟩ :=
    plan2CostOK_iff.mp hCR
  obtain ⟨hsS, hbS, _, _, hSsm, hSbg, _⟩ := plan1CostOK_iff.mp hCS
  subst hrFL_eq; subst hrFR_eq
  set isBigL : Bool := decide (Δ ≤ forkWL)
  set pS_pre := pS.prefixSmall pL.rFork isBigL
  set pS_suf := pS.suffixFrom pL.rFork isBigL
  set pR_pre := pR.pre.prefixSmall pL.rFork isBigL
  set pR_suf : Plan2 V K := { pR with pre := pR.pre.suffixFrom pL.rFork isBigL }
  set pLS_post := Plan1.merge pL.postB pS_suf
  set postB_new := cluster1SplitPlan w Δ b m pR_suf.swap pLS_post
  have hC_LS_post := plan1CostOK_merge (fun r ↦ by
      by_cases hlt : r < pL.rFork
      · exact Or.inl (hpBLlt r hlt).2
      · rcases hbig_LS_post r (not_lt.mp hlt) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [Plan1.suffixFrom_big, h2]))
    hpBL (plan1CostOK_suffixFrom (r₀ := pL.rFork) isBigL hCS)
  have hC_postB_new := plan1CostOK_cluster1Split hw (b := m)
    (plan2CostOK_swap (plan2CostOK_suffixPre (r₀ := pL.rFork) isBigL hCR)) hC_LS_post
    (fun r hr ↦ by
      by_cases hlt : r < pL.rFork
      · exact Or.inl (by simp [Plan2.swap_pre, Plan1.suffixFrom_big, not_le.mpr hlt])
      · rcases hbig_R_post r (not_lt.mp hlt) hr with h1 | ⟨h2, h3⟩
        · exact Or.inl (by simp [Plan2.swap_pre, Plan1.suffixFrom_big, h1])
        · exact Or.inr (by simp [Plan1.merge_big, h2, Plan1.suffixFrom_big, h3]))
    (fun r hr ↦ by
      rcases hbig_R_after r hr with h1 | ⟨h2, h3⟩
      · exact Or.inl (by simpa [Plan2.swap_postB, pR_suf] using h1)
      · exact Or.inr (by simp [Plan1.merge_big, h2, Plan1.suffixFrom_big, h3]))
    (fun hbig hne ↦ hbig_lt_B hbig (by
      cases hm : pR.mode <;> simp [Plan2.swap_mode, hm] at hne ⊢))
    (fun hbig hne ↦ hbig_lt_M hbig (by
      cases hm : pR.mode <;> simp [Plan2.swap_mode, hm] at hne ⊢))
    (fun hbig hne ↦ by
      have hne' : pR.mode ≠ .beforeA := by
        cases hm : pR.mode <;> simp [Plan2.swap_mode, hm] at hne ⊢
      obtain ⟨h1, h2⟩ := hLSbig_FR hbig hne'
      simp [Plan1.merge_big, h1, Plan1.suffixFrom_big, h2])
    (fun hne ↦ hsmall_lt (by cases hm : pR.mode <;> simp [Plan2.swap_mode, hm] at hne ⊢))
    (fun hne ↦ hpref (by cases hm : pR.mode <;> simp [Plan2.swap_mode, hm] at hne ⊢))
  set H := max (max hL hR) hS + 1
  have hmax_eq : max hR (max hL hS) + 1 = H := by dsimp only [H]; omega
  have hhL : hL ≤ H := Nat.le_succ_of_le (le_trans (le_max_left hL hR) (le_max_left _ hS))
  have hhR : hR ≤ H := Nat.le_succ_of_le (le_trans (le_max_right hL hR) (le_max_left _ hS))
  have hhS : hS ≤ H := Nat.le_succ_of_le (le_max_right _ hS)
  have h4L : 4 * hL * Δ ≤ 4 * H * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hhL)
  have h4R : 4 * hR * Δ ≤ 4 * H * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hhR)
  have h4S : 4 * hS * Δ ≤ 4 * H * Δ := Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 4 hhS)
  have hpostB_lt : ∀ r : Fin K, r.1 < pL.rFork.1 →
      postB_new.small r = [] ∧ postB_new.big r = none := by
    intro r hr
    have hltL : r < pL.rFork := hr
    have hlt_FR : r < pR_suf.swap.rFork := lt_of_lt_of_le hltL hrFL_le_FR
    have h1 : pR_suf.swap.pre.small r = [] ∧ pR_suf.swap.pre.big r = none := by
      simp [Plan2.swap_pre, pR_suf, Plan1.suffixFrom_small, Plan1.suffixFrom_big,
        not_lt.mpr (le_of_lt hltL), not_le.mpr hltL, ne_of_lt hltL]
    have h2 : pLS_post.small r = [] ∧ pLS_post.big r = none := by
      have ha := hpBLlt r hr
      have hb : pS_suf.small r = [] ∧ pS_suf.big r = none := by
        simp [pS_suf, Plan1.suffixFrom_small, Plan1.suffixFrom_big,
          not_lt.mpr (le_of_lt hltL), not_le.mpr hltL, ne_of_lt hltL]
      simp [pLS_post, Plan1.merge_small, Plan1.merge_big, ha.1, ha.2, hb.1, hb.2]
    exact cluster1SplitPlan_empty_of_lt w Δ b m pR_suf.swap pLS_post hlt_FR h1 h2
  have hpostB_eq_big : Δ ≤ forkWL →
      postB_new.small pL.rFork = [] ∧ postB_new.big pL.rFork = none := by
    intro hbig
    have hlt_FR : pL.rFork < pR_suf.swap.rFork := hrFL_lt_FR_big hbig
    have hdec : isBigL = true := decide_eq_true hbig
    have h1 : pR_suf.swap.pre.small pL.rFork = [] ∧ pR_suf.swap.pre.big pL.rFork = none := by
      simp [Plan2.swap_pre, pR_suf, hdec, Plan1.suffixFrom_small, Plan1.suffixFrom_big,
        hRprebig_FL hbig]
    have h2 : pLS_post.small pL.rFork = [] ∧ pLS_post.big pL.rFork = none := by
      have ha := hbigFL hbig
      have hb : pS_suf.small pL.rFork = [] ∧ pS_suf.big pL.rFork = none := by
        simp [pS_suf, hdec, Plan1.suffixFrom_small, Plan1.suffixFrom_big, hSbig_FL hbig]
      simp [pLS_post, Plan1.merge_small, Plan1.merge_big, ha.2.2.1, ha.2.2.2, hb.1, hb.2]
    exact cluster1SplitPlan_empty_of_lt w Δ b m pR_suf.swap pLS_post hlt_FR h1 h2
  have hpre_eq : (cluster2SplitPlan_leftFirst w Δ a b m pL pR pS).pre =
      Plan1.merge (Plan1.merge pL.pre pS_pre) pR_pre := by
    simp [cluster2SplitPlan_leftFirst, hfwL, isBigL, pS_pre, pR_pre]
  have hpostB_eq : (cluster2SplitPlan_leftFirst w Δ a b m pL pR pS).postB = postB_new := by
    simp [cluster2SplitPlan_leftFirst, hfwL, isBigL, pS_suf, pR_suf, pLS_post, postB_new]
  refine plan2CostOK_iff.mpr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, hpAL.mono_height hhL,
    hpostB_eq ▸ (hmax_eq ▸ hC_postB_new), hpALlt, fun r hr ↦ hpostB_eq ▸ hpostB_lt r hr,
    fun hbig ↦ ⟨(hbigFL hbig).1, (hbigFL hbig).2.1,
      (hpostB_eq ▸ hpostB_eq_big hbig).1, (hpostB_eq ▸ hpostB_eq_big hbig).2⟩, ?_⟩
  · intro r
    rw [hpre_eq]
    simp only [Plan1.merge_small, stepsWeight_append, hpsL r, pS_pre, pR_pre,
      Plan1.prefixSmall_small, prefixSmallWeights_apply]
    by_cases h1 : r < pL.rFork
    · simp [h1, hsS r, hpsR r]
    · by_cases h2 : (isBigL && decide (r = pL.rFork)) = true
      · simp [h1, h2, hsS r, hpsR r]
      · simp [h1, h2, stepsWeight_nil]
  · intro r
    rw [hpre_eq]
    simp only [Plan1.merge_big, pS_pre, pR_pre, Plan1.prefixSmall_big, prefixBigWeights_apply]
    by_cases hlt : r < pL.rFork
    · simp only [hlt, ↓reduceIte]
      rcases hbig_LSR_pre r hlt with ⟨h1, h2⟩ | h3
      · have hL0 : preBL r = 0 := by rw [← hpbL r, h1]
        have hS0 : bS r = 0 := by rw [← hbS r, h2]
        simp [h1, h2, hL0, hS0, hpbR r]
      · have hR0 : preBR r = 0 := by rw [← hpbR r, h3]
        rcases hbig_LS_pre r hlt with h1 | h2
        · have hL0 : preBL r = 0 := by rw [← hpbL r, h1]
          cases hs2 : pS.big r with
          | none =>
            have hS0 : bS r = 0 := by rw [← hbS r, hs2]
            simp [h1, h3, hL0, hS0, hR0]
          | some st =>
            have hSs : w st.q = bS r := by simpa [hs2] using hbS r
            simp [h1, hL0, hSs, hR0]
        · have hS0 : bS r = 0 := by rw [← hbS r, h2]
          cases hl1 : pL.pre.big r with
          | none =>
            have hL0 : preBL r = 0 := by rw [← hpbL r, hl1]
            simp [h2, h3, hL0, hS0, hR0]
          | some st =>
            have hLs : w st.q = preBL r := by simpa [hl1] using hpbL r
            simp [hLs, hS0, hR0]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : r = pL.rFork
      · rw [heq]
        have hL0 : preBL pL.rFork = 0 := by rw [← hpbL pL.rFork, hpbigL]
        simp [hpbigL, hL0]
      · have hgt : pL.rFork < r := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hL0 : preBL r = 0 := by rw [← hpbL r, (hpgtL r hgt).2]
        simp [(hpgtL r hgt).2, hL0]
  · intro r hr
    rw [hpre_eq]
    have hnotlt : ¬ r < pL.rFork := not_lt.mpr (le_of_lt hr)
    have hne : r ≠ pL.rFork := ne_of_gt hr
    simp [Plan1.merge_small, Plan1.merge_big, (hpgtL r hr).1, (hpgtL r hr).2, pS_pre, pR_pre,
      Plan1.prefixSmall_small, Plan1.prefixSmall_big, hnotlt, hne]
  · rw [hpre_eq]
    simp [Plan1.merge_big, hpbigL, pS_pre, pR_pre, Plan1.prefixSmall_big]
  · intro r st hst
    rw [hpre_eq] at hst
    simp only [Plan1.merge_small, List.mem_append, pS_pre, pR_pre, Plan1.prefixSmall_small] at hst
    rcases hst with (h | h) | h
    · exact le_trans (hpsmL r st h) (by omega)
    · by_cases h1 : r < pL.rFork
      · simp only [h1] at h; exact le_trans (hSsm r st h) (by omega)
      · by_cases h2 : (isBigL && decide (r = pL.rFork)) = true
        · simp only [h1, h2] at h; exact le_trans (hSsm r st h) (by omega)
        · simp [h1, h2] at h
    · by_cases h1 : r < pL.rFork
      · simp only [h1] at h; exact le_trans (hpsmR r st h) (by omega)
      · by_cases h2 : (isBigL && decide (r = pL.rFork)) = true
        · simp only [h1, h2] at h; exact le_trans (hpsmR r st h) (by omega)
        · simp [h1, h2] at h
  · intro r st hst
    rw [hpre_eq] at hst
    simp only [Plan1.merge_big, pS_pre, pR_pre, Plan1.prefixSmall_big] at hst
    cases h1 : pL.pre.big r with
    | some s1 =>
      rw [h1] at hst
      exact le_trans (hpbgL r st (by simpa [h1] using hst)) (by omega)
    | none =>
      rw [h1] at hst
      by_cases hlt : r < pL.rFork
      · simp only [hlt, ↓reduceIte] at hst
        cases h2 : pS.big r with
        | some s2 =>
          rw [h2] at hst
          exact le_trans (hSbg r st (by simpa [h2] using hst)) (by omega)
        | none =>
          rw [h2] at hst
          exact le_trans (hpbgR r st hst) (by omega)
      · simp [hlt] at hst
  · cases hm : pL.mode with
    | beforeB => exact absurd hm hmodeL_ne
    | beforeA =>
      simp only [cluster2SplitPlan_leftFirst, hm] at hmodeL ⊢
      obtain ⟨h1, _, h3, h4⟩ := hmodeL
      exact ⟨h1, h1 ▸ hrFL_le_B, h3, h4⟩
    | splitInC =>
      simp only [cluster2SplitPlan_leftFirst, hm] at hmodeL ⊢
      obtain ⟨h1, _, st, hst, hw, hbr⟩ := hmodeL
      exact ⟨h1, hrFL_le_B, st, hst, hw, le_trans hbr (by omega)⟩

/-- 2-boundary split combinator C (`v_split ∈ P(m, b) \ {m}`): symmetric to `leftFirst` via
`Plan2.swap`. -/
@[expose] def cluster2SplitPlan_rightFirst {K : ℕ} (w : V → ℕ) (Δ : ℕ) (a b m : V)
    (pL pR : Plan2 V K) (pS : Plan1 V K) : Plan2 V K :=
  (cluster2SplitPlan_leftFirst w Δ b a m pR.swap pL.swap pS).swap

end LeftRightFirstCombinators

end Papers.arxiv_2504_17887
