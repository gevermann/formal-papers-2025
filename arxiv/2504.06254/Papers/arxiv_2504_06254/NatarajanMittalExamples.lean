module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Amit Hasan Arovi, Ruslan Nikolaev,
   "Fixing Non-blocking Data Structures for Better Compatibility with Memory Reclamation
   Schemes", arXiv:2504.06254, https://arxiv.org/abs/2504.06254, DOI:
   https://doi.org/10.1145/3774934.3786455. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2504_06254.NatarajanMittalDefs
import Mathlib.Tactic.FinCases

/-!
# Natarajan-Mittal Tree Counterexamples and Non-Vacuity Witness

Formalizes the incompatibility and ablation counterexamples and non-vacuity witness for the
Natarajan-Mittal tree from `arXiv:2504.06254` (§2.3, `main.tex:186-188`; §3, Fig. 3 `fig:SCOTNM`,
`main.tex:306-318`; §4.3, `main.tex:418`; §5.2, `main.tex:451`).

## Main results

* `Papers.arxiv_2504_06254.nmTree_tagged_only_flagged_leaf_use_after_free`: checking only
  `tagged` edges while omitting SCOT validation on `flagged` edges (`nmLTS .taggedOnly`) admits a
  reachable use-after-free on a flagged leaf node (`main.tex:418`).
* `Papers.arxiv_2504_06254.nmTree_naive_hp_use_after_free`: omitting SCOT ancestor→successor
  validation (`nmLTS .naive`) admits a reachable use-after-free along a two-edge tagged chain.
* `Papers.arxiv_2504_06254.nmTree_scot_nonvacuity`: unconditional concrete 2-thread witness in
  `nmLTS .scot` exercising insertion, flagging, tagging, tagged-chain unlinking + retirement,
  SMR freeing, and safe SCOT restart.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

/-! ### Shared Concrete Witness Constructors -/

private def nmExMkH5 (h0 h1 h2 h3 h4 : NmSlot ℕ) : ℕ → NmSlot ℕ
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4
  | _ => { status := .unallocated, ver := 0 }

private def nmExMkH7 (h0 h1 h2 h3 h4 h5 h6 : NmSlot ℕ) : ℕ → NmSlot ℕ
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6
  | _ => { status := .unallocated, ver := 0 }

private def nmExMkHp (a0 a1 a2 a3 a4 : Option ℕ) : HpTable (Fin 2) 5 := fun p i =>
  if p = 0 then
    if i = nmHpCurrent then a0 else if i = nmHpLeaf then a1 else
    if i = nmHpParent then a2 else if i = nmHpSuccessor then a3 else a4
  else none

private def nmExMkTh (t0 : NmPhase ℕ) : Fin 2 → NmPhase ℕ := fun p => if p = 0 then t0 else .idle

private theorem fin5_eq_nmHp (i : Fin 5) :
    i = nmHpCurrent ∨ i = nmHpLeaf ∨ i = nmHpParent ∨ i = nmHpSuccessor ∨ i = nmHpAncestor := by
  have h0 : (0 : Fin 5) = nmHpCurrent := Fin.ext nmHpCurrent_val.symm
  have h1 : (1 : Fin 5) = nmHpLeaf := Fin.ext nmHpLeaf_val.symm
  have h2 : (2 : Fin 5) = nmHpParent := Fin.ext nmHpParent_val.symm
  have h3 : (3 : Fin 5) = nmHpSuccessor := Fin.ext nmHpSuccessor_val.symm
  have h4 : (4 : Fin 5) = nmHpAncestor := Fin.ext nmHpAncestor_val.symm
  fin_cases i
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

private theorem nmExMkHp_none_eq :
    nmExMkHp none none none none none = (fun (_ : Fin 2) (_ : Fin 5) => (none : Option ℕ)) := by
  funext p i; fin_cases p <;> simp [nmExMkHp]

private theorem nmExMkHp_reset (a0 a1 a2 a3 a4 : Option ℕ) :
    nmExMkHp none (some 0) (some 0) (some 0) (some 0) =
      nmResetRootHp (nmExMkHp a0 a1 a2 a3 a4) (0 : Fin 2) := by
  funext p i
  fin_cases p
  · rcases fin5_eq_nmHp i with rfl | rfl | rfl | rfl | rfl <;>
      simp [nmExMkHp, nmRootAddr_eq_zero]
  · simp [nmExMkHp]

private theorem nmExMkHp_clear (a0 a1 a2 a3 a4 : Option ℕ) :
    nmExMkHp none none none none none = clearHp5 (nmExMkHp a0 a1 a2 a3 a4) (0 : Fin 2) := by
  funext p i
  fin_cases p
  · rcases fin5_eq_nmHp i with rfl | rfl | rfl | rfl | rfl <;> simp [nmExMkHp]
  · simp [nmExMkHp]

private theorem nmExMkHp_setCurrent (a0 a1 a2 a3 a4 x : Option ℕ) :
    nmExMkHp x a1 a2 a3 a4 = setHp5 (nmExMkHp a0 a1 a2 a3 a4) (0 : Fin 2) nmHpCurrent x := by
  funext p i
  fin_cases p
  · rcases fin5_eq_nmHp i with rfl | rfl | rfl | rfl | rfl <;> simp [nmExMkHp]
  · simp [nmExMkHp]

private theorem nmExMkHp_setClean (a0 a1 a2 a3 a4 t c : Option ℕ) :
    nmExMkHp a0 t c t c =
      setHp5 (setHp5 (setHp5 (setHp5 (nmExMkHp a0 a1 a2 a3 a4) (0 : Fin 2) nmHpLeaf t)
        0 nmHpParent c) 0 nmHpSuccessor t) 0 nmHpAncestor c := by
  funext p i
  fin_cases p
  · rcases fin5_eq_nmHp i with rfl | rfl | rfl | rfl | rfl <;> simp [nmExMkHp]
  · simp [nmExMkHp]

private theorem nmExMkHp_setMarked (a0 a1 a2 a3 a4 t c : Option ℕ) :
    nmExMkHp a0 t c a3 a4 =
      setHp5 (setHp5 (nmExMkHp a0 a1 a2 a3 a4) (0 : Fin 2) nmHpLeaf t) 0 nmHpParent c := by
  funext p i
  fin_cases p
  · rcases fin5_eq_nmHp i with rfl | rfl | rfl | rfl | rfl <;> simp [nmExMkHp]
  · simp [nmExMkHp]

private theorem nmExMkHp_not_protected {a0 a1 a2 a3 a4 : Option ℕ} {x : ℕ}
    (h0 : a0 ≠ some x) (h1 : a1 ≠ some x) (h2 : a2 ≠ some x) (h3 : a3 ≠ some x)
    (h4 : a4 ≠ some x) : ¬ IsProtected (nmExMkHp a0 a1 a2 a3 a4) x := by
  rintro ⟨q, i, hq⟩
  fin_cases q
  · rcases fin5_eq_nmHp i with rfl | rfl | rfl | rfl | rfl
    · exact h0 (by simpa [nmExMkHp] using hq)
    · exact h1 (by simpa [nmExMkHp] using hq)
    · exact h2 (by simpa [nmExMkHp] using hq)
    · exact h3 (by simpa [nmExMkHp] using hq)
    · exact h4 (by simpa [nmExMkHp] using hq)
  · simp [nmExMkHp] at hq

private theorem nmExMkTh_update (t0 t1 : NmPhase ℕ) :
    nmExMkTh t1 = Function.update (nmExMkTh t0) (0 : Fin 2) t1 := by
  funext p; fin_cases p <;> simp [nmExMkTh]

/-! ### Counterexamples & Non-Vacuity Witnesses (`main.tex:186-188, 311, 418, 451`) -/

private def nmCommonTarget : NmState (Fin 2) ℕ :=
  ⟨nmExMkH5
      { status := .live (.internal none (NmEdge.clean 1) (NmEdge.clean 2)), ver := 1 }
      { status := .live (.leaf none), ver := 1 }
      { status := .live (.leaf none), ver := 1 }
      { status := .retired (.internal (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 4)),
        ver := 1 }
      { status := .freed, ver := 1 },
   nmExMkHp (some 3) (some 3) (some 0) (some 3) (some 0),
   nmExMkTh (.atNode 5 0 .left 3 0 3)⟩

/-- Shared 2-thread helper building a concrete tagged/flagged tree configuration where:
- Root `0` originally had clean left child `3`, where `3.left = tagged 1` and `3.right = flagged 4`;
- Thread 0 reached `3` (`anc = 0`, `dirA = .left`, `succ = 3`, `curr = 3`);
- Thread 1 executed `unlinkTaggedChain` excising `[3]` and flagged leaf `[4]`, swinging
  `0.left := clean 1` and retiring `3` and `4`;
- SMR reclaimed unprotected `4` to `.freed`, leaving `3` retired (protected by Thread 0). -/
private theorem nm_common_prefix (mode : NmValidationMode) :
    ∃ tr, (nmLTS mode (Fin 2) ℕ).MTr (nmInit (Fin 2) ℕ) tr nmCommonTarget := by
  let p0 : Fin 2 := 0
  let p1 : Fin 2 := 1
  let h0_1 : NmSlot ℕ :=
    { status := .live (.internal none (NmEdge.clean 1) (NmEdge.clean 2)), ver := 1 }
  let h0_3 : NmSlot ℕ :=
    { status := .live (.internal none (NmEdge.clean 3) (NmEdge.clean 2)), ver := 1 }
  let h1_l : NmSlot ℕ := { status := .live (.leaf none), ver := 1 }
  let h2_l : NmSlot ℕ := { status := .live (.leaf none), ver := 1 }
  let h3_c : NmSlot ℕ :=
    { status := .live (.internal (some 10) (NmEdge.clean 1) (NmEdge.clean 4)), ver := 1 }
  let h3_fl : NmSlot ℕ :=
    { status := .live (.internal (some 10) (NmEdge.clean 1) (NmEdge.mkFlagged 4)), ver := 1 }
  let h3_ft : NmSlot ℕ :=
    { status := .live (.internal (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 4)), ver := 1 }
  let h3_r : NmSlot ℕ :=
    { status := .retired (.internal (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 4)), ver := 1 }
  let h4_l : NmSlot ℕ := { status := .live (.leaf (some 20)), ver := 1 }
  let h4_r : NmSlot ℕ := { status := .retired (.leaf (some 20)), ver := 1 }
  let h4_f : NmSlot ℕ := { status := .freed, ver := 1 }
  let s0 : NmState (Fin 2) ℕ := nmInit (Fin 2) ℕ
  let s1 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH5 h0_3 h1_l h2_l h3_c h4_l, nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s2 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH5 h0_3 h1_l h2_l h3_fl h4_l, nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s3 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH5 h0_3 h1_l h2_l h3_ft h4_l, nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s4 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH5 h0_3 h1_l h2_l h3_ft h4_l,
     nmExMkHp none (some 0) (some 0) (some 0) (some 0), nmExMkTh (.atNode 5 0 .left 0 0 0)⟩
  let s5 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH5 h0_3 h1_l h2_l h3_ft h4_l,
     nmExMkHp (some 3) (some 0) (some 0) (some 0) (some 0),
     nmExMkTh (.validate 5 0 .left 0 0 0 .left (NmEdge.clean 3))⟩
  let s6 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH5 h0_3 h1_l h2_l h3_ft h4_l,
     nmExMkHp (some 3) (some 3) (some 0) (some 3) (some 0), nmExMkTh (.atNode 5 0 .left 3 0 3)⟩
  let s7 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH5 h0_1 h1_l h2_l h3_r h4_r,
     nmExMkHp (some 3) (some 3) (some 0) (some 3) (some 0), nmExMkTh (.atNode 5 0 .left 3 0 3)⟩
  have h1 : nmStep mode s0 (.insertLeaf p1 0 .left 3 4 10 20) s1 := by
    convert nmStep.insertLeaf (mode := mode) (s := s0) (p := p1) (parent := 0) (dir := .left)
      (newInt := 3) (newLeaf := 4) (oldLeaf := 1) (rk := 10) (k := 20)
      (prk := none) (el := NmEdge.clean 1) (er := NmEdge.clean 2)
      rfl rfl ⟨none, rfl⟩ (Or.inl rfl) (Or.inl rfl) (by decide) using 1
    refine NmState.ext ?_ ?_ ?_
    · funext a; rcases a with _ | _ | _ | _ | _ | a
      · simp [s0, s1, nmExMkH5, h0_3]
      · simp [s0, s1, nmExMkH5, h1_l]
      · simp [s0, s1, nmExMkH5, h2_l]
      · simp [s0, s1, nmExMkH5, h3_c]
      · simp [s0, s1, nmExMkH5, h4_l]
      · simp [s0, s1, nmExMkH5]
    · exact nmExMkHp_none_eq
    · funext a; simp [s0, s1, nmExMkTh]
  have h2 : nmStep mode s1 (.flagLeaf p1 3 .right) s2 := by
    convert nmStep.flagLeaf (mode := mode) (s := s1) (p := p1) (parent := 3) (leafAddr := 4)
      (dir := .right) (prk := some 10) (el := NmEdge.clean 1) (er := NmEdge.clean 4)
      (by decide) rfl rfl ⟨some 20, rfl⟩ using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;> simp [s1, s2, nmExMkH5, h3_c, h3_fl]
  have h3 : nmStep mode s2 (.tagSibling p1 3 .left) s3 := by
    convert nmStep.tagSibling (mode := mode) (s := s2) (p := p1) (parent := 3) (sibAddr := 1)
      (deadLeaf := 4) (dir := .left) (prk := some 10) (el := NmEdge.clean 1)
      (er := NmEdge.mkFlagged 4) (by decide) rfl rfl rfl using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;> simp [s2, s3, nmExMkH5, h3_fl, h3_ft]
  have h4 : nmStep mode s3 (.start p0 5) s4 := by
    convert nmStep.start (mode := mode) (s := s3) (p := p0) (key := 5) rfl using 1
    refine NmState.ext rfl (nmExMkHp_reset _ _ _ _ _) ?_
    simpa [nmRootAddr_eq_zero] using nmExMkTh_update .idle (.atNode 5 0 .left 0 0 0)
  have h5 : nmStep mode s4 (.readChild p0 .left) s5 := by
    convert nmStep.readChild_internal (mode := mode) (s := s4) (p := p0) (key := 5)
      (anc := 0) (succ := 0) (par := 0) (curr := 0) (dirA := .left) (dir := .left)
      (e := NmEdge.clean 3) rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setCurrent _ _ _ _ _ _) (nmExMkTh_update _ _)
  have h6 : nmStep mode s5 (.validateChild p0) s6 := by
    convert nmStep.validate_clean_ok (mode := mode) (s := s5) (p := p0) (key := 5)
      (anc := 0) (succ := 0) (par := 0) (curr := 0) (dirA := .left) (dir := .left)
      (e := NmEdge.clean 3) rfl rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setClean _ _ _ _ _ _ _) (nmExMkTh_update _ _)
  have hch3 : NmTaggedChain s6.heap 3 [3] [4] 1 :=
    NmTaggedChain.single 3 4 1 (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 4) .left
      rfl rfl rfl ⟨some 20, rfl⟩
  have h7 : nmStep mode s6 (.unlinkTaggedChain p1 0 .left [3] [4] 1) s7 := by
    convert nmStep.unlinkTaggedChain (mode := mode) (s := s6) (p := p1) (anc := 0) (first := 3)
      (surv := 1) (dirA := .left) (rest := []) (deadLeaves := [4]) (ark := none)
      (el := NmEdge.clean 3) (er := NmEdge.clean 2) rfl rfl hch3 using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;>
      simp [s6, s7, nmExMkH5, h0_3, h0_1, h3_ft, h3_r, h4_l, h4_r]
  have hunprot4 : ¬ IsProtected s7.hp 4 :=
    nmExMkHp_not_protected (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : nmStep mode s7 (.reclaim 4) nmCommonTarget := by
    convert nmStep.reclaim (mode := mode) (s := s7) (addr := 4)
      (nd := .leaf (some 20)) rfl hunprot4 using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | a <;>
      simp [s7, nmCommonTarget, nmExMkH5, h0_1, h1_l, h2_l, h3_r, h4_r]
  exact ⟨_, LTS.MTr.stepL h1 <| LTS.MTr.stepL h2 <| LTS.MTr.stepL h3 <| LTS.MTr.stepL h4 <|
    LTS.MTr.stepL h5 <| LTS.MTr.stepL h6 <| LTS.MTr.stepL h7 <| LTS.MTr.stepL h8 LTS.MTr.refl⟩

/-- **Necessity of checking `flagged` in addition to `tagged`** (`main.tex:418`):
In `nmLTS .taggedOnly (Fin 2) ℕ` — which runs SCOT's ancestor→successor validation on `tagged`
edges but skips it on `flagged` edges — there is a reachable state `s` and transition `s →[lbl] s'`
where Thread 0 reads a flagged edge from retired internal node `3` to already-freed leaf `4`,
passes local edge validation, and dereferences the freed leaf `4` (use-after-free). -/
theorem nmTree_tagged_only_flagged_leaf_use_after_free :
    ∃ (tr : List (NmLabel (Fin 2) ℕ)) (s s' : NmState (Fin 2) ℕ)
      (lbl : NmLabel (Fin 2) ℕ) (addr : ℕ),
      (nmLTS .taggedOnly (Fin 2) ℕ).MTr (nmInit (Fin 2) ℕ) tr s ∧
      (nmLTS .taggedOnly (Fin 2) ℕ).Tr s lbl s' ∧
      addr ∈ NmDerefAddrs .taggedOnly s lbl ∧
      (s.heap addr).status = .freed := by
  obtain ⟨tr0, hreach0⟩ := nm_common_prefix .taggedOnly
  let p0 : Fin 2 := 0
  let s8 := nmCommonTarget
  let s9 : NmState (Fin 2) ℕ :=
    { s8 with
      hp := nmExMkHp (some 4) (some 3) (some 0) (some 3) (some 0)
      threads := nmExMkTh (.validate 5 0 .left 3 0 3 .right (NmEdge.mkFlagged 4)) }
  let s10 : NmState (Fin 2) ℕ :=
    { s8 with
      hp := nmExMkHp (some 4) (some 4) (some 3) (some 3) (some 0)
      threads := nmExMkTh (.atNode 5 0 .left 3 3 4) }
  let s11 : NmState (Fin 2) ℕ :=
    { s8 with hp := nmExMkHp none none none none none, threads := nmExMkTh .idle }
  have h9 : nmStep .taggedOnly s8 (.readChild p0 .right) s9 := by
    convert nmStep.readChild_internal (mode := .taggedOnly) (s := s8) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 0) (curr := 3) (dirA := .left) (dir := .right)
      (e := NmEdge.mkFlagged 4) rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setCurrent _ _ _ _ _ _) (nmExMkTh_update _ _)
  have h10 : nmStep .taggedOnly s9 (.validateChild p0) s10 := by
    convert nmStep.validate_marked_local_ok (mode := .taggedOnly) (s := s9) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 0) (curr := 3) (dirA := .left) (dir := .right)
      (e := NmEdge.mkFlagged 4) rfl rfl rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setMarked _ _ _ _ _ _ _) (nmExMkTh_update _ _)
  have h11 : nmStep .taggedOnly s10 (.readChild p0 .left) s11 := by
    convert nmStep.readChild_leaf (mode := .taggedOnly) (s := s10) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 3) (curr := 4) (dirA := .left) (dir := .left)
      rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_clear _ _ _ _ _) (nmExMkTh_update _ _)
  have hreach : (nmLTS .taggedOnly (Fin 2) ℕ).MTr (nmInit (Fin 2) ℕ)
      ((tr0 ++ [.readChild p0 .right]) ++ [.validateChild p0]) s10 :=
    LTS.MTr.stepR _ (LTS.MTr.stepR _ hreach0 h9) h10
  exact ⟨_, s10, s11, .readChild p0 .left, 4, hreach, h11, by simp [s10, nmExMkTh, p0], rfl⟩

/-- **Incompatibility of Natarajan-Mittal tree with naive HP** (`main.tex:186-188, 311, 451`):
In `nmLTS .naive (Fin 2) ℕ` — omitting SCOT's ancestor→successor check — traversing a two-edge
tagged chain `[3, 5]` (with flagged leaves `4, 6`) excised in one CAS allows SMR to free
unprotected internal node `5` while naive HP validation against the intact tagged edge `3.left`
falsely succeeds, causing a reachable use-after-free on `5`. -/
theorem nmTree_naive_hp_use_after_free :
    ∃ (tr : List (NmLabel (Fin 2) ℕ)) (s s' : NmState (Fin 2) ℕ)
      (lbl : NmLabel (Fin 2) ℕ) (addr : ℕ),
      (nmLTS .naive (Fin 2) ℕ).MTr (nmInit (Fin 2) ℕ) tr s ∧
      (nmLTS .naive (Fin 2) ℕ).Tr s lbl s' ∧
      addr ∈ NmDerefAddrs .naive s lbl ∧
      (s.heap addr).status = .freed := by
  let p0 : Fin 2 := 0
  let p1 : Fin 2 := 1
  let un : NmSlot ℕ := { status := .unallocated, ver := 0 }
  let h0_1 : NmSlot ℕ :=
    { status := .live (.internal none (NmEdge.clean 1) (NmEdge.clean 2)), ver := 1 }
  let h0_3 : NmSlot ℕ :=
    { status := .live (.internal none (NmEdge.clean 3) (NmEdge.clean 2)), ver := 1 }
  let h1_l : NmSlot ℕ := { status := .live (.leaf none), ver := 1 }
  let h2_l : NmSlot ℕ := { status := .live (.leaf none), ver := 1 }
  let h3_1 : NmSlot ℕ :=
    { status := .live (.internal (some 20) (NmEdge.clean 1) (NmEdge.clean 4)), ver := 1 }
  let h3_5 : NmSlot ℕ :=
    { status := .live (.internal (some 20) (NmEdge.clean 5) (NmEdge.clean 4)), ver := 1 }
  let h3_fl : NmSlot ℕ :=
    { status := .live (.internal (some 20) (NmEdge.clean 5) (NmEdge.mkFlagged 4)), ver := 1 }
  let h3_ft : NmSlot ℕ :=
    { status := .live (.internal (some 20) (NmEdge.mkTagged 5) (NmEdge.mkFlagged 4)), ver := 1 }
  let h3_r : NmSlot ℕ :=
    { status := .retired (.internal (some 20) (NmEdge.mkTagged 5) (NmEdge.mkFlagged 4)), ver := 1 }
  let h4_l : NmSlot ℕ := { status := .live (.leaf (some 25)), ver := 1 }
  let h4_r : NmSlot ℕ := { status := .retired (.leaf (some 25)), ver := 1 }
  let h5_c : NmSlot ℕ :=
    { status := .live (.internal (some 10) (NmEdge.clean 1) (NmEdge.clean 6)), ver := 1 }
  let h5_fl : NmSlot ℕ :=
    { status := .live (.internal (some 10) (NmEdge.clean 1) (NmEdge.mkFlagged 6)), ver := 1 }
  let h5_ft : NmSlot ℕ :=
    { status := .live (.internal (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 6)), ver := 1 }
  let h5_r : NmSlot ℕ :=
    { status := .retired (.internal (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 6)), ver := 1 }
  let h5_f : NmSlot ℕ := { status := .freed, ver := 1 }
  let h6_l : NmSlot ℕ := { status := .live (.leaf (some 15)), ver := 1 }
  let h6_r : NmSlot ℕ := { status := .retired (.leaf (some 15)), ver := 1 }
  let s0 : NmState (Fin 2) ℕ := nmInit (Fin 2) ℕ
  let s1 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_1 h4_l un un, nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s2 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_5 h4_l h5_c h6_l,
     nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s3 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_fl h4_l h5_c h6_l,
     nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s4 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_ft h4_l h5_c h6_l,
     nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s5 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_ft h4_l h5_fl h6_l,
     nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s6 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_ft h4_l h5_ft h6_l,
     nmExMkHp none none none none none, nmExMkTh .idle⟩
  let s7 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_ft h4_l h5_ft h6_l,
     nmExMkHp none (some 0) (some 0) (some 0) (some 0), nmExMkTh (.atNode 5 0 .left 0 0 0)⟩
  let s8 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_ft h4_l h5_ft h6_l,
     nmExMkHp (some 3) (some 0) (some 0) (some 0) (some 0),
     nmExMkTh (.validate 5 0 .left 0 0 0 .left (NmEdge.clean 3))⟩
  let s9 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_3 h1_l h2_l h3_ft h4_l h5_ft h6_l,
     nmExMkHp (some 3) (some 3) (some 0) (some 3) (some 0), nmExMkTh (.atNode 5 0 .left 3 0 3)⟩
  let s10 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_1 h1_l h2_l h3_r h4_r h5_r h6_r,
     nmExMkHp (some 3) (some 3) (some 0) (some 3) (some 0), nmExMkTh (.atNode 5 0 .left 3 0 3)⟩
  let s11 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_1 h1_l h2_l h3_r h4_r h5_f h6_r,
     nmExMkHp (some 3) (some 3) (some 0) (some 3) (some 0), nmExMkTh (.atNode 5 0 .left 3 0 3)⟩
  let s12 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_1 h1_l h2_l h3_r h4_r h5_f h6_r,
     nmExMkHp (some 5) (some 3) (some 0) (some 3) (some 0),
     nmExMkTh (.validate 5 0 .left 3 0 3 .left (NmEdge.mkTagged 5))⟩
  let s13 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_1 h1_l h2_l h3_r h4_r h5_f h6_r,
     nmExMkHp (some 5) (some 5) (some 3) (some 3) (some 0), nmExMkTh (.atNode 5 0 .left 3 3 5)⟩
  let s14 : NmState (Fin 2) ℕ :=
    ⟨nmExMkH7 h0_1 h1_l h2_l h3_r h4_r h5_f h6_r,
     nmExMkHp none none none none none, nmExMkTh .idle⟩
  have h1 : nmStep .naive s0 (.insertLeaf p1 0 .left 3 4 20 25) s1 := by
    convert nmStep.insertLeaf (mode := .naive) (s := s0) (p := p1) (parent := 0) (dir := .left)
      (newInt := 3) (newLeaf := 4) (oldLeaf := 1) (rk := 20) (k := 25)
      (prk := none) (el := NmEdge.clean 1) (er := NmEdge.clean 2)
      rfl rfl ⟨none, rfl⟩ (Or.inl rfl) (Or.inl rfl) (by decide) using 1
    refine NmState.ext ?_ nmExMkHp_none_eq (by funext a; simp [s0, s1, nmExMkTh])
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a
    · simp [s0, s1, nmExMkH7, h0_3]
    · simp [s0, s1, nmExMkH7, h1_l]
    · simp [s0, s1, nmExMkH7, h2_l]
    · simp [s0, s1, nmExMkH7, h3_1]
    · simp [s0, s1, nmExMkH7, h4_l]
    · simp [s0, s1, nmExMkH7, un]
    · simp [s0, s1, nmExMkH7, un]
    · simp [s0, s1, nmExMkH7]
  have h2 : nmStep .naive s1 (.insertLeaf p1 3 .left 5 6 10 15) s2 := by
    convert nmStep.insertLeaf (mode := .naive) (s := s1) (p := p1) (parent := 3) (dir := .left)
      (newInt := 5) (newLeaf := 6) (oldLeaf := 1) (rk := 10) (k := 15)
      (prk := some 20) (el := NmEdge.clean 1) (er := NmEdge.clean 4)
      rfl rfl ⟨none, rfl⟩ (Or.inl rfl) (Or.inl rfl) (by decide) using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a <;>
      simp [s1, s2, nmExMkH7, h3_1, h3_5, h5_c, h6_l, un]
  have h3 : nmStep .naive s2 (.flagLeaf p1 3 .right) s3 := by
    convert nmStep.flagLeaf (mode := .naive) (s := s2) (p := p1) (parent := 3) (leafAddr := 4)
      (dir := .right) (prk := some 20) (el := NmEdge.clean 5) (er := NmEdge.clean 4)
      (by decide) rfl rfl ⟨some 25, rfl⟩ using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a <;> simp [s2, s3, nmExMkH7, h3_5, h3_fl]
  have h4 : nmStep .naive s3 (.tagSibling p1 3 .left) s4 := by
    convert nmStep.tagSibling (mode := .naive) (s := s3) (p := p1) (parent := 3) (sibAddr := 5)
      (deadLeaf := 4) (dir := .left) (prk := some 20) (el := NmEdge.clean 5)
      (er := NmEdge.mkFlagged 4) (by decide) rfl rfl rfl using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a <;> simp [s3, s4, nmExMkH7, h3_fl, h3_ft]
  have h5 : nmStep .naive s4 (.flagLeaf p1 5 .right) s5 := by
    convert nmStep.flagLeaf (mode := .naive) (s := s4) (p := p1) (parent := 5) (leafAddr := 6)
      (dir := .right) (prk := some 10) (el := NmEdge.clean 1) (er := NmEdge.clean 6)
      (by decide) rfl rfl ⟨some 15, rfl⟩ using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a <;> simp [s4, s5, nmExMkH7, h5_c, h5_fl]
  have h6 : nmStep .naive s5 (.tagSibling p1 5 .left) s6 := by
    convert nmStep.tagSibling (mode := .naive) (s := s5) (p := p1) (parent := 5) (sibAddr := 1)
      (deadLeaf := 6) (dir := .left) (prk := some 10) (el := NmEdge.clean 1)
      (er := NmEdge.mkFlagged 6) (by decide) rfl rfl rfl using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a <;> simp [s5, s6, nmExMkH7, h5_fl, h5_ft]
  have h7 : nmStep .naive s6 (.start p0 5) s7 := by
    convert nmStep.start (mode := .naive) (s := s6) (p := p0) (key := 5) rfl using 1
    refine NmState.ext rfl (nmExMkHp_reset _ _ _ _ _) ?_
    simpa [nmRootAddr_eq_zero] using nmExMkTh_update .idle (.atNode 5 0 .left 0 0 0)
  have h8 : nmStep .naive s7 (.readChild p0 .left) s8 := by
    convert nmStep.readChild_internal (mode := .naive) (s := s7) (p := p0) (key := 5)
      (anc := 0) (succ := 0) (par := 0) (curr := 0) (dirA := .left) (dir := .left)
      (e := NmEdge.clean 3) rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setCurrent _ _ _ _ _ _) (nmExMkTh_update _ _)
  have h9 : nmStep .naive s8 (.validateChild p0) s9 := by
    convert nmStep.validate_clean_ok (mode := .naive) (s := s8) (p := p0) (key := 5)
      (anc := 0) (succ := 0) (par := 0) (curr := 0) (dirA := .left) (dir := .left)
      (e := NmEdge.clean 3) rfl rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setClean _ _ _ _ _ _ _) (nmExMkTh_update _ _)
  have hch35 : NmTaggedChain s9.heap 3 [3, 5] [4, 6] 1 :=
    NmTaggedChain.cons 3 5 4 1 [5] [6] (some 20) (NmEdge.mkTagged 5) (NmEdge.mkFlagged 4) .left
      rfl rfl rfl ⟨some 25, rfl⟩
      (NmTaggedChain.single 5 6 1 (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 6) .left
        rfl rfl rfl ⟨some 15, rfl⟩)
  have h10 : nmStep .naive s9 (.unlinkTaggedChain p1 0 .left [3, 5] [4, 6] 1) s10 := by
    convert nmStep.unlinkTaggedChain (mode := .naive) (s := s9) (p := p1) (anc := 0) (first := 3)
      (surv := 1) (dirA := .left) (rest := [5]) (deadLeaves := [4, 6]) (ark := none)
      (el := NmEdge.clean 3) (er := NmEdge.clean 2) rfl rfl hch35 using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a <;>
      simp [s9, s10, nmExMkH7, h0_3, h0_1, h3_ft, h3_r, h4_l, h4_r, h5_ft, h5_r, h6_l, h6_r]
  have hunprot5 : ¬ IsProtected s10.hp 5 :=
    nmExMkHp_not_protected (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 : nmStep .naive s10 (.reclaim 5) s11 := by
    convert nmStep.reclaim (mode := .naive) (s := s10) (addr := 5)
      (nd := .internal (some 10) (NmEdge.mkTagged 1) (NmEdge.mkFlagged 6)) rfl hunprot5 using 1
    refine NmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | _ | _ | _ | _ | _ | a <;> simp [s10, s11, nmExMkH7, h5_r, h5_f]
  have h12 : nmStep .naive s11 (.readChild p0 .left) s12 := by
    convert nmStep.readChild_internal (mode := .naive) (s := s11) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 0) (curr := 3) (dirA := .left) (dir := .left)
      (e := NmEdge.mkTagged 5) rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setCurrent _ _ _ _ _ _) (nmExMkTh_update _ _)
  have h13 : nmStep .naive s12 (.validateChild p0) s13 := by
    convert nmStep.validate_marked_local_ok (mode := .naive) (s := s12) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 0) (curr := 3) (dirA := .left) (dir := .left)
      (e := NmEdge.mkTagged 5) rfl rfl rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setMarked _ _ _ _ _ _ _) (nmExMkTh_update _ _)
  have h14 : nmStep .naive s13 (.readChild p0 .left) s14 := by
    convert nmStep.readChild_leaf (mode := .naive) (s := s13) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 3) (curr := 5) (dirA := .left) (dir := .left)
      rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_clear _ _ _ _ _) (nmExMkTh_update _ _)
  have hreach : (nmLTS .naive (Fin 2) ℕ).MTr s0
      [.insertLeaf p1 0 .left 3 4 20 25, .insertLeaf p1 3 .left 5 6 10 15,
       .flagLeaf p1 3 .right, .tagSibling p1 3 .left, .flagLeaf p1 5 .right,
       .tagSibling p1 5 .left, .start p0 5, .readChild p0 .left, .validateChild p0,
       .unlinkTaggedChain p1 0 .left [3, 5] [4, 6] 1, .reclaim 5,
       .readChild p0 .left, .validateChild p0] s13 :=
    LTS.MTr.stepL h1 <| LTS.MTr.stepL h2 <| LTS.MTr.stepL h3 <| LTS.MTr.stepL h4 <|
      LTS.MTr.stepL h5 <| LTS.MTr.stepL h6 <| LTS.MTr.stepL h7 <| LTS.MTr.stepL h8 <|
      LTS.MTr.stepL h9 <| LTS.MTr.stepL h10 <| LTS.MTr.stepL h11 <| LTS.MTr.stepL h12 <|
      LTS.MTr.stepL h13 LTS.MTr.refl
  exact ⟨_, s13, s14, .readChild p0 .left, 5, hreach, h14, by simp [s13, nmExMkTh, p0], rfl⟩

/-- **Unconditional non-vacuity witness for `nmLTS .scot`**:
Demonstrates a concrete 2-thread execution in `nmLTS .scot (Fin 2) ℕ` exercising leaf insertion,
flagging, sibling tagging, tagged-chain unlinking and retirement, SMR freeing of leaf `4`, and
SCOT safely detecting that `ancestor (0)` no longer points to `successor (3)` when encountering
flagged leaf `4`, restarting cleanly at `nmRootAddr = 0` without dereferencing freed `4`. -/
theorem nmTree_scot_nonvacuity :
    ∃ (tr : List (NmLabel (Fin 2) ℕ)) (s : NmState (Fin 2) ℕ),
      (nmLTS .scot (Fin 2) ℕ).MTr (nmInit (Fin 2) ℕ) tr s ∧
      (s.heap 4).status = .freed ∧
      s.threads 0 = .atNode 5 nmRootAddr .left nmRootAddr nmRootAddr nmRootAddr := by
  obtain ⟨tr0, hreach0⟩ := nm_common_prefix .scot
  let p0 : Fin 2 := 0
  let s8 := nmCommonTarget
  let s9 : NmState (Fin 2) ℕ :=
    { s8 with
      hp := nmExMkHp (some 4) (some 3) (some 0) (some 3) (some 0)
      threads := nmExMkTh (.validate 5 0 .left 3 0 3 .right (NmEdge.mkFlagged 4)) }
  let s10 : NmState (Fin 2) ℕ :=
    { s8 with
      hp := nmExMkHp none (some 0) (some 0) (some 0) (some 0)
      threads := nmExMkTh (.atNode 5 0 .left 0 0 0) }
  have h9 : nmStep .scot s8 (.readChild p0 .right) s9 := by
    convert nmStep.readChild_internal (mode := .scot) (s := s8) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 0) (curr := 3) (dirA := .left) (dir := .right)
      (e := NmEdge.mkFlagged 4) rfl rfl using 1
    refine NmState.ext rfl (nmExMkHp_setCurrent _ _ _ _ _ _) (nmExMkTh_update _ _)
  have h10 : nmStep .scot s9 (.validateChild p0) s10 := by
    convert nmStep.validate_fail (mode := .scot) (s := s9) (p := p0) (key := 5)
      (anc := 0) (succ := 3) (par := 0) (curr := 3) (dirA := .left) (dir := .right)
      (e := NmEdge.mkFlagged 4) rfl (by decide) using 1
    refine NmState.ext rfl (nmExMkHp_reset _ _ _ _ _) ?_
    simpa [nmRootAddr_eq_zero] using nmExMkTh_update _ (.atNode 5 0 .left 0 0 0)
  exact ⟨_, s10, LTS.MTr.stepR _ (LTS.MTr.stepR _ hreach0 h9) h10, rfl, rfl⟩

end Papers.arxiv_2504_06254
