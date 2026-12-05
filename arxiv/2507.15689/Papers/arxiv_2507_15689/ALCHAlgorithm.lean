module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCHMosStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Semantic Correctness and Double-Exponential DAG Size Bound for ALCH

This module proves semantic soundness, fixed-point completeness, and the double-exponential DAG
size bound for the executable ALCH mosaic-elimination interpolant algorithm defined in
`ALCHMosStep`.

## Main definitions

* `Papers.arxiv_2507_15689.SemSepEntry`: semantic partial-separator invariant on DAG nodes.
* `Papers.arxiv_2507_15689.decodeMosaicALCH`: decode a mosaic bitmask into a set of ALCH types.

## Main results

* `Papers.arxiv_2507_15689.alchMosElimOneStep_sem_spec`: semantic invariant preservation for one
  step of executable ALCH mosaic elimination.
* `Papers.arxiv_2507_15689.alchMosElimOneStep_fixedPoint`: fixed-point characterization after
  `nMos` elimination steps.
* `Papers.arxiv_2507_15689.alchInterpolantDAG_correct`: soundness and completeness of
  `alchInterpolantDAG`.
* `Papers.arxiv_2507_15689.alchInterpolantDAG_size_le`: double-exponential DAG size bound.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

universe u

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem list_headD_mem_of_not_isEmpty {α : Type*} {l : List α} (d : α)
    (h : !l.isEmpty = true) : l.headD d ∈ l := by
  cases l with
  | nil => simp at h
  | cons x xs => simp


/-- Semantic partial-separator invariant for one entry `(m, idxs)` in `sepTable` over `nodes`. -/
def SemSepEntry (q : ALCHQuery) (rTypes : List ℕ) (nodes : List (DAGNode ℕ ℕ))
    (m : ℕ) (idxs : List ℕ) : Prop :=
  (∀ j < rTypes.length, m.testBit j = true →
    EntailsALCH.{u} q.toOntology (typeConj (decodeTypeALCH q (rTypes.getD j 0)))
      (dagUnfoldAt nodes (idxs.getD j 0))) ∧
  ¬ ∃ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain), I.ModelsALCH q.toOntology ∧
    ∀ j < rTypes.length, m.testBit j = true →
      d ∈ (dagUnfoldAt nodes (idxs.getD j 0)).eval I

/-- Decode a mosaic bitmask `m < 2 ^ rTypes.length` into a `Finset` of ALCH types. -/
noncomputable def decodeMosaicALCH (q : ALCHQuery) (rTypes : List ℕ) (m : ℕ) :
    Finset (Finset (Concept ℕ ℕ)) :=
  (((List.range rTypes.length).filter fun j => m.testBit j).map
    fun j => decodeTypeALCH q (rTypes.getD j 0)).toFinset

private theorem mem_decodeMosaicALCH_iff (q : ALCHQuery) (rTypes : List ℕ) (m : ℕ)
    (t : Finset (Concept ℕ ℕ)) :
    t ∈ decodeMosaicALCH q rTypes m ↔
      ∃ j < rTypes.length, m.testBit j = true ∧ decodeTypeALCH q (rTypes.getD j 0) = t := by
  simp [decodeMosaicALCH, and_assoc]

private theorem exists_mask_of_subset_range (K : ℕ) (P : ℕ → Bool) :
    ∃ m < 2 ^ K, ∀ j < K, m.testBit j = P j :=
  ⟨(List.range K).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0,
    testBit_encodeList K P⟩

/-- Semantic invariant preservation for one step of `alchMosElimOneStep`. -/
theorem alchMosElimOneStep_sem_spec (q : ALCHQuery) {pad : ℕ}
    (hpad : 2 ^ (subListALCH q.toRaw).length ≤ pad)
    (hpad2 : 2 ^ (alchTypeElimExec q.toRaw pad).length ≤ pad)
    (st : List (ℕ × List ℕ) × List (DAGNode ℕ ℕ))
    (hInv : GenericMosInv q.toRaw (alchTypeElimExec q.toRaw pad)
      (cappedTwoPow (alchTypeElimExec q.toRaw pad).length pad) st)
    (hSem : ∀ e ∈ st.1, SemSepEntry.{u} q (alchTypeElimExec q.toRaw pad) st.2 e.1 e.2) :
    let sub := subListALCH q.toRaw
    let roles := allRolesALCH q.toRaw
    let rTypes := alchTypeElimExec q.toRaw pad
    let nMos := cappedTwoPow rTypes.length pad
    let st' := alchMosElimOneStep q.toRaw sub roles rTypes nMos st
    ∀ e ∈ st'.1, SemSepEntry.{u} q rTypes st'.2 e.1 e.2 := by
  classical
  set sub := subListALCH q.toRaw
  set roles := allRolesALCH q.toRaw
  set rTypes := alchTypeElimExec q.toRaw pad
  set nMos := cappedTwoPow rTypes.length pad
  have hnMosEq : nMos = 2 ^ rTypes.length := cappedTwoPow_eq_of_le hpad2
  have hRealOfIdx : ∀ j < rTypes.length,
      IsRealizableTypeALCH.{u} q.toOntology (alchSub q.toOntology q.C₀ (.neg q.D₀))
        (decodeTypeALCH q (rTypes.getD j 0)) := by
    intro j hj
    have hMem : rTypes.getD j 0 ∈ rTypes := by
      rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj
    exact ((mem_alchTypeElimExec_iff_realizable.{u} q hpad _).mp hMem).2
  have hIdxOfReal : ∀ (I : Interpretation.{u} ℕ ℕ) (hI : I.ModelsALCH q.toOntology) (d : I.Domain),
      ∃ j < rTypes.length,
        decodeTypeALCH q (rTypes.getD j 0) =
          typeOf (alchSub q.toOntology q.C₀ (.neg q.D₀)) I d := by
    intro I hI d
    let S := alchSub q.toOntology q.C₀ (.neg q.D₀)
    have hMaskMem : encodeTypeALCH q (typeOf S I d) ∈ rTypes :=
      (mem_alchTypeElimExec_iff_realizable.{u} q hpad _).mpr
        ⟨encodeTypeALCH_lt q _, by
          rw [decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I d), isRealizableTypeALCH_iff]
          exact ⟨I, d, hI, rfl⟩⟩
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hMaskMem
    refine ⟨j, hj, ?_⟩
    rw [list_getD_eq_getElem _ _ _ hj, hjEq]
    exact decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I d)
  rcases (genericMosInv_iff _ _ _ _).mp hInv with ⟨hwf, hSig, hNodup, hEntries⟩
  have hPreserveOld : ∀ {nodes' : List (DAGNode ℕ ℕ)} {ext : List (DAGNode ℕ ℕ)},
      nodes' = st.2 ++ ext →
      ∀ e ∈ st.1, SemSepEntry.{u} q rTypes nodes' e.1 e.2 := by
    intro nodes' ext hext e he
    rcases hSem e he with ⟨hEnt, hInc⟩
    have hUnf : ∀ j < rTypes.length,
        dagUnfoldAt nodes' (e.2.getD j 0) = dagUnfoldAt st.2 (e.2.getD j 0) := fun j hj => by
      rw [hext]
      exact dagUnfoldAt_append hwf ((hEntries e he).2.2 j hj)
    refine ⟨fun j hj hm => ?_, fun ⟨I, d, hI, hAll⟩ => hInc ⟨I, d, hI, fun j hj hm => ?_⟩⟩
    · rw [hUnf j hj]; exact hEnt j hj hm
    · rw [← hUnf j hj]; exact hAll j hj hm
  let badAtList := (List.range nMos).filter fun m =>
    !(isMosElim st.1 m) && isBadAtomic q.toRaw sub rTypes m
  by_cases hAt : (!badAtList.isEmpty) = true
  · have hmMem := list_headD_mem_of_not_isEmpty 0 hAt
    rcases List.mem_filter.mp hmMem with ⟨_, hmCond⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmCond
    let m := badAtList.headD 0
    have hAWit : !((q.toRaw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A).isEmpty) =
        true := by
      have hmBad := hmCond.2
      rw [isBadAtomic_eq] at hmBad
      rcases List.any_eq_true.mp hmBad with ⟨A, hAMem, hAW⟩
      cases hfl : q.toRaw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A
      · exact False.elim ((List.ne_nil_of_mem (List.mem_filter.mpr ⟨hAMem, hAW⟩)) hfl)
      · rfl
    let A := (q.toRaw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A).headD 0
    have hAFl := List.mem_filter.mp (list_headD_mem_of_not_isEmpty 0 hAWit)
    have hAMem : A ∈ q.toRaw.2.2.1 := hAFl.1
    have hAW : isBadAtomicWitness sub rTypes m A = true := hAFl.2
    have hStepEq : alchMosElimOneStep q.toRaw sub roles rTypes nMos st =
        ((m, (buildAtomicStep sub rTypes st.2 A).1) :: st.1,
          (buildAtomicStep sub rTypes st.2 A).2) := by
      rw [alchMosElimOneStep_eq]
      dsimp only
      change (if !badAtList.isEmpty then _ else _) = _
      simp only [hAt, ↓reduceIte]
      rfl
    dsimp only
    rw [hStepEq]
    intro e he
    rcases List.mem_cons.mp he with rfl | heOld
    · rw [isBadAtomicWitness_eq] at hAW
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, List.mem_range,
        Bool.not_eq_true'] at hAW
      rcases hAW with ⟨hASubTok, ⟨j₁, hj₁, hm1, hA1⟩, ⟨j₂, hj₂, hm2, hA2⟩⟩
      have hAS : Concept.atom A ∈ alchSub q.toOntology q.C₀ (.neg q.D₀) := by
        rw [← mem_subListALCH_iff q (.atom A), Concept.toPrefixTokens_atom]
        exact hASubTok
      have hwf1 : DAGNodesWF (st.2 ++ [.atom A]) :=
        dagNodesWF_append_one hwf (ConceptDAG.nodeWellFormed_atom _ _)
      have hNodesEq : (buildAtomicStep sub rTypes st.2 A).2 =
          (st.2 ++ [.atom A]) ++ [.neg st.2.length] := by rw [buildAtomicStep_eq]; simp
      have hUnfPos : dagUnfoldAt (buildAtomicStep sub rTypes st.2 A).2 st.2.length = .atom A := by
        rw [hNodesEq, dagUnfoldAt_append hwf1 (by simp)]
        exact dagUnfoldAt_concat_last hwf (.atom A) (ConceptDAG.nodeWellFormed_atom _ _)
      have hUnfNeg : dagUnfoldAt (buildAtomicStep sub rTypes st.2 A).2 (st.2.length + 1) =
          .neg (.atom A) := by
        rw [hNodesEq]
        have hlen1 : (st.2 ++ [DAGNode.atom A]).length = st.2.length + 1 := by simp
        have hu := dagUnfoldAt_concat_last hwf1 (.neg st.2.length)
          ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by rw [hlen1]; omega))
        dsimp only at hu
        rw [hlen1] at hu
        have hu0 : dagUnfoldAt (st.2 ++ [.atom A]) st.2.length = .atom A :=
          dagUnfoldAt_concat_last hwf (.atom A) (ConceptDAG.nodeWellFormed_atom _ _)
        rw [hu, hu0]
      constructor
      · intro j hj _
        rw [entailsALCH_iff]
        intro I hI d hdt
        have hIdxEq : (buildAtomicStep sub rTypes st.2 A).1.getD j 0 =
            if (rTypes.getD j 0).testBit (sub.idxOf [(1, A, 0)]) then st.2.length
            else st.2.length + 1 := by
          rw [buildAtomicStep_eq]
          rw [list_getD_eq_getElem _ _ _ (by simpa using hj)]
          simp [List.getElem_map, List.getElem_range]
        rw [hIdxEq]
        split_ifs with hbit
        · rw [hUnfPos]
          have hAM : Concept.atom A ∈ decodeTypeALCH q (rTypes.getD j 0) :=
            (decodeTypeALCH_mem_iff q _ (.atom A)).mpr
              ⟨hAS, by rw [Concept.toPrefixTokens_atom]; exact hbit⟩
          exact (mem_eval_typeConj.mp hdt) (.atom A) hAM
        · rw [hUnfNeg]
          have hNotA : Concept.atom A ∉ decodeTypeALCH q (rTypes.getD j 0) := by
            intro hIn
            have := ((decodeTypeALCH_mem_iff q _ (.atom A)).mp hIn).2
            rw [Concept.toPrefixTokens_atom] at this
            exact hbit this
          rcases (isRealizableTypeALCH_iff.mp (hRealOfIdx j hj)) with ⟨I₀, d₀, _, hEqT⟩
          have hnegAS : Concept.neg (.atom A) ∈ alchSub q.toOntology q.C₀ (.neg q.D₀) := by
            rw [alchSub_eq] at hAS ⊢
            have h := Concept.dotNeg_mem_negClosure_of_closed
              (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D)) hAS
            rwa [Concept.dotNeg_atom] at h
          have hnegAM : Concept.neg (.atom A) ∈ decodeTypeALCH q (rTypes.getD j 0) := by
            rw [hEqT, mem_typeOf_iff] at hNotA ⊢
            exact ⟨hnegAS, by
              rw [Concept.eval_neg, Set.mem_compl_iff]; intro hIn; exact hNotA ⟨hAS, hIn⟩⟩
          exact (mem_eval_typeConj.mp hdt) (.neg (.atom A)) hnegAM
      · rintro ⟨I, d, _, hAll⟩
        have h1 := hAll j₁ hj₁ hm1
        have h2 := hAll j₂ hj₂ hm2
        have hEq1 : (buildAtomicStep sub rTypes st.2 A).1.getD j₁ 0 = st.2.length := by
          rw [buildAtomicStep_eq]
          rw [list_getD_eq_getElem _ _ _ (by simpa using hj₁)]
          simp only [List.getElem_map, List.getElem_range, hA1, ↓reduceIte]
        have hEq2 : (buildAtomicStep sub rTypes st.2 A).1.getD j₂ 0 = st.2.length + 1 := by
          rw [buildAtomicStep_eq]
          rw [list_getD_eq_getElem _ _ _ (by simpa using hj₂)]
          simp only [List.getElem_map, List.getElem_range, hA2, Bool.false_eq_true, ↓reduceIte]
        rw [hEq1, hUnfPos] at h1
        rw [hEq2, hUnfNeg, Concept.eval_neg, Set.mem_compl_iff] at h2
        exact h2 h1
    · exact hPreserveOld (by rw [buildAtomicStep_eq]) e heOld
  · let badExList := (List.range nMos).filter fun m =>
      !(isMosElim st.1 m) && isBadEx q.toRaw sub roles rTypes nMos st.1 m
    by_cases hEx : (!badExList.isEmpty) = true
    · have hmMem := list_headD_mem_of_not_isEmpty 0 hEx
      rcases List.mem_filter.mp hmMem with ⟨_, hmCond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmCond
      let m := badExList.headD 0
      have hjFlNonempty : !(((List.range rTypes.length).filter fun j =>
          (List.range sub.length).any fun cIdx =>
            isBadExWitness q.toRaw sub roles rTypes nMos st.1 m j cIdx).isEmpty) = true := by
        have hmBadEx := hmCond.2
        rw [isBadEx_eq] at hmBadEx
        rcases List.any_eq_true.mp hmBadEx with ⟨j₀, hj₀, hEx0⟩
        cases hfl : (List.range rTypes.length).filter fun j =>
            (List.range sub.length).any fun cIdx =>
              isBadExWitness q.toRaw sub roles rTypes nMos st.1 m j cIdx
        · exact False.elim ((List.ne_nil_of_mem (List.mem_filter.mpr ⟨hj₀, hEx0⟩)) hfl)
        · rfl
      let j := ((List.range rTypes.length).filter fun j =>
        (List.range sub.length).any fun cIdx =>
          isBadExWitness q.toRaw sub roles rTypes nMos st.1 m j cIdx).headD 0
      have hjFl := List.mem_filter.mp (list_headD_mem_of_not_isEmpty 0 hjFlNonempty)
      have hjLt : j < rTypes.length := List.mem_range.mp hjFl.1
      have hcFlNonempty : !(((List.range sub.length).filter fun cIdx =>
          isBadExWitness q.toRaw sub roles rTypes nMos st.1 m j cIdx).isEmpty) = true := by
        rcases List.any_eq_true.mp hjFl.2 with ⟨c₀, hc₀, hW0⟩
        cases hfl : (List.range sub.length).filter fun cIdx =>
            isBadExWitness q.toRaw sub roles rTypes nMos st.1 m j cIdx
        · exact False.elim ((List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc₀, hW0⟩)) hfl)
        · rfl
      let cIdx := ((List.range sub.length).filter fun cIdx =>
        isBadExWitness q.toRaw sub roles rTypes nMos st.1 m j cIdx).headD 0
      have hcFl := List.mem_filter.mp (list_headD_mem_of_not_isEmpty 0 hcFlNonempty)
      have hcLt : cIdx < sub.length := List.mem_range.mp hcFl.1
      have hBadW : isBadExWitness q.toRaw sub roles rTypes nMos st.1 m j cIdx = true := hcFl.2
      have hBuild := buildExStep_spec.{u} (raw := q.toRaw) (sub := sub) (roles := roles)
        (rTypes := rTypes) (sepTable := st.1) (m := m) (j := j) (cIdx := cIdx)
        hwf hSig (fun e he u hu => (hEntries e he).2.2 u hu)
      rcases hBuild with ⟨⟨ext, hext, _⟩, _, _, _, _, hBuildSem⟩
      have hStepEq : alchMosElimOneStep q.toRaw sub roles rTypes nMos st =
          ((m, (buildExStep q.toRaw sub roles rTypes st.1 st.2 m j cIdx).1) :: st.1,
            (buildExStep q.toRaw sub roles rTypes st.1 st.2 m j cIdx).2) := by
        rw [alchMosElimOneStep_eq]
        dsimp only
        change (if !badAtList.isEmpty then _ else if !badExList.isEmpty then _ else _) = _
        simp only [hAt, hEx, ↓reduceIte]
        rfl
      dsimp only
      rw [hStepEq]
      intro e he
      rcases List.mem_cons.mp he with rfl | heOld
      · rw [isBadExWitness_eq] at hBadW
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBadW
        rcases hBadW with ⟨⟨⟨⟨hmj, hTag4⟩, hN1⟩, hBitC⟩, hNoActiveComp⟩
        simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          not_and] at hNoActiveComp
        have hwMem : sub.getD cIdx [] ∈ sub := by
          rw [list_getD_eq_getElem _ _ _ hcLt]; exact List.getElem_mem hcLt
        rcases mem_subListALCH_exists q hwMem with ⟨E, hES, hEEq⟩
        cases E with
        | top => rw [← hEEq, Concept.toPrefixTokens_top] at hTag4; simp at hTag4
        | atom A => rw [← hEEq, Concept.toPrefixTokens_atom] at hTag4; simp at hTag4
        | neg C => rw [← hEEq, Concept.toPrefixTokens_neg] at hTag4; simp at hTag4
        | and C D => rw [← hEEq, Concept.toPrefixTokens_and] at hTag4; simp at hTag4
        | atLeast n r C =>
          rw [← hEEq, Concept.toPrefixTokens_atLeast] at hTag4 hN1
          simp only [List.headD_cons, beq_iff_eq] at hTag4 hN1
          subst hN1
          rw [Concept.atLeast_one_eq_existsRole] at hES
          have hRoleEq : ((sub.getD cIdx []).headD (0, 0, 0)).2.2 = r := by
            rw [← hEEq, Concept.toPrefixTokens_atLeast]; rfl
          have hTailEq : (sub.getD cIdx []).tail = C.toPrefixTokens := by
            rw [← hEEq, Concept.toPrefixTokens_atLeast]; rfl
          have hExInJ : Concept.existsRole r C ∈ decodeTypeALCH q (rTypes.getD j 0) := by
            rw [decodeTypeALCH_mem_iff]
            refine ⟨hES, ?_⟩
            have hnodup : sub.Nodup := nodup_subListALCH _
            have hidxEq : sub.idxOf (Concept.existsRole r C).toPrefixTokens = cIdx := by
              have hmem : sub[cIdx] ∈ sub := List.getElem_mem hcLt
              have hlt : sub.idxOf sub[cIdx] < sub.length := List.idxOf_lt_length_of_mem hmem
              have hEq0 : sub.idxOf sub[cIdx] = cIdx :=
                (List.Nodup.getElem_inj_iff hnodup).mp (List.getElem_idxOf hlt)
              rw [← Concept.atLeast_one_eq_existsRole, hEEq, list_getD_eq_getElem _ _ _ hcLt]
              exact hEq0
            rw [hidxEq]; exact hBitC
          let sigSup := q.toRaw.2.2.2.filter fun s =>
            (superRolesExec q.toRaw.1.2 roles r).contains s
          let compMos := st.1.filter fun entry =>
            isCompOfDmc q.toRaw sub roles rTypes m j cIdx entry.1
          -- Helper: for any `v < K` and `d` realizing `T_v`, `semOther v d` holds.
          have hSemOtherOfType : ∀ (v : ℕ) (hv : v < rTypes.length) (I : Interpretation.{u} ℕ ℕ)
              (hI : I.ModelsALCH q.toOntology) (d : I.Domain)
              (hdv : d ∈ (typeConj (decodeTypeALCH q (rTypes.getD v 0))).eval I),
              ∀ s ∈ sigSup, ∀ e : I.Domain, I.interpR s d e →
                ∃ u' < rTypes.length,
                  viableSuccExec sub q.toRaw.1.2 roles (rTypes.getD v 0) s (rTypes.getD u' 0) =
                    true ∧
                  ∀ entry ∈ compMos, entry.1.testBit u' = true →
                    e ∈ (dagUnfoldAt st.2 (entry.2.getD u' 0)).eval I := by
            intro v hv I hI d hdv s _ e hse
            obtain ⟨u', hu', hu'Eq⟩ := hIdxOfReal I hI e
            refine ⟨u', hu', ?_, fun entry hentry hbit => ?_⟩
            · rw [viableSuccExec_iff, hu'Eq, alchViableSucc_iff]
              have hSlashE : e ∈ (typeConj (alchSlash q.toOntology
                  (alchSub q.toOntology q.C₀ (.neg q.D₀))
                  (decodeTypeALCH q (rTypes.getD v 0)) s)).eval I :=
                (Concept.mem_eval_forallRole.mp
                  ((entailsALCH_iff.mp (entailsALCH_type_forall_alchSlash s (hRealOfIdx v hv)))
                    I hI d hdv)) e hse
              intro F hF
              exact mem_typeOf_iff.mpr
                ⟨alchSlash_subset hF, (mem_eval_typeConj.mp hSlashE) F hF⟩
            · have hInTab : entry ∈ st.1 := (List.mem_filter.mp hentry).1
              have hEnt := (hSem entry hInTab).1 u' hu' hbit
              exact (entailsALCH_iff.mp hEnt) I hI e
                (by rw [hu'Eq]; exact mem_eval_typeConj_typeOf _ I e)
          constructor
          · intro u hu _
            rw [entailsALCH_iff]
            intro I hI d hdu
            have hSemU := hBuildSem u hu I d
            dsimp only at hSemU
            rw [hSemU]
            simp only [hRoleEq]
            by_cases huj : u = j
            · subst huj
              simp only [↓reduceIte]
              intro hAllOther
              have hdEx : d ∈ (Concept.existsRole r C).eval I :=
                (mem_eval_typeConj.mp hdu) _ hExInJ
              rw [Concept.mem_eval_existsRole] at hdEx
              rcases hdEx with ⟨e, hre, hCe⟩
              obtain ⟨u₀, hu₀, hu₀Eq⟩ := hIdxOfReal I hI e
              have hCS : C ∈ alchSub q.toOntology q.C₀ (.neg q.D₀) := by
                rw [alchSub_eq] at hES ⊢
                have hExRaw := Concept.mem_of_mem_negClosure_not_neg
                  (fun F hF => alchRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
                  (fun F h => by rw [← Concept.atLeast_one_eq_existsRole] at h; cases h) hES
                exact Concept.subset_negClosure _
                  (alchRawSub_sub hExRaw (Concept.mem_rawSubconcepts_existsRole r C))
              have hMainBit : (rTypes.getD u₀ 0).testBit (sub.idxOf (sub.getD cIdx []).tail) =
                  true := by
                rw [hTailEq]
                have hCeMem : C ∈ decodeTypeALCH q (rTypes.getD u₀ 0) := by
                  rw [hu₀Eq, mem_typeOf_iff]; exact ⟨hCS, hCe⟩
                exact ((decodeTypeALCH_mem_iff q _ C).mp hCeMem).2
              have hMainViab : viableSuccExec sub q.toRaw.1.2 roles (rTypes.getD j 0) r
                  (rTypes.getD u₀ 0) = true := by
                rw [viableSuccExec_iff, hu₀Eq, alchViableSucc_iff]
                have hSlashE : e ∈ (typeConj (alchSlash q.toOntology
                    (alchSub q.toOntology q.C₀ (.neg q.D₀))
                    (decodeTypeALCH q (rTypes.getD j 0)) r)).eval I :=
                  (Concept.mem_eval_forallRole.mp
                    ((entailsALCH_iff.mp (entailsALCH_type_forall_alchSlash r (hRealOfIdx j hu)))
                      I hI d hdu)) e hre
                intro F hF
                exact mem_typeOf_iff.mpr
                  ⟨alchSlash_subset hF, (mem_eval_typeConj.mp hSlashE) F hF⟩
              -- For every `v < K` with `m.testBit v` and `s ∈ sigSup`, `e` has a witness `u'`
              -- realizing `semOther` whose `conj` holds at `e`!
              have hWitAll : ∀ v < rTypes.length, m.testBit v = true → ∀ s ∈ sigSup,
                  ∃ u' < rTypes.length,
                    viableSuccExec sub q.toRaw.1.2 roles (rTypes.getD v 0) s (rTypes.getD u' 0) =
                      true ∧
                    ∀ entry ∈ compMos, entry.1.testBit u' = true →
                      e ∈ (dagUnfoldAt st.2 (entry.2.getD u' 0)).eval I := by
                intro v hv hmv s hs
                have hSyn : EntailsRISyn q.toOntology r s :=
                  (mem_superRolesExec_iff q r s).mp
                    (List.contains_iff_mem.mp (List.mem_filter.mp hs).2)
                have hse : I.interpR s d e :=
                  (entailsRI_iff.mp (entailsRI_of_entailsRISyn hSyn)) I hI d e hre
                by_cases hvj : v = j
                · subst hvj
                  exact hSemOtherOfType j hv I hI d hdu s hs e hse
                · exact hAllOther v hv hmv hvj s hs e hse
              -- Collect all indices `u' < rTypes.length` whose `compMos` conjuncts hold at `e`.
              let P : ℕ → Bool := fun u' =>
                decide (∀ entry ∈ compMos, entry.1.testBit u' = true →
                  e ∈ (dagUnfoldAt st.2 (entry.2.getD u' 0)).eval I)
              obtain ⟨m', hm'Lt, hm'Bit⟩ := exists_mask_of_subset_range rTypes.length P
              have hPu₀ : P u₀ = true := by
                rw [decide_eq_true_eq]
                intro entry hentry hbit
                have hEnt := (hSem entry (List.mem_filter.mp hentry).1).1 u₀ hu₀ hbit
                exact (entailsALCH_iff.mp hEnt) I hI e
                  (by rw [hu₀Eq]; exact mem_eval_typeConj_typeOf _ I e)
              have hm'Comp : isCompOfDmc q.toRaw sub roles rTypes m j cIdx m' = true := by
                rw [isCompOfDmc_eq]
                simp only [hRoleEq, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
                  List.mem_range]
                refine ⟨⟨u₀, hu₀, ⟨by rw [hm'Bit u₀ hu₀, hPu₀], hMainBit⟩, hMainViab⟩,
                  fun s hs v hv => ?_⟩
                split_ifs with hmv
                · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
                  rcases hWitAll v hv hmv s hs with ⟨u', hu', hViab', hAllE⟩
                  refine ⟨u', hu', ?_, hViab'⟩
                  rw [hm'Bit u' hu', decide_eq_true_eq]
                  exact hAllE
                · rfl
              have hm'Elim : isMosElim st.1 m' = true := by
                by_contra hNotElim
                have hF : isMosElim st.1 m' = false := Bool.eq_false_iff.mpr hNotElim
                have hContra := hNoActiveComp m' (by rw [hnMosEq]; exact hm'Lt) hF
                exact hContra hm'Comp
              rw [isMosElim_eq] at hm'Elim
              rcases List.any_eq_true.mp hm'Elim with ⟨entry, hInTab, hEqM'⟩
              simp only [beq_iff_eq] at hEqM'
              have hInComp : entry ∈ compMos :=
                List.mem_filter.mpr ⟨hInTab, by rwa [hEqM']⟩
              exact (hSem entry hInTab).2 ⟨I, e, hI, fun u' hu' hbit => by
                have hbit0 := hbit
                rw [hEqM'] at hbit
                rw [hm'Bit u' hu', decide_eq_true_eq] at hbit
                exact hbit entry hInComp hbit0⟩
            · simp only [huj, ↓reduceIte]
              exact hSemOtherOfType u hu I hI d hdu
          · rintro ⟨I, d, _, hAll⟩
            have hdj := hBuildSem j hjLt I d
            dsimp only at hdj
            have hdj' := hdj.mp (hAll j hjLt hmj)
            simp only [↓reduceIte] at hdj'
            apply hdj'
            intro v hv hmv hvne
            have hdv := hBuildSem v hv I d
            dsimp only at hdv
            have hdv' := hdv.mp (hAll v hv hmv)
            simpa [hvne] using hdv'
      · exact hPreserveOld hext e heOld
    · have hStepEq : alchMosElimOneStep q.toRaw sub roles rTypes nMos st = st := by
        rw [alchMosElimOneStep_eq]
        dsimp only
        change (if !badAtList.isEmpty then _ else if !badExList.isEmpty then _ else st) = st
        split_ifs
        rfl
      dsimp only
      rw [hStepEq]
      exact hSem

/-- After `nMos` iterations of `alchMosElimOneStep`, no active mosaic `< nMos` is bad. -/
theorem alchMosElimOneStep_fixedPoint (q : ALCHQuery) (pad : ℕ) :
    let sub := subListALCH q.toRaw
    let roles := allRolesALCH q.toRaw
    let rTypes := alchTypeElimExec q.toRaw pad
    let nMos := cappedTwoPow rTypes.length pad
    let finalSt := (alchMosElimOneStep q.toRaw sub roles rTypes nMos)^[nMos] ([], [])
    ∀ m < nMos, isMosElim finalSt.1 m = false →
      isBadAtomic q.toRaw sub rTypes m = false ∧
      isBadEx q.toRaw sub roles rTypes nMos finalSt.1 m = false := by
  let sub := subListALCH q.toRaw
  let roles := allRolesALCH q.toRaw
  let rTypes := alchTypeElimExec q.toRaw pad
  let nMos := cappedTwoPow rTypes.length pad
  let step := alchMosElimOneStep q.toRaw sub roles rTypes nMos
  have hGrow : ∀ k, (step^[k + 1] ([], [])).1.length = (step^[k] ([], [])).1.length ∨
      (step^[k + 1] ([], [])).1.length = (step^[k] ([], [])).1.length + 1 := by
    intro k
    rw [Function.iterate_succ_apply']
    dsimp only [step]
    rw [alchMosElimOneStep_eq]
    dsimp only
    split_ifs <;> simp
  have hFixedOfEq : ∀ k, (step^[k + 1] ([], [])).1.length = (step^[k] ([], [])).1.length →
      step (step^[k] ([], [])) = step^[k] ([], []) := by
    intro k hEq
    rw [Function.iterate_succ_apply'] at hEq
    dsimp only [step] at hEq ⊢
    rw [alchMosElimOneStep_eq] at hEq ⊢
    dsimp only at hEq ⊢
    split_ifs at hEq ⊢
    · simp at hEq
    · simp at hEq
    · rfl
  have hFixedEnd : step (step^[nMos] ([], [])) = step^[nMos] ([], []) := by
    by_cases hex : ∃ k < nMos, (step^[k + 1] ([], [])).1.length = (step^[k] ([], [])).1.length
    · rcases hex with ⟨k, hk, hEq⟩
      have hconst : ∀ d, step^[k + d] ([], []) = step^[k] ([], []) := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ih]
          exact hFixedOfEq k hEq
      have h1 := hconst (nMos - k)
      have he : k + (nMos - k) = nMos := by omega
      rw [he] at h1
      rw [h1]
      exact hFixedOfEq k hEq
    · push Not at hex
      have hCard : ∀ k ≤ nMos, (step^[k] ([], [])).1.length = k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          rcases hGrow k with hEq | hSucc
          · exact False.elim (hex k (by omega) hEq)
          · omega
      have hFull : (step^[nMos] ([], [])).1.length = nMos := hCard nMos le_rfl
      have hInv := (alchMosElimOneStep_iter_generic q.toRaw sub roles rTypes nMos nMos le_rfl).1
      rcases (genericMosInv_iff _ _ _ _).mp hInv with ⟨_, _, hNodup, hEntries⟩
      -- Every `m < nMos` is already in `(step^[nMos] ([], [])).1.map Prod.fst`!
      have hSub : ((step^[nMos] ([], [])).1.map Prod.fst).toFinset ⊆ Finset.range nMos := by
        intro x hx
        rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨e, he, rfl⟩
        exact Finset.mem_range.mpr (hEntries e he).1
      have hCardEq : ((step^[nMos] ([], [])).1.map Prod.fst).toFinset.card =
          (Finset.range nMos).card := by
        rw [List.toFinset_card_of_nodup hNodup, List.length_map, hFull, Finset.card_range]
      have hFinEq : ((step^[nMos] ([], [])).1.map Prod.fst).toFinset = Finset.range nMos :=
        Finset.eq_of_subset_of_card_le hSub (by omega)
      have hAllElim : ∀ m < nMos, isMosElim (step^[nMos] ([], [])).1 m = true := by
        intro m hm
        have hIn : m ∈ (step^[nMos] ([], [])).1.map Prod.fst :=
          List.mem_toFinset.mp (hFinEq ▸ Finset.mem_range.mpr hm)
        rcases List.mem_map.mp hIn with ⟨e, he, rfl⟩
        rw [isMosElim_eq]
        exact List.any_eq_true.mpr ⟨e, he, beq_self_eq_true _⟩
      have hNoBadAt : ((List.range nMos).filter fun m =>
          !(isMosElim (step^[nMos] ([], [])).1 m) && isBadAtomic q.toRaw sub rTypes m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro m hm
        simp [hAllElim m (List.mem_range.mp hm)]
      have hNoBadEx : ((List.range nMos).filter fun m =>
          !(isMosElim (step^[nMos] ([], [])).1 m) &&
            isBadEx q.toRaw sub roles rTypes nMos (step^[nMos] ([], [])).1 m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro m hm
        simp [hAllElim m (List.mem_range.mp hm)]
      dsimp only [step]
      rw [alchMosElimOneStep_eq]
      dsimp only
      rw [hNoBadAt, hNoBadEx]
      rfl
  dsimp only
  intro m hm hNotElim
  have hLenEq : (step (step^[nMos] ([], []))).1.length = (step^[nMos] ([], [])).1.length :=
    congrArg (fun x => x.1.length) hFixedEnd
  dsimp only [step] at hLenEq
  rw [alchMosElimOneStep_eq] at hLenEq
  dsimp only at hLenEq
  split_ifs at hLenEq with hAt hEx
  · simp at hLenEq
  · simp at hLenEq
  · simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff,
      List.filter_eq_nil_iff] at hAt hEx
    have hNotElim' : isMosElim ((alchMosElimOneStep q.toRaw sub roles rTypes nMos)^[nMos]
        ([], [])).1 m = false := hNotElim
    have h1 := hAt m (List.mem_range.mpr hm)
    have h2 := hEx m (List.mem_range.mpr hm)
    simp only [hNotElim', Bool.not_false, Bool.true_and, Bool.not_eq_true] at h1 h2
    exact ⟨h1, h2⟩

/-- **Correctness of `alchInterpolantDAG`**: whenever an `ALC(sig)` interpolant exists for `q`,
`alchInterpolantDAG q` is a well-formed, signature-respecting DAG whose unfolding is an `ALC(sig)`
interpolant for `q.toOntology ⊨ q.C₀ ⊑ q.D₀`. -/
theorem alchInterpolantDAG_correct (q : ALCHQuery)
    (hEx : ∃ E : Concept ℕ ℕ, IsALCInterpolantALCH.{u} q.toOntology q.C₀ q.D₀ q.toSignature E) :
    let dag := alchInterpolantDAG q
    dag.WellFormed ∧ dag.InSignature q.toSignature ∧
      IsALCInterpolantALCH.{u} q.toOntology q.C₀ q.D₀ q.toSignature dag.unfold := by
  classical
  set sub := subListALCH q.toRaw
  set roles := allRolesALCH q.toRaw
  set pad := 2 ^ (2 ^ sub.length)
  set rTypes := alchTypeElimExec q.toRaw pad
  set nMos := cappedTwoPow rTypes.length pad
  have hpad1 : 2 ^ sub.length ≤ pad := Nat.le_of_lt Nat.lt_two_pow_self
  have hrTypesLe : rTypes.length ≤ 2 ^ sub.length := by
    have := length_alchTypeElimExec_le q.toRaw pad
    rwa [cappedTwoPow_eq_of_le hpad1] at this
  have hpad2 : 2 ^ rTypes.length ≤ pad := Nat.pow_le_pow_right (by decide) hrTypesLe
  have hnMosEq : nMos = 2 ^ rTypes.length := cappedTwoPow_eq_of_le hpad2
  let finalSt := (alchMosElimOneStep q.toRaw sub roles rTypes nMos)^[nMos] ([], [])
  have hGen := alchMosElimOneStep_iter_generic q.toRaw sub roles rTypes nMos nMos le_rfl
  have hInv : GenericMosInv q.toRaw rTypes nMos finalSt := hGen.1
  have hSem : ∀ e ∈ finalSt.1, SemSepEntry.{u} q rTypes finalSt.2 e.1 e.2 := by
    have hIter : ∀ k ≤ nMos,
        ∀ e ∈ ((alchMosElimOneStep q.toRaw sub roles rTypes nMos)^[k] ([], [])).1,
          SemSepEntry.{u} q rTypes
            ((alchMosElimOneStep q.toRaw sub roles rTypes nMos)^[k] ([], [])).2 e.1 e.2 := by
      intro k
      induction k with
      | zero => intro _ _ h; simp at h
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply']
        have hPrev := alchMosElimOneStep_iter_generic q.toRaw sub roles rTypes nMos k (by omega)
        exact alchMosElimOneStep_sem_spec.{u} q hpad1 hpad2 _ hPrev.1 (ih (by omega))
    exact hIter nMos le_rfl
  have hFix := alchMosElimOneStep_fixedPoint q pad
  -- Show that every `{C₀, ¬D₀}`-completion mosaic `m < nMos` is eliminated (via Lemma 5 + Lemma 1).
  have hNotJoint :
      ¬ JointlyBisimConsistentALCH.{u} q.toOntology q.C₀ (.neg q.D₀) q.toSignature := by
    rcases hEx with ⟨E, hE⟩
    exact not_jointlyBisimConsistentALCH_of_interpolant hE
  let S := alchSub q.toOntology q.C₀ (.neg q.D₀)
  let c0Idx := sub.idxOf q.toRaw.2.1.1
  let nd0Idx := sub.idxOf ((2, 0, 0) :: q.toRaw.2.1.2)
  have hC0S : q.C₀ ∈ S := mem_alchSub_left q.toOntology q.C₀ (.neg q.D₀)
  have hnD0S : Concept.neg q.D₀ ∈ S := mem_alchSub_right q.toOntology q.C₀ (.neg q.D₀)
  have hC0Tok : q.toRaw.2.1.1 = q.C₀.toPrefixTokens := by rw [ALCHQuery.toRaw_eq]
  have hnD0Tok : (2, 0, 0) :: q.toRaw.2.1.2 = (Concept.neg q.D₀).toPrefixTokens := by
    rw [ALCHQuery.toRaw_eq, Concept.toPrefixTokens_neg]
  have hAllCDCompElim : ∀ m < nMos, isCDComp rTypes c0Idx nd0Idx m = true →
      isMosElim finalSt.1 m = true := by
    intro m hm hCD
    by_contra hNotElim
    have hNotElimF : isMosElim finalSt.1 m = false := Bool.eq_false_iff.mpr hNotElim
    -- Build the bad-free mosaic set `M*` of all surviving active mosaics `< nMos`.
    let Mstar : Finset (Finset (Finset (Concept ℕ ℕ))) :=
      (((List.range nMos).filter fun k => !(isMosElim finalSt.1 k)).map
        fun k => decodeMosaicALCH q rTypes k).toFinset
    have hMosM : ∀ T ∈ Mstar, IsMosaicALCH.{u} q.toOntology S T := by
      intro T hT
      simp only [Mstar, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range] at hT
      rcases hT with ⟨k, _, rfl⟩
      rw [isMosaicALCH_iff]
      intro t ht
      rcases (mem_decodeMosaicALCH_iff q rTypes k t).mp ht with ⟨j, hj, _, rfl⟩
      have hMem : rTypes.getD j 0 ∈ rTypes := by
        rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj
      exact ((mem_alchTypeElimExec_iff_realizable.{u} q hpad1 _).mp hMem).2
    have hNoBadM : ∀ T ∈ Mstar, ¬ IsBadMosaicALCH.{u} q.toOntology S q.toSignature Mstar T := by
      intro T hT
      simp only [Mstar, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
        Bool.not_eq_true'] at hT
      rcases hT with ⟨k, ⟨hkLt, hkNotElim⟩, rfl⟩
      have hNoBadK := hFix k hkLt hkNotElim
      rw [isBadMosaicALCH_iff]
      rintro (hNotAtom | hNotSat)
      · rw [satisfiesAtomicConsistency_iff] at hNotAtom
        push Not at hNotAtom
        rcases hNotAtom with ⟨t₁, ht₁, t₂, ht₂, A, hASig, hDiff⟩
        rcases (mem_decodeMosaicALCH_iff q rTypes k t₁).mp ht₁ with ⟨j₁, hj₁, hk1, rfl⟩
        rcases (mem_decodeMosaicALCH_iff q rTypes k t₂).mp ht₂ with ⟨j₂, hj₂, hk2, rfl⟩
        have hAMemSig : A ∈ q.toRaw.2.2.1 := by
          rw [ALCHQuery.toRaw_eq]; exact (ALCHQuery.toSignature_concepts q A).mp hASig
        have hBadA : isBadAtomicWitness sub rTypes k A = true := by
          rw [isBadAtomicWitness_eq]
          simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, List.mem_range,
            Bool.not_eq_true']
          rcases hDiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' := (decodeTypeALCH_mem_iff q _ (.atom A)).mp h1
            have h2' : (rTypes.getD j₂ 0).testBit (sub.idxOf [(1, A, 0)]) = false := by
              cases hb : (rTypes.getD j₂ 0).testBit (sub.idxOf [(1, A, 0)])
              · rfl
              · exact False.elim (h2 ((decodeTypeALCH_mem_iff q _ (.atom A)).mpr
                  ⟨h1'.1, by rw [Concept.toPrefixTokens_atom]; exact hb⟩))
            refine ⟨by rw [← Concept.toPrefixTokens_atom]
                       exact (mem_subListALCH_iff q _).mpr h1'.1,
              ⟨j₁, hj₁, hk1, by rw [← Concept.toPrefixTokens_atom]; exact h1'.2⟩,
              ⟨j₂, hj₂, hk2, h2'⟩⟩
          · have h2' := (decodeTypeALCH_mem_iff q _ (.atom A)).mp h2
            have h1' : (rTypes.getD j₁ 0).testBit (sub.idxOf [(1, A, 0)]) = false := by
              cases hb : (rTypes.getD j₁ 0).testBit (sub.idxOf [(1, A, 0)])
              · rfl
              · exact False.elim (h1 ((decodeTypeALCH_mem_iff q _ (.atom A)).mpr
                  ⟨h2'.1, by rw [Concept.toPrefixTokens_atom]; exact hb⟩))
            refine ⟨by rw [← Concept.toPrefixTokens_atom]
                       exact (mem_subListALCH_iff q _).mpr h2'.1,
              ⟨j₂, hj₂, hk2, by rw [← Concept.toPrefixTokens_atom]; exact h2'.2⟩,
              ⟨j₁, hj₁, hk1, h1'⟩⟩
        have : isBadAtomic q.toRaw sub rTypes k = true := by
          rw [isBadAtomic_eq]
          exact List.any_eq_true.mpr ⟨A, hAMemSig, hBadA⟩
        exact Bool.noConfusion (hNoBadK.1.symm.trans this)
      · apply hNotSat
        rw [satisfiesExistentialSaturationALCH_iff]
        intro t ht r C hExMem
        rcases (mem_decodeMosaicALCH_iff q rTypes k t).mp ht with ⟨j, hj, hkj, rfl⟩
        have hExS := ((decodeTypeALCH_mem_iff q _ _).mp hExMem).1
        have hExBit := ((decodeTypeALCH_mem_iff q _ _).mp hExMem).2
        have hMemSub : (Concept.existsRole r C).toPrefixTokens ∈ sub :=
          (mem_subListALCH_iff q _).mpr hExS
        let cI := sub.idxOf (Concept.existsRole r C).toPrefixTokens
        have hcILt : cI < sub.length := List.idxOf_lt_length_of_mem hMemSub
        have hGetCI : sub.getD cI [] = (4, 1, r) :: C.toPrefixTokens := by
          rw [list_getD_eq_getElem _ _ _ hcILt, List.getElem_idxOf hcILt,
            ← Concept.atLeast_one_eq_existsRole, Concept.toPrefixTokens_atLeast]
        have hNotW : isBadExWitness q.toRaw sub roles rTypes nMos finalSt.1 k j cI = false := by
          cases hb : isBadExWitness q.toRaw sub roles rTypes nMos finalSt.1 k j cI
          · rfl
          · exfalso
            have hExT : isBadEx q.toRaw sub roles rTypes nMos finalSt.1 k = true := by
              rw [isBadEx_eq]
              exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
                List.any_eq_true.mpr ⟨cI, List.mem_range.mpr hcILt, hb⟩⟩
            exact Bool.noConfusion (hNoBadK.2.symm.trans hExT)
        have hExBit' : (rTypes.getD j 0).testBit cI = true := hExBit
        rw [isBadExWitness_eq] at hNotW
        simp only [hGetCI, List.headD_cons, hkj, beq_self_eq_true, Bool.true_and, hExBit',
          Bool.not_eq_false', List.any_eq_true, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true'] at hNotW
        rcases hNotW with ⟨m', hm'Lt, hm'NotElim, hm'Comp⟩
        refine ⟨decodeMosaicALCH q rTypes m', ?_, ?_, ?_⟩
        · simp only [Mstar, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
          exact ⟨m', ⟨hm'Lt, by simp [hm'NotElim]⟩, rfl⟩
        · rw [isCompOfDmc_eq] at hm'Comp
          simp only [hGetCI, List.headD_cons, List.tail_cons, Bool.and_eq_true, List.any_eq_true,
            List.mem_range] at hm'Comp
          rcases hm'Comp.1 with ⟨j', hj', ⟨hm'j', hCBit'⟩, hViab'⟩
          have hCS : C ∈ S := by
            dsimp only [S] at hExS ⊢
            rw [alchSub_eq] at hExS ⊢
            have hExRaw := Concept.mem_of_mem_negClosure_not_neg
              (fun F hF => alchRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
              (fun F h => by rw [← Concept.atLeast_one_eq_existsRole] at h; cases h) hExS
            exact Concept.subset_negClosure _
              (alchRawSub_sub hExRaw (Concept.mem_rawSubconcepts_existsRole r C))
          refine ⟨decodeTypeALCH q (rTypes.getD j' 0),
            (mem_decodeMosaicALCH_iff q rTypes m' _).mpr ⟨j', hj', hm'j', rfl⟩,
            (decodeTypeALCH_mem_iff q _ C).mpr ⟨hCS, hCBit'⟩,
            (viableSuccExec_iff q _ r _).mp hViab'⟩
        · intro s hs hEntRI
          rw [alchMosaicSucc_iff]
          intro u hu
          rcases (mem_decodeMosaicALCH_iff q rTypes k u).mp hu with ⟨uIdx, huIdx, hku, rfl⟩
          have hSyn : EntailsRISyn q.toOntology r s := by
            have hRealJ : IsRealizableTypeALCH.{u} q.toOntology S
                (decodeTypeALCH q (rTypes.getD j 0)) := by
              have hMem : rTypes.getD j 0 ∈ rTypes := by
                rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj
              exact ((mem_alchTypeElimExec_iff_realizable.{u} q hpad1 _).mp hMem).2
            exact (entailsRI_iff_entailsRISyn_of_exists_mem hRealJ hExMem s).mp hEntRI
          have hsMemSup : s ∈ q.toRaw.2.2.2.filter fun s' =>
              (superRolesExec q.toRaw.1.2 roles r).contains s' := by
            refine List.mem_filter.mpr ⟨by
              rw [ALCHQuery.toRaw_eq]; exact (ALCHQuery.toSignature_roles q s).mp hs, ?_⟩
            exact List.contains_iff_mem.mpr ((mem_superRolesExec_iff q r s).mpr hSyn)
          rw [isCompOfDmc_eq] at hm'Comp
          simp only [hGetCI, List.headD_cons, Bool.and_eq_true, List.all_eq_true,
            List.mem_range] at hm'Comp
          have hSlash := hm'Comp.2 s hsMemSup uIdx huIdx
          simp only [hku, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hSlash
          rcases hSlash with ⟨u', hu', hm'u', hViabU⟩
          exact ⟨decodeTypeALCH q (rTypes.getD u' 0),
            (mem_decodeMosaicALCH_iff q rTypes m' _).mpr ⟨u', hu', hm'u', rfl⟩,
            (viableSuccExec_iff q _ s _).mp hViabU⟩
    -- Now `decodeMosaicALCH q rTypes m ∈ Mstar` witnesses `JointlyBisimConsistentALCH` via Lemma 5!
    rw [isCDComp_eq] at hCD
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hCD
    rcases hCD with ⟨⟨j₁, hj₁, hm1, hC0Bit⟩, ⟨j₂, hj₂, hm2, hnD0Bit⟩⟩
    have hmInMstar : decodeMosaicALCH q rTypes m ∈ Mstar := by
      simp only [Mstar, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨m, ⟨hm, by simp [hNotElimF]⟩, rfl⟩
    have ht1 : decodeTypeALCH q (rTypes.getD j₁ 0) ∈ decodeMosaicALCH q rTypes m :=
      (mem_decodeMosaicALCH_iff q rTypes m _).mpr ⟨j₁, hj₁, hm1, rfl⟩
    have ht2 : decodeTypeALCH q (rTypes.getD j₂ 0) ∈ decodeMosaicALCH q rTypes m :=
      (mem_decodeMosaicALCH_iff q rTypes m _).mpr ⟨j₂, hj₂, hm2, rfl⟩
    have hC0In1 : q.C₀ ∈ decodeTypeALCH q (rTypes.getD j₁ 0) :=
      (decodeTypeALCH_mem_iff q _ q.C₀).mpr ⟨hC0S, by simpa [c0Idx, hC0Tok] using hC0Bit⟩
    have hnD0In2 : Concept.neg q.D₀ ∈ decodeTypeALCH q (rTypes.getD j₂ 0) :=
      (decodeTypeALCH_mem_iff q _ (.neg q.D₀)).mpr
        ⟨hnD0S, by simpa [nd0Idx, hnD0Tok] using hnD0Bit⟩
    exact hNotJoint ((lemma_alc_joint_consistency.{u} q.C₀_isALC
      (Concept.isALC_neg.mpr q.D₀_isALC)).mpr
      ⟨Mstar, hMosM, hNoBadM, decodeMosaicALCH q rTypes m, hmInMstar,
        _, ht1, _, ht2, hC0In1, hnD0In2⟩)
  -- Now verify `alchBuildFinalDAG`!
  rcases (genericMosInv_iff _ _ _ _).mp hInv with ⟨hwfF, hSigF, _, hEntriesF⟩
  let cdMos := finalSt.1.filter fun e => isCDComp rTypes c0Idx nd0Idx e.1
  let c0Types := (List.range rTypes.length).filter fun u => (rTypes.getD u 0).testBit c0Idx
  have hFold := foldl_dagBigAnd_spec.{u} c0Types
    (fun u => (cdMos.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0)
    finalSt.1.length
    (fun _ _ => by
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans (List.length_filter_le _ _))
    finalSt.2 [] hwfF hSigF (by simp)
    (fun u hu idx hidx => by
      rcases List.mem_map.mp hidx with ⟨e, he, rfl⟩
      have hInTab : e ∈ finalSt.1 := (List.mem_filter.mp (List.mem_filter.mp he).1).1
      exact (hEntriesF e hInTab).2.2 u (List.mem_range.mp (List.mem_filter.mp hu).1))
  rcases hFold with ⟨⟨extF, hextF, _⟩, hwf1, hSig1, hLen1, _, hMem1, hEval1⟩
  let stF := c0Types.foldl
    (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
      let cands := (cdMos.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0
      let res := dagBigAnd st.1 cands
      (res.1, st.2 ++ [res.2])) (finalSt.2, [])
  have hRoot := dagBigOr_spec.{u} hwf1 hSig1 hMem1
  rcases hRoot with ⟨⟨extR, hextR, _⟩, hwf2, hSig2, hidx2, heval2⟩
  let resRoot := dagBigOr stF.1 stF.2
  have hDagEq : alchInterpolantDAG q = ⟨resRoot.1, resRoot.2⟩ := by
    rw [alchInterpolantDAG_eq, alchInterpolantDAGPad_eq, alchBuildFinalDAG_eq]
  have hWF : (⟨resRoot.1, resRoot.2⟩ : ConceptDAG ℕ ℕ).WellFormed :=
    conceptDAG_wellFormed_of_dagNodesWF hwf2 hidx2
  have hSigQ : (⟨resRoot.1, resRoot.2⟩ : ConceptDAG ℕ ℕ).InSignature q.toSignature := by
    rw [← rawSig_toRaw q]
    exact conceptDAG_inSignature_of_dagNodesSig hSig2
  have hUnfEq : (⟨resRoot.1, resRoot.2⟩ : ConceptDAG ℕ ℕ).unfold =
      dagUnfoldAt resRoot.1 resRoot.2 :=
    conceptDAG_unfold_eq_dagUnfoldAt resRoot.1 resRoot.2
  rw [List.length_nil, Nat.zero_add] at hLen1
  have hstFLen : stF.2.length = c0Types.length := hLen1
  rw [hDagEq]
  refine ⟨hWF, hSigQ, ⟨ConceptDAG.unfold_isALCSig hSigQ, ?_, ?_⟩⟩
  · -- `O ⊨ C₀ ⊑ dag.unfold`
    rw [entailsALCH_iff]
    intro I hI d hdC0
    rw [hUnfEq, heval2 I d]
    have hMaskMem : encodeTypeALCH q (typeOf S I d) ∈ rTypes :=
      (mem_alchTypeElimExec_iff_realizable.{u} q hpad1 _).mpr
        ⟨encodeTypeALCH_lt q _, by
          rw [decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I d), isRealizableTypeALCH_iff]
          exact ⟨I, d, hI, rfl⟩⟩
    obtain ⟨u, hu, huEq⟩ := List.getElem_of_mem hMaskMem
    have huDec : decodeTypeALCH q (rTypes.getD u 0) = typeOf S I d := by
      rw [list_getD_eq_getElem _ _ _ hu, huEq]
      exact decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I d)
    have hC0Bit : (rTypes.getD u 0).testBit c0Idx = true := by
      have hMem : q.C₀ ∈ decodeTypeALCH q (rTypes.getD u 0) := by
        rw [huDec, mem_typeOf_iff]; exact ⟨hC0S, hdC0⟩
      simpa [c0Idx, hC0Tok] using ((decodeTypeALCH_mem_iff q _ q.C₀).mp hMem).2
    have huIn : u ∈ c0Types := List.mem_filter.mpr ⟨List.mem_range.mpr hu, hC0Bit⟩
    obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem huIn
    have hIdxMem : stF.2.getD k 0 ∈ stF.2 := by
      have hk' : k < stF.2.length := by rw [hstFLen]; exact hk
      rw [list_getD_eq_getElem _ _ _ hk']; exact List.getElem_mem hk'
    refine ⟨stF.2.getD k 0, hIdxMem, ?_⟩
    have hEv := hEval1 k hk I d
    simp only [List.length_nil, Nat.zero_add, hkEq] at hEv
    refine hEv.mpr fun idx hidx => ?_
    rcases List.mem_map.mp hidx with ⟨entry, hentry, rfl⟩
    rcases List.mem_filter.mp hentry with ⟨hInCD, hbitU⟩
    have hEnt := (hSem entry (List.mem_filter.mp hInCD).1).1 u hu hbitU
    exact (entailsALCH_iff.mp hEnt) I hI d
      (by rw [huDec]; exact mem_eval_typeConj_typeOf S I d)
  · -- `O ⊨ dag.unfold ⊑ D₀`
    rw [entailsALCH_iff]
    intro I hI d hdDag
    by_contra hNotD0
    have hdNegD0 : d ∈ (Concept.neg q.D₀).eval I := by
      rw [Concept.eval_neg, Set.mem_compl_iff]; exact hNotD0
    rw [hUnfEq, heval2 I d] at hdDag
    rcases hdDag with ⟨idx, hidx, hidxD⟩
    obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hidx
    have hkC0 : k < c0Types.length := by rw [← hstFLen]; exact hk
    let u := c0Types[k]
    have huMem : u ∈ c0Types := List.getElem_mem hkC0
    have huLt : u < rTypes.length := List.mem_range.mp (List.mem_filter.mp huMem).1
    have huC0 : (rTypes.getD u 0).testBit c0Idx = true := (List.mem_filter.mp huMem).2
    have hAllU : ∀ entry ∈ cdMos, entry.1.testBit u = true →
        d ∈ (dagUnfoldAt finalSt.2 (entry.2.getD u 0)).eval I := by
      intro entry hentry hbitU
      have hEv := hEval1 k hkC0 I d
      simp only [List.length_nil, Nat.zero_add] at hEv
      have hGetK : stF.2.getD k 0 = idx := by
        rw [list_getD_eq_getElem _ _ _ hk, hkEq]
      rw [hGetK] at hEv
      exact (hEv.mp hidxD) (entry.2.getD u 0)
        (List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨hentry, hbitU⟩, rfl⟩)
    -- Find the index `v` of `tp_I(d)` (which contains `¬D₀`).
    have hMaskMem : encodeTypeALCH q (typeOf S I d) ∈ rTypes :=
      (mem_alchTypeElimExec_iff_realizable.{u} q hpad1 _).mpr
        ⟨encodeTypeALCH_lt q _, by
          rw [decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I d), isRealizableTypeALCH_iff]
          exact ⟨I, d, hI, rfl⟩⟩
    obtain ⟨v, hv, hvEq⟩ := List.getElem_of_mem hMaskMem
    have hvDec : decodeTypeALCH q (rTypes.getD v 0) = typeOf S I d := by
      rw [list_getD_eq_getElem _ _ _ hv, hvEq]
      exact decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I d)
    have hvND0 : (rTypes.getD v 0).testBit nd0Idx = true := by
      have hMem : Concept.neg q.D₀ ∈ decodeTypeALCH q (rTypes.getD v 0) := by
        rw [hvDec, mem_typeOf_iff]; exact ⟨hnD0S, hdNegD0⟩
      simpa [nd0Idx, hnD0Tok] using ((decodeTypeALCH_mem_iff q _ (.neg q.D₀)).mp hMem).2
    -- Form mosaic bitmask `m' = {u, v}`.
    obtain ⟨m', hm'Lt, hm'Bit⟩ := exists_mask_of_subset_range rTypes.length
      (fun w => (w == u) || (w == v))
    have hm'CD : isCDComp rTypes c0Idx nd0Idx m' = true := by
      rw [isCDComp_eq]
      simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range]
      exact ⟨⟨u, huLt, by rw [hm'Bit u huLt]; simp, huC0⟩,
        ⟨v, hv, by rw [hm'Bit v hv]; simp, hvND0⟩⟩
    have hm'Elim := hAllCDCompElim m' (by rw [hnMosEq]; exact hm'Lt) hm'CD
    rw [isMosElim_eq] at hm'Elim
    rcases List.any_eq_true.mp hm'Elim with ⟨entry, hInTab, hEqM'⟩
    simp only [beq_iff_eq] at hEqM'
    have hInCD : entry ∈ cdMos := List.mem_filter.mpr ⟨hInTab, by rwa [hEqM']⟩
    exact (hSem entry hInTab).2 ⟨I, d, hI, fun w hw hbitW => by
      rw [hEqM', hm'Bit w hw, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hbitW
      rcases hbitW with hwu | hwv
      · subst hwu
        exact hAllU entry hInCD (by rw [hEqM', hm'Bit u hw]; simp)
      · rw [hwv]
        have hEnt := (hSem entry hInTab).1 v hv (by rw [hEqM', hm'Bit v hv]; simp)
        exact (entailsALCH_iff.mp hEnt) I hI d
          (by rw [hvDec]; exact mem_eval_typeConj_typeOf S I d)⟩

/-! ### Double-Exponential DAG Size Bound -/

/-- Unconditional double-exponential DAG size bound for `alchInterpolantDAG`. -/
theorem alchInterpolantDAG_size_le (q : ALCHQuery) :
    (alchInterpolantDAG q).size ≤ 2 ^ (2 ^ (4 * q.wordSize + 20)) := by
  set sub := subListALCH q.toRaw
  set roles := allRolesALCH q.toRaw
  set pad := 2 ^ (2 ^ sub.length)
  set rTypes := alchTypeElimExec q.toRaw pad
  set nMos := cappedTwoPow rTypes.length pad
  have hpad1 : 2 ^ sub.length ≤ pad := Nat.le_of_lt Nat.lt_two_pow_self
  have hrTypesLe : rTypes.length ≤ 2 ^ sub.length := by
    have := length_alchTypeElimExec_le q.toRaw pad
    rwa [cappedTwoPow_eq_of_le hpad1] at this
  have hpad2 : 2 ^ rTypes.length ≤ pad := Nat.pow_le_pow_right (by decide) hrTypesLe
  have hnMosEq : nMos = 2 ^ rTypes.length := cappedTwoPow_eq_of_le hpad2
  have hnMosLe : nMos ≤ pad := by rw [hnMosEq]; exact hpad2
  let finalSt := (alchMosElimOneStep q.toRaw sub roles rTypes nMos)^[nMos] ([], [])
  have hGen := alchMosElimOneStep_iter_generic q.toRaw sub roles rTypes nMos nMos le_rfl
  rcases hGen with ⟨hInvF, hTabLen, hNdLen⟩
  rcases (genericMosInv_iff _ _ _ _).mp hInvF with ⟨hwfF, hSigF, _, hEntriesF⟩
  let c0Idx := sub.idxOf q.toRaw.2.1.1
  let nd0Idx := sub.idxOf ((2, 0, 0) :: q.toRaw.2.1.2)
  let cdMos := finalSt.1.filter fun e => isCDComp rTypes c0Idx nd0Idx e.1
  let c0Types := (List.range rTypes.length).filter fun u => (rTypes.getD u 0).testBit c0Idx
  have hFold := foldl_dagBigAnd_spec.{0} c0Types
    (fun u => (cdMos.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0)
    finalSt.1.length
    (fun _ _ => by
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans (List.length_filter_le _ _))
    finalSt.2 [] hwfF hSigF (by simp)
    (fun u hu idx hidx => by
      rcases List.mem_map.mp hidx with ⟨e, he, rfl⟩
      have hInTab : e ∈ finalSt.1 := (List.mem_filter.mp (List.mem_filter.mp he).1).1
      exact (hEntriesF e hInTab).2.2 u (List.mem_range.mp (List.mem_filter.mp hu).1))
  rcases hFold with ⟨⟨extF, hextF, hlenF⟩, hwf1, hSig1, hLen1, _, hMem1, _⟩
  let stF := c0Types.foldl
    (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
      let cands := (cdMos.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0
      let res := dagBigAnd st.1 cands
      (res.1, st.2 ++ [res.2])) (finalSt.2, [])
  have hRoot := dagBigOr_spec.{0} hwf1 hSig1 hMem1
  rcases hRoot with ⟨⟨extR, hextR, hlenR⟩, _, _, _, _⟩
  have hSizeEq : (alchInterpolantDAG q).size = finalSt.2.length + extF.length + extR.length := by
    rw [alchInterpolantDAG_eq, alchInterpolantDAGPad_eq, alchBuildFinalDAG_eq, ConceptDAG.size_eq]
    change (dagBigOr stF.1 stF.2).1.length = _
    rw [hextR, hextF, List.length_append, List.length_append]
  have hc0Len : c0Types.length ≤ rTypes.length :=
    (List.length_filter_le _ _).trans_eq List.length_range
  have hstF2Len : stF.2.length ≤ rTypes.length := by
    have h := hLen1
    simp only [List.length_nil, Nat.zero_add] at h
    exact h.le.trans hc0Len
  let M := 2 ^ (2 * q.wordSize + 12)
  have hSubLe : sub.length ≤ 2 * q.wordSize + 12 :=
    (length_subListALCH_le q).trans (by omega)
  have hKLe : rTypes.length ≤ M := hrTypesLe.trans (Nat.pow_le_pow_right (by decide) hSubLe)
  have hPadLe : pad ≤ 2 ^ M :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hSubLe)
  have hNMosLeP : nMos ≤ 2 ^ M := hnMosLe.trans hPadLe
  have hSigRLeM : q.toRaw.2.2.2.length ≤ M := by
    have hLenEnc : q.toRaw.2.2.2.length ≤ (encALCHQuery q).length := by
      have hListLe : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := fun l => by
        rw [length_encList]
        induction l with
        | nil => simp
        | cons _ _ ih => simp; omega
      have h1 := hListLe q.toRaw.2.2.2
      rw [encALCHQuery_apply, length_encRawALCH]
      omega
    have hEncBd : (encALCHQuery q).length ≤ 1600 * (q.wordSize + 1) := length_encALCHQuery_le q
    have hPow1 : 1600 ≤ 2 ^ 11 := by decide
    have hPow2 : q.wordSize + 1 ≤ 2 ^ (2 * q.wordSize + 1) := by
      have h1 : q.wordSize + 1 ≤ 2 * q.wordSize + 1 := by omega
      exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    have hMul : 1600 * (q.wordSize + 1) ≤ 2 ^ 11 * 2 ^ (2 * q.wordSize + 1) :=
      Nat.mul_le_mul hPow1 hPow2
    rw [← Nat.pow_add] at hMul
    exact hLenEnc.trans (hEncBd.trans (hMul.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have hMLtP : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
  have hMge1 : 1 ≤ M := Nat.one_le_two_pow
  have hPge1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hCapLe : alchStepNodeCap q.toRaw rTypes nMos ≤ 10 * (2 ^ M) ^ 2 + 12 * M ^ 3 + 10 := by
    rw [alchStepNodeCap_eq]
    have h1 : rTypes.length * (nMos + 1) ≤ 2 ^ M * (2 ^ M + 1) :=
      (Nat.mul_le_mul hKLe (Nat.add_le_add_right hNMosLeP 1)).trans (Nat.mul_le_mul_right _ hMLtP)
    have h1' : 2 ^ M * (2 ^ M + 1) ≤ 2 * (2 ^ M) ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, sq]
      have : 2 ^ M ≤ 2 ^ M * 2 ^ M := Nat.le_mul_of_pos_right _ hPge1
      omega
    have h3 : rTypes.length * (q.toRaw.2.2.2.length * (4 * rTypes.length + 6) + 1) ≤
        M * (M * (4 * M + 6) + 1) :=
      Nat.mul_le_mul hKLe (Nat.add_le_add_right
        (Nat.mul_le_mul hSigRLeM (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hKLe) 6)) 1)
    have h3' : M * (M * (4 * M + 6) + 1) ≤ 11 * M ^ 3 := by
      have hM1 : M ≤ M ^ 3 := by
        calc M = M * 1 := (Nat.mul_one M).symm
          _ ≤ M * (M * M) := Nat.mul_le_mul_left M (Nat.mul_pos hMge1 hMge1)
          _ = M ^ 3 := by ring
      have hM2 : M * M ≤ M ^ 3 := by
        calc M * M = M * M * 1 := (Nat.mul_one _).symm
          _ ≤ M * M * M := Nat.mul_le_mul_left _ hMge1
          _ = M ^ 3 := by ring
      calc M * (M * (4 * M + 6) + 1) = 4 * M ^ 3 + 6 * (M * M) + M := by ring
        _ ≤ 4 * M ^ 3 + 6 * M ^ 3 + M ^ 3 := by omega
        _ = 11 * M ^ 3 := by ring
    have hK3 : rTypes.length ≤ M ^ 3 := hKLe.trans (by
      calc M = M * 1 := (Nat.mul_one M).symm
        _ ≤ M * (M * M) := Nat.mul_le_mul_left M (Nat.mul_pos hMge1 hMge1)
        _ = M ^ 3 := by ring)
    omega
  have hSizePoly : (alchInterpolantDAG q).size ≤ 32 * (2 ^ M) ^ 4 := by
    rw [hSizeEq]
    have hM3 : M ^ 3 ≤ (2 ^ M) ^ 3 := Nat.pow_le_pow_left hMLtP 3
    have hP2 : (2 ^ M) ^ 2 ≤ (2 ^ M) ^ 3 := Nat.pow_le_pow_right hPge1 (by omega)
    have hCapP : alchStepNodeCap q.toRaw rTypes nMos ≤ 24 * (2 ^ M) ^ 3 := by
      have h10 : 10 ≤ 2 * (2 ^ M) ^ 3 := by
        have : 8 ≤ (2 ^ M) ^ 3 := by
          have : 2 ≤ 2 ^ M := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hMge1
          calc 8 = 2 ^ 3 := by decide
            _ ≤ (2 ^ M) ^ 3 := Nat.pow_le_pow_left this 3
        omega
      calc alchStepNodeCap q.toRaw rTypes nMos
          ≤ 10 * (2 ^ M) ^ 2 + 12 * M ^ 3 + 10 := hCapLe
        _ ≤ 10 * (2 ^ M) ^ 3 + 12 * (2 ^ M) ^ 3 + 2 * (2 ^ M) ^ 3 := by omega
        _ = 24 * (2 ^ M) ^ 3 := by ring
    have hNdLe' : finalSt.2.length ≤ 24 * (2 ^ M) ^ 4 := by
      calc finalSt.2.length ≤ nMos * alchStepNodeCap q.toRaw rTypes nMos := hNdLen
        _ ≤ 2 ^ M * (24 * (2 ^ M) ^ 3) := Nat.mul_le_mul hNMosLeP hCapP
        _ = 24 * (2 ^ M) ^ 4 := by ring
    have hExtF' : extF.length ≤ 2 * (2 ^ M) ^ 4 := by
      have h1 : extF.length ≤ M * (2 ^ M + 1) :=
        hlenF.trans ((Nat.mul_le_mul hc0Len (Nat.add_le_add_right (hTabLen.trans hNMosLeP) 1)).trans
          (Nat.mul_le_mul_right _ hKLe))
      have h2 : M * (2 ^ M + 1) ≤ 2 ^ M * (2 ^ M + 2 ^ M) :=
        Nat.mul_le_mul hMLtP (Nat.add_le_add_left hPge1 _)
      have h3 : 2 ^ M * (2 ^ M + 2 ^ M) = 2 * (2 ^ M) ^ 2 := by ring
      have h4 : (2 ^ M) ^ 2 ≤ (2 ^ M) ^ 4 := Nat.pow_le_pow_right hPge1 (by omega)
      calc extF.length ≤ M * (2 ^ M + 1) := h1
        _ ≤ 2 ^ M * (2 ^ M + 2 ^ M) := h2
        _ = 2 * (2 ^ M) ^ 2 := h3
        _ ≤ 2 * (2 ^ M) ^ 4 := Nat.mul_le_mul_left 2 h4
    have hExtR' : extR.length ≤ 6 * (2 ^ M) ^ 4 := by
      have h1 : extR.length ≤ 4 * stF.2.length + 2 := hlenR
      have h2 : stF.2.length ≤ 2 ^ M := hstF2Len.trans (hKLe.trans hMLtP)
      have h3 : 2 ^ M ≤ (2 ^ M) ^ 4 := by
        calc 2 ^ M = (2 ^ M) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (2 ^ M) ^ 4 := Nat.pow_le_pow_right hPge1 (by omega)
      have h4 : 2 ≤ 2 * (2 ^ M) ^ 4 := by
        have : 1 ≤ (2 ^ M) ^ 4 := Nat.one_le_pow 4 _ hPge1
        omega
      calc extR.length ≤ 4 * stF.2.length + 2 := h1
        _ ≤ 4 * (2 ^ M) ^ 4 + 2 * (2 ^ M) ^ 4 := Nat.add_le_add
            (Nat.mul_le_mul_left 4 (h2.trans h3)) h4
        _ = 6 * (2 ^ M) ^ 4 := by ring
    calc finalSt.2.length + extF.length + extR.length
        ≤ 24 * (2 ^ M) ^ 4 + 2 * (2 ^ M) ^ 4 + 6 * (2 ^ M) ^ 4 :=
          Nat.add_le_add (Nat.add_le_add hNdLe' hExtF') hExtR'
      _ = 32 * (2 ^ M) ^ 4 := by ring
  have hTower : 32 * (2 ^ M) ^ 4 ≤ 2 ^ (2 ^ (4 * q.wordSize + 20)) := by
    have hPow : ∀ m : ℕ, 32 * (2 ^ m) ^ 4 = 2 ^ (4 * m + 5) := fun m => by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1; omega
    rw [hPow M]
    refine Nat.pow_le_pow_right (by decide) ?_
    have h4M : 4 * M + 5 ≤ 2 ^ (2 * q.wordSize + 16) := by
      have : 4 * M = 2 ^ (2 * q.wordSize + 14) := by
        dsimp only [M]; rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
      rw [this]
      have h1 : 2 ^ (2 * q.wordSize + 14) + 5 ≤
          2 ^ (2 * q.wordSize + 14) + 2 ^ (2 * q.wordSize + 14) := by
        have : 5 ≤ 2 ^ (2 * q.wordSize + 14) :=
          (by decide : 5 ≤ 2 ^ 14).trans (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have h2 : 2 ^ (2 * q.wordSize + 14) + 2 ^ (2 * q.wordSize + 14) =
          2 ^ (2 * q.wordSize + 15) := by
        rw [← Nat.two_mul, ← Nat.pow_succ']
      exact (h1.trans_eq h2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact h4M.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact hSizePoly.trans hTower

end Papers.arxiv_2507_15689
