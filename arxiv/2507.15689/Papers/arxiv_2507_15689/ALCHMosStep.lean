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

public import Papers.arxiv_2507_15689.ALCHTypes
public import Papers.arxiv_2507_15689.DAGBuilders

/-!
# Executable ALCH Mosaic Elimination and Double-Exponential DAG Construction

This module implements executable mosaic elimination for ALCH paired with incremental DAG
separator construction (`alchMosElimOneStep`, `alchBuildFinalDAG`, `alchInterpolantDAGPad`,
`alchInterpolantDAG`), proving exact soundness, completeness, well-formedness, signature
preservation, generic step bounds for arbitrary raw inputs, and the double-exponential DAG size
bound of Theorem 4 (`thm:construction ALCH`, `main.tex:391--395`).

## Main definitions

* `Papers.arxiv_2507_15689.rawSig`: signature read directly from a `RawALCH` tuple.
* `Papers.arxiv_2507_15689.alchMosElimOneStep`: one round of executable ALCH mosaic elimination
  and incremental DAG separator construction.
* `Papers.arxiv_2507_15689.alchBuildFinalDAG`: final Lemma 6 DAG assembly for `{C₀, ¬D₀}`.
* `Papers.arxiv_2507_15689.alchInterpolantDAGPad`: padded executable DAG interpolant builder.
* `Papers.arxiv_2507_15689.alchInterpolantDAG`: canonical double-exponentially padded DAG
  interpolant builder on `ALCHQuery`.

## Main results

* `Papers.arxiv_2507_15689.alchMosElimOneStep_generic_spec`: unconditional well-formedness,
  signature, table-entry, and node-count bounds for arbitrary `raw : RawALCH`.
* `Papers.arxiv_2507_15689.alchInterpolantDAG_correct`: if an `ALC(sig)` interpolant exists,
  `alchInterpolantDAG q` is a well-formed, signature-respecting DAG whose unfolding is an
  `ALC(sig)` interpolant.
* `Papers.arxiv_2507_15689.alchInterpolantDAG_size_le`: double-exponential DAG size bound
  `(alchInterpolantDAG q).size ≤ 2 ^ (2 ^ (4 * q.wordSize + 20))`.
-/

public section

namespace Papers.arxiv_2507_15689

universe u

/-! ### Executable Mosaic Elimination and Incremental DAG Builder -/

/-- Signature extracted directly from a raw ALCH input tuple. -/
def rawSig (raw : RawALCH) : Signature ℕ ℕ where
  concepts := {A | A ∈ raw.2.2.1}
  roles := {r | r ∈ raw.2.2.2}

theorem rawSig_toRaw (q : ALCHQuery) : rawSig q.toRaw = q.toSignature := by
  ext A
  · simp [rawSig, ALCHQuery.toRaw_eq, ALCHQuery.toSignature_concepts]
  · simp [rawSig, ALCHQuery.toRaw_eq, ALCHQuery.toSignature_roles]

theorem rawSig_concepts (raw : RawALCH) (A : ℕ) : A ∈ (rawSig raw).concepts ↔ A ∈ raw.2.2.1 := by
  simp [rawSig]

theorem rawSig_roles (raw : RawALCH) (r : ℕ) : r ∈ (rawSig raw).roles ↔ r ∈ raw.2.2.2 := by
  simp [rawSig]

/-- Check whether mosaic bitmask `m` has already been eliminated and recorded in `sepTable`. -/
def isMosElim (sepTable : List (ℕ × List ℕ)) (m : ℕ) : Bool :=
  sepTable.any fun e => e.1 == m

theorem isMosElim_eq (sepTable : List (ℕ × List ℕ)) (m : ℕ) :
    isMosElim sepTable m = sepTable.any (fun e => e.1 == m) := by
  unfold isMosElim; rfl

/-- Check whether signature concept name `A` witnesses an atomic consistency failure in mosaic
bitmask `m`. -/
def isBadAtomicWitness (sub : List (List ConceptToken)) (rTypes : List ℕ) (m A : ℕ) : Bool :=
  let aTok : List ConceptToken := [(1, A, 0)]
  sub.contains aTok &&
    let aIdx := sub.idxOf aTok
    ((List.range rTypes.length).any fun j => m.testBit j && (rTypes.getD j 0).testBit aIdx) &&
    ((List.range rTypes.length).any fun j => m.testBit j && !((rTypes.getD j 0).testBit aIdx))

theorem isBadAtomicWitness_eq (sub : List (List ConceptToken)) (rTypes : List ℕ) (m A : ℕ) :
    isBadAtomicWitness sub rTypes m A =
      (sub.contains ([(1, A, 0)] : List ConceptToken) &&
        (((List.range rTypes.length).any fun j =>
          m.testBit j && (rTypes.getD j 0).testBit (sub.idxOf [(1, A, 0)])) &&
        ((List.range rTypes.length).any fun j =>
          m.testBit j && !((rTypes.getD j 0).testBit (sub.idxOf [(1, A, 0)]))))) := by
  unfold isBadAtomicWitness; rfl

/-- Check whether mosaic bitmask `m` fails atomic consistency for some `A ∈ raw.sigC`. -/
def isBadAtomic (raw : RawALCH) (sub : List (List ConceptToken)) (rTypes : List ℕ) (m : ℕ) : Bool :=
  raw.2.2.1.any fun A => isBadAtomicWitness sub rTypes m A

theorem isBadAtomic_eq (raw : RawALCH) (sub : List (List ConceptToken)) (rTypes : List ℕ) (m : ℕ) :
    isBadAtomic raw sub rTypes m =
      raw.2.2.1.any (fun A => isBadAtomicWitness sub rTypes m A) := by
  unfold isBadAtomic; rfl

/-- Check whether mosaic bitmask `m'` is a completion of the successor partial-type family
`Dmc(m, j, cIdx)` triggered by `∃r.C` at subconcept index `cIdx` in type index `j`. -/
def isCompOfDmc (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (m j cIdx m' : ℕ) : Bool :=
  let w := sub.getD cIdx []
  let r := (w.headD (0, 0, 0)).2.2
  let cTailIdx := sub.idxOf w.tail
  let supR := superRolesExec raw.1.2 roles r
  let sigSup := raw.2.2.2.filter fun s => supR.contains s
  let hasMain := (List.range rTypes.length).any fun j' =>
    m'.testBit j' && (rTypes.getD j' 0).testBit cTailIdx &&
      viableSuccExec sub raw.1.2 roles (rTypes.getD j 0) r (rTypes.getD j' 0)
  let hasSlash := sigSup.all fun s =>
    (List.range rTypes.length).all fun u =>
      if m.testBit u then
        (List.range rTypes.length).any fun u' =>
          m'.testBit u' && viableSuccExec sub raw.1.2 roles (rTypes.getD u 0) s (rTypes.getD u' 0)
      else true
  hasMain && hasSlash

theorem isCompOfDmc_eq (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (m j cIdx m' : ℕ) :
    isCompOfDmc raw sub roles rTypes m j cIdx m' =
      (let w := sub.getD cIdx []
       let r := (w.headD (0, 0, 0)).2.2
       let cTailIdx := sub.idxOf w.tail
       let supR := superRolesExec raw.1.2 roles r
       let sigSup := raw.2.2.2.filter fun s => supR.contains s
       ((List.range rTypes.length).any fun j' =>
          m'.testBit j' && (rTypes.getD j' 0).testBit cTailIdx &&
            viableSuccExec sub raw.1.2 roles (rTypes.getD j 0) r (rTypes.getD j' 0)) &&
       (sigSup.all fun s =>
          (List.range rTypes.length).all fun u =>
            if m.testBit u then
              (List.range rTypes.length).any fun u' =>
                m'.testBit u' &&
                  viableSuccExec sub raw.1.2 roles (rTypes.getD u 0) s (rTypes.getD u' 0)
            else true)) := by
  unfold isCompOfDmc; rfl

/-- Check whether `(j, cIdx)` witnesses an existential saturation failure for mosaic bitmask `m`
against the currently active mosaics `< nMos` not in `sepTable`. -/
def isBadExWitness (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (nMos : ℕ) (sepTable : List (ℕ × List ℕ)) (m j cIdx : ℕ) : Bool :=
  let w := sub.getD cIdx []
  let hd := w.headD (0, 0, 0)
  m.testBit j && hd.1 == 4 && hd.2.1 == 1 && (rTypes.getD j 0).testBit cIdx &&
    !((List.range nMos).any fun m' =>
      !(isMosElim sepTable m') && isCompOfDmc raw sub roles rTypes m j cIdx m')

theorem isBadExWitness_eq (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (nMos : ℕ) (sepTable : List (ℕ × List ℕ)) (m j cIdx : ℕ) :
    isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx =
      (let w := sub.getD cIdx []
       let hd := w.headD (0, 0, 0)
       m.testBit j && hd.1 == 4 && hd.2.1 == 1 && (rTypes.getD j 0).testBit cIdx &&
         !((List.range nMos).any fun m' =>
           !(isMosElim sepTable m') && isCompOfDmc raw sub roles rTypes m j cIdx m')) := by
  unfold isBadExWitness; rfl

/-- Check whether mosaic bitmask `m` fails existential saturation against active mosaics. -/
def isBadEx (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (nMos : ℕ) (sepTable : List (ℕ × List ℕ)) (m : ℕ) : Bool :=
  (List.range rTypes.length).any fun j =>
    (List.range sub.length).any fun cIdx =>
      isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx

theorem isBadEx_eq (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (nMos : ℕ) (sepTable : List (ℕ × List ℕ)) (m : ℕ) :
    isBadEx raw sub roles rTypes nMos sepTable m =
      ((List.range rTypes.length).any fun j =>
        (List.range sub.length).any fun cIdx =>
          isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx) := by
  unfold isBadEx; rfl

/-- Append separator DAG nodes for an atomic-consistency failure on signature atom `A`. -/
def buildAtomicStep (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (nodes : List (DAGNode ℕ ℕ)) (A : ℕ) : List ℕ × List (DAGNode ℕ ℕ) :=
  let posIdx := nodes.length
  let negIdx := nodes.length + 1
  let aIdx := sub.idxOf [(1, A, 0)]
  let idxs := (List.range rTypes.length).map fun j =>
    if (rTypes.getD j 0).testBit aIdx then posIdx else negIdx
  (idxs, nodes ++ [.atom A, .neg posIdx])

theorem buildAtomicStep_eq (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (nodes : List (DAGNode ℕ ℕ)) (A : ℕ) :
    buildAtomicStep sub rTypes nodes A =
      ((List.range rTypes.length).map (fun j =>
          if (rTypes.getD j 0).testBit (sub.idxOf [(1, A, 0)]) then nodes.length
          else nodes.length + 1),
        nodes ++ [.atom A, .neg nodes.length]) := by
  unfold buildAtomicStep; rfl

/-- Append separator DAG nodes for an existential-saturation failure witnessed by `(m, j, cIdx)`,
implementing Lemma 6 (`partial_vs_complete`) and the inductive step of Theorem 4 directly in
the shared DAG. -/
def buildExStep (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (sepTable : List (ℕ × List ℕ)) (nodes : List (DAGNode ℕ ℕ)) (m j cIdx : ℕ) :
    List ℕ × List (DAGNode ℕ ℕ) :=
  let w := sub.getD cIdx []
  let r := (w.headD (0, 0, 0)).2.2
  let supR := superRolesExec raw.1.2 roles r
  let sigSup := raw.2.2.2.filter fun s => supR.contains s
  let compMos := sepTable.filter fun e => isCompOfDmc raw sub roles rTypes m j cIdx e.1
  let st1 := (List.range rTypes.length).foldl
    (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u' : ℕ) =>
      let cands := (compMos.filter fun e => e.1.testBit u').map fun e => e.2.getD u' 0
      let res := dagBigAnd st.1 cands
      (res.1, st.2 ++ [res.2]))
    (nodes, [])
  let nodes1 := st1.1
  let conjNodes := st1.2
  let st2 := (List.range rTypes.length).foldl
    (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
      let stRole := sigSup.foldl
        (fun (stR : List (DAGNode ℕ ℕ) × List ℕ) (s : ℕ) =>
          let slashU := (List.range rTypes.length).filter fun u' =>
            viableSuccExec sub raw.1.2 roles (rTypes.getD u 0) s (rTypes.getD u' 0)
          let resOr := dagBigOr stR.1 (slashU.map fun u' => conjNodes.getD u' 0)
          let resAll := dagForallRole resOr.1 s resOr.2
          (resAll.1, stR.2 ++ [resAll.2]))
        (st.1, [])
      let resAnd := dagBigAnd stRole.1 stRole.2
      (resAnd.1, st.2 ++ [resAnd.2]))
    (nodes1, [])
  let nodes2 := st2.1
  let sepOtherNodes := st2.2
  let otherIdxs := ((List.range rTypes.length).filter fun u => m.testBit u && !(u == j)).map
    fun u => sepOtherNodes.getD u 0
  let resOther := dagBigAnd nodes2 otherIdxs
  let sepJIdx := resOther.1.length
  let nodes4 := resOther.1 ++ [.neg resOther.2]
  let idxs := (List.range rTypes.length).map fun u =>
    if u == j then sepJIdx else sepOtherNodes.getD u 0
  (idxs, nodes4)

theorem buildExStep_eq (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (sepTable : List (ℕ × List ℕ)) (nodes : List (DAGNode ℕ ℕ)) (m j cIdx : ℕ) :
    buildExStep raw sub roles rTypes sepTable nodes m j cIdx =
      (let w := sub.getD cIdx []
       let r := (w.headD (0, 0, 0)).2.2
       let supR := superRolesExec raw.1.2 roles r
       let sigSup := raw.2.2.2.filter fun s => supR.contains s
       let compMos := sepTable.filter fun e => isCompOfDmc raw sub roles rTypes m j cIdx e.1
       let st1 := (List.range rTypes.length).foldl
         (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u' : ℕ) =>
           let cands := (compMos.filter fun e => e.1.testBit u').map fun e => e.2.getD u' 0
           let res := dagBigAnd st.1 cands
           (res.1, st.2 ++ [res.2])) (nodes, [])
       let st2 := (List.range rTypes.length).foldl
         (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
           let stRole := sigSup.foldl
             (fun (stR : List (DAGNode ℕ ℕ) × List ℕ) (s : ℕ) =>
               let slashU := (List.range rTypes.length).filter fun u' =>
                 viableSuccExec sub raw.1.2 roles (rTypes.getD u 0) s (rTypes.getD u' 0)
               let resOr := dagBigOr stR.1 (slashU.map fun u' => st1.2.getD u' 0)
               let resAll := dagForallRole resOr.1 s resOr.2
               (resAll.1, stR.2 ++ [resAll.2])) (st.1, [])
           let resAnd := dagBigAnd stRole.1 stRole.2
           (resAnd.1, st.2 ++ [resAnd.2])) (st1.1, [])
       let otherIdxs := ((List.range rTypes.length).filter fun u => m.testBit u && !(u == j)).map
         fun u => st2.2.getD u 0
       let resOther := dagBigAnd st2.1 otherIdxs
       let sepJIdx := resOther.1.length
       let nodes4 := resOther.1 ++ [.neg resOther.2]
       let idxs := (List.range rTypes.length).map fun u =>
         if u == j then sepJIdx else st2.2.getD u 0
       (idxs, nodes4)) := by
  unfold buildExStep; rfl

/-- One round of executable ALCH mosaic elimination: eliminates the first active bad mosaic `< nMos`
(checking atomic consistency first, then existential saturation) and appends its separator nodes. -/
def alchMosElimOneStep (raw : RawALCH) (sub : List (List ConceptToken)) (roles rTypes : List ℕ)
    (nMos : ℕ) (st : List (ℕ × List ℕ) × List (DAGNode ℕ ℕ)) :
    List (ℕ × List ℕ) × List (DAGNode ℕ ℕ) :=
  let sepTable := st.1
  let nodes := st.2
  let badAtList := (List.range nMos).filter fun m =>
    !(isMosElim sepTable m) && isBadAtomic raw sub rTypes m
  if !badAtList.isEmpty then
    let m := badAtList.headD 0
    let A := (raw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A).headD 0
    let res := buildAtomicStep sub rTypes nodes A
    ((m, res.1) :: sepTable, res.2)
  else
    let badExList := (List.range nMos).filter fun m =>
      !(isMosElim sepTable m) && isBadEx raw sub roles rTypes nMos sepTable m
    if !badExList.isEmpty then
      let m := badExList.headD 0
      let j := ((List.range rTypes.length).filter fun j =>
        (List.range sub.length).any fun cIdx =>
          isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx).headD 0
      let cIdx := ((List.range sub.length).filter fun cIdx =>
        isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx).headD 0
      let res := buildExStep raw sub roles rTypes sepTable nodes m j cIdx
      ((m, res.1) :: sepTable, res.2)
    else st

theorem alchMosElimOneStep_eq (raw : RawALCH) (sub : List (List ConceptToken))
    (roles rTypes : List ℕ) (nMos : ℕ) (st : List (ℕ × List ℕ) × List (DAGNode ℕ ℕ)) :
    alchMosElimOneStep raw sub roles rTypes nMos st =
      (let sepTable := st.1
       let nodes := st.2
       let badAtList := (List.range nMos).filter fun m =>
         !(isMosElim sepTable m) && isBadAtomic raw sub rTypes m
       if !badAtList.isEmpty then
         let m := badAtList.headD 0
         let A := (raw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A).headD 0
         let res := buildAtomicStep sub rTypes nodes A
         ((m, res.1) :: sepTable, res.2)
       else
         let badExList := (List.range nMos).filter fun m =>
           !(isMosElim sepTable m) && isBadEx raw sub roles rTypes nMos sepTable m
         if !badExList.isEmpty then
           let m := badExList.headD 0
           let j := ((List.range rTypes.length).filter fun j =>
             (List.range sub.length).any fun cIdx =>
               isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx).headD 0
           let cIdx := ((List.range sub.length).filter fun cIdx =>
             isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx).headD 0
           let res := buildExStep raw sub roles rTypes sepTable nodes m j cIdx
           ((m, res.1) :: sepTable, res.2)
         else st) := by
  unfold alchMosElimOneStep; rfl

/-- Check whether mosaic bitmask `m` contains a type with `C₀` and a type with `¬D₀`. -/
def isCDComp (rTypes : List ℕ) (c0Idx nd0Idx m : ℕ) : Bool :=
  ((List.range rTypes.length).any fun j => m.testBit j && (rTypes.getD j 0).testBit c0Idx) &&
  ((List.range rTypes.length).any fun j => m.testBit j && (rTypes.getD j 0).testBit nd0Idx)

theorem isCDComp_eq (rTypes : List ℕ) (c0Idx nd0Idx m : ℕ) :
    isCDComp rTypes c0Idx nd0Idx m =
      (((List.range rTypes.length).any fun j => m.testBit j && (rTypes.getD j 0).testBit c0Idx) &&
       ((List.range rTypes.length).any fun j =>
         m.testBit j && (rTypes.getD j 0).testBit nd0Idx)) := by
  unfold isCDComp; rfl

/-- Assemble the final interpolant DAG from the eliminated mosaic separator table via Lemma 6
applied to `{C₀, ¬D₀}`. -/
def alchBuildFinalDAG (raw : RawALCH) (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (sepTable : List (ℕ × List ℕ)) (nodes : List (DAGNode ℕ ℕ)) : ConceptDAG ℕ ℕ :=
  let c0Idx := sub.idxOf raw.2.1.1
  let nd0Idx := sub.idxOf ((2, 0, 0) :: raw.2.1.2)
  let cdMos := sepTable.filter fun e => isCDComp rTypes c0Idx nd0Idx e.1
  let c0Types := (List.range rTypes.length).filter fun u => (rTypes.getD u 0).testBit c0Idx
  let st := c0Types.foldl
    (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
      let cands := (cdMos.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0
      let res := dagBigAnd st.1 cands
      (res.1, st.2 ++ [res.2]))
    (nodes, [])
  let resRoot := dagBigOr st.1 st.2
  ⟨resRoot.1, resRoot.2⟩

theorem alchBuildFinalDAG_eq (raw : RawALCH) (sub : List (List ConceptToken)) (rTypes : List ℕ)
    (sepTable : List (ℕ × List ℕ)) (nodes : List (DAGNode ℕ ℕ)) :
    alchBuildFinalDAG raw sub rTypes sepTable nodes =
      (let c0Idx := sub.idxOf raw.2.1.1
       let nd0Idx := sub.idxOf ((2, 0, 0) :: raw.2.1.2)
       let cdMos := sepTable.filter fun e => isCDComp rTypes c0Idx nd0Idx e.1
       let c0Types := (List.range rTypes.length).filter fun u => (rTypes.getD u 0).testBit c0Idx
       let st := c0Types.foldl
         (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
           let cands := (cdMos.filter fun e => e.1.testBit u).map fun e => e.2.getD u 0
           let res := dagBigAnd st.1 cands
           (res.1, st.2 ++ [res.2])) (nodes, [])
       let resRoot := dagBigOr st.1 st.2
       ⟨resRoot.1, resRoot.2⟩) := by
  unfold alchBuildFinalDAG; rfl

/-- Padded executable ALCH DAG interpolant algorithm on `(raw, pad)`. -/
def alchInterpolantDAGPad (raw : RawALCH) (pad : ℕ) : ConceptDAG ℕ ℕ :=
  let sub := subListALCH raw
  let roles := allRolesALCH raw
  let rTypes := alchTypeElimExec raw pad
  let nMos := cappedTwoPow rTypes.length pad
  let finalSt := (alchMosElimOneStep raw sub roles rTypes nMos)^[nMos] ([], [])
  alchBuildFinalDAG raw sub rTypes finalSt.1 finalSt.2

theorem alchInterpolantDAGPad_eq (raw : RawALCH) (pad : ℕ) :
    alchInterpolantDAGPad raw pad =
      (let sub := subListALCH raw
       let roles := allRolesALCH raw
       let rTypes := alchTypeElimExec raw pad
       let nMos := cappedTwoPow rTypes.length pad
       let finalSt := (alchMosElimOneStep raw sub roles rTypes nMos)^[nMos] ([], [])
       alchBuildFinalDAG raw sub rTypes finalSt.1 finalSt.2) := by
  unfold alchInterpolantDAGPad; rfl

/-- Canonical double-exponentially padded ALCH DAG interpolant algorithm on `ALCHQuery`. -/
def alchInterpolantDAG (q : ALCHQuery) : ConceptDAG ℕ ℕ :=
  alchInterpolantDAGPad q.toRaw (2 ^ (2 ^ (subListALCH q.toRaw).length))

theorem alchInterpolantDAG_eq (q : ALCHQuery) :
    alchInterpolantDAG q =
      alchInterpolantDAGPad q.toRaw (2 ^ (2 ^ (subListALCH q.toRaw).length)) := by
  unfold alchInterpolantDAG; rfl

/-! ### Generic Structural Invariants and Step Size Bounds -/

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem list_headD_mem_of_not_isEmpty {α : Type*} {l : List α} (d : α)
    (h : (!l.isEmpty) = true) : l.headD d ∈ l := by
  cases l with
  | nil => simp at h
  | cons x xs => simp

/-- Generic structural invariant preserved on arbitrary `raw : RawALCH` inputs. -/
def GenericMosInv (raw : RawALCH) (rTypes : List ℕ) (nMos : ℕ)
    (st : List (ℕ × List ℕ) × List (DAGNode ℕ ℕ)) : Prop :=
  DAGNodesWF st.2 ∧
  DAGNodesSig (rawSig raw) st.2 ∧
  (st.1.map Prod.fst).Nodup ∧
  ∀ e ∈ st.1, e.1 < nMos ∧ e.2.length = rTypes.length ∧
    ∀ j < rTypes.length, e.2.getD j 0 < st.2.length

theorem genericMosInv_iff (raw : RawALCH) (rTypes : List ℕ) (nMos : ℕ)
    (st : List (ℕ × List ℕ) × List (DAGNode ℕ ℕ)) :
    GenericMosInv raw rTypes nMos st ↔
      DAGNodesWF st.2 ∧ DAGNodesSig (rawSig raw) st.2 ∧ (st.1.map Prod.fst).Nodup ∧
        ∀ e ∈ st.1, e.1 < nMos ∧ e.2.length = rTypes.length ∧
          ∀ j < rTypes.length, e.2.getD j 0 < st.2.length := by
  unfold GenericMosInv; rfl

/-- Per-step upper bound on the number of DAG nodes appended by `alchMosElimOneStep`. -/
def alchStepNodeCap (raw : RawALCH) (rTypes : List ℕ) (nMos : ℕ) : ℕ :=
  rTypes.length * (nMos + 1) +
    rTypes.length * (raw.2.2.2.length * (4 * rTypes.length + 6) + 1) +
    rTypes.length + 4

theorem alchStepNodeCap_eq (raw : RawALCH) (rTypes : List ℕ) (nMos : ℕ) :
    alchStepNodeCap raw rTypes nMos =
      rTypes.length * (nMos + 1) +
        rTypes.length * (raw.2.2.2.length * (4 * rTypes.length + 6) + 1) +
        rTypes.length + 4 := by
  unfold alchStepNodeCap; rfl

private theorem dagAcc_nil_spec {sig : Signature ℕ ℕ} {nd0 : List (DAGNode ℕ ℕ)} {acc0 : List ℕ}
    (hwf : DAGNodesWF nd0) (hSig : DAGNodesSig sig nd0) (hAcc : ∀ i ∈ acc0, i < nd0.length)
    {P : ∀ (k : ℕ), k < 0 → Prop} :
    (∃ ext, nd0 = nd0 ++ ext ∧ ext.length ≤ 0) ∧
    DAGNodesWF nd0 ∧ DAGNodesSig sig nd0 ∧
    acc0.length = acc0.length + 0 ∧
    (∀ i < acc0.length, acc0.getD i 0 = acc0.getD i 0) ∧
    (∀ i ∈ acc0, i < nd0.length) ∧
    (∀ (k : ℕ) (hk : k < 0), P k hk) :=
  ⟨⟨[], by simp, by simp⟩, hwf, hSig, by simp, fun _ _ => rfl, hAcc,
    fun k hk => False.elim (Nat.not_lt_zero k hk)⟩

theorem foldl_dagBigAnd_spec {sig : Signature ℕ ℕ} {α : Type*}
    (xs : List α) (getIdxs : α → List ℕ) (maxLen : ℕ)
    (hMax : ∀ x ∈ xs, (getIdxs x).length ≤ maxLen) :
    ∀ (nd0 : List (DAGNode ℕ ℕ)) (acc0 : List ℕ),
      DAGNodesWF nd0 → DAGNodesSig sig nd0 →
      (∀ i ∈ acc0, i < nd0.length) →
      (∀ x ∈ xs, ∀ i ∈ getIdxs x, i < nd0.length) →
      let st := xs.foldl
        (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (x : α) =>
          let res := dagBigAnd st.1 (getIdxs x)
          (res.1, st.2 ++ [res.2])) (nd0, acc0)
      (∃ ext, st.1 = nd0 ++ ext ∧ ext.length ≤ xs.length * (maxLen + 1)) ∧
      DAGNodesWF st.1 ∧ DAGNodesSig sig st.1 ∧
      st.2.length = acc0.length + xs.length ∧
      (∀ i < acc0.length, st.2.getD i 0 = acc0.getD i 0) ∧
      (∀ i ∈ st.2, i < st.1.length) ∧
      (∀ (k : ℕ) (hk : k < xs.length) (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt st.1 (st.2.getD (acc0.length + k) 0)).eval I ↔
          ∀ j ∈ getIdxs xs[k], d ∈ (dagUnfoldAt nd0 j).eval I) := by
  induction xs with
  | nil =>
    intro nd0 acc0 hwf hSig hAcc _
    simpa using dagAcc_nil_spec hwf hSig hAcc (P := fun k hk =>
      ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt nd0 (acc0.getD (acc0.length + k) 0)).eval I ↔
          ∀ j ∈ getIdxs ([] : List α)[k], d ∈ (dagUnfoldAt nd0 j).eval I)
  | cons a as ih =>
    intro nd0 acc0 hwf hSig hAcc hGet
    simp only [List.foldl_cons]
    have hres := dagBigAnd_spec.{u} hwf hSig (hGet a (by simp))
    rcases hres with ⟨⟨ext1, hext1, hlen1⟩, hwf1, hSig1, hidx1, heval1⟩
    have hLenLe : nd0.length ≤ (dagBigAnd nd0 (getIdxs a)).1.length := by
      rw [hext1, List.length_append]; omega
    have hAcc1 : ∀ i ∈ acc0 ++ [(dagBigAnd nd0 (getIdxs a)).2],
        i < (dagBigAnd nd0 (getIdxs a)).1.length := by
      intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact (hAcc i h).trans_le hLenLe
      · rw [List.mem_singleton.mp h]; exact hidx1
    have hGet1 : ∀ x ∈ as, ∀ i ∈ getIdxs x, i < (dagBigAnd nd0 (getIdxs a)).1.length :=
      fun x hx i hi => (hGet x (by simp [hx]) i hi).trans_le hLenLe
    have hih := ih (fun x hx => hMax x (by simp [hx]))
      (dagBigAnd nd0 (getIdxs a)).1 (acc0 ++ [(dagBigAnd nd0 (getIdxs a)).2])
      hwf1 hSig1 hAcc1 hGet1
    rcases hih with ⟨⟨ext2, hext2, hlen2⟩, hwf2, hSig2, hLen2, hPref2, hMem2, hEval2⟩
    have haLen : (getIdxs a).length ≤ maxLen := hMax a (by simp)
    refine ⟨⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc], ?_⟩, hwf2, hSig2,
      by simp [hLen2]; omega, ?_, hMem2, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have : (as.length + 1) * (maxLen + 1) = as.length * (maxLen + 1) + (maxLen + 1) := by ring
      omega
    · intro i hi
      have hi' : i < (acc0 ++ [(dagBigAnd nd0 (getIdxs a)).2]).length := by simp; omega
      rw [hPref2 i hi', list_getD_eq_getElem _ _ _ hi', List.getElem_append_left hi,
        list_getD_eq_getElem _ _ _ hi]
    · intro k hk I d
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have hlt : acc0.length < (acc0 ++ [(dagBigAnd nd0 (getIdxs a)).2]).length := by simp
        rw [hPref2 acc0.length hlt, list_getD_eq_getElem _ _ _ hlt,
          List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [hext2, dagUnfoldAt_append hwf1 hidx1]
        exact heval1 I d
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < as.length := Nat.lt_of_succ_lt_succ hk
        have hEqIdx : acc0.length + (k' + 1) =
            (acc0 ++ [(dagBigAnd nd0 (getIdxs a)).2]).length + k' := by simp; omega
        rw [hEqIdx, hEval2 k' hk' I d]
        constructor
        · intro h j hj
          have hjLt : j < nd0.length := hGet as[k'] (by simp) j hj
          simpa [hext1, dagUnfoldAt_append hwf hjLt] using h j hj
        · intro h j hj
          have hjLt : j < nd0.length := hGet as[k'] (by simp) j hj
          simpa [hext1, dagUnfoldAt_append hwf hjLt] using h j hj

private theorem foldl_sigSup_spec {sig : Signature ℕ ℕ}
    (sigSup : List ℕ) (hSigSup : ∀ s ∈ sigSup, s ∈ sig.roles)
    (getOrIdxs : ℕ → List ℕ) (maxOrLen : ℕ)
    (hMaxOr : ∀ s ∈ sigSup, (getOrIdxs s).length ≤ maxOrLen) :
    ∀ (nd0 : List (DAGNode ℕ ℕ)) (acc0 : List ℕ),
      DAGNodesWF nd0 → DAGNodesSig sig nd0 →
      (∀ i ∈ acc0, i < nd0.length) →
      (∀ s ∈ sigSup, ∀ i ∈ getOrIdxs s, i < nd0.length) →
      let st := sigSup.foldl
        (fun (stR : List (DAGNode ℕ ℕ) × List ℕ) (s : ℕ) =>
          let resOr := dagBigOr stR.1 (getOrIdxs s)
          let resAll := dagForallRole resOr.1 s resOr.2
          (resAll.1, stR.2 ++ [resAll.2])) (nd0, acc0)
      (∃ ext, st.1 = nd0 ++ ext ∧ ext.length ≤ sigSup.length * (4 * maxOrLen + 5)) ∧
      DAGNodesWF st.1 ∧ DAGNodesSig sig st.1 ∧
      st.2.length = acc0.length + sigSup.length ∧
      (∀ i < acc0.length, st.2.getD i 0 = acc0.getD i 0) ∧
      (∀ i ∈ st.2, i < st.1.length) ∧
      (∀ (k : ℕ) (hk : k < sigSup.length) (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt st.1 (st.2.getD (acc0.length + k) 0)).eval I ↔
          ∀ e : I.Domain, I.interpR sigSup[k] d e →
            ∃ j ∈ getOrIdxs sigSup[k], e ∈ (dagUnfoldAt nd0 j).eval I) := by
  induction sigSup with
  | nil =>
    intro nd0 acc0 hwf hSig hAcc _
    simpa using dagAcc_nil_spec hwf hSig hAcc (P := fun k hk =>
      ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt nd0 (acc0.getD (acc0.length + k) 0)).eval I ↔
          ∀ e : I.Domain, I.interpR ([] : List ℕ)[k] d e →
            ∃ j ∈ getOrIdxs ([] : List ℕ)[k], e ∈ (dagUnfoldAt nd0 j).eval I)
  | cons s ss ih =>
    intro nd0 acc0 hwf hSig hAcc hGet
    simp only [List.foldl_cons]
    have hsMem : s ∈ sig.roles := hSigSup s (by simp)
    have hOr := dagBigOr_spec.{u} hwf hSig (hGet s (by simp))
    rcases hOr with ⟨⟨extOr, hextOr, hlenOr⟩, hwfOr, hSigOr, hidxOr, hevalOr⟩
    have hAll := dagForallRole_spec.{u} hwfOr hSigOr hsMem hidxOr
    rcases hAll with ⟨⟨extAll, hextAll, hlenAll⟩, hwfAll, hSigAll, hidxAll, hevalAll⟩
    let resOr := dagBigOr nd0 (getOrIdxs s)
    let resAll := dagForallRole resOr.1 s resOr.2
    have hndAll : resAll.1 = nd0 ++ (extOr ++ extAll) := by
      change (dagForallRole (dagBigOr nd0 (getOrIdxs s)).1 s (dagBigOr nd0 (getOrIdxs s)).2).1 = _
      rw [hextAll, hextOr, List.append_assoc]
    have hLenLe : nd0.length ≤ resAll.1.length := by rw [hndAll, List.length_append]; omega
    have hAcc1 : ∀ i ∈ acc0 ++ [resAll.2], i < resAll.1.length := by
      intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact (hAcc i h).trans_le hLenLe
      · rw [List.mem_singleton.mp h]; exact hidxAll
    have hGet1 : ∀ s' ∈ ss, ∀ i ∈ getOrIdxs s', i < resAll.1.length :=
      fun s' hs' i hi => (hGet s' (by simp [hs']) i hi).trans_le hLenLe
    have hih := ih (fun s' hs' => hSigSup s' (by simp [hs']))
      (fun s' hs' => hMaxOr s' (by simp [hs']))
      resAll.1 (acc0 ++ [resAll.2]) hwfAll hSigAll hAcc1 hGet1
    rcases hih with ⟨⟨ext2, hext2, hlen2⟩, hwf2, hSig2, hLen2, hPref2, hMem2, hEval2⟩
    have hsLen : (getOrIdxs s).length ≤ maxOrLen := hMaxOr s (by simp)
    refine ⟨⟨(extOr ++ extAll) ++ ext2, by rw [hext2, hndAll, List.append_assoc], ?_⟩,
      hwf2, hSig2, by rw [hLen2]; simp; omega, ?_, hMem2, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have : (ss.length + 1) * (4 * maxOrLen + 5) =
          ss.length * (4 * maxOrLen + 5) + (4 * maxOrLen + 5) := by ring
      omega
    · intro i hi
      have hi' : i < (acc0 ++ [resAll.2]).length := by simp; omega
      rw [hPref2 i hi', list_getD_eq_getElem _ _ _ hi', List.getElem_append_left hi,
        list_getD_eq_getElem _ _ _ hi]
    · intro k hk I d
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have hlt : acc0.length < (acc0 ++ [resAll.2]).length := by simp
        rw [hPref2 acc0.length hlt, list_getD_eq_getElem _ _ _ hlt,
          List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [hext2, dagUnfoldAt_append hwfAll hidxAll, hevalAll I d, Concept.mem_eval_forallRole]
        constructor
        · intro h e hse
          exact (hevalOr I e).mp (h e hse)
        · intro h e hse
          exact (hevalOr I e).mpr (h e hse)
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < ss.length := Nat.lt_of_succ_lt_succ hk
        have hEqIdx : acc0.length + (k' + 1) = (acc0 ++ [resAll.2]).length + k' := by simp; omega
        rw [hEqIdx, hEval2 k' hk' I d]
        constructor
        · intro h e hse
          rcases h e hse with ⟨j, hj, hje⟩
          have hjLt : j < nd0.length := hGet ss[k'] (by simp) j hj
          exact ⟨j, hj, by simpa [hndAll, dagUnfoldAt_append hwf hjLt] using hje⟩
        · intro h e hse
          rcases h e hse with ⟨j, hj, hje⟩
          have hjLt : j < nd0.length := hGet ss[k'] (by simp) j hj
          exact ⟨j, hj, by simpa [hndAll, dagUnfoldAt_append hwf hjLt] using hje⟩

private theorem foldl_sepOther_spec {sig : Signature ℕ ℕ}
    (us : List ℕ) (sigSup : List ℕ) (hSigSup : ∀ s ∈ sigSup, s ∈ sig.roles)
    (getOrIdxs : ℕ → ℕ → List ℕ) (maxOrLen : ℕ)
    (hMaxOr : ∀ u ∈ us, ∀ s ∈ sigSup, (getOrIdxs u s).length ≤ maxOrLen) :
    ∀ (nd0 : List (DAGNode ℕ ℕ)) (acc0 : List ℕ),
      DAGNodesWF nd0 → DAGNodesSig sig nd0 →
      (∀ i ∈ acc0, i < nd0.length) →
      (∀ u ∈ us, ∀ s ∈ sigSup, ∀ i ∈ getOrIdxs u s, i < nd0.length) →
      let st := us.foldl
        (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
          let stRole := sigSup.foldl
            (fun (stR : List (DAGNode ℕ ℕ) × List ℕ) (s : ℕ) =>
              let resOr := dagBigOr stR.1 (getOrIdxs u s)
              let resAll := dagForallRole resOr.1 s resOr.2
              (resAll.1, stR.2 ++ [resAll.2]))
            (st.1, [])
          let resAnd := dagBigAnd stRole.1 stRole.2
          (resAnd.1, st.2 ++ [resAnd.2])) (nd0, acc0)
      (∃ ext, st.1 = nd0 ++ ext ∧
        ext.length ≤ us.length * (sigSup.length * (4 * maxOrLen + 6) + 1)) ∧
      DAGNodesWF st.1 ∧ DAGNodesSig sig st.1 ∧
      st.2.length = acc0.length + us.length ∧
      (∀ i < acc0.length, st.2.getD i 0 = acc0.getD i 0) ∧
      (∀ i ∈ st.2, i < st.1.length) ∧
      (∀ (k : ℕ) (hk : k < us.length) (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt st.1 (st.2.getD (acc0.length + k) 0)).eval I ↔
          ∀ s ∈ sigSup, ∀ e : I.Domain, I.interpR s d e →
            ∃ j ∈ getOrIdxs us[k] s, e ∈ (dagUnfoldAt nd0 j).eval I) := by
  induction us with
  | nil =>
    intro nd0 acc0 hwf hSig hAcc _
    simpa using dagAcc_nil_spec hwf hSig hAcc (P := fun k hk =>
      ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt nd0 (acc0.getD (acc0.length + k) 0)).eval I ↔
          ∀ s ∈ sigSup, ∀ e : I.Domain, I.interpR s d e →
            ∃ j ∈ getOrIdxs ([] : List ℕ)[k] s, e ∈ (dagUnfoldAt nd0 j).eval I)
  | cons u us' ih =>
    intro nd0 acc0 hwf hSig hAcc hGet
    simp only [List.foldl_cons]
    have hRole := foldl_sigSup_spec.{u} sigSup hSigSup (getOrIdxs u) maxOrLen
      (hMaxOr u (by simp)) nd0 [] hwf hSig (by simp) (hGet u (by simp))
    rcases hRole with ⟨⟨extR, hextR, hlenR⟩, hwfR, hSigR, hLenR, _, hMemR, hEvalR⟩
    let stRole := sigSup.foldl
      (fun (stR : List (DAGNode ℕ ℕ) × List ℕ) (s : ℕ) =>
        let resOr := dagBigOr stR.1 (getOrIdxs u s)
        let resAll := dagForallRole resOr.1 s resOr.2
        (resAll.1, stR.2 ++ [resAll.2])) (nd0, [])
    have hAnd := dagBigAnd_spec.{u} hwfR hSigR hMemR
    rcases hAnd with ⟨⟨extA, hextA, hlenA⟩, hwfA, hSigA, hidxA, hevalA⟩
    let resAnd := dagBigAnd stRole.1 stRole.2
    have hndA : resAnd.1 = nd0 ++ (extR ++ extA) := by
      change (dagBigAnd stRole.1 stRole.2).1 = _
      rw [hextA, hextR, List.append_assoc]
    have hLenLe : nd0.length ≤ resAnd.1.length := by rw [hndA, List.length_append]; omega
    have hAcc1 : ∀ i ∈ acc0 ++ [resAnd.2], i < resAnd.1.length := by
      intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact (hAcc i h).trans_le hLenLe
      · rw [List.mem_singleton.mp h]; exact hidxA
    have hGet1 : ∀ u' ∈ us', ∀ s ∈ sigSup, ∀ i ∈ getOrIdxs u' s, i < resAnd.1.length :=
      fun u' hu' s hs i hi => (hGet u' (by simp [hu']) s hs i hi).trans_le hLenLe
    have hih := ih (fun u' hu' => hMaxOr u' (by simp [hu']))
      resAnd.1 (acc0 ++ [resAnd.2]) hwfA hSigA hAcc1 hGet1
    rcases hih with ⟨⟨ext2, hext2, hlen2⟩, hwf2, hSig2, hLen2, hPref2, hMem2, hEval2⟩
    refine ⟨⟨(extR ++ extA) ++ ext2, by rw [hext2, hndA, List.append_assoc], ?_⟩,
      hwf2, hSig2, by rw [hLen2]; simp; omega, ?_, hMem2, ?_⟩
    · simp only [List.length_append, List.length_cons]
      have hRlen : stRole.2.length = sigSup.length := by
        dsimp only [stRole]; rw [hLenR]; simp
      have hlenA' : extA.length ≤ sigSup.length + 1 := by rwa [← hRlen]
      have : (us'.length + 1) * (sigSup.length * (4 * maxOrLen + 6) + 1) =
          us'.length * (sigSup.length * (4 * maxOrLen + 6) + 1) +
            (sigSup.length * (4 * maxOrLen + 5) + sigSup.length + 1) := by ring
      omega
    · intro i hi
      have hi' : i < (acc0 ++ [resAnd.2]).length := by simp; omega
      rw [hPref2 i hi', list_getD_eq_getElem _ _ _ hi', List.getElem_append_left hi,
        list_getD_eq_getElem _ _ _ hi]
    · intro k hk I d
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have hlt : acc0.length < (acc0 ++ [resAnd.2]).length := by simp
        rw [hPref2 acc0.length hlt, list_getD_eq_getElem _ _ _ hlt,
          List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [hext2, dagUnfoldAt_append hwfA hidxA, hevalA I d]
        have hRlen : stRole.2.length = sigSup.length := by
          dsimp only [stRole]; rw [hLenR]; simp
        constructor
        · intro hall s hs e hse
          obtain ⟨ks, hks, hksEq⟩ := List.getElem_of_mem hs
          have hidxMem : stRole.2.getD ks 0 ∈ stRole.2 := by
            have hks' : ks < stRole.2.length := by rw [hRlen]; exact hks
            rw [list_getD_eq_getElem _ _ _ hks']
            exact List.getElem_mem hks'
          have h1 := hall _ hidxMem
          have h2 := (hEvalR ks hks I d).mp (by simpa [stRole] using h1) e
            (by simpa [hksEq] using hse)
          simpa [hksEq] using h2
        · intro hall idx hidx
          obtain ⟨ks, hks, hksEq⟩ := List.getElem_of_mem hidx
          have hksS : ks < sigSup.length := by rwa [← hRlen]
          have hEq : stRole.2.getD (0 + ks) 0 = idx := by
            rw [Nat.zero_add, list_getD_eq_getElem _ _ _ hks]; exact hksEq
          rw [← hEq]
          exact (hEvalR ks hksS I d).mpr
            (fun e hse => hall sigSup[ks] (List.getElem_mem hksS) e hse)
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < us'.length := Nat.lt_of_succ_lt_succ hk
        have hEqIdx : acc0.length + (k' + 1) = (acc0 ++ [resAnd.2]).length + k' := by simp; omega
        rw [hEqIdx, hEval2 k' hk' I d]
        constructor
        · intro h s hs e hse
          rcases h s hs e hse with ⟨j, hj, hje⟩
          have hjLt : j < nd0.length := hGet us'[k'] (by simp) s hs j hj
          exact ⟨j, hj, by simpa [hndA, dagUnfoldAt_append hwf hjLt] using hje⟩
        · intro h s hs e hse
          rcases h s hs e hse with ⟨j, hj, hje⟩
          have hjLt : j < nd0.length := hGet us'[k'] (by simp) s hs j hj
          exact ⟨j, hj, by simpa [hndA, dagUnfoldAt_append hwf hjLt] using hje⟩

/-- Generic structural and size preservation theorem for `buildAtomicStep`. -/
theorem buildAtomicStep_spec {raw : RawALCH} {sub : List (List ConceptToken)} {rTypes : List ℕ}
    {nodes : List (DAGNode ℕ ℕ)} {A : ℕ} (hwf : DAGNodesWF nodes)
    (hSig : DAGNodesSig (rawSig raw) nodes) (hA : A ∈ raw.2.2.1) :
    let res := buildAtomicStep sub rTypes nodes A
    (∃ ext, res.2 = nodes ++ ext ∧ ext.length = 2) ∧
    DAGNodesWF res.2 ∧ DAGNodesSig (rawSig raw) res.2 ∧
    res.1.length = rTypes.length ∧
    (∀ j < rTypes.length, res.1.getD j 0 < res.2.length) := by
  have hwf1 : DAGNodesWF (nodes ++ [.atom A]) :=
    dagNodesWF_append_one hwf (ConceptDAG.nodeWellFormed_atom _ _)
  have hwf2 : DAGNodesWF ((nodes ++ [.atom A]) ++ [.neg nodes.length]) :=
    dagNodesWF_append_one hwf1 ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by simp))
  have hEq : nodes ++ [.atom A, .neg nodes.length] =
      (nodes ++ [.atom A]) ++ [.neg nodes.length] := by simp
  have hSig2 : DAGNodesSig (rawSig raw) (nodes ++ [.atom A, .neg nodes.length]) := by
    rw [hEq]
    exact dagNodesSig_append_one
      (dagNodesSig_append_one hSig ((ConceptDAG.nodeInSignature_atom _ _).mpr hA))
      (ConceptDAG.nodeInSignature_neg _ _)
  refine ⟨⟨[.atom A, .neg nodes.length], rfl, rfl⟩,
    by change DAGNodesWF (nodes ++ [.atom A, .neg nodes.length]); rw [hEq]; exact hwf2,
    hSig2, by simp [buildAtomicStep], fun j hj => ?_⟩
  change (((List.range rTypes.length).map fun k =>
    if (rTypes.getD k 0).testBit (sub.idxOf [(1, A, 0)]) then nodes.length
    else nodes.length + 1).getD j 0) < (nodes ++ [DAGNode.atom A, DAGNode.neg nodes.length]).length
  rw [list_getD_eq_getElem _ _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  simp only [List.length_append, List.length_cons, List.length_nil]
  split_ifs <;> omega

/-- Generic structural, semantic, and size preservation theorem for `buildExStep`. -/
theorem buildExStep_spec {raw : RawALCH} {sub : List (List ConceptToken)} {roles rTypes : List ℕ}
    {sepTable : List (ℕ × List ℕ)} {nodes : List (DAGNode ℕ ℕ)} {m j cIdx : ℕ}
    (hwf : DAGNodesWF nodes) (hSig : DAGNodesSig (rawSig raw) nodes)
    (hTab : ∀ e ∈ sepTable, ∀ u < rTypes.length, e.2.getD u 0 < nodes.length) :
    let res := buildExStep raw sub roles rTypes sepTable nodes m j cIdx
    (∃ ext, res.2 = nodes ++ ext ∧
      ext.length ≤ rTypes.length * (sepTable.length + 1) +
        rTypes.length * (raw.2.2.2.length * (4 * rTypes.length + 6) + 1) +
        rTypes.length + 2) ∧
    DAGNodesWF res.2 ∧ DAGNodesSig (rawSig raw) res.2 ∧
    res.1.length = rTypes.length ∧
    (∀ u < rTypes.length, res.1.getD u 0 < res.2.length) ∧
    (∀ u < rTypes.length, ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
      let w := sub.getD cIdx []
      let r := (w.headD (0, 0, 0)).2.2
      let sigSup := raw.2.2.2.filter fun s => (superRolesExec raw.1.2 roles r).contains s
      let compMos := sepTable.filter fun e => isCompOfDmc raw sub roles rTypes m j cIdx e.1
      let semOther (v : ℕ) (x : I.Domain) : Prop :=
        ∀ s ∈ sigSup, ∀ e : I.Domain, I.interpR s x e →
          ∃ u' < rTypes.length,
            viableSuccExec sub raw.1.2 roles (rTypes.getD v 0) s (rTypes.getD u' 0) = true ∧
            ∀ entry ∈ compMos, entry.1.testBit u' = true →
              e ∈ (dagUnfoldAt nodes (entry.2.getD u' 0)).eval I
      d ∈ (dagUnfoldAt res.2 (res.1.getD u 0)).eval I ↔
        if u = j then ¬ ∀ v < rTypes.length, m.testBit v = true → v ≠ j → semOther v d
        else semOther u d) := by
  let w := sub.getD cIdx []
  let r := (w.headD (0, 0, 0)).2.2
  let supR := superRolesExec raw.1.2 roles r
  let sigSup := raw.2.2.2.filter fun s => supR.contains s
  let compMos := sepTable.filter fun e => isCompOfDmc raw sub roles rTypes m j cIdx e.1
  have hCompLen : compMos.length ≤ sepTable.length := List.length_filter_le _ _
  have hSigSupLen : sigSup.length ≤ raw.2.2.2.length := List.length_filter_le _ _
  have hSigSupMem : ∀ s ∈ sigSup, s ∈ (rawSig raw).roles :=
    fun s hs => (List.mem_filter.mp hs).1
  have hSt1 := foldl_dagBigAnd_spec.{u} (List.range rTypes.length)
    (fun u' => (compMos.filter fun e => e.1.testBit u').map fun e => e.2.getD u' 0)
    sepTable.length
    (fun u' _ => by
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans hCompLen)
    nodes [] hwf hSig (by simp)
    (fun u' hu' idx hidx => by
      rcases List.mem_map.mp hidx with ⟨e, he, rfl⟩
      exact hTab e (List.mem_filter.mp (List.mem_filter.mp he).1).1 u' (List.mem_range.mp hu'))
  rcases hSt1 with ⟨⟨ext1, hext1, hlen1⟩, hwf1, hSig1, hLen1, _, hMem1, hEval1⟩
  let st1 := (List.range rTypes.length).foldl
    (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u' : ℕ) =>
      let cands := (compMos.filter fun e => e.1.testBit u').map fun e => e.2.getD u' 0
      let res := dagBigAnd st.1 cands
      (res.1, st.2 ++ [res.2])) (nodes, [])
  have hConjLen : st1.2.length = rTypes.length := by dsimp only [st1]; rw [hLen1]; simp
  have hSt2 := foldl_sepOther_spec.{u} (List.range rTypes.length) sigSup hSigSupMem
    (fun u s => ((List.range rTypes.length).filter fun u' =>
      viableSuccExec sub raw.1.2 roles (rTypes.getD u 0) s (rTypes.getD u' 0)).map
      fun u' => st1.2.getD u' 0)
    rTypes.length
    (fun u _ s _ => by
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans_eq (List.length_range))
    st1.1 [] hwf1 hSig1 (by simp)
    (fun u _ s _ idx hidx => by
      rcases List.mem_map.mp hidx with ⟨u', hu', rfl⟩
      have hu'Lt : u' < st1.2.length := by
        rw [hConjLen]; exact List.mem_range.mp (List.mem_filter.mp hu').1
      rw [list_getD_eq_getElem _ _ _ hu'Lt]
      exact hMem1 _ (List.getElem_mem hu'Lt))
  rcases hSt2 with ⟨⟨ext2, hext2, hlen2⟩, hwf2, hSig2, hLen2, _, hMem2, hEval2⟩
  let st2 := (List.range rTypes.length).foldl
    (fun (st : List (DAGNode ℕ ℕ) × List ℕ) (u : ℕ) =>
      let stRole := sigSup.foldl
        (fun (stR : List (DAGNode ℕ ℕ) × List ℕ) (s : ℕ) =>
          let slashU := (List.range rTypes.length).filter fun u' =>
            viableSuccExec sub raw.1.2 roles (rTypes.getD u 0) s (rTypes.getD u' 0)
          let resOr := dagBigOr stR.1 (slashU.map fun u' => st1.2.getD u' 0)
          let resAll := dagForallRole resOr.1 s resOr.2
          (resAll.1, stR.2 ++ [resAll.2])) (st.1, [])
      let resAnd := dagBigAnd stRole.1 stRole.2
      (resAnd.1, st.2 ++ [resAnd.2])) (st1.1, [])
  have hOtherLen : st2.2.length = rTypes.length := by dsimp only [st2]; rw [hLen2]; simp
  let otherIdxs := ((List.range rTypes.length).filter fun u => m.testBit u && !(u == j)).map
    fun u => st2.2.getD u 0
  have hOtherMem : ∀ idx ∈ otherIdxs, idx < st2.1.length := by
    intro idx hidx
    rcases List.mem_map.mp hidx with ⟨u, hu, rfl⟩
    have huLt : u < st2.2.length := by
      rw [hOtherLen]; exact List.mem_range.mp (List.mem_filter.mp hu).1
    rw [list_getD_eq_getElem _ _ _ huLt]
    exact hMem2 _ (List.getElem_mem huLt)
  have hResOther := dagBigAnd_spec.{u} hwf2 hSig2 hOtherMem
  rcases hResOther with ⟨⟨ext3, hext3, hlen3⟩, hwf3, hSig3, hidx3, heval3⟩
  let resOther := dagBigAnd st2.1 otherIdxs
  have hOtherIdxsLen : otherIdxs.length ≤ rTypes.length := by
    simp only [otherIdxs, List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  let nodes4 : List (DAGNode ℕ ℕ) := resOther.1 ++ [.neg resOther.2]
  have hwf4 : DAGNodesWF nodes4 :=
    dagNodesWF_append_one hwf3 ((ConceptDAG.nodeWellFormed_neg _ _).mpr hidx3)
  have hSig4 : DAGNodesSig (rawSig raw) nodes4 :=
    dagNodesSig_append_one hSig3 (ConceptDAG.nodeInSignature_neg _ _)
  have h3 : resOther.1 = st2.1 ++ ext3 := hext3
  have hNodes4Eq : nodes4 = nodes ++ (ext1 ++ ext2 ++ ext3 ++ [DAGNode.neg resOther.2]) := by
    have h1 : st1.1 = nodes ++ ext1 := hext1
    have h2 : st2.1 = st1.1 ++ ext2 := hext2
    dsimp only [nodes4]
    rw [h3, h2, h1]
    simp only [List.append_assoc]
  have hExtLen : (ext1 ++ ext2 ++ ext3 ++ [DAGNode.neg resOther.2]).length ≤
      rTypes.length * (sepTable.length + 1) +
        rTypes.length * (raw.2.2.2.length * (4 * rTypes.length + 6) + 1) +
        rTypes.length + 2 := by
    simp only [List.length_append, List.length_singleton]
    have h2le : rTypes.length * (sigSup.length * (4 * rTypes.length + 6) + 1) ≤
        rTypes.length * (raw.2.2.2.length * (4 * rTypes.length + 6) + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSigSupLen) 1)
    simp only [List.length_range] at hlen1 hlen2
    omega
  refine ⟨⟨ext1 ++ ext2 ++ ext3 ++ [DAGNode.neg resOther.2], hNodes4Eq, hExtLen⟩, hwf4, hSig4,
    by change ((List.range rTypes.length).map _).length = _; simp, fun u hu => ?_,
    fun u hu I d => ?_⟩
  · change (((List.range rTypes.length).map fun v =>
      if v == j then resOther.1.length else st2.2.getD v 0).getD u 0) < nodes4.length
    rw [list_getD_eq_getElem _ _ _ (by simpa using hu), List.getElem_map, List.getElem_range]
    split_ifs
    · simp [nodes4]
    · have hu2 : u < st2.2.length := by rwa [hOtherLen]
      have hlt2 : st2.2.getD u 0 < st2.1.length := by
        rw [list_getD_eq_getElem _ _ _ hu2]; exact hMem2 _ (List.getElem_mem hu2)
      have hlen24 : st2.1.length ≤ nodes4.length := by
        dsimp only [nodes4]; rw [h3, List.length_append, List.length_append]; omega
      exact hlt2.trans_le hlen24
  · have hSemOther : ∀ (v : ℕ) (hv : v < rTypes.length),
        d ∈ (dagUnfoldAt st2.1 (st2.2.getD v 0)).eval I ↔
          ∀ s ∈ sigSup, ∀ e : I.Domain, I.interpR s d e →
            ∃ u' < rTypes.length,
              viableSuccExec sub raw.1.2 roles (rTypes.getD v 0) s (rTypes.getD u' 0) = true ∧
              ∀ entry ∈ compMos, entry.1.testBit u' = true →
                e ∈ (dagUnfoldAt nodes (entry.2.getD u' 0)).eval I := by
      intro v hv
      have hvR : v < (List.range rTypes.length).length := by simpa using hv
      have hEv := hEval2 v hvR I d
      simp only [List.length_nil, Nat.zero_add, List.getElem_range] at hEv
      rw [hEv]
      constructor
      · intro h s hs e hse
        rcases h s hs e hse with ⟨idx, hidx, hidxE⟩
        rcases List.mem_map.mp hidx with ⟨u', hu', rfl⟩
        rcases List.mem_filter.mp hu' with ⟨hu'R, hViab⟩
        have hu'Lt : u' < rTypes.length := List.mem_range.mp hu'R
        refine ⟨u', hu'Lt, hViab, fun entry hentry hbit => ?_⟩
        have hEv1 := hEval1 u' (by simpa using hu'Lt) I e
        simp only [List.length_nil, Nat.zero_add, List.getElem_range] at hEv1
        exact (hEv1.mp hidxE) (entry.2.getD u' 0)
          (List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨hentry, hbit⟩, rfl⟩)
      · intro h s hs e hse
        rcases h s hs e hse with ⟨u', hu'Lt, hViab, hEntries⟩
        refine ⟨st1.2.getD u' 0, List.mem_map.mpr
          ⟨u', List.mem_filter.mpr ⟨List.mem_range.mpr hu'Lt, hViab⟩, rfl⟩, ?_⟩
        have hEv1 := hEval1 u' (by simpa using hu'Lt) I e
        simp only [List.length_nil, Nat.zero_add, List.getElem_range] at hEv1
        refine hEv1.mpr fun idx hidx => ?_
        rcases List.mem_map.mp hidx with ⟨entry, hentry, rfl⟩
        rcases List.mem_filter.mp hentry with ⟨hInComp, hbit⟩
        exact hEntries entry hInComp hbit
    change d ∈ (dagUnfoldAt nodes4 (((List.range rTypes.length).map fun v =>
      if v == j then resOther.1.length else st2.2.getD v 0).getD u 0)).eval I ↔ _
    rw [list_getD_eq_getElem _ _ _ (by simpa using hu), List.getElem_map, List.getElem_range]
    by_cases huj : u = j
    · simp only [huj, beq_self_eq_true, ↓reduceIte]
      have hu4 : dagUnfoldAt nodes4 resOther.1.length = .neg (dagUnfoldAt resOther.1 resOther.2) :=
        dagUnfoldAt_concat_last hwf3 (.neg resOther.2)
          ((ConceptDAG.nodeWellFormed_neg _ _).mpr hidx3)
      rw [hu4, Concept.eval_neg, Set.mem_compl_iff, heval3 I d]
      constructor
      · intro hNot hAll
        apply hNot
        intro idx hidx
        rcases List.mem_map.mp hidx with ⟨v, hv, rfl⟩
        rcases List.mem_filter.mp hv with ⟨hvR, hvCond⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hvCond
        exact (hSemOther v (List.mem_range.mp hvR)).mpr
          (hAll v (List.mem_range.mp hvR) hvCond.1 hvCond.2)
      · intro hNot hAll
        apply hNot
        intro v hv hmv hvne
        have hMem : st2.2.getD v 0 ∈ otherIdxs := List.mem_map.mpr ⟨v, List.mem_filter.mpr
          ⟨List.mem_range.mpr hv, by simp [hmv, hvne]⟩, rfl⟩
        exact (hSemOther v hv).mp (hAll _ hMem)
    · have hbeq : (u == j) = false := beq_false_of_ne huj
      simp only [huj, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hu2 : u < st2.2.length := by rwa [hOtherLen]
      have hlt2 : st2.2.getD u 0 < st2.1.length := by
        rw [list_getD_eq_getElem _ _ _ hu2]; exact hMem2 _ (List.getElem_mem hu2)
      have hAppend : nodes4 = st2.1 ++ (ext3 ++ [DAGNode.neg resOther.2]) := by
        dsimp only [nodes4]; rw [h3, List.append_assoc]
      rw [hAppend, dagUnfoldAt_append hwf2 hlt2]
      exact hSemOther u hu

/-- Unconditional structural and size preservation for `alchMosElimOneStep` on arbitrary `raw`. -/
theorem alchMosElimOneStep_generic_spec (raw : RawALCH) (sub : List (List ConceptToken))
    (roles rTypes : List ℕ) (nMos : ℕ) (st : List (ℕ × List ℕ) × List (DAGNode ℕ ℕ))
    (hInv : GenericMosInv raw rTypes nMos st) (hTabLen : st.1.length ≤ nMos) :
    let st' := alchMosElimOneStep raw sub roles rTypes nMos st
    GenericMosInv raw rTypes nMos st' ∧
    (∃ ext, st'.2 = st.2 ++ ext ∧ ext.length ≤ alchStepNodeCap raw rTypes nMos) ∧
    st'.1.length ≤ st.1.length + 1 ∧
    (∀ e ∈ st.1, e ∈ st'.1) := by
  rcases hInv with ⟨hwf, hSig, hNodup, hEntries⟩
  let sepTable := st.1
  let nodes := st.2
  let badAtList := (List.range nMos).filter fun m =>
    !(isMosElim sepTable m) && isBadAtomic raw sub rTypes m
  by_cases hAt : (!badAtList.isEmpty) = true
  · have hmMem := list_headD_mem_of_not_isEmpty 0 hAt
    rcases List.mem_filter.mp hmMem with ⟨hmRange, hmCond⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmCond
    let m := badAtList.headD 0
    have hmLt : m < nMos := List.mem_range.mp hmRange
    have hmNotIn : m ∉ sepTable.map Prod.fst := by
      intro hIn
      rcases List.mem_map.mp hIn with ⟨e, he, hEq⟩
      have : isMosElim sepTable m = true :=
        List.any_eq_true.mpr ⟨e, he, by simp [hEq]⟩
      exact Bool.noConfusion (hmCond.1.symm.trans this)
    have hAWit : (!(raw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A).isEmpty) =
        true := by
      rcases List.any_eq_true.mp hmCond.2 with ⟨A, hAMem, hAW⟩
      have hne : (raw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.mpr ⟨hAMem, hAW⟩)
      cases hfl : raw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A
      · exact False.elim (hne hfl)
      · rfl
    let A := (raw.2.2.1.filter fun A => isBadAtomicWitness sub rTypes m A).headD 0
    have hAMem : A ∈ raw.2.2.1 :=
      (List.mem_filter.mp (list_headD_mem_of_not_isEmpty 0 hAWit)).1
    have hBuild := buildAtomicStep_spec (sub := sub) (rTypes := rTypes) hwf hSig hAMem
    rcases hBuild with ⟨⟨ext, hext, hlen⟩, hwf', hSig', hLenIdxs, hIdxsLt⟩
    have hStepEq : alchMosElimOneStep raw sub roles rTypes nMos st =
        ((m, (buildAtomicStep sub rTypes nodes A).1) :: sepTable,
          (buildAtomicStep sub rTypes nodes A).2) := by
      have hAt' : (!((List.range nMos).filter fun m =>
          !(isMosElim st.1 m) && isBadAtomic raw sub rTypes m).isEmpty) = true := hAt
      simp only [alchMosElimOneStep, hAt', ↓reduceIte, m, A, badAtList, sepTable, nodes]
    rw [hStepEq]
    refine ⟨⟨hwf', hSig', List.nodup_cons.mpr ⟨hmNotIn, hNodup⟩, fun e he => ?_⟩,
      ⟨ext, hext, by unfold alchStepNodeCap; omega⟩, by simp [sepTable],
      fun e he => List.mem_cons_of_mem _ he⟩
    rcases List.mem_cons.mp he with rfl | heOld
    · exact ⟨hmLt, hLenIdxs, hIdxsLt⟩
    · rcases hEntries e heOld with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun u hu => (h3 u hu).trans_le (by rw [hext, List.length_append]; omega)⟩
  · have hAtF : (!((List.range nMos).filter fun m =>
        !(isMosElim st.1 m) && isBadAtomic raw sub rTypes m).isEmpty) = false :=
      Bool.eq_false_iff.mpr hAt
    let badExList := (List.range nMos).filter fun m =>
      !(isMosElim sepTable m) && isBadEx raw sub roles rTypes nMos sepTable m
    by_cases hEx : (!badExList.isEmpty) = true
    · have hmMem := list_headD_mem_of_not_isEmpty 0 hEx
      rcases List.mem_filter.mp hmMem with ⟨hmRange, hmCond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmCond
      let m := badExList.headD 0
      have hmLt : m < nMos := List.mem_range.mp hmRange
      have hmNotIn : m ∉ sepTable.map Prod.fst := by
        intro hIn
        rcases List.mem_map.mp hIn with ⟨e, he, hEq⟩
        have : isMosElim sepTable m = true :=
          List.any_eq_true.mpr ⟨e, he, by simp [hEq]⟩
        exact Bool.noConfusion (hmCond.1.symm.trans this)
      let j := ((List.range rTypes.length).filter fun j =>
        (List.range sub.length).any fun cIdx =>
          isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx).headD 0
      let cIdx := ((List.range sub.length).filter fun cIdx =>
        isBadExWitness raw sub roles rTypes nMos sepTable m j cIdx).headD 0
      have hBuild := buildExStep_spec.{0} (raw := raw) (sub := sub) (roles := roles)
        (rTypes := rTypes) (sepTable := sepTable) (m := m) (j := j) (cIdx := cIdx)
        hwf hSig (fun e he u hu => (hEntries e he).2.2 u hu)
      rcases hBuild with ⟨⟨ext, hext, hlen⟩, hwf', hSig', hLenIdxs, hIdxsLt, _⟩
      have hStepEq : alchMosElimOneStep raw sub roles rTypes nMos st =
          ((m, (buildExStep raw sub roles rTypes sepTable nodes m j cIdx).1) :: sepTable,
            (buildExStep raw sub roles rTypes sepTable nodes m j cIdx).2) := by
        have hEx' : (!((List.range nMos).filter fun m =>
            !(isMosElim st.1 m) && isBadEx raw sub roles rTypes nMos st.1 m).isEmpty) = true := hEx
        simp only [alchMosElimOneStep, hAtF, Bool.false_eq_true, ↓reduceIte, hEx',
          m, j, cIdx, badExList, sepTable, nodes]
      rw [hStepEq]
      have hCap : ext.length ≤ alchStepNodeCap raw rTypes nMos := by
        unfold alchStepNodeCap
        have h1 : rTypes.length * (sepTable.length + 1) ≤ rTypes.length * (nMos + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hTabLen 1)
        omega
      refine ⟨⟨hwf', hSig', List.nodup_cons.mpr ⟨hmNotIn, hNodup⟩, fun e he => ?_⟩,
        ⟨ext, hext, hCap⟩, by simp [sepTable], fun e he => List.mem_cons_of_mem _ he⟩
      rcases List.mem_cons.mp he with rfl | heOld
      · exact ⟨hmLt, hLenIdxs, hIdxsLt⟩
      · rcases hEntries e heOld with ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun u hu => (h3 u hu).trans_le (by rw [hext, List.length_append]; omega)⟩
    · have hStepEq : alchMosElimOneStep raw sub roles rTypes nMos st = st := by
        have hExF : (!((List.range nMos).filter fun m =>
            !(isMosElim st.1 m) && isBadEx raw sub roles rTypes nMos st.1 m).isEmpty) = false :=
          Bool.eq_false_iff.mpr hEx
        simp only [alchMosElimOneStep, hAtF, hExF, Bool.false_eq_true, ↓reduceIte]
      rw [hStepEq]
      exact ⟨⟨hwf, hSig, hNodup, hEntries⟩, ⟨[], by simp, Nat.zero_le _⟩, Nat.le_succ _,
        fun _ h => h⟩

/-- Iterated generic structural and size bounds for `alchMosElimOneStep`. -/
theorem alchMosElimOneStep_iter_generic (raw : RawALCH) (sub : List (List ConceptToken))
    (roles rTypes : List ℕ) (nMos : ℕ) :
    ∀ k ≤ nMos,
      let st := (alchMosElimOneStep raw sub roles rTypes nMos)^[k] ([], [])
      GenericMosInv raw rTypes nMos st ∧
      st.1.length ≤ k ∧
      st.2.length ≤ k * alchStepNodeCap raw rTypes nMos := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq]
    exact ⟨⟨dagNodesWF_nil, dagNodesSig_nil _, by simp, by simp⟩, by simp, by simp⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hInv, hTabLen, hNdLen⟩
    rw [Function.iterate_succ_apply']
    have hStep := alchMosElimOneStep_generic_spec raw sub roles rTypes nMos _ hInv (by omega)
    rcases hStep with ⟨hInv', ⟨ext, hext, hCap⟩, hTabLen', _⟩
    refine ⟨hInv', by omega, ?_⟩
    rw [hext, List.length_append]
    have : (k + 1) * alchStepNodeCap raw rTypes nMos =
        k * alchStepNodeCap raw rTypes nMos + alchStepNodeCap raw rTypes nMos := by ring
    omega

/-! ### Semantic Correctness of Executable ALCH Mosaic Elimination -/

end Papers.arxiv_2507_15689
