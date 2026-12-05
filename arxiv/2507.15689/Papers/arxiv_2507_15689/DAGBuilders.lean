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

public import Papers.arxiv_2507_15689.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime

/-!
# Append-Only DAG Builders and Polynomial-Time Certificates

This module defines append-only builders for `ConceptDAG ℕ ℕ` (`dagPush`, `dagBigAnd`,
`dagBigOr`, `dagForallRole`), proves their well-formedness, signature preservation, size bounds,
and semantic unfolding equivalences, and certifies them in `ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2507_15689.DAGNodesWF`: topological well-formedness of a node list.
* `Papers.arxiv_2507_15689.DAGNodesSig`: signature discipline of a node list.
* `Papers.arxiv_2507_15689.dagUnfoldAt`: unfolding of a node index in a node list.
* `Papers.arxiv_2507_15689.dagBigAnd`, `Papers.arxiv_2507_15689.dagBigOr`,
  `Papers.arxiv_2507_15689.dagForallRole`: append-only DAG combinators.

## Main results

* `Papers.arxiv_2507_15689.dagBigAnd_spec`, `Papers.arxiv_2507_15689.dagBigOr_spec`,
  `Papers.arxiv_2507_15689.dagForallRole_spec`: semantic, signature, and size specifications.
* `Papers.arxiv_2507_15689.computableInPolyTime_dagBigAnd`,
  `Papers.arxiv_2507_15689.computableInPolyTime_dagBigOr`,
  `Papers.arxiv_2507_15689.computableInPolyTime_dagForallRole`: polynomial-time certificates.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

universe u

/-! ### DAG Well-Formedness, Signature Invariants, and Builders -/

/-- Well-formedness of a node list (topological order). -/
def DAGNodesWF (nodes : List (DAGNode ℕ ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i < nodes.length), ConceptDAG.nodeWellFormed i nodes[i]

/-- All nodes in `nodes` respect signature `sig`. -/
def DAGNodesSig (sig : Signature ℕ ℕ) (nodes : List (DAGNode ℕ ℕ)) : Prop :=
  ∀ nd ∈ nodes, ConceptDAG.nodeInSignature sig nd

theorem dagNodesWF_nil : DAGNodesWF [] := fun _ hi => False.elim (Nat.not_lt_zero _ hi)

theorem dagNodesSig_nil (sig : Signature ℕ ℕ) : DAGNodesSig sig [] := fun _ h => by simp at h

/-- Unfold node index `i` in `nodes`. -/
def dagUnfoldAt (nodes : List (DAGNode ℕ ℕ)) (i : ℕ) : Concept ℕ ℕ :=
  ConceptDAG.unfoldAux nodes (i + 1) i

theorem dagUnfoldAt_append {nodes extra : List (DAGNode ℕ ℕ)} (hwf : DAGNodesWF nodes)
    {i : ℕ} (hi : i < nodes.length) :
    dagUnfoldAt (nodes ++ extra) i = dagUnfoldAt nodes i :=
  ConceptDAG.unfoldAux_append hwf hi (Nat.lt_succ_self i)

theorem dagUnfoldAt_concat_last {nodes : List (DAGNode ℕ ℕ)} (hwf : DAGNodesWF nodes)
    (nd : DAGNode ℕ ℕ) (hnd : ConceptDAG.nodeWellFormed nodes.length nd) :
    dagUnfoldAt (nodes ++ [nd]) nodes.length =
      match nd with
      | .top => .top
      | .atom A => .atom A
      | .neg i => .neg (dagUnfoldAt nodes i)
      | .and i j => .and (dagUnfoldAt nodes i) (dagUnfoldAt nodes j)
      | .existsRole r i => .existsRole r (dagUnfoldAt nodes i) := by
  cases nd <;> exact ConceptDAG.unfoldAux_concat_last hwf _ hnd

theorem conceptDAG_wellFormed_of_dagNodesWF {nodes : List (DAGNode ℕ ℕ)} {root : ℕ}
    (hwf : DAGNodesWF nodes) (hroot : root < nodes.length) :
    (⟨nodes, root⟩ : ConceptDAG ℕ ℕ).WellFormed :=
  ConceptDAG.wellFormed_iff.mpr ⟨hroot, hwf⟩

theorem conceptDAG_inSignature_of_dagNodesSig {sig : Signature ℕ ℕ} {nodes : List (DAGNode ℕ ℕ)}
    {root : ℕ} (hSig : DAGNodesSig sig nodes) :
    (⟨nodes, root⟩ : ConceptDAG ℕ ℕ).InSignature sig :=
  ConceptDAG.inSignature_iff.mpr hSig

theorem conceptDAG_unfold_eq_dagUnfoldAt (nodes : List (DAGNode ℕ ℕ)) (root : ℕ) :
    (⟨nodes, root⟩ : ConceptDAG ℕ ℕ).unfold = dagUnfoldAt nodes root := by
  rw [ConceptDAG.unfold_eq]; rfl

theorem dagNodesWF_append_one {nodes : List (DAGNode ℕ ℕ)} {nd : DAGNode ℕ ℕ}
    (hwf : DAGNodesWF nodes) (hnd : ConceptDAG.nodeWellFormed nodes.length nd) :
    DAGNodesWF (nodes ++ [nd]) := by
  intro i hi
  by_cases hlt : i < nodes.length
  · rw [List.getElem_append_left hlt]
    exact hwf i hlt
  · have hEq : i = nodes.length := by simp at hi; omega
    subst hEq
    simpa [List.getElem_append_right le_rfl] using hnd

theorem dagNodesSig_append_one {sig : Signature ℕ ℕ} {nodes : List (DAGNode ℕ ℕ)}
    {nd : DAGNode ℕ ℕ} (hSig : DAGNodesSig sig nodes) (hnd : ConceptDAG.nodeInSignature sig nd) :
    DAGNodesSig sig (nodes ++ [nd]) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hSig x h
  · rw [List.mem_singleton.mp h]; exact hnd

/-- Append a single node to `nodes` and return the extended list paired with its new index. -/
def dagPush (nodes : List (DAGNode ℕ ℕ)) (nd : DAGNode ℕ ℕ) :
    List (DAGNode ℕ ℕ) × ℕ :=
  (nodes ++ [nd], nodes.length)

/-- Append a conjunction of existing DAG node indices `idxs` to `nodes`. -/
def dagBigAnd (nodes : List (DAGNode ℕ ℕ)) (idxs : List ℕ) :
    List (DAGNode ℕ ℕ) × ℕ :=
  if idxs.isEmpty then (nodes ++ [.top], nodes.length)
  else
    let first := idxs.headD 0
    idxs.tail.foldl (fun st j => (st.1 ++ [.and st.2 j], st.1.length)) (nodes, first)

/-- Append a disjunction of existing DAG node indices `idxs` to `nodes`. -/
def dagBigOr (nodes : List (DAGNode ℕ ℕ)) (idxs : List ℕ) :
    List (DAGNode ℕ ℕ) × ℕ :=
  if idxs.isEmpty then
    let t := nodes.length
    (nodes ++ [.top, .neg t], t + 1)
  else
    let first := idxs.headD 0
    idxs.tail.foldl (fun st j =>
      let n := st.1.length
      (st.1 ++ [.neg st.2, .neg j, .and n (n + 1), .neg (n + 2)], n + 3)) (nodes, first)

/-- Append `∀r. (node i)` to `nodes` (as `¬∃r.¬i`, 3 nodes). -/
def dagForallRole (nodes : List (DAGNode ℕ ℕ)) (r i : ℕ) :
    List (DAGNode ℕ ℕ) × ℕ :=
  let n := nodes.length
  (nodes ++ [.neg i, .existsRole r n, .neg (n + 1)], n + 2)

/-- Specification of `dagBigAnd`: extends `nodes`, preserves well-formedness & signature,
adds at most `idxs.length + 1` nodes, and unfolds to the conjunction of `idxs`. -/
theorem dagBigAnd_spec {sig : Signature ℕ ℕ} {nodes : List (DAGNode ℕ ℕ)} {idxs : List ℕ}
    (hwf : DAGNodesWF nodes) (hSig : DAGNodesSig sig nodes)
    (hIdxs : ∀ j ∈ idxs, j < nodes.length) :
    let res := dagBigAnd nodes idxs
    (∃ ext, res.1 = nodes ++ ext ∧ ext.length ≤ idxs.length + 1) ∧
      DAGNodesWF res.1 ∧ DAGNodesSig sig res.1 ∧ res.2 < res.1.length ∧
      ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt res.1 res.2).eval I ↔
          ∀ j ∈ idxs, d ∈ (dagUnfoldAt nodes j).eval I := by
  cases idxs with
  | nil =>
    simp only [dagBigAnd, List.isEmpty_nil, ↓reduceIte]
    refine ⟨⟨[.top], rfl, by simp⟩,
      dagNodesWF_append_one hwf (ConceptDAG.nodeWellFormed_top _),
      dagNodesSig_append_one hSig (ConceptDAG.nodeInSignature_top _), by simp, fun I d => ?_⟩
    have hu : dagUnfoldAt (nodes ++ [.top]) nodes.length = .top :=
      ConceptDAG.unfoldAux_concat_last hwf .top (ConceptDAG.nodeWellFormed_top _)
    simp [hu]
  | cons a as =>
    simp only [dagBigAnd, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons]
    have hfold : ∀ (ls : List ℕ) (nd0 : List (DAGNode ℕ ℕ)) (acc : ℕ),
        DAGNodesWF nd0 → DAGNodesSig sig nd0 → acc < nd0.length →
        (∀ j ∈ ls, j < nd0.length) →
        let res := ls.foldl (fun st j => (st.1 ++ [.and st.2 j], st.1.length)) (nd0, acc)
        (∃ ext, res.1 = nd0 ++ ext ∧ ext.length ≤ ls.length) ∧
          DAGNodesWF res.1 ∧ DAGNodesSig sig res.1 ∧ res.2 < res.1.length ∧
          ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
            d ∈ (dagUnfoldAt res.1 res.2).eval I ↔
              d ∈ (dagUnfoldAt nd0 acc).eval I ∧
                ∀ j ∈ ls, d ∈ (dagUnfoldAt nd0 j).eval I := by
      intro ls
      induction ls with
      | nil =>
        intro nd0 acc hwf0 hSig0 hacc _
        exact ⟨⟨[], by simp, by simp⟩, hwf0, hSig0, hacc, fun I d => by simp⟩
      | cons b bs ih =>
        intro nd0 acc hwf0 hSig0 hacc hls
        have hb : b < nd0.length := hls b (by simp)
        let nd1 := nd0 ++ [.and acc b]
        have handWF : ConceptDAG.nodeWellFormed nd0.length (DAGNode.and acc b : DAGNode ℕ ℕ) :=
          (ConceptDAG.nodeWellFormed_and_iff _ _ _).mpr ⟨hacc, hb⟩
        have hwf1 : DAGNodesWF nd1 := dagNodesWF_append_one hwf0 handWF
        have hSig1 : DAGNodesSig sig nd1 :=
          dagNodesSig_append_one hSig0 (ConceptDAG.nodeInSignature_and _ _ _)
        have hacc1 : nd0.length < nd1.length := by simp [nd1]
        have hbs : ∀ j ∈ bs, j < nd1.length := fun j hj =>
          (hls j (by simp [hj])).trans (by simp [nd1])
        obtain ⟨⟨ext1, hext1, hlen1⟩, hwf2, hSig2, hidx2, heval2⟩ := ih nd1 nd0.length hwf1 hSig1
          hacc1 hbs
        simp only [List.foldl_cons]
        refine ⟨⟨.and acc b :: ext1, ?_, by simp; omega⟩, hwf2, hSig2, hidx2, fun I d => ?_⟩
        · simpa [nd1, List.append_assoc] using hext1
        · rw [heval2 I d]
          have hstep : dagUnfoldAt nd1 nd0.length =
              .and (dagUnfoldAt nd0 acc) (dagUnfoldAt nd0 b) :=
            ConceptDAG.unfoldAux_concat_last hwf0 (.and acc b) handWF
          rw [hstep, Concept.eval_and, Set.mem_inter_iff]
          have hbs_eq : ∀ j ∈ bs, dagUnfoldAt nd1 j = dagUnfoldAt nd0 j := fun j hj =>
            dagUnfoldAt_append hwf0 (hls j (by simp [hj]))
          constructor
          · rintro ⟨⟨ha, hb'⟩, hrest⟩
            refine ⟨ha, fun j hj => ?_⟩
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hb'
            · rw [← hbs_eq j hj]; exact hrest j hj
          · rintro ⟨ha, hall⟩
            refine ⟨⟨ha, hall b (by simp)⟩, fun j hj => ?_⟩
            rw [hbs_eq j hj]; exact hall j (by simp [hj])
    obtain ⟨⟨ext, hext, hlen⟩, hwf', hSig', hidx', heval'⟩ := hfold as nodes a hwf hSig
      (hIdxs a (by simp)) (fun j hj => hIdxs j (by simp [hj]))
    refine ⟨⟨ext, hext, by simp; omega⟩, hwf', hSig', hidx', fun I d => ?_⟩
    rw [heval' I d]
    simp

/-- Specification of `dagBigOr`: extends `nodes`, preserves well-formedness & signature,
adds at most `4 * idxs.length + 2` nodes, and unfolds to the disjunction of `idxs`. -/
theorem dagBigOr_spec {sig : Signature ℕ ℕ} {nodes : List (DAGNode ℕ ℕ)} {idxs : List ℕ}
    (hwf : DAGNodesWF nodes) (hSig : DAGNodesSig sig nodes)
    (hIdxs : ∀ j ∈ idxs, j < nodes.length) :
    let res := dagBigOr nodes idxs
    (∃ ext, res.1 = nodes ++ ext ∧ ext.length ≤ 4 * idxs.length + 2) ∧
      DAGNodesWF res.1 ∧ DAGNodesSig sig res.1 ∧ res.2 < res.1.length ∧
      ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt res.1 res.2).eval I ↔
          ∃ j ∈ idxs, d ∈ (dagUnfoldAt nodes j).eval I := by
  cases idxs with
  | nil =>
    simp only [dagBigOr, List.isEmpty_nil, ↓reduceIte]
    have hwf1 : DAGNodesWF (nodes ++ [.top]) :=
      dagNodesWF_append_one hwf (ConceptDAG.nodeWellFormed_top _)
    have hnegWF : ConceptDAG.nodeWellFormed (nodes ++ [DAGNode.top]).length
        (DAGNode.neg nodes.length : DAGNode ℕ ℕ) := by
      rw [ConceptDAG.nodeWellFormed_neg]; simp
    have hwf2 : DAGNodesWF (nodes ++ [.top, .neg nodes.length]) := by
      have h : nodes ++ [.top, .neg nodes.length] = (nodes ++ [.top]) ++ [.neg nodes.length] := by
        simp
      rw [h]
      exact dagNodesWF_append_one hwf1 hnegWF
    have hSig2 : DAGNodesSig sig (nodes ++ [.top, .neg nodes.length]) := by
      have h : nodes ++ [.top, .neg nodes.length] = (nodes ++ [.top]) ++ [.neg nodes.length] := by
        simp
      rw [h]
      exact dagNodesSig_append_one
        (dagNodesSig_append_one hSig (ConceptDAG.nodeInSignature_top _))
        (ConceptDAG.nodeInSignature_neg _ _)
    refine ⟨⟨[.top, .neg nodes.length], rfl, by simp⟩, hwf2, hSig2, by simp, fun I d => ?_⟩
    have h1 : nodes ++ [.top, .neg nodes.length] = (nodes ++ [.top]) ++ [.neg nodes.length] := by
      simp
    have hu1 : dagUnfoldAt (nodes ++ [.top]) nodes.length = .top :=
      ConceptDAG.unfoldAux_concat_last hwf .top (ConceptDAG.nodeWellFormed_top _)
    have hu2 : dagUnfoldAt ((nodes ++ [.top]) ++ [.neg nodes.length])
        (nodes ++ [(DAGNode.top : DAGNode ℕ ℕ)]).length =
        .neg (dagUnfoldAt (nodes ++ [.top]) nodes.length) :=
      ConceptDAG.unfoldAux_concat_last hwf1 (.neg nodes.length) hnegWF
    simp only [List.length_append, List.length_singleton] at hu2
    rw [h1, hu2, hu1]
    simp
  | cons a as =>
    simp only [dagBigOr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons]
    have hfold : ∀ (ls : List ℕ) (nd0 : List (DAGNode ℕ ℕ)) (acc : ℕ),
        DAGNodesWF nd0 → DAGNodesSig sig nd0 → acc < nd0.length →
        (∀ j ∈ ls, j < nd0.length) →
        let res := ls.foldl (fun st j =>
          let n := st.1.length
          (st.1 ++ [.neg st.2, .neg j, .and n (n + 1), .neg (n + 2)], n + 3)) (nd0, acc)
        (∃ ext, res.1 = nd0 ++ ext ∧ ext.length ≤ 4 * ls.length) ∧
          DAGNodesWF res.1 ∧ DAGNodesSig sig res.1 ∧ res.2 < res.1.length ∧
          ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
            d ∈ (dagUnfoldAt res.1 res.2).eval I ↔
              d ∈ (dagUnfoldAt nd0 acc).eval I ∨
                ∃ j ∈ ls, d ∈ (dagUnfoldAt nd0 j).eval I := by
      intro ls
      induction ls with
      | nil =>
        intro nd0 acc hwf0 hSig0 hacc _
        exact ⟨⟨[], by simp, by simp⟩, hwf0, hSig0, hacc, fun I d => by simp⟩
      | cons b bs ih =>
        intro nd0 acc hwf0 hSig0 hacc hls
        have hb : b < nd0.length := hls b (by simp)
        let n := nd0.length
        let nd1 := nd0 ++ [.neg acc]
        let nd2 := nd1 ++ [.neg b]
        let nd3 := nd2 ++ [.and n (n + 1)]
        let nd4 := nd3 ++ [.neg (n + 2)]
        have hnd4_eq : nd4 = nd0 ++ [.neg acc, .neg b, .and n (n + 1), .neg (n + 2)] := by
          simp [nd4, nd3, nd2, nd1]
        have hwf1 : DAGNodesWF nd1 :=
          dagNodesWF_append_one hwf0 ((ConceptDAG.nodeWellFormed_neg _ _).mpr hacc)
        have hwf2 : DAGNodesWF nd2 := dagNodesWF_append_one hwf1
          ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by simp [nd1]; omega))
        have hwf3 : DAGNodesWF nd3 := dagNodesWF_append_one hwf2
          ((ConceptDAG.nodeWellFormed_and_iff _ _ _).mpr (by simp [nd2, nd1, n]))
        have hwf4 : DAGNodesWF nd4 := dagNodesWF_append_one hwf3
          ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by simp [nd3, nd2, nd1, n]))
        have hSig4 : DAGNodesSig sig nd4 :=
          dagNodesSig_append_one
            (dagNodesSig_append_one
              (dagNodesSig_append_one
                (dagNodesSig_append_one hSig0 (ConceptDAG.nodeInSignature_neg _ _))
                (ConceptDAG.nodeInSignature_neg _ _))
              (ConceptDAG.nodeInSignature_and _ _ _))
            (ConceptDAG.nodeInSignature_neg _ _)
        have hacc4 : n + 3 < nd4.length := by simp [nd4, nd3, nd2, nd1, n]
        have hbs : ∀ j ∈ bs, j < nd4.length := fun j hj =>
          (hls j (by simp [hj])).trans (by simp [nd4, nd3, nd2, nd1])
        obtain ⟨⟨ext1, hext1, hlen1⟩, hwfF, hSigF, hidxF, hevalF⟩ := ih nd4 (n + 3) hwf4 hSig4
          hacc4 hbs
        simp only [List.foldl_cons]
        rw [← hnd4_eq]
        refine ⟨⟨[.neg acc, .neg b, .and n (n + 1), .neg (n + 2)] ++ ext1, ?_, by simp; omega⟩,
          hwfF, hSigF, hidxF, fun I d => ?_⟩
        · rw [hext1, hnd4_eq, List.append_assoc]
        · rw [hevalF I d]
          have hu1 : dagUnfoldAt nd1 n = .neg (dagUnfoldAt nd0 acc) :=
            ConceptDAG.unfoldAux_concat_last hwf0 (.neg acc)
              ((ConceptDAG.nodeWellFormed_neg _ _).mpr hacc)
          have hu2 : dagUnfoldAt nd2 (n + 1) = .neg (dagUnfoldAt nd1 b) := by
            have hlen1' : nd1.length = n + 1 := by simp [nd1, n]
            simpa [dagUnfoldAt, hlen1'] using ConceptDAG.unfoldAux_concat_last hwf1 (.neg b)
              ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by rw [hlen1']; omega))
          have hu2' : dagUnfoldAt nd1 b = dagUnfoldAt nd0 b := dagUnfoldAt_append hwf0 hb
          have hu3 : dagUnfoldAt nd3 (n + 2) =
              .and (dagUnfoldAt nd2 n) (dagUnfoldAt nd2 (n + 1)) := by
            have hlen2' : nd2.length = n + 2 := by simp [nd2, nd1, n]
            simpa [dagUnfoldAt, hlen2'] using
              ConceptDAG.unfoldAux_concat_last hwf2 (.and n (n + 1))
                ((ConceptDAG.nodeWellFormed_and_iff _ _ _).mpr
                  (by rw [hlen2']; exact ⟨by omega, by omega⟩))
          have hu4 : dagUnfoldAt nd4 (n + 3) = .neg (dagUnfoldAt nd3 (n + 2)) := by
            have hlen3' : nd3.length = n + 3 := by simp [nd3, nd2, nd1, n]
            simpa [dagUnfoldAt, hlen3'] using ConceptDAG.unfoldAux_concat_last hwf3 (.neg (n + 2))
              ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by rw [hlen3']; omega))
          have hnd2_n : dagUnfoldAt nd2 n = dagUnfoldAt nd1 n :=
            dagUnfoldAt_append hwf1 (by simp [nd1, n])
          rw [hu4, hu3, hnd2_n, hu1, hu2, hu2']
          have hbs_eq : ∀ j ∈ bs, dagUnfoldAt nd4 j = dagUnfoldAt nd0 j := fun j hj => by
            rw [hnd4_eq]; exact dagUnfoldAt_append hwf0 (hls j (by simp [hj]))
          simp only [Concept.eval_neg, Concept.eval_and, Set.mem_compl_iff, Set.mem_inter_iff]
          constructor
          · rintro (h | ⟨j, hj, hdj⟩)
            · by_cases ha : d ∈ (dagUnfoldAt nd0 acc).eval I
              · exact Or.inl ha
              · right; refine ⟨b, by simp, ?_⟩
                by_contra hnb
                exact h ⟨ha, hnb⟩
            · right; exact ⟨j, by simp [hj], (hbs_eq j hj) ▸ hdj⟩
          · rintro (ha | ⟨j, hj, hdj⟩)
            · left; exact fun ⟨hna, _⟩ => hna ha
            · rcases List.mem_cons.mp hj with rfl | hj
              · left; exact fun ⟨_, hnb⟩ => hnb hdj
              · right; exact ⟨j, hj, (hbs_eq j hj).symm ▸ hdj⟩
    obtain ⟨⟨ext, hext, hlen⟩, hwf', hSig', hidx', heval'⟩ := hfold as nodes a hwf hSig
      (hIdxs a (by simp)) (fun j hj => hIdxs j (by simp [hj]))
    refine ⟨⟨ext, hext, by simp; omega⟩, hwf', hSig', hidx', fun I d => ?_⟩
    rw [heval' I d]
    simp

/-- Specification of `dagForallRole`: extends `nodes` by 3 nodes, preserves well-formedness &
signature (for `r ∈ sig.roles`), and evaluates identically to `∀r. (dagUnfoldAt nodes i)`. -/
theorem dagForallRole_spec {sig : Signature ℕ ℕ} {nodes : List (DAGNode ℕ ℕ)} {r i : ℕ}
    (hwf : DAGNodesWF nodes) (hSig : DAGNodesSig sig nodes) (hr : r ∈ sig.roles)
    (hi : i < nodes.length) :
    let res := dagForallRole nodes r i
    (∃ ext, res.1 = nodes ++ ext ∧ ext.length = 3) ∧
      DAGNodesWF res.1 ∧ DAGNodesSig sig res.1 ∧ res.2 < res.1.length ∧
      ∀ (I : Interpretation.{u} ℕ ℕ) (d : I.Domain),
        d ∈ (dagUnfoldAt res.1 res.2).eval I ↔
          d ∈ (Concept.forallRole r (dagUnfoldAt nodes i)).eval I := by
  let n := nodes.length
  let nd1 := nodes ++ [.neg i]
  let nd2 := nd1 ++ [.existsRole r n]
  let nd3 := nd2 ++ [.neg (n + 1)]
  have hnd3_eq : nd3 = nodes ++ [.neg i, .existsRole r n, .neg (n + 1)] := by
    simp [nd3, nd2, nd1]
  have hwf1 : DAGNodesWF nd1 :=
    dagNodesWF_append_one hwf ((ConceptDAG.nodeWellFormed_neg _ _).mpr hi)
  have hwf2 : DAGNodesWF nd2 := dagNodesWF_append_one hwf1
    ((ConceptDAG.nodeWellFormed_existsRole _ _ _).mpr (by simp [nd1, n]))
  have hwf3 : DAGNodesWF nd3 := dagNodesWF_append_one hwf2
    ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by simp [nd2, nd1, n]))
  have hSig3 : DAGNodesSig sig nd3 :=
    dagNodesSig_append_one
      (dagNodesSig_append_one
        (dagNodesSig_append_one hSig (ConceptDAG.nodeInSignature_neg _ _))
        ((ConceptDAG.nodeInSignature_existsRole _ _ _).mpr hr))
      (ConceptDAG.nodeInSignature_neg _ _)
  have hu1 : dagUnfoldAt nd1 n = .neg (dagUnfoldAt nodes i) :=
    ConceptDAG.unfoldAux_concat_last hwf (.neg i) ((ConceptDAG.nodeWellFormed_neg _ _).mpr hi)
  have hu2 : dagUnfoldAt nd2 (n + 1) = .existsRole r (dagUnfoldAt nd1 n) := by
    have hlen1 : nd1.length = n + 1 := by simp [nd1, n]
    simpa [dagUnfoldAt, hlen1] using ConceptDAG.unfoldAux_concat_last hwf1 (.existsRole r n)
      ((ConceptDAG.nodeWellFormed_existsRole _ _ _).mpr (by rw [hlen1]; exact Nat.lt_succ_self n))
  have hu3 : dagUnfoldAt nd3 (n + 2) = .neg (dagUnfoldAt nd2 (n + 1)) := by
    have hlen2 : nd2.length = n + 2 := by simp [nd2, nd1, n]
    simpa [dagUnfoldAt, hlen2] using ConceptDAG.unfoldAux_concat_last hwf2 (.neg (n + 1))
      ((ConceptDAG.nodeWellFormed_neg _ _).mpr (by rw [hlen2]; exact Nat.lt_succ_self (n + 1)))
  dsimp only [dagForallRole]
  refine ⟨⟨[.neg i, .existsRole r n, .neg (n + 1)], rfl, rfl⟩, ?_, ?_, by simp, fun I d => ?_⟩
  · rw [← hnd3_eq]; exact hwf3
  · rw [← hnd3_eq]; exact hSig3
  · change d ∈ (dagUnfoldAt (nodes ++ [.neg i, .existsRole r n, .neg (n + 1)]) (n + 2)).eval I ↔ _
    rw [← hnd3_eq, hu3, hu2, hu1, Concept.eval_neg, Set.mem_compl_iff, Concept.mem_eval_existsRole,
      Concept.mem_eval_forallRole]
    simp only [Concept.eval_neg, Set.mem_compl_iff, not_exists, not_and, not_not]

/-! ### Polynomial-Time Certificates for DAGNode Constructors and Builders -/

/-- Change the output encoding of a `ComputableInPolyTime` certificate when encoded bitstrings
agree pointwise. -/
theorem computableInPolyTime_of_enc_eq {α β γ : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime f encIn encB) (heq : ∀ a, encC (g a) = encB (f a)) :
    ComputableInPolyTime g encIn encC := by
  obtain ⟨T, S, hT, hS, hO⟩ := hf.exists_computableInO
  exact (hO.of_enc_eq heq).computableInPolyTime hT hS

theorem computableInPolyTime_dagNode_atom :
    ComputableInPolyTime (DAGNode.atom (NC := ℕ) (NR := ℕ)) encNat encDAGNode := by
  have hf : ComputableInPolyTime (fun A : ℕ => (1, A, 0)) encNat encToken :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encPair encNat encNat)
      (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 0))
  exact computableInPolyTime_of_enc_eq hf (fun A => encDAGNode_atom A)

theorem computableInPolyTime_dagNode_neg :
    ComputableInPolyTime (DAGNode.neg (NC := ℕ) (NR := ℕ)) encNat encDAGNode := by
  have hf : ComputableInPolyTime (fun i : ℕ => (2, i, 0)) encNat encToken :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encPair encNat encNat)
      (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 0))
  exact computableInPolyTime_of_enc_eq hf (fun i => encDAGNode_neg i)

theorem computableInPolyTime_dagNode_and :
    ComputableInPolyTime (fun p : ℕ × ℕ => DAGNode.and (NC := ℕ) (NR := ℕ) p.1 p.2)
      (encPair encNat encNat) encDAGNode := by
  have hf : ComputableInPolyTime (fun p : ℕ × ℕ => (3, p.1, p.2))
      (encPair encNat encNat) encToken :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encPair encNat encNat)
      (ComputableInPolyTime.const 3) ComputableInPolyTime.id'
  exact computableInPolyTime_of_enc_eq hf (fun p => encDAGNode_and p.1 p.2)

theorem computableInPolyTime_dagNode_existsRole :
    ComputableInPolyTime (fun p : ℕ × ℕ => DAGNode.existsRole (NC := ℕ) (NR := ℕ) p.1 p.2)
      (encPair encNat encNat) encDAGNode := by
  have hf : ComputableInPolyTime (fun p : ℕ × ℕ => (4, p.1, p.2))
      (encPair encNat encNat) encToken :=
    ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encPair encNat encNat)
      (ComputableInPolyTime.const 4) ComputableInPolyTime.id'
  exact computableInPolyTime_of_enc_eq hf (fun p => encDAGNode_existsRole p.1 p.2)

theorem computableInPolyTime_dagBigAnd :
    ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => dagBigAnd p.1 p.2)
      (encPair (encList encDAGNode) (encList encNat))
      (encPair (encList encDAGNode) encNat) := by
  have hAnd := computableInPolyTime_dagNode_and
  have hLenToBin : ComputableInPolyTime (fun nds : List (DAGNode ℕ ℕ) => nds.length)
      (encList encDAGNode) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length (enc := encDAGNode))
  have hstep : ComputableInPolyTime
      (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ =>
        (q.1.1 ++ [.and q.1.2 q.2], q.1.1.length))
      (encPair (encPair (encList encDAGNode) encNat) encNat)
      (encPair (encList encDAGNode) encNat) := by
    have hnd : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => [DAGNode.and q.1.2 q.2])
        (encPair (encPair (encList encDAGNode) encNat) encNat) (encList encDAGNode) := by
      have hpair : ComputableInPolyTime
          (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => (q.1.2, q.2))
          (encPair (encPair (encList encDAGNode) encNat) encNat) (encPair encNat encNat) :=
        ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _)
      exact (ComputableInPolyTime.cons encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
          (hAnd.comp hpair) (ComputableInPolyTime.const []))
    have happ : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => q.1.1 ++ [.and q.1.2 q.2])
        (encPair (encPair (encList encDAGNode) encNat) encNat) (encList encDAGNode) :=
      (ComputableInPolyTime.listAppend encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encList encDAGNode)
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) hnd)
    have hnewLen : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => q.1.1.length)
        (encPair (encPair (encList encDAGNode) encNat) encNat) encNat :=
      hLenToBin.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encNat) happ hnewLen
  have hfold : ComputableInPolyTime
      (fun p : List (DAGNode ℕ ℕ) × List ℕ =>
        p.2.tail.foldl (fun st j => (st.1 ++ [.and st.2 j], st.1.length))
          (p.1, p.2.headD 0))
      (encPair (encList encDAGNode) (encList encNat))
      (encPair (encList encDAGNode) encNat) := by
    have htail : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => p.2.tail)
        (encPair (encList encDAGNode) (encList encNat)) (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp (ComputableInPolyTime.snd _ _)
    have hinit : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => (p.1, p.2.headD 0))
        (encPair (encList encDAGNode) (encList encNat))
        (encPair (encList encDAGNode) encNat) :=
      ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encNat)
        (ComputableInPolyTime.fst _ _)
        ((ComputableInPolyTime.headD (encA := encNat) 0).comp (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.foldl'
      (encA := encNat) (encB := encPair (encList encDAGNode) encNat) (encL := encList encNat)
      htail hinit hstep
      (B := fun p => 100 * ((encPair (encList encDAGNode) (encList encNat) p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 100 2 fun _ => le_rfl) (fun p i _ => ?_)
    have hinv : ∀ (ls : List ℕ) (nd0 : List (DAGNode ℕ ℕ)) (acc : ℕ),
        let res := ls.foldl (fun st j => (st.1 ++ [.and st.2 j], st.1.length)) (nd0, acc)
        res.1.length = nd0.length + ls.length ∧
        (encNat res.2).length ≤ max (encNat acc).length (nd0.length + ls.length) ∧
        (encList encDAGNode res.1).length ≤ (encList encDAGNode nd0).length +
          ls.length * (4 * (max (encNat acc).length (nd0.length + ls.length)) +
            2 * (encList encNat ls).length + 15) := by
      intro ls
      induction ls with
      | nil =>
        intro nd0 acc
        refine ⟨by simp, le_max_left _ _, by simp⟩
      | cons b bs ih =>
        intro nd0 acc
        simp only [List.foldl_cons]
        obtain ⟨hL, hAcc, hEnc⟩ := ih (nd0 ++ [.and acc b]) nd0.length
        have hlen1 : (nd0 ++ [DAGNode.and acc b]).length = nd0.length + 1 := by simp
        have hnat_nd0 : (encNat nd0.length).length ≤ nd0.length := length_encNat_le_self _
        have hnd_enc : (encList encDAGNode (nd0 ++ [DAGNode.and acc b])).length =
            (encList encDAGNode nd0).length + (2 * (encDAGNode (.and acc b)).length + 1) := by
          simp [encList_append, length_encList]
        have h3 : (encNat 3).length = 2 := by rw [length_encNat_eq_size]; decide
        have hnode_len : (encDAGNode (.and acc b)).length =
            2 * (encNat 3).length + 2 * (encNat acc).length + (encNat b).length + 2 := by
          rw [encDAGNode_and]
          simp only [length_encToken]
          omega
        have hb_le : (encNat b).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hbs_le : (encList encNat bs).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hmax : max (encNat nd0.length).length
              ((nd0 ++ [DAGNode.and acc b]).length + bs.length) ≤
            max (encNat acc).length (nd0.length + (b :: bs).length) := by
          rw [hlen1]; simp only [List.length_cons]; omega
        refine ⟨by rw [hL, hlen1]; simp only [List.length_cons]; omega, hAcc.trans hmax, ?_⟩
        have h1 := hEnc
        rw [hnd_enc, hnode_len, h3] at h1
        have hmul : bs.length * (4 * max (encNat nd0.length).length
              ((nd0 ++ [DAGNode.and acc b]).length + bs.length) +
              2 * (encList encNat bs).length + 15) ≤
            bs.length * (4 * max (encNat acc).length (nd0.length + (b :: bs).length) +
              2 * (encList encNat (b :: bs)).length + 15) :=
          Nat.mul_le_mul_left _ (by omega)
        have hacc_le : (encNat acc).length ≤
            max (encNat acc).length (nd0.length + (b :: bs).length) := le_max_left _ _
        simp only [List.length_cons] at hmul hacc_le ⊢
        nlinarith
    have h := hinv (p.2.tail.take i) p.1 (p.2.headD 0)
    rcases h with ⟨_, hAcc, hEnc⟩
    have hP_len : (encPair (encList encDAGNode) (encList encNat) p).length =
        2 * (encList encDAGNode p.1).length + 1 + (encList encNat p.2).length := by
      simp
    set L := (encPair (encList encDAGNode) (encList encNat) p).length
    have hnd0_len : p.1.length ≤ (encList encDAGNode p.1).length := by
      rw [length_encList]
      induction p.1 with
      | nil => simp
      | cons _ _ iha => simp; omega
    have hp2_len : p.2.length ≤ (encList encNat p.2).length := by
      rw [length_encList]
      induction p.2 with
      | nil => simp
      | cons _ _ iha => simp; omega
    have hhead_enc : (encNat (p.2.headD 0)).length ≤ (encList encNat p.2).length := by
      cases p.2 with
      | nil => simp
      | cons x xs => simp [length_encList]; omega
    have htail_enc : (encList encNat (p.2.tail.take i)).length ≤ (encList encNat p.2).length := by
      have h1 : (encList encNat (p.2.tail.take i)).length ≤ (encList encNat p.2.tail).length := by
        have hsp := congrArg (fun xs => (encList encNat xs).length)
          (List.take_append_drop i p.2.tail)
        rw [encList_append, List.length_append] at hsp; omega
      have h2 : (encList encNat p.2.tail).length ≤ (encList encNat p.2).length := by
        cases p.2 with
        | nil => simp
        | cons x xs => simp [length_encList]
      exact h1.trans h2
    have htake_len : (p.2.tail.take i).length ≤ p.2.length := by
      have h1 : (p.2.tail.take i).length ≤ p.2.tail.length := by simp [List.length_take]
      have h2 : p.2.tail.length ≤ p.2.length := by cases p.2 <;> simp
      exact h1.trans h2
    have hmax_le :
        max (encNat (p.2.headD 0)).length (p.1.length + (p.2.tail.take i).length) ≤ L := by
      omega
    simp only [length_encPair]
    nlinarith
  have hcond : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => p.2.isEmpty)
      (encPair (encList encDAGNode) (encList encNat)) encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp (ComputableInPolyTime.snd _ _)
  have hthen : ComputableInPolyTime
      (fun p : List (DAGNode ℕ ℕ) × List ℕ => (p.1 ++ [.top], p.1.length))
      (encPair (encList encDAGNode) (encList encNat))
      (encPair (encList encDAGNode) encNat) :=
    ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encNat)
      ((ComputableInPolyTime.listAppend encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encList encDAGNode)
          (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const [.top])))
      (hLenToBin.comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.ite hcond hthen hfold

theorem computableInPolyTime_dagBigOr :
    ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => dagBigOr p.1 p.2)
      (encPair (encList encDAGNode) (encList encNat))
      (encPair (encList encDAGNode) encNat) := by
  have hNeg := computableInPolyTime_dagNode_neg
  have hAnd := computableInPolyTime_dagNode_and
  have hLenBin : ComputableInPolyTime (fun nds : List (DAGNode ℕ ℕ) => nds.length)
      (encList encDAGNode) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length (enc := encDAGNode))
  have hAdd1 : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat :=
    ComputableInPolyTime.binary_add.comp
      (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  have hAdd2 : ComputableInPolyTime (fun n : ℕ => n + 2) encNat encNat :=
    ComputableInPolyTime.binary_add.comp
      (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 2))
  have hAdd3 : ComputableInPolyTime (fun n : ℕ => n + 3) encNat encNat :=
    ComputableInPolyTime.binary_add.comp
      (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 3))
  have hstep : ComputableInPolyTime
      (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ =>
        let n := q.1.1.length
        (q.1.1 ++ [.neg q.1.2, .neg q.2, .and n (n + 1), .neg (n + 2)], n + 3))
      (encPair (encPair (encList encDAGNode) encNat) encNat)
      (encPair (encList encDAGNode) encNat) := by
    have hn : ComputableInPolyTime (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => q.1.1.length)
        (encPair (encPair (encList encDAGNode) encNat) encNat) encNat :=
      hLenBin.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hq12 : ComputableInPolyTime (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encList encDAGNode) encNat) encNat) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hq2 : ComputableInPolyTime (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encList encDAGNode) encNat) encNat) encNat :=
      ComputableInPolyTime.snd _ _
    have h4 : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ => [DAGNode.neg (q.1.1.length + 2)])
        (encPair (encPair (encList encDAGNode) encNat) encNat) (encList encDAGNode) :=
      (ComputableInPolyTime.cons encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
          (hNeg.comp (hAdd2.comp hn)) (ComputableInPolyTime.const []))
    have h3 : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ =>
          [DAGNode.and q.1.1.length (q.1.1.length + 1), .neg (q.1.1.length + 2)])
        (encPair (encPair (encList encDAGNode) encNat) encNat) (encList encDAGNode) :=
      (ComputableInPolyTime.cons encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
          (hAnd.comp (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
            hn (hAdd1.comp hn)))
          h4)
    have h2 : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ =>
          [DAGNode.neg q.2, .and q.1.1.length (q.1.1.length + 1), .neg (q.1.1.length + 2)])
        (encPair (encPair (encList encDAGNode) encNat) encNat) (encList encDAGNode) :=
      (ComputableInPolyTime.cons encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
          (hNeg.comp hq2) h3)
    have h1 : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ =>
          [DAGNode.neg q.1.2, .neg q.2, .and q.1.1.length (q.1.1.length + 1),
            .neg (q.1.1.length + 2)])
        (encPair (encPair (encList encDAGNode) encNat) encNat) (encList encDAGNode) :=
      (ComputableInPolyTime.cons encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
          (hNeg.comp hq12) h2)
    have happ : ComputableInPolyTime
        (fun q : (List (DAGNode ℕ ℕ) × ℕ) × ℕ =>
          q.1.1 ++ [.neg q.1.2, .neg q.2, .and q.1.1.length (q.1.1.length + 1),
            .neg (q.1.1.length + 2)])
        (encPair (encPair (encList encDAGNode) encNat) encNat) (encList encDAGNode) :=
      (ComputableInPolyTime.listAppend encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encList encDAGNode)
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) h1)
    exact ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encNat)
      happ (hAdd3.comp hn)
  have hfold : ComputableInPolyTime
      (fun p : List (DAGNode ℕ ℕ) × List ℕ =>
        p.2.tail.foldl (fun st j =>
          let n := st.1.length
          (st.1 ++ [.neg st.2, .neg j, .and n (n + 1), .neg (n + 2)], n + 3))
          (p.1, p.2.headD 0))
      (encPair (encList encDAGNode) (encList encNat))
      (encPair (encList encDAGNode) encNat) := by
    have htail : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => p.2.tail)
        (encPair (encList encDAGNode) (encList encNat)) (encList encNat) :=
      (ComputableInPolyTime.listTail encNat).comp (ComputableInPolyTime.snd _ _)
    have hinit : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => (p.1, p.2.headD 0))
        (encPair (encList encDAGNode) (encList encNat))
        (encPair (encList encDAGNode) encNat) :=
      ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encNat)
        (ComputableInPolyTime.fst _ _)
        ((ComputableInPolyTime.headD (encA := encNat) 0).comp (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.foldl'
      (encA := encNat) (encB := encPair (encList encDAGNode) encNat) (encL := encList encNat)
      htail hinit hstep
      (B := fun p => 400 * ((encPair (encList encDAGNode) (encList encNat) p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 400 2 fun _ => le_rfl) (fun p i _ => ?_)
    have hinv : ∀ (ls : List ℕ) (nd0 : List (DAGNode ℕ ℕ)) (acc : ℕ),
        let res := ls.foldl (fun st j =>
          let n := st.1.length
          (st.1 ++ [.neg st.2, .neg j, .and n (n + 1), .neg (n + 2)], n + 3)) (nd0, acc)
        res.1.length = nd0.length + 4 * ls.length ∧
        (encNat res.2).length ≤ max (encNat acc).length (nd0.length + 4 * ls.length) ∧
        (encList encDAGNode res.1).length ≤ (encList encDAGNode nd0).length +
          ls.length * (24 * (max (encNat acc).length (nd0.length + 4 * ls.length)) +
            4 * (encList encNat ls).length + 60) := by
      intro ls
      induction ls with
      | nil =>
        intro nd0 acc
        refine ⟨by simp, le_max_left _ _, by simp⟩
      | cons b bs ih =>
        intro nd0 acc
        simp only [List.foldl_cons]
        set n := nd0.length
        let nd1 := nd0 ++ [.neg acc, .neg b, .and n (n + 1), .neg (n + 2)]
        obtain ⟨hL, hAcc, hEnc⟩ := ih nd1 (n + 3)
        have hlen1 : nd1.length = n + 4 := by simp [nd1, n]
        have hnat_n3 : (encNat (n + 3)).length ≤ n + 3 := length_encNat_le_self _
        have hnat_n2 : (encNat (n + 2)).length ≤ n + 2 := length_encNat_le_self _
        have hnat_n1 : (encNat (n + 1)).length ≤ n + 1 := length_encNat_le_self _
        have hnat_n0 : (encNat n).length ≤ n := length_encNat_le_self _
        have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
        have h2 : (encNat 2).length = 2 := by rw [length_encNat_eq_size]; decide
        have h3 : (encNat 3).length = 2 := by rw [length_encNat_eq_size]; decide
        have hstep_enc : (encList encDAGNode nd1).length =
            (encList encDAGNode nd0).length +
            (2 * (2 * 2 + 2 * (encNat acc).length + 0 + 2) + 1) +
            (2 * (2 * 2 + 2 * (encNat b).length + 0 + 2) + 1) +
            (2 * (2 * 2 + 2 * (encNat n).length + (encNat (n + 1)).length + 2) + 1) +
            (2 * (2 * 2 + 2 * (encNat (n + 2)).length + 0 + 2) + 1) := by
          simp only [nd1, encList_append, List.length_append, length_encList, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, encDAGNode_neg, encDAGNode_and,
            length_encToken, h0, h2, h3]
          omega
        have hb_le : (encNat b).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hbs_le : (encList encNat bs).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hmax : max (encNat (n + 3)).length (nd1.length + 4 * bs.length) ≤
            max (encNat acc).length (n + 4 * (b :: bs).length) := by
          rw [hlen1]; simp only [List.length_cons]; omega
        refine ⟨by rw [hL, hlen1]; simp only [List.length_cons, n]; omega, hAcc.trans hmax, ?_⟩
        have hmul : bs.length * (24 * max (encNat (n + 3)).length (nd1.length + 4 * bs.length) +
              4 * (encList encNat bs).length + 60) ≤
            bs.length * (24 * max (encNat acc).length (n + 4 * (b :: bs).length) +
              4 * (encList encNat (b :: bs)).length + 60) :=
          Nat.mul_le_mul_left _ (by omega)
        have hacc_le : (encNat acc).length ≤
            max (encNat acc).length (n + 4 * (b :: bs).length) := le_max_left _ _
        have hn_le : n + 4 ≤ max (encNat acc).length (n + 4 * (b :: bs).length) := by
          simp only [List.length_cons]; omega
        simp only [List.length_cons] at hmul hacc_le hn_le ⊢
        nlinarith
    have h := hinv (p.2.tail.take i) p.1 (p.2.headD 0)
    rcases h with ⟨_, hAcc, hEnc⟩
    have hP_len : (encPair (encList encDAGNode) (encList encNat) p).length =
        2 * (encList encDAGNode p.1).length + 1 + (encList encNat p.2).length := by
      simp
    set L := (encPair (encList encDAGNode) (encList encNat) p).length
    have hnd0_len : p.1.length ≤ (encList encDAGNode p.1).length := by
      rw [length_encList]
      induction p.1 with
      | nil => simp
      | cons _ _ iha => simp; omega
    have hp2_len : p.2.length ≤ (encList encNat p.2).length := by
      rw [length_encList]
      induction p.2 with
      | nil => simp
      | cons _ _ iha => simp; omega
    have hhead_enc : (encNat (p.2.headD 0)).length ≤ (encList encNat p.2).length := by
      cases p.2 with
      | nil => simp
      | cons x xs => simp [length_encList]; omega
    have htail_enc : (encList encNat (p.2.tail.take i)).length ≤ (encList encNat p.2).length := by
      have h1 : (encList encNat (p.2.tail.take i)).length ≤ (encList encNat p.2.tail).length := by
        have hsp := congrArg (fun xs => (encList encNat xs).length)
          (List.take_append_drop i p.2.tail)
        rw [encList_append, List.length_append] at hsp; omega
      have h2 : (encList encNat p.2.tail).length ≤ (encList encNat p.2).length := by
        cases p.2 with
        | nil => simp
        | cons x xs => simp [length_encList]
      exact h1.trans h2
    have htake_len : (p.2.tail.take i).length ≤ p.2.length := by
      have h1 : (p.2.tail.take i).length ≤ p.2.tail.length := by simp [List.length_take]
      have h2 : p.2.tail.length ≤ p.2.length := by cases p.2 <;> simp
      exact h1.trans h2
    have hmax_le : max (encNat (p.2.headD 0)).length (p.1.length + 4 * (p.2.tail.take i).length) ≤
        4 * L := by
      omega
    simp only [length_encPair]
    nlinarith
  have hcond : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => p.2.isEmpty)
      (encPair (encList encDAGNode) (encList encNat)) encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp (ComputableInPolyTime.snd _ _)
  have hthen : ComputableInPolyTime
      (fun p : List (DAGNode ℕ ℕ) × List ℕ =>
        (p.1 ++ [.top, .neg p.1.length], p.1.length + 1))
      (encPair (encList encDAGNode) (encList encNat))
      (encPair (encList encDAGNode) encNat) := by
    have hn : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × List ℕ => p.1.length)
        (encPair (encList encDAGNode) (encList encNat)) encNat :=
      hLenBin.comp (ComputableInPolyTime.fst _ _)
    have hpair2 : ComputableInPolyTime
        (fun p : List (DAGNode ℕ ℕ) × List ℕ => [DAGNode.top, .neg p.1.length])
        (encPair (encList encDAGNode) (encList encNat)) (encList encDAGNode) :=
      (ComputableInPolyTime.cons encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
          (ComputableInPolyTime.const (DAGNode.top (NC := ℕ) (NR := ℕ)))
          ((ComputableInPolyTime.cons encDAGNode).comp
            (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
              (hNeg.comp hn) (ComputableInPolyTime.const ([] : List (DAGNode ℕ ℕ))))))
    exact ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encNat)
      ((ComputableInPolyTime.listAppend encDAGNode).comp
        (ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encList encDAGNode)
          (ComputableInPolyTime.fst _ _) hpair2))
      (hAdd1.comp hn)
  exact ComputableInPolyTime.ite hcond hthen hfold

theorem computableInPolyTime_dagForallRole :
    ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ => dagForallRole p.1 p.2.1 p.2.2)
      (encPair (encList encDAGNode) (encPair encNat encNat))
      (encPair (encList encDAGNode) encNat) := by
  have hNeg := computableInPolyTime_dagNode_neg
  have hEx := computableInPolyTime_dagNode_existsRole
  have hLenBin : ComputableInPolyTime (fun nds : List (DAGNode ℕ ℕ) => nds.length)
      (encList encDAGNode) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length (enc := encDAGNode))
  have hAdd1 : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat :=
    ComputableInPolyTime.binary_add.comp
      (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  have hAdd2 : ComputableInPolyTime (fun n : ℕ => n + 2) encNat encNat :=
    ComputableInPolyTime.binary_add.comp
      (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat)
        ComputableInPolyTime.id' (ComputableInPolyTime.const 2))
  have hp1 : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ => p.1)
      (encPair (encList encDAGNode) (encPair encNat encNat)) (encList encDAGNode) :=
    ComputableInPolyTime.fst _ _
  have hn : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ => p.1.length)
      (encPair (encList encDAGNode) (encPair encNat encNat)) encNat :=
    hLenBin.comp hp1
  have hr : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ => p.2.1)
      (encPair (encList encDAGNode) (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hi : ComputableInPolyTime (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ => p.2.2)
      (encPair (encList encDAGNode) (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have h3 : ComputableInPolyTime
      (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ => [DAGNode.neg (p.1.length + 1)])
      (encPair (encList encDAGNode) (encPair encNat encNat)) (encList encDAGNode) :=
    (ComputableInPolyTime.cons encDAGNode).comp
      (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
        (hNeg.comp (hAdd1.comp hn)) (ComputableInPolyTime.const []))
  have h2 : ComputableInPolyTime
      (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ =>
        [DAGNode.existsRole p.2.1 p.1.length, .neg (p.1.length + 1)])
      (encPair (encList encDAGNode) (encPair encNat encNat)) (encList encDAGNode) :=
    (ComputableInPolyTime.cons encDAGNode).comp
      (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
        (hEx.comp (ComputableInPolyTime.pair (enc₁ := encNat) (enc₂ := encNat) hr hn)) h3)
  have h1 : ComputableInPolyTime
      (fun p : List (DAGNode ℕ ℕ) × ℕ × ℕ =>
        [DAGNode.neg p.2.2, .existsRole p.2.1 p.1.length, .neg (p.1.length + 1)])
      (encPair (encList encDAGNode) (encPair encNat encNat)) (encList encDAGNode) :=
    (ComputableInPolyTime.cons encDAGNode).comp
      (ComputableInPolyTime.pair (enc₁ := encDAGNode) (enc₂ := encList encDAGNode)
        (hNeg.comp hi) h2)
  exact ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encNat)
    ((ComputableInPolyTime.listAppend encDAGNode).comp
      (ComputableInPolyTime.pair (enc₁ := encList encDAGNode) (enc₂ := encList encDAGNode) hp1 h1))
    (hAdd2.comp hn)

/-! ### Additive Encoding-Length Bounds for DAG Builders -/

/-- Unconditional additive length and encoding-length bounds for `dagBigAnd`. -/
theorem dagBigAnd_bounds (nodes : List (DAGNode ℕ ℕ)) (idxs : List ℕ) :
    (dagBigAnd nodes idxs).1.length ≤ nodes.length + idxs.length + 1 ∧
    (encNat (dagBigAnd nodes idxs).2).length ≤
      (encList encNat idxs).length + nodes.length + idxs.length + 1 ∧
    (encList encDAGNode (dagBigAnd nodes idxs).1).length ≤
      (encList encDAGNode nodes).length +
        (idxs.length + 1) *
          (16 * (nodes.length + idxs.length + (encList encNat idxs).length) + 40) := by
  have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
  have h3 : (encNat 3).length = 2 := by rw [length_encNat_eq_size]; decide
  cases idxs with
  | nil =>
    simp only [dagBigAnd, List.isEmpty_nil, ↓reduceIte, List.length_append, List.length_singleton,
      List.length_nil, encList_nil, encList_append, length_encList, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, encDAGNode_top, length_encToken, h0]
    have hnd := length_encNat_le_self nodes.length
    omega
  | cons a as =>
    simp only [dagBigAnd, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons]
    have hinv : ∀ (ls : List ℕ) (nd0 : List (DAGNode ℕ ℕ)) (acc : ℕ),
        let res := ls.foldl (fun st j => (st.1 ++ [.and st.2 j], st.1.length)) (nd0, acc)
        res.1.length = nd0.length + ls.length ∧
        (encNat res.2).length ≤ max (encNat acc).length (nd0.length + ls.length) ∧
        (encList encDAGNode res.1).length ≤ (encList encDAGNode nd0).length +
          ls.length * (4 * max (encNat acc).length (nd0.length + ls.length) +
            2 * (encList encNat ls).length + 15) := by
      intro ls
      induction ls with
      | nil => intro nd0 acc; refine ⟨by simp, le_max_left _ _, by simp⟩
      | cons b bs ih =>
        intro nd0 acc
        simp only [List.foldl_cons]
        obtain ⟨hL, hAcc, hEnc⟩ := ih (nd0 ++ [.and acc b]) nd0.length
        have hlen1 : (nd0 ++ [DAGNode.and acc b]).length = nd0.length + 1 := by simp
        have hnat_nd0 : (encNat nd0.length).length ≤ nd0.length := length_encNat_le_self _
        have hnd_enc : (encList encDAGNode (nd0 ++ [DAGNode.and acc b])).length =
            (encList encDAGNode nd0).length + (2 * (encDAGNode (.and acc b)).length + 1) := by
          simp [encList_append, length_encList]
        have hnode_len : (encDAGNode (.and acc b)).length =
            2 * (encNat 3).length + 2 * (encNat acc).length + (encNat b).length + 2 := by
          rw [encDAGNode_and]; simp only [length_encToken]; omega
        have hb_le : (encNat b).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hbs_le : (encList encNat bs).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hmax : max (encNat nd0.length).length
              ((nd0 ++ [DAGNode.and acc b]).length + bs.length) ≤
            max (encNat acc).length (nd0.length + (b :: bs).length) := by
          rw [hlen1]; simp only [List.length_cons]; omega
        refine ⟨by rw [hL, hlen1]; simp only [List.length_cons]; omega, hAcc.trans hmax, ?_⟩
        rw [hnd_enc, hnode_len, h3] at hEnc
        have hmul : bs.length * (4 * max (encNat nd0.length).length
              ((nd0 ++ [DAGNode.and acc b]).length + bs.length) +
              2 * (encList encNat bs).length + 15) ≤
            bs.length * (4 * max (encNat acc).length (nd0.length + (b :: bs).length) +
              2 * (encList encNat (b :: bs)).length + 15) :=
          Nat.mul_le_mul_left _ (by omega)
        have hacc_le : (encNat acc).length ≤
            max (encNat acc).length (nd0.length + (b :: bs).length) := le_max_left _ _
        simp only [List.length_cons] at hmul hacc_le ⊢
        nlinarith
    obtain ⟨hL, hAcc, hEnc⟩ := hinv as nodes a
    have ha_le : (encNat a).length ≤ (encList encNat (a :: as)).length := by
      simp only [length_encList, List.map_cons, List.sum_cons]; omega
    have has_le : (encList encNat as).length ≤ (encList encNat (a :: as)).length := by
      simp only [length_encList, List.map_cons, List.sum_cons]; omega
    have hmax_le : max (encNat a).length (nodes.length + as.length) ≤
        nodes.length + (a :: as).length + (encList encNat (a :: as)).length := by
      simp only [List.length_cons]; omega
    refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_⟩
    have hmul : as.length * (4 * max (encNat a).length (nodes.length + as.length) +
          2 * (encList encNat as).length + 15) ≤
        ((a :: as).length + 1) *
          (16 * (nodes.length + (a :: as).length + (encList encNat (a :: as)).length) + 40) :=
      Nat.mul_le_mul (by simp only [List.length_cons]; omega) (by omega)
    omega

/-- Unconditional additive length and encoding-length bounds for `dagBigOr`. -/
theorem dagBigOr_bounds (nodes : List (DAGNode ℕ ℕ)) (idxs : List ℕ) :
    (dagBigOr nodes idxs).1.length ≤ nodes.length + 4 * idxs.length + 2 ∧
    (encNat (dagBigOr nodes idxs).2).length ≤
      (encList encNat idxs).length + nodes.length + 4 * idxs.length + 2 ∧
    (encList encDAGNode (dagBigOr nodes idxs).1).length ≤
      (encList encDAGNode nodes).length +
        (idxs.length + 1) *
          (64 * (nodes.length + 4 * idxs.length + (encList encNat idxs).length) + 160) := by
  have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
  have h2 : (encNat 2).length = 2 := by rw [length_encNat_eq_size]; decide
  have h3 : (encNat 3).length = 2 := by rw [length_encNat_eq_size]; decide
  cases idxs with
  | nil =>
    simp only [dagBigOr, List.isEmpty_nil, ↓reduceIte, List.length_append, List.length_cons,
      List.length_nil, encList_nil, encList_append, length_encList, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, encDAGNode_top, encDAGNode_neg, length_encToken, h0, h2]
    have hnd := length_encNat_le_self nodes.length
    have hnd1 := length_encNat_le_self (nodes.length + 1)
    omega
  | cons a as =>
    simp only [dagBigOr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons]
    have hinv : ∀ (ls : List ℕ) (nd0 : List (DAGNode ℕ ℕ)) (acc : ℕ),
        let res := ls.foldl (fun st j =>
          let n := st.1.length
          (st.1 ++ [.neg st.2, .neg j, .and n (n + 1), .neg (n + 2)], n + 3)) (nd0, acc)
        res.1.length = nd0.length + 4 * ls.length ∧
        (encNat res.2).length ≤ max (encNat acc).length (nd0.length + 4 * ls.length) ∧
        (encList encDAGNode res.1).length ≤ (encList encDAGNode nd0).length +
          ls.length * (24 * max (encNat acc).length (nd0.length + 4 * ls.length) +
            4 * (encList encNat ls).length + 60) := by
      intro ls
      induction ls with
      | nil => intro nd0 acc; refine ⟨by simp, le_max_left _ _, by simp⟩
      | cons b bs ih =>
        intro nd0 acc
        simp only [List.foldl_cons]
        set n := nd0.length
        let nd1 := nd0 ++ [.neg acc, .neg b, .and n (n + 1), .neg (n + 2)]
        obtain ⟨hL, hAcc, hEnc⟩ := ih nd1 (n + 3)
        have hlen1 : nd1.length = n + 4 := by simp [nd1, n]
        have hnat_n3 : (encNat (n + 3)).length ≤ n + 3 := length_encNat_le_self _
        have hnat_n2 : (encNat (n + 2)).length ≤ n + 2 := length_encNat_le_self _
        have hnat_n1 : (encNat (n + 1)).length ≤ n + 1 := length_encNat_le_self _
        have hnat_n0 : (encNat n).length ≤ n := length_encNat_le_self _
        have hstep_enc : (encList encDAGNode nd1).length =
            (encList encDAGNode nd0).length +
            (2 * (2 * 2 + 2 * (encNat acc).length + 0 + 2) + 1) +
            (2 * (2 * 2 + 2 * (encNat b).length + 0 + 2) + 1) +
            (2 * (2 * 2 + 2 * (encNat n).length + (encNat (n + 1)).length + 2) + 1) +
            (2 * (2 * 2 + 2 * (encNat (n + 2)).length + 0 + 2) + 1) := by
          simp only [nd1, encList_append, List.length_append, length_encList, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, encDAGNode_neg, encDAGNode_and,
            length_encToken, h0, h2, h3]
          omega
        have hb_le : (encNat b).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hbs_le : (encList encNat bs).length ≤ (encList encNat (b :: bs)).length := by
          simp only [length_encList, List.map_cons, List.sum_cons]; omega
        have hmax : max (encNat (n + 3)).length (nd1.length + 4 * bs.length) ≤
            max (encNat acc).length (n + 4 * (b :: bs).length) := by
          rw [hlen1]; simp only [List.length_cons]; omega
        refine ⟨by rw [hL, hlen1]; simp only [List.length_cons, n]; omega, hAcc.trans hmax, ?_⟩
        have hmul : bs.length * (24 * max (encNat (n + 3)).length (nd1.length + 4 * bs.length) +
              4 * (encList encNat bs).length + 60) ≤
            bs.length * (24 * max (encNat acc).length (n + 4 * (b :: bs).length) +
              4 * (encList encNat (b :: bs)).length + 60) :=
          Nat.mul_le_mul_left _ (by omega)
        have hacc_le : (encNat acc).length ≤
            max (encNat acc).length (n + 4 * (b :: bs).length) := le_max_left _ _
        have hn_le : n + 4 ≤ max (encNat acc).length (n + 4 * (b :: bs).length) := by
          simp only [List.length_cons]; omega
        simp only [List.length_cons] at hmul hacc_le hn_le ⊢
        nlinarith
    obtain ⟨hL, hAcc, hEnc⟩ := hinv as nodes a
    dsimp only at hL hAcc hEnc
    have ha_le : (encNat a).length ≤ (encList encNat (a :: as)).length := by
      simp only [length_encList, List.map_cons, List.sum_cons]; omega
    have has_le : (encList encNat as).length ≤ (encList encNat (a :: as)).length := by
      simp only [length_encList, List.map_cons, List.sum_cons]; omega
    have hmax_le : max (encNat a).length (nodes.length + 4 * as.length) ≤
        nodes.length + 4 * (a :: as).length + (encList encNat (a :: as)).length := by
      simp only [List.length_cons]; omega
    refine ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, ?_⟩
    have hmul : as.length * (24 * max (encNat a).length (nodes.length + 4 * as.length) +
          4 * (encList encNat as).length + 60) ≤
        ((a :: as).length + 1) *
          (64 * (nodes.length + 4 * (a :: as).length + (encList encNat (a :: as)).length) + 160) :=
      Nat.mul_le_mul (by simp only [List.length_cons]; omega) (by omega)
    omega

/-- Unconditional additive length and encoding-length bounds for `dagForallRole`. -/
theorem dagForallRole_bounds (nodes : List (DAGNode ℕ ℕ)) (r i : ℕ) :
    (dagForallRole nodes r i).1.length = nodes.length + 3 ∧
    (encNat (dagForallRole nodes r i).2).length ≤ nodes.length + 2 ∧
    (encList encDAGNode (dagForallRole nodes r i).1).length ≤
      (encList encDAGNode nodes).length +
        24 * (nodes.length + (encNat r).length + (encNat i).length) + 120 := by
  have h0 : (encNat 0).length = 0 := by rw [length_encNat_eq_size]; decide
  have h2 : (encNat 2).length = 2 := by rw [length_encNat_eq_size]; decide
  have h4 : (encNat 4).length = 3 := by rw [length_encNat_eq_size]; decide
  have hn0 := length_encNat_le_self nodes.length
  have hn1 := length_encNat_le_self (nodes.length + 1)
  have hn2 := length_encNat_le_self (nodes.length + 2)
  refine ⟨by simp [dagForallRole], by simpa [dagForallRole] using hn2, ?_⟩
  simp only [dagForallRole, encList_append, List.length_append, length_encList, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, encDAGNode_neg, encDAGNode_existsRole,
    length_encToken, h0, h2, h4]
  omega

end Papers.arxiv_2507_15689
