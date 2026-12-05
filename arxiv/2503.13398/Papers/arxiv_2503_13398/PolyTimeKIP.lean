module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.DualEdgeIndex
public import Papers.arxiv_2503_13398.PolyTimeBinary
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and NP-Hardness of the $k$-IP Problem (Section 3)

Completes the proof of Theorem `thm:kip` (`main.tex`, lines 456–504)
of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is
Interesting is Hard"):

1. **Polynomial-time construction of $G_k$ and $t = (k+1)!^{2n+m-\tau}$**:
   `cubicVertexCoverToKIP` and `computableInPolyTime_cubicVertexCoverToKIP` showing polynomial-time
   computability from `Computability.encodeIndependentSet` to `encodeKIPInstance` for every fixed
   `k : ℕ`.
2. **Many-one reductions and NP-hardness of $k$-IP (`k ≥ 3`)**:
   `polyTimeManyOneReducible_cubicVertexCover_kip`, `polyTimeManyOneReducible_threeSAT_kip`, and
   `kipLanguage_isNPHard`.

## Main declarations

- `Papers.arxiv_2503_13398.cubicVertexCoverToKIP`
- `Papers.arxiv_2503_13398.computableInPolyTime_cubicVertexCoverToKIP`
- `Papers.arxiv_2503_13398.polyTimeManyOneReducible_cubicVertexCover_kip`
- `Papers.arxiv_2503_13398.polyTimeManyOneReducible_threeSAT_kip`
- `Papers.arxiv_2503_13398.kipLanguage_isNPHard`

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{thm:kip}`, lines 456–458 and polynomial-time runtime analysis at lines
    490–503): `cubicVertexCoverToKIP`, `computableInPolyTime_cubicVertexCoverToKIP`,
    `polyTimeManyOneReducible_cubicVertexCover_kip`, `polyTimeManyOneReducible_threeSAT_kip`, and
    `kipLanguage_isNPHard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

private lemma kipNumVerts_def (k : ℕ) (I : SetCoverDecisionInstance) :
    kipNumVerts k I = I.1.numSets * ((k - 3) + 4) + I.1.numElems * (2 * (k - 3) + 4) := rfl

private lemma kipVertexOfFin_def {m n d : ℕ} (x : Fin (m * (d + 4) + n * (2 * d + 4))) :
    kipVertexOfFin x =
      if hx : x.1 < m * (d + 4) then
        let j : Fin m := ⟨x.1 / (d + 4), Nat.div_lt_of_lt_mul (Nat.mul_comm m (d + 4) ▸ hx)⟩
        let r := x.1 % (d + 4)
        if hr : r < d then .setTail j ⟨r, hr⟩
        else .setNode j ⟨r - d, by have := Nat.mod_lt x.1 (by omega : 0 < d + 4); omega⟩
      else
        let y := x.1 - m * (d + 4)
        have hy : y < n * (2 * d + 4) := by have := x.2; omega
        let i : Fin n := ⟨y / (2 * d + 4), Nat.div_lt_of_lt_mul (Nat.mul_comm n (2 * d + 4) ▸ hy)⟩
        let r := y % (2 * d + 4)
        if hr1 : r < d then .elemTail1 i ⟨r, hr1⟩
        else if hr2 : r < 2 * d then .elemTail2 i ⟨r - d, by omega⟩
        else .elemNode i ⟨r - 2 * d, by have := Nat.mod_lt y (by omega : 0 < 2 * d + 4); omega⟩ :=
  rfl

private lemma kipVertexEquiv_symm_eq (k : ℕ) (I : SetCoverDecisionInstance)
    (x : Fin (kipNumVerts k I)) :
    (kipVertexEquiv k I).symm x = kipVertexOfFin x := rfl

private lemma kipReductionDigraph_adj_eq (k : ℕ) (I : SetCoverDecisionInstance)
    (x y : Fin (kipNumVerts k I)) :
    (kipReductionDigraph k I).Adj x y =
      kipVertexAdj k I ((kipVertexEquiv k I).symm x) ((kipVertexEquiv k I).symm y) := rfl

private lemma kipReductionGraph_numVerts_eq (k : ℕ) (I : SetCoverDecisionInstance) :
    (kipReductionGraph k I).numVerts = kipNumVerts k I := rfl

private lemma kipReductionGraph_digraph_eq (k : ℕ) (I : SetCoverDecisionInstance) :
    (kipReductionGraph k I).digraph = kipReductionDigraph k I := rfl

private lemma kipReductionGraph_weight_eq (k : ℕ) (I : SetCoverDecisionInstance)
    (x y : Fin (kipReductionGraph k I).numVerts) :
    (kipReductionGraph k I).weight x y = 1 := rfl

private lemma kipReduction_def (k : ℕ) (I : SetCoverDecisionInstance) :
    kipReduction k I = ⟨kipReductionGraph k I, kipReductionTarget k I⟩ := rfl

private lemma graphToDualSetCover_def (G : SimpleGraph.FinGraph) :
    graphToDualSetCover G =
      ⟨(graphEdgeList G).length, G.1, dualVertexEdgeSet G⟩ := rfl

private lemma cubicVertexCoverToThreeTwoSetCover_def (I : IndependentSetInstance) :
    cubicVertexCoverToThreeTwoSetCover I =
      if 1 ≤ I.2 ∧ I.2 ≤ I.1.1 then
        ⟨graphToDualSetCover I.1, I.2⟩
      else if I.1.1 ≤ I.2 then
        ⟨graphToDualSetCover k4FinGraph, 3⟩
      else
        ⟨graphToDualSetCover k4FinGraph, 2⟩ := rfl

private lemma weightedDigraphAdjBits_def (G : WeightedFinDigraph) :
    weightedDigraphAdjBits G =
      by
        classical
        exact (List.finRange G.numVerts).flatMap fun u ↦
          (List.finRange G.numVerts).map fun v ↦ decide (G.digraph.Adj u v) := rfl

private lemma weightedDigraphWeightList_def (G : WeightedFinDigraph) :
    weightedDigraphWeightList G =
      by
        classical
        exact (List.finRange G.numVerts).flatMap fun u ↦
          (List.finRange G.numVerts).map fun v ↦
            if G.digraph.Adj u v then G.weight u v else 0 := rfl

private lemma encodeBinaryNatToken_def (bs : List Bool) :
    encodeBinaryNatToken bs = bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := rfl

/-! ### Section 1: Direct Coordinate Adjacency for `kipReductionGraph` -/

/-- Boolean adjacency predicate on vertex indices `x, y < m * (d + 4) + n * (2 * d + 4)` of
`kipReductionGraph k ⟨graphToDualSetCover G, τ⟩`, where `d = k - 3` and `m = G.1`. -/
noncomputable def kipDualAdj (k : ℕ) (G : SimpleGraph.FinGraph) (x y : ℕ) : Bool :=
  let d := k - 3
  let m := G.1
  let setB := m * (d + 4)
  if x < setB then
    let jx := x / (d + 4); let rx := x % (d + 4)
    if y < setB then
      let jy := y / (d + 4); let ry := y % (d + 4)
      decide (jx = jy) &&
        ((decide (rx < d) && decide (ry < d) && decide (rx + 1 = ry)) ||
         (decide (rx < d) && decide (rx + 1 = d) && decide (ry = d)) ||
         (decide (d ≤ rx) && decide (d ≤ ry) && decide (rx + 1 = ry)))
    else false
  else
    let ux := x - setB
    let ix := ux / (2 * d + 4); let rx := ux % (2 * d + 4)
    if y < setB then
      let jy := y / (d + 4); let ry := y % (d + 4)
      decide (rx = 2 * d + 3) && decide (d ≤ ry) &&
        ((List.range (m * m)).any fun idx ↦
          isGraphEdgeIdx G idx && decide (edgeRankBefore G idx = ix) &&
            (decide (idx / m = jy) || decide (idx % m = jy)) &&
            decide (incidentRankBefore G jy idx = ry - d))
    else
      let uy := y - setB
      let iy := uy / (2 * d + 4); let ry := uy % (2 * d + 4)
      decide (ix = iy) &&
        ((decide (rx < d) && decide (ry < d) && decide (rx + 1 = ry)) ||
         (decide (rx < d) && decide (rx + 1 = d) && decide (ry = 2 * d)) ||
         (decide (d ≤ rx) && decide (rx < 2 * d) && decide (d ≤ ry) && decide (ry < 2 * d) &&
            decide (rx + 1 = ry)) ||
         (decide (d ≤ rx) && decide (rx < 2 * d) && decide (rx - d + 1 = d) &&
            decide (ry = 2 * d + 1)) ||
         (decide (rx = 2 * d) && decide (ry = 2 * d + 2)) ||
         (decide (rx = 2 * d + 2) && decide (ry = 2 * d + 3)) ||
         (decide (rx = 2 * d + 1) && decide (ry = 2 * d + 3)))

private lemma kipDualAdj_eq_true_iff (k : ℕ) (G : SimpleGraph.FinGraph) (τ : ℕ)
    (hG : IsCubicFinGraph G)
    (x y : Fin (kipNumVerts k ⟨graphToDualSetCover G, τ⟩)) :
    kipDualAdj k G x.1 y.1 = true ↔
      (kipReductionGraph k ⟨graphToDualSetCover G, τ⟩).digraph.Adj x y := by
  dsimp only [kipDualAdj]
  rw [kipReductionGraph_digraph_eq, kipReductionDigraph_adj_eq, kipVertexEquiv_symm_eq,
    kipVertexEquiv_symm_eq]
  rcases x with ⟨xv, xlt⟩
  rcases y with ⟨yv, ylt⟩
  rw [kipNumVerts_def] at xlt ylt
  change _ ↔ kipVertexAdj k _ (kipVertexOfFin ⟨xv, xlt⟩) (kipVertexOfFin ⟨yv, ylt⟩)
  rw [kipVertexOfFin_def, kipVertexOfFin_def]
  have hconn := fun (e₀ : Fin (graphEdgeList G).length) (j₀ : Fin G.1) (s₀ : Fin 4) ↦
    dualConnector_eq_iff hG e₀ j₀ s₀
  simp only [graphToDualSetCover_def] at hconn
  dsimp [kipDualAdj, kipVertexOfFin_def, graphToDualSetCover_def]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  by_cases hx : xv < G.1 * (k - 3 + 4) <;> by_cases hy : yv < G.1 * (k - 3 + 4) <;>
    simp only [hx, hy, ↓reduceIte, ↓reduceDIte]
  · repeat' split_ifs
    all_goals simp only [kipVertexAdj_def, Fin.ext_iff, Fin.val_zero,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, iff_false]
    all_goals omega
  · repeat' split_ifs
    all_goals simp [kipVertexAdj_def]
  · by_cases hrx3 : (xv - G.1 * (k - 3 + 4)) % (2 * (k - 3) + 4) = 2 * (k - 3) + 3 <;>
      by_cases hryd : k - 3 ≤ yv % (k - 3 + 4)
    · have hnx1 : ¬ (xv - G.1 * (k - 3 + 4)) % (2 * (k - 3) + 4) < k - 3 := by omega
      have hnx2 : ¬ (xv - G.1 * (k - 3 + 4)) % (2 * (k - 3) + 4) < 2 * (k - 3) := by omega
      have hny1 : ¬ yv % (k - 3 + 4) < k - 3 := by omega
      simp only [hnx1, hnx2, hny1, ↓reduceDIte]
      simp only [kipVertexAdj_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range]
      let e₀ : Fin (graphEdgeList G).length :=
        ⟨(xv - G.1 * (k - 3 + 4)) / (2 * (k - 3) + 4),
          Nat.div_lt_of_lt_mul (Nat.mul_comm (graphEdgeList G).length (2 * (k - 3) + 4) ▸
            (by rw [graphToDualSetCover_def] at xlt; dsimp only at xlt; omega))⟩
      let j₀ : Fin G.1 :=
        ⟨yv / (k - 3 + 4), Nat.div_lt_of_lt_mul (Nat.mul_comm G.1 (k - 3 + 4) ▸ hy)⟩
      let s₀ : Fin 4 :=
        ⟨yv % (k - 3 + 4) - (k - 3),
          by have := Nat.mod_lt yv (by omega : 0 < k - 3 + 4); omega⟩
      have hs3 : (⟨(xv - G.1 * (k - 3 + 4)) % (2 * (k - 3) + 4) - 2 * (k - 3),
          by have := Nat.mod_lt (xv - G.1 * (k - 3 + 4)) (by omega : 0 < 2 * (k - 3) + 4); omega⟩ :
            Fin 4) = 3 := by
        ext; dsimp only [h3]; omega
      constructor
      · rintro ⟨_, idx, hidx, ⟨⟨hge, hrk⟩, hinc⟩, hinc_rk⟩
        obtain ⟨hcov, hslot⟩ :=
          (hconn e₀ j₀ s₀).mpr ⟨idx, hidx, hge, hrk, hinc, hinc_rk⟩
        exact ⟨hs3, hcov, hslot⟩
      · rintro ⟨_, hcov, hslot⟩
        refine ⟨⟨hrx3, hryd⟩, ?_⟩
        obtain ⟨idx, hidx, hge, hrk, hinc, hinc_rk⟩ :=
          (hconn e₀ j₀ s₀).mp ⟨hcov, hslot⟩
        exact ⟨idx, hidx, ⟨⟨hge, hrk⟩, hinc⟩, hinc_rk⟩
    · simp only [hrx3, hryd, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, false_iff]
      repeat' split_ifs
      all_goals simp only [kipVertexAdj_def, Fin.ext_iff, h3, not_false_eq_true]
      omega
    · simp only [hrx3, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
      repeat' split_ifs
      all_goals simp only [kipVertexAdj_def, Fin.ext_iff, h3, not_false_eq_true]
      omega
    · simp only [hrx3, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
      repeat' split_ifs
      all_goals simp only [kipVertexAdj_def, Fin.ext_iff, h3, not_false_eq_true]
      omega
  · repeat' split_ifs
    all_goals simp only [kipVertexAdj_def, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, iff_false]
    all_goals omega

/-! ### Section 2: Polynomial-Time Computability and NP-Hardness of $k$-IP (`thm:kip`) -/

private lemma poly_isGraphEdgeIdx :
    ComputableInPolyTime (encodeProdList encodeIndependentSet unaryUnit) encodeBool
      (fun p ↦ isGraphEdgeIdx p.1.1 p.2) := by
  have hN : ComputableInPolyTime (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
      (fun p ↦ p.1.1.1) := pfst.comp computableInPolyTime_numVertices_independentSet
  have hidx : ComputableInPolyTime (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
      Prod.snd := psnd
  have hbits : ComputableInPolyTime (encodeProdList encodeIndependentSet unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_independentSet).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  exact ((plt hidx (pmul hN hN)).and ((plt (pdiv hidx hN) (pmod hidx hN)).and
    (pgetD hbits hidx))).of_eq fun _ ↦ by
      rw [isGraphEdgeIdx_def]
      simp only [Bool.and_assoc]

private lemma poly_numEdges :
    ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ (graphEdgeList I.1).length) := by
  have hN := computableInPolyTime_numVertices_independentSet
  refine ((pmul hN hN).count_lt poly_isGraphEdgeIdx).of_eq fun I ↦ ?_
  exact (graphEdgeList_length_eq I.1).symm

private lemma poly_edgeRankBefore {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → IndependentSetInstance} {fidx : α → ℕ}
    (hI : ComputableInPolyTime ea encodeIndependentSet fI)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea unaryUnit (fun q ↦ edgeRankBefore (fI q).1 (fidx q)) :=
  (hidx.count_lt (((pfst.comp hI).prodMk psnd).comp poly_isGraphEdgeIdx)).of_eq fun _ ↦ rfl

private lemma poly_incidentRankBefore {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → IndependentSetInstance} {fj fidx : α → ℕ}
    (hI : ComputableInPolyTime ea encodeIndependentSet fI)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) :
    ComputableInPolyTime ea unaryUnit (fun q ↦ incidentRankBefore (fI q).1 (fj q) (fidx q)) := by
  let enc := encodeProdList ea unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ (fI p.1).1.1) :=
    (pfst.comp hI).comp computableInPolyTime_numVertices_independentSet
  have hedge : ComputableInPolyTime enc encodeBool (fun p ↦ isGraphEdgeIdx (fI p.1).1 p.2) :=
    ((pfst.comp hI).prodMk psnd).comp poly_isGraphEdgeIdx
  have hinc := (peq (pdiv psnd hN) (pfst.comp hj)).or (peq (pmod psnd hN) (pfst.comp hj))
  exact (hidx.count_lt (hedge.and hinc)).of_eq fun _ ↦ rfl

private lemma poly_kipDualAdj (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit)
      encodeBool
      (fun q ↦ kipDualAdj k q.1.1.1 q.1.2 q.2) := by
  let d := k - 3
  let enc := encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
  have hI : ComputableInPolyTime enc encodeIndependentSet (fun q ↦ q.1.1) := pfst.comp pfst
  have hx : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hy : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) := psnd
  have hm : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.1) :=
    hI.comp computableInPolyTime_numVertices_independentSet
  have hsetB := pmul hm (pconst (d + 4))
  have hxSet := plt hx hsetB
  have hySet := plt hy hsetB
  have hjx := pdiv hx (pconst (d + 4)); have hrxS := pmod hx (pconst (d + 4))
  have hjy := pdiv hy (pconst (d + 4)); have hryS := pmod hy (pconst (d + 4))
  have hSS := (peq hjx hjy).and
    ((((plt hrxS (pconst d)).and (plt hryS (pconst d))).and (peq (padd hrxS (pconst 1)) hryS)).or
      ((((plt hrxS (pconst d)).and (peq (padd hrxS (pconst 1)) (pconst d))).and
          (peq hryS (pconst d))).or
        (((ple (pconst d) hrxS).and (ple (pconst d) hryS)).and (peq (padd hrxS (pconst 1)) hryS))))
  have hux := psub hx hsetB; have huy := psub hy hsetB
  have hix := pdiv hux (pconst (2 * d + 4)); have hrxE := pmod hux (pconst (2 * d + 4))
  have hiy := pdiv huy (pconst (2 * d + 4)); have hryE := pmod huy (pconst (2 * d + 4))
  have hex_pred : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun w ↦
        isGraphEdgeIdx w.1.1.1.1 w.2 &&
          decide (edgeRankBefore w.1.1.1.1 w.2 = (w.1.1.2 - w.1.1.1.1.1 * (d + 4)) / (2 * d + 4)) &&
          (decide (w.2 / w.1.1.1.1.1 = w.1.2 / (d + 4)) ||
            decide (w.2 % w.1.1.1.1.1 = w.1.2 / (d + 4))) &&
          decide (incidentRankBefore w.1.1.1.1 (w.1.2 / (d + 4)) w.2 =
            w.1.2 % (d + 4) - d)) := by
    let encW := encodeProdList enc unaryUnit
    have hq : ComputableInPolyTime encW enc Prod.fst := pfst
    have hidx : ComputableInPolyTime encW unaryUnit Prod.snd := psnd
    have hwI : ComputableInPolyTime encW encodeIndependentSet (fun w ↦ w.1.1.1) :=
      (hq.comp pfst).comp pfst
    have hwm : ComputableInPolyTime encW unaryUnit (fun w ↦ w.1.1.1.1.1) :=
      hwI.comp computableInPolyTime_numVertices_independentSet
    have hwix : ComputableInPolyTime encW unaryUnit
        (fun w ↦ (w.1.1.2 - w.1.1.1.1.1 * (d + 4)) / (2 * d + 4)) := hq.comp hix
    have hwjy : ComputableInPolyTime encW unaryUnit (fun w ↦ w.1.2 / (d + 4)) := hq.comp hjy
    have hwry : ComputableInPolyTime encW unaryUnit (fun w ↦ w.1.2 % (d + 4)) := hq.comp hryS
    have c1 := (hwI.prodMk hidx).comp poly_isGraphEdgeIdx
    have c2 := peq (poly_edgeRankBefore hwI hidx) hwix
    have c3 := (peq (pdiv hidx hwm) hwjy).or (peq (pmod hidx hwm) hwjy)
    have c4 := peq (poly_incidentRankBefore hwI hwjy hidx) (psub hwry (pconst d))
    exact ((c1.and c2).and c3).and c4
  have hES := ((peq hrxE (pconst (2 * d + 3))).and (ple (pconst d) hryS)).and
    ((pmul hm hm).exists_lt hex_pred)
  have hEE := (peq hix hiy).and
    ((((plt hrxE (pconst d)).and (plt hryE (pconst d))).and (peq (padd hrxE (pconst 1)) hryE)).or
      ((((plt hrxE (pconst d)).and (peq (padd hrxE (pconst 1)) (pconst d))).and
          (peq hryE (pconst (2 * d)))).or
        (((((ple (pconst d) hrxE).and (plt hrxE (pconst (2 * d)))).and
            ((ple (pconst d) hryE).and (plt hryE (pconst (2 * d))))).and
              (peq (padd hrxE (pconst 1)) hryE)).or
          (((((ple (pconst d) hrxE).and (plt hrxE (pconst (2 * d)))).and
              (peq (padd (psub hrxE (pconst d)) (pconst 1)) (pconst d))).and
                (peq hryE (pconst (2 * d + 1)))).or
            (((peq hrxE (pconst (2 * d))).and (peq hryE (pconst (2 * d + 2)))).or
              (((peq hrxE (pconst (2 * d + 2))).and (peq hryE (pconst (2 * d + 3)))).or
                ((peq hrxE (pconst (2 * d + 1))).and (peq hryE (pconst (2 * d + 3))))))))))
  exact (ComputableInPolyTime.ite hxSet
    (ComputableInPolyTime.ite hySet hSS (pconst false))
    (ComputableInPolyTime.ite hySet hES hEE)).of_eq fun q ↦ by
      dsimp only [kipDualAdj, d, Function.comp_apply]
      by_cases hx1 : q.1.2 < q.1.1.1.1 * (k - 3 + 4) <;>
        by_cases hy1 : q.2 < q.1.1.1.1 * (k - 3 + 4) <;>
        simp only [hx1, hy1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.or_assoc, Bool.and_assoc]

private lemma poly_isCubicFinGraph :
    ComputableInPolyTime encodeIndependentSet encodeBool
      (fun I ↦ decide (IsCubicFinGraph I.1)) := by
  have hN := computableInPolyTime_numVertices_independentSet
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  let encU := encodeProdList encodeIndependentSet unaryUnit
  have hNu : ComputableInPolyTime encU unaryUnit (fun q : IndependentSetInstance × ℕ ↦ q.1.1.1) :=
    pfst.comp hN
  have hdeg : ComputableInPolyTime encU unaryUnit
      (fun q ↦ ((List.range q.1.1.1).filter fun v ↦
        (SimpleGraph.encodeFinGraph q.1.1).getD (q.2 * q.1.1.1 + v) false).length) := by
    let encUV := encodeProdList encU unaryUnit
    have hq : ComputableInPolyTime encUV encU Prod.fst := pfst
    have hv : ComputableInPolyTime encUV unaryUnit Prod.snd := psnd
    have hNuv : ComputableInPolyTime encUV unaryUnit (fun w ↦ w.1.1.1.1) := hq.comp hNu
    have hu : ComputableInPolyTime encUV unaryUnit (fun w ↦ w.1.2) := hq.comp psnd
    have hbuv : ComputableInPolyTime encUV (id : List Bool → List Bool)
        (fun w ↦ SimpleGraph.encodeFinGraph w.1.1.1) := (hq.comp pfst).comp hbits
    exact (hNu.count_lt (pgetD hbuv (padd (pmul hu hNuv) hv))).of_eq fun _ ↦ rfl
  refine (hN.forall_lt (peq hdeg (pconst 3))).of_eq fun I ↦ ?_
  rw [isCubicFinGraph_eq_forall_count I.1]

/-- Total polynomial-time reduction map from `cubicVertexCoverLanguage` to `kipLanguage k`
for fixed `k : ℕ`, sending non-cubic inputs to the canonical no-instance
`kipReduction k ⟨graphToDualSetCover k4FinGraph, 2⟩`. -/
noncomputable def cubicVertexCoverToKIP (k : ℕ) (I : IndependentSetInstance) : KIPInstance :=
  if decide (IsCubicFinGraph I.1) then
    kipReduction k (cubicVertexCoverToThreeTwoSetCover I)
  else
    kipReduction k ⟨graphToDualSetCover k4FinGraph, 2⟩

/-- For every fixed `k : ℕ`, `cubicVertexCoverToKIP k` is computable in polynomial time from
`encodeIndependentSet` to `encodeKIPInstance`. -/
theorem computableInPolyTime_cubicVertexCoverToKIP (k : ℕ) :
    ComputableInPolyTime encodeIndependentSet encodeKIPInstance (cubicVertexCoverToKIP k) := by
  let d := k - 3
  have hN := computableInPolyTime_numVertices_independentSet
  have hτ := computableInPolyTime_target_independentSet
  have hE := poly_numEdges
  have hV := padd (pmul hN (pconst (d + 4))) (pmul hE (pconst (2 * d + 4)))
  have hV1 : ComputableInPolyTime (encodeProdList encodeIndependentSet unaryUnit) unaryUnit
      (fun p ↦ p.1.1.1 * (d + 4) + (graphEdgeList p.1.1).length * (2 * d + 4)) := pfst.comp hV
  have hadjBits := hV.build_flatMap_bool (hV1.build_bool_list (poly_kipDualAdj k))
  have hwtCell : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeIndependentSet unaryUnit) unaryUnit)
      (id : List Bool → List Bool)
      (fun q ↦ if kipDualAdj k q.1.1.1 q.1.2 q.2 then
        [true, true, false, false] else [false, false]) :=
    ComputableInPolyTime.ite (poly_kipDualAdj k)
      (pconst [true, true, false, false]) (pconst [false, false])
  have hwtList := hV.build_flatMap_bool (hV1.build_flatMap_bool hwtCell)
  have hexp := psub (padd (pmul (pconst 2) hE) hN) hτ
  have htarget := hexp.comp (computableInPolyTime_binaryPowConst (Nat.factorial (k + 1)))
  have hprod := (((hV.prodMk hadjBits).prodMk hwtList).prodMk htarget)
  let rawOf (K : KIPInstance) : ((ℕ × List Bool) × List Bool) × List Bool :=
    (((K.graph.numVerts, weightedDigraphAdjBits K.graph),
      encodeBinaryNatList (weightedDigraphWeightList K.graph)), encodeBinaryNat K.target)
  have hraw := ComputableInPolyTime.ite poly_isCubicFinGraph
    (ComputableInPolyTime.ite ((ple (pconst 1) hτ).and (ple hτ hN)) hprod
      (ComputableInPolyTime.ite (ple hN hτ)
        (pconst (rawOf (kipReduction k ⟨graphToDualSetCover k4FinGraph, 3⟩)))
        (pconst (rawOf (kipReduction k ⟨graphToDualSetCover k4FinGraph, 2⟩)))))
    (pconst (rawOf (kipReduction k ⟨graphToDualSetCover k4FinGraph, 2⟩)))
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hM := M.outputsFun I
  suffices heq :
      encodeProdList
        (encodeProdList
          (encodeProdList unaryUnit (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        (if decide (IsCubicFinGraph I.1) = true then
          if (decide (1 ≤ I.2) && decide (I.2 ≤ I.1.1)) = true then
            (((I.1.1 * (d + 4) + (graphEdgeList I.1).length * (2 * d + 4),
              (List.range (I.1.1 * (d + 4) + (graphEdgeList I.1).length * (2 * d + 4))).flatMap
                fun x ↦ (List.range (I.1.1 * (d + 4) +
                  (graphEdgeList I.1).length * (2 * d + 4))).map
                    fun y ↦ kipDualAdj k I.1 x y),
              (List.range (I.1.1 * (d + 4) + (graphEdgeList I.1).length * (2 * d + 4))).flatMap
                fun x ↦ (List.range (I.1.1 * (d + 4) +
                  (graphEdgeList I.1).length * (2 * d + 4))).flatMap
                    fun y ↦ if kipDualAdj k I.1 x y = true then
                      [true, true, false, false] else [false, false]),
              encodeBinaryNat ((Nat.factorial (k + 1)) ^
                (2 * (graphEdgeList I.1).length + I.1.1 - I.2)))
          else if decide (I.1.1 ≤ I.2) = true then
            rawOf (kipReduction k ⟨graphToDualSetCover k4FinGraph, 3⟩)
          else
            rawOf (kipReduction k ⟨graphToDualSetCover k4FinGraph, 2⟩)
        else
          rawOf (kipReduction k ⟨graphToDualSetCover k4FinGraph, 2⟩)) =
      encodeKIPInstance (cubicVertexCoverToKIP k I) by
    rw [← heq]
    exact hM
  have hraw_enc : ∀ K : KIPInstance,
      encodeProdList
        (encodeProdList
          (encodeProdList unaryUnit (id : List Bool → List Bool))
          (id : List Bool → List Bool))
        (id : List Bool → List Bool) (rawOf K) = encodeKIPInstance K := fun K ↦ by
    simp [rawOf, encodeKIPInstance_def, encodeWeightedFinDigraph_def, encodeProdList_apply]
  dsimp only [cubicVertexCoverToKIP]
  rw [cubicVertexCoverToThreeTwoSetCover_def]
  by_cases hG : IsCubicFinGraph I.1
  · simp only [hG, decide_true, ↓reduceIte]
    by_cases h1 : 1 ≤ I.2 ∧ I.2 ≤ I.1.1
    · simp only [h1.1, h1.2, and_self, decide_true, Bool.and_self, ↓reduceIte, ← hraw_enc]
      congr 1
      dsimp only [rawOf]
      have hfin : ∀ m : ℕ, (List.finRange m).map Fin.val = List.range m := fun m ↦
        List.ext_getElem (by simp) fun i hi _ ↦ by simp
      have hadj_eq : ∀ x y : Fin (kipNumVerts k ⟨graphToDualSetCover I.1, I.2⟩),
          kipDualAdj k I.1 x.1 y.1 =
            by
              classical
              exact decide
                ((kipReductionGraph k ⟨graphToDualSetCover I.1, I.2⟩).digraph.Adj x y) := by
        intro x y
        classical
        exact Bool.eq_iff_iff.mpr
          ((kipDualAdj_eq_true_iff k I.1 I.2 hG x y).trans decide_eq_true_iff.symm)
      ext1
      · ext1
        · ext1
          · rfl
          · rw [weightedDigraphAdjBits_def]
            dsimp only [kipReduction_def, kipReductionGraph_numVerts_eq,
              kipReductionGraph_digraph_eq]
            rw [← hfin _, List.flatMap_map]
            refine List.flatMap_congr fun x _ ↦ ?_
            rw [List.map_map]
            exact List.map_congr_left fun y _ ↦ hadj_eq x y
        · dsimp only
          have hflat : ∀ ds : List ℕ,
              encodeBinaryNatList ds =
                ds.flatMap fun w ↦ encodeBinaryNatToken (encodeBinaryNat w) :=
            fun ds ↦ encodeBinaryNatList_def ds
          rw [hflat, weightedDigraphWeightList_def]
          rw [show I.1.1 * (d + 4) + (graphEdgeList I.1).length * (2 * d + 4) =
              (kipReduction k (graphToDualSetCover I.1, I.2)).graph.numVerts from rfl,
            ← hfin ((kipReduction k (graphToDualSetCover I.1, I.2)).graph.numVerts),
            List.flatMap_map, List.flatMap_assoc]
          refine List.flatMap_congr fun x _ ↦ ?_
          rw [List.flatMap_map, List.flatMap_map]
          refine List.flatMap_congr fun y _ ↦ ?_
          dsimp only [Function.comp_apply, kipReduction_def, kipReductionGraph_numVerts_eq,
            kipReductionGraph_digraph_eq]
          have hw1 : (kipReductionGraph k (graphToDualSetCover I.1, I.2)).weight x y = 1 := rfl
          have hxy := kipDualAdj_eq_true_iff k I.1 I.2 hG x y
          by_cases hadj : (kipReductionDigraph k ⟨graphToDualSetCover I.1, I.2⟩).Adj x y
          · have hb : kipDualAdj k I.1 x.1 y.1 = true := hxy.mpr hadj
            simp [hb, hadj, hw1, encodeBinaryNatToken_def, encodeBinaryNat_def, Nat.one_bits]
          · have hb : kipDualAdj k I.1 x.1 y.1 = false :=
              Bool.eq_false_iff.mpr (fun ht ↦ hadj (hxy.mp ht))
            simp [hb, hadj, encodeBinaryNatToken_def, encodeBinaryNat_def]
      · rfl
    · by_cases h2 : I.1.1 ≤ I.2 <;> simp [h1, h2, hraw_enc]
  · simp [hG, hraw_enc]

/-- Polynomial-time many-one reduction from `cubicVertexCoverLanguage` to `kipLanguage k`
for every fixed `k ≥ 3`. -/
theorem polyTimeManyOneReducible_cubicVertexCover_kip {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeManyOneReducible encodeIndependentSet encodeKIPInstance
      cubicVertexCoverLanguage (kipLanguage k) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨cubicVertexCoverToKIP k, computableInPolyTime_cubicVertexCoverToKIP k, fun I ↦ ?_⟩
  dsimp only [cubicVertexCoverToKIP]
  split_ifs with hG
  · have hG' : IsCubicFinGraph I.1 := of_decide_eq_true hG
    exact (cubicVertexCoverToKIP_mem_iff hk hG').symm
  · have hG' : ¬ IsCubicFinGraph I.1 := by simpa using hG
    constructor
    · intro hI
      exact absurd hI.1 hG'
    · intro hkip
      exfalso
      have hno : kipReduction k (cubicVertexCoverToThreeTwoSetCover ⟨k4FinGraph, 2⟩) ∈
          kipLanguage k := by
        have h2 : cubicVertexCoverToThreeTwoSetCover ⟨k4FinGraph, 2⟩ =
            ⟨graphToDualSetCover k4FinGraph, 2⟩ := by
          rw [cubicVertexCoverToThreeTwoSetCover_def]; rfl
        rw [h2]; exact hkip
      exact k4_not_mem_cubicVertexCoverLanguage
        ((cubicVertexCoverToKIP_mem_iff hk isCubicFinGraph_k4FinGraph).mp hno)

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `kipLanguage k`
for every fixed `k ≥ 3`, chaining `polyTimeManyOneReducible_threeSAT_independentSet`,
`polyTimeManyOneReducible_independentSet_cubicVertexCover`, and
`polyTimeManyOneReducible_cubicVertexCover_kip`. -/
theorem polyTimeManyOneReducible_threeSAT_kip {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeManyOneReducible encodeThreeSAT encodeKIPInstance
      threeSATLanguage (kipLanguage k) :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    (polyTimeManyOneReducible_independentSet_cubicVertexCover.trans
      (polyTimeManyOneReducible_cubicVertexCover_kip hk))

/-- For every fixed `k ≥ 3`, the $k$-IP decision problem on directed acyclic graphs
is NP-hard. -/
theorem kipLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard encodeKIPInstance (kipLanguage k) :=
  IsNPHard.of_threeSAT_reducible (polyTimeManyOneReducible_threeSAT_kip hk)

end Papers.arxiv_2503_13398
