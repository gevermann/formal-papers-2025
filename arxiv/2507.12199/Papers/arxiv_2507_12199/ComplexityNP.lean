module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2507_12199.ComplexityBase

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$ Membership of the Token Meeting Problem Languages

Proves deterministic polynomial-time hardware connectivity (`inP_connectedTMP`) and unconditional
$\mathrm{NP}$ membership (`ptmpLanguage_inNP`, `stmpLanguage_inNP`,
`connectedPTMPLanguage_inNP`, `connectedSTMPLanguage_inNP`) for the four TMP decision languages
from `arXiv:2507.12199v1` under standard Lean axioms.

## Source correspondence

- PTMP/STMP $\mathrm{NP}$ membership (`content.tex` lines 609–619, 1279): `inP_connectedTMP`,
  `ptmpLanguage_inNP`, `stmpLanguage_inNP`, `connectedPTMPLanguage_inNP`,
  `connectedSTMPLanguage_inNP`.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

/-! ### Section 3: Deterministic Connectivity Test and $\mathrm{NP}$ Membership -/

section NPMembership

open Computability

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private theorem pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private theorem psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private theorem pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private theorem padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private theorem pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private theorem ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private theorem plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private theorem peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private theorem pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end PolyCombinators

private theorem getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj


private theorem count_range_eq_card_filter (n : ℕ) (g : ℕ → Bool) :
    ((List.range n).filter g).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ g u.1 = true)).card := by
  have hlen : ((List.finRange n).filter (fun u ↦ g u.1)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ g u.1 = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]; congr 1; ext x; simp
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hlen, hmap, List.filter_map, List.length_map]; rfl

private theorem count_range_mul (m k : ℕ) (g : ℕ → Bool) :
    ((List.range (m * k)).filter g).length =
      ∑ i : Fin m, ((List.range k).filter (fun j ↦ g (i.1 * k + j))).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_one_mul, List.range_add, List.filter_append, List.length_append, ih,
      List.filter_map, List.length_map, Fin.sum_univ_castSucc]; rfl

private theorem sum_card_list_eq_sum_fin {α : Type*} :
    ∀ (L : List (Finset α)), (L.map Finset.card).sum = ∑ s : Fin L.length, (L[s.1]).card
  | [] => by simp
  | M :: L' => by
    simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [sum_card_list_eq_sum_fin L']

private theorem card_filter_prod_eq_sum {n : ℕ} (P : Fin n × Fin n → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin n × Fin n)).filter P).card =
      ∑ u : Fin n, ((Finset.univ : Finset (Fin n)).filter fun v ↦ P (u, v)).card := by
  rw [← Fintype.card_subtype P]
  simp_rw [← Fintype.card_subtype]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def evalBitsMSB : List Bool → ℕ := List.foldl (fun a b ↦ 2 * a + if b then 1 else 0) 0

private theorem evalBitsMSB_append (L : List Bool) (b : Bool) :
    evalBitsMSB (L ++ [b]) = 2 * evalBitsMSB L + if b then 1 else 0 := by simp [evalBitsMSB]

private theorem evalBitsMSB_reverse_encodeBinaryNat (k : ℕ) :
    evalBitsMSB (encodeBinaryNat k).reverse = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [evalBitsMSB]
    · rw [encodeBinaryNat_def]; rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [Nat.bit0_bits m (by omega), List.reverse_cons, evalBitsMSB_append,
          ← encodeBinaryNat_def, ih m (by omega)]; simp
      · rw [Nat.bit1_bits m, List.reverse_cons, evalBitsMSB_append,
          ← encodeBinaryNat_def, ih m (by omega)]; simp

private def truncStep (p : (TMPDecisionInstance × ℕ) × List Bool) : List Bool :=
  let B := p.1.1.1.1.1 * p.1.1.1.1.1
  let raw := (p.2.length + p.2.length) +
    if (encodeBinaryNat p.1.1.2).reverse.getD p.1.2 false then 1 else 0
  List.replicate (if decide (B ≤ raw) then B else raw) true

private theorem min_eq_ite_decide (B raw : ℕ) :
    (if decide (B ≤ raw) then B else raw) = min B raw := by
  by_cases h : B ≤ raw
  · simp [h]
  · simp [h, Nat.le_of_not_ge]

private theorem truncStep_iter_length (I : TMPDecisionInstance) :
    ∀ j ≤ (encodeBinaryNat I.2).reverse.length,
      (iterUnary truncStep (fun _ ↦ []) I j).length =
        min (I.1.1.1 * I.1.1.1) (evalBitsMSB ((encodeBinaryNat I.2).reverse.take j))
  | 0, _ => by simp [evalBitsMSB]
  | j + 1, hj => by
    rw [iterUnary_succ]; dsimp only [truncStep]
    rw [min_eq_ite_decide, List.length_replicate, truncStep_iter_length I j (Nat.le_of_succ_le hj)]
    set L := (encodeBinaryNat I.2).reverse
    have hlt : j < L.length := Nat.lt_of_succ_le hj
    have htake : L.take (j + 1) = L.take j ++ [L[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    have hget : L.getD j false = L[j] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [htake, evalBitsMSB_append, hget]
    cases L[j] <;> simp <;> omega

private theorem computableInPolyTime_truncBudget :
    ComputableInPolyTime encodeTMPDecision unaryUnit
      (fun I ↦ min I.2 (I.1.1.1 * I.1.1.1)) := by
  have hEncTMP : encodeTMPDecision =
      encodeProdList encodeSubgraphIso encodeBinaryNat := funext encodeTMPDecision_def
  let enc1 := encodeProdList encodeTMPDecision unaryUnit
  let encS := encodeProdList enc1 (id : List Bool → List Bool)
  have hFstTMP : ComputableInPolyTime encodeTMPDecision encodeSubgraphIso Prod.fst := by
    rw [hEncTMP]; exact pfst
  have hSndTMP : ComputableInPolyTime encodeTMPDecision encodeBinaryNat Prod.snd := by
    rw [hEncTMP]; exact psnd
  have hbitsNat : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      encodeBinaryNat :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hkrev : ComputableInPolyTime encodeTMPDecision (id : List Bool → List Bool)
      (fun I ↦ (encodeBinaryNat I.2).reverse) :=
    (hSndTMP.comp hbitsNat).comp computableInPolyTime_list_reverse
  have hklen := hkrev.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hn1 : ComputableInPolyTime encodeTMPDecision unaryUnit (fun I ↦ I.1.1.1) :=
    hFstTMP.comp computableInPolyTime_numVertices1_subgraphIso
  have hI_s : ComputableInPolyTime encS encodeTMPDecision (fun p ↦ p.1.1) :=
    pfst.comp (pfst (ea := encodeTMPDecision) (eb := unaryUnit))
  have hB_s := pmul (hI_s.comp hn1) (hI_s.comp hn1)
  have hb_s := pgetD (hI_s.comp hkrev)
    (pfst.comp (psnd (ea := encodeTMPDecision) (eb := unaryUnit)))
  have hacc_s := (psnd (ea := enc1) (eb := (id : List Bool → List Bool))).comp
    (computableInPolyTime_length (id : List Bool → List Bool))
  have hraw_s := padd (padd hacc_s hacc_s) (ComputableInPolyTime.ite hb_s (pconst 1) (pconst 0))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) truncStep :=
    ((ComputableInPolyTime.ite (ple hB_s hraw_s) hB_s hraw_s).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hiter := hklen.iterate_unary (pconst []) hstep Polynomial.X fun I j _ ↦ by
    cases j with
    | zero => simp
    | succ j' =>
      rw [iterUnary_succ]; dsimp only [truncStep]
      rw [min_eq_ite_decide, List.length_replicate, Polynomial.eval_X, length_encodeTMPDecision]
      omega
  refine (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun I ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [truncStep_iter_length I _ le_rfl, List.take_length, evalBitsMSB_reverse_encodeBinaryNat,
    min_comm]

private theorem walk_unsnoc {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (W : G.Walk u v),
      W.length = 0 ∨ ∃ w, ∃ W' : G.Walk u w, G.Adj w v ∧ W.length = W'.length + 1
  | _, _, .nil => Or.inl rfl
  | a, _, .cons hab W' =>
    match W', walk_unsnoc W' with
    | .nil, _ => Or.inr ⟨a, .nil, hab, by simp⟩
    | .cons _ _, Or.inl h => by simp at h
    | .cons _ _, Or.inr ⟨w, W'', hw, hlen⟩ => Or.inr ⟨w, .cons hab W'', hw, by simp [hlen]⟩

private def reachInit (I : TMPDecisionInstance) : List Bool :=
  (List.range I.1.1.1).map fun v ↦ decide (v = 0)

private noncomputable def reachStep (p : (TMPDecisionInstance × ℕ) × List Bool) : List Bool :=
  let n := p.1.1.1.1.1
  (List.range n).map fun v ↦ p.2.getD v false || (List.range n).any fun u ↦
    p.2.getD u false && (SimpleGraph.encodeFinGraph p.1.1.1.1).getD (u * n + v) false

private theorem reachIter_getD_iff (I : TMPDecisionInstance) (hn : 1 ≤ I.1.1.1) :
    ∀ (j : ℕ) (v : Fin I.1.1.1),
      (iterUnary reachStep reachInit I j).getD v.1 false = true ↔
        ∃ W : I.1.1.2.Walk ⟨0, hn⟩ v, W.length ≤ j
  | 0, v => by
    rw [iterUnary_zero, reachInit, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.2]
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
    refine ⟨fun hv0 ↦ ?_, fun ⟨W, hW⟩ ↦ by cases W <;> simp at hW ⊢⟩
    have hv : v = ⟨0, hn⟩ := Fin.ext hv0
    subst hv; exact ⟨.nil, le_rfl⟩
  | j + 1, v => by
    rw [iterUnary_succ, reachStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range v.2]
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (hold | ⟨u, hu, hru, hadj_b⟩)
      · obtain ⟨W, hW⟩ := (reachIter_getD_iff I hn j v).mp hold; exact ⟨W, by omega⟩
      · obtain ⟨W, hW⟩ := (reachIter_getD_iff I hn j ⟨u, hu⟩).mp hru
        have hbit := encodeFinGraph_getD_entry I.1.1 ⟨u, hu⟩ v
        change (SimpleGraph.encodeFinGraph I.1.1).getD (u * I.1.1.1 + v.1) false = _ at hbit
        rw [hbit] at hadj_b; let _ := Classical.decRel I.1.1.2.Adj
        exact ⟨W.append (.cons (of_decide_eq_true hadj_b) .nil),
          by simp [Walk.length_append]; omega⟩
    · rintro ⟨W, hW⟩
      rcases walk_unsnoc W with h0 | ⟨w, W', hadj, hlen⟩
      · cases W with
        | nil => left; exact (reachIter_getD_iff I hn j _).mpr ⟨.nil, Nat.zero_le _⟩
        | cons _ _ => simp at h0
      · by_cases hle : W.length ≤ j
        · left; exact (reachIter_getD_iff I hn j v).mpr ⟨W, hle⟩
        · right; refine ⟨w.1, w.2, (reachIter_getD_iff I hn j w).mpr ⟨W', by omega⟩, ?_⟩
          have hbit := encodeFinGraph_getD_entry I.1.1 w v
          change (SimpleGraph.encodeFinGraph I.1.1).getD (w.1 * I.1.1.1 + v.1) false = _ at hbit
          rw [hbit]; let _ := Classical.decRel I.1.1.2.Adj; exact decide_eq_true hadj

/-- Equal-order hardware connectivity `{I | I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected}` belongs to
`InP encodeTMPDecision`. -/
theorem inP_connectedTMP :
    InP encodeTMPDecision {I : TMPDecisionInstance | I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected} := by
  let encS := encodeProdList (encodeProdList encodeTMPDecision unaryUnit)
    (id : List Bool → List Bool)
  let encS1 := encodeProdList encS unaryUnit
  let encS2 := encodeProdList encS1 unaryUnit
  have hEncTMP : encodeTMPDecision =
      encodeProdList encodeSubgraphIso encodeBinaryNat := funext encodeTMPDecision_def
  have hFstTMP : ComputableInPolyTime encodeTMPDecision encodeSubgraphIso Prod.fst := by
    rw [hEncTMP]; exact pfst
  have hHbits : ComputableInPolyTime encodeTMPDecision (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1.1) :=
    (hFstTMP.comp computableInPolyTime_fst_subgraphIso).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn1 : ComputableInPolyTime encodeTMPDecision unaryUnit (fun I ↦ I.1.1.1) :=
    hFstTMP.comp computableInPolyTime_numVertices1_subgraphIso
  have hn2 : ComputableInPolyTime encodeTMPDecision unaryUnit (fun I ↦ I.1.2.1) :=
    hFstTMP.comp computableInPolyTime_numVertices2_subgraphIso
  have hI_s2 : ComputableInPolyTime encS2 encodeTMPDecision (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hexStep := (((pfst.comp pfst).comp pfst).comp hn1).exists_lt
    ((pgetD ((pfst.comp pfst).comp psnd) psnd).and
      (pgetD (hI_s2.comp hHbits) (padd (pmul psnd (hI_s2.comp hn1)) (pfst.comp psnd))))
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) reachStep :=
    ((pfst.comp pfst).comp hn1).build_bool_list ((pgetD (pfst.comp psnd) psnd).or hexStep)
  have hinit : ComputableInPolyTime encodeTMPDecision (id : List Bool → List Bool) reachInit :=
    hn1.build_bool_list (peq psnd (pconst 0))
  have hreach := hn1.iterate_unary hinit hstep Polynomial.X fun I j _ ↦ by
    have hlen : (iterUnary reachStep reachInit I j).length = I.1.1.1 := by
      cases j <;> simp [reachInit, reachStep]
    rw [hlen, Polynomial.eval_X, length_encodeTMPDecision]
    rcases eq_or_ne I.1.1.1 0 with h0 | hpos
    · simp [h0]
    · nlinarith [Nat.pos_of_ne_zero hpos]
  have hdec := (peq hn1 hn2).and
    ((ple (pconst 1) hn1).and (hn1.forall_lt (pgetD (pfst.comp hreach) psnd)))
  have hP := InP.of_bool_computableInPolyTime _ hdec
  have heq : {I : TMPDecisionInstance |
      (decide (I.1.1.1 = I.1.2.1) && (decide (1 ≤ I.1.1.1) &&
        (List.range I.1.1.1).all fun v ↦
          (iterUnary reachStep reachInit I I.1.1.1).getD v false)) = true} =
      {I : TMPDecisionInstance | I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected} := by
    ext I; change (_ && (_ && _)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hn, hall⟩ ↦ ?_, fun hconn ↦ ?_⟩
    · have _ : Nonempty (Fin I.1.1.1) := ⟨⟨0, hn⟩⟩
      have h0 : ∀ v : Fin I.1.1.1, I.1.1.2.Reachable ⟨0, hn⟩ v := fun v ↦
        let ⟨W, _⟩ := (reachIter_getD_iff I hn I.1.1.1 v).mp (hall v.1 v.2); ⟨W⟩
      exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
    · obtain ⟨v₀⟩ := hconn.nonempty
      have hn : 1 ≤ I.1.1.1 := Nat.zero_lt_of_lt v₀.isLt
      refine ⟨hn, fun v hv ↦ (reachIter_getD_iff I hn I.1.1.1 ⟨v, hv⟩).mpr ?_⟩
      obtain ⟨W₀⟩ := hconn.preconnected ⟨0, hn⟩ ⟨v, hv⟩
      have hsup := W₀.toPath.2.support_nodup.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at hsup
      exact ⟨W₀.toPath.1, by omega⟩
  exact heq ▸ hP

private theorem card_orderedPairs_matching {n : ℕ} {H : SimpleGraph (Fin n)}
    {M : Finset (Sym2 (Fin n))} (hM : IsMatchingSet H M) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ s(p.1, p.2) ∈ M)).card =
      2 * M.card := by
  let fiber (e : Sym2 (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ s(p.1, p.2) = e
  have hbi : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ s(p.1, p.2) ∈ M) =
      M.biUnion fiber := by ext p; simp [fiber]
  have hdisj : (M : Set (Sym2 (Fin n))).PairwiseDisjoint fiber := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
  have htwo : ∀ e ∈ M, (fiber e).card = 2 := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
      have heq : fiber s(a, b) = {(a, b), (b, a)} := by ext ⟨x, y⟩; simp [fiber]
      rw [heq, Finset.card_pair (fun h ↦ hM.ne_of_mem he (Prod.mk.inj h).1)]
  rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul,
    mul_comm]

private theorem blockMatrix_getD {K n : ℕ} (P : Fin K → Fin n → Fin n → Bool)
    (k : Fin K) (i j : Fin n) :
    ((List.finRange K).flatMap fun k' ↦ (List.finRange n).flatMap fun i' ↦
      (List.finRange n).map fun j' ↦ P k' i' j').getD (k.1 * (n * n) + (i.1 * n + j.1)) false =
      P k i j := by
  have hij : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const (m := n * n)
    (fun _ ↦ by simp [List.length_flatMap, List.map_const']) _ k.1 (i.1 * n + j.1) hij]
  simp only [List.length_finRange, k.2, getElem?_pos, List.getElem_finRange, Option.bind_some]
  rw [getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ i.1 j.1 j.2]; simp [i.2, j.2]

private def certShapeOk (I : TMPDecisionInstance) (w : List Bool) : Bool :=
  let B := I.1.1.1 * I.1.1.1; let T := min I.2 B
  decide (I.1.1.1 = I.1.2.1) && decide (w.length = (T + 1) * B + T * B)

private def certPermsOk (I : TMPDecisionInstance) (w : List Bool) : Bool :=
  let n := I.1.1.1; let B := n * n; let T := min I.2 B
  (List.range (T + 1)).all fun t ↦
    ((List.range n).all fun p ↦
      decide (((List.range n).filter fun u ↦ w.getD (t * B + (p * n + u)) false).length = 1)) &&
    ((List.range n).all fun u ↦
      decide (((List.range n).filter fun p ↦ w.getD (t * B + (p * n + u)) false).length ≤ 1))

private noncomputable def certMatchOk (I : TMPDecisionInstance) (w : List Bool) : Bool :=
  let n := I.1.1.1; let B := n * n; let off := (min I.2 B + 1) * B
  (List.range (min I.2 B)).all fun s ↦ (List.range n).all fun u ↦
    ((List.range n).all fun v ↦
      (w.getD (off + (s * B + (u * n + v))) false ==
        w.getD (off + (s * B + (v * n + u))) false) &&
      (!w.getD (off + (s * B + (u * n + v))) false ||
        (SimpleGraph.encodeFinGraph I.1.1).getD (u * n + v) false)) &&
    decide (((List.range n).filter fun v ↦
      w.getD (off + (s * B + (u * n + v))) false).length ≤ 1)

private def certStepOk (I : TMPDecisionInstance) (w : List Bool) : Bool :=
  let n := I.1.1.1; let B := n * n; let off := (min I.2 B + 1) * B
  (List.range (min I.2 B)).all fun s ↦ (List.range n).all fun p ↦ (List.range n).all fun u ↦
    ((List.range n).all fun v ↦
      !(w.getD (s * B + (p * n + u)) false && w.getD (off + (s * B + (u * n + v))) false) ||
        w.getD ((s + 1) * B + (p * n + v)) false) &&
    (!(w.getD (s * B + (p * n + u)) false &&
        (List.range n).all fun v ↦ !w.getD (off + (s * B + (u * n + v))) false) ||
      w.getD ((s + 1) * B + (p * n + u)) false)

private noncomputable def certAdjOk (I : TMPDecisionInstance) (w : List Bool) : Bool :=
  let n := I.1.1.1; let B := n * n; let T := min I.2 B
  (List.range n).all fun p ↦ (List.range n).all fun q ↦
    !(SimpleGraph.encodeFinGraph I.1.2).getD (p * n + q) false ||
      (List.range (T + 1)).any fun t ↦ (List.range n).any fun u ↦ (List.range n).any fun v ↦
        w.getD (t * B + (p * n + u)) false && w.getD (t * B + (q * n + v)) false &&
          (SimpleGraph.encodeFinGraph I.1.1).getD (u * n + v) false

private noncomputable def ptmpValidCert (I : TMPDecisionInstance) (w : List Bool) : Bool :=
  certShapeOk I w && certPermsOk I w && certMatchOk I w && certStepOk I w && certAdjOk I w

private noncomputable def stmpValidCert (I : TMPDecisionInstance) (w : List Bool) : Bool :=
  let B := I.1.1.1 * I.1.1.1; let T := min I.2 B
  ptmpValidCert I w &&
    decide (((List.range (T * B)).filter fun idx ↦ w.getD ((T + 1) * B + idx) false).length ≤
      T + T)

private theorem computableInPolyTime_ptmpValidCert :
    ComputableInPolyTime (encodeProdList encodeTMPDecision (id : List Bool → List Bool))
      encodeBool (fun q ↦ ptmpValidCert q.1 q.2) := by
  let enc0 := encodeProdList encodeTMPDecision (id : List Bool → List Bool)
  let enc2 := encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  let enc5 := encodeProdList enc4 unaryUnit
  have hEncTMP : encodeTMPDecision =
      encodeProdList encodeSubgraphIso encodeBinaryNat := funext encodeTMPDecision_def
  have hFstTMP : ComputableInPolyTime encodeTMPDecision encodeSubgraphIso Prod.fst := by
    rw [hEncTMP]; exact pfst
  have hq1_0 : ComputableInPolyTime enc0 encodeTMPDecision Prod.fst := pfst
  have hq11_0 : ComputableInPolyTime enc0 encodeSubgraphIso (fun q ↦ q.1.1) :=
    hq1_0.comp hFstTMP
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hH0 := (hq11_0.comp computableInPolyTime_fst_subgraphIso).comp hbits0
  have hA0 := (hq11_0.comp computableInPolyTime_snd_subgraphIso).comp hbits0
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun q ↦ q.1.1.1.1) :=
    hq11_0.comp computableInPolyTime_numVertices1_subgraphIso
  have hn2_0 : ComputableInPolyTime enc0 unaryUnit (fun q ↦ q.1.1.2.1) :=
    hq11_0.comp computableInPolyTime_numVertices2_subgraphIso
  have hB0 := pmul hn0 hn0
  have hT0 : ComputableInPolyTime enc0 unaryUnit (fun q ↦ min q.1.2 (q.1.1.1.1 * q.1.1.1.1)) :=
    hq1_0.comp computableInPolyTime_truncBudget
  have hT1_0 := padd hT0 (pconst 1); have hoff0 := pmul hT1_0 hB0
  have hw0 : ComputableInPolyTime enc0 (id : List Bool → List Bool) Prod.snd := psnd
  have hShape := (peq hn0 hn2_0).and
    (peq (hw0.comp (computableInPolyTime_length _)) (padd hoff0 (pmul hT0 hB0)))
  have b2 : ComputableInPolyTime enc2 enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have b3 : ComputableInPolyTime enc3 enc0 (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have i3_1 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have i3_2 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have i3_3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.2) := psnd
  have hpermRow := pgetD (b3.comp hw0)
    (padd (pmul i3_1 (b3.comp hB0)) (padd (pmul i3_2 (b3.comp hn0)) i3_3))
  have hpermCol := pgetD (b3.comp hw0)
    (padd (pmul i3_1 (b3.comp hB0)) (padd (pmul i3_3 (b3.comp hn0)) i3_2))
  have hPerms := hT1_0.forall_lt
    (((pfst.comp hn0).forall_lt (peq ((b2.comp hn0).count_lt hpermRow) (pconst 1))).and
     ((pfst.comp hn0).forall_lt (ple ((b2.comp hn0).count_lt hpermCol) (pconst 1))))
  have hMuv3 := pgetD (b3.comp hw0)
    (padd (b3.comp hoff0) (padd (pmul i3_1 (b3.comp hB0)) (padd (pmul i3_2 (b3.comp hn0)) i3_3)))
  have hMvu3 := pgetD (b3.comp hw0)
    (padd (b3.comp hoff0) (padd (pmul i3_1 (b3.comp hB0)) (padd (pmul i3_3 (b3.comp hn0)) i3_2)))
  have hHuv3 := pgetD (b3.comp hH0) (padd (pmul i3_2 (b3.comp hn0)) i3_3)
  have hMatch := hT0.forall_lt ((pfst.comp hn0).forall_lt
    (((b2.comp hn0).forall_lt ((hMuv3.beq_bool hMvu3).and (hMuv3.not.or hHuv3))).and
     (ple ((b2.comp hn0).count_lt hMuv3) (pconst 1))))
  have b4 : ComputableInPolyTime enc4 enc0 (fun q ↦ q.1.1.1.1) := pfst.comp b3
  have i4_1 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.2) := pfst.comp i3_1
  have i4_2 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.2) := pfst.comp i3_2
  have i4_3 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have i4_4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.2) := psnd
  have hWspu4 := pgetD (b4.comp hw0)
    (padd (pmul i4_1 (b4.comp hB0)) (padd (pmul i4_2 (b4.comp hn0)) i4_3))
  have hMsuv4 := pgetD (b4.comp hw0)
    (padd (b4.comp hoff0) (padd (pmul i4_1 (b4.comp hB0)) (padd (pmul i4_3 (b4.comp hn0)) i4_4)))
  have hWs1pv4 := pgetD (b4.comp hw0)
    (padd (pmul (padd i4_1 (pconst 1)) (b4.comp hB0)) (padd (pmul i4_2 (b4.comp hn0)) i4_4))
  have hWs1pu3 := pgetD (b3.comp hw0)
    (padd (pmul (padd i3_1 (pconst 1)) (b3.comp hB0)) (padd (pmul i3_2 (b3.comp hn0)) i3_3))
  have hStep := hT0.forall_lt ((pfst.comp hn0).forall_lt
    ((b2.comp hn0).forall_lt (((b3.comp hn0).forall_lt ((hWspu4.and hMsuv4).not.or hWs1pv4)).and
      ((hpermRow.and ((b3.comp hn0).forall_lt hMsuv4.not)).not.or hWs1pu3))))
  have b5 : ComputableInPolyTime enc5 enc0 (fun q ↦ q.1.1.1.1.1) := pfst.comp b4
  have hWtpu5 := pgetD (b5.comp hw0)
    (padd (pmul (pfst.comp i4_3) (b5.comp hB0)) (padd (pmul (pfst.comp i4_1) (b5.comp hn0))
      (pfst.comp psnd)))
  have hWtqv5 := pgetD (b5.comp hw0)
    (padd (pmul (pfst.comp i4_3) (b5.comp hB0)) (padd (pmul (pfst.comp i4_2) (b5.comp hn0)) psnd))
  have hHuv5 := pgetD (b5.comp hH0) (padd (pmul (pfst.comp psnd) (b5.comp hn0)) psnd)
  have hexAdj2 := (b2.comp hT1_0).exists_lt ((b3.comp hn0).exists_lt
    ((b4.comp hn0).exists_lt ((hWtpu5.and hWtqv5).and hHuv5)))
  have hApq2 := pgetD (b2.comp hA0) (padd (pmul (pfst.comp psnd) (b2.comp hn0)) psnd)
  have hAdj := hn0.forall_lt ((pfst.comp hn0).forall_lt (hApq2.not.or hexAdj2))
  exact ((((hShape.and hPerms).and hMatch).and hStep).and hAdj).of_eq fun ⟨_, _⟩ ↦ rfl

private theorem computableInPolyTime_stmpValidCert :
    ComputableInPolyTime (encodeProdList encodeTMPDecision (id : List Bool → List Bool))
      encodeBool (fun q ↦ stmpValidCert q.1 q.2) := by
  let enc0 := encodeProdList encodeTMPDecision (id : List Bool → List Bool)
  have hEncTMP : encodeTMPDecision =
      encodeProdList encodeSubgraphIso encodeBinaryNat := funext encodeTMPDecision_def
  have hFstTMP : ComputableInPolyTime encodeTMPDecision encodeSubgraphIso Prod.fst := by
    rw [hEncTMP]; exact pfst
  have hq1_0 : ComputableInPolyTime enc0 encodeTMPDecision Prod.fst := pfst
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun q ↦ q.1.1.1.1) :=
    (hq1_0.comp hFstTMP).comp computableInPolyTime_numVertices1_subgraphIso
  have hB0 := pmul hn0 hn0
  have hT0 : ComputableInPolyTime enc0 unaryUnit (fun q ↦ min q.1.2 (q.1.1.1.1 * q.1.1.1.1)) :=
    hq1_0.comp computableInPolyTime_truncBudget
  have hoff0 := pmul (padd hT0 (pconst 1)) hB0
  have hcnt := (pmul hT0 hB0).count_lt
    (pgetD (pfst.comp psnd) (padd (pfst.comp hoff0) psnd))
  exact (computableInPolyTime_ptmpValidCert.and (ple hcnt (padd hT0 hT0))).of_eq fun ⟨_, _⟩ ↦ rfl

private theorem solution_to_cert {n k : ℕ} (H A : SimpleGraph (Fin n)) (S : Solution H A)
    (hT : S.numSteps = min k (n * n)) :
    ∃ w : List Bool,
      w.length ≤ (Polynomial.X ^ 2 + Polynomial.X).eval
        (encodeTMPDecision ((⟨n, H⟩, ⟨n, A⟩), k)).length ∧
      ptmpValidCert ((⟨n, H⟩, ⟨n, A⟩), k) w = true ∧
      ((List.range (min k (n * n) * (n * n))).filter fun idx ↦
        w.getD ((min k (n * n) + 1) * (n * n) + idx) false).length = 2 * S.numSwaps := by
  let T := min k (n * n); let B := n * n; let I : TMPDecisionInstance := ((⟨n, H⟩, ⟨n, A⟩), k)
  have hlenM : S.matchings.length = T := S.numSteps_def ▸ hT
  let f (t : Fin (T + 1)) : Fin n ≃ Fin n := stepBijection S.init S.matchings t.1
  let Mfn (s : Fin T) : Finset (Sym2 (Fin n)) := S.matchings[s.1]'(by omega)
  let wP := (List.finRange (T + 1)).flatMap fun t ↦ (List.finRange n).flatMap fun p ↦
    (List.finRange n).map fun u ↦ decide (f t p = u)
  let wM := (List.finRange T).flatMap fun s ↦ (List.finRange n).flatMap fun u ↦
    (List.finRange n).map fun v ↦ decide (s(u, v) ∈ Mfn s)
  have hwP_len : wP.length = (T + 1) * B := by simp [wP, B, List.length_flatMap, List.map_const']
  have hwM_len : wM.length = T * B := by simp [wM, B, List.length_flatMap, List.map_const']
  let w := wP ++ wM
  have hw_P : ∀ (t : Fin (T + 1)) (p u : Fin n),
      w.getD (t.1 * B + (p.1 * n + u.1)) false = decide (f t p = u) := fun t p u ↦ by
    have hpu : p.1 * n + u.1 < B := by dsimp only [B]; nlinarith [p.2, u.2]
    have hlt : t.1 * B + (p.1 * n + u.1) < wP.length := by
      rw [hwP_len]
      calc t.1 * B + (p.1 * n + u.1) < t.1 * B + B := by omega
        _ = (t.1 + 1) * B := by ring
        _ ≤ (T + 1) * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt t.2)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact blockMatrix_getD (fun t' p' u' ↦ decide (f t' p' = u')) t p u
  have hw_M : ∀ (s : Fin T) (u v : Fin n),
      w.getD ((T + 1) * B + (s.1 * B + (u.1 * n + v.1))) false = decide (s(u, v) ∈ Mfn s) :=
    fun s u v ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hwP_len]; omega),
        show (T + 1) * B + (s.1 * B + (u.1 * n + v.1)) - wP.length = s.1 * B + (u.1 * n + v.1) by
          rw [hwP_len]; omega, ← List.getD_eq_getElem?_getD]
      exact blockMatrix_getD (fun s' u' v' ↦ decide (s(u', v') ∈ Mfn s')) s u v
  refine ⟨w, ?_, ?_, ?_⟩
  · simp only [w, List.length_append, hwP_len, hwM_len, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, length_encodeTMPDecision]
    have hTB : T ≤ B := min_le_right k B
    dsimp only [B] at hTB ⊢; nlinarith
  · simp only [ptmpValidCert, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [certShapeOk, w, hwP_len, hwM_len, T, B]
    · simp only [certPermsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine fun t ht ↦ ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
      · rw [count_range_eq_card_filter]
        have hflt : (Finset.univ : Finset (Fin n)).filter
            (fun u ↦ w.getD (t * B + (p * n + u.1)) false = true) = {f ⟨t, ht⟩ ⟨p, hp⟩} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hw_P ⟨t, ht⟩ ⟨p, hp⟩ u, decide_eq_true_eq, eq_comm]
        rw [hflt, Finset.card_singleton]
      · rw [count_range_eq_card_filter]
        refine Finset.card_le_one.mpr fun p₁ h1 p₂ h2 ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [hw_P ⟨t, ht⟩ p₁ ⟨u, hu⟩, decide_eq_true_eq] at h1
        rw [hw_P ⟨t, ht⟩ p₂ ⟨u, hu⟩, decide_eq_true_eq] at h2
        exact (f ⟨t, ht⟩).injective (h1.trans h2.symm)
    · simp only [certMatchOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine fun s hs u hu ↦ ⟨fun v hv ↦ ⟨?_, ?_⟩, ?_⟩
      · rw [hw_M ⟨s, hs⟩ ⟨u, hu⟩ ⟨v, hv⟩, hw_M ⟨s, hs⟩ ⟨v, hv⟩ ⟨u, hu⟩, Sym2.eq_swap]
      · by_cases hmem : s((⟨u, hu⟩ : Fin n), ⟨v, hv⟩) ∈ Mfn ⟨s, hs⟩
        · right; have hbit := encodeFinGraph_getD_entry ⟨n, H⟩ ⟨u, hu⟩ ⟨v, hv⟩
          change (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD (u * n + v) false = _ at hbit
          rw [hbit]; let _ := Classical.decRel H.Adj
          exact decide_eq_true ((S.isMatching _ (List.getElem_mem _)).adj_of_mem hmem)
        · left; change w.getD ((T + 1) * B + (s * B + (u * n + v))) false = false
          rw [hw_M ⟨s, hs⟩ ⟨u, hu⟩ ⟨v, hv⟩]; exact decide_eq_false hmem
      · rw [count_range_eq_card_filter]
        refine Finset.card_le_one.mpr fun v₁ h1 v₂ h2 ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [hw_M ⟨s, hs⟩ ⟨u, hu⟩ v₁, decide_eq_true_eq] at h1
        rw [hw_M ⟨s, hs⟩ ⟨u, hu⟩ v₂, decide_eq_true_eq] at h2
        have hM := S.isMatching (Mfn ⟨s, hs⟩) (List.getElem_mem _)
        rw [← matchingPerm_apply_of_mem hM h1, matchingPerm_apply_of_mem hM h2]
    · simp only [certStepOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, List.all_eq_true, List.mem_range]
      refine fun s hs p hp u hu ↦ ⟨fun v hv ↦ ?_, ?_⟩
      · rw [hw_P ⟨s, by omega⟩ ⟨p, hp⟩ ⟨u, hu⟩, hw_M ⟨s, hs⟩ ⟨u, hu⟩ ⟨v, hv⟩,
          hw_P ⟨s + 1, by omega⟩ ⟨p, hp⟩ ⟨v, hv⟩]
        by_cases h1 : f ⟨s, by omega⟩ ⟨p, hp⟩ = ⟨u, hu⟩
        · by_cases h2 : s((⟨u, hu⟩ : Fin n), ⟨v, hv⟩) ∈ Mfn ⟨s, hs⟩
          · right; simp only [f, stepBijection_succ_of_lt _ _ (by omega : s < S.matchings.length),
              Equiv.trans_apply]
            change decide (matchingPerm (Mfn ⟨s, hs⟩) (f ⟨s, by omega⟩ ⟨p, hp⟩) = ⟨v, hv⟩) = true
            rw [h1, matchingPerm_apply_of_mem (S.isMatching _ (List.getElem_mem _)) h2]; simp
          · left; right; exact decide_eq_false h2
        · left; left; exact decide_eq_false h1
      · rw [hw_P ⟨s, by omega⟩ ⟨p, hp⟩ ⟨u, hu⟩, hw_P ⟨s + 1, by omega⟩ ⟨p, hp⟩ ⟨u, hu⟩]
        by_cases h1 : f ⟨s, by omega⟩ ⟨p, hp⟩ = ⟨u, hu⟩
        · by_cases h2 : ∀ v : Fin n, s((⟨u, hu⟩ : Fin n), v) ∉ Mfn ⟨s, hs⟩
          · right; simp only [f, stepBijection_succ_of_lt _ _ (by omega : s < S.matchings.length),
              Equiv.trans_apply]
            change decide (matchingPerm (Mfn ⟨s, hs⟩) (f ⟨s, by omega⟩ ⟨p, hp⟩) = ⟨u, hu⟩) = true
            rw [h1, matchingPerm_apply_of_not_mem (S.isMatching _ (List.getElem_mem _)) h2]; simp
          · push Not at h2; obtain ⟨v, hv⟩ := h2
            left; right; simp only [Bool.not_eq_true, List.all_eq_false, List.mem_range]
            exact ⟨v.1, v.2, by
              rw [show (min k (n * n) + 1) * (n * n) + (s * (n * n) + (u * n + v.1)) =
                  (T + 1) * B + (s * B + (u * n + v.1)) from rfl, hw_M ⟨s, hs⟩ ⟨u, hu⟩ v]
              simpa using hv⟩
        · left; left; exact decide_eq_false h1
    · simp only [certAdjOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
        List.all_eq_true, List.any_eq_true, List.mem_range]
      refine fun p hp q hq ↦ ?_
      by_cases hadjA : A.Adj ⟨p, hp⟩ ⟨q, hq⟩
      · right; obtain ⟨t, ht, hadjH⟩ := S.adj_cond hadjA
        have htT : t < T + 1 := by omega
        let u := f ⟨t, htT⟩ ⟨p, hp⟩; let v := f ⟨t, htT⟩ ⟨q, hq⟩
        refine ⟨t, htT, u.1, u.2, v.1, v.2, ⟨?_, ?_⟩, ?_⟩
        · change w.getD (t * B + (p * n + u.1)) false = true
          rw [hw_P ⟨t, htT⟩ ⟨p, hp⟩ u]; exact decide_eq_true rfl
        · change w.getD (t * B + (q * n + v.1)) false = true
          rw [hw_P ⟨t, htT⟩ ⟨q, hq⟩ v]; exact decide_eq_true rfl
        · have hbit := encodeFinGraph_getD_entry ⟨n, H⟩ u v
          change (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD (u.1 * n + v.1) false = _ at hbit
          rw [hbit]; let _ := Classical.decRel H.Adj; exact decide_eq_true hadjH
      · left; have hbit := encodeFinGraph_getD_entry ⟨n, A⟩ ⟨p, hp⟩ ⟨q, hq⟩
        change (SimpleGraph.encodeFinGraph ⟨n, A⟩).getD (p * n + q) false = _ at hbit
        rw [hbit]; let _ := Classical.decRel A.Adj; exact decide_eq_false hadjA
  · change ((List.range (T * B)).filter fun idx ↦ w.getD ((T + 1) * B + idx) false).length = _
    rw [count_range_mul T B]
    have hsum_s : ∀ s : Fin T,
        ((List.range B).filter fun j ↦ w.getD ((T + 1) * B + (s.1 * B + j)) false).length =
          2 * (Mfn s).card := fun s ↦ by
      classical
      rw [show B = n * n from rfl, count_range_mul n n,
        ← card_orderedPairs_matching (S.isMatching (Mfn s) (List.getElem_mem _)),
        card_filter_prod_eq_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [count_range_eq_card_filter]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change w.getD ((T + 1) * B + (s.1 * B + (u.1 * n + v.1))) false = true ↔ _
      rw [hw_M s u v, decide_eq_true_eq]
    rw [Finset.sum_congr rfl fun s _ ↦ hsum_s s, ← Finset.mul_sum, Solution.numSwaps_def,
      sum_card_list_eq_sum_fin]
    congr 1
    exact (Finset.sum_equiv (finCongr hlenM.symm) (fun _ ↦ by simp) (fun _ _ ↦ rfl))

private theorem cert_to_solution (I : TMPDecisionInstance) (w : List Bool)
    (hv : ptmpValidCert I w = true) :
    I.1.1.1 = I.1.2.1 ∧
      ∃ S : Solution I.1.1.2 I.1.2.2,
        S.numSteps = min I.2 (I.1.1.1 * I.1.1.1) ∧
        2 * S.numSwaps =
          ((List.range (min I.2 (I.1.1.1 * I.1.1.1) * (I.1.1.1 * I.1.1.1))).filter fun idx ↦
            w.getD
              ((min I.2 (I.1.1.1 * I.1.1.1) + 1) * (I.1.1.1 * I.1.1.1) + idx) false).length := by
  rcases I with ⟨⟨⟨n, H⟩, ⟨n₂, A⟩⟩, k⟩
  simp only [ptmpValidCert, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨hsh, hpm⟩, hmt⟩, hst⟩, had⟩
  simp only [certShapeOk, Bool.and_eq_true, decide_eq_true_eq] at hsh
  have hn_eq : n = n₂ := hsh.1
  subst hn_eq
  simp only [certPermsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hpm
  simp only [certMatchOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hmt
  simp only [certStepOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, List.all_eq_true, List.mem_range] at hst
  simp only [certAdjOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_range] at had
  let B := n * n; let T := min k B; let off := (T + 1) * B
  have hex_u : ∀ (t : Fin (T + 1)) (p : Fin n),
      ∃ u : Fin n, w.getD (t.1 * B + (p.1 * n + u.1)) false = true := fun t p ↦ by
    have hrow := (hpm t.1 t.2).1 p.1 p.2
    rw [count_range_eq_card_filter] at hrow
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hrow.symm ▸ Nat.zero_lt_one)
    exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  let f_fn (t : Fin (T + 1)) (p : Fin n) : Fin n := Classical.choose (hex_u t p)
  have hf_fn : ∀ t p, w.getD (t.1 * B + (p.1 * n + (f_fn t p).1)) false = true :=
    fun t p ↦ Classical.choose_spec (hex_u t p)
  have hf_uniq : ∀ (t : Fin (T + 1)) (p u : Fin n),
      w.getD (t.1 * B + (p.1 * n + u.1)) false = true → u = f_fn t p := fun t p u hu ↦ by
    have hrow := (hpm t.1 t.2).1 p.1 p.2
    rw [count_range_eq_card_filter] at hrow
    exact Finset.card_le_one.mp hrow.le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      (f_fn t p) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_fn t p⟩)
  have hf_inj : ∀ t, Function.Injective (f_fn t) := fun t p₁ p₂ heq ↦ by
    have hcol := (hpm t.1 t.2).2 (f_fn t p₁).1 (f_fn t p₁).2
    rw [count_range_eq_card_filter] at hcol
    exact Finset.card_le_one.mp hcol p₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_fn t p₁⟩)
      p₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hf_fn t p₂⟩)
  let e (t : Fin (T + 1)) : Fin n ≃ Fin n :=
    Equiv.ofBijective (f_fn t) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_inj t, rfl⟩)
  let b_fn (s : Fin T) (u v : Fin n) : Bool := w.getD (off + (s.1 * B + (u.1 * n + v.1))) false
  have hsym : ∀ s u v, b_fn s u v = b_fn s v u := fun s u v ↦ ((hmt s.1 s.2 u.1 u.2).1 v.1 v.2).1
  let Mfn (s : Fin T) : Finset (Sym2 (Fin n)) :=
    Finset.univ.filter fun pair ↦ Sym2.lift ⟨b_fn s, hsym s⟩ pair = true
  have hmem_M : ∀ s u v, s(u, v) ∈ Mfn s ↔ b_fn s u v = true := fun s u v ↦ by simp [Mfn]
  have hM_valid : ∀ s : Fin T, IsMatchingSet H (Mfn s) := fun s ↦ by
    rw [isMatchingSet_iff]
    refine ⟨fun pair hpair ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu₁ hu₂ ↦ ?_⟩
    · induction pair using Sym2.ind with | _ u v =>
        have hb : b_fn s u v = true := (hmem_M s u v).mp hpair
        rcases ((hmt s.1 s.2 u.1 u.2).1 v.1 v.2).2 with hfalse | hHbit
        · exact Bool.noConfusion (hfalse.symm.trans hb)
        · have hbit := encodeFinGraph_getD_entry ⟨n, H⟩ u v
          change (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD (u.1 * n + v.1) false = _ at hbit
          rw [hbit] at hHbit; let _ := Classical.decRel H.Adj
          exact H.mem_edgeSet.mpr (of_decide_eq_true hHbit)
    · obtain ⟨v₁, rfl⟩ : ∃ v₁, e₁ = s(u, v₁) := by
        induction e₁ using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp hu₁ with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      obtain ⟨v₂, rfl⟩ : ∃ v₂, e₂ = s(u, v₂) := by
        induction e₂ using Sym2.ind with | _ a b =>
          rcases Sym2.mem_iff.mp hu₂ with rfl | rfl
          · exact ⟨b, rfl⟩
          · exact ⟨a, Sym2.eq_swap⟩
      have hdeg := (hmt s.1 s.2 u.1 u.2).2
      rw [count_range_eq_card_filter] at hdeg
      have hv12 : v₁ = v₂ := Finset.card_le_one.mp hdeg
        v₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_M s u v₁).mp he₁⟩)
        v₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_M s u v₂).mp he₂⟩)
      exact hne (hv12 ▸ rfl)
  let ms : List (Finset (Sym2 (Fin n))) := (List.finRange T).map Mfn
  have hms_len : ms.length = T := by simp [ms]
  have hbij_eq : ∀ (t : ℕ) (ht : t ≤ T),
      stepBijection (e ⟨0, Nat.zero_lt_succ T⟩) ms t = e ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ s ih =>
      intro hs1
      have hsT : s < T := Nat.lt_of_succ_le hs1
      rw [stepBijection_succ_of_lt _ _ (hms_len ▸ hsT), ih (Nat.le_of_lt hsT)]
      have hms_get : ms[s]'(hms_len ▸ hsT) = Mfn ⟨s, hsT⟩ := by simp [ms]
      rw [hms_get]; ext p; simp only [Equiv.trans_apply]
      let u := e ⟨s, Nat.lt_succ_of_le (Nat.le_of_lt hsT)⟩ p
      have hu_w : w.getD (s * B + (p.1 * n + u.1)) false = true := hf_fn ⟨s, _⟩ p
      by_cases hex_v : ∃ v : Fin n, b_fn ⟨s, hsT⟩ u v = true
      · obtain ⟨v, hv⟩ := hex_v
        rw [matchingPerm_apply_of_mem (hM_valid ⟨s, hsT⟩) ((hmem_M ⟨s, hsT⟩ u v).mpr hv)]
        rcases (hst s hsT p.1 p.2 u.1 u.2).1 v.1 v.2 with (hfalse | hfalse) | hnext
        · exact Bool.noConfusion (hfalse.symm.trans hu_w)
        · exact Bool.noConfusion (hfalse.symm.trans hv)
        · exact congrArg Fin.val (hf_uniq ⟨s + 1, Nat.lt_succ_of_le hs1⟩ p v hnext)
      · push Not at hex_v
        have hnot_M : ∀ v, s(u, v) ∉ Mfn ⟨s, hsT⟩ := fun v hmem ↦
          Bool.noConfusion (((hmem_M ⟨s, hsT⟩ u v).mp hmem).symm.trans
            (Bool.eq_false_iff.mpr (hex_v v)))
        rw [matchingPerm_apply_of_not_mem (hM_valid ⟨s, hsT⟩) hnot_M]
        rcases (hst s hsT p.1 p.2 u.1 u.2).2 with (hfalse | hfalse) | hnext
        · exact Bool.noConfusion (hfalse.symm.trans hu_w)
        · exfalso
          have hall_true : ((List.range n).all fun v ↦
              !w.getD (off + (s * B + (u.1 * n + v))) false) = true :=
            List.all_eq_true.mpr fun v hv ↦ by
              change !b_fn ⟨s, hsT⟩ u ⟨v, List.mem_range.mp hv⟩ = true
              rw [Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr (hex_v ⟨v, List.mem_range.mp hv⟩)
          exact Bool.noConfusion (hfalse.symm.trans hall_true)
        · exact congrArg Fin.val (hf_uniq ⟨s + 1, Nat.lt_succ_of_le hs1⟩ p u hnext)
  let S : Solution H A :=
    { init := e ⟨0, Nat.zero_lt_succ T⟩
      matchings := ms
      isMatching := fun M hM ↦ by
        rcases List.mem_map.mp hM with ⟨s, _, rfl⟩; exact hM_valid s
      adj_cond := fun p q hpq ↦ by
        have hbitA := encodeFinGraph_getD_entry ⟨n, A⟩ p q
        change (SimpleGraph.encodeFinGraph ⟨n, A⟩).getD (p.1 * n + q.1) false = _ at hbitA
        let _ := Classical.decRel A.Adj
        have hA_true : (SimpleGraph.encodeFinGraph ⟨n, A⟩).getD (p.1 * n + q.1) false = true :=
          hbitA.trans (decide_eq_true hpq)
        rcases had p.1 p.2 q.1 q.2 with hfalse | ⟨t, htT, u, hu, v, hv, ⟨hw_pu, hw_qv⟩, hH_uv⟩
        · exact Bool.noConfusion (hfalse.symm.trans hA_true)
        · have ht_le : t ≤ T := Nat.le_of_lt_succ htT
          refine ⟨t, hms_len ▸ ht_le, ?_⟩
          rw [hbij_eq t ht_le]
          have hpu := hf_uniq ⟨t, htT⟩ p ⟨u, hu⟩ hw_pu
          have hqv := hf_uniq ⟨t, htT⟩ q ⟨v, hv⟩ hw_qv
          have hbitH := encodeFinGraph_getD_entry ⟨n, H⟩ ⟨u, hu⟩ ⟨v, hv⟩
          change (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD (u * n + v) false = _ at hbitH
          rw [hbitH] at hH_uv; let _ := Classical.decRel H.Adj
          change H.Adj (f_fn ⟨t, htT⟩ p) (f_fn ⟨t, htT⟩ q)
          rw [← hpu, ← hqv]; exact of_decide_eq_true hH_uv }
  refine ⟨rfl, S, by rw [Solution.numSteps_mk, hms_len], ?_⟩
  change 2 * S.numSwaps =
    ((List.range (T * B)).filter fun idx ↦ w.getD (off + idx) false).length
  rw [count_range_mul T B]
  have hsum_s : ∀ s : Fin T,
      ((List.range B).filter fun j ↦ w.getD (off + (s.1 * B + j)) false).length =
        2 * (Mfn s).card := fun s ↦ by
    classical
    rw [show B = n * n from rfl, count_range_mul n n,
      ← card_orderedPairs_matching (hM_valid s), card_filter_prod_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [count_range_eq_card_filter]; congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem_M s u v |>.symm
  rw [Finset.sum_congr rfl fun s _ ↦ hsum_s s, ← Finset.mul_sum, Solution.numSwaps_def,
    sum_card_list_eq_sum_fin]
  congr 1
  exact Finset.sum_equiv (finCongr hms_len) (fun _ ↦ by simp)
    (fun _ _ ↦ by dsimp only [S, ms]; simp; rfl)

/-- `ptmpLanguage` belongs unconditionally to `Computability.InNP encodeTMPDecision`. -/
theorem ptmpLanguage_inNP : InNP encodeTMPDecision ptmpLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2 + Polynomial.X, _, computableInPolyTime_ptmpValidCert,
    fun I ↦ ⟨fun hI ↦ ?_, fun ⟨w, _, hv⟩ ↦ ?_⟩⟩
  · rcases I with ⟨⟨⟨n, H⟩, ⟨n₂, A⟩⟩, k⟩
    obtain ⟨hn, hle⟩ := mem_ptmpLanguage_iff.mp hI
    dsimp only at hn hle; subst hn
    obtain ⟨S, hT⟩ := (minSteps_le_iff_exists_eq_min H A k).mp hle
    obtain ⟨w, hw_len, hv, _⟩ := solution_to_cert H A S hT
    exact ⟨w, hw_len, hv⟩
  · obtain ⟨hcard, S, hT, _⟩ := cert_to_solution I w hv
    exact mem_ptmpLanguage_iff.mpr
      ⟨hcard, S.minSteps_le.trans (Nat.cast_le.mpr (hT.le.trans (min_le_left _ _)))⟩

/-- `stmpLanguage` belongs unconditionally to `Computability.InNP encodeTMPDecision`. -/
theorem stmpLanguage_inNP : InNP encodeTMPDecision stmpLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2 + Polynomial.X, _, computableInPolyTime_stmpValidCert,
    fun I ↦ ⟨fun hI ↦ ?_, fun ⟨w, _, hv⟩ ↦ ?_⟩⟩
  · rcases I with ⟨⟨⟨n, H⟩, ⟨n₂, A⟩⟩, k⟩
    obtain ⟨hn, hle⟩ := mem_stmpLanguage_iff.mp hI
    dsimp only at hn hle; subst hn
    obtain ⟨S, hT, hsw⟩ := (minSwaps_le_iff_exists_eq_min H A k).mp hle
    obtain ⟨w, hw_len, hv, hcnt⟩ := solution_to_cert H A S hT
    refine ⟨w, hw_len, Bool.and_eq_true_iff.mpr ⟨hv, decide_eq_true ?_⟩⟩
    dsimp only at *; omega
  · simp only [stmpValidCert, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hcard, S, _, hcnt⟩ := cert_to_solution I w hv.1
    dsimp only at *
    have hsw : S.numSwaps ≤ min I.2 (I.1.1.1 * I.1.1.1) := by omega
    exact mem_stmpLanguage_iff.mpr
      ⟨hcard, S.minSwaps_le.trans (Nat.cast_le.mpr (hsw.trans (min_le_left _ _)))⟩

/-- `connectedPTMPLanguage` belongs unconditionally to `Computability.InNP encodeTMPDecision`. -/
theorem connectedPTMPLanguage_inNP : InNP encodeTMPDecision connectedPTMPLanguage := by
  have heq : connectedPTMPLanguage =
      ptmpLanguage ∩ {I : TMPDecisionInstance | I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected} := by
    ext I; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_connectedPTMPLanguage_iff,
      mem_ptmpLanguage_iff]
    tauto
  exact heq ▸ ptmpLanguage_inNP.inter_inP inP_connectedTMP

/-- `connectedSTMPLanguage` belongs unconditionally to `Computability.InNP encodeTMPDecision`. -/
theorem connectedSTMPLanguage_inNP : InNP encodeTMPDecision connectedSTMPLanguage := by
  have heq : connectedSTMPLanguage =
      stmpLanguage ∩ {I : TMPDecisionInstance | I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected} := by
    ext I; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_connectedSTMPLanguage_iff,
      mem_stmpLanguage_iff]
    tauto
  exact heq ▸ stmpLanguage_inNP.inter_inP inP_connectedTMP

end NPMembership

end Papers.arxiv_2507_12199
