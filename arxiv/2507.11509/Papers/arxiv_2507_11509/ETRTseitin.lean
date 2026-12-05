module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.ETRTseitinDefs
import CslibFrontier.Logics.RealArithmetic.TermTokenDecoding
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage A Tseitin Completeness and Well-Formedness for `ETR`

Constructs the forward real witness `etrWitness`, proves well-formedness (`etrToElemEqs_wellFormed`)
with coefficients bounded by `2` and variable indices below `etrNumVars word`, and establishes the
Stage A equivalence `etrToElemEqs_iff`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.Complexity Cslib.Logic.RealArithmetic

/-! ### Stage A Forward Witness Construction -/

private noncomputable def termEvalList {n : ℕ} (x : Fin n → ℝ) : Term n → List ℝ
  | .const z => [(z : ℝ)]
  | .var k => [x k]
  | .add l r => (l.eval x + r.eval x) :: (termEvalList x l ++ termEvalList x r)
  | .mul l r => (l.eval x * r.eval x) :: (termEvalList x l ++ termEvalList x r)

private theorem termEvalList_length {n : ℕ} (x : Fin n → ℝ) (t : Term n) :
    (termEvalList x t).length = (encTerm_tokens n t).length := by
  induction t with
  | const _ | var _ => rfl
  | add l r ihl ihr | mul l r ihl ihr =>
    simp [termEvalList, encTerm_tokens, ihl, ihr]

private theorem termEvalList_head {n : ℕ} (x : Fin n → ℝ) (t : Term n) :
    (termEvalList x t).getD 0 0 = t.eval x := by
  cases t <;> rfl

private noncomputable def gateSlotVec (b : Bool) (s2 s3 s4 s5 s6 s7 s8 : ℝ) (slot : ℕ) : ℝ :=
  match slot with
  | 0 => if b then 1 else 0
  | 1 => if b then 0 else 1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6
  | 7 => s7
  | 8 => s8
  | _ => 0

private noncomputable def formulaGateList {n : ℕ} (x : Fin n → ℝ) :
    Formula n → List (ℕ → ℝ) := by
  classical
  intro p
  match p with
  | .false => exact [gateSlotVec false 0 0 0 0 0 0 0]
  | .eqZero t =>
    let v := t.eval x
    exact [if v = 0 then gateSlotVec true 0 0 (-1) 0 0 0 0
      else gateSlotVec false v⁻¹ 1 0 0 0 0 0]
  | .ltZero t =>
    let v := t.eval x
    exact [if v < 0 then
      let s := Real.sqrt (-1 / v)
      gateSlotVec true s (-1 / v) (-1) 0 0 0 v
    else
      let r := Real.sqrt v
      gateSlotVec false 0 0 0 1 r v 0]
  | .not q =>
    exact gateSlotVec (decide (x ∉ q.solutionSet)) 0 0 0 0 0 0 0 :: formulaGateList x q
  | .and l r =>
    exact gateSlotVec (decide (x ∈ l.solutionSet ∧ x ∈ r.solutionSet)) 0 0 0 0 0 0 0 ::
      (formulaGateList x l ++ formulaGateList x r)
  | .or l r =>
    let bl : ℝ := if x ∈ l.solutionSet then 1 else 0
    let br : ℝ := if x ∈ r.solutionSet then 1 else 0
    exact gateSlotVec (decide (x ∈ l.solutionSet ∨ x ∈ r.solutionSet)) (bl * br) (bl + br)
      0 0 0 0 0 :: (formulaGateList x l ++ formulaGateList x r)

private theorem formulaGateList_length {n : ℕ} (x : Fin n → ℝ) (p : Formula n) :
    (formulaGateList x p).length = (encFormula_tokens n p).length := by
  induction p with
  | false | eqZero _ | ltZero _ => simp [formulaGateList, encFormula_tokens]
  | not q ih => simp [formulaGateList, encFormula_tokens, ih]
  | and l r ihl ihr | or l r ihl ihr => simp [formulaGateList, encFormula_tokens, ihl, ihr]

private theorem formulaGateList_head_zero {n : ℕ} (x : Fin n → ℝ) (p : Formula n) :
    (formulaGateList x p).getD 0 (fun _ => 0) 0 =
      @ite ℝ (x ∈ p.solutionSet) (Classical.propDecidable _) 1 0 := by
  classical
  cases p with
  | false => simp [formulaGateList, gateSlotVec, Formula.solutionSet]
  | eqZero t =>
    simp only [formulaGateList, Formula.solutionSet, Set.mem_ofPred_eq]
    by_cases hv : t.eval x = 0 <;> simp [hv, gateSlotVec]
  | ltZero t =>
    simp only [formulaGateList, Formula.solutionSet, Set.mem_ofPred_eq]
    by_cases hv : t.eval x < 0 <;> simp [hv, gateSlotVec]
  | not q =>
    simp only [formulaGateList, Formula.solutionSet, Set.mem_compl_iff]
    by_cases hq : x ∈ q.solutionSet <;> simp [hq, gateSlotVec]
  | and l r =>
    simp only [formulaGateList, Formula.solutionSet, Set.mem_inter_iff]
    by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
      simp [hl, hr, gateSlotVec]
  | or l r =>
    simp only [formulaGateList, Formula.solutionSet, Set.mem_union]
    by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
      simp [hl, hr, gateSlotVec]

private noncomputable def etrWitness (word : List Bool) (x : Fin word.length → ℝ) (idx : ℕ) : ℝ :=
  let B := etrBlock word
  let p := Formula.ofWord word
  if h1 : idx < word.length then x ⟨idx, h1⟩
  else if idx < B + 1 then 0
  else if idx < 11 * B + 1 then
    let off := idx - (B + 1)
    let g := off / 10
    let slot := off % 10
    (formulaGateList x p).getD g (fun _ => 0) slot
  else if idx < 11 * B + 1 + B * B then
    let off := idx - (11 * B + 1)
    let g := off / B
    let t := off % B
    (termEvalList x (formulaWordGateTerm word g)).getD t 0
  else
    let off := idx - (11 * B + 1 + B * B)
    let gt := off / (B + 1)
    let k := off % (B + 1)
    let g := gt / B
    let t := gt % B
    match (termWordTokens (formulaWordGateTermWord word g)).getD t (.inl 0) with
    | .inl z => (bitsVal (z.natAbs.bits.drop k) : ℝ)
    | _ => 0

private theorem etrWitness_x (word : List Bool) (x : Fin word.length → ℝ) (k : Fin word.length) :
    etrWitness word x k.1 = x k := by
  unfold etrWitness; simp [k.2]

private theorem etrWitness_z0 (word : List Bool) (x : Fin word.length → ℝ) :
    etrWitness word x (varZ0 (etrBlock word)) = 0 := by
  unfold etrWitness; simp only [varZ0_eq, etrBlock_eq]; simp

private theorem etrWitness_gate {word : List Bool} (x : Fin word.length → ℝ)
    {g slot : ℕ} (hg : g < etrBlock word) (hs : slot < 10) :
    etrWitness word x (varGate (etrBlock word) g slot) =
      (formulaGateList x (Formula.ofWord word)).getD g (fun _ => 0) slot := by
  rw [varGate_eq]
  unfold etrWitness
  set B := etrBlock word
  have hB : B = word.length + 1 := etrBlock_eq word
  have h1 : ¬ (B + 1 + 10 * g + slot < word.length) := by omega
  have h2 : ¬ (B + 1 + 10 * g + slot < B + 1) := by omega
  have h3 : B + 1 + 10 * g + slot < 11 * B + 1 := by omega
  simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
  have hsub : B + 1 + 10 * g + slot - (B + 1) = 10 * g + slot := by omega
  rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

private theorem etrWitness_term {word : List Bool} (x : Fin word.length → ℝ)
    {g t : ℕ} (hg : g < etrBlock word) (ht : t < etrBlock word) :
    etrWitness word x (varTerm (etrBlock word) g t) =
      (termEvalList x (formulaWordGateTerm word g)).getD t 0 := by
  rw [varTerm_eq]
  unfold etrWitness
  set B := etrBlock word
  have hB : B = word.length + 1 := etrBlock_eq word
  have hBpos : 0 < B := by omega
  have hgt : g * B + t < B * B := by
    calc g * B + t < g * B + B := Nat.add_lt_add_left ht _
      _ = (g + 1) * B := by ring
      _ ≤ B * B := Nat.mul_le_mul_right _ hg
  have h1 : ¬ (11 * B + 1 + g * B + t < word.length) := by omega
  have h2 : ¬ (11 * B + 1 + g * B + t < B + 1) := by omega
  have h3 : ¬ (11 * B + 1 + g * B + t < 11 * B + 1) := by omega
  have h4 : 11 * B + 1 + g * B + t < 11 * B + 1 + B * B := by omega
  simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
  have hsub : 11 * B + 1 + g * B + t - (11 * B + 1) = t + g * B := by omega
  rw [hsub, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt ht, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

private theorem etrWitness_horner {word : List Bool} (x : Fin word.length → ℝ)
    {g t k : ℕ} (_hg : g < etrBlock word) (ht : t < etrBlock word) (hk : k ≤ etrBlock word) :
    etrWitness word x (varHorner (etrBlock word) g t k) =
      match (termWordTokens (formulaWordGateTermWord word g)).getD t (.inl 0) with
      | .inl z => (bitsVal (z.natAbs.bits.drop k) : ℝ)
      | _ => 0 := by
  rw [varHorner_eq]
  unfold etrWitness
  set B := etrBlock word
  have hB : B = word.length + 1 := etrBlock_eq word
  have hBpos : 0 < B := by omega
  have hB1pos : 0 < B + 1 := by omega
  have h1 : ¬ (11 * B + 1 + B * B + (g * B + t) * (B + 1) + k < word.length) := by omega
  have h2 : ¬ (11 * B + 1 + B * B + (g * B + t) * (B + 1) + k < B + 1) := by omega
  have h3 : ¬ (11 * B + 1 + B * B + (g * B + t) * (B + 1) + k < 11 * B + 1) := by omega
  have h4 : ¬ (11 * B + 1 + B * B + (g * B + t) * (B + 1) + k < 11 * B + 1 + B * B) := by omega
  simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
  have hsub : 11 * B + 1 + B * B + (g * B + t) * (B + 1) + k - (11 * B + 1 + B * B) =
      k + (g * B + t) * (B + 1) := by omega
  rw [hsub, Nat.add_mul_div_right _ _ hB1pos, Nat.div_eq_of_lt (by omega : k < B + 1), Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : k < B + 1)]
  rw [Nat.add_comm (g * B) t, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt ht, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

private theorem etrWitness_termEqs {word : List Bool} (x : Fin word.length → ℝ)
    {g : ℕ} (hg : g < etrBlock word) {t0 : Term word.length}
    (htw : formulaWordGateTermWord word g = encTerm word.length t0)
    (hlen : (encTerm word.length t0).length < etrBlock word) :
    ∀ t < (termWordTokens (encTerm word.length t0)).length,
      ∀ eq ∈ termNodeEqs (etrBlock word) g (encTerm word.length t0) t,
        eq.eval (etrWitness word x) = 0 := by
  let tw := encTerm word.length t0
  have htw' : formulaWordGateTermWord word g = tw := htw
  have htgt : formulaWordGateTerm word g = t0 :=
    (encTerm word.length).injective ((encTerm_formulaWordGateTerm word g).trans htw)
  have htoklen : (termWordTokens tw).length < etrBlock word :=
    (termWordTokens_length_le tw).trans_lt hlen
  have hsub : ∀ (u : Term word.length) (before after : List TermToken)
      (vsBefore vsAfter : List ℝ),
      termWordTokens tw = before ++ ((encTerm_tokens word.length u).map TermToken.ofFin ++ after) →
      termEvalList x t0 = vsBefore ++ (termEvalList x u ++ vsAfter) →
      vsBefore.length = before.length →
      ∀ idx, before.length ≤ idx → idx < before.length + (encTerm_tokens word.length u).length →
        ∀ eq ∈ termNodeEqs (etrBlock word) g tw idx, eq.eval (etrWitness word x) = 0 := by
    intro u
    induction u with
    | const z =>
      intro before after vsBefore vsAfter htoks hvals hbl idx hlo hhi eq heq
      have hidx : idx = before.length := by simp [encTerm_tokens] at hhi; omega
      subst hidx
      simp only [encTerm_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        termToken_ofFin_const] at htoks
      have htok : (termWordTokens tw).getD before.length (.inl 0) = .inl z := by
        rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hval : (termEvalList x t0).getD before.length 0 = (z : ℝ) := by
        rw [hvals, List.getD_eq_getElem?_getD, ← hbl, List.getElem?_append_right le_rfl,
          Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
        omega
      have hbits_lt : z.natAbs.bits.length < etrBlock word := by
        have hdec : termTokensDecoder.decode tw = some (termWordTokens tw) := by
          rw [termWordTokens_encTerm, termTokensDecoder_decode_encTerm]
        have hmem : Sum.inl z ∈ termWordTokens tw := by rw [htoks]; simp
        exact (termTokenConst_bits_length_lt hdec hmem).trans hlen
      simp only [termNodeEqs_eq, htok, hornerEqs_eq, List.mem_append, List.mem_cons,
        List.not_mem_nil,
        or_false, List.mem_map, List.mem_range] at heq
      rcases heq with (rfl | rfl) | ⟨k, hk, rfl⟩
      · simp only [ElemEq.eval_lin3, etrWitness_horner x hg hblt le_rfl, htw', htok,
          List.drop_eq_nil_of_le hbits_lt.le]
        simp [bitsVal_eq]
      · simp only [ElemEq.eval_lin3, etrWitness_term x hg hblt, htgt, hval,
          etrWitness_horner x hg hblt (Nat.zero_le _), htw', htok, List.drop_zero, bitsVal_bits]
        by_cases hz : z < 0
        · simp only [hz, decide_true, ↓reduceIte, Int.cast_one, one_mul, Int.cast_zero, zero_mul,
            add_zero]
          have hna : (z.natAbs : ℝ) = -(z : ℝ) := by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hz.le, Int.cast_neg]
          linarith
        · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
            one_mul, neg_mul, Int.cast_zero, zero_mul, add_zero]
          have hna : (z.natAbs : ℝ) = (z : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp hz)]
          linarith
      · simp only [ElemEq.eval_lin3, etrWitness_horner x hg hblt hk.le,
          etrWitness_horner x hg hblt (Nat.succ_le_of_lt hk), htw', htok]
        rw [bitsVal_drop_step]
        push_cast
        by_cases hb : z.natAbs.bits.getD k false = true
        · simp only [hb, ↓reduceIte, one_mul, zero_mul, add_zero]; ring
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]; ring
    | var k =>
      intro before after vsBefore vsAfter htoks hvals hbl idx hlo hhi eq heq
      have hidx : idx = before.length := by simp [encTerm_tokens] at hhi; omega
      subst hidx
      simp only [encTerm_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        termToken_ofFin_var] at htoks
      have htok : (termWordTokens tw).getD before.length (.inl 0) = .inr (.inl k.1) := by
        rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hval : (termEvalList x t0).getD before.length 0 = x k := by
        rw [hvals, List.getD_eq_getElem?_getD, ← hbl, List.getElem?_append_right le_rfl,
          Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
        omega
      simp only [termNodeEqs_eq, htok, List.mem_singleton] at heq
      subst heq
      simp only [ElemEq.eval_lin3, etrWitness_term x hg hblt, htgt, hval, etrWitness_x,
        Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, zero_mul, add_zero]
      ring
    | add l r ihl ihr =>
      intro before after vsBefore vsAfter htoks hvals hbl idx hlo hhi eq heq
      have hchild := termWordChildIndices_of_prefix (.add l r) before after htoks
      simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
        List.cons_append, List.append_assoc, List.length_cons, List.length_append,
        termToken_ofFin_add] at htoks hhi
      by_cases h0 : idx = before.length
      · subst h0
        have htok : (termWordTokens tw).getD before.length (.inl 0) = .inr (.inr (.inl ())) := by
          rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
          omega
        have hllt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (termWordTokens tw).length := by
            have hlpos : 0 < (encTerm_tokens word.length l).length := by
              cases l <;> simp [encTerm_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hrlt : before.length + 1 + (encTerm_tokens word.length l).length < etrBlock word := by
          have : before.length + 1 + (encTerm_tokens word.length l).length <
              (termWordTokens tw).length := by
            have hrpos : 0 < (encTerm_tokens word.length r).length := by
              cases r <;> simp [encTerm_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hv0 : (termEvalList x t0).getD before.length 0 = l.eval x + r.eval x := by
          rw [hvals, List.getD_eq_getElem?_getD, ← hbl, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hvl : (termEvalList x t0).getD (before.length + 1) 0 = l.eval x := by
          rw [hvals, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : vsBefore.length ≤ before.length + 1)]
          have : before.length + 1 - vsBefore.length = 1 := by omega
          rw [this]; simp only [termEvalList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          have hne : 0 < (termEvalList x l).length := by cases l <;> simp [termEvalList]
          rw [List.getElem?_append_left hne]
          simpa [List.getD_eq_getElem?_getD] using termEvalList_head x l
        have hvr : (termEvalList x t0).getD
            (before.length + 1 + (encTerm_tokens word.length l).length) 0 = r.eval x := by
          rw [hvals, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
          have hsub1 : before.length + 1 + (encTerm_tokens word.length l).length -
              vsBefore.length = (termEvalList x l).length + 1 := by
            rw [termEvalList_length]; omega
          rw [hsub1]; simp only [termEvalList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]
          rw [List.getElem?_append_left (by cases r <;> simp [termEvalList])]
          simpa [List.getD_eq_getElem?_getD] using termEvalList_head x r
        simp only [termNodeEqs_eq, htok, hchild, List.mem_singleton] at heq
        subst heq
        simp only [ElemEq.eval_lin3, List.getD_cons_zero, List.getD_cons_succ,
          etrWitness_term x hg hblt, etrWitness_term x hg hllt, etrWitness_term x hg hrlt,
          htgt, hv0, hvl, hvr, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul,
          add_zero]
        ring
      · by_cases h1 : idx < before.length + 1 + (encTerm_tokens word.length l).length
        · exact ihl (before ++ [.inr (.inr (.inl ()))])
            ((encTerm_tokens word.length r).map TermToken.ofFin ++ after)
            (vsBefore ++ [l.eval x + r.eval x]) (termEvalList x r ++ vsAfter)
            (by simpa only [List.append_assoc, List.singleton_append] using htoks)
            (by
              simpa only [termEvalList, List.append_assoc, List.singleton_append,
                List.cons_append, List.nil_append] using hvals)
            (by simp [hbl]) idx (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
        · exact ihr (before ++ [.inr (.inr (.inl ()))] ++
              (encTerm_tokens word.length l).map TermToken.ofFin) after
            (vsBefore ++ [l.eval x + r.eval x] ++ termEvalList x l) vsAfter
            (by
              simpa only [List.append_assoc, List.singleton_append, List.cons_append,
                List.nil_append] using htoks)
            (by simpa only [termEvalList, List.append_assoc, List.singleton_append,
              List.cons_append, List.nil_append] using hvals)
            (by simp [hbl, termEvalList_length]) idx (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega)
            (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega) eq heq
    | mul l r ihl ihr =>
      intro before after vsBefore vsAfter htoks hvals hbl idx hlo hhi eq heq
      have hchild := termWordChildIndices_of_prefix (.mul l r) before after htoks
      simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
        List.cons_append, List.append_assoc, List.length_cons, List.length_append,
        termToken_ofFin_mul] at htoks hhi
      by_cases h0 : idx = before.length
      · subst h0
        have htok : (termWordTokens tw).getD before.length (.inl 0) = .inr (.inr (.inr ())) := by
          rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
          omega
        have hllt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (termWordTokens tw).length := by
            have hlpos : 0 < (encTerm_tokens word.length l).length := by
              cases l <;> simp [encTerm_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hrlt : before.length + 1 + (encTerm_tokens word.length l).length < etrBlock word := by
          have : before.length + 1 + (encTerm_tokens word.length l).length <
              (termWordTokens tw).length := by
            have hrpos : 0 < (encTerm_tokens word.length r).length := by
              cases r <;> simp [encTerm_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hv0 : (termEvalList x t0).getD before.length 0 = l.eval x * r.eval x := by
          rw [hvals, List.getD_eq_getElem?_getD, ← hbl, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hvl : (termEvalList x t0).getD (before.length + 1) 0 = l.eval x := by
          rw [hvals, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : vsBefore.length ≤ before.length + 1)]
          have : before.length + 1 - vsBefore.length = 1 := by omega
          rw [this]; simp only [termEvalList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          rw [List.getElem?_append_left (by cases l <;> simp [termEvalList])]
          simpa [List.getD_eq_getElem?_getD] using termEvalList_head x l
        have hvr : (termEvalList x t0).getD
            (before.length + 1 + (encTerm_tokens word.length l).length) 0 = r.eval x := by
          rw [hvals, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          have hsub1 : before.length + 1 + (encTerm_tokens word.length l).length -
              vsBefore.length = (termEvalList x l).length + 1 := by
            rw [termEvalList_length]; omega
          rw [hsub1]; simp only [termEvalList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]
          rw [List.getElem?_append_left (by cases r <;> simp [termEvalList])]
          simpa [List.getD_eq_getElem?_getD] using termEvalList_head x r
        simp only [termNodeEqs_eq, htok, hchild, List.mem_singleton] at heq
        subst heq
        simp only [ElemEq.eval_mul, List.getD_cons_zero, List.getD_cons_succ,
          etrWitness_term x hg hblt, etrWitness_term x hg hllt, etrWitness_term x hg hrlt,
          htgt, hv0, hvl, hvr]
        ring
      · by_cases h1 : idx < before.length + 1 + (encTerm_tokens word.length l).length
        · exact ihl (before ++ [.inr (.inr (.inr ()))])
            ((encTerm_tokens word.length r).map TermToken.ofFin ++ after)
            (vsBefore ++ [l.eval x * r.eval x]) (termEvalList x r ++ vsAfter)
            (by simpa only [List.append_assoc, List.singleton_append] using htoks)
            (by
              simpa only [termEvalList, List.append_assoc, List.singleton_append,
                List.cons_append, List.nil_append] using hvals)
            (by simp [hbl]) idx (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
        · exact ihr (before ++ [.inr (.inr (.inr ()))] ++
              (encTerm_tokens word.length l).map TermToken.ofFin) after
            (vsBefore ++ [l.eval x * r.eval x] ++ termEvalList x l) vsAfter
            (by
              simpa only [List.append_assoc, List.singleton_append, List.cons_append,
                List.nil_append] using htoks)
            (by simpa only [termEvalList, List.append_assoc, List.singleton_append,
              List.cons_append, List.nil_append] using hvals)
            (by simp [hbl, termEvalList_length]) idx (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega)
            (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega) eq heq
  intro t ht eq heq
  rw [termWordTokens_encTerm, List.length_map] at ht
  exact hsub t0 [] [] [] [] (by simp [tw, termWordTokens_encTerm]) (by simp) rfl t
    (Nat.zero_le _) (by simpa using ht) eq heq

private theorem etrWitness_gateEqs {word : List Bool} (x : Fin word.length → ℝ) :
    ∀ g < (formulaWordTokens word).length,
      ∀ eq ∈ gateEqs word g, eq.eval (etrWitness word x) = 0 := by
  classical
  have hftlen : (formulaWordTokens word).length ≤ etrBlock word :=
    (formulaWordTokens_length_le word).trans (by simp only [etrBlock_eq]; omega)
  have hsub : ∀ (p : Formula word.length) (before after : List FormulaToken)
      (gsBefore gsAfter : List (ℕ → ℝ)),
      formulaWordTokens word =
        before ++ ((encFormula_tokens word.length p).map FormulaToken.encodeTerms ++ after) →
      formulaGateList x (Formula.ofWord word) = gsBefore ++ (formulaGateList x p ++ gsAfter) →
      gsBefore.length = before.length →
      ∀ g, before.length ≤ g → g < before.length + (encFormula_tokens word.length p).length →
        ∀ eq ∈ gateEqs word g, eq.eval (etrWitness word x) = 0 := by
    intro p
    induction p with
    | false =>
      intro before after gsBefore gsAfter htoks hgs hbl g hlo hhi eq heq
      have hg0 : g = before.length := by simp [encFormula_tokens] at hhi; omega
      subst hg0
      simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        formulaToken_encodeTerms_false] at htoks
      have htok : formulaWordTokenAt word before.length = .inl () := by
        rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
        omega
      have hgv : (formulaGateList x (Formula.ofWord word))[before.length]?.getD (fun _ => 0) =
          gateSlotVec false 0 0 0 0 0 0 0 := by
        rw [hgs, ← hbl, List.getElem?_append_right le_rfl,
          Nat.sub_self]; rfl
      simp only [gateEqs_eq, htok, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (rfl | rfl) | rfl <;>
        simp [ElemEq.eval_lin3, ElemEq.eval_mul, etrWitness_gate x hblt, hgv, gateSlotVec]
    | eqZero t =>
      intro before after gsBefore gsAfter htoks hgs hbl g hlo hhi eq heq
      have hg0 : g = before.length := by simp [encFormula_tokens] at hhi; omega
      subst hg0
      have hreq := formulaWordComparisonRequest_of_prefix (.eqZero t) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        formulaToken_encodeTerms_eqZero] at htoks
      have htok : formulaWordTokenAt word before.length = .inr (.inl (encTerm word.length t)) := by
        rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
        omega
      have htw : formulaWordGateTermWord word before.length = encTerm word.length t := by
        simp [formulaWordGateTermWord, hreq]
      have htgt : formulaWordGateTerm word before.length = t :=
        (encTerm word.length).injective ((encTerm_formulaWordGateTerm word before.length).trans htw)
      have htlen : (encTerm word.length t).length < etrBlock word :=
        (formulaWordComparisonRequest_termWord_length_lt hreq).trans (Nat.lt_succ_self _)
      have hgv : (formulaGateList x (Formula.ofWord word))[before.length]?.getD (fun _ => 0) =
          (if t.eval x = 0 then gateSlotVec true 0 0 (-1) 0 0 0 0
           else gateSlotVec false (t.eval x)⁻¹ 1 0 0 0 0 0) := by
        rw [hgs, ← hbl, List.getElem?_append_right le_rfl,
          Nat.sub_self]; rfl
      have hterm0 : etrWitness word x (varTerm (etrBlock word) before.length 0) = t.eval x := by
        rw [etrWitness_term x hblt (by simp only [etrBlock_eq]; omega), htgt, termEvalList_head]
      simp only [gateEqs_eq, htok, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (rfl | rfl) | (hteq | rfl | rfl | rfl | rfl)
      · by_cases hv : t.eval x = 0 <;>
          simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x = 0 <;>
          simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · obtain ⟨l, hl, heq'⟩ := List.mem_flatten.mp hteq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
        exact etrWitness_termEqs x hblt htw htlen k (List.mem_range.mp hk) eq heq'
      · by_cases hv : t.eval x = 0
        · simp [ElemEq.eval_mul, etrWitness_z0, etrWitness_gate x hblt, hterm0, hgv, hv,
          gateSlotVec]
        · simp [ElemEq.eval_mul, etrWitness_z0, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x = 0 <;>
          simp [ElemEq.eval_mul, etrWitness_gate x hblt, hterm0, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x = 0 <;>
          simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x = 0 <;>
          simp [ElemEq.eval_mul, etrWitness_z0, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
    | ltZero t =>
      intro before after gsBefore gsAfter htoks hgs hbl g hlo hhi eq heq
      have hg0 : g = before.length := by simp [encFormula_tokens] at hhi; omega
      subst hg0
      have hreq := formulaWordComparisonRequest_of_prefix (.ltZero t) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        formulaToken_encodeTerms_ltZero] at htoks
      have htok : formulaWordTokenAt word before.length =
          .inr (.inr (.inl (encTerm word.length t))) := by
        rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
        omega
      have htw : formulaWordGateTermWord word before.length = encTerm word.length t := by
        simp [formulaWordGateTermWord, hreq]
      have htgt : formulaWordGateTerm word before.length = t :=
        (encTerm word.length).injective ((encTerm_formulaWordGateTerm word before.length).trans htw)
      have htlen : (encTerm word.length t).length < etrBlock word :=
        (formulaWordComparisonRequest_termWord_length_lt hreq).trans (Nat.lt_succ_self _)
      have hgv : (formulaGateList x (Formula.ofWord word))[before.length]?.getD (fun _ => 0) =
          (if t.eval x < 0 then
            gateSlotVec true (Real.sqrt (-1 / t.eval x)) (-1 / t.eval x) (-1) 0 0 0 (t.eval x)
           else
            gateSlotVec false 0 0 0 1 (Real.sqrt (t.eval x)) (t.eval x) 0) := by
        rw [hgs, ← hbl, List.getElem?_append_right le_rfl,
          Nat.sub_self]; rfl
      have hterm0 : etrWitness word x (varTerm (etrBlock word) before.length 0) = t.eval x := by
        rw [etrWitness_term x hblt (by simp only [etrBlock_eq]; omega), htgt, termEvalList_head]
      simp only [gateEqs_eq, htok, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (rfl | rfl) | (hteq | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · by_cases hv : t.eval x < 0 <;>
          simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x < 0 <;>
          simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · obtain ⟨l, hl, heq'⟩ := List.mem_flatten.mp hteq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
        exact etrWitness_termEqs x hblt htw htlen k (List.mem_range.mp hk) eq heq'
      · by_cases hv : t.eval x < 0
        · have hpos : 0 ≤ -1 / t.eval x := div_nonneg_of_nonpos (by norm_num) hv.le
          simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv, hv, gateSlotVec,
            Real.mul_self_sqrt hpos]
        · simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x < 0
        · simp [ElemEq.eval_mul, etrWitness_gate x hblt, hterm0, hgv, hv, gateSlotVec,
            mul_div_cancel₀ (-1 : ℝ) hv.ne]
        · simp [ElemEq.eval_mul, etrWitness_gate x hblt, hterm0, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x < 0 <;>
          simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x < 0 <;>
          simp [ElemEq.eval_mul, etrWitness_z0, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x < 0
        · simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
        · have hge : 0 ≤ t.eval x := not_lt.mp hv
          simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv, hv, gateSlotVec,
            Real.mul_self_sqrt hge]
      · by_cases hv : t.eval x < 0 <;>
          simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hterm0, hgv, hv, gateSlotVec]
      · by_cases hv : t.eval x < 0 <;>
          simp [ElemEq.eval_mul, etrWitness_z0, etrWitness_gate x hblt, hgv, hv, gateSlotVec]
    | not q ih =>
      intro before after gsBefore gsAfter htoks hgs hbl g hlo hhi eq heq
      have hchild := formulaWordChildIndices_of_prefix (.not q) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.cons_append, List.append_nil,
        List.length_cons, formulaToken_encodeTerms_not] at htoks hhi
      by_cases hg0 : g = before.length
      · subst hg0
        have htok : formulaWordTokenAt word before.length = .inr (.inr (.inr (.inl ()))) := by
          rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
          omega
        have hclt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (formulaWordTokens word).length := by
            have hqpos : 0 < (encFormula_tokens word.length q).length := by
              cases q <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hgv0 : (formulaGateList x (Formula.ofWord word))[before.length]?.getD (fun _ => 0) =
            gateSlotVec (decide (x ∉ q.solutionSet)) 0 0 0 0 0 0 0 := by
          rw [hgs, ← hbl, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hgvc :
            (formulaGateList x (Formula.ofWord word))[before.length + 1]?.getD (fun _ => 0) 0 =
            if x ∈ q.solutionSet then 1 else 0 := by
          rw [hgs,
            List.getElem?_append_right (by omega : gsBefore.length ≤ before.length + 1)]
          have : before.length + 1 - gsBefore.length = 1 := by omega
          rw [this]; simp only [formulaGateList, List.cons_append, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by cases q <;> simp [formulaGateList])]
          simpa [List.getD_eq_getElem?_getD] using formulaGateList_head_zero x q
        simp only [gateEqs_eq, htok, hchild, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (rfl | rfl) | rfl
        · by_cases hq : x ∈ q.solutionSet <;>
            simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv0, hq, gateSlotVec]
        · by_cases hq : x ∈ q.solutionSet <;>
            simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hgv0, hq, gateSlotVec]
        · simp only [List.getD_cons_zero]
          simp only [ElemEq.eval_lin3, etrWitness_gate x hblt (slot := 0) (by omega),
            etrWitness_gate x hclt (slot := 0) (by omega),
            List.getD_eq_getElem?_getD, hgv0, hgvc]
          by_cases hq : x ∈ q.solutionSet <;> simp [hq, gateSlotVec]
      · exact ih (before ++ [.inr (.inr (.inr (.inl ())))]) after
          (gsBefore ++ [gateSlotVec (decide (x ∉ q.solutionSet)) 0 0 0 0 0 0 0]) gsAfter
          (by simpa only [List.append_assoc, List.singleton_append] using htoks)
          (by
              simpa only [formulaGateList, List.append_assoc, List.singleton_append,
                List.cons_append, List.nil_append] using hgs)
          (by simp [hbl]) g (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
    | and l r ihl ihr =>
      intro before after gsBefore gsAfter htoks hgs hbl g hlo hhi eq heq
      have hchild := formulaWordChildIndices_of_prefix (.and l r) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_append, List.append_nil,
        List.cons_append, List.append_assoc, List.length_cons, List.length_append,
        formulaToken_encodeTerms_and] at htoks hhi
      by_cases hg0 : g = before.length
      · subst hg0
        have htok : formulaWordTokenAt word before.length =
            .inr (.inr (.inr (.inr (.inl ())))) := by
          rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
          omega
        have hllt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (formulaWordTokens word).length := by
            have hlpos : 0 < (encFormula_tokens word.length l).length := by
              cases l <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hrlt : before.length + 1 + (encFormula_tokens word.length l).length <
            etrBlock word := by
          have : before.length + 1 + (encFormula_tokens word.length l).length <
              (formulaWordTokens word).length := by
            have hrpos : 0 < (encFormula_tokens word.length r).length := by
              cases r <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hgv0 : (formulaGateList x (Formula.ofWord word))[before.length]?.getD (fun _ => 0) =
            gateSlotVec (decide (x ∈ l.solutionSet ∧ x ∈ r.solutionSet)) 0 0 0 0 0 0 0 := by
          rw [hgs, ← hbl, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hgvl :
            (formulaGateList x (Formula.ofWord word))[before.length + 1]?.getD (fun _ => 0) 0 =
            if x ∈ l.solutionSet then 1 else 0 := by
          rw [hgs,
            List.getElem?_append_right (by omega : gsBefore.length ≤ before.length + 1)]
          have : before.length + 1 - gsBefore.length = 1 := by omega
          rw [this]; simp only [formulaGateList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          rw [List.getElem?_append_left (by cases l <;> simp [formulaGateList])]
          simpa [List.getD_eq_getElem?_getD] using formulaGateList_head_zero x l
        have hgvr :
            (formulaGateList x (Formula.ofWord word))[before.length + 1 +
              (encFormula_tokens word.length l).length]?.getD
            (fun _ => 0) 0 =
            if x ∈ r.solutionSet then 1 else 0 := by
          rw [hgs, List.getElem?_append_right (by omega)]
          have hsub1 : before.length + 1 + (encFormula_tokens word.length l).length -
              gsBefore.length = (formulaGateList x l).length + 1 := by
            rw [formulaGateList_length]; omega
          rw [hsub1]; simp only [formulaGateList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]
          rw [List.getElem?_append_left (by cases r <;> simp [formulaGateList])]
          simpa [List.getD_eq_getElem?_getD] using formulaGateList_head_zero x r
        simp only [gateEqs_eq, htok, hchild, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (rfl | rfl) | rfl
        · by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
            simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv0, hl, hr, gateSlotVec]
        · by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
            simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hgv0, hl, hr, gateSlotVec]
        · simp only [List.getD_cons_zero, List.getD_cons_succ]
          simp only [ElemEq.eval_mul, etrWitness_gate x hblt (slot := 0) (by omega),
            etrWitness_gate x hllt (slot := 0) (by omega),
            etrWitness_gate x hrlt (slot := 0) (by omega),
            List.getD_eq_getElem?_getD, hgv0, hgvl, hgvr]
          by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
            simp [hl, hr, gateSlotVec]
      · by_cases h1 : g < before.length + 1 + (encFormula_tokens word.length l).length
        · exact ihl (before ++ [.inr (.inr (.inr (.inr (.inl ()))))])
            ((encFormula_tokens word.length r).map FormulaToken.encodeTerms ++ after)
            (gsBefore ++ [gateSlotVec (decide (x ∈ l.solutionSet ∧ x ∈ r.solutionSet))
              0 0 0 0 0 0 0])
            (formulaGateList x r ++ gsAfter)
            (by simpa only [List.append_assoc, List.singleton_append] using htoks)
            (by
              simpa only [formulaGateList, List.append_assoc, List.singleton_append,
                List.cons_append, List.nil_append] using hgs)
            (by simp [hbl]) g (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
        · exact ihr (before ++ [.inr (.inr (.inr (.inr (.inl ()))))] ++
              (encFormula_tokens word.length l).map FormulaToken.encodeTerms) after
            (gsBefore ++ [gateSlotVec (decide (x ∈ l.solutionSet ∧ x ∈ r.solutionSet))
              0 0 0 0 0 0 0] ++ formulaGateList x l) gsAfter
            (by
              simpa only [List.append_assoc, List.singleton_append, List.cons_append,
                List.nil_append] using htoks)
            (by simpa only [formulaGateList, List.append_assoc, List.singleton_append,
              List.cons_append, List.nil_append] using hgs)
            (by simp [hbl, formulaGateList_length]) g (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega)
            (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega) eq heq
    | or l r ihl ihr =>
      intro before after gsBefore gsAfter htoks hgs hbl g hlo hhi eq heq
      have hchild := formulaWordChildIndices_of_prefix (.or l r) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_append, List.append_nil,
        List.cons_append, List.append_assoc, List.length_cons, List.length_append,
        formulaToken_encodeTerms_or] at htoks hhi
      by_cases hg0 : g = before.length
      · subst hg0
        have htok : formulaWordTokenAt word before.length =
            .inr (.inr (.inr (.inr (.inr ())))) := by
          rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
          omega
        have hllt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (formulaWordTokens word).length := by
            have hlpos : 0 < (encFormula_tokens word.length l).length := by
              cases l <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hrlt : before.length + 1 + (encFormula_tokens word.length l).length <
            etrBlock word := by
          have : before.length + 1 + (encFormula_tokens word.length l).length <
              (formulaWordTokens word).length := by
            have hrpos : 0 < (encFormula_tokens word.length r).length := by
              cases r <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        let bl : ℝ := if x ∈ l.solutionSet then 1 else 0
        let br : ℝ := if x ∈ r.solutionSet then 1 else 0
        have hgv0 : (formulaGateList x (Formula.ofWord word))[before.length]?.getD (fun _ => 0) =
            gateSlotVec (decide (x ∈ l.solutionSet ∨ x ∈ r.solutionSet)) (bl * br) (bl + br)
              0 0 0 0 0 := by
          rw [hgs, ← hbl, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hgvl :
            (formulaGateList x (Formula.ofWord word))[before.length + 1]?.getD (fun _ => 0) 0 =
              bl := by
          rw [hgs,
            List.getElem?_append_right (by omega : gsBefore.length ≤ before.length + 1)]
          have : before.length + 1 - gsBefore.length = 1 := by omega
          rw [this]; simp only [formulaGateList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          rw [List.getElem?_append_left (by cases l <;> simp [formulaGateList])]
          simpa [List.getD_eq_getElem?_getD] using formulaGateList_head_zero x l
        have hgvr :
            (formulaGateList x (Formula.ofWord word))[before.length + 1 +
              (encFormula_tokens word.length l).length]?.getD
            (fun _ => 0) 0 = br := by
          rw [hgs, List.getElem?_append_right (by omega)]
          have hsub1 : before.length + 1 + (encFormula_tokens word.length l).length -
              gsBefore.length = (formulaGateList x l).length + 1 := by
            rw [formulaGateList_length]; omega
          rw [hsub1]; simp only [formulaGateList, List.cons_append, List.getElem?_cons_succ,
            List.append_assoc]
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]
          rw [List.getElem?_append_left (by cases r <;> simp [formulaGateList])]
          simpa [List.getD_eq_getElem?_getD] using formulaGateList_head_zero x r
        simp only [gateEqs_eq, htok, hchild, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (rfl | rfl) | (rfl | rfl | rfl)
        · by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
            simp [ElemEq.eval_mul, etrWitness_gate x hblt, hgv0, hl, hr, gateSlotVec]
        · by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
            simp [ElemEq.eval_lin3, etrWitness_gate x hblt, hgv0, hl, hr, gateSlotVec]
        · simp only [List.getD_cons_zero, List.getD_cons_succ]
          simp only [ElemEq.eval_mul, etrWitness_gate x hblt (slot := 2) (by omega),
            etrWitness_gate x hllt (slot := 0) (by omega),
            etrWitness_gate x hrlt (slot := 0) (by omega),
            List.getD_eq_getElem?_getD, hgv0, hgvl, hgvr, gateSlotVec]
          ring
        · simp only [List.getD_cons_zero, List.getD_cons_succ]
          simp only [ElemEq.eval_lin3, etrWitness_gate x hblt (slot := 3) (by omega),
            etrWitness_gate x hllt (slot := 0) (by omega),
            etrWitness_gate x hrlt (slot := 0) (by omega),
            List.getD_eq_getElem?_getD, hgv0, hgvl, hgvr, gateSlotVec,
            Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, add_zero]
          ring
        · simp only [ElemEq.eval_lin3,
            etrWitness_gate x hblt (slot := 0) (by omega),
            etrWitness_gate x hblt (slot := 2) (by omega),
            etrWitness_gate x hblt (slot := 3) (by omega),
            List.getD_eq_getElem?_getD, hgv0, gateSlotVec, bl, br,
            Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_mul, add_zero]
          by_cases hl : x ∈ l.solutionSet <;> by_cases hr : x ∈ r.solutionSet <;>
            simp [hl, hr]
      · by_cases h1 : g < before.length + 1 + (encFormula_tokens word.length l).length
        · exact ihl (before ++ [.inr (.inr (.inr (.inr (.inr ()))))])
            ((encFormula_tokens word.length r).map FormulaToken.encodeTerms ++ after)
            (gsBefore ++ [gateSlotVec (decide (x ∈ l.solutionSet ∨ x ∈ r.solutionSet))
              ((if x ∈ l.solutionSet then 1 else 0) * (if x ∈ r.solutionSet then 1 else 0))
              ((if x ∈ l.solutionSet then 1 else 0) + (if x ∈ r.solutionSet then 1 else 0))
              0 0 0 0 0])
            (formulaGateList x r ++ gsAfter)
            (by simpa only [List.append_assoc, List.singleton_append] using htoks)
            (by
              simpa only [formulaGateList, List.append_assoc, List.singleton_append,
                List.cons_append, List.nil_append] using hgs)
            (by simp [hbl]) g (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
        · exact ihr (before ++ [.inr (.inr (.inr (.inr (.inr ()))))] ++
              (encFormula_tokens word.length l).map FormulaToken.encodeTerms) after
            (gsBefore ++ [gateSlotVec (decide (x ∈ l.solutionSet ∨ x ∈ r.solutionSet))
              ((if x ∈ l.solutionSet then 1 else 0) * (if x ∈ r.solutionSet then 1 else 0))
              ((if x ∈ l.solutionSet then 1 else 0) + (if x ∈ r.solutionSet then 1 else 0))
              0 0 0 0 0] ++ formulaGateList x l) gsAfter
            (by
              simpa only [List.append_assoc, List.singleton_append, List.cons_append,
                List.nil_append] using htoks)
            (by simpa only [formulaGateList, List.append_assoc, List.singleton_append,
              List.cons_append, List.nil_append] using hgs)
            (by simp [hbl, formulaGateList_length]) g (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega)
            (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega) eq heq
  intro g hg eq heq
  rw [formulaWordTokens_eq, List.length_map] at hg
  exact hsub (Formula.ofWord word) [] [] [] [] (by simp [formulaWordTokens_eq]) (by simp) rfl g
    (Nat.zero_le _) (by simpa using hg) eq heq

/-- Well-formedness predicate for elementary quadratic equations over `M` variables with
coefficients bounded in magnitude by `2`. -/
@[expose] def ElemEq.WellFormed (M : ℕ) : ElemEq → Prop
  | .lin3 a b c d i j k =>
    a.natAbs ≤ 2 ∧ b.natAbs ≤ 2 ∧ c.natAbs ≤ 2 ∧ d.natAbs ≤ 2 ∧ i < M ∧ j < M ∧ k < M
  | .mul k i j => k < M ∧ i < M ∧ j < M

/-- Every equation emitted by `etrToElemEqs word` is well-formed over `etrNumVars word`. -/
theorem etrToElemEqs_wellFormed (word : List Bool) :
    ∀ eq ∈ etrToElemEqs word, eq.WellFormed (etrNumVars word) := by
  have hMpos : 0 < etrNumVars word := by simp only [etrNumVars_eq, etrBlock_eq]; positivity
  have hftlen : (formulaWordTokens word).length ≤ etrBlock word :=
    (formulaWordTokens_length_le word).trans (by simp only [etrBlock_eq]; omega)
  have htermWF : ∀ (g : ℕ) (hg : g < etrBlock word) (t0 : Term word.length),
      (encTerm word.length t0).length < etrBlock word →
      ∀ t < (termWordTokens (encTerm word.length t0)).length,
        ∀ eq ∈ termNodeEqs (etrBlock word) g (encTerm word.length t0) t,
          eq.WellFormed (etrNumVars word) := by
    intro g hg t0 htlen
    let tw := encTerm word.length t0
    have htoklen : (termWordTokens tw).length < etrBlock word :=
      (termWordTokens_length_le tw).trans_lt htlen
    have hrec : ∀ (u : Term word.length) (before after : List TermToken),
        termWordTokens tw =
          before ++ ((encTerm_tokens word.length u).map TermToken.ofFin ++ after) →
        ∀ t, before.length ≤ t → t < before.length + (encTerm_tokens word.length u).length →
          ∀ eq ∈ termNodeEqs (etrBlock word) g tw t, eq.WellFormed (etrNumVars word) := by
      intro u
      induction u with
      | const z =>
        intro before after htoks t hlo hhi eq heq
        have ht0 : t = before.length := by simp [encTerm_tokens] at hhi; omega
        subst ht0
        simp only [encTerm_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          termToken_ofFin_const] at htoks
        have htok : (termWordTokens tw).getD before.length (.inl 0) = .inl z := by
          rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
          omega
        simp only [termNodeEqs_eq, htok, hornerEqs_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil,
          or_false, List.mem_map, List.mem_range] at heq
        rcases heq with (rfl | rfl) | ⟨k, hk, rfl⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            varHorner_lt hg hblt le_rfl, hMpos, hMpos⟩
        · refine ⟨by decide, ?_, by decide, by decide, varTerm_lt hg hblt,
            varHorner_lt hg hblt (Nat.zero_le _), hMpos⟩
          cases decide (z < 0) <;> decide
        · refine ⟨by decide, by decide, by decide, ?_,
            varHorner_lt hg hblt hk.le, varHorner_lt hg hblt (Nat.succ_le_of_lt hk), hMpos⟩
          cases z.natAbs.bits.getD k false <;> decide
      | var k =>
        intro before after htoks t hlo hhi eq heq
        have ht0 : t = before.length := by simp [encTerm_tokens] at hhi; omega
        subst ht0
        simp only [encTerm_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          termToken_ofFin_var] at htoks
        have htok : (termWordTokens tw).getD before.length (.inl 0) = .inr (.inl k.1) := by
          rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
            Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
          omega
        simp only [termNodeEqs_eq, htok, List.mem_singleton] at heq; subst heq
        exact ⟨by decide, by decide, by decide, by decide, varTerm_lt hg hblt,
          k.2.trans (by simp only [etrNumVars_eq, etrBlock_eq]; nlinarith), hMpos⟩
      | add l r ihl ihr =>
        intro before after htoks t hlo hhi eq heq
        have hchild := termWordChildIndices_of_prefix (.add l r) before after htoks
        simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
          List.cons_append, List.append_assoc, List.length_cons, List.length_append,
          termToken_ofFin_add] at htoks hhi
        by_cases ht0 : t = before.length
        · subst ht0
          have htok : (termWordTokens tw).getD before.length (.inl 0) = .inr (.inr (.inl ())) := by
            rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self]; rfl
          have hblt : before.length < etrBlock word := by
            have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
            omega
          have hllt : before.length + 1 < etrBlock word := by
            have : before.length + 1 < (termWordTokens tw).length := by
              have hlpos : 0 < (encTerm_tokens word.length l).length := by
                cases l <;> simp [encTerm_tokens]
              rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
            omega
          have hrlt : before.length + 1 + (encTerm_tokens word.length l).length <
              etrBlock word := by
            have : before.length + 1 + (encTerm_tokens word.length l).length <
                (termWordTokens tw).length := by
              have hrpos : 0 < (encTerm_tokens word.length r).length := by
                cases r <;> simp [encTerm_tokens]
              rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
            omega
          simp only [termNodeEqs_eq, htok, hchild, List.mem_singleton] at heq; subst heq
          exact ⟨by decide, by decide, by decide, by decide,
            varTerm_lt hg hblt, varTerm_lt hg hllt, varTerm_lt hg hrlt⟩
        · by_cases h1 : t < before.length + 1 + (encTerm_tokens word.length l).length
          · exact ihl (before ++ [.inr (.inr (.inl ()))])
              ((encTerm_tokens word.length r).map TermToken.ofFin ++ after)
              (by simpa only [List.append_assoc, List.singleton_append] using htoks)
              t (by simp only [List.length_append, List.length_singleton]; omega)
              (by simp only [List.length_append, List.length_singleton]; omega) eq heq
          · exact ihr (before ++ [.inr (.inr (.inl ()))] ++
                (encTerm_tokens word.length l).map TermToken.ofFin) after
              (by simpa only [List.append_assoc, List.singleton_append,
                List.cons_append, List.nil_append] using htoks)
              t (by
                simp only [List.length_append, List.length_singleton, List.length_map]; omega)
              (by
                simp only [List.length_append, List.length_singleton, List.length_map]; omega)
                eq heq
      | mul l r ihl ihr =>
        intro before after htoks t hlo hhi eq heq
        have hchild := termWordChildIndices_of_prefix (.mul l r) before after htoks
        simp only [encTerm_tokens, List.map_cons, List.map_append, List.append_nil,
          List.cons_append, List.append_assoc, List.length_cons, List.length_append,
          termToken_ofFin_mul] at htoks hhi
        by_cases ht0 : t = before.length
        · subst ht0
          have htok : (termWordTokens tw).getD before.length (.inl 0) = .inr (.inr (.inr ())) := by
            rw [htoks, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self]; rfl
          have hblt : before.length < etrBlock word := by
            have : before.length < (termWordTokens tw).length := by rw [htoks]; simp
            omega
          have hllt : before.length + 1 < etrBlock word := by
            have : before.length + 1 < (termWordTokens tw).length := by
              have hlpos : 0 < (encTerm_tokens word.length l).length := by
                cases l <;> simp [encTerm_tokens]
              rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
            omega
          have hrlt : before.length + 1 + (encTerm_tokens word.length l).length <
              etrBlock word := by
            have : before.length + 1 + (encTerm_tokens word.length l).length <
                (termWordTokens tw).length := by
              have hrpos : 0 < (encTerm_tokens word.length r).length := by
                cases r <;> simp [encTerm_tokens]
              rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
            omega
          simp only [termNodeEqs_eq, htok, hchild, List.mem_singleton] at heq; subst heq
          exact ⟨varTerm_lt hg hblt, varTerm_lt hg hllt, varTerm_lt hg hrlt⟩
        · by_cases h1 : t < before.length + 1 + (encTerm_tokens word.length l).length
          · exact ihl (before ++ [.inr (.inr (.inr ()))])
              ((encTerm_tokens word.length r).map TermToken.ofFin ++ after)
              (by simpa only [List.append_assoc, List.singleton_append] using htoks)
              t (by simp only [List.length_append, List.length_singleton]; omega)
              (by simp only [List.length_append, List.length_singleton]; omega) eq heq
          · exact ihr (before ++ [.inr (.inr (.inr ()))] ++
                (encTerm_tokens word.length l).map TermToken.ofFin) after
              (by simpa only [List.append_assoc, List.singleton_append,
                List.cons_append, List.nil_append] using htoks)
              t (by
                simp only [List.length_append, List.length_singleton, List.length_map]; omega)
              (by
                simp only [List.length_append, List.length_singleton, List.length_map]; omega)
                eq heq
    intro t ht eq heq
    rw [termWordTokens_encTerm, List.length_map] at ht
    exact hrec t0 [] [] (by simp [tw, termWordTokens_encTerm]) t (Nat.zero_le _)
      (by simpa using ht) eq heq
  have hgateWF : ∀ (p : Formula word.length) (before after : List FormulaToken),
      formulaWordTokens word =
        before ++ ((encFormula_tokens word.length p).map FormulaToken.encodeTerms ++ after) →
      ∀ g, before.length ≤ g → g < before.length + (encFormula_tokens word.length p).length →
        ∀ eq ∈ gateEqs word g, eq.WellFormed (etrNumVars word) := by
    intro p
    induction p with
    | false =>
      intro before after htoks g hlo hhi eq heq
      have hg0 : g = before.length := by simp [encFormula_tokens] at hhi; omega
      subst hg0
      simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        formulaToken_encodeTerms_false] at htoks
      have htok : formulaWordTokenAt word before.length = .inl () := by
        rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
        omega
      simp only [gateEqs_eq, htok, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (rfl | rfl) | rfl
      · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          varGate_lt hblt (by omega), hMpos, hMpos⟩
    | eqZero t =>
      intro before after htoks g hlo hhi eq heq
      have hg0 : g = before.length := by simp [encFormula_tokens] at hhi; omega
      subst hg0
      have hreq := formulaWordComparisonRequest_of_prefix (.eqZero t) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        formulaToken_encodeTerms_eqZero] at htoks
      have htok : formulaWordTokenAt word before.length = .inr (.inl (encTerm word.length t)) := by
        rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
        omega
      have htlen : (encTerm word.length t).length < etrBlock word :=
        (formulaWordComparisonRequest_termWord_length_lt hreq).trans (Nat.lt_succ_self _)
      simp only [gateEqs_eq, htok, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (rfl | rfl) | (hteq | rfl | rfl | rfl | rfl)
      · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
      · obtain ⟨l, hl, heq'⟩ := List.mem_flatten.mp hteq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
        exact htermWF before.length hblt t htlen k (List.mem_range.mp hk) eq heq'
      · exact ⟨varZ0_lt word, varGate_lt hblt (by omega),
          varTerm_lt hblt (by simp only [etrBlock_eq]; omega)⟩
      · exact ⟨varGate_lt hblt (by omega), varTerm_lt hblt (by simp only [etrBlock_eq]; omega),
          varGate_lt hblt (by omega)⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
      · exact ⟨varZ0_lt word, varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
    | ltZero t =>
      intro before after htoks g hlo hhi eq heq
      have hg0 : g = before.length := by simp [encFormula_tokens] at hhi; omega
      subst hg0
      have hreq := formulaWordComparisonRequest_of_prefix (.ltZero t) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        formulaToken_encodeTerms_ltZero] at htoks
      have htok : formulaWordTokenAt word before.length =
          .inr (.inr (.inl (encTerm word.length t))) := by
        rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have hblt : before.length < etrBlock word := by
        have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
        omega
      have htlen : (encTerm word.length t).length < etrBlock word :=
        (formulaWordComparisonRequest_termWord_length_lt hreq).trans (Nat.lt_succ_self _)
      simp only [gateEqs_eq, htok, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (rfl | rfl) | (hteq | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
      · obtain ⟨l, hl, heq'⟩ := List.mem_flatten.mp hteq
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
        exact htermWF before.length hblt t htlen k (List.mem_range.mp hk) eq heq'
      · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
      · exact ⟨varGate_lt hblt (by omega), varTerm_lt hblt (by simp only [etrBlock_eq]; omega),
          varGate_lt hblt (by omega)⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
      · exact ⟨varZ0_lt word, varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
      · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
      · exact ⟨by decide, by decide, by decide, by decide,
          varGate_lt hblt (by omega), varTerm_lt hblt (by simp only [etrBlock_eq]; omega),
          varGate_lt hblt (by omega)⟩
      · exact ⟨varZ0_lt word, varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
    | not q ih =>
      intro before after htoks g hlo hhi eq heq
      have hchild := formulaWordChildIndices_of_prefix (.not q) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.cons_append, List.append_nil,
        List.length_cons, formulaToken_encodeTerms_not] at htoks hhi
      by_cases hg0 : g = before.length
      · subst hg0
        have htok : formulaWordTokenAt word before.length = .inr (.inr (.inr (.inl ()))) := by
          rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
          omega
        have hclt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (formulaWordTokens word).length := by
            have hqpos : 0 < (encFormula_tokens word.length q).length := by
              cases q <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        simp only [gateEqs_eq, htok, hchild, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (rfl | rfl) | rfl
        · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            varGate_lt hblt (by omega), varGate_lt hclt (by omega), hMpos⟩
      · exact ih (before ++ [.inr (.inr (.inr (.inl ())))]) after
          (by simpa only [List.append_assoc, List.singleton_append] using htoks)
          g (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
    | and l r ihl ihr =>
      intro before after htoks g hlo hhi eq heq
      have hchild := formulaWordChildIndices_of_prefix (.and l r) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_append, List.append_nil,
        List.cons_append, List.append_assoc, List.length_cons, List.length_append,
        formulaToken_encodeTerms_and] at htoks hhi
      by_cases hg0 : g = before.length
      · subst hg0
        have htok : formulaWordTokenAt word before.length =
            .inr (.inr (.inr (.inr (.inl ())))) := by
          rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
          omega
        have hllt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (formulaWordTokens word).length := by
            have hlpos : 0 < (encFormula_tokens word.length l).length := by
              cases l <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hrlt : before.length + 1 + (encFormula_tokens word.length l).length <
            etrBlock word := by
          have : before.length + 1 + (encFormula_tokens word.length l).length <
              (formulaWordTokens word).length := by
            have hrpos : 0 < (encFormula_tokens word.length r).length := by
              cases r <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        simp only [gateEqs_eq, htok, hchild, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (rfl | rfl) | rfl
        · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
        · exact ⟨varGate_lt hblt (by omega), varGate_lt hllt (by omega), varGate_lt hrlt (by omega)⟩
      · by_cases h1 : g < before.length + 1 + (encFormula_tokens word.length l).length
        · exact ihl (before ++ [.inr (.inr (.inr (.inr (.inl ()))))])
            ((encFormula_tokens word.length r).map FormulaToken.encodeTerms ++ after)
            (by simpa only [List.append_assoc, List.singleton_append] using htoks)
            g (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
        · exact ihr (before ++ [.inr (.inr (.inr (.inr (.inl ()))))] ++
              (encFormula_tokens word.length l).map FormulaToken.encodeTerms) after
            (by
              simpa only [List.append_assoc, List.singleton_append, List.cons_append,
                List.nil_append] using htoks)
            g (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega)
            (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega) eq heq
    | or l r ihl ihr =>
      intro before after htoks g hlo hhi eq heq
      have hchild := formulaWordChildIndices_of_prefix (.or l r) before after htoks
      simp only [encFormula_tokens, List.map_cons, List.map_append, List.append_nil,
        List.cons_append, List.append_assoc, List.length_cons, List.length_append,
        formulaToken_encodeTerms_or] at htoks hhi
      by_cases hg0 : g = before.length
      · subst hg0
        have htok : formulaWordTokenAt word before.length =
            .inr (.inr (.inr (.inr (.inr ())))) := by
          rw [formulaWordTokenAt, htoks, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hblt : before.length < etrBlock word := by
          have : before.length < (formulaWordTokens word).length := by rw [htoks]; simp
          omega
        have hllt : before.length + 1 < etrBlock word := by
          have : before.length + 1 < (formulaWordTokens word).length := by
            have hlpos : 0 < (encFormula_tokens word.length l).length := by
              cases l <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        have hrlt : before.length + 1 + (encFormula_tokens word.length l).length <
            etrBlock word := by
          have : before.length + 1 + (encFormula_tokens word.length l).length <
              (formulaWordTokens word).length := by
            have hrpos : 0 < (encFormula_tokens word.length r).length := by
              cases r <;> simp [encFormula_tokens]
            rw [htoks]; simp only [List.length_append, List.length_cons, List.length_map]; omega
          omega
        simp only [gateEqs_eq, htok, hchild, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (rfl | rfl) | (rfl | rfl | rfl)
        · exact ⟨varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            varGate_lt hblt (by omega), varGate_lt hblt (by omega), hMpos⟩
        · exact ⟨varGate_lt hblt (by omega), varGate_lt hllt (by omega), varGate_lt hrlt (by omega)⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            varGate_lt hblt (by omega), varGate_lt hllt (by omega), varGate_lt hrlt (by omega)⟩
        · exact ⟨by decide, by decide, by decide, by decide,
            varGate_lt hblt (by omega), varGate_lt hblt (by omega), varGate_lt hblt (by omega)⟩
      · by_cases h1 : g < before.length + 1 + (encFormula_tokens word.length l).length
        · exact ihl (before ++ [.inr (.inr (.inr (.inr (.inr ()))))])
            ((encFormula_tokens word.length r).map FormulaToken.encodeTerms ++ after)
            (by simpa only [List.append_assoc, List.singleton_append] using htoks)
            g (by
              simp only [List.length_append, List.length_singleton]; omega)
            (by
              simp only [List.length_append, List.length_singleton]; omega) eq heq
        · exact ihr (before ++ [.inr (.inr (.inr (.inr (.inr ()))))] ++
              (encFormula_tokens word.length l).map FormulaToken.encodeTerms) after
            (by
              simpa only [List.append_assoc, List.singleton_append, List.cons_append,
                List.nil_append] using htoks)
            g (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega)
            (by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega) eq heq
  intro eq heq
  simp only [etrToElemEqs_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at heq
  rcases heq with (rfl | rfl) | hmem
  · exact ⟨by decide, by decide, by decide, by decide, varZ0_lt word, hMpos, hMpos⟩
  · exact ⟨by decide, by decide, by decide, by decide,
      varGate_lt (by simp only [etrBlock_eq]; omega) (by omega), hMpos, hMpos⟩
  · obtain ⟨l, hl, heq'⟩ := List.mem_flatten.mp hmem
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
    have hglt := List.mem_range.mp hg
    rw [formulaWordTokens_eq, List.length_map] at hglt
    exact hgateWF (Formula.ofWord word) [] [] (by simp [formulaWordTokens_eq]) g (Nat.zero_le _)
      (by simpa using hglt) eq heq'

/-- Stage A equivalence: `word ∈ ETR` iff `etrToElemEqs word` has a real solution. -/
theorem etrToElemEqs_iff (word : List Bool) :
    word ∈ ETR ↔ ∃ y : ℕ → ℝ, ∀ eq ∈ etrToElemEqs word, eq.eval y = 0 := by
  rw [mem_ETR_iff_ofWord]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨etrWitness word x, fun eq heq => ?_⟩
    simp only [etrToElemEqs_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with (rfl | rfl) | hmem
    · simp [ElemEq.eval_lin3, etrWitness_z0]
    · simp only [ElemEq.eval_lin3,
        etrWitness_gate x (g := 0) (slot := 0) (by simp only [etrBlock_eq]; omega) (by omega),
        formulaGateList_head_zero, hx, ↓reduceIte, Int.cast_one, Int.cast_zero, Int.cast_neg,
        one_mul, zero_mul, add_zero]
      ring
    · obtain ⟨l, hl, heq'⟩ := List.mem_flatten.mp hmem
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
      exact etrWitness_gateEqs x g (List.mem_range.mp hg) eq heq'
  · rintro ⟨y, hy⟩
    have hz0 : y (varZ0 (etrBlock word)) = 0 := by
      have h := hy (ElemEq.lin3 1 0 0 0 (varZ0 (etrBlock word)) 0 0) (by simp [etrToElemEqs_eq])
      simp [ElemEq.eval_lin3] at h; linarith
    have hb0 : y (varGate (etrBlock word) 0 0) = 1 := by
      have h := hy (ElemEq.lin3 1 0 0 (-1) (varGate (etrBlock word) 0 0) 0 0)
        (by simp [etrToElemEqs_eq])
      simp [ElemEq.eval_lin3] at h; linarith
    have hgates : ∀ g < (formulaWordTokens word).length,
        ∀ eq ∈ gateEqs word g, eq.eval y = 0 := by
      intro g hg eq heq
      apply hy eq
      simp only [etrToElemEqs_eq, List.mem_append]
      exact Or.inr (List.mem_flatten.mpr
        ⟨gateEqs word g, List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩, heq⟩)
    have hroot := formula_eval_of_elemEqs hz0 hgates (Formula.ofWord word) [] []
      (by simp [formulaWordTokens_eq])
    simp only [List.length_nil] at hroot
    exact ⟨fun k => y k.1, hroot.1.mp hb0⟩

end Papers.arxiv_2507_11509
