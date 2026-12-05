module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.BoundedTimeComplexity
public import Papers.arxiv_2502_15982.FixedParamHunting
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# NP-Completeness of Bounded-Time Rabbit Hunting (`arXiv:2502.15982`, Section 5.2)

Formalizes Section 5.2:
- Theorem 5.11 (`InNP`): `boundedHuntingLanguage_inNP` and `boundedHuntingFixedLanguage_inNP`;
- Proposition 5.9: NP-completeness of `h(G, 3) ≤ k` (`boundedHuntingFixedLanguage_three_isNPHard`,
  `boundedHuntingFixedLanguage_three_isNPComplete`);
- Lemma 5.10 (`lplus2`) and Observation `(*)` (`gadgetT`, `gadgetT_outImage_eq_univ`,
  `boundedHuntingNumber_sum_gadgetT_add_two_iff`);
- Theorem 5.11 (NP-completeness): fixed `l ≥ 2` (`boundedHuntingFixedLanguage_isNPComplete`),
  general `l` (`boundedHuntingLanguage_isNPComplete`), and polynomial-bounded `l ≤ p(n)`
  (`boundedHuntingPolyBoundLanguage`, `boundedHuntingPolyBoundLanguage_isNPComplete`).
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section BoundedHuntingInNP

private noncomputable def btStep (q : ((BoundedHuntingInstance × List Bool) × ℕ) × List Bool) :
    List Bool :=
  let n := q.1.1.1.1.1.1; let bits := SimpleGraph.encodeFinGraph q.1.1.1.1.1
  (List.range n).map fun v ↦ !q.1.1.2.getD ((q.1.2 + 1) * n + v) false &&
    (List.range n).any fun u ↦ q.2.getD u false && bits.getD (u * n + v) false
private noncomputable def btInit (p : BoundedHuntingInstance × List Bool) : List Bool :=
  (List.range p.1.1.1.1).map fun v ↦ !p.2.getD v false
private noncomputable def btEval (p : BoundedHuntingInstance × List Bool) : Bool :=
  (List.range p.1.1.1.1).all fun v ↦ !(iterUnary btStep btInit p (p.1.1.2 - 1)).getD v false
private lemma polyTime_bhGl : ComputableInPolyTime encodeBoundedHunting
    (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) Prod.fst :=
  polyTime_comp_encode encodeBoundedHunting_def pfst
private lemma polyTime_bhN : ComputableInPolyTime encodeBoundedHunting unaryUnit (·.1.1.1) :=
  (polyTime_bhGl.comp pfst).comp polyTime_finGraph_n

private lemma polyTime_btEval : ComputableInPolyTime
    (encodeProdList encodeBoundedHunting (id : List Bool → List Bool)) encodeBool btEval := by
  let enc := encodeProdList encodeBoundedHunting (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encV := encodeProdList encS unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.1) := pfst.comp polyTime_bhN
  have hnV : ComputableInPolyTime encV unaryUnit _ :=
    ((pfst.comp pfst).comp (pfst.comp pfst)).comp polyTime_bhN
  have hbitsVU : ComputableInPolyTime (encodeProdList encV unaryUnit) (id : List Bool → List Bool)
      _ := (((pfst.comp pfst).comp (pfst.comp pfst)).comp pfst).comp
    ((polyTime_bhGl.comp pfst).comp polyTime_finGraph_bits)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) btStep :=
    (((pfst.comp pfst).comp hn).build_bool_list
      (((pgetD (((pfst.comp pfst).comp pfst).comp psnd)
          (padd (pmul (padd ((pfst.comp pfst).comp psnd) (pconst 1)) hnV) psnd)).not).and
        (hnV.exists_lt ((pgetD ((pfst.comp pfst).comp psnd) psnd).and
          (pgetD hbitsVU (padd (pmul psnd (pfst.comp hnV)) (pfst.comp psnd))))))).of_eq
      fun _ ↦ rfl
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) btInit :=
    hn.build_bool_list ((pgetD (pfst.comp psnd) psnd).not)
  have hiter := (psub (pfst.comp (polyTime_bhGl.comp psnd)) (pconst 1)).iterate_unary
      hinit hstep Polynomial.X fun p j _ ↦ by
    have hlen : ∀ k, (iterUnary btStep btInit p k).length = p.1.1.1.1 := Nat.rec
      (by rw [iterUnary_zero]; simp [btInit]) (fun k _ ↦ by rw [iterUnary_succ]; simp [btStep])
    rw [hlen j]; simp only [Polynomial.eval_X, encodeBoundedHunting_def, length_encodeProdList,
      SimpleGraph.length_encodeFinGraph, length_unaryUnit]
    nlinarith [Nat.le_mul_self p.1.1.1.1]
  exact (hn.forall_lt ((pgetD (pfst.comp hiter) psnd).not)).of_eq fun _ ↦ rfl

private def btStrategy (G : SimpleGraph.FinGraph) (Wbits : List Bool) (t : ℕ) : Set (Fin G.1) :=
  {v : Fin G.1 | Wbits.getD (t * G.1 + v.1) false = true}

private lemma btEval_iff {I : BoundedHuntingInstance} (hl : 1 ≤ I.1.2) (Wbits : List Bool) :
    btEval (I, Wbits) = true ↔
      rabbitTerritory I.1.1.2.toDigraph Set.univ (btStrategy I.1.1 Wbits) (I.1.2 - 1) = ∅ := by
  have hinv : ∀ j < I.1.2, ∀ v : Fin I.1.1.1,
      (iterUnary btStep btInit (I, Wbits) j).getD v.1 false = true ↔
        v ∈ rabbitTerritory I.1.1.2.toDigraph Set.univ (btStrategy I.1.1 Wbits) j := by
    intro j hj; induction j with
    | zero => intro v; simp only [iterUnary_zero, btInit, getD_map_range I.1.1.1 _ false v.2,
        Bool.not_eq_true', rabbitTerritory_zero, Set.mem_sdiff, Set.mem_univ, true_and,
        btStrategy, Set.mem_ofPred_eq, zero_mul, zero_add]; exact Bool.eq_false_iff
    | succ j ih =>
      intro v; have hmem := ih (by omega)
      simp only [iterUnary_succ, btStep, getD_map_range I.1.1.1 _ false v.2, Bool.and_eq_true,
        Bool.not_eq_true', List.any_eq_true, List.mem_range, rabbitTerritory_succ, Set.mem_sdiff,
        Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj, btStrategy, Set.mem_ofPred_eq]
      let _ := Classical.decRel I.1.1.2.Adj
      refine ⟨fun ⟨hvW, u, hu, huR, hadj⟩ ↦ ?_, fun ⟨⟨u, huR, hadj⟩, hvW⟩ ↦ ?_⟩
      · rw [encodeFinGraph_getD_entry I.1.1 ⟨u, hu⟩ v] at hadj
        exact ⟨⟨⟨u, hu⟩, (hmem ⟨u, hu⟩).mp huR, of_decide_eq_true hadj⟩,
          fun h ↦ Bool.noConfusion (hvW.symm.trans h)⟩
      · exact ⟨Bool.eq_false_iff.mpr hvW, u.1, u.2, (hmem u).mpr huR,
          (encodeFinGraph_getD_entry I.1.1 u v).symm ▸ decide_eq_true hadj⟩
  have hmem := hinv (I.1.2 - 1) (Nat.sub_lt hl one_pos)
  simp only [btEval, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  exact ⟨fun hall ↦ Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      Bool.noConfusion ((hall v.1 v.2).symm.trans ((hmem v).mpr hv)), fun hemp v hv ↦
    Bool.eq_false_iff.mpr fun h ↦ absurd ((hmem ⟨v, hv⟩).mp h) (by rw [hemp]; simp)⟩

/-- **Theorem 5.11 (`InNP`, dynamic `l`)**: deciding `h(G, l) ≤ k` given `((G, l), k)` in unary
belongs to `NP`. -/
theorem boundedHuntingLanguage_inNP : InNP encodeBoundedHunting boundedHuntingLanguage := by
  let enc := encodeProdList encodeBoundedHunting (id : List Bool → List Bool)
  have hk0 := polyTime_comp_encode encodeBoundedHunting_def (psnd (ea := encodeProdList
    SimpleGraph.encodeFinGraph unaryUnit) (eb := unaryUnit))
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.1) := pfst.comp polyTime_bhN
  have hl : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.2) :=
    pfst.comp (polyTime_bhGl.comp psnd)
  have hcnt := (pfst.comp hn).count_lt (pgetD (pfst.comp (pfst.comp psnd))
    (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd))
  let V : BoundedHuntingInstance × List Bool → Bool := fun p ↦
    decide (1 ≤ p.1.1.2) && ((List.range p.1.1.2).all fun t ↦
      decide (((List.range p.1.1.1.1).filter fun v ↦
        p.2.getD (t * p.1.1.1.1 + v) false).length ≤ p.1.2)) && btEval p
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, V,
    ((ple (pconst 1) hl).and (hl.forall_lt (ple hcnt (pfst.comp (pfst.comp hk0))))).and
      polyTime_btEval, fun I ↦ ?_⟩
  have hlen_enc : (encodeBoundedHunting I).length = I.1.1.1 * I.1.1.1 + I.1.2 + I.2 := by
    rw [encodeBoundedHunting_def, length_encodeProdList, length_encodeProdList,
      SimpleGraph.length_encodeFinGraph, length_unaryUnit, length_unaryUnit]
  rw [mem_boundedHuntingLanguage_iff]; simp only [V, Polynomial.eval_pow, Polynomial.eval_X,
    hlen_enc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hl, hbh⟩
    rw [boundedHuntingNumber_le_iff I.1.1.2.toDigraph hl I.2,
      isBoundedWinningStrategy_iff_last hl] at hbh
    obtain ⟨W, hW, hR⟩ := hbh; classical
    let row (t : Fin I.1.2) := (List.finRange I.1.1.1).map fun v ↦ decide (v ∈ W t.1)
    let Wbits := (List.finRange I.1.2).flatMap row
    have hrow_len : ∀ t, (row t).length = I.1.1.1 := fun _ ↦ by simp [row]
    have hWlen : Wbits.length = I.1.2 * I.1.1.1 := by
      simp [Wbits, List.length_flatMap, List.map_const', List.sum_replicate, hrow_len]
    have hWget : ∀ t < I.1.2, ∀ v : Fin I.1.1.1,
        Wbits.getD (t * I.1.1.1 + v.1) false = true ↔ v ∈ W t := fun t ht v ↦ by
      rw [List.getD_eq_getElem?_getD,
        getElem?_flatMap_const hrow_len (List.finRange I.1.2) t v.1 v.2]; simp [ht, row, v.2]
    have hWbound : Wbits.length ≤ (I.1.1.1 * I.1.1.1 + I.1.2 + I.2) ^ 2 := by
      rw [hWlen, sq]; exact Nat.mul_le_mul (by omega) (le_trans (Nat.le_mul_self _) (by omega))
    refine ⟨Wbits, hWbound, ⟨hl, fun t ht ↦ ?_⟩, (btEval_iff hl Wbits).mpr ?_⟩
    · rw [count_range_ncard I.1.1.1 _ (W t) (hWget t ht)]; exact (hW t ht).2
    · rw [← hR]
      exact rabbitTerritory_eq_of_agree _ _ fun s hs ↦ by ext v; exact hWget s (by omega) v
  · rintro ⟨Wbits, _, ⟨hl, hcnt⟩, heval⟩
    refine ⟨hl, (boundedHuntingNumber_le_iff _ hl _).mpr ((isBoundedWinningStrategy_iff_last hl).mpr
      ⟨btStrategy I.1.1 Wbits, fun t ht ↦ ⟨Set.toFinite _, ?_⟩, (btEval_iff hl Wbits).mp heval⟩)⟩
    rw [← count_range_ncard I.1.1.1 (fun v ↦ Wbits.getD (t * I.1.1.1 + v) false)
      (btStrategy I.1.1 Wbits t) fun _ ↦ Iff.rfl]; exact hcnt t ht

private lemma polyTime_simpleG :
    ComputableInPolyTime encodeSimpleHunting SimpleGraph.encodeFinGraph Prod.fst :=
  polyTime_comp_encode encodeSimpleHunting_def pfst
private lemma polyTime_simpleK :
    ComputableInPolyTime encodeSimpleHunting unaryUnit Prod.snd :=
  polyTime_comp_encode encodeSimpleHunting_def psnd

/-- **Theorem 5.11 (`InNP`, fixed `l`)**: for every `l : ℕ`, `boundedHuntingFixedLanguage l` is
in `NP`. -/
theorem boundedHuntingFixedLanguage_inNP (l : ℕ) :
    InNP encodeSimpleHunting (boundedHuntingFixedLanguage l) :=
  InNP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨fun I ↦ ((I.1, l), I.2),
    polyTime_reencode_out (eb₂ := encodeBoundedHunting)
      ((polyTime_simpleG.prodMk (pconst l)).prodMk polyTime_simpleK)
      fun _ ↦ encodeBoundedHunting_def _, fun _ ↦ by simp⟩) boundedHuntingLanguage_inNP

end BoundedHuntingInNP

section Proposition59

private def yesSimpleInstance : SimpleHuntingInstance := (⟨1, ⊤⟩, 1)
private def noSimpleInstance : SimpleHuntingInstance := (⟨2, ⊤⟩, 0)
private lemma yesSimpleInstance_mem {l : ℕ} (hl : 1 ≤ l) :
    yesSimpleInstance ∈ boundedHuntingFixedLanguage l := by
  rw [mem_boundedHuntingFixedLanguage_iff]
  exact ⟨hl, (boundedHuntingNumber_antitone _ le_rfl hl).trans_eq (by
    simpa [yesSimpleInstance] using boundedHuntingNumber_one (⊤ : SimpleGraph (Fin 1)).toDigraph)⟩
private lemma noSimpleInstance_not_mem (l : ℕ) :
    noSimpleInstance ∉ boundedHuntingFixedLanguage l := by
  rw [mem_boundedHuntingFixedLanguage_iff]; rintro ⟨hl, hle⟩
  have := huntingNumber_completeGraph (n := 2) (by decide)
  have := huntingNumber_le_boundedHuntingNumber (⊤ : SimpleGraph (Fin 2)).toDigraph hl
  dsimp only [noSimpleInstance] at hle; omega
private lemma ite_constBranch_iff (l₁ l₂ : ℕ) {m : ℕ} (dm : SimpleGraph.FinGraph → Bool)
    (hdm : ∀ G, boundedHuntingNumber G.2.toDigraph l₁ ≤ m ↔ dm G = true)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) {I : SimpleHuntingInstance} (hm : I.2 = m) :
    I ∈ boundedHuntingFixedLanguage l₁ ↔ (if dm I.1 then yesSimpleInstance else noSimpleInstance)
      ∈ boundedHuntingFixedLanguage l₂ := by
  rw [mem_boundedHuntingFixedLanguage_iff, hm, hdm I.1]
  by_cases h : dm I.1 = true <;>
    simp [hl₁, h, yesSimpleInstance_mem hl₂, noSimpleInstance_not_mem l₂]

private lemma polyTime_ite_lt {l₀ l₁ : ℕ} (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) :
    ∀ m {g : SimpleHuntingInstance → SimpleHuntingInstance},
      ComputableInPolyTime encodeSimpleHunting encodeSimpleHunting g →
      (∀ I, m ≤ I.2 → (I ∈ boundedHuntingFixedLanguage l₀ ↔
        g I ∈ boundedHuntingFixedLanguage l₁)) →
      PolyTimeManyOneReducible encodeSimpleHunting encodeSimpleHunting
        (boundedHuntingFixedLanguage l₀) (boundedHuntingFixedLanguage l₁)
  | 0, g, hgP, hgIff => polyTimeManyOneReducible_iff.mpr ⟨g, hgP, fun I ↦ hgIff I (Nat.zero_le _)⟩
  | m + 1, g, hgP, hgIff => by
    obtain ⟨d, hd, hdP⟩ := inP_iff.mp (boundedHuntingNumber_fixed_const_inP l₀ m hl₀)
    refine polyTime_ite_lt hl₀ hl₁ m (g := fun I ↦
        if I.2 = m then if d I.1 then yesSimpleInstance else noSimpleInstance else g I)
      ((ComputableInPolyTime.ite (peq polyTime_simpleK (pconst m)) (ComputableInPolyTime.ite
        (polyTime_simpleG.comp hdP) (pconst yesSimpleInstance) (pconst noSimpleInstance))
        hgP).of_eq fun _ ↦ by simp only [decide_eq_true_eq, Function.comp_apply])
      fun I hm ↦ if heq : I.2 = m then by
          simpa [heq] using ite_constBranch_iff l₀ l₁ d (fun G ↦ by simpa using hd G) hl₀ hl₁ heq
        else by simp only [heq, ↓reduceIte]; exact hgIff I (by omega)

private lemma polyTime_shI2 : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeSimpleHunting unaryUnit) unaryUnit) encodeSimpleHunting
    (·.1.1) :=
  (pfst (ea := encodeProdList encodeSimpleHunting unaryUnit) (eb := unaryUnit)).comp
    (pfst (ea := encodeSimpleHunting) (eb := unaryUnit))

private lemma polyTime_finGraph_blockSum {extra : SimpleHuntingInstance → ℕ}
    (hextra : ComputableInPolyTime encodeSimpleHunting unaryUnit extra)
    {tailAdj : (SimpleHuntingInstance × ℕ) × ℕ → Bool}
    (htail : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeSimpleHunting unaryUnit) unaryUnit) encodeBool tailAdj)
    {F : SimpleHuntingInstance → SimpleGraph.FinGraph} (hF_n : ∀ I, (F I).1 = I.1.1 + extra I)
    (hF_adj : ∀ I (u v : Fin (F I).1), (F I).2.Adj u v ↔
      (∃ (hx : u.1 < I.1.1) (hy : v.1 < I.1.1), I.1.2.Adj ⟨u.1, hx⟩ ⟨v.1, hy⟩) ∨
        (I.1.1 ≤ u.1 ∧ I.1.1 ≤ v.1 ∧ tailAdj ((I, u.1), v.1) = true)) :
    ComputableInPolyTime encodeSimpleHunting SimpleGraph.encodeFinGraph F := by
  let enc2 := encodeProdList (encodeProdList encodeSimpleHunting unaryUnit) unaryUnit
  have hn : ComputableInPolyTime encodeSimpleHunting unaryUnit (·.1.1) :=
    polyTime_simpleG.comp polyTime_finGraph_n
  have hn2 := polyTime_shI2.comp hn
  have hu2 : ComputableInPolyTime enc2 unaryUnit (·.1.2) := pfst.comp psnd
  have hadj : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ if q.1.2 < q.1.1.1.1 then if q.2 < q.1.1.1.1 then
          (SimpleGraph.encodeFinGraph q.1.1.1).getD (q.1.2 * q.1.1.1.1 + q.2) false else false
        else if q.1.1.1.1 ≤ q.2 then tailAdj q else false) :=
    (ComputableInPolyTime.ite (plt hu2 hn2) (ComputableInPolyTime.ite (plt psnd hn2)
      (pgetD (polyTime_shI2.comp (polyTime_simpleG.comp polyTime_finGraph_bits))
        (padd (pmul hu2 hn2) psnd)) (pconst false))
      (ComputableInPolyTime.ite (ple hn2 psnd) htail (pconst false))).of_eq
      fun _ ↦ by simp only [decide_eq_true_eq, Function.comp_apply]
  refine polyTime_finGraph (padd hn hextra) hadj fun I ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def, ← hF_n I]
  refine flatMap_finRange_eq_range _ _ _ fun u ↦ map_finRange_eq_range _ _ _ fun v ↦ ?_
  classical
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, hF_adj I u v]; dsimp only
  by_cases hu : u.1 < I.1.1 <;> by_cases hv : v.1 < I.1.1
  · let _ := Classical.decRel I.1.2.Adj
    conv_rhs => simp only [hu, hv, ↓reduceIte, encodeFinGraph_getD_entry I.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩]
    rw [decide_eq_true_eq]
    exact ⟨fun h ↦ h.elim (fun ⟨_, _, a⟩ ↦ a) (fun ⟨h, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨hu, hv, h⟩⟩
  · conv_rhs => simp only [hu, hv, ↓reduceIte, Bool.false_eq_true]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hy, _⟩ ↦ by omega) (fun ⟨hx, _⟩ ↦ by omega), False.elim⟩
  · conv_rhs => simp only [hu, show ¬ I.1.1 ≤ v.1 by omega, ↓reduceIte, Bool.false_eq_true]
    exact ⟨fun h ↦ h.elim (fun ⟨hx, _, _⟩ ↦ by omega) (fun ⟨_, hy, _⟩ ↦ by omega), False.elim⟩
  · conv_rhs => simp only [hu, not_lt.mp hv, ↓reduceIte]
    exact ⟨fun h ↦ h.elim (fun ⟨hx, _⟩ ↦ (hu hx).elim) (fun ⟨_, _, h⟩ ↦ h),
      fun h ↦ Or.inr ⟨not_lt.mp hu, not_lt.mp hv, h⟩⟩

private def sumFinEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) where
  toFun | .inl i => ⟨i.1, by omega⟩ | .inr j => ⟨n + j.1, by omega⟩
  invFun x := if h : x.1 < n then .inl ⟨x.1, h⟩ else .inr ⟨x.1 - n, by omega⟩
  left_inv x := by rcases x with i | j <;> [simp [i.2]; simp [show ¬ n + j.1 < n by omega]]
  right_inv x := by dsimp; split_ifs <;> [exact Fin.ext rfl; exact Fin.ext (by dsimp; omega)]
private def sumCompleteGraph (G : SimpleGraph.FinGraph) (k : ℕ) : SimpleGraph (Fin (G.1 + k)) where
  Adj x y := (∃ (hx : x.1 < G.1) (hy : y.1 < G.1), G.2.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
    (G.1 ≤ x.1 ∧ G.1 ≤ y.1 ∧ x ≠ y)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy, a⟩ ↦ Or.inl ⟨hy, hx, a.symm⟩)
    (fun ⟨hx, hy, e⟩ ↦ Or.inr ⟨hy, hx, e.symm⟩)⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨hx, _, a⟩ ↦ G.2.loopless.irrefl ⟨x.1, hx⟩ a)
    (fun ⟨_, _, e⟩ ↦ e rfl)⟩
private def sumCompleteFinGraph (G : SimpleGraph.FinGraph) (k : ℕ) : SimpleGraph.FinGraph :=
  ⟨G.1 + k, sumCompleteGraph G k⟩
private def sumCompleteFinGraph_iso (G : SimpleGraph.FinGraph) (k : ℕ) :
    (G.2 ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph.Iso (sumCompleteGraph G k).toDigraph where
  toEquiv := sumFinEquiv G.1 k
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp only [SimpleGraph.toDigraph_adj] <;>
      dsimp only [RelIso.coe_fn_toEquiv, sumFinEquiv, sumCompleteGraph, Equiv.coe_fn_mk]
    · simp only [SimpleGraph.sum_adj_inl]
      exact ⟨fun h ↦ h.elim (fun ⟨_, _, a⟩ ↦ a) (fun ⟨h, _⟩ ↦ by omega),
        fun h ↦ Or.inl ⟨u.2, v.2, h⟩⟩
    · simp only [SimpleGraph.not_adj_sum_inl_inr, iff_false]
      rintro (⟨_, hy, _⟩ | ⟨hx, _⟩) <;> omega
    · simp only [show ¬ (G.2 ⊕g (⊤ : SimpleGraph (Fin k))).Adj (.inr u) (.inl v) from
        fun h ↦ SimpleGraph.not_adj_sum_inl_inr v u h.symm, iff_false]
      rintro (⟨hx, _, _⟩ | ⟨_, hy, _⟩) <;> omega
    · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.elim (fun ⟨hx, _⟩ ↦ by omega) (fun ⟨_, _, hne⟩ e ↦ hne (e ▸ rfl)),
        fun hne ↦ Or.inr ⟨by omega, by omega, by simp [Fin.ext_iff, Fin.val_ne_iff.mpr hne]⟩⟩

/-- **Proposition 5.9 (NP-hardness)**: deciding `h(G, 3) ≤ k` is NP-hard under
`encodeSimpleHunting`. -/
theorem boundedHuntingFixedLanguage_three_isNPHard :
    IsNPHard encodeSimpleHunting (boundedHuntingFixedLanguage 3) := by
  let enc2 := encodeProdList (encodeProdList encodeSimpleHunting unaryUnit) unaryUnit
  have hsumG : ComputableInPolyTime encodeSimpleHunting SimpleGraph.encodeFinGraph
      (fun I ↦ sumCompleteFinGraph I.1 I.2) := polyTime_finGraph_blockSum polyTime_simpleK
    (peq (pfst.comp psnd : ComputableInPolyTime enc2 unaryUnit _) psnd).not (fun _ ↦ rfl)
    fun _ _ _ ↦ by simp [sumCompleteFinGraph, sumCompleteGraph, Fin.ext_iff]
  refine boundedHuntingFixedLanguage_two_isNPHard.of_manyOneReducible
    (polyTime_ite_lt (by decide) (by decide) 4 (g := fun I ↦ (sumCompleteFinGraph I.1 I.2, I.2))
      (polyTime_reencode_out (eb₂ := encodeSimpleHunting) (hsumG.prodMk polyTime_simpleK)
        fun _ ↦ encodeSimpleHunting_def _) fun I hk4 ↦ ?_)
  simp only [mem_boundedHuntingFixedLanguage_iff, Nat.one_le_ofNat, true_and, sumCompleteFinGraph]
  rw [boundedHuntingNumber_congr_iso (sumCompleteFinGraph_iso I.1 I.2) 3]
  exact boundedHuntingNumber_sum_completeGraph_three_iff I.1.2 hk4

/-- **Proposition 5.9 (NP-completeness)**: `boundedHuntingFixedLanguage 3` is unconditionally
NP-complete under `encodeSimpleHunting`. -/
theorem boundedHuntingFixedLanguage_three_isNPComplete :
    IsNPComplete encodeSimpleHunting (boundedHuntingFixedLanguage 3) :=
  isNPComplete_iff.mpr
    ⟨boundedHuntingFixedLanguage_inNP 3, boundedHuntingFixedLanguage_three_isNPHard⟩

end Proposition59

section Lemma510

private lemma rabbitTerritory_sum_eq_empty_iff {V U : Type*} (G : SimpleGraph V)
    (H : SimpleGraph U) (W : ℕ → Set (V ⊕ U)) (t : ℕ) :
    rabbitTerritory (G ⊕g H).toDigraph Set.univ W t = ∅ ↔
      rabbitTerritory G.toDigraph Set.univ (fun s ↦ Sum.inl ⁻¹' W s) t = ∅ ∧
        rabbitTerritory H.toDigraph Set.univ (fun s ↦ Sum.inr ⁻¹' W s) t = ∅ := by
  have hpre : ∀ t, Sum.inl ⁻¹' rabbitTerritory (G ⊕g H).toDigraph Set.univ W t =
        rabbitTerritory G.toDigraph Set.univ (fun s ↦ Sum.inl ⁻¹' W s) t ∧
      Sum.inr ⁻¹' rabbitTerritory (G ⊕g H).toDigraph Set.univ W t =
        rabbitTerritory H.toDigraph Set.univ (fun s ↦ Sum.inr ⁻¹' W s) t := fun t ↦ by
    induction t with
    | zero => exact ⟨by ext; simp, by ext; simp⟩
    | succ t ih =>
      refine ⟨?_, ?_⟩ <;> ext x <;> simp only [rabbitTerritory_succ, Set.mem_preimage,
        Set.mem_sdiff, Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj]
      · exact ⟨by rintro ⟨⟨y | y, hy, h⟩, hx⟩ <;>
            [exact ⟨⟨y, by rwa [← ih.1], SimpleGraph.sum_adj_inl.mp h⟩, hx⟩;
             exact (SimpleGraph.not_adj_sum_inl_inr x y h.symm).elim],
          fun ⟨⟨y, hy, h⟩, hx⟩ ↦
            ⟨⟨.inl y, by rwa [← Set.mem_preimage, ih.1], SimpleGraph.sum_adj_inl.mpr h⟩, hx⟩⟩
      · exact ⟨by rintro ⟨⟨y | y, hy, h⟩, hx⟩ <;>
            [exact (SimpleGraph.not_adj_sum_inl_inr y x h).elim;
             exact ⟨⟨y, by rwa [← ih.2], SimpleGraph.sum_adj_inr.mp h⟩, hx⟩],
          fun ⟨⟨y, hy, h⟩, hx⟩ ↦
            ⟨⟨.inr y, by rwa [← Set.mem_preimage, ih.2], SimpleGraph.sum_adj_inr.mpr h⟩, hx⟩⟩
  rw [← (hpre t).1, ← (hpre t).2]
  exact ⟨fun h ↦ by simp [h], fun ⟨hL, hR⟩ ↦ by
    ext (x | x) <;> [simpa using Set.eq_empty_iff_forall_notMem.mp hL x;
      simpa using Set.eq_empty_iff_forall_notMem.mp hR x]⟩

private lemma ncard_sum_eq {V U : Type*} [Finite V] [Finite U] (S : Set (V ⊕ U)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have hd : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, a⟩ ⟨_, _, b⟩ ↦ by cases a.trans b.symm
  have hS : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by ext (x | x) <;> simp
  conv_lhs => rw [hS, Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Gadget graph `T` for Lemma 5.10 (`lplus2`), obtained by joining a `k`-clique `K_k` with an
independent set `I_{k+1}` of size `k + 1`. -/
def gadgetT (k : ℕ) : SimpleGraph (Fin k ⊕ Fin (k + 1)) :=
  (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (k + 1)))

@[simp] private lemma gadgetT_adj_inl {k : ℕ} (u₁ u₂ : Fin k) :
    (gadgetT k).Adj (.inl u₁) (.inl u₂) ↔ u₁ ≠ u₂ := Iff.rfl
@[simp] private lemma gadgetT_adj_inr {k : ℕ} (w₁ w₂ : Fin (k + 1)) :
    ¬ (gadgetT k).Adj (.inr w₁) (.inr w₂) := not_false
@[simp] private lemma gadgetT_adj_inl_inr {k : ℕ} (u : Fin k) (w : Fin (k + 1)) :
    (gadgetT k).Adj (.inl u) (.inr w) := trivial
@[simp] private lemma gadgetT_adj_inr_inl {k : ℕ} (w : Fin (k + 1)) (u : Fin k) :
    (gadgetT k).Adj (.inr w) (.inl u) := trivial

/-- **Observation `(*)`** (`mainTCS.tex:573`): if `S` contains either two distinct vertices of
`K_k` or one vertex of `K_k` and one vertex of `I_{k+1}`, then `N_T(S) = V(T)`. -/
theorem gadgetT_outImage_eq_univ {k : ℕ} {S : Set (Fin k ⊕ Fin (k + 1))}
    (hS : (∃ u₁ u₂ : Fin k, u₁ ≠ u₂ ∧ .inl u₁ ∈ S ∧ .inl u₂ ∈ S) ∨
      (∃ (u : Fin k) (w : Fin (k + 1)), .inl u ∈ S ∧ .inr w ∈ S)) :
    (gadgetT k).toDigraph.outImage S = Set.univ := by
  ext (x | x) <;> simp only [Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj, Set.mem_univ,
    iff_true]
  · rcases hS with ⟨u₁, u₂, hne, hu₁, hu₂⟩ | ⟨u, w, _, hw⟩
    · exact if hxu : u₁ = x then ⟨.inl u₂, hu₂, by simp [hxu ▸ hne.symm]⟩
        else ⟨.inl u₁, hu₁, by simp [hxu]⟩
    · exact ⟨.inr w, hw, trivial⟩
  · rcases hS with ⟨u₁, _, _, hu₁, _⟩ | ⟨u, _, hu, _⟩ <;> exact ⟨.inl _, by assumption, trivial⟩

private lemma gadgetT_outImage_univ {k : ℕ} (hk : 3 ≤ k) :
    (gadgetT k).toDigraph.outImage Set.univ = Set.univ :=
  gadgetT_outImage_eq_univ (Or.inr ⟨⟨0, by omega⟩, ⟨0, by omega⟩, trivial, trivial⟩)
private lemma gadgetT_outImage_singleton_inl {k : ℕ} (v : Fin k) :
    (gadgetT k).toDigraph.outImage {.inl v} = ({.inl v} : Set (Fin k ⊕ Fin (k + 1)))ᶜ := by
  ext (x | x) <;> simp [ne_comm]
private lemma gadgetT_outImage_subset_inl {k : ℕ} {S : Set (Fin k ⊕ Fin (k + 1))}
    (hS : S ⊆ Set.range Sum.inl) :
    S.Subsingleton ∨ (gadgetT k).toDigraph.outImage S = Set.univ := by
  by_cases hsub : S.Subsingleton
  · exact Or.inl hsub
  · obtain ⟨_, ha, _, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
    obtain ⟨u₁, rfl⟩ := hS ha; obtain ⟨u₂, rfl⟩ := hS hb
    exact Or.inr (gadgetT_outImage_eq_univ (Or.inl ⟨u₁, u₂, fun h ↦ hab (h ▸ rfl), ha, hb⟩))
private lemma gadgetT_outImage_inr {k : ℕ} {S : Set (Fin k ⊕ Fin (k + 1))}
    (hSub : S ⊆ Set.range Sum.inr) (hNe : S.Nonempty) :
    (gadgetT k).toDigraph.outImage S = Set.range Sum.inl := by
  obtain ⟨_, hy⟩ := hNe; obtain ⟨w, rfl⟩ := hSub hy; ext (x | x)
  · exact iff_of_true ⟨.inr w, hy, trivial⟩ (Set.mem_range_self x)
  · simp only [Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj, Set.mem_range,
      reduceCtorEq, exists_false, iff_false, not_exists, not_and]
    intro z hz; obtain ⟨w', rfl⟩ := hSub hz; exact not_false
private lemma gadgetT_exists_inr_notMem {k : ℕ} {S : Set (Fin k ⊕ Fin (k + 1))}
    (hS : S.ncard ≤ k) : ∃ w : Fin (k + 1), .inr w ∉ S := by
  by_contra h; push Not at h
  have hc := (Set.ncard_le_ncard (Set.range_subset_iff.mpr h) (Set.toFinite _)).trans hS
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin] at hc; omega

private lemma gadgetT_min_outImage_ne_univ {k l j r : ℕ} (hk : 3 ≤ k) (hjr : j ≤ r) (hr : r < l + 1)
    {C : ℕ → Set (Fin k ⊕ Fin (k + 1))} (hCne : (C j).Nonempty)
    (hCmin : ∀ C' : ℕ → Set (Fin k ⊕ Fin (k + 1)), (∀ s < l + 2, C' s ⊆ C s) →
      rabbitTerritory (gadgetT k).toDigraph Set.univ C' (l + 1) = ∅ → ∀ s < l + 2, C' s = C s)
    (hRT_win : rabbitTerritory (gadgetT k).toDigraph Set.univ C (l + 1) = ∅) :
    (gadgetT k).toDigraph.outImage (rabbitTerritory (gadgetT k).toDigraph Set.univ C r) ≠
      Set.univ := by
  intro houtr; let C' : ℕ → Set (Fin k ⊕ Fin (k + 1)) := fun i ↦ if i ≤ r then ∅ else C i
  have hRT'_le : ∀ t ≤ r, rabbitTerritory (gadgetT k).toDigraph Set.univ C' t = Set.univ := by
    intro t ht; induction t with | zero => simp [C'] | succ t ih =>
      rw [rabbitTerritory_succ, ih (by omega), gadgetT_outImage_univ hk]; simp [C', ht]
  have hRT'_ge : ∀ i, r + 1 ≤ i → rabbitTerritory (gadgetT k).toDigraph Set.univ C' i =
      rabbitTerritory (gadgetT k).toDigraph Set.univ C i := fun i hi ↦ by
    induction i, hi using Nat.le_induction with
    | base => rw [rabbitTerritory_succ, rabbitTerritory_succ, hRT'_le r le_rfl,
        gadgetT_outImage_univ hk, houtr]; simp [C']
    | succ i _ ih =>
      rw [rabbitTerritory_succ, rabbitTerritory_succ, ih]; simp [C', show ¬ i + 1 ≤ r by omega]
  exact hCne.ne_empty (by simpa [C', hjr] using (hCmin C' (fun i _ ↦ by
    dsimp [C']; split_ifs <;> simp) ((hRT'_ge (l + 1) (by omega)).trans hRT_win) j (by omega)).symm)

private lemma gadgetT_step_from_I {k l j t : ℕ} (hk : 3 ≤ k) (hjt : j ≤ t) (ht : t < l + 1)
    {C : ℕ → Set (Fin k ⊕ Fin (k + 1))} (hCle : ∀ s < l + 2, (C s).ncard ≤ k)
    (hCne : (C j).Nonempty)
    (hCmin : ∀ C' : ℕ → Set (Fin k ⊕ Fin (k + 1)), (∀ s < l + 2, C' s ⊆ C s) →
      rabbitTerritory (gadgetT k).toDigraph Set.univ C' (l + 1) = ∅ → ∀ s < l + 2, C' s = C s)
    (hRT_win : rabbitTerritory (gadgetT k).toDigraph Set.univ C (l + 1) = ∅)
    (hRT_t : rabbitTerritory (gadgetT k).toDigraph Set.univ C t = Set.range Sum.inr) :
    let K : Set (Fin k ⊕ Fin (k + 1)) := Set.range Sum.inl
    C (t + 1) = K ∨ ((∃ v : Fin k, K \ {.inl v} ⊆ C (t + 1)) ∧ t + 2 < l + 1 ∧
      rabbitTerritory (gadgetT k).toDigraph Set.univ C (t + 2) = Set.range Sum.inr) := by
  intro K; set RT := rabbitTerritory (gadgetT k).toDigraph Set.univ C
  have hR_succ (s) : RT (s + 1) = (gadgetT k).toDigraph.outImage (RT s) \ C (s + 1) :=
    rabbitTerritory_succ _ _ _ _
  have hKcard : K.ncard = k := by simp [K, Set.ncard_range_of_injective Sum.inl_injective]
  have hRT1 : RT (t + 1) = K \ C (t + 1) := by
    rw [hR_succ, hRT_t,
      gadgetT_outImage_inr Set.Subset.rfl ⟨.inr ⟨0, by omega⟩, Set.mem_range_self _⟩]
  by_cases h1 : RT (t + 1) = ∅
  · left; rw [hRT1, Set.sdiff_eq_empty] at h1
    exact (Set.eq_of_subset_of_ncard_le h1
      (by rw [hKcard]; exact hCle (t + 1) (by omega)) (Set.toFinite _)).symm
  · right; have hlt1 : t + 1 < l + 1 := lt_of_le_of_ne ht fun heq ↦ h1 (heq ▸ hRT_win)
    have hsub1 : RT (t + 1) ⊆ K := hRT1 ▸ Set.sdiff_subset
    have hcard1 : (RT (t + 1)).ncard = 1 :=
      (gadgetT_outImage_subset_inl hsub1).elim
        (fun hs ↦ Set.ncard_eq_one.mpr (hs.eq_empty_or_singleton.resolve_left h1))
        fun hu ↦ (gadgetT_min_outImage_ne_univ hk (by omega) hlt1 hCne hCmin hRT_win hu).elim
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard1
    obtain ⟨v, rfl⟩ := hsub1 (hx ▸ Set.mem_singleton x)
    have hKsub : K \ {.inl v} ⊆ C (t + 1) := fun y hy ↦ by
      by_contra hyC; exact hy.2 (hx ▸ hRT1.symm ▸ ⟨hy.1, hyC⟩)
    have hout1 : (gadgetT k).toDigraph.outImage (RT (t + 1)) = ({.inl v} : Set _)ᶜ :=
      hx ▸ gadgetT_outImage_singleton_inl v
    have hRT2 : RT (t + 2) = ({.inl v} : Set _)ᶜ \ C (t + 2) := by rw [hR_succ, hout1]
    obtain ⟨w, hwC⟩ := gadgetT_exists_inr_notMem (hCle (t + 2) (by omega))
    have hzRT2 : .inr w ∈ RT (t + 2) := by rw [hRT2]; exact ⟨by simp, hwC⟩
    have hlt2 : t + 2 < l + 1 := lt_of_le_of_ne (by omega) fun heq ↦ by
      rw [heq, hRT_win] at hzRT2; exact hzRT2
    have hno_inl : ∀ u : Fin k, .inl u ∉ RT (t + 2) := fun u hu ↦
      gadgetT_min_outImage_ne_univ hk (by omega) hlt2 hCne hCmin hRT_win
        (gadgetT_outImage_eq_univ (Or.inr ⟨u, w, hu, hzRT2⟩))
    let C' : ℕ → Set (Fin k ⊕ Fin (k + 1)) :=
      fun i ↦ if i = t + 2 then C (t + 2) ∩ (K \ {.inl v}) else C i
    have hpre : rabbitTerritory (gadgetT k).toDigraph Set.univ C' (t + 1) = RT (t + 1) :=
      rabbitTerritory_eq_of_agree _ _ fun s hs ↦ by simp [C', show s ≠ t + 2 by omega]
    have hRT'_2 : rabbitTerritory (gadgetT k).toDigraph Set.univ C' (t + 2) =
        Set.range Sum.inr := by
      rw [rabbitTerritory_succ, hpre, hout1]; ext (u | y)
      · by_cases huv : u = v
        · simp [C', K, huv]
        · have huc : .inl u ∈ C (t + 2) := Classical.byContradiction fun hc ↦
            hno_inl u (by rw [hRT2]; exact ⟨by simp [huv], hc⟩)
          simp [C', K, huv, huc]
      · simp [C', K]
    have hsub2 : RT (t + 2) ⊆ Set.range Sum.inr := by
      rintro (u | y) h <;> [exact (hno_inl u h).elim; exact Set.mem_range_self y]
    have hge : ∀ i, t + 3 ≤ i → rabbitTerritory (gadgetT k).toDigraph Set.univ C' i = RT i := by
      intro i hi; induction i, hi using Nat.le_induction with
      | base => rw [show t + 3 = (t + 2) + 1 by omega, rabbitTerritory_succ, hR_succ, hRT'_2,
          gadgetT_outImage_inr Set.Subset.rfl ⟨.inr w, Set.mem_range_self w⟩,
          gadgetT_outImage_inr hsub2 ⟨.inr w, hzRT2⟩]; simp [C']
      | succ i _ ih => rw [rabbitTerritory_succ, hR_succ, ih]; simp [C', show i ≠ t + 1 by omega]
    have hC2_sub : C (t + 2) ⊆ K \ {.inl v} := (hCmin C' (fun i _ ↦ by
      by_cases hi : i = t + 2 <;> simp [C', hi]) ((hge (l + 1) (by omega)).trans hRT_win)
      (t + 2) (by omega)) ▸ by simp [C']
    refine ⟨⟨v, hKsub⟩, hlt2, ?_⟩; ext (u | y)
    · simpa using hno_inl u
    · have hyC : .inr y ∉ C (t + 2) := fun h ↦ by rcases hC2_sub h with ⟨⟨_, h'⟩, _⟩; cases h'
      simp [hRT2, hyC]

private lemma rabbitTerritory_empty_of_lift {V : Type*} (G : SimpleGraph V) {W A : ℕ → Set V}
    {m₁ m₂ : ℕ} (hA : rabbitTerritory G.toDigraph Set.univ A m₂ = ∅)
    (hlift : ∀ w, IsFiniteEscapeWalk G.toDigraph Set.univ W m₁ w →
      ∃ w', IsFiniteEscapeWalk G.toDigraph Set.univ A m₂ w') :
    rabbitTerritory G.toDigraph Set.univ W m₁ = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk]
  rintro ⟨w, hw⟩; obtain ⟨w', hw'⟩ := hlift w hw
  exact Set.not_nonempty_empty
    (hA ▸ (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk _ _ _ _).mpr ⟨w', hw'⟩)

private lemma escapeWalk_extend_bounce {V : Type*} (G : SimpleGraph V) {A W : ℕ → Set V}
    {l : ℕ} (hl : 2 ≤ l) (h0 : ∀ t < l - 1, W t = A t)
    (h1 : A (l - 1) = ∅ ∨ W (l - 1) = A (l - 1)) (h2 : A l = ∅)
    (h3 : A (l + 1) = ∅ ∨ W (l - 1) = A (l + 1))
    (hRG : rabbitTerritory G.toDigraph Set.univ A (l + 1) = ∅) :
    rabbitTerritory G.toDigraph Set.univ W (l - 1) = ∅ := by
  refine rabbitTerritory_empty_of_lift G hRG fun walk hwalk ↦ ?_
  rw [isFiniteEscapeWalk_iff] at hwalk; obtain ⟨_, hwW, hwA⟩ := hwalk
  let w' (t : ℕ) := if t ≤ l - 1 then walk t else if t = l then walk (l - 2) else walk (l - 1)
  refine ⟨w', isFiniteEscapeWalk_iff.mpr ⟨Set.mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rcases (by omega : t < l - 1 ∨ t = l - 1 ∨ t = l ∨ t = l + 1) with hlt | rfl | htl | rfl
    · simpa [w', show t ≤ l - 1 by omega, h0 t hlt] using hwW t (by omega)
    · rcases h1 with hA | hW <;>
        [simp [w', hA]; simpa [w', ← hW] using hwW (l - 1) le_rfl]
    · simp [w', htl, show ¬ l ≤ l - 1 by omega, h2]
    · rcases h3 with hA | hW <;> [simp [w', show ¬ l + 1 ≤ l - 1 by omega, hA];
        simpa [w', show ¬ l + 1 ≤ l - 1 by omega, ← hW] using hwW (l - 1) le_rfl]
  · rcases (by omega : t + 1 ≤ l - 1 ∨ t = l - 1 ∨ t = l) with hlt | rfl | htl
    · simpa [w', show t ≤ l - 1 by omega, hlt] using hwA t (by omega)
    · have hadj := (SimpleGraph.toDigraph_adj G _ _).mp (hwA (l - 2) (by omega))
      rw [show l - 2 + 1 = l - 1 by omega] at hadj
      simpa [w', show l - 1 + 1 = l by omega, show ¬ l ≤ l - 1 by omega] using
        (SimpleGraph.toDigraph_adj G _ _).mpr hadj.symm
    · simpa [w', htl, show ¬ l ≤ l - 1 by omega, show ¬ l + 1 ≤ l - 1 by omega,
        show l + 1 ≠ l by omega, show l - 2 + 1 = l - 1 by omega] using hwA (l - 2) (by omega)

private lemma univ_subset_of_empty_two_rounds {V : Type*} (G : SimpleGraph V)
    (hnoiso : ∀ x : V, ∃ y : V, G.Adj x y) {A : ℕ → Set V} {i j : ℕ}
    (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))
    (hAi : A i = ∅) (hAj : A j = ∅)
    (hRG : rabbitTerritory G.toDigraph Set.univ A 2 = ∅) :
    ∃ m, m < 3 ∧ A m = Set.univ := by
  have hall : ∀ x : V, x ∈ A (if i = 0 then 2 else 0) := fun x ↦ by
    by_contra hx
    obtain ⟨y, hadj⟩ := hnoiso x
    have hx0 : x ∈ rabbitTerritory G.toDigraph Set.univ A 0 := by
      rw [rabbitTerritory_zero]; refine ⟨Set.mem_univ _, ?_⟩
      rcases hij with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [simp [hAi]; exact hx]
    have hy1 : y ∈ rabbitTerritory G.toDigraph Set.univ A 1 := by
      rw [rabbitTerritory_succ]
      refine ⟨⟨x, hx0, (SimpleGraph.toDigraph_adj G _ _).mpr hadj⟩, ?_⟩
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> simp [hAi, hAj]
    have hx2 : x ∈ rabbitTerritory G.toDigraph Set.univ A 2 := by
      rw [rabbitTerritory_succ]
      refine ⟨⟨y, hy1, (SimpleGraph.toDigraph_adj G _ _).mpr hadj.symm⟩, ?_⟩
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hx; simp [hAj]]
    rw [hRG] at hx2; exact hx2
  rcases hij with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨2, by decide, Set.eq_univ_of_forall fun x ↦ by simpa using hall x⟩
  · exact ⟨0, by decide, Set.eq_univ_of_forall fun x ↦ by simpa using hall x⟩

/-- **Lemma 5.10**: for every finite simple graph `G` and `k ≥ 3`,
`h(G, l) ≤ k ↔ h(G ⊕g gadgetT k, l + 2) ≤ k` holds for all `l ≥ 2` unconditionally, and for
`l = 1` under the standing assumption that `G` has no isolated vertices. -/
theorem boundedHuntingNumber_sum_gadgetT_add_two_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    {k l : ℕ} (hk : 3 ≤ k) (hl : 1 ≤ l) (h : 2 ≤ l ∨ ∀ x : V, ∃ y : V, G.Adj x y) :
    boundedHuntingNumber G.toDigraph l ≤ k ↔
      boundedHuntingNumber (G ⊕g gadgetT k).toDigraph (l + 2) ≤ k := by
  classical
  let T := gadgetT k; let K : Set (Fin k ⊕ Fin (k + 1)) := Set.range Sum.inl
  have hKcard : K.ncard = k := by simp [K, Set.ncard_range_of_injective Sum.inl_injective]
  constructor
  · intro hle
    rw [boundedHuntingNumber_le_iff G.toDigraph hl,
      isBoundedWinningStrategy_iff_last hl] at hle
    obtain ⟨W, hW, hR⟩ := hle
    rw [boundedHuntingNumber_le_iff (G ⊕g T).toDigraph (by omega),
      isBoundedWinningStrategy_iff_last (by omega)]
    let W'' : ℕ → Set (V ⊕ (Fin k ⊕ Fin (k + 1))) :=
      fun t ↦ if t < l then Sum.inl '' W t else Sum.inr '' K
    refine ⟨W'', fun t _ ↦ ⟨Set.toFinite _, by by_cases ht : t < l <;>
        [simpa [W'', ht, Set.ncard_image_of_injective _ Sum.inl_injective] using (hW t ht).2;
         simp [W'', ht, Set.ncard_image_of_injective _ Sum.inr_injective, hKcard]]⟩, ?_⟩
    rw [rabbitTerritory_sum_eq_empty_iff]
    refine ⟨rabbitTerritory_empty_of_le (by omega : l - 1 ≤ l + 1) (hR ▸
      rabbitTerritory_eq_of_agree _ _ fun s hs ↦ by ext x; simp [W'', show s < l by omega]), ?_⟩
    have hRl : rabbitTerritory T.toDigraph Set.univ (fun s ↦ Sum.inr ⁻¹' W'' s) l ⊆
        Set.range Sum.inr := by
      rw [show l = (l - 1) + 1 by omega, rabbitTerritory_succ]
      rintro (u | w) ⟨_, hu⟩ <;>
        [exact (hu (by simp [W'', K, show ¬ l - 1 + 1 < l by omega])).elim;
         exact Set.mem_range_self w]
    rw [show l + 2 - 1 = l + 1 by omega, rabbitTerritory_succ, Set.sdiff_eq_empty]
    rintro (u | w') ⟨y, hy, hadj⟩ <;> [simp [W'', K];
      exact by obtain ⟨w, rfl⟩ := hRl hy; exact ((SimpleGraph.toDigraph_adj T _ _).mp hadj).elim]
  · intro hle
    let P (m : ℕ) := ∃ W'' : ℕ → Set (V ⊕ (Fin k ⊕ Fin (k + 1))),
      (∀ t < l + 2, (W'' t).ncard ≤ k) ∧
      rabbitTerritory (G ⊕g T).toDigraph Set.univ W'' (l + 1) = ∅ ∧
      ∑ t ∈ Finset.range (l + 2), (W'' t).ncard = m
    have hexP : ∃ m, P m := by
      rw [boundedHuntingNumber_le_iff (G ⊕g T).toDigraph (by omega),
        isBoundedWinningStrategy_iff_last (by omega)] at hle
      obtain ⟨W'', hW'', hR''⟩ := hle; exact ⟨_, W'', fun t ht ↦ (hW'' t ht).2, hR'', rfl⟩
    obtain ⟨W'', hW'', hwin'', hsum''⟩ := Nat.find_spec hexP
    let A (t : ℕ) := Sum.inl ⁻¹' W'' t; let C (t : ℕ) := Sum.inr ⁻¹' W'' t
    have hA_le : ∀ t < l + 2, (A t).ncard + (C t).ncard ≤ k := fun t ht ↦ by
      simpa [ncard_sum_eq] using hW'' t ht
    have hA_le' (s) (hs : s < l + 2) : (A s).ncard ≤ k := (Nat.le_add_right _ _).trans (hA_le s hs)
    have hC_le : ∀ t < l + 2, (C t).ncard ≤ k := fun t ht ↦ by have := hA_le t ht; omega
    have hA_empty_of_K : ∀ s < l + 2, C s = K → A s = ∅ := fun s hs hC ↦ by
      have := hA_le s hs; rw [hC, hKcard] at this
      exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    obtain ⟨hRG_win, hRT_win⟩ := (rabbitTerritory_sum_eq_empty_iff G T W'' (l + 1)).mp hwin''
    have hCmin : ∀ C' : ℕ → Set (Fin k ⊕ Fin (k + 1)), (∀ s < l + 2, C' s ⊆ C s) →
        rabbitTerritory T.toDigraph Set.univ C' (l + 1) = ∅ → ∀ s < l + 2, C' s = C s := by
      intro C' hsub hwinC' s hs
      let W' (t : ℕ) := Sum.inl '' A t ∪ Sum.inr '' C' t
      have hW'_inl (t) : Sum.inl ⁻¹' W' t = A t := by ext; simp [W']
      have hW'_inr (t) : Sum.inr ⁻¹' W' t = C' t := by ext; simp [W']
      have hW'_card : ∀ t < l + 2, (W' t).ncard ≤ (W'' t).ncard := fun t ht ↦ by
        rw [ncard_sum_eq, hW'_inl, hW'_inr, ncard_sum_eq (W'' t)]
        have hc := Set.ncard_le_ncard (hsub t ht) (Set.toFinite _); dsimp only [A, C] at hc ⊢; omega
      have hmin := Nat.find_min' hexP ⟨W', fun t ht ↦ (hW'_card t ht).trans (hW'' t ht),
        by rw [rabbitTerritory_sum_eq_empty_iff]; exact ⟨by simpa [hW'_inl] using hRG_win,
          by simpa [hW'_inr] using hwinC'⟩, rfl⟩
      rw [← hsum''] at hmin; by_contra hne
      have hlt : (C' s).ncard < (C s).ncard :=
        lt_of_le_of_ne (Set.ncard_le_ncard (hsub s hs) (Set.toFinite _))
          fun heq ↦ hne (Set.eq_of_subset_of_ncard_le (hsub s hs) heq.ge (Set.toFinite _))
      have hWlt : (W' s).ncard < (W'' s).ncard := by
        have e1 := ncard_sum_eq (W' s); have e2 := ncard_sum_eq (W'' s)
        rw [hW'_inl, hW'_inr] at e1; dsimp only [A, C] at hlt e1 e2 ⊢; omega
      exact absurd hmin (not_le.mpr (Finset.sum_lt_sum
        (fun t ht ↦ hW'_card t (Finset.mem_range.mp ht)) ⟨s, Finset.mem_range.mpr hs, hWlt⟩))
    have hRT_univ_of : ∀ t, (∀ s ≤ t, C s = ∅) →
        rabbitTerritory T.toDigraph Set.univ C t = Set.univ := fun t h0 ↦ by
      induction t with | zero => simp [h0 0 le_rfl] | succ t ih =>
        rw [rabbitTerritory_succ, ih fun s hs ↦ h0 s (by omega),
          gadgetT_outImage_univ hk, h0 (t + 1) le_rfl, Set.sdiff_empty]
    have hexC : ∃ t < l + 2, (C t).Nonempty := by
      by_contra hnone; push Not at hnone
      exact Set.empty_ne_univ (hRT_win ▸ hRT_univ_of (l + 1) fun s hs ↦ hnone s (by omega))
    let j := Nat.find hexC; have hj_spec : j < l + 2 ∧ (C j).Nonempty := Nat.find_spec hexC
    have hRT_j_pre : ∀ r < j, rabbitTerritory T.toDigraph Set.univ C r = Set.univ := fun r hr ↦
      hRT_univ_of r fun s hs ↦ Set.not_nonempty_iff_eq_empty.mp fun h ↦
        Nat.find_min hexC (by omega : s < j) ⟨by omega, h⟩
    have hRT_compl (r : ℕ) (hr : r ≤ j) : rabbitTerritory T.toDigraph Set.univ C r = (C r)ᶜ := by
      rcases Nat.eq_zero_or_pos r with rfl | _
      · simp [Set.compl_eq_univ_sdiff]
      · rw [show r = (r - 1) + 1 by omega, rabbitTerritory_succ, hRT_j_pre (r - 1) (by omega),
          gadgetT_outImage_univ hk, Set.compl_eq_univ_sdiff]
    have hj_lt : j < l + 1 := lt_of_le_of_ne (by omega : j ≤ l + 1) fun heq ↦ by
      have h := hRT_compl (l + 1) heq.ge; rw [hRT_win, eq_comm, Set.compl_empty_iff] at h
      have hc := hC_le (l + 1) (by omega)
      rw [h, Set.ncard_univ, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hc; omega
    have hRT_j := hRT_compl j le_rfl
    have hCj_eq : C j = K := by
      obtain ⟨w, hwC⟩ := gadgetT_exists_inr_notMem (hC_le j (by omega))
      have hKsub : K ⊆ C j := fun _ ⟨u, hu⟩ ↦ by
        subst hu; by_contra hu
        exact gadgetT_min_outImage_ne_univ hk le_rfl hj_lt hj_spec.2 hCmin hRT_win
          (gadgetT_outImage_eq_univ
            (Or.inr ⟨u, w, hRT_j ▸ hu, hRT_j.symm ▸ by simpa using hwC⟩))
      exact (Set.eq_of_subset_of_ncard_le hKsub (by rw [hKcard]; exact hC_le j (by omega))
        (Set.toFinite _)).symm
    have hRTj_I : rabbitTerritory T.toDigraph Set.univ C j = Set.range Sum.inr := by
      rw [hRT_j, hCj_eq]; ext (u | w) <;> simp [K]
    have hAj_empty := hA_empty_of_K j (by omega) hCj_eq
    rw [boundedHuntingNumber_le_iff G.toDigraph hl,
      isBoundedWinningStrategy_iff_last hl]
    by_cases hl2 : 2 ≤ l
    · by_cases hj_l : j = l
      · have hCl1 := (gadgetT_step_from_I hk (by omega) (by omega) hC_le hj_spec.2 hCmin hRT_win
          (hj_l ▸ hRTj_I)).resolve_right (by rintro ⟨_, h, _⟩; omega)
        exact ⟨A, fun t ht ↦ ⟨Set.toFinite _, hA_le' t (by omega)⟩,
          escapeWalk_extend_bounce G hl2 (fun _ _ ↦ rfl) (Or.inr rfl) (hj_l ▸ hAj_empty)
            (Or.inl (hA_empty_of_K (l + 1) (by omega) hCl1)) hRG_win⟩
      · by_cases hj_lm1 : j = l - 1
        · have hCl := (gadgetT_step_from_I hk (by omega) (by omega) hC_le hj_spec.2 hCmin hRT_win
            (hj_lm1 ▸ hRTj_I)).resolve_right (by rintro ⟨_, h, _⟩; omega)
          let W : ℕ → Set V := fun t ↦ if t = l - 1 then A (l + 1) else A t
          refine ⟨W, fun t ht ↦ ⟨Set.toFinite _, ?_⟩, escapeWalk_extend_bounce G hl2
              (fun t ht ↦ by simp [W, ht.ne]) (Or.inl (hj_lm1 ▸ hAj_empty))
              (hA_empty_of_K l (by omega) (by rwa [show l = (l - 1) + 1 by omega]))
              (Or.inr (by simp [W])) hRG_win⟩
          dsimp only [W]; split_ifs <;> [exact hA_le' (l + 1) (by omega); exact hA_le' t (by omega)]
        · have hj_le2 : j ≤ l - 2 := by omega
          have hKdiff (v : Fin k) : (K \ {.inl v}).ncard = k - 1 := by
            rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_range_self v)), hKcard,
              Set.ncard_singleton]
          have hA_one (s) (hs : s < l + 2) (hC : k - 1 ≤ (C s).ncard) : (A s).ncard ≤ 1 := by
            have := hA_le s hs; omega
          have hpair_le : (A (j + 1) ∪ A (j + 3)).ncard ≤ k := by
            rcases gadgetT_step_from_I hk le_rfl (by omega) hC_le hj_spec.2 hCmin hRT_win hRTj_I
                with hCj1 | ⟨⟨v, hv⟩, hlt2, hRT2⟩
            · rw [hA_empty_of_K (j + 1) (by omega) hCj1, Set.empty_union]; exact hA_le' _ (by omega)
            · have h1 := hA_one _ (by omega) (hKdiff v ▸ Set.ncard_le_ncard hv (Set.toFinite _))
              have h3 : (A (j + 3)).ncard ≤ 1 := hA_one _ (by omega) (by
                rcases gadgetT_step_from_I hk (by omega) hlt2 hC_le hj_spec.2 hCmin hRT_win hRT2
                    with hCj3 | ⟨⟨v', hv'⟩, _, _⟩
                · rw [hCj3, hKcard]; omega
                · exact (hKdiff v').symm ▸ Set.ncard_le_ncard hv' (Set.toFinite _))
              exact (Set.ncard_union_le _ _).trans (by omega)
          let W : ℕ → Set V := fun t ↦ if t < j then A t else if t = j then A (j + 2)
            else if t = j + 1 then A (j + 1) ∪ A (j + 3) else A (t + 2)
          refine ⟨W, fun t ht ↦ ⟨Set.toFinite _, ?_⟩,
            rabbitTerritory_empty_of_lift G (A := A) hRG_win fun walk hwalk ↦ ?_⟩
          · dsimp only [W]
            split_ifs <;> [exact hA_le' t (by omega); exact hA_le' (j + 2) (by omega);
              exact hpair_le; exact hA_le' (t + 2) (by omega)]
          rw [isFiniteEscapeWalk_iff] at hwalk; obtain ⟨_, hwW, hwA⟩ := hwalk
          have hWj1 := hwW (j + 1) (by omega)
          simp only [W, show ¬ j + 1 < j by omega, ↓reduceIte, show j + 1 ≠ j by omega,
            Set.mem_union, not_or] at hWj1
          let w' : ℕ → V := fun t ↦ if t ≤ j + 1 then walk t else walk (t - 2)
          refine ⟨w', isFiniteEscapeWalk_iff.mpr ⟨Set.mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
          · rcases (by omega : t < j ∨ t = j ∨ t = j + 1 ∨ t = j + 2 ∨ t = j + 3 ∨ j + 3 < t)
                with hlt | rfl | rfl | rfl | rfl | hgt
            · simpa [w', show t ≤ j + 1 by omega, W, hlt] using hwW t (by omega)
            · simp [w', hAj_empty]
            · simpa [w'] using hWj1.1
            · simpa [w', W] using hwW j (by omega)
            · simpa [w', show ¬ j + 3 ≤ j + 1 by omega] using hWj1.2
            · simpa [w', W, show ¬ t ≤ j + 1 by omega, show ¬ t - 2 < j by omega,
                show t - 2 ≠ j by omega, show t - 2 ≠ j + 1 by omega,
                show t - 2 + 2 = t by omega] using hwW (t - 2) (by omega)
          · rcases (by omega : t ≤ j ∨ t = j + 1 ∨ j + 1 < t) with ht1 | rfl | hgt
            · simpa [w', show t ≤ j + 1 by omega, show t + 1 ≤ j + 1 by omega] using
                hwA t (by omega)
            · simpa [w', show ¬ j + 2 ≤ j + 1 by omega, show j + 2 - 2 = j by omega] using
                (SimpleGraph.toDigraph_adj G _ _).mpr
                  ((SimpleGraph.toDigraph_adj G _ _).mp (hwA j (by omega))).symm
            · simpa [w', show ¬ t ≤ j + 1 by omega, show ¬ t + 1 ≤ j + 1 by omega,
                show t + 1 - 2 = t - 2 + 1 by omega] using hwA (t - 2) (by omega)
    · have hl1 : l = 1 := by omega
      have hnoiso := h.resolve_left hl2
      have hRG2 : rabbitTerritory G.toDigraph Set.univ A 2 = ∅ := by simpa [hl1] using hRG_win
      have hexm : ∃ m, m < 3 ∧ A m = Set.univ := by
        have hCj1 : C (j + 1) = K := (gadgetT_step_from_I hk le_rfl (by omega) hC_le hj_spec.2 hCmin
          hRT_win hRTj_I).resolve_right (by rintro ⟨_, hlt, _⟩; omega)
        have hAj1 : A (j + 1) = ∅ := hA_empty_of_K (j + 1) (by omega) hCj1
        rcases (by omega : j = 0 ∨ j = 1) with hj0 | hj1
        · exact univ_subset_of_empty_two_rounds G hnoiso (Or.inl ⟨rfl, rfl⟩)
            (by simpa [hj0] using hAj_empty) (by simpa [hj0] using hAj1) hRG2
        · exact univ_subset_of_empty_two_rounds G hnoiso (Or.inr ⟨rfl, rfl⟩)
            (by simpa [hj1] using hAj_empty) (by simpa [hj1] using hAj1) hRG2
      obtain ⟨m, hm, hmU⟩ := hexm
      refine ⟨fun _ ↦ A m, fun _ _ ↦ ⟨Set.toFinite _, hA_le' m (by omega)⟩, ?_⟩
      simp [hl1, hmU]

end Lemma510

section Theorem511

private def addGadgetTFinGraph (G : SimpleGraph.FinGraph) (k m : ℕ) :
    SimpleGraph (Fin (G.1 + m * (2 * k + 1))) where
  Adj x y := (∃ (hx : x.1 < G.1) (hy : y.1 < G.1), G.2.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
    (G.1 ≤ x.1 ∧ G.1 ≤ y.1 ∧ (x.1 - G.1) / (2 * k + 1) = (y.1 - G.1) / (2 * k + 1) ∧ x ≠ y ∧
      ((x.1 - G.1) % (2 * k + 1) < k ∨ (y.1 - G.1) % (2 * k + 1) < k))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy, a⟩ ↦ Or.inl ⟨hy, hx, a.symm⟩)
    (fun ⟨hx, hy, hq, hne, hr⟩ ↦ Or.inr ⟨hy, hx, hq.symm, hne.symm, hr.symm⟩)⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨hx, _, a⟩ ↦ G.2.loopless.irrefl ⟨x.1, hx⟩ a)
    (fun ⟨_, _, _, hne, _⟩ ↦ hne rfl)⟩

/-- Finite graph realizing `G` together with `m` disjoint copies of `gadgetT k` on
`Fin (G.1 + m * (2 * k + 1))`. -/
def addGadgetTFin (G : SimpleGraph.FinGraph) (k m : ℕ) : SimpleGraph.FinGraph :=
  ⟨G.1 + m * (2 * k + 1), addGadgetTFinGraph G k m⟩

private def addGadgetTFin_zero_iso (G : SimpleGraph.FinGraph) (k : ℕ) :
    G.2.toDigraph.Iso (addGadgetTFinGraph G k 0).toDigraph where
  toEquiv := finCongr (by simp)
  map_rel_iff' := fun {u v} ↦ by
    simp only [SimpleGraph.toDigraph_adj, addGadgetTFinGraph]
    exact ⟨fun h ↦ h.elim (fun ⟨_, _, a⟩ ↦ a) (fun ⟨h, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨u.2, v.2, h⟩⟩
private def addGadgetTFinSuccEquiv (G : SimpleGraph.FinGraph) (k m : ℕ) :
    Fin (G.1 + m * (2 * k + 1)) ⊕ (Fin k ⊕ Fin (k + 1)) ≃
      Fin (G.1 + (m + 1) * (2 * k + 1)) where
  toFun
    | .inl x => ⟨x.1, by nlinarith [x.2]⟩
    | .inr (.inl u) => ⟨G.1 + m * (2 * k + 1) + u.1, by nlinarith [u.2]⟩
    | .inr (.inr w) => ⟨G.1 + m * (2 * k + 1) + k + w.1, by nlinarith [w.2]⟩
  invFun x :=
    if h1 : x.1 < G.1 + m * (2 * k + 1) then .inl ⟨x.1, h1⟩
    else if h2 : x.1 < G.1 + m * (2 * k + 1) + k then
      .inr (.inl ⟨x.1 - (G.1 + m * (2 * k + 1)), by omega⟩)
    else .inr (.inr ⟨x.1 - (G.1 + m * (2 * k + 1) + k), by
      have : x.1 < G.1 + m * (2 * k + 1) + (2 * k + 1) := (by nlinarith [x.2]); omega⟩)
  left_inv x := by
    rcases x with y | u | w
    · exact dite_eq_left y.2
    · dsimp; rw [dite_eq_right (by omega), dite_eq_left (by have := u.2; omega)]
      simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
    · dsimp; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [Sum.inr.injEq, Fin.ext_iff]; omega
  right_inv x := by
    dsimp; split_ifs <;> [rfl; exact Fin.ext (by dsimp; omega); exact Fin.ext (by dsimp; omega)]
@[simp] private lemma addGadgetTFinSuccEquiv_inl (G : SimpleGraph.FinGraph) (k m : ℕ)
    (x : Fin (G.1 + m * (2 * k + 1))) : (addGadgetTFinSuccEquiv G k m (.inl x)).1 = x.1 := rfl
private def gadgetTPos (k : ℕ) : Fin k ⊕ Fin (k + 1) → ℕ | .inl u => u.1 | .inr w => k + w.1
private lemma gadgetTPos_lt {k : ℕ} (z : Fin k ⊕ Fin (k + 1)) : gadgetTPos k z < 2 * k + 1 := by
  rcases z with u | w <;> [have := u.2; have := w.2] <;> simp [gadgetTPos] <;> omega
private lemma gadgetT_adj_iff_pos {k : ℕ} (z z' : Fin k ⊕ Fin (k + 1)) :
    (gadgetT k).Adj z z' ↔ z ≠ z' ∧ (gadgetTPos k z < k ∨ gadgetTPos k z' < k) := by
  rcases z with u | w <;> rcases z' with u' | w' <;>
    simp [gadgetTPos, Nat.not_lt.mpr (Nat.le_add_right k _)]
private def addGadgetTFin_succ_iso (G : SimpleGraph.FinGraph) (k m : ℕ) :
    ((addGadgetTFinGraph G k m) ⊕g gadgetT k).toDigraph.Iso
      (addGadgetTFinGraph G k (m + 1)).toDigraph where
  toEquiv := addGadgetTFinSuccEquiv G k m
  map_rel_iff' := by
    have hdm : ∀ r < 2 * k + 1, (G.1 + m * (2 * k + 1) + r - G.1) / (2 * k + 1) = m ∧
        (G.1 + m * (2 * k + 1) + r - G.1) % (2 * k + 1) = r := fun r hr ↦ by
      rw [show G.1 + m * (2 * k + 1) + r - G.1 = (2 * k + 1) * m + r by ring_nf; omega]
      simp [Nat.mul_add_div (by omega : 0 < 2 * k + 1), Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
    have hval : ∀ z, (addGadgetTFinSuccEquiv G k m (.inr z)).1 =
        G.1 + m * (2 * k + 1) + gadgetTPos k z :=
      fun | .inl _ => rfl | .inr _ => by dsimp [addGadgetTFinSuccEquiv, gadgetTPos]; omega
    have hle_G : ∀ w, G.1 ≤ G.1 + m * (2 * k + 1) + gadgetTPos k w := fun _ ↦ by omega
    have hinr_not (x : Fin (G.1 + m * (2 * k + 1))) (z : Fin k ⊕ Fin (k + 1))
        (h : (addGadgetTFinGraph G k (m + 1)).Adj (addGadgetTFinSuccEquiv G k m (.inl x))
          (addGadgetTFinSuccEquiv G k m (.inr z))) : False := by
      rcases h with ⟨_, hy, _⟩ | ⟨hx, _, hq, _, _⟩
      · rw [hval] at hy; omega
      · simp only [addGadgetTFinSuccEquiv_inl] at hx hq
        rw [hval, (hdm _ (gadgetTPos_lt z)).1] at hq
        exact absurd hq (ne_of_lt (Nat.div_lt_of_lt_mul (mul_comm m _ ▸ by have := x.2; omega)))
    rintro (x | z) (y | z') <;> simp only [SimpleGraph.toDigraph_adj]
    · simp only [SimpleGraph.sum_adj_inl, addGadgetTFinGraph,
        addGadgetTFinSuccEquiv_inl, ne_eq, Fin.ext_iff]
    · simp only [SimpleGraph.not_adj_sum_inl_inr, iff_false]; exact hinr_not x z'
    · simp only [show ¬ (addGadgetTFinGraph G k m ⊕g gadgetT k).Adj (.inr z) (.inl y) from
        fun h ↦ SimpleGraph.not_adj_sum_inl_inr y z h.symm, iff_false]
      exact fun h ↦ hinr_not y z h.symm
    · rw [SimpleGraph.sum_adj_inr, gadgetT_adj_iff_pos]
      dsimp only [addGadgetTFinGraph, RelIso.coe_fn_toEquiv]
      rw [or_iff_right fun ⟨hx, _⟩ ↦ by rw [hval z] at hx; omega]
      simp only [hval, hle_G, (hdm _ (gadgetTPos_lt z)).1, (hdm _ (gadgetTPos_lt z')).1,
        (hdm _ (gadgetTPos_lt z)).2, (hdm _ (gadgetTPos_lt z')).2,
        (addGadgetTFinSuccEquiv G k m).injective.ne_iff, ne_eq, Sum.inr.injEq, true_and]

private lemma boundedHuntingNumber_addGadgetTFin_iff (G : SimpleGraph.FinGraph) {k l : ℕ}
    (hk : 3 ≤ k) (hl : 2 ≤ l) (m : ℕ) :
    boundedHuntingNumber G.2.toDigraph l ≤ k ↔
      boundedHuntingNumber (addGadgetTFin G k m).2.toDigraph (l + 2 * m) ≤ k := by
  dsimp only [addGadgetTFin]; induction m with
  | zero => rw [show l + 2 * 0 = l by omega,
      boundedHuntingNumber_congr_iso (addGadgetTFin_zero_iso G k) l]
  | succ m ih =>
    rw [ih, show l + 2 * (m + 1) = (l + 2 * m) + 2 by omega,
      boundedHuntingNumber_congr_iso (addGadgetTFin_succ_iso G k m) ((l + 2 * m) + 2)]
    exact boundedHuntingNumber_sum_gadgetT_add_two_iff (addGadgetTFinGraph G k m) hk (by omega)
      (Or.inl (by omega))

private lemma polyTimeManyOneReducible_boundedHuntingFixed_add_two_mul (l₀ m : ℕ) (hl₀ : 2 ≤ l₀) :
    PolyTimeManyOneReducible encodeSimpleHunting encodeSimpleHunting
      (boundedHuntingFixedLanguage l₀) (boundedHuntingFixedLanguage (l₀ + 2 * m)) := by
  let enc2 := encodeProdList (encodeProdList encodeSimpleHunting unaryUnit) unaryUnit
  have hn2 := polyTime_shI2.comp (polyTime_simpleG.comp polyTime_finGraph_n)
  have hk2 := polyTime_shI2.comp polyTime_simpleK
  have hu2 : ComputableInPolyTime enc2 unaryUnit (·.1.2) := pfst.comp psnd
  let hb := padd (pmul (pconst 2) hk2) (pconst 1)
  let hdu := psub hu2 hn2; let hdv := psub (psnd : ComputableInPolyTime enc2 unaryUnit _) hn2
  have htail : ComputableInPolyTime enc2 encodeBool (fun q ↦
      decide ((q.1.2 - q.1.1.1.1) / (2 * q.1.1.2 + 1) = (q.2 - q.1.1.1.1) / (2 * q.1.1.2 + 1)) &&
      !decide (q.1.2 = q.2) && (decide ((q.1.2 - q.1.1.1.1) % (2 * q.1.1.2 + 1) < q.1.1.2) ||
        decide ((q.2 - q.1.1.1.1) % (2 * q.1.1.2 + 1) < q.1.1.2))) :=
    (((peq (pdiv hdu hb) (pdiv hdv hb)).and (peq hu2 psnd).not).and
      ((plt (pmod hdu hb) hk2).or (plt (pmod hdv hb) hk2))).of_eq fun _ ↦ rfl
  have haddG : ComputableInPolyTime encodeSimpleHunting SimpleGraph.encodeFinGraph
      (fun I ↦ addGadgetTFin I.1 I.2 m) := polyTime_finGraph_blockSum
    (pmul (pconst m) (padd (pmul (pconst 2) polyTime_simpleK) (pconst 1))) htail (fun _ ↦ rfl)
    fun _ _ _ ↦ by simp [addGadgetTFin, addGadgetTFinGraph, Fin.ext_iff, Bool.and_eq_true,
      Bool.or_eq_true, and_assoc]
  refine polyTime_ite_lt (by omega) (by omega) 3 (polyTime_reencode_out
    (eb₂ := encodeSimpleHunting) (haddG.prodMk polyTime_simpleK)
    fun _ ↦ encodeSimpleHunting_def _) fun I hk3 ↦ ?_
  simpa [show 1 ≤ l₀ by omega, show 1 ≤ l₀ + 2 * m by omega] using
    boundedHuntingNumber_addGadgetTFin_iff I.1 hk3 hl₀ m

/-- **Theorem 5.11 (NP-hardness for any fixed `l ≥ 2`)**: for every `l ≥ 2`,
`boundedHuntingFixedLanguage l` is unconditionally NP-hard under `encodeSimpleHunting`. -/
theorem boundedHuntingFixedLanguage_isNPHard {l : ℕ} (hl : 2 ≤ l) :
    IsNPHard encodeSimpleHunting (boundedHuntingFixedLanguage l) := by
  by_cases heven : l % 2 = 0
  · rw [show l = 2 + 2 * ((l - 2) / 2) by omega]
    exact boundedHuntingFixedLanguage_two_isNPHard.of_manyOneReducible
      (polyTimeManyOneReducible_boundedHuntingFixed_add_two_mul 2 ((l - 2) / 2) le_rfl)
  · rw [show l = 3 + 2 * ((l - 3) / 2) by omega]
    exact boundedHuntingFixedLanguage_three_isNPHard.of_manyOneReducible
      (polyTimeManyOneReducible_boundedHuntingFixed_add_two_mul 3 ((l - 3) / 2) (by decide))

/-- **Theorem 5.11 (NP-completeness for any fixed `l ≥ 2`)**: for every `l ≥ 2`,
`boundedHuntingFixedLanguage l` is unconditionally NP-complete under `encodeSimpleHunting`. -/
theorem boundedHuntingFixedLanguage_isNPComplete {l : ℕ} (hl : 2 ≤ l) :
    IsNPComplete encodeSimpleHunting (boundedHuntingFixedLanguage l) :=
  isNPComplete_iff.mpr ⟨boundedHuntingFixedLanguage_inNP l, boundedHuntingFixedLanguage_isNPHard hl⟩

private lemma isNPHard_of_boundedTwo_red {L : Set BoundedHuntingInstance}
    (hred : ∀ I : SimpleHuntingInstance, I ∈ boundedHuntingFixedLanguage 2 ↔ ((I.1, 2), I.2) ∈ L) :
    IsNPHard encodeBoundedHunting L := IsNPHard.of_threeSAT_reducible
  (((polyTimeManyOneReducible_threeSAT_evb.trans polyTimeManyOneReducible_evb_bss).trans
    polyTimeManyOneReducible_bss_boundedHuntingTwo).trans (polyTimeManyOneReducible_iff.mpr
    ⟨fun I ↦ ((I.1, 2), I.2), polyTime_reencode_out ((polyTime_simpleG.prodMk
      (pconst 2)).prodMk polyTime_simpleK) fun _ ↦ encodeBoundedHunting_def _, hred⟩))

/-- **Theorem 5.11 (NP-completeness, general `l`)**: `boundedHuntingLanguage` is unconditionally
NP-complete under `encodeBoundedHunting`. -/
theorem boundedHuntingLanguage_isNPComplete :
    IsNPComplete encodeBoundedHunting boundedHuntingLanguage :=
  isNPComplete_iff.mpr ⟨boundedHuntingLanguage_inNP, isNPHard_of_boundedTwo_red fun _ ↦ by simp⟩

/-- Bounded hunting decision language with time limit bounded by a polynomial `p(n)`:
`{((G, l), k) | 1 ≤ l ∧ l ≤ p(|V(G)|) ∧ h(G, l) ≤ k}`. -/
def boundedHuntingPolyBoundLanguage (p : Polynomial ℕ) : Set BoundedHuntingInstance :=
  {I | 1 ≤ I.1.2 ∧ I.1.2 ≤ p.eval I.1.1.1 ∧ boundedHuntingNumber I.1.1.2.toDigraph I.1.2 ≤ I.2}

/-- Membership characterization for `boundedHuntingPolyBoundLanguage`. -/
@[simp] lemma mem_boundedHuntingPolyBoundLanguage_iff (p : Polynomial ℕ)
    (I : BoundedHuntingInstance) : I ∈ boundedHuntingPolyBoundLanguage p ↔
      1 ≤ I.1.2 ∧ I.1.2 ≤ p.eval I.1.1.1 ∧
        boundedHuntingNumber I.1.1.2.toDigraph I.1.2 ≤ I.2 := Iff.rfl

private lemma polyTime_ite_lt_bounded {L : Set BoundedHuntingInstance}
    {yesB noB : BoundedHuntingInstance} (hyes : yesB ∈ L) (hno : noB ∉ L) :
    ∀ m {g : SimpleHuntingInstance → BoundedHuntingInstance},
      ComputableInPolyTime encodeSimpleHunting encodeBoundedHunting g →
      (∀ I, m ≤ I.2 → (I ∈ boundedHuntingFixedLanguage 2 ↔ g I ∈ L)) →
      PolyTimeManyOneReducible encodeSimpleHunting encodeBoundedHunting
        (boundedHuntingFixedLanguage 2) L
  | 0, g, hgP, hgIff => polyTimeManyOneReducible_iff.mpr ⟨g, hgP, fun I ↦ hgIff I (Nat.zero_le _)⟩
  | m + 1, g, hgP, hgIff => by
    obtain ⟨d, hd, hdP⟩ := inP_iff.mp (boundedHuntingNumber_two_le_const_inP m)
    refine polyTime_ite_lt_bounded hyes hno m (g := fun I ↦
        if I.2 = m then if d I.1 then yesB else noB else g I)
      ((ComputableInPolyTime.ite (peq polyTime_simpleK (pconst m)) (ComputableInPolyTime.ite
        (polyTime_simpleG.comp hdP) (pconst yesB) (pconst noB))
        hgP).of_eq fun _ ↦ by simp only [decide_eq_true_eq, Function.comp_apply])
      fun I hm ↦ if heq : I.2 = m then by
          rw [mem_boundedHuntingFixedLanguage_iff, heq,
            show boundedHuntingNumber I.1.2.toDigraph 2 ≤ m ↔ d I.1 = true by simpa using hd I.1]
          by_cases h : d I.1 = true <;> simp [h, hyes, hno]
        else by simp only [heq, ↓reduceIte]; exact hgIff I (by omega)

/-- **Theorem 5.11 (NP-completeness for polynomial-bounded `l ≤ p(n)`)**: for any polynomial
`p : Polynomial ℕ` satisfying `∃ n₀, ∀ n ≥ n₀, 2 ≤ p.eval n`, `boundedHuntingPolyBoundLanguage p`
is unconditionally NP-complete under `encodeBoundedHunting`. -/
theorem boundedHuntingPolyBoundLanguage_isNPComplete (p : Polynomial ℕ)
    (hp : ∃ n₀, ∀ n ≥ n₀, 2 ≤ p.eval n) :
    IsNPComplete encodeBoundedHunting (boundedHuntingPolyBoundLanguage p) := by
  have hpeval : ComputableInPolyTime encodeBoundedHunting unaryUnit (fun I ↦ p.eval I.1.1.1) :=
    (polyTime_bhN.comp (computableInPolyTime_evalPoly_unary unaryUnit p)).of_eq
      fun I ↦ by simp [length_unaryUnit]
  have hPolyP : InP encodeBoundedHunting {I | I.1.2 ≤ p.eval I.1.1.1} := by
    simpa [Set.ext_iff] using
      InP.of_bool_computableInPolyTime _ (ple (polyTime_bhGl.comp psnd) hpeval)
  have hInNP : InNP encodeBoundedHunting (boundedHuntingPolyBoundLanguage p) :=
    (show boundedHuntingPolyBoundLanguage p =
        boundedHuntingLanguage ∩ {I | I.1.2 ≤ p.eval I.1.1.1} by ext I; simp; tauto) ▸
      boundedHuntingLanguage_inNP.inter_inP hPolyP
  obtain ⟨n₀, hn₀⟩ := hp
  let yesB : BoundedHuntingInstance := ((⟨n₀, ⊥⟩, 2), n₀)
  let noB : BoundedHuntingInstance := ((⟨max n₀ 2, ⊤⟩, 2), 0)
  have hyes : yesB ∈ boundedHuntingPolyBoundLanguage p := by
    rw [mem_boundedHuntingPolyBoundLanguage_iff]; dsimp only [yesB]
    refine ⟨by omega, hn₀ n₀ le_rfl, ?_⟩
    exact (boundedHuntingNumber_antitone _ le_rfl (by decide : 1 ≤ 2)).trans_eq
      (by simpa using boundedHuntingNumber_one (⊥ : SimpleGraph (Fin n₀)).toDigraph)
  have hno : noB ∉ boundedHuntingPolyBoundLanguage p := by
    rw [mem_boundedHuntingPolyBoundLanguage_iff]; rintro ⟨_, _, hle⟩
    have h1 := huntingNumber_completeGraph (n := max n₀ 2) (le_max_right n₀ 2)
    have h2 := huntingNumber_le_boundedHuntingNumber (⊤ : SimpleGraph (Fin (max n₀ 2))).toDigraph
      (by decide : 1 ≤ 2)
    dsimp only [noB] at hle; omega
  have hred : PolyTimeManyOneReducible encodeSimpleHunting encodeBoundedHunting
      (boundedHuntingFixedLanguage 2) (boundedHuntingPolyBoundLanguage p) := by
    refine polyTime_ite_lt_bounded hyes hno n₀
      (g := fun I ↦ if I.1.1 < n₀ then yesB else ((I.1, 2), I.2)) ?_ fun I hIn₀ ↦ ?_
    · exact (ComputableInPolyTime.ite (plt (polyTime_simpleG.comp polyTime_finGraph_n) (pconst n₀))
        (pconst yesB) (polyTime_reencode_out ((polyTime_simpleG.prodMk (pconst 2)).prodMk
          polyTime_simpleK) fun _ ↦ encodeBoundedHunting_def _)).of_eq
        fun _ ↦ by simp only [decide_eq_true_eq, Function.comp_apply]
    · by_cases hlt : I.1.1 < n₀
      · have hmem : I ∈ boundedHuntingFixedLanguage 2 := by
          rw [mem_boundedHuntingFixedLanguage_iff]; refine ⟨by omega, ?_⟩
          have h1 := boundedHuntingNumber_antitone I.1.2.toDigraph le_rfl (by decide : 1 ≤ 2)
          rw [boundedHuntingNumber_one, Nat.card_fin] at h1; omega
        simp [hlt, hyes, hmem]
      · simp [hlt, hn₀ I.1.1 (not_lt.mp hlt)]
  exact isNPComplete_iff.mpr ⟨hInNP, IsNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_evb.trans polyTimeManyOneReducible_evb_bss).trans
      polyTimeManyOneReducible_bss_boundedHuntingTwo).trans hred)⟩

end Theorem511

end Papers.arxiv_2502_15982
