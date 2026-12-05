module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.LoopConnectedNFA
public import Papers.arxiv_2507_15733.ReachabilityCore
import Mathlib.Tactic.Linarith

/-!
# Kuske's Loop-Connected Write `ε`-NFA (`lem:write1`)

This module constructs Kuske's loop-connected `ε`-NFA `𝒜_{p,a,q}` (`main.tex` lines 1366–1433)
for a single-twin-class non-erasing loop-connected trace-pushdown system and proves **Lemma
`lem:write1`** (`main.tex` lines 1347–1434): the trace language `ℋ_a = {[w] | WritePath P p a w q}`
is effectively recognizable via `FinNFA.writeTraceNFA`.

## Main definitions

* `FinNFA.writeMacroEdges`, `FinNFA.writeEpsSymTrans`, `FinNFA.writeEpsTrans`,
  `FinNFA.writeTraceNFA`: computable construction of `𝒜_{p,a,q}` and its recognizable trace NFA.
* `PushdownSystem.TransMatches`, `PushdownSystem.encodeTrans`: numeric transition table encoding.

## Main results

* `PushdownSystem.acceptsTrace_writeTraceNFA`: effective `FinNFA` correctness for `ℋ_a`.
* `PushdownSystem.exists_recognizable_write_of_loopConnected`: **Lemma `lem:write1`**
  (`main.tex` lines 1347–1434).
-/

public section

namespace Papers.arxiv_2507_15733

universe u v

namespace FinNFA

/-- Auxiliary state index `B + eIdx * W + pos` for Kuske's write `ε`-NFA `𝒜_{p,a,q}`. -/
def writeAuxState (B W eIdx pos : ℕ) : ℕ :=
  B + eIdx * W + pos

/-- Extract all Kuske macro-edges `(srcBase, u ++ v, dstBase)` from transitions `trans` where
`srcBase = r * S + c`, `dstBase = s * S + d`, `w = u ++ d :: v`, and `d ∥ v`
(`main.tex` lines 1374–1377). -/
def writeMacroEdges (S : ℕ) (dep : ℕ → ℕ → Bool)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) : List (ℕ × List ℕ × ℕ) :=
  trans.flatMap fun ⟨r, c, w, s⟩ =>
    (List.range w.length).filterMap fun pos =>
      match w[pos]? with
      | none => none
      | some d =>
        let suf := w.drop (pos + 1)
        if suf.all (fun e => !dep d e) then
          some (r * S + c, w.take pos ++ suf, s * S + d)
        else none

/-- Strict upper bound `1 + max |word|` for the macro-edge word lengths. -/
def writeWordBound (edges : List (ℕ × List ℕ × ℕ)) : ℕ :=
  edges.foldl (fun acc e => max acc e.2.1.length) 0 + 1

/-- Symbol transitions of Kuske's `ε`-NFA `𝒜_{p,a,q}` (`main.tex` lines 1370–1379). -/
def writeEpsSymTrans (NQ S : ℕ) (edges : List (ℕ × List ℕ × ℕ)) (q : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  let B := NQ * S + 1
  let W := writeWordBound edges
  let acceptEdges := (List.range S).map fun c => (q * S + c, c, NQ * S)
  let pathEdges := (List.range edges.length).flatMap fun eIdx =>
    match edges[eIdx]? with
    | none => []
    | some (src, word, dst) =>
      match word with
      | [] => []
      | [x] => [(src, x, dst)]
      | x :: y :: rest =>
        let full := x :: y :: rest
        (List.range full.length).filterMap fun pos =>
          match full[pos]? with
          | none => none
          | some sym =>
            let st1 := if pos == 0 then src else writeAuxState B W eIdx pos
            let st2 := if pos + 1 == full.length then dst else writeAuxState B W eIdx (pos + 1)
            some (st1, sym, st2)
  acceptEdges ++ pathEdges

/-- `ε`-transitions of Kuske's `ε`-NFA `𝒜_{p,a,q}` (macro-edges with empty word `u ++ v = []`). -/
def writeEpsTrans (edges : List (ℕ × List ℕ × ℕ)) : List (ℕ × ℕ) :=
  edges.filterMap fun ⟨src, word, dst⟩ =>
    if word.isEmpty then some (src, dst) else none

/-- Total state count of Kuske's `ε`-NFA `𝒜_{p,a,q}`. -/
def writeEpsNumStates (NQ S : ℕ) (edges : List (ℕ × List ℕ × ℕ)) : ℕ :=
  NQ * S + 1 + edges.length * writeWordBound edges

/-- Effective `FinNFA` accepting `tracePreimage ℋ_a` for a single-twin-class non-erasing
loop-connected tPDS (`lem:write1`, `main.tex` lines 1366–1433). -/
def writeTraceNFA (NQ S : ℕ) (dep : ℕ → ℕ → Bool)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) (p a q : ℕ) : FinNFA :=
  let edges := writeMacroEdges S dep trans
  FinNFA.loopConnectedEpsRecNFA S dep
    (writeEpsNumStates NQ S edges) [p * S + a]
    (writeEpsSymTrans NQ S edges q) (writeEpsTrans edges) [NQ * S]

/-! ### Primitive Recursiveness of `writeTraceNFA` -/

theorem primrec_writeAuxState {α : Type*} [Primcodable α] {B W eIdx pos : α → ℕ}
    (hB : Primrec B) (hW : Primrec W) (he : Primrec eIdx) (hp : Primrec pos) :
    Primrec fun a => writeAuxState (B a) (W a) (eIdx a) (pos a) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp hB (Primrec.nat_mul.comp he hW)) hp

theorem primrec_writeMacroEdges {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {trans : α → List (ℕ × ℕ × List ℕ × ℕ)}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (ht : Primrec trans) :
    Primrec fun a => writeMacroEdges (S a) (dep a) (trans a) := by
  refine Primrec.list_flatMap ht ?_
  unfold Primrec₂
  have ha1 : Primrec fun p : α × ℕ × ℕ × List ℕ × ℕ => p.1 := Primrec.fst
  have hw1 : Primrec fun p : α × ℕ × ℕ × List ℕ × ℕ => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine Primrec.listFilterMap (Primrec.list_range.comp (Primrec.list_length.comp hw1)) ?_
  unfold Primrec₂
  have hget := Primrec.list_getElem?.comp (hw1.comp Primrec.fst) Primrec.snd
  have hz_a : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hz_r : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hz_c : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hz_w : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.fst))))
  have hz_s : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.fst))))
  have hz_pos : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hz_d : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.2 := Primrec.snd
  have hsuf := Primrec.list_drop.comp (Primrec.succ.comp hz_pos) hz_w
  have hall : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
      (z.1.1.2.2.2.1.drop (z.1.2 + 1)).all fun e => !dep z.1.1.1 z.2 e :=
    Primrec.list_all hsuf
      (Primrec.not.comp
        (hdep.comp ((hz_a.comp Primrec.fst).pair ((hz_d.comp Primrec.fst).pair Primrec.snd)))).to₂
  have hsome : Primrec fun z : ((α × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
      if (z.1.1.2.2.2.1.drop (z.1.2 + 1)).all (fun e => !dep z.1.1.1 z.2 e) = true then
        some (z.1.1.2.1 * S z.1.1.1 + z.1.1.2.2.1,
          z.1.1.2.2.2.1.take z.1.2 ++ z.1.1.2.2.2.1.drop (z.1.2 + 1),
          z.1.1.2.2.2.2 * S z.1.1.1 + z.2)
      else none :=
    primrec_ite_bool hall
      (Primrec.option_some.comp
        ((Primrec.nat_add.comp (Primrec.nat_mul.comp hz_r (hS.comp hz_a)) hz_c).pair
          ((Primrec.list_append.comp (Primrec.list_take.comp hz_pos hz_w) hsuf).pair
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hz_s (hS.comp hz_a)) hz_d))))
      (Primrec.const none)
  exact (Primrec.option_casesOn hget (Primrec.const none) hsome.to₂).of_eq fun p => by
    dsimp only; cases p.1.2.2.2.1[p.2]? <;> rfl

theorem primrec_writeWordBound {α : Type*} [Primcodable α]
    {edges : α → List (ℕ × List ℕ × ℕ)} (he : Primrec edges) :
    Primrec fun a => writeWordBound (edges a) := by
  have hfold : ∀ (l : List (ℕ × List ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc e => max acc e.2.1.length) init =
        max init (l.foldr (fun e acc => max e.2.1.length acc) 0) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons e es ih =>
      intro init
      simp only [List.foldl_cons, List.foldr_cons, ih, max_assoc]
  have hmax : Primrec₂ (fun x y : ℕ => max x y) :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
      fun ⟨x, y⟩ => by by_cases h : x ≤ y <;> simp [h, Nat.le_of_not_le]
  have hfr := Primrec.list_foldr he (Primrec.const 0)
    (hmax.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp
      (Primrec.fst.comp Primrec.snd)))) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.succ.comp hfr).of_eq fun a => by
    simp [writeWordBound, hfold]

theorem primrec_writeEpsSymTrans {α : Type*} [Primcodable α]
    {NQ S : α → ℕ} {edges : α → List (ℕ × List ℕ × ℕ)} {q : α → ℕ}
    (hNQ : Primrec NQ) (hS : Primrec S) (he : Primrec edges) (hq : Primrec q) :
    Primrec fun a => writeEpsSymTrans (NQ a) (S a) (edges a) (q a) := by
  have hB : Primrec fun a => NQ a * S a + 1 := Primrec.succ.comp (Primrec.nat_mul.comp hNQ hS)
  have hW := primrec_writeWordBound he
  have hacc : Primrec fun a => (List.range (S a)).map fun c => (q a * S a + c, c, NQ a * S a) :=
    Primrec.list_map (Primrec.list_range.comp hS)
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp (hq.comp Primrec.fst) (hS.comp Primrec.fst))
          Primrec.snd).pair
        (Primrec.snd.pair (Primrec.nat_mul.comp (hNQ.comp Primrec.fst)
          (hS.comp Primrec.fst)))).to₂
  have hpath : Primrec fun a =>
      (List.range (edges a).length).flatMap fun eIdx =>
        match (edges a)[eIdx]? with
        | none => []
        | some (src, word, dst) =>
          match word with
          | [] => []
          | [x] => [(src, x, dst)]
          | x :: y :: rest =>
            let full := x :: y :: rest
            (List.range full.length).filterMap fun pos =>
              match full[pos]? with
              | none => none
              | some sym =>
                let st1 := if pos == 0 then src else writeAuxState (NQ a * S a + 1)
                  (writeWordBound (edges a)) eIdx pos
                let st2 := if pos + 1 == full.length then dst else writeAuxState (NQ a * S a + 1)
                  (writeWordBound (edges a)) eIdx (pos + 1)
                some (st1, sym, st2) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp he)) ?_
    unfold Primrec₂
    have ha : Primrec fun z : (α × ℕ) × ℕ × List ℕ × ℕ => z.1.1 := Primrec.fst.comp Primrec.fst
    have heIdx : Primrec fun z : (α × ℕ) × ℕ × List ℕ × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
    have hsrc : Primrec fun z : (α × ℕ) × ℕ × List ℕ × ℕ => z.2.1 := Primrec.fst.comp Primrec.snd
    have hword : Primrec fun z : (α × ℕ) × ℕ × List ℕ × ℕ => z.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hdst : Primrec fun z : (α × ℕ) × ℕ × List ℕ × ℕ => z.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hlong : Primrec fun z : (α × ℕ) × ℕ × List ℕ × ℕ =>
        (List.range z.2.2.1.length).filterMap fun pos =>
          (z.2.2.1[pos]?).map fun sym =>
            (if (pos == 0) = true then z.2.1
              else writeAuxState (NQ z.1.1 * S z.1.1 + 1) (writeWordBound (edges z.1.1)) z.1.2 pos,
              sym,
              if (pos + 1 == z.2.2.1.length) = true then z.2.2.2
              else writeAuxState (NQ z.1.1 * S z.1.1 + 1) (writeWordBound (edges z.1.1)) z.1.2
                (pos + 1)) := by
      refine Primrec.listFilterMap (Primrec.list_range.comp (Primrec.list_length.comp hword)) ?_
      unfold Primrec₂
      have hp1 : Primrec fun u : ((α × ℕ) × ℕ × List ℕ × ℕ) × ℕ => u.1 := Primrec.fst
      have hpos : Primrec fun u : ((α × ℕ) × ℕ × List ℕ × ℕ) × ℕ => u.2 := Primrec.snd
      have hst1 := primrec_ite_bool (Primrec.beq.comp hpos (Primrec.const 0)) (hsrc.comp hp1)
        (primrec_writeAuxState (hB.comp (ha.comp hp1)) (hW.comp (ha.comp hp1))
          (heIdx.comp hp1) hpos)
      have hst2 := primrec_ite_bool
        (Primrec.beq.comp (Primrec.succ.comp hpos) (Primrec.list_length.comp (hword.comp hp1)))
        (hdst.comp hp1)
        (primrec_writeAuxState (hB.comp (ha.comp hp1)) (hW.comp (ha.comp hp1))
          (heIdx.comp hp1) (Primrec.succ.comp hpos))
      exact Primrec.option_map (Primrec.list_getElem?.comp (hword.comp hp1) hpos)
        ((hst1.comp Primrec.fst).pair (Primrec.snd.pair (hst2.comp Primrec.fst))).to₂
    have hsome : Primrec fun z : (α × ℕ) × ℕ × List ℕ × ℕ =>
        if z.2.2.1.length = 0 then []
        else if z.2.2.1.length = 1 then [(z.2.1, z.2.2.1.getD 0 0, z.2.2.2)]
        else (List.range z.2.2.1.length).filterMap fun pos =>
          (z.2.2.1[pos]?).map fun sym =>
            (if (pos == 0) = true then z.2.1
              else writeAuxState (NQ z.1.1 * S z.1.1 + 1) (writeWordBound (edges z.1.1)) z.1.2 pos,
              sym,
              if (pos + 1 == z.2.2.1.length) = true then z.2.2.2
              else writeAuxState (NQ z.1.1 * S z.1.1 + 1) (writeWordBound (edges z.1.1)) z.1.2
                (pos + 1)) :=
      Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hword) (Primrec.const 0))
        (Primrec.const [])
        (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hword) (Primrec.const 1))
          (Primrec.list_cons.comp
            (hsrc.pair ((primrec_list_getD hword (Primrec.const 0) (Primrec.const 0)).pair hdst))
            (Primrec.const []))
          hlong)
    exact (Primrec.option_casesOn
      (Primrec.list_getElem?.comp (he.comp Primrec.fst) Primrec.snd)
      (Primrec.const ([] : List (ℕ × ℕ × ℕ))) hsome.to₂).of_eq fun p => by
      dsimp only
      cases hget : (edges p.1)[p.2]? with
      | none => rfl
      | some e =>
        rcases e with ⟨src, word, dst⟩
        cases word with
        | nil => rfl
        | cons x xs =>
          cases xs with
          | nil => rfl
          | cons y rest =>
            dsimp only
            simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte, Nat.add_eq_right]
            congr 1; funext pos
            cases (x :: y :: rest)[pos]? <;> rfl
  exact Primrec.list_append.comp hacc hpath

theorem primrec_writeEpsTrans {α : Type*} [Primcodable α]
    {edges : α → List (ℕ × List ℕ × ℕ)} (he : Primrec edges) :
    Primrec fun a => writeEpsTrans (edges a) :=
  Primrec.listFilterMap he
    (primrec_ite_bool
      (primrec_list_isEmpty.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.option_some.comp
        ((Primrec.fst.comp Primrec.snd).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.const none)).to₂

theorem primrec_writeEpsNumStates {α : Type*} [Primcodable α]
    {NQ S : α → ℕ} {edges : α → List (ℕ × List ℕ × ℕ)}
    (hNQ : Primrec NQ) (hS : Primrec S) (he : Primrec edges) :
    Primrec fun a => writeEpsNumStates (NQ a) (S a) (edges a) :=
  Primrec.nat_add.comp (Primrec.succ.comp (Primrec.nat_mul.comp hNQ hS))
    (Primrec.nat_mul.comp (Primrec.list_length.comp he) (primrec_writeWordBound he))

theorem primrec_writeTraceNFA {α : Type*} [Primcodable α]
    {NQ S : α → ℕ} {dep : α → ℕ → ℕ → Bool}
    {trans : α → List (ℕ × ℕ × List ℕ × ℕ)} {p a q : α → ℕ}
    (hNQ : Primrec NQ) (hS : Primrec S)
    (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (ht : Primrec trans) (hp : Primrec p) (ha : Primrec a) (hq : Primrec q) :
    Primrec fun x => writeTraceNFA (NQ x) (S x) (dep x) (trans x) (p x) (a x) (q x) := by
  have hedges := primrec_writeMacroEdges hS hdep ht
  exact primrec_loopConnectedEpsRecNFA hS hdep
    (primrec_writeEpsNumStates hNQ hS hedges)
    (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hS) ha)
      (Primrec.const []))
    (primrec_writeEpsSymTrans hNQ hS hedges hq)
    (primrec_writeEpsTrans hedges)
    (Primrec.list_cons.comp (Primrec.nat_mul.comp hNQ hS) (Primrec.const []))

end FinNFA

namespace PushdownSystem

variable {Q : Type u} {α : Type v} (P : PushdownSystem Q α)


/-- Exact correspondence between a numeric transition list `trans` and `P.transitions` under
equivalences `eQ : Q ≃ Fin NQ` and `eα : α ≃ Fin S`. -/
def TransMatches {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) : Prop :=
  (∀ t ∈ trans, t.1 < NQ ∧ t.2.1 < S ∧ (∀ a ∈ t.2.2.1, a < S) ∧ t.2.2.2 < NQ) ∧
  ∀ p a w q,
    (p, a, w, q) ∈ P.transitions ↔
      ((eQ p).val, (eα a).val, w.map (fun x => (eα x).val), (eQ q).val) ∈ trans

/-- Construct a concrete numeric transition list matching `P.transitions` from `eQ` and `eα`. -/
noncomputable def encodeTrans {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S) :
    List (ℕ × ℕ × List ℕ × ℕ) :=
  P.transitions.toList.map fun t =>
    ((eQ t.1).val, (eα t.2.1).val, t.2.2.1.map (fun x => (eα x).val), (eQ t.2.2.2).val)

/-- `encodeTrans` satisfies `TransMatches`. -/
theorem transMatches_encodeTrans {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S) :
    P.TransMatches eQ eα (P.encodeTrans eQ eα) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [encodeTrans, List.mem_map, Finset.mem_toList] at ht
    obtain ⟨⟨p, a, w, q⟩, _, rfl⟩ := ht
    refine ⟨(eQ p).isLt, (eα a).isLt, ?_, (eQ q).isLt⟩
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact (eα b).isLt
  · intro p a w q
    simp only [encodeTrans, List.mem_map, Finset.mem_toList]
    constructor
    · intro h; exact ⟨(p, a, w, q), h, rfl⟩
    · rintro ⟨⟨p', a', w', q'⟩, htr, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hp, ha, hw, hq⟩
      have hp' : p' = p := eQ.injective (Fin.ext hp)
      have ha' : a' = a := eα.injective (Fin.ext ha)
      have hq' : q' = q := eQ.injective (Fin.ext hq)
      have hw' : w' = w := List.map_injective_iff.mpr
        (fun x y (h : (eα x).val = (eα y).val) => eα.injective (Fin.ext h)) hw
      subst hp'; subst ha'; subst hw'; subst hq'
      exact htr

/-- Characterization of `P.TransMatches`. -/
theorem transMatches_iff {NQ S : ℕ} {eQ : Q ≃ Fin NQ} {eα : α ≃ Fin S}
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} :
    P.TransMatches eQ eα trans ↔
      (∀ t ∈ trans, t.1 < NQ ∧ t.2.1 < S ∧ (∀ a ∈ t.2.2.1, a < S) ∧ t.2.2.2 < NQ) ∧
      ∀ p a w q,
        (p, a, w, q) ∈ P.transitions ↔
          ((eQ p).val, (eα a).val, w.map (fun x => (eα x).val), (eQ q).val) ∈ trans := by
  rfl

private theorem lift_word {S : ℕ} (eα : α ≃ Fin S) (w : List ℕ) (hw : ∀ x ∈ w, x < S) :
    ∃ w' : List α, w'.map (fun x => (eα x).val) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨xs', hxs'⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
    exact ⟨eα.symm ⟨x, hw x List.mem_cons_self⟩ :: xs', by simp [hxs']⟩

private theorem writeWordBound_gt (edges : List (ℕ × List ℕ × ℕ)) :
    ∀ e ∈ edges, e.2.1.length < FinNFA.writeWordBound edges := by
  have hfold : ∀ (l : List (ℕ × List ℕ × ℕ)) (acc : ℕ),
      acc ≤ l.foldl (fun a e => max a e.2.1.length) acc ∧
      ∀ e ∈ l, e.2.1.length ≤ l.foldl (fun a e => max a e.2.1.length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_refl _, by simp⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc x.2.1.length)
      refine ⟨le_trans (le_max_left _ _) h1, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hxs
      · exact le_trans (le_max_right _ _) h1
      · exact h2 e hxs
  intro e he
  exact Nat.lt_succ_of_le ((hfold edges 0).2 e he)

private theorem writeMacroEdges_iff [DecidableRel P.D.rel]
    {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans) :
    (∀ e ∈ FinNFA.writeMacroEdges S (P.D.depFn eα) trans,
      e.1 < NQ * S ∧ (∀ x ∈ e.2.1, x < S) ∧ e.2.2 < NQ * S) ∧
    ∀ (r s : Q) (c d : α) (w : List α),
      ((eQ r).val * S + (eα c).val, w.map (fun x => (eα x).val), (eQ s).val * S + (eα d).val) ∈
        FinNFA.writeMacroEdges S (P.D.depFn eα) trans ↔
        ∃ u v : List α, w = u ++ v ∧ (r, c, u ++ d :: v, s) ∈ P.transitions ∧
          ∀ x ∈ v, P.D.indep d x := by
  have hbound : ∀ e ∈ FinNFA.writeMacroEdges S (P.D.depFn eα) trans,
      e.1 < NQ * S ∧ (∀ x ∈ e.2.1, x < S) ∧ e.2.2 < NQ * S := by
    intro e he
    simp only [FinNFA.writeMacroEdges, List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
    obtain ⟨⟨tr, tc, tw, ts⟩, ht_mem, pos, hpos, hmatch⟩ := he
    obtain ⟨hr, hc, htw, hs⟩ := htr.1 _ ht_mem
    rw [List.getElem?_eq_getElem hpos] at hmatch
    dsimp only at hmatch
    by_cases hall : ((tw.drop (pos + 1)).all fun x => !P.D.depFn eα tw[pos] x) = true
    · simp only [hall, ↓reduceIte, Option.some.injEq] at hmatch
      subst hmatch
      have hd : tw[pos] < S := htw _ (List.getElem_mem hpos)
      refine ⟨by nlinarith, ?_, by nlinarith⟩
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with h1 | h2
      · exact htw x (List.mem_of_mem_take h1)
      · exact htw x (List.mem_of_mem_drop h2)
    · simp [hall] at hmatch
  refine ⟨hbound, fun r s c d w => ?_⟩
  simp only [FinNFA.writeMacroEdges, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  have hS : 0 < S := Nat.pos_of_ne_zero fun h0 => by have := (eα c).isLt; omega
  have hpair_inj : ∀ {p₁ p₂ : Q} {a₁ a₂ : α},
      (eQ p₁).val * S + (eα a₁).val = (eQ p₂).val * S + (eα a₂).val → p₁ = p₂ ∧ a₁ = a₂ := by
    intro p₁ p₂ a₁ a₂ h
    have hmod := congrArg (· % S) h
    have hdiv := congrArg (· / S) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (eα a₁).isLt,
      Nat.mod_eq_of_lt (eα a₂).isLt] at hmod
    rw [Nat.mul_comm _ S, Nat.mul_comm _ S, Nat.mul_add_div hS, Nat.mul_add_div hS,
      Nat.div_eq_of_lt (eα a₁).isLt, Nat.div_eq_of_lt (eα a₂).isLt, add_zero, add_zero] at hdiv
    exact ⟨eQ.injective (Fin.ext hdiv), eα.injective (Fin.ext hmod)⟩
  constructor
  · rintro ⟨⟨tr, tc, tw, ts⟩, ht_mem, pos, hpos, hmatch⟩
    obtain ⟨hr, hc, htw, hs⟩ := htr.1 _ ht_mem
    rw [List.getElem?_eq_getElem hpos] at hmatch
    dsimp only at hmatch
    by_cases hall : ((tw.drop (pos + 1)).all fun x => !P.D.depFn eα tw[pos] x) = true
    · simp only [hall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hmatch
      rcases hmatch with ⟨hsrc, hw_eq, hdst⟩
      obtain ⟨wFull, rfl⟩ := lift_word eα tw htw
      have hpos' : pos < wFull.length := by simpa using hpos
      let r' := eQ.symm ⟨tr, hr⟩
      let c' := eα.symm ⟨tc, hc⟩
      let s' := eQ.symm ⟨ts, hs⟩
      have htr' : (eQ r').val = tr := by simp [r']
      have htc' : (eα c').val = tc := by simp [c']
      have hts' : (eQ s').val = ts := by simp [s']
      rw [← htr', ← htc'] at hsrc
      rw [← hts', List.getElem_map] at hdst
      obtain ⟨rfl, rfl⟩ := hpair_inj hsrc
      obtain ⟨rfl, hdeq⟩ := hpair_inj hdst
      have htrP : (r', c', wFull, s') ∈ P.transitions := (htr.2 r' c' wFull s').mpr (by
        simpa [htr', htc', hts'] using ht_mem)
      let u := wFull.take pos
      let v := wFull.drop (pos + 1)
      have hsplit : u ++ d :: v = wFull := by
        have h1 := List.take_append_drop pos wFull
        have h2 : wFull.drop pos = wFull[pos] :: wFull.drop (pos + 1) :=
          List.drop_eq_getElem_cons hpos'
        rw [← hdeq, ← h2]
        exact h1
      have huv_eq : w = u ++ v := by
        apply List.map_injective_iff.mpr
          (fun x y (h : (eα x).val = (eα y).val) => eα.injective (Fin.ext h))
        rw [List.map_append, List.map_take, List.map_drop, hw_eq]
      refine ⟨u, v, huv_eq, hsplit.symm ▸ htrP, fun x hx => ?_⟩
      rw [List.all_eq_true] at hall
      have hx_in : (eα x).val ∈ (wFull.map fun y => (eα y).val).drop (pos + 1) := by
        rw [← List.map_drop]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      have hdep_f := hall _ hx_in
      rw [List.getElem_map, hdeq, P.D.depFn_apply, Bool.not_eq_true', decide_eq_false_iff_not]
        at hdep_f
      exact P.D.indep_iff_not_rel.mpr hdep_f
    · simp [hall] at hmatch
  · rintro ⟨u, v, rfl, htrP, hind⟩
    refine ⟨((eQ r).val, (eα c).val, (u ++ d :: v).map (fun x => (eα x).val), (eQ s).val),
      (htr.2 r c (u ++ d :: v) s).mp htrP, u.length, by simp, ?_⟩
    have hpos : u.length < ((u ++ d :: v).map fun x => (eα x).val).length := by simp
    rw [List.getElem?_eq_getElem hpos]
    have hget : ((u ++ d :: v).map fun x => (eα x).val)[u.length] = (eα d).val := by simp
    have hdrop : ((u ++ d :: v).map fun x => (eα x).val).drop (u.length + 1) =
        v.map fun x => (eα x).val := by
      rw [← List.map_drop, List.drop_append]
      simp
    have htake : ((u ++ d :: v).map fun x => (eα x).val).take u.length =
        u.map fun x => (eα x).val := by
      rw [← List.map_take, List.take_append_of_le_length (le_refl _), List.take_length]
    have hall : (((u ++ d :: v).map fun x => (eα x).val).drop (u.length + 1)).all
        (fun e => !P.D.depFn eα ((u ++ d :: v).map fun x => (eα x).val)[u.length] e) = true := by
      rw [hdrop, hget, List.all_eq_true]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [P.D.depFn_apply, Bool.not_eq_true', decide_eq_false_iff_not]
      exact (hind x hx).not_rel
    dsimp only
    rw [hall, htake, hdrop, hget]
    simp

/-- Helper macro-reachability on base states `0 .. NQ * S - 1` induced by `edges`. -/
private inductive MacroReach (edges : List (ℕ × List ℕ × ℕ)) : ℕ → List ℕ → ℕ → Prop
  | nil (u : ℕ) : MacroReach edges u [] u
  | step {u v z : ℕ} {w₁ w₂ : List ℕ} :
      (u, w₁, v) ∈ edges → MacroReach edges v w₂ z → MacroReach edges u (w₁ ++ w₂) z

private theorem macroReach_append {edges : List (ℕ × List ℕ × ℕ)} {u v z : ℕ} {w₁ w₂ : List ℕ}
    (h1 : MacroReach edges u w₁ v) (h2 : MacroReach edges v w₂ z) :
    MacroReach edges u (w₁ ++ w₂) z := by
  induction h1 with
  | nil _ => exact h2
  | step he _ ih => rw [List.append_assoc]; exact MacroReach.step he (ih h2)

/-- Exact characterization of `EpsReach` in Kuske's write `ε`-NFA `𝒜_{p,a,q}`. -/
private theorem writeEps_structure (NQ S q : ℕ) (hq : q < NQ)
    (edges : List (ℕ × List ℕ × ℕ))
    (hedges : ∀ e ∈ edges, e.1 < NQ * S ∧ (∀ x ∈ e.2.1, x < S) ∧ e.2.2 < NQ * S) :
    let N := FinNFA.writeEpsNumStates NQ S edges
    let symT := FinNFA.writeEpsSymTrans NQ S edges q
    let epsT := FinNFA.writeEpsTrans edges
    -- (1) `EpsReach` from base `u < NQ * S` to `NQ * S` is `MacroReach` + `(q,c) -c-> NQ * S`.
    (∀ u < NQ * S, ∀ w : List ℕ,
      FinNFA.EpsReach N symT epsT u w (NQ * S) ↔
        ∃ c < S, ∃ w₀, w = w₀ ++ [c] ∧ MacroReach edges u w₀ (q * S + c)) ∧
    -- (2) Every non-empty loop `EpsReach st w st` rotates to a base `MacroReach` loop.
    (∀ st w, w ≠ [] → FinNFA.EpsReach N symT epsT st w st →
      ∃ u < NQ * S, ∃ w₁ w₂, w = w₁ ++ w₂ ∧ MacroReach edges u (w₂ ++ w₁) u) := by
  intro N symT epsT
  let B := NQ * S + 1
  let W := FinNFA.writeWordBound edges
  have hW_pos : 0 < W := Nat.succ_pos _
  have hB_le_N : B ≤ N := Nat.le_add_right _ _
  have hNQS_lt_B : NQ * S < B := Nat.lt_succ_self _
  -- Injectivity of `writeAuxState B W`.
  have haux_inj : ∀ e₁ p₁ e₂ p₂, p₁ < W → p₂ < W →
      FinNFA.writeAuxState B W e₁ p₁ = FinNFA.writeAuxState B W e₂ p₂ → e₁ = e₂ ∧ p₁ = p₂ := by
    intro e₁ p₁ e₂ p₂ hp1 hp2 heq
    have hsub : e₁ * W + p₁ = e₂ * W + p₂ := by
      simp only [FinNFA.writeAuxState] at heq; omega
    have hmod := congrArg (· % W) hsub
    have hdiv := congrArg (· / W) hsub
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at hmod
    rw [Nat.mul_comm _ W, Nat.mul_comm _ W, Nat.mul_add_div hW_pos, Nat.mul_add_div hW_pos,
      Nat.div_eq_of_lt hp1, Nat.div_eq_of_lt hp2, add_zero, add_zero] at hdiv
    exact ⟨hdiv, hmod⟩
  -- Every `epsT` edge connects two base states `< NQ * S` via a `[]`-edge in `edges`.
  have heps_iff : ∀ u v, (u, v) ∈ epsT ↔ (u, [], v) ∈ edges := by
    intro u v
    simp only [epsT, FinNFA.writeEpsTrans, List.mem_filterMap]
    constructor
    · rintro ⟨⟨u', w', v'⟩, hm, hcond⟩
      by_cases he : w'.isEmpty = true
      · simp only [he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcond
        rcases hcond with ⟨rfl, rfl⟩
        have hw : w' = [] := List.isEmpty_iff.mp he
        subst hw; exact hm
      · simp [he] at hcond
    · intro hm; exact ⟨(u, [], v), hm, by simp⟩
  -- `EpsClosure` stays fixed on states `≥ NQ * S`, and on `< NQ * S` yields `MacroReach []`.
  have hepsCl_ge : ∀ u v, NQ * S ≤ u → FinNFA.EpsClosure N epsT u v → u = v := by
    intro u v hu hcl
    have hgen := (FinNFA.epsClosure_iff.mp hcl).2
    induction hgen using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ =>
      have hm := (heps_iff _ _).mp hstep.2.2
      have hlt := (hedges _ hm).1
      omega
  have hepsCl_base : ∀ u v, u < NQ * S → FinNFA.EpsClosure N epsT u v →
      v < NQ * S ∧ MacroReach edges u [] v := by
    intro u v hu hcl
    have hgen := (FinNFA.epsClosure_iff.mp hcl).2
    clear hcl
    induction hgen with
    | refl => exact ⟨hu, MacroReach.nil u⟩
    | tail _ hstep ih =>
      have hm := (heps_iff _ _).mp hstep.2.2
      exact ⟨(hedges _ hm).2.2,
        by simpa using macroReach_append ih.2 (MacroReach.step hm (MacroReach.nil _))⟩
  -- Classify every edge `(s₁, a, s₂) ∈ symT`.
  have hsym_cases : ∀ s₁ a s₂, (s₁, a, s₂) ∈ symT →
      (∃ c < S, s₁ = q * S + c ∧ a = c ∧ s₂ = NQ * S) ∨
      (∃ src dst, (src, [a], dst) ∈ edges ∧ s₁ = src ∧ s₂ = dst) ∨
      (∃ (eIdx : ℕ) (he : eIdx < edges.length) (pos : ℕ) (hpos : pos < edges[eIdx].2.1.length),
        2 ≤ edges[eIdx].2.1.length ∧
        a = edges[eIdx].2.1[pos] ∧
        s₁ = (if pos = 0 then edges[eIdx].1 else FinNFA.writeAuxState B W eIdx pos) ∧
        s₂ = (if pos + 1 = edges[eIdx].2.1.length then edges[eIdx].2.2
              else FinNFA.writeAuxState B W eIdx (pos + 1))) := by
    intro s₁ a s₂ hmem
    simp only [symT, FinNFA.writeEpsSymTrans, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap] at hmem
    rcases hmem with ⟨c, hc, heq⟩ | ⟨eIdx, heIdx, hpath⟩
    · simp only [Prod.mk.injEq] at heq
      exact Or.inl ⟨c, hc, heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
    · right
      rw [List.getElem?_eq_getElem heIdx] at hpath
      cases hwd : edges[eIdx].2.1 with
      | nil => simp [hwd] at hpath
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [hwd, List.mem_singleton, Prod.mk.injEq] at hpath
          rcases hpath with ⟨rfl, rfl, rfl⟩
          left
          refine ⟨edges[eIdx].1, edges[eIdx].2.2, ?_, rfl, rfl⟩
          have hm := List.getElem_mem heIdx
          rcases hprod : edges[eIdx] with ⟨src, wd, dst⟩
          rw [hprod] at hwd hm
          dsimp only at hwd
          subst hwd
          exact hm
        | cons y rest =>
          right
          simp only [hwd, List.mem_filterMap, List.mem_range] at hpath
          obtain ⟨pos, hpos, hstep⟩ := hpath
          rw [List.getElem?_eq_getElem hpos] at hstep
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          have hlen_eq : edges[eIdx].2.1.length = (x :: y :: rest).length := by rw [hwd]
          refine ⟨eIdx, heIdx, pos, hlen_eq.symm ▸ hpos, by simp [hwd], ?_, ?_, ?_⟩
          · rw [← hstep.2.1]; simp [hwd]
          · rw [← hstep.1]; simp [B, W]
          · rw [← hstep.2.2]; simp [B, W, hlen_eq]
  -- `accept = NQ * S` has no outgoing symbol transitions and no outgoing ε-transitions.
  have hno_out_accept : ∀ a s₂, (NQ * S, a, s₂) ∉ symT := by
    intro a s₂ hm
    rcases hsym_cases _ _ _ hm with ⟨c, hc, h1, _, _⟩ | ⟨src, dst, he, h1, _⟩ |
        ⟨eIdx, he, pos, hpos, _, _, h1, _⟩
    · have : q * S + c < NQ * S := by nlinarith
      omega
    · have := (hedges _ he).1; omega
    · split_ifs at h1 with hp0
      · have := (hedges _ (List.getElem_mem he)).1; omega
      · simp only [FinNFA.writeAuxState, B] at h1; omega
  -- Unique outgoing path from an auxiliary state `writeAuxState B W eIdx pos` (`1 ≤ pos < len`).
  have haux_walk : ∀ (eIdx : ℕ) (he : eIdx < edges.length) (pos : ℕ) (h1 : 1 ≤ pos)
      (h2 : pos < edges[eIdx].2.1.length) (w : List ℕ) (target : ℕ),
      FinNFA.EpsReach N symT epsT (FinNFA.writeAuxState B W eIdx pos) w target →
      (w.length < edges[eIdx].2.1.length - pos ∧
        w = (edges[eIdx].2.1.drop pos).take w.length ∧
        target = FinNFA.writeAuxState B W eIdx (pos + w.length)) ∨
      (∃ w_rem, w = edges[eIdx].2.1.drop pos ++ w_rem ∧
        FinNFA.EpsReach N symT epsT edges[eIdx].2.2 w_rem target) := by
    intro eIdx he
    have hlen_lt_W : edges[eIdx].2.1.length < W := writeWordBound_gt edges _ (List.getElem_mem he)
    intro pos h1 h2 w
    induction w generalizing pos with
    | nil =>
      intro target hr
      rw [FinNFA.epsReach_nil] at hr
      have hge : NQ * S ≤ FinNFA.writeAuxState B W eIdx pos := by
        simp only [FinNFA.writeAuxState, B]; omega
      have heq := hepsCl_ge _ _ hge hr
      left
      exact ⟨by simp; omega, by simp, by simpa using heq.symm⟩
    | cons a ws ih =>
      intro target hr
      rw [FinNFA.epsReach_cons] at hr
      obtain ⟨r₁, r₂, hcl, _, _, hsym, hrest⟩ := hr
      have hge : NQ * S ≤ FinNFA.writeAuxState B W eIdx pos := by
        simp only [FinNFA.writeAuxState, B]; omega
      have hr1_eq : FinNFA.writeAuxState B W eIdx pos = r₁ := hepsCl_ge _ _ hge hcl
      subst hr1_eq
      rcases hsym_cases _ _ _ hsym with ⟨c, hc, hs1, _, _⟩ | ⟨src, dst, hme, hs1, _⟩ |
          ⟨eIdx', he', pos', hpos', _, ha_eq, hs1, hs2⟩
      · have : q * S + c < B := by simp only [B]; nlinarith
        simp only [FinNFA.writeAuxState] at hs1; omega
      · have := (hedges _ hme).1; simp only [FinNFA.writeAuxState, B] at hs1; omega
      · split_ifs at hs1 with hp0'
        · have := (hedges _ (List.getElem_mem he')).1
          simp only [FinNFA.writeAuxState, B] at hs1; omega
        · have hlen'_W := writeWordBound_gt edges _ (List.getElem_mem he')
          obtain ⟨rfl, rfl⟩ := haux_inj eIdx pos eIdx' pos' (by omega) (by omega) hs1
          split_ifs at hs2 with hlast
          · right
            subst hs2
            refine ⟨ws, ?_, hrest⟩
            rw [List.drop_eq_getElem_cons h2, ha_eq]
            have hdnil : edges[eIdx].2.1.drop (pos + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            simp [hdnil]
          · subst hs2
            rcases ih (pos + 1) (by omega) (by omega) target hrest with
              ⟨hlt, hpref, htgt⟩ | ⟨w_rem, hws, hrem⟩
            · left
              refine ⟨by simp; omega, ?_, by rw [htgt]; simp [FinNFA.writeAuxState]; omega⟩
              rw [List.drop_eq_getElem_cons h2, List.length_cons, List.take_succ_cons, ha_eq]
              exact congrArg (edges[eIdx].2.1[pos] :: ·) hpref
            · right
              refine ⟨w_rem, ?_, hrem⟩
              rw [List.drop_eq_getElem_cons h2, ha_eq, hws, List.cons_append]
  -- Append lemma for `EpsReach`.
  have heps_append : ∀ a w₁ b w₂ c,
      FinNFA.EpsReach N symT epsT a w₁ b → FinNFA.EpsReach N symT epsT b w₂ c →
      FinNFA.EpsReach N symT epsT a (w₁ ++ w₂) c := by
    intro a w₁
    induction w₁ generalizing a with
    | nil =>
      intro b w₂ c h1 h2
      rw [FinNFA.epsReach_nil] at h1
      cases w₂ with
      | nil =>
        rw [List.nil_append]
        rw [FinNFA.epsReach_nil] at h2 ⊢
        exact FinNFA.epsClosure_iff.mpr
          ⟨(FinNFA.epsClosure_iff.mp h1).1,
            Relation.ReflTransGen.trans (FinNFA.epsClosure_iff.mp h1).2
              (FinNFA.epsClosure_iff.mp h2).2⟩
      | cons x xs =>
        rw [List.nil_append]
        rw [FinNFA.epsReach_cons] at h2 ⊢
        obtain ⟨r₁, r₂, hcl, hlt1, hlt2, hs, hr⟩ := h2
        exact ⟨r₁, r₂,
          FinNFA.epsClosure_iff.mpr ⟨(FinNFA.epsClosure_iff.mp h1).1,
            Relation.ReflTransGen.trans (FinNFA.epsClosure_iff.mp h1).2
              (FinNFA.epsClosure_iff.mp hcl).2⟩, hlt1, hlt2, hs, hr⟩
    | cons x xs ih =>
      intro b w₂ c h1 h2
      rw [FinNFA.epsReach_cons] at h1
      obtain ⟨r₁, r₂, hcl, hlt1, hlt2, hs, hr⟩ := h1
      rw [List.cons_append, FinNFA.epsReach_cons]
      exact ⟨r₁, r₂, hcl, hlt1, hlt2, hs, ih r₂ b w₂ c hr h2⟩
  -- Forward walk along a length-≥2 edge from any `pos < full.length`.
  have hwalk_edge : ∀ (eIdx : ℕ) (he : eIdx < edges.length),
      2 ≤ edges[eIdx].2.1.length →
      ∀ pos (hpos : pos < edges[eIdx].2.1.length),
        FinNFA.EpsReach N symT epsT
          (if pos = 0 then edges[eIdx].1 else FinNFA.writeAuxState B W eIdx pos)
          (edges[eIdx].2.1.drop pos) edges[eIdx].2.2 := by
    intro eIdx he hlen2
    have hme := List.getElem_mem he
    have hu : edges[eIdx].1 < NQ * S := (hedges _ hme).1
    have hv : edges[eIdx].2.2 < NQ * S := (hedges _ hme).2.2
    have hlen_lt_W : edges[eIdx].2.1.length < W := writeWordBound_gt edges _ hme
    rcases hprod : edges[eIdx] with ⟨u, full, v⟩
    rw [hprod] at hlen2 hu hv hlen_lt_W
    dsimp only at hlen2 hu hv hlen_lt_W ⊢
    cases full with
    | nil => simp at hlen2
    | cons x xs =>
      cases xs with
      | nil => simp at hlen2
      | cons y rest =>
        intro pos
        induction hrem : (x :: y :: rest).length - pos generalizing pos with
        | zero => intro hpos; omega
        | succ d ih =>
          intro hpos
          rw [List.drop_eq_getElem_cons hpos, FinNFA.epsReach_cons]
          let st1 := if pos = 0 then u else FinNFA.writeAuxState B W eIdx pos
          let st2 := if pos + 1 = (x :: y :: rest).length then v
            else FinNFA.writeAuxState B W eIdx (pos + 1)
          have hst1_lt : st1 < N := by
            dsimp only [st1]; split_ifs
            · omega
            · simp only [FinNFA.writeAuxState, N, FinNFA.writeEpsNumStates, B]
              change NQ * S + 1 + eIdx * W + pos < NQ * S + 1 + edges.length * W
              have : eIdx * W + pos < edges.length * W := by nlinarith
              omega
          have hst2_lt : st2 < N := by
            dsimp only [st2]; split_ifs
            · omega
            · simp only [FinNFA.writeAuxState, N, FinNFA.writeEpsNumStates, B]
              change NQ * S + 1 + eIdx * W + (pos + 1) < NQ * S + 1 + edges.length * W
              have : eIdx * W + (pos + 1) < edges.length * W := by nlinarith
              omega
          have hmem_sym : (st1, (x :: y :: rest)[pos], st2) ∈ symT := by
            simp only [symT, FinNFA.writeEpsSymTrans, List.mem_append, List.mem_flatMap,
              List.mem_range]
            right
            refine ⟨eIdx, he, ?_⟩
            rw [List.getElem?_eq_getElem he, hprod]
            simp only [List.mem_filterMap, List.mem_range]
            refine ⟨pos, hpos, ?_⟩
            rw [List.getElem?_eq_getElem hpos]
            simp [st1, st2, B, W]
          refine ⟨st1, st2, FinNFA.epsClosure_iff.mpr ⟨hst1_lt, .refl⟩, hst1_lt, hst2_lt,
            hmem_sym, ?_⟩
          by_cases hlast : pos + 1 = (x :: y :: rest).length
          · have hdnil : (x :: y :: rest).drop (pos + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdnil, FinNFA.epsReach_nil, FinNFA.epsClosure_iff]
            simp only [st2, hlast, ↓reduceIte]
            exact ⟨by omega, .refl⟩
          · have hst2_eq : st2 = if pos + 1 = 0 then u else
                FinNFA.writeAuxState B W eIdx (pos + 1) := by
              simp only [st2, hlast, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
            rw [hst2_eq]
            exact ih (pos + 1) (by omega) (by omega)
  -- Forward construction: `MacroReach` implies `EpsReach`.
  have hmacro_to_eps : ∀ u w v, u < NQ * S → MacroReach edges u w v →
      FinNFA.EpsReach N symT epsT u w v := by
    have hstep_eps : ∀ u w₁ v, (u, w₁, v) ∈ edges →
        FinNFA.EpsReach N symT epsT u w₁ v := by
      intro u w₁ v hme
      obtain ⟨eIdx, heIdx, hedge_eq⟩ := List.mem_iff_getElem.mp hme
      have hu : u < NQ * S := (hedges _ hme).1
      have hv : v < NQ * S := (hedges _ hme).2.2
      cases w₁ with
      | nil =>
        rw [FinNFA.epsReach_nil, FinNFA.epsClosure_iff]
        exact ⟨by omega, Relation.ReflTransGen.single ⟨by omega, by omega, (heps_iff u v).mpr hme⟩⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [FinNFA.epsReach_cons]
          refine ⟨u, v, FinNFA.epsClosure_iff.mpr ⟨by omega, .refl⟩, by omega, by omega, ?_,
            FinNFA.epsReach_nil.mpr (FinNFA.epsClosure_iff.mpr ⟨by omega, .refl⟩)⟩
          simp only [symT, FinNFA.writeEpsSymTrans, List.mem_append, List.mem_flatMap,
            List.mem_range]
          right
          refine ⟨eIdx, heIdx, ?_⟩
          rw [List.getElem?_eq_getElem heIdx, hedge_eq]
          simp
        | cons y rest =>
          have hlen2 : 2 ≤ edges[eIdx].2.1.length := by rw [hedge_eq]; simp
          have hw0 := hwalk_edge eIdx heIdx hlen2 0 (by omega)
          simpa [hedge_eq] using hw0
    intro u w v hu hm
    induction hm with
    | nil _ => exact FinNFA.epsReach_nil.mpr (FinNFA.epsClosure_iff.mpr ⟨by omega, .refl⟩)
    | @step u₁ v₁ z w₁ w₂ hme _ ih =>
      exact heps_append u₁ w₁ v₁ w₂ z (hstep_eps u₁ w₁ v₁ hme) (ih (hedges _ hme).2.2)
  -- Backward decomposition of `EpsReach` starting from a base state `u < NQ * S` to a state `< B`.
  have hbase_to_base_or_acc : ∀ n (w : List ℕ), w.length = n →
      ∀ u target, u < NQ * S → target < B →
      FinNFA.EpsReach N symT epsT u w target →
      (target < NQ * S ∧ MacroReach edges u w target) ∨
      (target = NQ * S ∧ ∃ c < S, ∃ w₀, w = w₀ ++ [c] ∧ MacroReach edges u w₀ (q * S + c)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw u target hu htgt hr
      cases w with
      | nil =>
        rw [FinNFA.epsReach_nil] at hr
        exact Or.inl (hepsCl_base u target hu hr)
      | cons a ws =>
        rw [FinNFA.epsReach_cons] at hr
        obtain ⟨r₁, r₂, hcl, _, _, hsym, hrest⟩ := hr
        obtain ⟨hr1_lt, hmr_u⟩ := hepsCl_base u r₁ hu hcl
        rcases hsym_cases r₁ a r₂ hsym with ⟨c, hc, hr1_eq, ha_eq, hr2_eq⟩ |
            ⟨src, dst, hme, hr1_eq, hr2_eq⟩ |
            ⟨eIdx, heIdx, pos, hpos, hlen2, ha_eq, hr1_eq, hr2_eq⟩
        · -- Accept edge `(q * S + c, c, NQ * S)`.
          subst hr1_eq; subst ha_eq; subst hr2_eq
          cases ws with
          | nil =>
            rw [FinNFA.epsReach_nil] at hrest
            have htgt_eq := hepsCl_ge (NQ * S) target (le_refl _) hrest
            exact Or.inr ⟨htgt_eq.symm, a, hc, [], rfl, hmr_u⟩
          | cons a' ws' =>
            rw [FinNFA.epsReach_cons] at hrest
            obtain ⟨r₁', r₂', hcl', _, _, hsym', _⟩ := hrest
            have hr1'_eq := hepsCl_ge (NQ * S) r₁' (le_refl _) hcl'
            subst hr1'_eq
            exact False.elim (hno_out_accept a' r₂' hsym')
        · -- Length-1 macro-edge `(src, [a], dst) ∈ edges`.
          subst hr1_eq; subst hr2_eq
          have hmr_step : MacroReach edges u [a] r₂ := by
            simpa using macroReach_append hmr_u (MacroReach.step hme (MacroReach.nil r₂))
          rcases ih ws.length (by simp at hw; omega) ws rfl r₂ target
              (hedges _ hme).2.2 htgt hrest with
            ⟨htlt, hmr_rest⟩ | ⟨hteq, c, hc, w₀, rfl, hmr_rest⟩
          · exact Or.inl ⟨htlt, by simpa using macroReach_append hmr_step hmr_rest⟩
          · exact Or.inr ⟨hteq, c, hc, a :: w₀, rfl,
              by simpa using macroReach_append hmr_step hmr_rest⟩
        · -- Length-`≥ 2` macro-edge `(eIdx, pos)`: `r₁ < NQ * S < B` forces `pos = 0`.
          have hp0 : pos = 0 := by
            by_contra hne
            simp only [hne, ↓reduceIte, FinNFA.writeAuxState, B] at hr1_eq
            omega
          subst hp0
          simp only [↓reduceIte, show ¬ (0 + 1 = edges[eIdx].2.1.length) from by omega]
            at hr1_eq hr2_eq
          subst hr1_eq; subst hr2_eq
          rcases haux_walk eIdx heIdx 1 (le_refl 1) (by omega) ws target hrest with
            ⟨_, _, htgt_aux⟩ | ⟨w_rem, rfl, hrem⟩
          · simp only [FinNFA.writeAuxState] at htgt_aux; omega
          · have hwd_eq : a :: edges[eIdx].2.1.drop 1 = edges[eIdx].2.1 := by
              rw [ha_eq, ← List.drop_eq_getElem_cons (by omega), List.drop_zero]
            have hme := List.getElem_mem heIdx
            have hme' : (edges[eIdx].1, edges[eIdx].2.1, edges[eIdx].2.2) ∈ edges := by
              simp [hme]
            have hmr_step : MacroReach edges u edges[eIdx].2.1 edges[eIdx].2.2 := by
              simpa using macroReach_append hmr_u (MacroReach.step hme' (MacroReach.nil _))
            have hrem_lt : w_rem.length < n := by
              simp only [List.length_cons, List.length_append] at hw
              omega
            rcases ih w_rem.length hrem_lt w_rem rfl edges[eIdx].2.2 target
                (hedges _ hme).2.2 htgt hrem with
              ⟨htlt, hmr_rest⟩ | ⟨hteq, c, hc, w₀, rfl, hmr_rest⟩
            · refine Or.inl ⟨htlt, ?_⟩
              rw [← List.cons_append, hwd_eq]
              exact macroReach_append hmr_step hmr_rest
            · refine Or.inr ⟨hteq, c, hc, edges[eIdx].2.1 ++ w₀, ?_,
                macroReach_append hmr_step hmr_rest⟩
              rw [← List.cons_append, hwd_eq, List.append_assoc]
  -- Assemble parts (1) and (2).
  refine ⟨?_, ?_⟩
  · intro u hu w
    constructor
    · intro hr
      rcases hbase_to_base_or_acc w.length w rfl u (NQ * S) hu hNQS_lt_B hr with
        ⟨hlt, _⟩ | ⟨_, c, hc, w₀, hw, hmr⟩
      · omega
      · exact ⟨c, hc, w₀, hw, hmr⟩
    · rintro ⟨c, hc, w₀, rfl, hmr⟩
      have h1 := hmacro_to_eps u w₀ (q * S + c) hu hmr
      have hacc_mem : (q * S + c, c, NQ * S) ∈ symT := by
        simp only [symT, FinNFA.writeEpsSymTrans, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨c, hc, rfl⟩
      have hqs_lt : q * S + c < N := by
        have : q * S + c < NQ * S := by nlinarith
        omega
      have h2 : FinNFA.EpsReach N symT epsT (q * S + c) [c] (NQ * S) := by
        rw [FinNFA.epsReach_cons]
        exact ⟨q * S + c, NQ * S, FinNFA.epsClosure_iff.mpr ⟨hqs_lt, .refl⟩, hqs_lt, by omega,
          hacc_mem, FinNFA.epsReach_nil.mpr (FinNFA.epsClosure_iff.mpr ⟨by omega, .refl⟩)⟩
      exact heps_append u w₀ (q * S + c) [c] (NQ * S) h1 h2
  · intro st w hwne hr
    by_cases hlt : st < NQ * S
    · rcases hbase_to_base_or_acc w.length w rfl st st hlt (by omega) hr with
        ⟨_, hmr⟩ | ⟨heq, _⟩
      · exact ⟨st, hlt, [], w, rfl, by simpa using hmr⟩
      · omega
    · cases w with
      | nil => exact False.elim (hwne rfl)
      | cons a ws =>
        rw [FinNFA.epsReach_cons] at hr
        obtain ⟨r₁, r₂, hcl, _, _, hsym, hrest⟩ := hr
        have hr1_eq : st = r₁ := hepsCl_ge st r₁ (not_lt.mp hlt) hcl
        subst hr1_eq
        by_cases heq_acc : st = NQ * S
        · subst heq_acc; exact False.elim (hno_out_accept a r₂ hsym)
        · -- `st ≥ B`, so `st` must be `writeAuxState B W eIdx pos` with `1 ≤ pos < len`.
          have hst_ge_B : B ≤ st := by simp only [B]; omega
          rcases hsym_cases st a r₂ hsym with ⟨c, hc, hs1, _, _⟩ | ⟨src, dst, hme, hs1, _⟩ |
              ⟨eIdx, heIdx, pos, hpos, hlen2, ha_eq, hs1, hs2⟩
          · have : q * S + c < B := by simp only [B]; nlinarith
            omega
          · have := (hedges _ hme).1; omega
          · have hpos_ne : pos ≠ 0 := by
              intro hp0; simp only [hp0, ↓reduceIte] at hs1
              have := (hedges _ (List.getElem_mem heIdx)).1; omega
            simp only [hpos_ne, ↓reduceIte] at hs1
            have hr_full : FinNFA.EpsReach N symT epsT
                (FinNFA.writeAuxState B W eIdx pos) (a :: ws)
                (FinNFA.writeAuxState B W eIdx pos) := by
              rw [← hs1, FinNFA.epsReach_cons]
              exact ⟨st, r₂, hcl, (FinNFA.epsClosure_iff.mp hcl).1,
                by cases ws with
                  | nil => exact (FinNFA.epsClosure_iff.mp (FinNFA.epsReach_nil.mp hrest)).1
                  | cons _ _ =>
                    obtain ⟨_, _, hcl', _, _, _, _⟩ := FinNFA.epsReach_cons.mp hrest
                    exact (FinNFA.epsClosure_iff.mp hcl').1,
                hsym, hrest⟩
            rcases haux_walk eIdx heIdx pos (Nat.pos_of_ne_zero hpos_ne) hpos (a :: ws)
                (FinNFA.writeAuxState B W eIdx pos) hr_full with
              ⟨hlt_len, _, heq_aux⟩ | ⟨w_rem, hw_split, hrem⟩
            · have hlen_W := writeWordBound_gt edges _ (List.getElem_mem heIdx)
              obtain ⟨_, hpeq⟩ := haux_inj eIdx pos eIdx (pos + (a :: ws).length)
                (by omega) (by omega) heq_aux
              simp at hpeq
            · -- Rotate the loop to start at `dst = edges[eIdx].2.2 < NQ * S`!
              have hdst_lt : edges[eIdx].2.2 < NQ * S := (hedges _ (List.getElem_mem heIdx)).2.2
              have hwalk_out : FinNFA.EpsReach N symT epsT
                  (FinNFA.writeAuxState B W eIdx pos) (edges[eIdx].2.1.drop pos)
                  edges[eIdx].2.2 := by
                have h := hwalk_edge eIdx heIdx hlen2 pos hpos
                simpa [hpos_ne] using h
              have hloop_dst := heps_append edges[eIdx].2.2 w_rem
                (FinNFA.writeAuxState B W eIdx pos) (edges[eIdx].2.1.drop pos)
                edges[eIdx].2.2 hrem hwalk_out
              rcases hbase_to_base_or_acc _ _ rfl edges[eIdx].2.2 edges[eIdx].2.2 hdst_lt
                  (by omega) hloop_dst with ⟨_, hmr⟩ | ⟨heq, _⟩
              · exact ⟨edges[eIdx].2.2, hdst_lt, edges[eIdx].2.1.drop pos, w_rem, hw_split, hmr⟩
              · omega

private theorem macroReach_to_writePath [DecidableRel P.D.rel]
    {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans) :
    ∀ (r q : Q) (c d : α) (w : List α),
      MacroReach (FinNFA.writeMacroEdges S (P.D.depFn eα) trans)
        ((eQ r).val * S + (eα c).val) (w.map fun x => (eα x).val)
        ((eQ q).val * S + (eα d).val) →
      P.WritePath r c (w ++ [d]) q := by
  have ⟨hbound, hmacro_iff⟩ := P.writeMacroEdges_iff eQ eα htr
  intro r q c d w hm
  generalize hsrc : (eQ r).val * S + (eα c).val = src at hm
  generalize hdst : (eQ q).val * S + (eα d).val = dst at hm
  generalize hwm : w.map (fun x => (eα x).val) = wm at hm
  induction hm generalizing r c w with
  | nil u =>
    have hw_nil : w = [] := List.map_eq_nil_iff.mp hwm
    subst hw_nil
    have hSpos : 0 < S := Nat.pos_of_ne_zero fun h0 => by have := (eα c).isLt; omega
    have heq : (eQ r).val * S + (eα c).val = (eQ q).val * S + (eα d).val := hsrc.trans hdst.symm
    have hmod := congrArg (· % S) heq
    have hdiv := congrArg (· / S) heq
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (eα c).isLt,
      Nat.mod_eq_of_lt (eα d).isLt] at hmod
    rw [Nat.mul_comm _ S, Nat.mul_comm _ S, Nat.mul_add_div hSpos, Nat.mul_add_div hSpos,
      Nat.div_eq_of_lt (eα c).isLt, Nat.div_eq_of_lt (eα d).isLt, add_zero, add_zero] at hdiv
    have hrq : r = q := eQ.injective (Fin.ext hdiv)
    have hcd : c = d := eα.injective (Fin.ext hmod)
    subst hrq; subst hcd
    exact WritePath.stop r c
  | @step u v z w₁ w₂ hme _ ih =>
    have hv_lt : v < NQ * S := (hbound _ hme).2.2
    have hSpos : 0 < S := Nat.pos_of_ne_zero fun h0 => by have := (eα c).isLt; omega
    let s := eQ.symm ⟨v / S, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hv_lt)⟩
    let e := eα.symm ⟨v % S, Nat.mod_lt _ hSpos⟩
    have hv_eq : (eQ s).val * S + (eα e).val = v := by
      simp only [s, e, Equiv.apply_symm_apply]
      rw [mul_comm]
      exact Nat.div_add_mod v S
    obtain ⟨w₁', hw₁'⟩ := lift_word eα w₁ (hbound _ hme).2.1
    have hme' : ((eQ r).val * S + (eα c).val, w₁'.map (fun x => (eα x).val),
        (eQ s).val * S + (eα e).val) ∈ FinNFA.writeMacroEdges S (P.D.depFn eα) trans := by
      rw [hsrc, hv_eq, hw₁']; exact hme
    obtain ⟨u₁, v₁, rfl, htrP, hind⟩ := (hmacro_iff r s c e w₁').mp hme'
    have hw_split : w = (u₁ ++ v₁) ++ w.drop (u₁ ++ v₁).length := by
      have htake_eq : w.take (u₁ ++ v₁).length = u₁ ++ v₁ := by
        apply List.map_injective_iff.mpr
          (fun x y (h : (eα x).val = (eα y).val) => eα.injective (Fin.ext h))
        rw [List.map_take, hwm]
        have hw1len : (u₁ ++ v₁).length = w₁.length := by rw [← hw₁', List.length_map]
        rw [hw1len, List.take_append_of_le_length (le_refl _), List.take_length, hw₁']
      conv_lhs => rw [← List.take_append_drop (u₁ ++ v₁).length w]
      rw [htake_eq]
    have hw2_map : (w.drop (u₁ ++ v₁).length).map (fun x => (eα x).val) = w₂ := by
      rw [List.map_drop, hwm]
      have hw1len : (u₁ ++ v₁).length = w₁.length := by rw [← hw₁', List.length_map]
      rw [hw1len, List.drop_append]
      simp
    have hrest := ih s e (w.drop (u₁ ++ v₁).length) hv_eq hdst hw2_map
    rw [hw_split, List.append_assoc]
    exact WritePath.step htrP hind hrest

private theorem writePath_to_macroReach [DecidableRel P.D.rel]
    {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    {p q : Q} {a : α} {w : List α} (hwp : P.WritePath p a w q) :
    ∃ d : α, ∃ w₀ : List α, w = w₀ ++ [d] ∧
      MacroReach (FinNFA.writeMacroEdges S (P.D.depFn eα) trans)
        ((eQ p).val * S + (eα a).val) (w₀.map fun x => (eα x).val)
        ((eQ q).val * S + (eα d).val) := by
  have ⟨_, hmacro_iff⟩ := P.writeMacroEdges_iff eQ eα htr
  induction hwp with
  | stop q c => exact ⟨c, [], rfl, MacroReach.nil _⟩
  | @step r s q c d u v w' htrP hind _ ih =>
    obtain ⟨e, w₀, rfl, hmr⟩ := ih
    have hme := (hmacro_iff r s c d (u ++ v)).mpr ⟨u, v, rfl, htrP, hind⟩
    refine ⟨e, (u ++ v) ++ w₀, by simp [List.append_assoc], ?_⟩
    rw [List.map_append]
    exact MacroReach.step hme hmr

/-- Every `MacroReach` loop on a base state of a loop-connected tPDS has connected alphabet
(`main.tex` lines 1387–1424). -/
private theorem macroReach_loop_isConnected [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hLC : P.IsLoopConnected)
    {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    {u : ℕ} (hu : u < NQ * S) {w : List α}
    (hm : MacroReach (FinNFA.writeMacroEdges S (P.D.depFn eα) trans)
      u (w.map fun x => (eα x).val) u) :
    P.D.IsConnected (DependenceAlphabet.wordAlph w) := by
  have ⟨hbound, hmacro_iff⟩ := P.writeMacroEdges_iff eQ eα htr
  have hSpos : 0 < S := by
    by_contra h0; push Not at h0
    have : S = 0 := Nat.le_zero.mp h0
    simp [this] at hu
  -- Convert `MacroReach` to an explicit `Fin (n + 1)` transition chain.
  have hchain_ex : ∀ {src dst : ℕ} {wm : List ℕ},
      src < NQ * S →
      MacroReach (FinNFA.writeMacroEdges S (P.D.depFn eα) trans) src wm dst →
      ∃ (n : ℕ) (ps : Fin (n + 1) → Q) (as : Fin (n + 1) → α) (us vs : Fin n → List α),
        (eQ (ps 0)).val * S + (eα (as 0)).val = src ∧
        (eQ (ps (Fin.last n))).val * S + (eα (as (Fin.last n))).val = dst ∧
        wm = ((List.ofFn fun i => us i ++ vs i).flatten).map (fun x => (eα x).val) ∧
        ∀ i : Fin n,
          (ps i.castSucc, as i.castSucc, us i ++ as i.succ :: vs i, ps i.succ) ∈ P.transitions ∧
          ∀ x ∈ vs i, P.D.indep (as i.succ) x := by
    intro src dst wm hsrc hmr
    induction hmr with
    | nil x =>
      let p₀ := eQ.symm ⟨x / S, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsrc)⟩
      let a₀ := eα.symm ⟨x % S, Nat.mod_lt _ hSpos⟩
      have hx : (eQ p₀).val * S + (eα a₀).val = x := by
        simp only [p₀, a₀, Equiv.apply_symm_apply]; rw [mul_comm]; exact Nat.div_add_mod x S
      exact ⟨0, fun _ => p₀, fun _ => a₀, Fin.elim0, Fin.elim0, hx, hx, by simp, fun i => i.elim0⟩
    | @step x y z w₁ w₂ hme _ ih =>
      obtain ⟨n, ps, as, us, vs, hstart, hend, hw2, hch⟩ := ih (hbound _ hme).2.2
      let p₀ := eQ.symm ⟨x / S, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsrc)⟩
      let a₀ := eα.symm ⟨x % S, Nat.mod_lt _ hSpos⟩
      have hx : (eQ p₀).val * S + (eα a₀).val = x := by
        simp only [p₀, a₀, Equiv.apply_symm_apply]; rw [mul_comm]; exact Nat.div_add_mod x S
      obtain ⟨w₁', hw₁'⟩ := lift_word eα w₁ (hbound _ hme).2.1
      have hme' : ((eQ p₀).val * S + (eα a₀).val, w₁'.map (fun c => (eα c).val),
          (eQ (ps 0)).val * S + (eα (as 0)).val) ∈
          FinNFA.writeMacroEdges S (P.D.depFn eα) trans := by
        rw [hx, hstart, hw₁']; exact hme
      obtain ⟨u₀, v₀, rfl, htr0, hind0⟩ := (hmacro_iff p₀ (ps 0) a₀ (as 0) w₁').mp hme'
      refine ⟨n + 1, Fin.cons p₀ ps, Fin.cons a₀ as, Fin.cons u₀ us, Fin.cons v₀ vs,
        by simpa using hx, by simpa [Fin.cons_last] using hend, ?_, ?_⟩
      · simp only [List.ofFn_succ, List.flatten_cons, Fin.cons_zero, Fin.cons_succ]
        rw [List.map_append, hw₁', hw2]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa using And.intro htr0 hind0
        · intro j; simpa using hch j
  obtain ⟨n, ps, as, us, vs, h0, hn, hwm, hch⟩ := hchain_ex hu hm
  have hpair_eq : (eQ (ps 0)).val * S + (eα (as 0)).val =
      (eQ (ps (Fin.last n))).val * S + (eα (as (Fin.last n))).val := h0.trans hn.symm
  have hmod := congrArg (· % S) hpair_eq
  have hdiv := congrArg (· / S) hpair_eq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (eα _).isLt] at hmod
  rw [Nat.mul_comm _ S, Nat.mul_comm _ S, Nat.mul_add_div hSpos, Nat.mul_add_div hSpos,
    Nat.div_eq_of_lt (eα _).isLt, Nat.div_eq_of_lt (eα _).isLt, add_zero, add_zero] at hdiv
  have hp_eq : ps 0 = ps (Fin.last n) := eQ.injective (Fin.ext hdiv)
  have ha_eq : as 0 = as (Fin.last n) := eα.injective (Fin.ext hmod)
  have hvnil : ∀ i : Fin n, vs i = [] :=
    (hP.loop_depOf_eq_and_suffix_nil ps as us vs ha_eq hch).2
  have hw_eq : w = (List.ofFn us).flatten := by
    apply List.map_injective_iff.mpr
      (fun x y (h : (eα x).val = (eα y).val) => eα.injective (Fin.ext h))
    rw [hwm]
    congr 2
    ext i
    simp [hvnil]
  rw [hw_eq]
  exact (P.isLoopConnected_iff.mp hLC).2 n ps as us vs hp_eq ha_eq hch

/-- **Lemma `lem:write1` (effective `FinNFA` version)** (`main.tex` lines 1347–1434):
`FinNFA.writeTraceNFA` accepts `tracePreimage ℋ_a` for Kuske's write-path language
`ℋ_a = {[w] | WritePath P p a w q}`. -/
theorem acceptsTrace_writeTraceNFA [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hLC : P.IsLoopConnected)
    {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    (p q : Q) (a : α) :
    P.D.AcceptsTrace eα
      (FinNFA.writeTraceNFA NQ S (P.D.depFn eα) trans (eQ p).val (eα a).val (eQ q).val)
      {t | ∃ w : List α, P.WritePath p a w q ∧ P.D.toTrace w = t} := by
  let edges := FinNFA.writeMacroEdges S (P.D.depFn eα) trans
  have ⟨hbound, _⟩ := P.writeMacroEdges_iff eQ eα htr
  obtain ⟨hacc_iff, hloop_rot⟩ := writeEps_structure NQ S (eQ q).val (eQ q).isLt edges hbound
  -- Verify every loop of `𝒜_{p,a,q}` has connected alphabet.
  have hloop : ∀ st (w : List α),
      FinNFA.EpsReach (FinNFA.writeEpsNumStates NQ S edges)
        (FinNFA.writeEpsSymTrans NQ S edges (eQ q).val) (FinNFA.writeEpsTrans edges)
        st (w.map fun x => (eα x).val) st →
      P.D.IsConnected (DependenceAlphabet.wordAlph w) := by
    intro st w hr
    cases w with
    | nil =>
      have hempty : DependenceAlphabet.wordAlph ([] : List α) = ∅ := by ext c; simp
      rw [hempty]
      exact P.D.isConnected_empty
    | cons c cs =>
      obtain ⟨u, hu, w₁, w₂, hsplit, hmr⟩ := hloop_rot st _ (by simp) hr
      have hall_lt : ∀ x ∈ w₁ ++ w₂, x < S := by
        intro x hx; rw [← hsplit, List.mem_map] at hx
        obtain ⟨b, _, rfl⟩ := hx; exact (eα b).isLt
      obtain ⟨w₁', hw₁'⟩ := lift_word eα w₁ (fun x hx => hall_lt x (by simp [hx]))
      obtain ⟨w₂', hw₂'⟩ := lift_word eα w₂ (fun x hx => hall_lt x (by simp [hx]))
      have hw_eq : c :: cs = w₁' ++ w₂' := by
        apply List.map_injective_iff.mpr
          (fun x y (h : (eα x).val = (eα y).val) => eα.injective (Fin.ext h))
        rw [hsplit, List.map_append, hw₁', hw₂']
      have hconn_rot := P.macroReach_loop_isConnected hP hLC eQ eα htr hu (w := w₂' ++ w₁')
        (by rw [List.map_append, hw₂', hw₁']; exact hmr)
      have halph_eq : DependenceAlphabet.wordAlph (c :: cs) =
          DependenceAlphabet.wordAlph (w₂' ++ w₁') := by
        rw [hw_eq]; ext x; simp [or_comm]
      rwa [halph_eq]
  let L : Language α := {w |
    ∃ st₁ ∈ [(eQ p).val * S + (eα a).val], ∃ st₂ ∈ [NQ * S],
      FinNFA.EpsReach (FinNFA.writeEpsNumStates NQ S edges)
        (FinNFA.writeEpsSymTrans NQ S edges (eQ q).val) (FinNFA.writeEpsTrans edges)
        st₁ (w.map fun x => (eα x).val) st₂}
  have hrec : P.D.AcceptsTrace eα
      (FinNFA.writeTraceNFA NQ S (P.D.depFn eα) trans (eQ p).val (eα a).val (eQ q).val)
      (P.D.traceImage L) :=
    P.D.acceptsTrace_loopConnectedEpsRecNFA eα
      (FinNFA.writeEpsNumStates NQ S edges) [(eQ p).val * S + (eα a).val]
      (FinNFA.writeEpsSymTrans NQ S edges (eQ q).val) (FinNFA.writeEpsTrans edges) [NQ * S] hloop
  -- Identify the trace image of `L(𝒜_{p,a,q})` with `{[w] | WritePath P p a w q}`.
  have hset_eq : P.D.traceImage L =
      {t | ∃ w : List α, P.WritePath p a w q ∧ P.D.toTrace w = t} := by
    ext t
    rw [P.D.mem_traceImage]
    simp only [L, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
    have hpa_lt : (eQ p).val * S + (eα a).val < NQ * S := by
      have := (eQ p).isLt; have := (eα a).isLt; nlinarith
    constructor
    · rintro ⟨w, hr, rfl⟩
      obtain ⟨c, hc, w₀, hw_eq, hmr⟩ := (hacc_iff _ hpa_lt _).mp hr
      have hw0_lt : ∀ x ∈ w₀, x < S := by
        intro x hx
        have : x ∈ w.map (fun y => (eα y).val) := by rw [hw_eq]; simp [hx]
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp this; exact (eα b).isLt
      obtain ⟨w₀', hw₀'⟩ := lift_word eα w₀ hw0_lt
      let d := eα.symm ⟨c, hc⟩
      have hd_eq : (eα d).val = c := by simp [d]
      have hw_w0d : w = w₀' ++ [d] := by
        apply List.map_injective_iff.mpr
          (fun x y (h : (eα x).val = (eα y).val) => eα.injective (Fin.ext h))
        rw [hw_eq, List.map_append, List.map_singleton, hw₀', hd_eq]
      rw [← hw₀', ← hd_eq] at hmr
      exact ⟨w, hw_w0d ▸ P.macroReach_to_writePath eQ eα htr p q a d w₀' hmr, rfl⟩
    · rintro ⟨w, hwp, rfl⟩
      obtain ⟨d, w₀, rfl, hmr⟩ := P.writePath_to_macroReach eQ eα htr hwp
      refine ⟨w₀ ++ [d], (hacc_iff _ hpa_lt _).mpr ?_, rfl⟩
      exact ⟨(eα d).val, (eα d).isLt, w₀.map (fun x => (eα x).val), by simp, hmr⟩
  rw [hset_eq] at hrec
  exact hrec

/-- **Lemma `lem:write1`** (`main.tex` lines 1347–1434): for a loop-connected tPDS with
`Δ ⊆ Q × twins(a) × Σ⁺ × Q` and states `p, q ∈ Q`, there exists a recognizable trace language
`ℋ_a ⊆ 𝕄` such that `{y | (x · [a], y) ∈ reach_{p,q}} = {x} · ℋ_a` for every `x ∈ 𝕄`. -/
theorem exists_recognizable_write_of_loopConnected [Finite Q] [Finite α]
    (hP : P.IsTPDS) (hLC : P.IsLoopConnected) {a : α}
    (htwin : ∀ t ∈ P.transitions, t.2.1 ∈ P.D.twins a ∧ t.2.2.1 ≠ []) (p q : Q) :
    ∃ H : Set P.D.TraceMonoid, P.D.IsRecognizable H ∧
      ∀ x : P.D.TraceMonoid,
        {y | (x * P.D.toTrace [a], y) ∈ P.reachRel p q} = P.D.traceConcat {x} H := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  let H : Set P.D.TraceMonoid := {t | ∃ w : List α, P.WritePath p a w q ∧ P.D.toTrace w = t}
  refine ⟨H, (P.acceptsTrace_writeTraceNFA hP hLC (Fintype.equivFin Q) (Fintype.equivFin α)
    (P.transMatches_encodeTrans _ _) p q a).isRecognizable, fun x => ?_⟩
  ext y
  rw [Set.mem_ofPred_eq, P.mem_reachRel, reach_iff_writePath hP htwin (by simp) x y,
    P.D.mem_traceConcat]
  simp only [H, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hwp, rfl⟩; exact ⟨x, rfl, P.D.toTrace w, ⟨w, hwp, rfl⟩, rfl⟩
  · rintro ⟨_, rfl, _, ⟨w, hwp, rfl⟩, rfl⟩; exact ⟨w, hwp, rfl⟩

end PushdownSystem

end Papers.arxiv_2507_15733
