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

public import Papers.arxiv_2507_15733.WriteAutomaton
import Mathlib.Tactic.Linarith

/-!
# Section 4: Effective fnf-Automaticity of Step and Reachability Relations

This module completes Section 4 of Dietrich Kuske, *The theory of reachability in trace-pushdown
systems* (`arXiv:2507.15733`, `main.tex`, lines 1287–1491),
constructing effective `FinNFA`s for `step_{p,q}` and `reach_{p,q}` of any loop-connected
trace-pushdown system and proving:

* **Proposition `prop:read`** (`main.tex` lines 1317–1329): effective fnf-automaticity of
  `reach_{p,q}` for erasing tPDS.
* **Lemma `lem:write1`** (`main.tex` lines 1347–1434): effective recognizability of `ℋ_a` for
  single-twin-class non-erasing loop-connected tPDS via Kuske's loop-connected `ε`-NFA `𝒜_{p,a,q}`.
* **Proposition `prop:write`** (`main.tex` lines 1437–1455): effective fnf-automaticity of
  `reach_{p,q}` for single-twin-class non-erasing loop-connected tPDS.
* **Theorem `T-reachability-fnf-automatic`** (`main.tex` lines 1291–1295, 1460–1491): effective
  fnf-automaticity of `step_{p,q}` and `reach_{p,q}` for every loop-connected tPDS.

## Main definitions

* `FinNFA.traceWordNFA`: effective `FinNFA` accepting `tracePreimage {[w]}`.
* `FinNFA.stepRelNFA`, `FinNFA.readReachRelNFA`, `FinNFA.writeTraceNFA`,
  `FinNFA.twinWriteReachRelNFA`, `FinNFA.reachRelTableNFA`, `FinNFA.reachRelNFA`:
  100% computable `FinNFA` constructors for `step_{p,q}` and `reach_{p,q}`.

## Main results

* `PushdownSystem.acceptsRel₂_stepRelNFA`, `PushdownSystem.stepRel_isFNFAutomatic`:
  effective fnf-automaticity of `step_{p,q}` (`main.tex` lines 1297–1305).
* `PushdownSystem.acceptsRel₂_readReachRelNFA`, `PushdownSystem.reachRel_isFNFAutomatic_of_erase`:
  **Proposition `prop:read`** (`main.tex` lines 1317–1329).
* `PushdownSystem.acceptsTrace_writeTraceNFA`,
  `PushdownSystem.exists_recognizable_write_of_loopConnected`: **Lemma `lem:write1`**
  (`main.tex` lines 1347–1434).
* `PushdownSystem.acceptsRel₂_twinWriteReachRelNFA`,
  `PushdownSystem.reachRel_isFNFAutomatic_of_twinWrite`: **Proposition `prop:write`**
  (`main.tex` lines 1437–1455).
* `PushdownSystem.acceptsRel₂_reachRelNFA`, `PushdownSystem.stepRel_and_reachRel_isFNFAutomatic`:
  **Theorem `T-reachability-fnf-automatic`** (`main.tex` lines 1291–1295, 1460–1491).
-/

public section

namespace Papers.arxiv_2507_15733

universe u v

/-! ### Effective `FinNFA` constructors for Section 4 -/

namespace FinNFA

/-- Effective `FinNFA` accepting the trace preimage of `{[w]}`. -/
def traceWordNFA (S : ℕ) (dep : ℕ → ℕ → Bool) : List ℕ → FinNFA
  | [] => FinNFA.nil
  | a :: ws => FinNFA.traceConcatNFA S dep (FinNFA.singleton a) (traceWordNFA S dep ws)

/-- Effective `FinNFA` accepting `relLang₂ (step_{p,q})` (`main.tex` line 1300). -/
def stepRelNFA (S M emptyIdx : ℕ) (dep : ℕ → ℕ → Bool) (efnfStep : ℕ → ℕ → Bool)
    (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) (p q : ℕ) : FinNFA :=
  FinNFA.bigUnion <| trans.filterMap fun t =>
    if t.1 == p && t.2.2.2 == q then
      some (FinNFA.fnfSRNFA S M emptyIdx dep efnfStep indepMask maskToIdx
        (FinNFA.idRelNFA M efnfStep) (FinNFA.singleton t.2.1) (traceWordNFA S dep t.2.2.1))
    else none

/-- Reverse-reading NFA `ℬ_{p,q}` for an erasing tPDS (`prop:read`). -/
def readNFA (NQ : ℕ) (trans : List (ℕ × ℕ × List ℕ × ℕ)) (p q : ℕ) : FinNFA :=
  ⟨NQ, [p],
    trans.filterMap fun t => if t.2.2.1.isEmpty then some (t.1, t.2.1, t.2.2.2) else none,
    [q]⟩

/-- Effective `FinNFA` accepting `relLang₂ (reach_{p,q})` for an erasing tPDS (`prop:read`). -/
def readReachRelNFA (NQ S M : ℕ) (dep : ℕ → ℕ → Bool) (efnfStep : ℕ → ℕ → Bool)
    (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) (p q : ℕ) : FinNFA :=
  FinNFA.fnfSRRightNFA S M dep efnfStep indepMask maskToIdx
    (FinNFA.idRelNFA M efnfStep) (readNFA NQ trans p q).reverse

/-- Check whether two letters `a, b < S` are twins under `dep`. -/
def isTwinBool (S : ℕ) (dep : ℕ → ℕ → Bool) (a b : ℕ) : Bool :=
  (List.range S).all fun c => dep a c == dep b c

/-- Dependence degree `|D(a)|` of a letter `a < S`. -/
def depCardBool (S : ℕ) (dep : ℕ → ℕ → Bool) (a : ℕ) : ℕ :=
  ((List.range S).filter (dep a)).length

/-- Effective `FinNFA` accepting `relLang₂ (reach_{p,q})` for a single-twin-class non-erasing
loop-connected tPDS (`prop:write`, `main.tex` line 1447). -/
def twinWriteReachRelNFA (NQ S M emptyIdx : ℕ) (dep : ℕ → ℕ → Bool)
    (efnfStep : ℕ → ℕ → Bool) (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) (b p q : ℕ) : FinNFA :=
  let idA := FinNFA.idRelNFA M efnfStep
  let pieces := (List.range S).filterMap fun a =>
    if isTwinBool S dep a b then
      some (FinNFA.fnfSRNFA S M emptyIdx dep efnfStep indepMask maskToIdx
        idA (FinNFA.singleton a) (writeTraceNFA NQ S dep trans p a q))
    else none
  let unionPieces := FinNFA.bigUnion pieces
  if p == q then unionPieces.union idA else unionPieces

/-- Insert `x` into a list sorted by decreasing `key`. -/
def insertDesc (key : ℕ → ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if key y ≤ key x then x :: y :: ys else y :: insertDesc key x ys

/-- Sort a list by decreasing `key`. -/
def sortDesc (key : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc key x (sortDesc key xs)

/-- Recursive `(p, q)` reachability table builder following the maximal-twin-class 3-factor
decomposition (`[KoeK26, Theorem 5.12]`, `main.tex` lines 1460–1491). -/
def reachRelTableRec (NQ S M emptyIdx : ℕ) (dep : ℕ → ℕ → Bool)
    (efnfStep : ℕ → ℕ → Bool) (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) : List ℕ → List (List FinNFA)
  | [] =>
    (List.range NQ).map fun p =>
      (List.range NQ).map fun q =>
        readReachRelNFA NQ S M dep efnfStep indepMask maskToIdx trans p q
  | b :: rest =>
    let transT := trans.filter fun t => isTwinBool S dep t.2.1 b && !t.2.2.1.isEmpty
    let transRest := trans.filter fun t => !(isTwinBool S dep t.2.1 b && !t.2.2.1.isEmpty)
    let prev := reachRelTableRec NQ S M emptyIdx dep efnfStep indepMask maskToIdx transRest rest
    (List.range NQ).map fun p =>
      (List.range NQ).map fun q =>
        FinNFA.bigUnion <|
          (List.range NQ).flatMap fun r =>
            (List.range NQ).map fun s =>
              FinNFA.compRelNFA M emptyIdx (FinNFA.getNFAMat prev p r)
                (FinNFA.compRelNFA M emptyIdx
                  (twinWriteReachRelNFA NQ S M emptyIdx dep efnfStep indepMask maskToIdx
                    transT b r s)
                  (FinNFA.getNFAMat prev s q))

/-- Effective `(p, q)` table of `FinNFA`s for all reachability relations `reach_{p,q}` of a
loop-connected tPDS. -/
def reachRelTableNFA (NQ S M emptyIdx : ℕ) (dep : ℕ → ℕ → Bool)
    (efnfStep : ℕ → ℕ → Bool) (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) : List (List FinNFA) :=
  reachRelTableRec NQ S M emptyIdx dep efnfStep indepMask maskToIdx trans
    (sortDesc (depCardBool S dep) (List.range S))

/-- Effective `FinNFA` accepting `relLang₂ (reach_{p,q})` of a loop-connected tPDS
(`T-reachability-fnf-automatic`). -/
def reachRelNFA (NQ S M emptyIdx : ℕ) (dep : ℕ → ℕ → Bool)
    (efnfStep : ℕ → ℕ → Bool) (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ)
    (trans : List (ℕ × ℕ × List ℕ × ℕ)) (p q : ℕ) : FinNFA :=
  FinNFA.getNFAMat
    (reachRelTableNFA NQ S M emptyIdx dep efnfStep indepMask maskToIdx trans) p q

/-! ### Primitive Recursiveness of Section 4 `FinNFA` Constructors -/

theorem primrec_traceWordNFA {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {w : α → List ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hw : Primrec w) :
    Primrec fun a => traceWordNFA (S a) (dep a) (w a) := by
  have hdep' : Primrec fun p : (α × ℕ × FinNFA) × ℕ × ℕ => dep p.1.1 p.2.1 p.2.2 :=
    hdep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hfr := Primrec.list_foldr hw (Primrec.const FinNFA.nil)
    (primrec_traceConcatNFA (dep := fun p : α × ℕ × FinNFA => dep p.1)
      (hS.comp Primrec.fst) hdep'
      (primrec_singleton.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine hfr.of_eq fun a => ?_
  induction w a with
  | nil => rfl
  | cons x xs ih => dsimp only [List.foldr_cons]; rw [ih]; rfl

theorem primrec_stepRelNFA {α : Type*} [Primcodable α]
    {S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ}
    {trans : α → List (ℕ × ℕ × List ℕ × ℕ)} {p q : α → ℕ}
    (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (hefnf : Primrec fun z : α × ℕ × ℕ => efnfStep z.1 z.2.1 z.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (ht : Primrec trans) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => stepRelNFA (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (trans a) (p a) (q a) := by
  refine primrec_bigUnion.comp (Primrec.listFilterMap ht ?_)
  unfold Primrec₂
  have ha : Primrec fun z : α × ℕ × ℕ × List ℕ × ℕ => z.1 := Primrec.fst
  have ht1 : Primrec fun z : α × ℕ × ℕ × List ℕ × ℕ => z.2.1 := Primrec.fst.comp Primrec.snd
  have ht21 : Primrec fun z : α × ℕ × ℕ × List ℕ × ℕ => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht221 : Primrec fun z : α × ℕ × ℕ × List ℕ × ℕ => z.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ht222 : Primrec fun z : α × ℕ × ℕ × List ℕ × ℕ => z.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdepZ : Primrec fun z : (α × ℕ × ℕ × List ℕ × ℕ) × ℕ × ℕ => dep z.1.1 z.2.1 z.2.2 :=
    hdep.comp ((ha.comp Primrec.fst).pair Primrec.snd)
  have hefnfZ : Primrec fun z : (α × ℕ × ℕ × List ℕ × ℕ) × ℕ × ℕ => efnfStep z.1.1 z.2.1 z.2.2 :=
    hefnf.comp ((ha.comp Primrec.fst).pair Primrec.snd)
  exact primrec_ite_bool
    (Primrec.and.comp (Primrec.beq.comp ht1 (hp.comp ha)) (Primrec.beq.comp ht222 (hq.comp ha)))
    (Primrec.option_some.comp
      (primrec_fnfSRNFA
        (dep := fun z : α × ℕ × ℕ × List ℕ × ℕ => dep z.1)
        (efnfStep := fun z : α × ℕ × ℕ × List ℕ × ℕ => efnfStep z.1)
        (indepMask := fun z : α × ℕ × ℕ × List ℕ × ℕ => indepMask z.1)
        (maskToIdx := fun z : α × ℕ × ℕ × List ℕ × ℕ => maskToIdx z.1)
        (hS.comp ha) (hM.comp ha) (he.comp ha) hdepZ hefnfZ
        (hind.comp (ha.comp Primrec.fst) Primrec.snd).to₂
        (hidx.comp (ha.comp Primrec.fst) Primrec.snd).to₂
        (primrec_idRelNFA (efnfStep := fun z : α × ℕ × ℕ × List ℕ × ℕ => efnfStep z.1)
          (hM.comp ha) hefnfZ)
        (primrec_singleton.comp ht21)
        (primrec_traceWordNFA (dep := fun z : α × ℕ × ℕ × List ℕ × ℕ => dep z.1)
          (hS.comp ha) hdepZ ht221)))
    (Primrec.const none)

theorem primrec_readNFA {α : Type*} [Primcodable α]
    {NQ : α → ℕ} {trans : α → List (ℕ × ℕ × List ℕ × ℕ)} {p q : α → ℕ}
    (hNQ : Primrec NQ) (ht : Primrec trans) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => readNFA (NQ a) (trans a) (p a) (q a) :=
  primrec_mk hNQ (Primrec.list_cons.comp hp (Primrec.const []))
    (Primrec.listFilterMap ht
      (primrec_ite_bool
        (primrec_list_isEmpty.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
          Primrec.snd))))
        (Primrec.option_some.comp
          ((Primrec.fst.comp Primrec.snd).pair
            ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
        (Primrec.const none)).to₂)
    (Primrec.list_cons.comp hq (Primrec.const []))

theorem primrec_readReachRelNFA {α : Type*} [Primcodable α]
    {NQ S M : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ}
    {trans : α → List (ℕ × ℕ × List ℕ × ℕ)} {p q : α → ℕ}
    (hNQ : Primrec NQ) (hS : Primrec S) (hM : Primrec M)
    (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (hefnf : Primrec fun z : α × ℕ × ℕ => efnfStep z.1 z.2.1 z.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (ht : Primrec trans) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => readReachRelNFA (NQ a) (S a) (M a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (trans a) (p a) (q a) :=
  primrec_fnfSRRightNFA hS hM hdep hefnf hind hidx
    (primrec_idRelNFA hM hefnf) (primrec_reverse.comp (primrec_readNFA hNQ ht hp hq))

theorem primrec_isTwinBool {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {a b : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => isTwinBool (S x) (dep x) (a x) (b x) :=
  Primrec.list_all (Primrec.list_range.comp hS)
    (Primrec.beq.comp
      (hdep.comp (Primrec.fst.pair ((ha.comp Primrec.fst).pair Primrec.snd)))
      (hdep.comp (Primrec.fst.pair ((hb.comp Primrec.fst).pair Primrec.snd)))).to₂

theorem primrec_depCardBool {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {a : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (ha : Primrec a) :
    Primrec fun x => depCardBool (S x) (dep x) (a x) :=
  Primrec.list_length.comp
    (primrec_list_filter (Primrec.list_range.comp hS)
      (hdep.comp (Primrec.fst.pair ((ha.comp Primrec.fst).pair Primrec.snd))).to₂)

theorem primrec_twinWriteReachRelNFA {α : Type*} [Primcodable α]
    {NQ S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ}
    {trans : α → List (ℕ × ℕ × List ℕ × ℕ)} {b p q : α → ℕ}
    (hNQ : Primrec NQ) (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (hefnf : Primrec fun z : α × ℕ × ℕ => efnfStep z.1 z.2.1 z.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (ht : Primrec trans) (hb : Primrec b) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun x => twinWriteReachRelNFA (NQ x) (S x) (M x) (emptyIdx x) (dep x) (efnfStep x)
      (indepMask x) (maskToIdx x) (trans x) (b x) (p x) (q x) := by
  have hid := primrec_idRelNFA hM hefnf
  have hpieces : Primrec fun x =>
      (List.range (S x)).filterMap fun a =>
        if isTwinBool (S x) (dep x) a (b x) = true then
          some (FinNFA.fnfSRNFA (S x) (M x) (emptyIdx x) (dep x) (efnfStep x)
            (indepMask x) (maskToIdx x) (FinNFA.idRelNFA (M x) (efnfStep x))
            (FinNFA.singleton a) (writeTraceNFA (NQ x) (S x) (dep x) (trans x) (p x) a (q x)))
        else none := by
    refine Primrec.listFilterMap (Primrec.list_range.comp hS) ?_
    unfold Primrec₂
    have hdepZ : Primrec fun z : (α × ℕ) × ℕ × ℕ => dep z.1.1 z.2.1 z.2.2 :=
      hdep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    have hefnfZ : Primrec fun z : (α × ℕ) × ℕ × ℕ => efnfStep z.1.1 z.2.1 z.2.2 :=
      hefnf.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    exact primrec_ite_bool
      (primrec_isTwinBool (dep := fun z : α × ℕ => dep z.1)
        (hS.comp Primrec.fst) hdepZ Primrec.snd (hb.comp Primrec.fst))
      (Primrec.option_some.comp
        (primrec_fnfSRNFA
          (dep := fun z : α × ℕ => dep z.1) (efnfStep := fun z : α × ℕ => efnfStep z.1)
          (indepMask := fun z : α × ℕ => indepMask z.1)
          (maskToIdx := fun z : α × ℕ => maskToIdx z.1)
          (hS.comp Primrec.fst) (hM.comp Primrec.fst) (he.comp Primrec.fst) hdepZ hefnfZ
          (hind.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
          (hidx.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
          (hid.comp Primrec.fst) (primrec_singleton.comp Primrec.snd)
          (primrec_writeTraceNFA (dep := fun z : α × ℕ => dep z.1)
            (hNQ.comp Primrec.fst) (hS.comp Primrec.fst) hdepZ (ht.comp Primrec.fst)
            (hp.comp Primrec.fst) Primrec.snd (hq.comp Primrec.fst))))
      (Primrec.const none)
  have hunion := primrec_bigUnion.comp hpieces
  exact primrec_ite_bool (Primrec.beq.comp hp hq) (primrec₂_union.comp hunion hid) hunion

theorem primrec_insertDesc {α : Type*} [Primcodable α]
    {key : α → ℕ → ℕ} {x : α → ℕ} {l : α → List ℕ}
    (hkey : Primrec₂ key) (hx : Primrec x) (hl : Primrec l) :
    Primrec fun a => insertDesc (key a) (x a) (l a) := by
  have heq : ∀ (k : ℕ → ℕ) (v : ℕ) (ys : List ℕ),
      let idx := ys.foldr (fun y acc => if k y ≤ k v then 0 else acc + 1) 0
      ys.take idx ++ v :: ys.drop idx = insertDesc k v ys := by
    intro k v ys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      dsimp only [List.foldr_cons, insertDesc]
      by_cases h : k y ≤ k v
      · simp [h]
      · simp only [h, ↓reduceIte, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        congr 1
  have hidx : Primrec fun a =>
      (l a).foldr (fun y acc => if key a y ≤ key a (x a) then 0 else acc + 1) 0 :=
    Primrec.list_foldr hl (Primrec.const 0)
      (Primrec.ite
        (Primrec.nat_le.comp
          (hkey.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
          (hkey.comp Primrec.fst (hx.comp Primrec.fst)))
        (Primrec.const 0)
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_append.comp (Primrec.list_take.comp hidx hl)
    (Primrec.list_cons.comp hx (Primrec.list_drop.comp hidx hl))).of_eq fun a => heq _ _ _

theorem primrec_sortDesc {α : Type*} [Primcodable α]
    {key : α → ℕ → ℕ} {l : α → List ℕ}
    (hkey : Primrec₂ key) (hl : Primrec l) :
    Primrec fun a => sortDesc (key a) (l a) := by
  have hfr := Primrec.list_foldr hl (Primrec.const [])
    (primrec_insertDesc (key := fun p : α × ℕ × List ℕ => key p.1)
      (hkey.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine hfr.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y ys ih => dsimp only [List.foldr_cons]; rw [ih]; rfl

theorem primrec_reachRelTableRec {α : Type*} [Primcodable α]
    {NQ S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ}
    {trans : α → List (ℕ × ℕ × List ℕ × ℕ)} {rem : α → List ℕ}
    (hNQ : Primrec NQ) (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (hefnf : Primrec fun z : α × ℕ × ℕ => efnfStep z.1 z.2.1 z.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (ht : Primrec trans) (hrem : Primrec rem) :
    Primrec fun a => reachRelTableRec (NQ a) (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (trans a) (rem a) := by
  let transAfter : α → ℕ → List (ℕ × ℕ × List ℕ × ℕ) := fun a k =>
    (trans a).filter fun t =>
      ((rem a).take k).all fun b => !(isTwinBool (S a) (dep a) t.2.1 b && !t.2.2.1.isEmpty)
  have htransAfter : Primrec₂ transAfter := by
    unfold Primrec₂
    refine primrec_list_filter (ht.comp Primrec.fst) ?_
    unfold Primrec₂
    refine Primrec.list_all
      (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst)
        (hrem.comp (Primrec.fst.comp Primrec.fst))) ?_
    unfold Primrec₂
    have ha : Primrec fun z : ((α × ℕ) × ℕ × ℕ × List ℕ × ℕ) × ℕ => z.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hdepZ : Primrec fun p : (((α × ℕ) × ℕ × ℕ × List ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        dep p.1.1.1.1 p.2.1 p.2.2 :=
      hdep.comp ((ha.comp Primrec.fst).pair Primrec.snd)
    exact Primrec.not.comp (Primrec.and.comp
      (primrec_isTwinBool (dep := fun z : ((α × ℕ) × ℕ × ℕ × List ℕ × ℕ) × ℕ => dep z.1.1.1)
        (hS.comp ha) hdepZ
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
      (Primrec.not.comp (primrec_list_isEmpty.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.snd.comp Primrec.fst)))))))
  let base : α → List (List FinNFA) := fun a =>
    (List.range (NQ a)).map fun p =>
      (List.range (NQ a)).map fun q =>
        readReachRelNFA (NQ a) (S a) (M a) (dep a) (efnfStep a) (indepMask a) (maskToIdx a)
          (transAfter a (rem a).length) p q
  have hbase : Primrec base := by
    refine Primrec.list_map (Primrec.list_range.comp hNQ) ?_
    unfold Primrec₂
    refine Primrec.list_map (Primrec.list_range.comp (hNQ.comp Primrec.fst)) ?_
    unfold Primrec₂
    have ha : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := Primrec.fst.comp Primrec.fst
    have hdepZ : Primrec fun p : ((α × ℕ) × ℕ) × ℕ × ℕ => dep p.1.1.1 p.2.1 p.2.2 :=
      hdep.comp ((ha.comp Primrec.fst).pair Primrec.snd)
    have hefnfZ : Primrec fun p : ((α × ℕ) × ℕ) × ℕ × ℕ => efnfStep p.1.1.1 p.2.1 p.2.2 :=
      hefnf.comp ((ha.comp Primrec.fst).pair Primrec.snd)
    exact primrec_readReachRelNFA
      (dep := fun z : (α × ℕ) × ℕ => dep z.1.1) (efnfStep := fun z : (α × ℕ) × ℕ => efnfStep z.1.1)
      (indepMask := fun z : (α × ℕ) × ℕ => indepMask z.1.1)
      (maskToIdx := fun z : (α × ℕ) × ℕ => maskToIdx z.1.1)
      (hNQ.comp ha) (hS.comp ha) (hM.comp ha) hdepZ hefnfZ
      (hind.comp (ha.comp Primrec.fst) Primrec.snd).to₂
      (hidx.comp (ha.comp Primrec.fst) Primrec.snd).to₂
      (htransAfter.comp ha (Primrec.list_length.comp (hrem.comp ha)))
      (Primrec.snd.comp Primrec.fst) Primrec.snd
  let step : α → ℕ × List (List FinNFA) → List (List FinNFA) := fun a st =>
    let idx := (rem a).length - (st.1 + 1)
    let b := (rem a).getD idx 0
    let transT := (transAfter a idx).filter fun t =>
      isTwinBool (S a) (dep a) t.2.1 b && !t.2.2.1.isEmpty
    (List.range (NQ a)).map fun p =>
      (List.range (NQ a)).map fun q =>
        FinNFA.bigUnion <|
          (List.range (NQ a)).flatMap fun r =>
            (List.range (NQ a)).map fun s =>
              FinNFA.compRelNFA (M a) (emptyIdx a) (FinNFA.getNFAMat st.2 p r)
                (FinNFA.compRelNFA (M a) (emptyIdx a)
                  (twinWriteReachRelNFA (NQ a) (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
                    (indepMask a) (maskToIdx a) transT b r s)
                  (FinNFA.getNFAMat st.2 s q))
  have hstep : Primrec₂ step := by
    unfold Primrec₂
    have ha0 : Primrec fun u : α × ℕ × List (List FinNFA) => u.1 := Primrec.fst
    have hidx0 : Primrec fun u : α × ℕ × List (List FinNFA) => (rem u.1).length - (u.2.1 + 1) :=
      Primrec.nat_sub.comp (Primrec.list_length.comp (hrem.comp ha0))
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
    have hb0 : Primrec fun u : α × ℕ × List (List FinNFA) =>
        (rem u.1).getD ((rem u.1).length - (u.2.1 + 1)) 0 :=
      primrec_list_getD (hrem.comp ha0) hidx0 (Primrec.const 0)
    have htransT0 : Primrec fun u : α × ℕ × List (List FinNFA) =>
        (transAfter u.1 ((rem u.1).length - (u.2.1 + 1))).filter fun t =>
          isTwinBool (S u.1) (dep u.1) t.2.1
            ((rem u.1).getD ((rem u.1).length - (u.2.1 + 1)) 0) && !t.2.2.1.isEmpty := by
      refine primrec_list_filter (htransAfter.comp ha0 hidx0) ?_
      unfold Primrec₂
      have ha1 : Primrec fun v : (α × ℕ × List (List FinNFA)) × ℕ × ℕ × List ℕ × ℕ => v.1.1 :=
        Primrec.fst.comp Primrec.fst
      have hdep1 : Primrec fun p : ((α × ℕ × List (List FinNFA)) × ℕ × ℕ × List ℕ × ℕ) × ℕ × ℕ =>
          dep p.1.1.1 p.2.1 p.2.2 :=
        hdep.comp ((ha1.comp Primrec.fst).pair Primrec.snd)
      exact Primrec.and.comp
        (primrec_isTwinBool (dep := fun v : (α × ℕ × List (List FinNFA)) × ℕ × ℕ × List ℕ × ℕ =>
            dep v.1.1)
          (hS.comp ha1) hdep1 (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (hb0.comp Primrec.fst))
        (Primrec.not.comp (primrec_list_isEmpty.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    let inner : (α × ℕ × List (List FinNFA)) × ((ℕ × ℕ) × (ℕ × ℕ)) → FinNFA := fun z =>
      let u := z.1
      let p := z.2.1.1
      let q := z.2.1.2
      let r := z.2.2.1
      let s := z.2.2.2
      let idx := (rem u.1).length - (u.2.1 + 1)
      let b := (rem u.1).getD idx 0
      let transT := (transAfter u.1 idx).filter fun t =>
        isTwinBool (S u.1) (dep u.1) t.2.1 b && !t.2.2.1.isEmpty
      FinNFA.compRelNFA (M u.1) (emptyIdx u.1) (FinNFA.getNFAMat u.2.2 p r)
        (FinNFA.compRelNFA (M u.1) (emptyIdx u.1)
          (twinWriteReachRelNFA (NQ u.1) (S u.1) (M u.1) (emptyIdx u.1) (dep u.1) (efnfStep u.1)
            (indepMask u.1) (maskToIdx u.1) transT b r s)
          (FinNFA.getNFAMat u.2.2 s q))
    have hinner : Primrec inner := by
      let Z := (α × ℕ × List (List FinNFA)) × ((ℕ × ℕ) × (ℕ × ℕ))
      have hu : Primrec fun z : Z => z.1 := Primrec.fst
      have ha : Primrec fun z : Z => z.1.1 := Primrec.fst.comp hu
      have hprev : Primrec fun z : Z => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp hu)
      have hp : Primrec fun z : Z => z.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
      have hq : Primrec fun z : Z => z.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
      have hr : Primrec fun z : Z => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have hs : Primrec fun z : Z => z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      have hdepZ : Primrec fun p : Z × ℕ × ℕ => dep p.1.1.1 p.2.1 p.2.2 :=
        hdep.comp ((ha.comp Primrec.fst).pair Primrec.snd)
      have hefnfZ : Primrec fun p : Z × ℕ × ℕ => efnfStep p.1.1.1 p.2.1 p.2.2 :=
        hefnf.comp ((ha.comp Primrec.fst).pair Primrec.snd)
      exact primrec_compRelNFA (hM.comp ha) (he.comp ha) (primrec_getNFAMat hprev hp hr)
        (primrec_compRelNFA (hM.comp ha) (he.comp ha)
          (primrec_twinWriteReachRelNFA (dep := fun z : Z => dep z.1.1)
            (efnfStep := fun z : Z => efnfStep z.1.1)
            (indepMask := fun z : Z => indepMask z.1.1)
            (maskToIdx := fun z : Z => maskToIdx z.1.1)
            (hNQ.comp ha) (hS.comp ha) (hM.comp ha) (he.comp ha) hdepZ hefnfZ
            (hind.comp (ha.comp Primrec.fst) Primrec.snd).to₂
            (hidx.comp (ha.comp Primrec.fst) Primrec.snd).to₂
            (htransT0.comp hu) (hb0.comp hu) hr hs)
          (primrec_getNFAMat hprev hs hq))
    have hpairs : Primrec fun u : α × ℕ × List (List FinNFA) =>
        (List.range (NQ u.1)).flatMap fun r => (List.range (NQ u.1)).map fun s => (r, s) :=
      Primrec.list_flatMap (Primrec.list_range.comp (hNQ.comp ha0))
        (Primrec.list_map (Primrec.list_range.comp (hNQ.comp (ha0.comp Primrec.fst)))
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
    refine Primrec.list_map (Primrec.list_range.comp (hNQ.comp ha0)) ?_
    unfold Primrec₂
    refine Primrec.list_map (Primrec.list_range.comp (hNQ.comp (ha0.comp Primrec.fst))) ?_
    unfold Primrec₂
    refine (primrec_bigUnion.comp (Primrec.list_map (hpairs.comp (Primrec.fst.comp Primrec.fst))
      (hinner.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂)).of_eq fun z => ?_
    dsimp only; congr 1
    simp [List.map_flatMap, List.map_map, inner, Function.comp_def]
  refine (Primrec.nat_rec' (Primrec.list_length.comp hrem) hbase hstep).of_eq fun a => ?_
  have htrans_step : ∀ k (hk : k < (rem a).length),
      transAfter a (k + 1) = (transAfter a k).filter fun t =>
        !(isTwinBool (S a) (dep a) t.2.1 ((rem a).getD k 0) && !t.2.2.1.isEmpty) := by
    intro k hk
    have htake : (rem a).take (k + 1) = (rem a).take k ++ [(rem a).getD k 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk]
      simp
    simp only [transAfter, htake, List.filter_filter]
    congr 1; funext t
    simp [List.all_append, Bool.and_comm]
  have hrec : ∀ i ≤ (rem a).length,
      Nat.rec (base a) (fun n IH => step a (n, IH)) i =
        reachRelTableRec (NQ a) (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
          (indepMask a) (maskToIdx a) (transAfter a ((rem a).length - i))
          ((rem a).drop ((rem a).length - i)) := by
    intro i hi
    induction i with
    | zero =>
      simp [base, reachRelTableRec]
    | succ i ih =>
      have hk : (rem a).length - (i + 1) < (rem a).length := by omega
      have hsucc : (rem a).length - (i + 1) + 1 = (rem a).length - i := by omega
      have hdrop : (rem a).drop ((rem a).length - (i + 1)) =
          (rem a).getD ((rem a).length - (i + 1)) 0 :: (rem a).drop ((rem a).length - i) := by
        rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          Option.getD_some, hsucc]
      rw [hdrop]
      dsimp only [reachRelTableRec, step]
      rw [ih (Nat.le_of_succ_le hi), ← hsucc, htrans_step _ hk]
  have hfull := hrec (rem a).length (le_refl _)
  simpa [transAfter] using hfull

theorem primrec_reachRelTableNFA {α : Type*} [Primcodable α]
    {NQ S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ}
    {trans : α → List (ℕ × ℕ × List ℕ × ℕ)}
    (hNQ : Primrec NQ) (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (hefnf : Primrec fun z : α × ℕ × ℕ => efnfStep z.1 z.2.1 z.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (ht : Primrec trans) :
    Primrec fun a => reachRelTableNFA (NQ a) (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (trans a) :=
  primrec_reachRelTableRec hNQ hS hM he hdep hefnf hind hidx ht
    (primrec_sortDesc (key := fun a x => depCardBool (S a) (dep a) x)
      (primrec_depCardBool (dep := fun p : α × ℕ => dep p.1)
        (hS.comp Primrec.fst) (hdep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
        Primrec.snd).to₂
      (Primrec.list_range.comp hS))

theorem primrec_reachRelNFA {α : Type*} [Primcodable α]
    {NQ S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ}
    {trans : α → List (ℕ × ℕ × List ℕ × ℕ)} {p q : α → ℕ}
    (hNQ : Primrec NQ) (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun z : α × ℕ × ℕ => dep z.1 z.2.1 z.2.2)
    (hefnf : Primrec fun z : α × ℕ × ℕ => efnfStep z.1 z.2.1 z.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (ht : Primrec trans) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => reachRelNFA (NQ a) (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (trans a) (p a) (q a) :=
  primrec_getNFAMat (primrec_reachRelTableNFA hNQ hS hM he hdep hefnf hind hidx ht) hp hq

end FinNFA

/-! ### Correctness proofs for Section 4 -/

namespace PushdownSystem

variable {Q : Type u} {α : Type v} (P : PushdownSystem Q α)

private theorem acceptsTrace_nil {D : DependenceAlphabet α} {S : ℕ} (eα : α ≃ Fin S) :
    D.AcceptsTrace eα FinNFA.nil {1} := by
  rw [D.acceptsTrace_iff]
  intro w
  rw [FinNFA.accepts_nil, Language.mem_one, List.map_eq_nil_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hlen := congrArg D.traceLength h
    simp only [D.traceLength_toTrace, D.traceLength_one] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  · rintro rfl; rfl

private theorem acceptsTrace_singleton {D : DependenceAlphabet α} {S : ℕ} (eα : α ≃ Fin S)
    (a : α) : D.AcceptsTrace eα (FinNFA.singleton (eα a).val) {D.toTrace [a]} := by
  rw [D.acceptsTrace_iff]
  intro w
  rw [FinNFA.accepts_singleton, Set.mem_singleton_iff]
  change D.toTrace w = D.toTrace [a] ↔ w.map (fun x => (eα x).val) = [(eα a).val]
  constructor
  · intro h
    have hlen := congrArg D.traceLength h
    simp only [D.traceLength_toTrace, List.length_singleton] at hlen
    cases w with
    | nil => simp at hlen
    | cons b bs =>
      cases bs with
      | nil =>
        have hb : b ∈ D.traceAlph (D.toTrace [a]) := by
          rw [← h, D.mem_traceAlph_toTrace]; simp
        rw [D.mem_traceAlph_toTrace, List.mem_singleton] at hb
        subst hb; rfl
      | cons _ _ => simp at hlen
  · intro h
    cases w with
    | nil => simp at h
    | cons b bs =>
      cases bs with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        have hba : b = a := eα.injective (Fin.ext h)
        subst hba; rfl
      | cons _ _ => simp at h

/-- Correctness of `FinNFA.traceWordNFA`: it accepts `tracePreimage {[w]}`. -/
theorem acceptsTrace_traceWordNFA {D : DependenceAlphabet α} [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) (w : List α) :
    D.AcceptsTrace eα (FinNFA.traceWordNFA S (D.depFn eα) (w.map fun x => (eα x).val))
      {D.toTrace w} := by
  induction w with
  | nil => exact acceptsTrace_nil eα
  | cons a ws ih =>
    simp only [List.map_cons, FinNFA.traceWordNFA]
    have hc := D.acceptsTrace_traceConcatNFA eα (acceptsTrace_singleton eα a) ih
    have heq : D.traceConcat {D.toTrace [a]} {D.toTrace ws} = {D.toTrace (a :: ws)} := by
      ext t
      rw [D.mem_traceConcat]
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl, y, rfl, rfl⟩; exact (D.toTrace_append [a] ws).symm
      · rintro rfl; exact ⟨D.toTrace [a], rfl, D.toTrace ws, rfl, D.toTrace_append [a] ws⟩
    rwa [heq] at hc

private theorem lift_word {S : ℕ} (eα : α ≃ Fin S) (w : List ℕ) (hw : ∀ x ∈ w, x < S) :
    ∃ w' : List α, w'.map (fun x => (eα x).val) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨xs', hxs'⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
    exact ⟨eα.symm ⟨x, hw x List.mem_cons_self⟩ :: xs', by simp [hxs']⟩

private theorem isTwinBool_iff [DecidableRel P.D.rel]
    {S : ℕ} (eα : α ≃ Fin S) (a b : α) :
    FinNFA.isTwinBool S (P.D.depFn eα) (eα a).val (eα b).val = true ↔ a ∈ P.D.twins b := by
  rw [FinNFA.isTwinBool, List.all_eq_true, P.mem_twins_iff_forall_rel]
  constructor
  · intro h c
    have hc := h (eα c).val (List.mem_range.mpr (eα c).isLt)
    rw [P.D.depFn_apply, P.D.depFn_apply, beq_iff_eq] at hc
    simpa [decide_eq_decide] using hc
  · intro h x hx
    have hxlt : x < S := List.mem_range.mp hx
    let c := eα.symm ⟨x, hxlt⟩
    have hcx : (eα c).val = x := by simp [c]
    rw [← hcx, P.D.depFn_apply, P.D.depFn_apply, beq_iff_eq, decide_eq_decide]
    exact h c

/-! ### Effective fnf-automaticity of `step_{p,q}` (`main.tex` lines 1297–1305) -/

/-- Effective `FinNFA` correctness for `step_{p,q}` (`main.tex` lines 1297–1305). -/
theorem acceptsRel₂_stepRelNFA [Finite α] [DecidableEq α] [DecidableRel P.D.rel]
    {NQ S M : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S) (e : P.D.IndepSet ≃ Fin M)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    (p q : Q) :
    P.D.AcceptsRel₂ e
      (FinNFA.stepRelNFA S M (e (DependenceAlphabet.IndepSet.empty P.D)).val (P.D.depFn eα)
        (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
        trans (eQ p).val (eQ q).val)
      (P.stepRel p q) := by
  classical
  rw [P.D.acceptsRel₂_iff]
  intro W
  rw [FinNFA.stepRelNFA, FinNFA.mem_accepts_bigUnion, P.D.mem_relLang₂, P.mem_stepRel, P.step_iff]
  have hid := P.D.acceptsRel₂_idRelNFA e
  have htr' := P.transMatches_iff.mp htr
  constructor
  · rintro ⟨h1, h2, a, w, htrP, x, hs, ht⟩
    have hmem_t : ((eQ p).val, (eα a).val, w.map (fun c => (eα c).val), (eQ q).val) ∈ trans :=
      (htr'.2 p a w q).mp htrP
    let A := FinNFA.fnfSRNFA S M (e (DependenceAlphabet.IndepSet.empty P.D)).val (P.D.depFn eα)
      (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
      (FinNFA.idRelNFA M (P.D.efnfStepFn e)) (FinNFA.singleton (eα a).val)
      (FinNFA.traceWordNFA S (P.D.depFn eα) (w.map fun c => (eα c).val))
    have hA_mem : A ∈ trans.filterMap fun t =>
        if t.1 == (eQ p).val && t.2.2.2 == (eQ q).val then
          some (FinNFA.fnfSRNFA S M (e (DependenceAlphabet.IndepSet.empty P.D)).val (P.D.depFn eα)
            (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
            (FinNFA.idRelNFA M (P.D.efnfStepFn e)) (FinNFA.singleton t.2.1)
            (FinNFA.traceWordNFA S (P.D.depFn eα) t.2.2.1))
        else none := by
      rw [List.mem_filterMap]
      exact ⟨((eQ p).val, (eα a).val, w.map (fun c => (eα c).val), (eQ q).val), hmem_t, by simp [A]⟩
    have hA_acc := P.D.acceptsRel₂_fnfSRNFA eα e hid (acceptsTrace_singleton eα a)
      (acceptsTrace_traceWordNFA eα w)
    refine ⟨A, hA_mem, (P.D.acceptsRel₂_iff.mp hA_acc W).mp ?_⟩
    rw [P.D.mem_relLang₂, P.D.mem_relConcat]
    exact ⟨h1, h2, x, x, P.D.toTrace [a], P.D.toTrace w, rfl, rfl, rfl, hs, ht⟩
  · rintro ⟨A, hAmem, hWA⟩
    rw [List.mem_filterMap] at hAmem
    obtain ⟨⟨tp, ta, tw, tq⟩, ht_mem, hcond⟩ := hAmem
    by_cases hc : (tp == (eQ p).val && tq == (eQ q).val) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hcond
      subst hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      obtain ⟨_, hta, htw, _⟩ := htr'.1 _ ht_mem
      obtain ⟨w, rfl⟩ := lift_word eα tw htw
      let a := eα.symm ⟨ta, hta⟩
      have hta_eq : (eα a).val = ta := by simp [a]
      rw [← hta_eq] at ht_mem hWA
      have htrP : (p, a, w, q) ∈ P.transitions := (htr'.2 p a w q).mpr ht_mem
      have hA_acc := P.D.acceptsRel₂_fnfSRNFA eα e hid (acceptsTrace_singleton eα a)
        (acceptsTrace_traceWordNFA eα w)
      have hWrel := (P.D.acceptsRel₂_iff.mp hA_acc W).mpr hWA
      rw [P.D.mem_relLang₂, P.D.mem_relConcat] at hWrel
      obtain ⟨h1, h2, x₁, x₂, y, z, hxy, hy, hz, hs, ht⟩ := hWrel
      rw [Set.mem_ofPred_eq] at hxy
      dsimp only at hxy
      rw [Set.mem_singleton_iff] at hy hz
      subst hxy; subst hy; subst hz
      exact ⟨h1, h2, a, w, htrP, x₁, hs, ht⟩
    · simp [hc] at hcond

/-- `step_{p,q}` is fnf-automatic for every pushdown system (`main.tex` lines 1297–1305). -/
theorem stepRel_isFNFAutomatic [Finite Q] [Finite α] (p q : Q) :
    P.D.IsFNFAutomatic (P.D.binaryRel (P.stepRel p q)) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  exact (P.acceptsRel₂_stepRelNFA (Fintype.equivFin Q) (Fintype.equivFin α)
    (Fintype.equivFin P.D.IndepSet) (P.transMatches_encodeTrans _ _) p q).isFNFAutomatic

/-! ### Proposition `prop:read`: Erasing tPDS (`main.tex` lines 1317–1329) -/

private theorem readNFA_accepts_iff {NQ S : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    (p q : Q) (w : List α) :
    (w.map fun x => (eα x).val) ∈ (FinNFA.readNFA NQ trans (eQ p).val (eQ q).val).accepts ↔
      P.ReadPath p w q := by
  let B := FinNFA.readNFA NQ trans (eQ p).val (eQ q).val
  have htr' := P.transMatches_iff.mp htr
  have hstep_iff : ∀ (r s : Q) (a : α),
      B.Step (eQ r).val (eα a).val (eQ s).val ↔ (r, a, [], s) ∈ P.transitions := by
    intro r s a
    rw [FinNFA.step_iff]
    simp only [B, FinNFA.readNFA, (eQ r).isLt, (eQ s).isLt, true_and, List.mem_filterMap]
    constructor
    · rintro ⟨⟨tp, ta, tw, tq⟩, ht_mem, hcond⟩
      by_cases hemp : tw.isEmpty = true
      · simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcond
        rcases hcond with ⟨rfl, rfl, rfl⟩
        have htw : tw = [] := List.isEmpty_iff.mp hemp
        subst htw
        exact (htr'.2 r a [] s).mpr ht_mem
      · simp [hemp] at hcond
    · intro htrP
      exact ⟨((eQ r).val, (eα a).val, [], (eQ s).val), (htr'.2 r a [] s).mp htrP, by simp⟩
  have hreach_iff : ∀ (w : List α) (r s : Q),
      B.Reach (eQ r).val (w.map fun x => (eα x).val) (eQ s).val ↔ P.ReadPath r w s := by
    intro w
    induction w with
    | nil =>
      intro r s
      simp only [List.map_nil, FinNFA.reach_nil, B, FinNFA.readNFA, (eQ r).isLt, true_and]
      constructor
      · intro h; have : r = s := eQ.injective (Fin.ext h); subst this; exact ReadPath.nil r
      · intro h; cases h; rfl
    | cons a ws ih =>
      intro r s
      simp only [List.map_cons, FinNFA.reach_cons]
      constructor
      · rintro ⟨m, hst, hrm⟩
        have hmlt : m < NQ := (FinNFA.step_iff.mp hst).2.1
        let r' := eQ.symm ⟨m, hmlt⟩
        have hr' : (eQ r').val = m := by simp [r']
        rw [← hr'] at hst hrm
        exact ReadPath.cons ((hstep_iff r r' a).mp hst) ((ih r' s).mp hrm)
      · intro hpath
        cases hpath with
        | @cons _ r' _ _ _ htrP hrest =>
          exact ⟨(eQ r').val, (hstep_iff r r' a).mpr htrP, (ih r' s).mpr hrest⟩
  rw [FinNFA.mem_accepts]
  simp only [FinNFA.readNFA, List.mem_singleton]
  constructor
  · rintro ⟨p', rfl, q', rfl, hr⟩; exact (hreach_iff w p q).mp hr
  · intro h; exact ⟨(eQ p).val, rfl, (eQ q).val, rfl, (hreach_iff w p q).mpr h⟩

/-- **Proposition `prop:read` (effective `FinNFA` version)** (`main.tex` lines 1317–1329):
for an erasing tPDS (`Δ ⊆ Q × Σ × {ε} × Q`), `FinNFA.readReachRelNFA` accepts
`relLang₂ (reach_{p,q})`. -/
theorem acceptsRel₂_readReachRelNFA [Finite α] [DecidableEq α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hread : ∀ t ∈ P.transitions, t.2.2.1 = [])
    {NQ S M : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S) (e : P.D.IndepSet ≃ Fin M)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    (p q : Q) :
    P.D.AcceptsRel₂ e
      (FinNFA.readReachRelNFA NQ S M (P.D.depFn eα) (P.D.efnfStepFn e)
        (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e) trans (eQ p).val (eQ q).val)
      (P.reachRel p q) := by
  obtain ⟨hrel, hpre⟩ := reachRel_of_erase hP hread p q
  rw [hrel]
  refine P.D.acceptsRel₂_fnfSRRightNFA eα e (P.D.acceptsRel₂_idRelNFA e) ?_
  rw [P.D.acceptsTrace_iff]
  intro w
  rw [hpre w, FinNFA.accepts_reverse, Language.mem_reverse, ← List.map_reverse]
  exact (P.readNFA_accepts_iff eQ eα htr p q w.reverse).symm

/-- **Proposition `prop:read`** (`main.tex` lines 1317–1329): for any erasing tPDS, `reach_{p,q}`
is fnf-automatic. -/
theorem reachRel_isFNFAutomatic_of_erase [Finite Q] [Finite α]
    (hP : P.IsTPDS) (hread : ∀ t ∈ P.transitions, t.2.2.1 = []) (p q : Q) :
    P.D.IsFNFAutomatic (P.D.binaryRel (P.reachRel p q)) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  exact (P.acceptsRel₂_readReachRelNFA hP hread (Fintype.equivFin Q) (Fintype.equivFin α)
    (Fintype.equivFin P.D.IndepSet) (P.transMatches_encodeTrans _ _) p q).isFNFAutomatic

/-! ### Proposition `prop:write`: Single-Twin-Class Writing tPDS (`main.tex` lines 1437–1455) -/

/-- **Proposition `prop:write` (effective `FinNFA` version)** (`main.tex` lines 1437–1455):
for a single-twin-class non-erasing loop-connected tPDS, `FinNFA.twinWriteReachRelNFA` accepts
`relLang₂ (reach_{p,q})`. -/
theorem acceptsRel₂_twinWriteReachRelNFA [Finite α] [DecidableEq α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hLC : P.IsLoopConnected) {b : α}
    (htwin : ∀ t ∈ P.transitions, t.2.1 ∈ P.D.twins b ∧ t.2.2.1 ≠ [])
    {NQ S M : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S) (e : P.D.IndepSet ≃ Fin M)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    (p q : Q) :
    P.D.AcceptsRel₂ e
      (FinNFA.twinWriteReachRelNFA NQ S M (e (DependenceAlphabet.IndepSet.empty P.D)).val
        (P.D.depFn eα) (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
        trans (eα b).val (eQ p).val (eQ q).val)
      (P.reachRel p q) := by
  classical
  rw [reachRel_of_twinWrite hP htwin p q]
  let pieces := (List.range S).filterMap fun a =>
    if FinNFA.isTwinBool S (P.D.depFn eα) a (eα b).val then
      some (FinNFA.fnfSRNFA S M (e (DependenceAlphabet.IndepSet.empty P.D)).val (P.D.depFn eα)
        (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
        (FinNFA.idRelNFA M (P.D.efnfStepFn e)) (FinNFA.singleton a)
        (FinNFA.writeTraceNFA NQ S (P.D.depFn eα) trans (eQ p).val a (eQ q).val))
    else none
  have hpieces : P.D.AcceptsRel₂ e (FinNFA.bigUnion pieces)
      (⋃ a ∈ P.D.twins b,
        P.D.relConcat (Set.diagonal P.D.TraceMonoid)
          {P.D.toTrace [a]} {t | ∃ w, P.WritePath p a w q ∧ P.D.toTrace w = t}) := by
    rw [P.D.acceptsRel₂_iff]
    intro W
    rw [FinNFA.mem_accepts_bigUnion, P.D.mem_relLang₂]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2, a, ha_tw, hrc⟩
      have ha_bool : FinNFA.isTwinBool S (P.D.depFn eα) (eα a).val (eα b).val = true :=
        (P.isTwinBool_iff eα a b).mpr ha_tw
      let A := FinNFA.fnfSRNFA S M (e (DependenceAlphabet.IndepSet.empty P.D)).val (P.D.depFn eα)
        (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
        (FinNFA.idRelNFA M (P.D.efnfStepFn e)) (FinNFA.singleton (eα a).val)
        (FinNFA.writeTraceNFA NQ S (P.D.depFn eα) trans (eQ p).val (eα a).val (eQ q).val)
      have hA_mem : A ∈ pieces := by
        simp only [pieces, List.mem_filterMap, List.mem_range]
        exact ⟨(eα a).val, (eα a).isLt, by simp [ha_bool, A]⟩
      have hA_acc := P.D.acceptsRel₂_fnfSRNFA eα e (P.D.acceptsRel₂_idRelNFA e)
        (acceptsTrace_singleton eα a) (P.acceptsTrace_writeTraceNFA hP hLC eQ eα htr p q a)
      refine ⟨A, hA_mem, (P.D.acceptsRel₂_iff.mp hA_acc W).mp ?_⟩
      rw [P.D.mem_relLang₂]
      exact ⟨h1, h2, hrc⟩
    · rintro ⟨A, hA_mem, hWA⟩
      simp only [pieces, List.mem_filterMap, List.mem_range] at hA_mem
      obtain ⟨ai, hai, hcond⟩ := hA_mem
      let a := eα.symm ⟨ai, hai⟩
      have hai_eq : (eα a).val = ai := by simp [a]
      rw [← hai_eq] at hcond
      by_cases htw : FinNFA.isTwinBool S (P.D.depFn eα) (eα a).val (eα b).val = true
      · simp only [htw, ↓reduceIte, Option.some.injEq] at hcond
        subst hcond
        have hA_acc := P.D.acceptsRel₂_fnfSRNFA eα e (P.D.acceptsRel₂_idRelNFA e)
          (acceptsTrace_singleton eα a) (P.acceptsTrace_writeTraceNFA hP hLC eQ eα htr p q a)
        have hWrel := (P.D.acceptsRel₂_iff.mp hA_acc W).mpr hWA
        rw [P.D.mem_relLang₂] at hWrel
        obtain ⟨h1, h2, hrc⟩ := hWrel
        exact ⟨h1, h2, a, (P.isTwinBool_iff eα a b).mp htw, hrc⟩
      · simp [htw] at hcond
  have hid := P.D.acceptsRel₂_idRelNFA e
  dsimp only [FinNFA.twinWriteReachRelNFA]
  by_cases hpq : p = q
  · subst hpq
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [P.D.acceptsRel₂_iff]
    intro W
    rw [FinNFA.accepts_union, Language.mem_add, P.D.mem_relLang₂, Set.mem_union]
    have h1 := P.D.acceptsRel₂_iff.mp hpieces W
    have h2 := P.D.acceptsRel₂_iff.mp hid W
    rw [P.D.mem_relLang₂] at h1 h2
    tauto
  · have hbeq : ((eQ p).val == (eQ q).val) = false :=
      beq_false_of_ne (fun h => hpq (eQ.injective (Fin.ext h)))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hpq, Set.union_empty]
    exact hpieces

/-- **Proposition `prop:write`** (`main.tex` lines 1437–1455): for any single-twin-class
non-erasing loop-connected tPDS, `reach_{p,q}` is fnf-automatic. -/
theorem reachRel_isFNFAutomatic_of_twinWrite [Finite Q] [Finite α]
    (hP : P.IsTPDS) (hLC : P.IsLoopConnected) {b : α}
    (htwin : ∀ t ∈ P.transitions, t.2.1 ∈ P.D.twins b ∧ t.2.2.1 ≠ []) (p q : Q) :
    P.D.IsFNFAutomatic (P.D.binaryRel (P.reachRel p q)) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  exact (P.acceptsRel₂_twinWriteReachRelNFA hP hLC htwin (Fintype.equivFin Q) (Fintype.equivFin α)
    (Fintype.equivFin P.D.IndepSet) (P.transMatches_encodeTrans _ _) p q).isFNFAutomatic

/-! ### Theorem `T-reachability-fnf-automatic` (`main.tex` lines 1291–1295, 1460–1491) -/

private theorem mem_insertDesc (key : ℕ → ℕ) (x : ℕ) (l : List ℕ) (y : ℕ) :
    y ∈ FinNFA.insertDesc key x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [FinNFA.insertDesc]
  | cons z zs ih =>
    simp only [FinNFA.insertDesc]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_insertDesc (key : ℕ → ℕ) (x : ℕ) {l : List ℕ}
    (hl : l.Pairwise fun a b => key b ≤ key a) :
    (FinNFA.insertDesc key x l).Pairwise fun a b => key b ≤ key a := by
  induction l with
  | nil => simp [FinNFA.insertDesc]
  | cons z zs ih =>
    simp only [FinNFA.insertDesc]
    rw [List.pairwise_cons] at hl
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun w hw => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hw with rfl | hzs
      · exact hle
      · exact le_trans (hl.1 w hzs) hle
    · rw [List.pairwise_cons]
      refine ⟨fun w hw => ?_, ih hl.2⟩
      rcases (mem_insertDesc key x zs w).mp hw with rfl | hzs
      · omega
      · exact hl.1 w hzs

private theorem mem_sortDesc (key : ℕ → ℕ) (l : List ℕ) (y : ℕ) :
    y ∈ FinNFA.sortDesc key l ↔ y ∈ l := by
  induction l with
  | nil => simp [FinNFA.sortDesc]
  | cons x xs ih => simp [FinNFA.sortDesc, mem_insertDesc, ih]

private theorem pairwise_sortDesc (key : ℕ → ℕ) (l : List ℕ) :
    (FinNFA.sortDesc key l).Pairwise fun a b => key b ≤ key a := by
  induction l with
  | nil => simp [FinNFA.sortDesc]
  | cons x xs ih => exact pairwise_insertDesc key x ih

private theorem depCardBool_eq_card [Fintype α] [DecidableRel P.D.rel]
    {S : ℕ} (eα : α ≃ Fin S) (a : α) :
    FinNFA.depCardBool S (P.D.depFn eα) (eα a).val =
      (Finset.univ.filter fun c : α => P.D.rel a c).card := by
  classical
  have hnodup : ((List.range S).filter (P.D.depFn eα (eα a).val)).Nodup :=
    List.nodup_range.filter _
  have hfinset : ((List.range S).filter (P.D.depFn eα (eα a).val)).toFinset =
      (Finset.univ.filter fun c : α => P.D.rel a c).image (fun c => (eα c).val) := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hdep⟩
      refine ⟨eα.symm ⟨x, hx⟩, ?_, by simp⟩
      have h := hdep
      rw [show x = (eα (eα.symm ⟨x, hx⟩)).val from by simp, P.D.depFn_apply, decide_eq_true_eq]
        at h
      exact h
    · rintro ⟨c, hrel, rfl⟩
      exact ⟨(eα c).isLt, by rw [P.D.depFn_apply, decide_eq_true_eq]; exact hrel⟩
  rw [FinNFA.depCardBool, ← List.toFinset_card_of_nodup hnodup, hfinset,
    Finset.card_image_of_injective _ (fun x y (h : (eα x).val = (eα y).val) =>
      eα.injective (Fin.ext h))]

private theorem acceptsRel₂_reachRelTableRec [Finite α] [DecidableEq α] [DecidableRel P.D.rel]
    {NQ S M : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S) (e : P.D.IndepSet ≃ Fin M) :
    ∀ (rem : List ℕ),
      (∀ x ∈ rem, x < S) →
      rem.Pairwise (fun a b => FinNFA.depCardBool S (P.D.depFn eα) b ≤
        FinNFA.depCardBool S (P.D.depFn eα) a) →
      ∀ (P' : PushdownSystem Q α) (hD : P'.D = P.D),
        P'.IsTPDS → P'.IsLoopConnected →
        ∀ (trans' : List (ℕ × ℕ × List ℕ × ℕ)),
        P'.TransMatches eQ eα trans' →
        (∀ t ∈ P'.transitions, t.2.2.1 ≠ [] → (eα t.2.1).val ∈ rem) →
        ∀ p q : Q,
          P.D.AcceptsRel₂ e
            (FinNFA.getNFAMat
              (FinNFA.reachRelTableRec NQ S M (e (DependenceAlphabet.IndepSet.empty P.D)).val
                (P.D.depFn eα) (P.D.efnfStepFn e) (P.D.indepMaskFn eα e)
                (P.D.maskToIdxFn eα e) trans' rem)
              (eQ p).val (eQ q).val)
            (hD ▸ P'.reachRel p q) := by
  have : Fintype α := Fintype.ofFinite α
  intro rem
  induction rem with
  | nil =>
    intro _ _ P' hD hP' _ trans' htr' hcov p q
    rcases P' with ⟨D', tr'⟩
    dsimp only at hD
    subst hD
    have hread : ∀ t ∈ ({ D := P.D, transitions := tr' } : PushdownSystem Q α).transitions,
        t.2.2.1 = [] := by
      intro t ht
      by_contra hne
      exact List.not_mem_nil (hcov t ht hne)
    simp only [FinNFA.reachRelTableRec, FinNFA.getNFAMat_apply, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (eQ p).isLt, List.getElem?_range (eQ q).isLt,
      Option.map_some, Option.getD_some]
    exact PushdownSystem.acceptsRel₂_readReachRelNFA _ hP' hread eQ eα e htr' p q
  | cons bi rest ih =>
    intro hrem_lt hpw P' hD hP' hLC' trans' htr' hcov p q
    rcases P' with ⟨D', tr'⟩
    dsimp only at hD
    subst hD
    let P₀ : PushdownSystem Q α := ⟨P.D, tr'⟩
    have hbi : bi < S := hrem_lt bi List.mem_cons_self
    let b₀ := eα.symm ⟨bi, hbi⟩
    have hbi_eq : (eα b₀).val = bi := by simp [b₀]
    rw [List.pairwise_cons] at hpw
    -- Verify maximality of `b₀` among non-erasing read letters of `P₀`.
    have hmax : ∀ r c w s, (r, c, w, s) ∈ P₀.transitions → w ≠ [] →
        P₀.D.depOf b₀ ⊆ P₀.D.depOf c → c ∈ P₀.D.twins b₀ := by
      intro r c w s hmem hwne hsub
      have hc_in : (eα c).val ∈ bi :: rest := hcov _ hmem hwne
      have hcard_le : FinNFA.depCardBool S (P.D.depFn eα) (eα c).val ≤
          FinNFA.depCardBool S (P.D.depFn eα) (eα b₀).val := by
        rw [hbi_eq]
        rcases List.mem_cons.mp hc_in with heq | hrest
        · rw [heq]
        · exact hpw.1 _ hrest
      rw [P.depCardBool_eq_card eα c, P.depCardBool_eq_card eα b₀] at hcard_le
      have hfin_sub : (Finset.univ.filter fun x : α => P.D.rel b₀ x) ⊆
          (Finset.univ.filter fun x : α => P.D.rel c x) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact P.D.mem_depOf.mp (hsub (P.D.mem_depOf.mpr hx))
      have hfin_eq : (Finset.univ.filter fun x : α => P.D.rel b₀ x) =
          (Finset.univ.filter fun x : α => P.D.rel c x) :=
        Finset.eq_of_subset_of_card_le hfin_sub hcard_le
      rw [P.mem_twins_iff_forall_rel]
      intro x
      have hx := Finset.ext_iff.mp hfin_eq x
      simpa [Finset.mem_filter] using hx.symm
    -- Show filtered lists match `onlyTwinClass b₀` and `withoutTwinClass b₀`.
    let transT := trans'.filter fun t =>
      FinNFA.isTwinBool S (P.D.depFn eα) t.2.1 bi && !t.2.2.1.isEmpty
    let transRest := trans'.filter fun t =>
      !(FinNFA.isTwinBool S (P.D.depFn eα) t.2.1 bi && !t.2.2.1.isEmpty)
    have htr0 := P₀.transMatches_iff.mp htr'
    have htrT : (P₀.onlyTwinClass b₀).TransMatches eQ eα transT := by
      rw [(P₀.onlyTwinClass b₀).transMatches_iff]
      refine ⟨fun t ht => htr0.1 t (List.mem_of_mem_filter ht), fun r c w s => ?_⟩
      rw [P₀.mem_onlyTwinClass, htr0.2 r c w s, List.mem_filter]
      dsimp only [P₀, transT]
      rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ← hbi_eq,
        P.isTwinBool_iff eα c b₀]
      simp only [ne_eq, List.map_eq_nil_iff]
    have htrRest : (P₀.withoutTwinClass b₀).TransMatches eQ eα transRest := by
      rw [(P₀.withoutTwinClass b₀).transMatches_iff]
      refine ⟨fun t ht => htr0.1 t (List.mem_of_mem_filter ht), fun r c w s => ?_⟩
      rw [P₀.mem_withoutTwinClass, htr0.2 r c w s, List.mem_filter]
      dsimp only [P₀, transRest]
      rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
        List.map_eq_nil_iff, ← hbi_eq, Bool.eq_false_iff]
      simp only [ne_eq, P.isTwinBool_iff eα c b₀]
      tauto
    have hcov_rest : ∀ t ∈ (P₀.withoutTwinClass b₀).transitions,
        t.2.2.1 ≠ [] → (eα t.2.1).val ∈ rest := by
      intro ⟨r, c, w, s⟩ ht hwne
      obtain ⟨ht0, hnotT⟩ := P₀.mem_withoutTwinClass.mp ht
      rcases List.mem_cons.mp (hcov _ ht0 hwne) with heq | hrest
      · exfalso
        have hcb : c = b₀ := eα.injective (Fin.ext (heq.trans hbi_eq.symm))
        exact hnotT ⟨hcb ▸ P.D.mem_twins.mpr rfl, hwne⟩
      · exact hrest
    have hprev := ih (fun x hx => hrem_lt x (List.mem_cons_of_mem bi hx)) hpw.2
      (P₀.withoutTwinClass b₀) rfl (hP'.filterTrans _) (hLC'.withoutTwinClass b₀) transRest
      htrRest hcov_rest
    have htwin_all : ∀ t ∈ (P₀.onlyTwinClass b₀).transitions,
        t.2.1 ∈ P₀.D.twins b₀ ∧ t.2.2.1 ≠ [] := fun ⟨r, c, w, s⟩ ht =>
      (P₀.mem_onlyTwinClass.mp ht).2
    have htwin_acc : ∀ r s : Q, P.D.AcceptsRel₂ e
        (FinNFA.twinWriteReachRelNFA NQ S M (e (DependenceAlphabet.IndepSet.empty P.D)).val
          (P.D.depFn eα) (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
          transT bi (eQ r).val (eQ s).val)
        ((P₀.onlyTwinClass b₀).reachRel r s) := by
      intro r s
      rw [← hbi_eq]
      exact PushdownSystem.acceptsRel₂_twinWriteReachRelNFA (P₀.onlyTwinClass b₀)
        (hP'.filterTrans _) (hLC'.onlyTwinClass b₀) htwin_all eQ eα e htrT r s
    -- Match the `(p, q)` entry of `reachRelTableRec`.
    rw [P₀.reachRel_eq_decomp_of_maximal hP' (P₀.isLoopConnected_iff.mp hLC').1 hmax p q]
    rw [FinNFA.reachRelTableRec, FinNFA.getNFAMat_apply]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (eQ p).isLt, List.getElem?_range (eQ q).isLt,
      Option.map_some, Option.getD_some]
    rw [P.D.acceptsRel₂_iff]
    intro W
    rw [FinNFA.mem_accepts_bigUnion, P.D.mem_relLang₂]
    simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h1, h2, r, s, hcomp⟩
      have hacc_rs := (hprev p r).comp P.D ((htwin_acc r s).comp P.D (hprev s q))
      refine ⟨_, ⟨(eQ r).val, (eQ r).isLt, (eQ s).val, (eQ s).isLt, rfl⟩,
        (P.D.acceptsRel₂_iff.mp hacc_rs W).mp ?_⟩
      rw [P.D.mem_relLang₂]
      exact ⟨h1, h2, hcomp⟩
    · rintro ⟨A, ⟨ri, hri, si, hsi, rfl⟩, hWA⟩
      let r := eQ.symm ⟨ri, hri⟩
      let s := eQ.symm ⟨si, hsi⟩
      have hri_eq : (eQ r).val = ri := by simp [r]
      have hsi_eq : (eQ s).val = si := by simp [s]
      rw [← hri_eq, ← hsi_eq] at hWA
      have hacc_rs := (hprev p r).comp P.D ((htwin_acc r s).comp P.D (hprev s q))
      have hWrel := (P.D.acceptsRel₂_iff.mp hacc_rs W).mpr hWA
      rw [P.D.mem_relLang₂] at hWrel
      obtain ⟨h1, h2, hcomp⟩ := hWrel
      exact ⟨h1, h2, r, s, hcomp⟩

/-- **Theorem `T-reachability-fnf-automatic` (effective `FinNFA` version)**
(`main.tex` lines 1291–1295, 1460–1491): for any loop-connected tPDS, `FinNFA.reachRelNFA`
accepts `relLang₂ (reach_{p,q})`. -/
theorem acceptsRel₂_reachRelNFA [Finite α] [DecidableEq α] [DecidableRel P.D.rel]
    (hP : P.IsTPDS) (hLC : P.IsLoopConnected)
    {NQ S M : ℕ} (eQ : Q ≃ Fin NQ) (eα : α ≃ Fin S) (e : P.D.IndepSet ≃ Fin M)
    {trans : List (ℕ × ℕ × List ℕ × ℕ)} (htr : P.TransMatches eQ eα trans)
    (p q : Q) :
    P.D.AcceptsRel₂ e
      (FinNFA.reachRelNFA NQ S M (e (DependenceAlphabet.IndepSet.empty P.D)).val (P.D.depFn eα)
        (P.D.efnfStepFn e) (P.D.indepMaskFn eα e) (P.D.maskToIdxFn eα e)
        trans (eQ p).val (eQ q).val)
      (P.reachRel p q) := by
  exact P.acceptsRel₂_reachRelTableRec eQ eα e
    (FinNFA.sortDesc (FinNFA.depCardBool S (P.D.depFn eα)) (List.range S))
    (fun x hx => List.mem_range.mp ((mem_sortDesc _ _ _).mp hx))
    (pairwise_sortDesc _ _)
    P rfl hP hLC trans htr
    (fun t _ _ => (mem_sortDesc _ _ _).mpr (List.mem_range.mpr (eα t.2.1).isLt)) p q

/-- **Theorem `T-reachability-fnf-automatic`** (`main.tex` lines 1291–1295): for any
loop-connected tPDS `𝒫 = (Q, Σ, D, Δ)` and states `p, q ∈ Q`, both `step_{p,q}` and `reach_{p,q}`
are fnf-automatic. -/
theorem stepRel_and_reachRel_isFNFAutomatic [Finite Q] [Finite α]
    (hP : P.IsTPDS) (hLC : P.IsLoopConnected) (p q : Q) :
    P.D.IsFNFAutomatic (P.D.binaryRel (P.stepRel p q)) ∧
      P.D.IsFNFAutomatic (P.D.binaryRel (P.reachRel p q)) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  exact ⟨P.stepRel_isFNFAutomatic p q,
    (P.acceptsRel₂_reachRelNFA hP hLC (Fintype.equivFin Q) (Fintype.equivFin α)
      (Fintype.equivFin P.D.IndepSet) (P.transMatches_encodeTrans _ _) p q).isFNFAutomatic⟩

end PushdownSystem

end Papers.arxiv_2507_15733
