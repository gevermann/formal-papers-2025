module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticSimCore
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Simulation Certificates and Exact Faithfulness for Catalytic (Oracle) TMs

This module certifies the flat bounded-window simulator from `OracleCatalyticSimCore`:

* Polynomial-time and oracle-PPT certificates for one simulation step
  (`computableInPolyTime_flatLookupAct`, `computableInPolyTime_applyFlatStepAct`,
  `computableInPolyTime_flatDetStep`, `isOraclePPTOn_flatOracleStepProg`).
* Structural size invariant (`FlatInv`, `length_encFlatCatCfg_le_of_inv`, `flatInv_init`,
  `flatInv_step_oracle`, `flatInv_step_det`).
* Exact single-step and multi-step faithfulness (`FlatMatches`, `flatMatches_init`,
  `flatOracleStepProg_matches`, `flatOracle_iterate_matches`, `flatDet_iterate_matches`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

/-! ### 1. Polynomial-Time Certificates for Flat Simulation Steps -/

section FlatSimPolyTime

@[fun_prop]
private theorem computableInPolyTime_bitsSet {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} {g : α → ℕ} {h : α → Bool}
    (hf : ComputableInPolyTime f enc encBits)
    (hg : ComputableInPolyTime g enc encUnary)
    (hh : ComputableInPolyTime h enc encBool) :
    ComputableInPolyTime (fun x => bitsSet (f x) (g x) (h x)) enc encBits := by
  have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    ComputableInPolyTime.of_finite _
  have htake : ComputableInPolyTime (fun x => (f x).take (g x)) enc encBits :=
    ComputableInPolyTime.bitsTakeWithInput hf hg
  have hdrop : ComputableInPolyTime (fun x => (f x).drop (g x + 1)) enc encBits :=
    ComputableInPolyTime.bitsDropWithInput hf (by fun_prop)
  have hmid : ComputableInPolyTime (fun x => [h x]) enc encBits := hsing.comp hh
  have happ : ComputableInPolyTime (fun x => (f x).take (g x) ++ [h x] ++ (f x).drop (g x + 1))
      enc encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend htake hmid) hdrop
  have hcond : ComputableInPolyTime (fun x => decide (g x < (f x).length)) enc encBool := by
    fun_prop
  simp_rw [bitsSet_eq]
  exact ComputableInPolyTime.ite_decide hcond happ hf

@[fun_prop]
private theorem computableInPolyTime_moveClamped {α : Type} {enc : α ↪ List Bool}
    {f g h : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun x => moveClamped (f x) (g x) (h x)) enc encUnary := by
  have hEq : (fun x => moveClamped (f x) (g x) (h x)) = fun x =>
      if h x = 0 then g x - 1
      else if h x = 2 then if g x < f x + 1 then g x + 1 else g x
      else g x := by
    funext x; rw [moveClamped_eq]; simp
  rw [hEq]
  have h0 : ComputableInPolyTime (fun x => decide (h x = 0)) enc encBool :=
    ComputableInPolyTime.decide_eq' hh (ComputableInPolyTime.const 0)
  have h2 : ComputableInPolyTime (fun x => decide (h x = 2)) enc encBool :=
    ComputableInPolyTime.decide_eq' hh (ComputableInPolyTime.const 2)
  have hlt : ComputableInPolyTime (fun x => decide (g x < f x + 1)) enc encBool :=
    ComputableInPolyTime.unary_lt' hg (ComputableInPolyTime.unary_add.comp
      (hf.prod (ComputableInPolyTime.const 1)))
  have hsub : ComputableInPolyTime (fun x => g x - 1) enc encUnary :=
    ComputableInPolyTime.unary_sub.comp (hg.prod (ComputableInPolyTime.const 1))
  have hadd : ComputableInPolyTime (fun x => g x + 1) enc encUnary :=
    ComputableInPolyTime.unary_add.comp (hg.prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.ite_decide h0 hsub
    (ComputableInPolyTime.ite_decide h2 (ComputableInPolyTime.ite_decide hlt hadd hg) hg)

@[fun_prop]
private theorem computableInPolyTime_readClamped {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime f enc encBits)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => readClamped (f x) (g x)) enc (encOption encBool) := by
  have hEq : (fun x => readClamped (f x) (g x)) = fun x =>
      if g x = 0 then none
      else if (f x).length + 1 ≤ g x then none
      else (f x)[g x - 1]? := by
    funext x; rw [readClamped_eq]
    by_cases h0 : g x = 0 <;> by_cases h1 : (f x).length + 1 ≤ g x <;> simp [h0, h1]
  rw [hEq]
  have hc0 : ComputableInPolyTime (fun x => decide (g x = 0)) enc encBool :=
    ComputableInPolyTime.decide_eq' hg (ComputableInPolyTime.const 0)
  have hc1 : ComputableInPolyTime (fun x => decide ((f x).length + 1 ≤ g x)) enc encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.length_bits.comp hf).prod (ComputableInPolyTime.const 1))) hg
  have hsub : ComputableInPolyTime (fun x => g x - 1) enc encUnary :=
    ComputableInPolyTime.unary_sub.comp (hg.prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.ite_decide hc0 (ComputableInPolyTime.const none)
    (ComputableInPolyTime.ite_decide hc1 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.bitsGetElem? hf hsub))

@[fun_prop]
private theorem computableInPolyTime_optBoolCode {α : Type} {enc : α ↪ List Bool}
    {f : α → Option Bool} (hf : ComputableInPolyTime f enc (encOption encBool)) :
    ComputableInPolyTime (fun x => optBoolCode (f x)) enc encUnary :=
  (ComputableInPolyTime.of_finite optBoolCode).comp hf

private theorem computableInPolyTime_flatReadWork (i : ℕ) :
    ComputableInPolyTime (fun p : ℕ × FlatCatCfg => flatReadWork p.1 p.2 i)
      (encPair encUnary encFlatCatCfg) (encOption encBool) := by
  simp_rw [flatReadWork_eq]
  fun_prop

private theorem computableInPolyTime_workSymsCode_fixed (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × FlatCatCfg =>
        workSymsCode ((List.range k).map (flatReadWork p.1 p.2)))
      (encPair encUnary encFlatCatCfg) encUnary := by
  have hgen : ∀ l : List ℕ, ComputableInPolyTime
      (fun p : ℕ × FlatCatCfg => workSymsCode (l.map (flatReadWork p.1 p.2)))
      (encPair encUnary encFlatCatCfg) encUnary := by
    intro l
    have hfold : ∀ (m : List ℕ) (initFn : ℕ × FlatCatCfg → ℕ),
        ComputableInPolyTime initFn (encPair encUnary encFlatCatCfg) encUnary →
        ComputableInPolyTime (fun p : ℕ × FlatCatCfg =>
            (m.map (flatReadWork p.1 p.2)).foldl (fun acc o => 3 * acc + optBoolCode o) (initFn p))
          (encPair encUnary encFlatCatCfg) encUnary := by
      intro m
      induction m with
      | nil => intro initFn hinit; simpa using hinit
      | cons i m ih =>
        intro initFn hinit
        have hi := computableInPolyTime_flatReadWork i
        have hstep : ComputableInPolyTime
            (fun p : ℕ × FlatCatCfg => 3 * initFn p + optBoolCode (flatReadWork p.1 p.2 i))
            (encPair encUnary encFlatCatCfg) encUnary := by fun_prop
        simpa [List.map_cons, List.foldl_cons] using ih _ hstep
    exact hfold l (fun _ => 0) (ComputableInPolyTime.const 0)
  exact hgen (List.range k)

/-- `flatLookupAct` is computable in polynomial time. -/
theorem computableInPolyTime_flatLookupAct (k : ℕ) (trTable : List FlatOracleAct) :
    ComputableInPolyTime (fun p : FlatSimPar × FlatCatCfg => flatLookupAct k trTable p.1 p.2)
      (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct := by
  simp_rw [flatLookupAct_eq, trKeyCode_eq]
  have hws : ComputableInPolyTime
      (fun p : FlatSimPar × FlatCatCfg =>
        workSymsCode ((List.range k).map (flatReadWork p.1.s p.2)))
      (encPair encFlatSimPar encFlatCatCfg) encUnary :=
    (computableInPolyTime_workSymsCode_fixed k).comp
      ((encFlatSimPar_s_polyTime (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hkey : ComputableInPolyTime
      (fun p : FlatSimPar × FlatCatCfg =>
        ((p.2.st.getD 0 * 3 + optBoolCode (readClamped p.1.inp p.2.inPos)) * 3 ^ k +
          workSymsCode ((List.range k).map (flatReadWork p.1.s p.2))) * 3 +
          optBoolCode (readClamped p.2.catTape p.2.catPos))
      (encPair encFlatSimPar encFlatCatCfg) encUnary := by fun_prop
  exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const trTable) hkey
    defaultFlatAct

private theorem computableInPolyTime_applyOneWork (i : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (Option (Option Bool) × ℕ)) × ((Bool × List ℕ) × (List Bool × List Bool)) =>
        applyOneWork p.1.1 i p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair (encOption (encOption encBool)) encUnary))
        (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)))
      (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)) := by
  simp_rw [applyOneWork_eq]
  let encDom := encPair (encPair encUnary (encPair (encOption (encOption encBool)) encUnary))
    (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits))
  have hp : ComputableInPolyTime (fun q : (ℕ × (Option (Option Bool) × ℕ)) ×
      ((Bool × List ℕ) × (List Bool × List Bool)) => q.2.1.2.getD i 0) encDom encUnary := by
    fun_prop
  have hidx : ComputableInPolyTime (fun q : (ℕ × (Option (Option Bool) × ℕ)) ×
      ((Bool × List ℕ) × (List Bool × List Bool)) => i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0)
      encDom encUnary := by fun_prop
  have hpv : ComputableInPolyTime
      (fun q : (ℕ × (Option (Option Bool) × ℕ)) × ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match q.1.2.1 with
        | none => (q.2.2.1, q.2.2.2)
        | some none => (bitsSet q.2.2.1 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) false, q.2.2.2)
        | some (some b) =>
          (bitsSet q.2.2.1 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) true,
            bitsSet q.2.2.2 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) b))
      encDom (encPair encBits encBits) := by
    have hEq : (fun q : (ℕ × (Option (Option Bool) × ℕ)) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match q.1.2.1 with
        | none => (q.2.2.1, q.2.2.2)
        | some none => (bitsSet q.2.2.1 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) false, q.2.2.2)
        | some (some b) =>
          (bitsSet q.2.2.1 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) true,
            bitsSet q.2.2.2 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) b)) =
        fun q =>
          if q.1.2.1.isSome then
            if (q.1.2.1.getD none).isSome then
              (bitsSet q.2.2.1 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) true,
                bitsSet q.2.2.2 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0)
                  ((q.1.2.1.getD none).getD false))
            else (bitsSet q.2.2.1 (i * (2 * q.1.1 + 1) + q.2.1.2.getD i 0) false, q.2.2.2)
          else (q.2.2.1, q.2.2.2) := by
      funext q
      cases q.1.2.1 with
      | none => rfl
      | some o => cases o <;> rfl
    rw [hEq]
    fun_prop
  have hokp : ComputableInPolyTime
      (fun q : (ℕ × (Option (Option Bool) × ℕ)) × ((Bool × List ℕ) × (List Bool × List Bool)) =>
        if q.1.2.2 == 0 then
          if q.2.1.2.getD i 0 == 0 then (false, 0) else (q.2.1.1, q.2.1.2.getD i 0 - 1)
        else if q.1.2.2 == 2 then
          if q.2.1.2.getD i 0 < 2 * q.1.1 then (q.2.1.1, q.2.1.2.getD i 0 + 1)
          else (false, 2 * q.1.1)
        else (q.2.1.1, q.2.1.2.getD i 0))
      encDom (encPair encBool encUnary) := by fun_prop
  have hwpos' : ComputableInPolyTime
      (fun q : (ℕ × (Option (Option Bool) × ℕ)) × ((Bool × List ℕ) × (List Bool × List Bool)) =>
        let okp :=
          if q.1.2.2 == 0 then
            if q.2.1.2.getD i 0 == 0 then (false, 0) else (q.2.1.1, q.2.1.2.getD i 0 - 1)
          else if q.1.2.2 == 2 then
            if q.2.1.2.getD i 0 < 2 * q.1.1 then (q.2.1.1, q.2.1.2.getD i 0 + 1)
            else (false, 2 * q.1.1)
          else (q.2.1.1, q.2.1.2.getD i 0)
        if i < q.2.1.2.length then q.2.1.2.take i ++ [okp.2] ++ q.2.1.2.drop (i + 1)
        else q.2.1.2)
      encDom (encList encUnary) := by
    have hsing : ComputableInPolyTime (fun x : ℕ => [x]) encUnary (encList encUnary) := by
      have : (fun x : ℕ => [x]) = fun x => x :: [] := rfl
      rw [this]; fun_prop
    have hp' : ComputableInPolyTime
        (fun q : (ℕ × (Option (Option Bool) × ℕ)) × ((Bool × List ℕ) × (List Bool × List Bool)) =>
          (if q.1.2.2 == 0 then
            if q.2.1.2.getD i 0 == 0 then (false, 0) else (q.2.1.1, q.2.1.2.getD i 0 - 1)
          else if q.1.2.2 == 2 then
            if q.2.1.2.getD i 0 < 2 * q.1.1 then (q.2.1.1, q.2.1.2.getD i 0 + 1)
            else (false, 2 * q.1.1)
          else (q.2.1.1, q.2.1.2.getD i 0)).2)
        encDom encUnary := hokp.snd'
    fun_prop
  exact (hokp.fst'.prod hwpos').prod hpv

private theorem computableInPolyTime_applyAllWork (k : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (List (Option (Option Bool)) × List ℕ)) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        applyAllWork k p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair (encList (encOption (encOption encBool)))
          (encList encUnary)))
        (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)))
      (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)) := by
  simp_rw [applyAllWork_eq]
  let encDom := encPair (encPair encUnary (encPair (encList (encOption (encOption encBool)))
      (encList encUnary)))
    (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits))
  let encSt := encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)
  have hfold : ∀ (l : List ℕ) (initFn :
        ((ℕ × (List (Option (Option Bool)) × List ℕ)) ×
          ((Bool × List ℕ) × (List Bool × List Bool))) →
        ((Bool × List ℕ) × (List Bool × List Bool))),
      ComputableInPolyTime initFn encDom encSt →
      ComputableInPolyTime
        (fun p => l.foldl (fun acc i =>
          applyOneWork p.1.1 i (p.1.2.1.getD i none) (p.1.2.2.getD i 1) acc) (initFn p))
        encDom encSt := by
    intro l
    induction l with
    | nil => intro initFn hinit; exact hinit
    | cons i l ih =>
      intro initFn hinit
      have h1 := (computableInPolyTime_applyOneWork i).comp
        (((by fun_prop : ComputableInPolyTime (fun p :
            ((ℕ × (List (Option (Option Bool)) × List ℕ)) ×
              ((Bool × List ℕ) × (List Bool × List Bool))) =>
            (p.1.1, (p.1.2.1.getD i none, p.1.2.2.getD i 1))) encDom
            (encPair encUnary (encPair (encOption (encOption encBool)) encUnary)))).prod hinit)
      simpa [List.foldl_cons] using ih _ h1
  exact hfold (List.range k) Prod.snd (ComputableInPolyTime.snd _ _)

private def applyFlatStepActWithWRes (par : FlatSimPar) (cfg : FlatCatCfg) (act : FlatOracleAct)
    (wRes : (Bool × List ℕ) × (List Bool × List Bool)) : FlatCatCfg :=
  let catTape' :=
    match act.catWrite with
    | none => cfg.catTape
    | some b =>
      if cfg.catPos == 0 || cfg.catTape.length + 1 ≤ cfg.catPos then cfg.catTape
      else bitsSet cfg.catTape (cfg.catPos - 1) b
  let outPair : Bool × List Bool :=
    match act.outWrite with
    | none => (wRes.1.1, cfg.out)
    | some b =>
      if cfg.out.length < par.outCap then (wRes.1.1, cfg.out ++ [b])
      else (false, cfg.out)
  let qBuf' :=
    match act.qWrite with
    | none => cfg.qBuf
    | some b => cfg.qBuf ++ [b]
  { ok := outPair.1
    st := act.nextState
    inPos := moveClamped par.inp.length cfg.inPos act.inMove
    catPos := moveClamped cfg.catTape.length cfg.catPos act.catMove
    catTape := catTape'
    workPos := wRes.1.2
    workPres := wRes.2.1
    workVal := wRes.2.2
    out := outPair.2
    qBuf := qBuf' }

private theorem computableInPolyTime_applyFlatStepActWithWRes :
    ComputableInPolyTime
      (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        applyFlatStepActWithWRes p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct)
        (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)))
      encFlatCatCfg := by
  let encBase := encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct
  let encW := encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)
  let encDom := encPair encBase encW
  have hBase : ComputableInPolyTime
      (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) => p.1) encDom encBase :=
    ComputableInPolyTime.fst _ _
  have hwRes : ComputableInPolyTime
      (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) => p.2) encDom encW :=
    ComputableInPolyTime.snd _ _
  have hpPar : ComputableInPolyTime (fun p => p.1.1.1) encDom encFlatSimPar :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp hBase
  have hpCfg : ComputableInPolyTime (fun p => p.1.1.2) encDom encFlatCatCfg :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp hBase
  have hpAct : ComputableInPolyTime (fun p => p.1.2) encDom encFlatOracleAct :=
    (ComputableInPolyTime.snd _ _).comp hBase
  have hcatPos0 := encFlatCatCfg_catPos_polyTime hpCfg
  have hcatTape0 := encFlatCatCfg_catTape_polyTime hpCfg
  have hcatWrite0 := encFlatOracleAct_catWrite_polyTime hpAct
  have hout0 := encFlatCatCfg_out_polyTime hpCfg
  have houtWrite0 := encFlatOracleAct_outWrite_polyTime hpAct
  have houtCap0 := encFlatSimPar_outCap_polyTime hpPar
  have hqBuf0 := encFlatCatCfg_qBuf_polyTime hpCfg
  have hqWrite0 := encFlatOracleAct_qWrite_polyTime hpAct
  have hinp0 := encFlatSimPar_inp_polyTime hpPar
  have hinPos0 := encFlatCatCfg_inPos_polyTime hpCfg
  have hinMove0 := encFlatOracleAct_inMove_polyTime hpAct
  have hcatMove0 := encFlatOracleAct_catMove_polyTime hpAct
  have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    ComputableInPolyTime.of_finite _
  have hcatTape : ComputableInPolyTime
      (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match p.1.2.catWrite with
        | none => p.1.1.2.catTape
        | some b =>
          if p.1.1.2.catPos == 0 || p.1.1.2.catTape.length + 1 ≤ p.1.1.2.catPos then p.1.1.2.catTape
          else bitsSet p.1.1.2.catTape (p.1.1.2.catPos - 1) b)
      encDom encBits := by
    have hEq : (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match p.1.2.catWrite with
        | none => p.1.1.2.catTape
        | some b =>
          if p.1.1.2.catPos == 0 || p.1.1.2.catTape.length + 1 ≤ p.1.1.2.catPos then p.1.1.2.catTape
          else bitsSet p.1.1.2.catTape (p.1.1.2.catPos - 1) b) =
        fun p =>
          if p.1.2.catWrite.isSome then
            if p.1.1.2.catPos = 0 then p.1.1.2.catTape
            else if p.1.1.2.catTape.length + 1 ≤ p.1.1.2.catPos then p.1.1.2.catTape
            else bitsSet p.1.1.2.catTape (p.1.1.2.catPos - 1) (p.1.2.catWrite.getD false)
          else p.1.1.2.catTape := by
      funext p
      cases p.1.2.catWrite with
      | none => rfl
      | some b =>
        by_cases h0 : p.1.1.2.catPos = 0 <;>
          by_cases h1 : p.1.1.2.catTape.length + 1 ≤ p.1.1.2.catPos <;> simp [h0, h1]
    rw [hEq]
    exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hcatWrite0)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hcatPos0 (ComputableInPolyTime.const 0)) hcatTape0
        (ComputableInPolyTime.ite_decide
          (ComputableInPolyTime.unary_le'
            (ComputableInPolyTime.unary_add.comp
              ((ComputableInPolyTime.length_bits.comp hcatTape0).prod
                (ComputableInPolyTime.const 1)))
            hcatPos0)
          hcatTape0
          (computableInPolyTime_bitsSet hcatTape0
            (ComputableInPolyTime.unary_sub.comp (hcatPos0.prod (ComputableInPolyTime.const 1)))
            (ComputableInPolyTime.optionGetDWithInput hcatWrite0
              (ComputableInPolyTime.const false)))))
      hcatTape0
  have hwOk : ComputableInPolyTime
      (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) => p.2.1.1) encDom encBool :=
    hwRes.fst'.fst'
  have houtPair : ComputableInPolyTime
      (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match p.1.2.outWrite with
        | none => (p.2.1.1, p.1.1.2.out)
        | some b =>
          if p.1.1.2.out.length < p.1.1.1.outCap then (p.2.1.1, p.1.1.2.out ++ [b])
          else (false, p.1.1.2.out))
      encDom (encPair encBool encBits) := by
    have hEq : (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match p.1.2.outWrite with
        | none => (p.2.1.1, p.1.1.2.out)
        | some b =>
          if p.1.1.2.out.length < p.1.1.1.outCap then (p.2.1.1, p.1.1.2.out ++ [b])
          else (false, p.1.1.2.out)) =
        fun p =>
          if p.1.2.outWrite.isSome then
            if p.1.1.2.out.length < p.1.1.1.outCap then
              (p.2.1.1, p.1.1.2.out ++ [p.1.2.outWrite.getD false])
            else (false, p.1.1.2.out)
          else (p.2.1.1, p.1.1.2.out) := by
      funext p; cases p.1.2.outWrite <;> rfl
    rw [hEq]
    exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome houtWrite0)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.length_bits.comp hout0) houtCap0)
        (hwOk.prod (ComputableInPolyTime.bitsAppend hout0
          (hsing.comp (ComputableInPolyTime.optionGetDWithInput houtWrite0
            (ComputableInPolyTime.const false)))))
        ((ComputableInPolyTime.const false).prod hout0))
      (hwOk.prod hout0)
  have hqBuf : ComputableInPolyTime
      (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match p.1.2.qWrite with
        | none => p.1.1.2.qBuf
        | some b => p.1.1.2.qBuf ++ [b])
      encDom encBits := by
    have hEq : (fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        match p.1.2.qWrite with
        | none => p.1.1.2.qBuf
        | some b => p.1.1.2.qBuf ++ [b]) =
        fun p =>
          if p.1.2.qWrite.isSome then p.1.1.2.qBuf ++ [p.1.2.qWrite.getD false]
          else p.1.1.2.qBuf := by
      funext p; cases p.1.2.qWrite <;> rfl
    rw [hEq]
    exact ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hqWrite0)
      (ComputableInPolyTime.bitsAppend hqBuf0
        (hsing.comp (ComputableInPolyTime.optionGetDWithInput hqWrite0
          (ComputableInPolyTime.const false))))
      hqBuf0
  have hst := encFlatOracleAct_nextState_polyTime hpAct
  have hinPos := computableInPolyTime_moveClamped (ComputableInPolyTime.length_bits.comp hinp0)
    hinPos0 hinMove0
  have hcatPos := computableInPolyTime_moveClamped (ComputableInPolyTime.length_bits.comp hcatTape0)
    hcatPos0 hcatMove0
  exact encFlatCatCfg_mk_polyTime houtPair.fst' hst hinPos hcatPos hcatTape
    hwRes.fst'.snd' hwRes.snd'.fst' hwRes.snd'.snd' houtPair.snd' hqBuf

private theorem applyFlatStepAct_eq_withWRes (k : ℕ) (par : FlatSimPar) (cfg : FlatCatCfg)
    (act : FlatOracleAct) :
    applyFlatStepAct k par cfg act =
      applyFlatStepActWithWRes par cfg act
        (applyAllWork k par.s act.workWrites act.workMoves
          ((cfg.ok, cfg.workPos), (cfg.workPres, cfg.workVal))) := by
  rw [applyFlatStepAct_eq]; unfold applyFlatStepActWithWRes
  generalize applyAllWork k par.s act.workWrites act.workMoves
    ((cfg.ok, cfg.workPos), (cfg.workPres, cfg.workVal)) = wRes
  cases act.outWrite with
  | none => rfl
  | some b =>
    dsimp only
    by_cases hlt : cfg.out.length < par.outCap <;> simp only [hlt, ↓reduceIte] <;> rfl

private theorem computableInPolyTime_applyAllWork_args :
    ComputableInPolyTime
      (fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct =>
        ((p.1.1.s, (p.2.workWrites, p.2.workMoves)),
          ((p.1.2.ok, p.1.2.workPos), (p.1.2.workPres, p.1.2.workVal))))
      (encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct)
      (encPair (encPair encUnary (encPair (encList (encOption (encOption encBool)))
          (encList encUnary)))
        (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits))) := by
  have hpPar : ComputableInPolyTime (fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct => p.1.1)
      (encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct) encFlatSimPar :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hpCfg : ComputableInPolyTime (fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct => p.1.2)
      (encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct) encFlatCatCfg :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpAct : ComputableInPolyTime (fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct => p.2)
      (encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct) encFlatOracleAct :=
    ComputableInPolyTime.snd _ _
  have hs := encFlatSimPar_s_polyTime hpPar
  have hww := encFlatOracleAct_workWrites_polyTime hpAct
  have hwm := encFlatOracleAct_workMoves_polyTime hpAct
  have hok := encFlatCatCfg_ok_polyTime hpCfg
  have hwp := encFlatCatCfg_workPos_polyTime hpCfg
  have hpr := encFlatCatCfg_workPres_polyTime hpCfg
  have hvl := encFlatCatCfg_workVal_polyTime hpCfg
  exact (hs.prod (hww.prod hwm)).prod ((hok.prod hwp).prod (hpr.prod hvl))

private theorem computableInPolyTime_applyAllWork_step (k : ℕ) :
    ComputableInPolyTime
      (fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct =>
        applyAllWork k p.1.1.s p.2.workWrites p.2.workMoves
          ((p.1.2.ok, p.1.2.workPos), (p.1.2.workPres, p.1.2.workVal)))
      (encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct)
      (encPair (encPair encBool (encList encUnary)) (encPair encBits encBits)) := by
  simpa only [Function.comp_def] using
    (computableInPolyTime_applyAllWork k).comp computableInPolyTime_applyAllWork_args

/-- `applyFlatStepAct` is computable in polynomial time. -/
theorem computableInPolyTime_applyFlatStepAct (k : ℕ) :
    ComputableInPolyTime
      (fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct => applyFlatStepAct k p.1.1 p.1.2 p.2)
      (encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct) encFlatCatCfg := by
  let encDom := encPair (encPair encFlatSimPar encFlatCatCfg) encFlatOracleAct
  have hComp : ComputableInPolyTime
      ((fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
          ((Bool × List ℕ) × (List Bool × List Bool)) =>
        applyFlatStepActWithWRes p.1.1.1 p.1.1.2 p.1.2 p.2) ∘
        fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct =>
          (p, applyAllWork k p.1.1.s p.2.workWrites p.2.workMoves
            ((p.1.2.ok, p.1.2.workPos), (p.1.2.workPres, p.1.2.workVal))))
      encDom encFlatCatCfg :=
    computableInPolyTime_applyFlatStepActWithWRes.comp
      ((ComputableInPolyTime.id' (encIn := encDom)).prod
        (computableInPolyTime_applyAllWork_step k))
  have hEq : ((fun p : ((FlatSimPar × FlatCatCfg) × FlatOracleAct) ×
        ((Bool × List ℕ) × (List Bool × List Bool)) =>
      applyFlatStepActWithWRes p.1.1.1 p.1.1.2 p.1.2 p.2) ∘
      fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct =>
        (p, applyAllWork k p.1.1.s p.2.workWrites p.2.workMoves
          ((p.1.2.ok, p.1.2.workPos), (p.1.2.workPres, p.1.2.workVal)))) =
      fun p : (FlatSimPar × FlatCatCfg) × FlatOracleAct =>
        applyFlatStepAct k p.1.1 p.1.2 p.2 :=
    funext fun p => (applyFlatStepAct_eq_withWRes k p.1.1 p.1.2 p.2).symm
  exact hEq ▸ hComp

/-- `flatDetStep` is computable in polynomial time. -/
theorem computableInPolyTime_flatDetStep (k : ℕ) (trTable : List FlatOracleAct) :
    ComputableInPolyTime (fun p : FlatSimPar × FlatCatCfg => flatDetStep k trTable p.1 p.2)
      (encPair encFlatSimPar encFlatCatCfg) encFlatCatCfg := by
  simp_rw [flatDetStep_eq]
  have hstep := (computableInPolyTime_applyFlatStepAct k).comp
    (ComputableInPolyTime.id'.prod (computableInPolyTime_flatLookupAct k trTable))
  fun_prop

/-- `flatOracleStepProg` is strict oracle PPT. -/
theorem isOraclePPTOn_flatOracleStepProg (k : ℕ) (trTable : List FlatOracleAct) :
    IsOraclePPTOn (encPair encFlatSimPar encFlatCatCfg) encFlatCatCfg
      (fun p => OracleComp.interpret ProbOracleComp.query
        (flatOracleStepProg k trTable p.1 p.2)) := by
  have hact := computableInPolyTime_flatLookupAct k trTable
  have hstep := (computableInPolyTime_applyFlatStepAct k).comp
    (ComputableInPolyTime.id'.prod hact)
  have hq : IsOraclePPTOn (encPair encFlatSimPar encFlatCatCfg) encFlatCatCfg
      (fun p =>
        (fun b => { p.2 with
          st := some (if b then (flatLookupAct k trTable p.1 p.2).nextYes
            else (flatLookupAct k trTable p.1 p.2).nextNo),
          qBuf := [] }) <$>
        OracleComp.interpret ProbOracleComp.query (queryBit p.2.qBuf)) := by
    refine (isOraclePPTOn_queryBit (by fun_prop :
      ComputableInPolyTime (fun p : FlatSimPar × FlatCatCfg => p.2.qBuf)
        (encPair encFlatSimPar encFlatCatCfg) encBits)).map_with ?_
    have hact1 := hact.comp (ComputableInPolyTime.fst (encPair encFlatSimPar encFlatCatCfg) encBool)
    fun_prop
  have hinner : IsOraclePPTOn (encPair encFlatSimPar encFlatCatCfg) encFlatCatCfg
      (fun p => if (flatLookupAct k trTable p.1 p.2).isQuery then
        (fun b => { p.2 with
          st := some (if b then (flatLookupAct k trTable p.1 p.2).nextYes
            else (flatLookupAct k trTable p.1 p.2).nextNo),
          qBuf := [] }) <$>
        OracleComp.interpret ProbOracleComp.query (queryBit p.2.qBuf)
      else pure (applyFlatStepAct k p.1 p.2 (flatLookupAct k trTable p.1 p.2))) :=
    IsOraclePPTOn.cond (by fun_prop) hq hstep.isOraclePPTOn
  have houter := IsOraclePPTOn.cond
    (by fun_prop : ComputableInPolyTime (fun p : FlatSimPar × FlatCatCfg => p.2.ok && p.2.st.isSome)
      (encPair encFlatSimPar encFlatCatCfg) encBool)
    hinner (ComputableInPolyTime.snd encFlatSimPar encFlatCatCfg).isOraclePPTOn
  refine houter.congr fun p State oracle s => ?_
  congr 1
  rw [flatOracleStepProg_eq]
  by_cases h1 : (p.2.ok && p.2.st.isSome) = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (flatLookupAct k trTable p.1 p.2).isQuery = true
    · simp only [h2, ↓reduceIte, OracleComp.interpret_map]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]

end FlatSimPolyTime

/-! ### 2. Size Invariant and Exact Simulation Faithfulness -/

section FlatSimFaithfulness

/-- Structural size invariant preserved by every flat simulation step (even when `ok = false`). -/
@[expose] def FlatInv (k maxSt catLen : ℕ) (par : FlatSimPar) (i : ℕ) (cfg : FlatCatCfg) : Prop :=
  (∀ q, cfg.st = some q → q ≤ maxSt) ∧
  cfg.inPos ≤ par.inp.length + 1 ∧
  cfg.catPos ≤ catLen + 1 ∧
  cfg.catTape.length = catLen ∧
  cfg.workPos.length = k ∧
  (∀ p ∈ cfg.workPos, p ≤ 2 * par.s) ∧
  cfg.workPres.length = k * (2 * par.s + 1) ∧
  cfg.workVal.length = k * (2 * par.s + 1) ∧
  cfg.out.length ≤ par.outCap ∧
  cfg.qBuf.length ≤ i

/-- Bound on `(encFlatCatCfg cfg).length` under `FlatInv`. -/
theorem length_encFlatCatCfg_le_of_inv {k maxSt catLen i : ℕ} {par : FlatSimPar} {cfg : FlatCatCfg}
    (h : FlatInv k maxSt catLen par i cfg) :
    (encFlatCatCfg cfg).length ≤
      2 * (maxSt + par.inp.length + catLen + k * (2 * par.s + 1) + par.outCap + i) * 6 + 60 := by
  obtain ⟨hst, hin, hcp, hct, hwp_len, hwp_le, hpres, hval, hout, hq⟩ := h
  have hst_len : (encOption encUnary cfg.st).length ≤ maxSt + 2 := by
    cases hst' : cfg.st with
    | none => simp
    | some q =>
      have := hst q hst'
      simp [encOption, encUnary_apply]; omega
  have hwp_enc : (encList encUnary cfg.workPos).length ≤ k * (4 * par.s + 1) := by
    have h1 := length_encList_le encUnary cfg.workPos (b := 2 * par.s) fun p hp => by
      simpa [encUnary_apply] using hwp_le p hp
    rw [hwp_len] at h1
    have h4 : 2 * (2 * par.s) + 1 = 4 * par.s + 1 := by ring
    simpa [h4] using h1
  simp only [encFlatCatCfg_apply, encFlatCatCfgFields, length_encPair, encBool_apply,
    encUnary_apply, encBits_apply, List.length_replicate, List.length_singleton]
  have h4s : k * (4 * par.s + 1) ≤ 2 * (k * (2 * par.s + 1)) := by
    have : 4 * par.s + 1 ≤ 2 * (2 * par.s + 1) := by omega
    calc k * (4 * par.s + 1) ≤ k * (2 * (2 * par.s + 1)) := Nat.mul_le_mul_left k this
      _ = 2 * (k * (2 * par.s + 1)) := by ring
  omega

private theorem applyOneWork_inv {k s i : ℕ} {wOpt : Option (Option Bool)} {mv : ℕ}
    {st : (Bool × List ℕ) × (List Bool × List Bool)}
    (hlen : st.1.2.length = k) (hle : ∀ p ∈ st.1.2, p ≤ 2 * s)
    (hpres : st.2.1.length = k * (2 * s + 1)) (hval : st.2.2.length = k * (2 * s + 1)) :
    let res := applyOneWork s i wOpt mv st
    res.1.2.length = k ∧ (∀ p ∈ res.1.2, p ≤ 2 * s) ∧
    res.2.1.length = k * (2 * s + 1) ∧ res.2.2.length = k * (2 * s + 1) := by
  rw [applyOneWork_eq]
  dsimp only
  have hp_le : st.1.2.getD i 0 ≤ 2 * s := by
    by_cases hi : i < st.1.2.length
    · rw [list_getD_of_lt _ _ _ hi]; exact hle _ (List.getElem_mem hi)
    · rw [list_getD_of_ge _ _ _ (by omega)]; exact Nat.zero_le _
  have hp'_le : (if mv == 0 then
        if st.1.2.getD i 0 == 0 then (false, 0) else (st.1.1, st.1.2.getD i 0 - 1)
      else if mv == 2 then
        if st.1.2.getD i 0 < 2 * s then (st.1.1, st.1.2.getD i 0 + 1) else (false, 2 * s)
      else (st.1.1, st.1.2.getD i 0)).2 ≤ 2 * s := by
    split_ifs <;> dsimp only <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hi : i < st.1.2.length
    · simp only [hi, ↓reduceIte, List.length_append, List.length_take, List.length_singleton,
        List.length_drop]
      omega
    · simp only [hi, ↓reduceIte]; exact hlen
  · intro p hp
    by_cases hi : i < st.1.2.length
    · simp only [hi, ↓reduceIte, List.mem_append, List.mem_singleton] at hp
      rcases hp with (h1 | rfl) | h2
      · exact hle p (List.mem_of_mem_take h1)
      · exact hp'_le
      · exact hle p (List.mem_of_mem_drop h2)
    · simp only [hi, ↓reduceIte] at hp; exact hle p hp
  · cases wOpt with
    | none => exact hpres
    | some o => cases o <;> simp [length_bitsSet, hpres]
  · cases wOpt with
    | none => exact hval
    | some o => cases o <;> simp [length_bitsSet, hval]

theorem flatInv_init {k q₀ maxSt catLen : ℕ} {par : FlatSimPar} {catTape : List Bool}
    (hq : q₀ ≤ maxSt) (hc : catTape.length = catLen) :
    FlatInv k maxSt catLen par 0 (flatInitCfg k q₀ par.s catTape) := by
  refine ⟨fun q h => by cases h; exact hq, by simp [flatInitCfg_eq], by simp [flatInitCfg_eq], hc,
    by simp [flatInitCfg_eq], fun p hp => by
      simp only [flatInitCfg_eq, List.mem_replicate] at hp; omega,
    by simp [flatInitCfg_eq], by simp [flatInitCfg_eq], by simp [flatInitCfg_eq],
      by simp [flatInitCfg_eq]⟩

private theorem flatInv_applyFlatStepAct {k maxSt catLen i : ℕ} {par : FlatSimPar}
    {cfg : FlatCatCfg} {act : FlatOracleAct}
    (hact : ∀ q, act.nextState = some q → q ≤ maxSt)
    (h : FlatInv k maxSt catLen par i cfg) :
    FlatInv k maxSt catLen par (i + 1) (applyFlatStepAct k par cfg act) := by
  obtain ⟨hst, hin, hcp, hct, hwp_len, hwp_le, hpres, hval, hout, hq⟩ := h
  have hall : ∀ (l : List ℕ) (st : (Bool × List ℕ) × (List Bool × List Bool)),
      st.1.2.length = k ∧ (∀ p ∈ st.1.2, p ≤ 2 * par.s) ∧
      st.2.1.length = k * (2 * par.s + 1) ∧ st.2.2.length = k * (2 * par.s + 1) →
      let res := l.foldl (fun acc j =>
        applyOneWork par.s j (act.workWrites.getD j none) (act.workMoves.getD j 1) acc) st
      res.1.2.length = k ∧ (∀ p ∈ res.1.2, p ≤ 2 * par.s) ∧
      res.2.1.length = k * (2 * par.s + 1) ∧ res.2.2.length = k * (2 * par.s + 1) := by
    intro l
    induction l with
    | nil => intro st hst'; exact hst'
    | cons j l ih =>
      intro st hst'
      exact ih _ (applyOneWork_inv hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2)
  have hw := hall (List.range k) ((cfg.ok, cfg.workPos), (cfg.workPres, cfg.workVal))
    ⟨hwp_len, hwp_le, hpres, hval⟩
  refine ⟨hact, ?_, ?_, ?_, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, ?_, ?_⟩
  · rw [applyFlatStepAct_eq, moveClamped_eq]; dsimp only; split_ifs <;> omega
  · rw [applyFlatStepAct_eq]; dsimp only; rw [moveClamped_eq, hct]; split_ifs <;> omega
  · rw [applyFlatStepAct_eq]; dsimp only
    cases act.catWrite with
    | none => exact hct
    | some b => split_ifs <;> simp [length_bitsSet, hct]
  · rw [applyFlatStepAct_eq]; dsimp only
    cases act.outWrite with
    | none => exact hout
    | some b => split_ifs with hlt <;> simp <;> omega
  · rw [applyFlatStepAct_eq]; dsimp only
    cases act.qWrite with
    | none => simp; omega
    | some b => simp; omega

theorem flatInv_step_oracle {k nQ catLen i : ℕ} (hnQ : 0 < nQ)
    (M : CatalyticOracleTM k (Fin nQ)) {par : FlatSimPar} {cfg next : FlatCatCfg}
    (h : FlatInv k nQ catLen par i cfg)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query
        (flatOracleStepProg k (trTableOf hnQ M) par cfg))) :
    FlatInv k nQ catLen par (i + 1) next := by
  have hact_le : ∀ a ∈ trTableOf hnQ M,
      (∀ q, a.nextState = some q → q ≤ nQ) ∧ a.nextNo ≤ nQ ∧ a.nextYes ≤ nQ := by
    intro a ha
    simp only [trTableOf_eq, List.mem_map, List.mem_range] at ha
    obtain ⟨idx, -, rfl⟩ := ha
    cases htr : M.tr _ _ _ _ with
    | query nN nY =>
      simp only [flatActionOf_query, reduceCtorEq, false_implies, implies_true, true_and]
      exact ⟨nN.isLt.le, nY.isLt.le⟩
    | step act qb =>
      simp only [flatActionOf_step, Option.map_eq_some_iff]
      refine ⟨fun q hq => ?_, Nat.zero_le _, Nat.zero_le _⟩
      obtain ⟨q', -, rfl⟩ := hq
      exact q'.isLt.le
  have hact_cur : (∀ q, (flatLookupAct k (trTableOf hnQ M) par cfg).nextState = some q → q ≤ nQ) ∧
      (flatLookupAct k (trTableOf hnQ M) par cfg).nextNo ≤ nQ ∧
      (flatLookupAct k (trTableOf hnQ M) par cfg).nextYes ≤ nQ := by
    rw [flatLookupAct_eq]
    by_cases hlt : trKeyCode k (cfg.st.getD 0) (readClamped par.inp cfg.inPos)
        ((List.range k).map (flatReadWork par.s cfg)) (readClamped cfg.catTape cfg.catPos) <
        (trTableOf hnQ M).length
    · rw [list_getD_of_lt _ _ _ hlt]; exact hact_le _ (List.getElem_mem hlt)
    · rw [list_getD_of_ge _ _ _ (by omega)]
      simp [defaultFlatAct_eq]
  rw [flatOracleStepProg_eq] at hnext
  by_cases hrun : (cfg.ok && cfg.st.isSome) = true
  · simp only [hrun, ↓reduceIte] at hnext
    by_cases hq : (flatLookupAct k (trTableOf hnQ M) par cfg).isQuery = true
    · simp only [hq, ↓reduceIte, OracleComp.interpret_map] at hnext
      obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      refine ⟨fun q hst => ?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, by simp⟩
      cases hst
      cases b <;> [exact hact_cur.2.1; exact hact_cur.2.2]
    · simp only [hq] at hnext
      have heq : next = applyFlatStepAct k par cfg (flatLookupAct k (trTableOf hnQ M) par cfg) := by
        simpa [OracleComp.support] using hnext
      subst heq
      exact flatInv_applyFlatStepAct hact_cur.1 h
  · simp only [hrun] at hnext
    have heq : next = cfg := by simpa [OracleComp.support] using hnext
    subst heq
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.trans (Nat.le_succ i)⟩

theorem flatInv_step_det {k nQ catLen i : ℕ} (hnQ : 0 < nQ) (M : CatalyticTM k (Fin nQ))
    {par : FlatSimPar} {cfg : FlatCatCfg} (h : FlatInv k nQ catLen par i cfg) :
    FlatInv k nQ catLen par (i + 1)
      (flatDetStep k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M)) par cfg) := by
  have hact_cur : ∀ q,
      (flatLookupAct k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M)) par cfg).nextState =
        some q → q ≤ nQ := by
    rw [flatLookupAct_eq]
    by_cases hlt : trKeyCode k (cfg.st.getD 0) (readClamped par.inp cfg.inPos)
        ((List.range k).map (flatReadWork par.s cfg)) (readClamped cfg.catTape cfg.catPos) <
        (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M)).length
    · rw [list_getD_of_lt _ _ _ hlt]
      have hmem : (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M))[trKeyCode k (cfg.st.getD 0)
          (readClamped par.inp cfg.inPos) ((List.range k).map (flatReadWork par.s cfg))
          (readClamped cfg.catTape cfg.catPos)]'hlt ∈
          (List.range (nQ * 3 ^ (k + 2))).map (fun idx => flatActionOf
            ((CatalyticOracleTM.liftCatalytic M).tr
              ⟨idx / 3 / 3 ^ k / 3 % nQ, Nat.mod_lt _ hnQ⟩
              (natToOptBool (idx / 3 / 3 ^ k % 3))
              (decodeWorkSyms k (idx / 3 % 3 ^ k))
              (natToOptBool (idx % 3)))) := List.getElem_mem hlt
      obtain ⟨_, -, heq⟩ := List.mem_map.mp hmem
      rw [← heq]
      simp only [CatalyticOracleTM.liftCatalytic_eq, flatActionOf_step, Option.map_eq_some_iff]
      rintro q ⟨q', -, rfl⟩; exact q'.isLt.le
    · rw [list_getD_of_ge _ _ _ (by omega)]
      simp [defaultFlatAct_eq]
  rw [flatDetStep_eq]
  split_ifs
  · exact flatInv_applyFlatStepAct hact_cur h
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.trans (Nat.le_succ i)⟩

/-- Exact correspondence relation between a `FlatCatCfg` and a native `CatalyticOracleCfg`. -/
@[expose] def FlatMatches {k nQ catLen : ℕ} {inp : List Bool} (s : ℕ)
    (flat : FlatCatCfg) (cfg : CatalyticOracleCfg k (Fin nQ) inp catLen) : Prop :=
  flat.ok = true ∧
  flat.st = cfg.base.tapes.state.map Fin.val ∧
  flat.inPos = cfg.base.tapes.inputPos.val ∧
  flat.catPos = cfg.base.catPos.val ∧
  flat.catTape = List.ofFn cfg.base.catTape ∧
  flat.workPos.length = k ∧
  (∀ i : Fin k, (flat.workPos.getD i.val 0 : ℤ) - (s : ℤ) = cfg.base.tapes.workTapePos i ∧
    flat.workPos.getD i.val 0 ≤ 2 * s) ∧
  flat.workPres.length = k * (2 * s + 1) ∧
  flat.workVal.length = k * (2 * s + 1) ∧
  (∀ (i : Fin k) (p : Fin (2 * s + 1)),
    (if flat.workPres.getD (i.val * (2 * s + 1) + p.val) false
     then some (flat.workVal.getD (i.val * (2 * s + 1) + p.val) false) else none) =
      cfg.base.tapes.workTapes i ((p.val : ℤ) - (s : ℤ))) ∧
  flat.out = cfg.base.tapes.output ∧
  flat.qBuf = cfg.queryBuf

theorem flatMatches_init {k nQ catLen : ℕ} (M : CatalyticOracleTM k (Fin nQ))
    (inp : List Bool) (τ : Fin catLen → Bool) (s : ℕ) :
    FlatMatches s (flatInitCfg k M.q₀.val s (List.ofFn τ)) (M.initCfg inp τ) := by
  have hin1 : (1 : Fin (inp.length + 2)).val = 1 :=
    Nat.mod_eq_of_lt (show 1 < inp.length + 2 by omega)
  refine ⟨rfl, rfl, hin1.symm, rfl, rfl, by simp [flatInitCfg_eq], fun i => ?_,
    by simp [flatInitCfg_eq], by simp [flatInitCfg_eq], fun i p => ?_, rfl, rfl⟩
  · simp [flatInitCfg_eq, CatalyticOracleTM.initCfg_eq, CatalyticOracleCfg.init_eq,
      CatalyticCfg.init_eq, Cfg.init, List.getD_eq_getElem?_getD, i.isLt]
    omega
  · have hidx : i.val * (2 * s + 1) + p.val < k * (2 * s + 1) := by
      have h1 := Nat.mul_le_mul_right (2 * s + 1) i.isLt
      rw [Nat.succ_mul] at h1; omega
    simp [flatInitCfg_eq, CatalyticOracleTM.initCfg_eq, CatalyticOracleCfg.init_eq,
      CatalyticCfg.init_eq, Cfg.init, List.getD_eq_getElem?_getD, hidx]

private theorem readClamped_input {m : ℕ} {State : Type*} {inp : List Bool}
    (c : Turing.Cfg m Bool State inp) :
    readClamped inp c.inputPos.val = c.inputSymbol := by
  rw [readClamped_eq]; unfold Cfg.inputSymbol
  have hlt := c.inputPos.isLt
  by_cases h0 : c.inputPos.val = 0
  · have h0' : c.inputPos = 0 := Fin.ext h0
    simp [h0']
  · have h0' : c.inputPos ≠ 0 := fun h => h0 (congrArg Fin.val h)
    by_cases hhi : c.inputPos.val = inp.length + 1
    · simp [h0', hhi]
    · have h1 : ¬ (c.inputPos.val == 0 || inp.length + 1 ≤ c.inputPos.val) := by
        simp; omega
      simp only [h1, h0', hhi, ↓reduceDIte]
      exact List.getElem?_eq_getElem (by omega)

private theorem readClamped_cat {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (c : CatalyticCfg k State inp catLen) :
    readClamped (List.ofFn c.catTape) c.catPos.val = c.catSymbol := by
  rw [readClamped_eq]; dsimp only [CatalyticCfg.catSymbol_eq]
  have hlt := c.catPos.isLt
  by_cases h0 : c.catPos.val = 0
  · simp [h0]
  · by_cases hhi : c.catPos.val = catLen + 1
    · simp [hhi]
    · have h1 : ¬ (c.catPos.val == 0 || (List.ofFn c.catTape).length + 1 ≤ c.catPos.val) := by
        simp only [List.length_ofFn, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      simp only [h1, h0, hhi, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]

private theorem applyAllWork_matches {k nQ catLen : ℕ} {inp : List Bool} {s : ℕ}
    {flat : FlatCatCfg} {cfg : CatalyticOracleCfg k (Fin nQ) inp catLen}
    (hm : FlatMatches s flat cfg) (act : CatalyticAction k (Fin nQ))
    (hnext_fits : ∀ i : Fin k, ((act.apply cfg.base).tapes.workTapePos i).natAbs ≤ s) :
    let res := applyAllWork k s
      (List.ofFn fun i : Fin k => (act.base.workTapes i).1)
      (List.ofFn fun i : Fin k => signToNat (act.base.workTapes i).2)
      ((flat.ok, flat.workPos), (flat.workPres, flat.workVal))
    res.1.1 = true ∧ res.1.2.length = k ∧
    (∀ i : Fin k, (res.1.2.getD i.val 0 : ℤ) - (s : ℤ) =
        (act.apply cfg.base).tapes.workTapePos i ∧ res.1.2.getD i.val 0 ≤ 2 * s) ∧
    res.2.1.length = k * (2 * s + 1) ∧ res.2.2.length = k * (2 * s + 1) ∧
    (∀ (i : Fin k) (p : Fin (2 * s + 1)),
      (if res.2.1.getD (i.val * (2 * s + 1) + p.val) false
       then some (res.2.2.getD (i.val * (2 * s + 1) + p.val) false) else none) =
        (act.apply cfg.base).tapes.workTapes i ((p.val : ℤ) - (s : ℤ))) := by
  let writes := List.ofFn fun i : Fin k => (act.base.workTapes i).1
  let moves := List.ofFn fun i : Fin k => signToNat (act.base.workTapes i).2
  have hloop : ∀ j ≤ k,
      let res := (List.range j).foldl (fun acc r =>
        applyOneWork s r (writes.getD r none) (moves.getD r 1) acc)
        ((flat.ok, flat.workPos), (flat.workPres, flat.workVal))
      res.1.1 = true ∧ res.1.2.length = k ∧
      (∀ i : Fin k,
        (res.1.2.getD i.val 0 : ℤ) - (s : ℤ) =
          (if i.val < j then (act.apply cfg.base).tapes.workTapePos i
           else cfg.base.tapes.workTapePos i) ∧
        res.1.2.getD i.val 0 ≤ 2 * s) ∧
      res.2.1.length = k * (2 * s + 1) ∧ res.2.2.length = k * (2 * s + 1) ∧
      (∀ (i : Fin k) (p : Fin (2 * s + 1)),
        (if res.2.1.getD (i.val * (2 * s + 1) + p.val) false
         then some (res.2.2.getD (i.val * (2 * s + 1) + p.val) false) else none) =
          (if i.val < j then (act.apply cfg.base).tapes.workTapes i
           else cfg.base.tapes.workTapes i) ((p.val : ℤ) - (s : ℤ))) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨hm.1, hm.2.2.2.2.2.1, fun i => by simpa using hm.2.2.2.2.2.2.1 i,
        hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1,
        fun i p => by simpa using hm.2.2.2.2.2.2.2.2.2.1 i p⟩
    | succ j ih =>
      obtain ⟨hok, hlen, hpos, hpres, hval, hcell⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range j).foldl (fun acc r =>
        applyOneWork s r (writes.getD r none) (moves.getD r 1) acc)
        ((flat.ok, flat.workPos), (flat.workPres, flat.workVal))
      have hjlt : j < k := by omega
      let tj : Fin k := ⟨j, hjlt⟩
      have hw_eq : writes.getD j none = (act.base.workTapes tj).1 := by
        rw [list_getD_of_lt _ _ _ (by simp [writes, hjlt])]; simp [writes, tj]
      have hm_eq : moves.getD j 1 = signToNat (act.base.workTapes tj).2 := by
        rw [list_getD_of_lt _ _ _ (by simp [moves, hjlt])]; simp [moves, tj]
      have hpj := hpos tj
      simp only [tj, Nat.lt_irrefl, ↓reduceIte] at hpj
      set pj := st.1.2.getD j 0
      have hidx_lt : j * (2 * s + 1) + pj < k * (2 * s + 1) := by
        have h1 := Nat.mul_le_mul_right (2 * s + 1) hjlt
        rw [Nat.succ_mul] at h1; omega
      have hnext_j := hnext_fits tj
      have hnext_pos : (act.apply cfg.base).tapes.workTapePos tj =
          cfg.base.tapes.workTapePos tj + ((act.base.workTapes tj).2.cast : ℤ) := rfl
      have hokp_spec :
          let okp :=
            if signToNat (act.base.workTapes tj).2 == 0 then
              if pj == 0 then (false, 0) else (st.1.1, pj - 1)
            else if signToNat (act.base.workTapes tj).2 == 2 then
              if pj < 2 * s then (st.1.1, pj + 1) else (false, 2 * s)
            else (st.1.1, pj)
          okp.1 = true ∧ (okp.2 : ℤ) - (s : ℤ) = (act.apply cfg.base).tapes.workTapePos tj ∧
            okp.2 ≤ 2 * s := by
        cases hmv : (act.base.workTapes tj).2 with
        | neg =>
          rw [hmv] at hnext_pos
          have hc : (SignType.neg.cast : ℤ) = -1 := rfl
          rw [hc] at hnext_pos
          rw [hnext_pos, ← hpj.1] at hnext_j
          have hp_pos : pj ≠ 0 := by omega
          simp only [signToNat_neg, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hp_pos, hok, true_and]
          rw [hnext_pos, ← hpj.1]; omega
        | zero =>
          rw [hmv] at hnext_pos
          have hc : (SignType.zero.cast : ℤ) = 0 := rfl
          rw [hc] at hnext_pos
          simp only [signToNat_zero, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hok, true_and]
          rw [hnext_pos, ← hpj.1]; exact ⟨by omega, hpj.2⟩
        | pos =>
          rw [hmv] at hnext_pos
          have hc : (SignType.pos.cast : ℤ) = 1 := rfl
          rw [hc] at hnext_pos
          rw [hnext_pos, ← hpj.1] at hnext_j
          have hp_lt : pj < 2 * s := by omega
          simp only [signToNat_pos, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            hp_lt, hok, true_and]
          rw [hnext_pos, ← hpj.1]; omega
      rw [applyOneWork_eq]; dsimp only
      rw [hw_eq, hm_eq]
      refine ⟨hokp_spec.1, ?_, fun i => ?_, ?_, ?_, fun i p => ?_⟩
      · simp [hlen, hjlt, List.length_take, List.length_drop]; omega
      · have hj_len : j < st.1.2.length := by omega
        simp only [hj_len, ↓reduceIte]
        set okp :=
          if signToNat (act.base.workTapes tj).2 == 0 then
            if pj == 0 then (false, 0) else (st.1.1, pj - 1)
          else if signToNat (act.base.workTapes tj).2 == 2 then
            if pj < 2 * s then (st.1.1, pj + 1) else (false, 2 * s)
          else (st.1.1, pj)
        have hi_lt : i.val < (st.1.2.take j ++ [okp.2] ++ st.1.2.drop (j + 1)).length := by
          simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop,
            hlen]
          have := i.isLt
          omega
        rw [list_getD_of_lt _ _ _ hi_lt]
        by_cases h1 : i.val < j
        · have h1' : i.val < j + 1 := by omega
          rw [List.getElem_append_left (by simp [List.length_take, hlen]; omega),
            List.getElem_append_left (by simp [List.length_take, hlen]; omega), List.getElem_take]
          have hi_old := hpos i
          rw [list_getD_of_lt _ _ _ (by omega : i.val < st.1.2.length)] at hi_old
          simpa [h1, h1'] using hi_old
        · by_cases h2 : i.val = j
          · have heqi : i = tj := Fin.ext h2
            subst heqi
            rw [List.getElem_append_left (by simp [List.length_take, hlen]; omega),
              List.getElem_append_right (by simp [List.length_take, hlen]; omega)]
            simp only [tj, List.length_take, Nat.min_eq_left (by omega : j ≤ st.1.2.length),
              Nat.sub_self, List.getElem_singleton, Nat.lt_succ_self, ↓reduceIte]
            exact ⟨hokp_spec.2.1, hokp_spec.2.2⟩
          · have h2' : ¬ i.val < j + 1 := by omega
            rw [List.getElem_append_right (by simp [List.length_take, hlen]; omega)]
            simp only [List.length_append, List.length_take, List.length_singleton,
              Nat.min_eq_left (by omega : j ≤ st.1.2.length), List.getElem_drop]
            have hi_old := hpos i
            rw [list_getD_of_lt _ _ _ (by omega : i.val < st.1.2.length)] at hi_old
            have hidx_eq : j + 1 + (i.val - (j + 1)) = i.val := by omega
            simpa [hidx_eq, h1, h2'] using hi_old
      · cases (act.base.workTapes tj).1 with
        | none => exact hpres
        | some o => cases o <;> simp [length_bitsSet, hpres]
      · cases (act.base.workTapes tj).1 with
        | none => exact hval
        | some o => cases o <;> simp [length_bitsSet, hval]
      · have hcell_old := hcell i p
        set qidx := i.val * (2 * s + 1) + p.val
        by_cases hip : i = tj ∧ p.val = pj
        · rcases hip with ⟨rfl, hp_eq⟩
          simp only [tj, Nat.lt_succ_self, ↓reduceIte, hp_eq]
          have hwt : (act.apply cfg.base).tapes.workTapes tj ((pj : ℤ) - (s : ℤ)) =
              match (act.base.workTapes tj).1 with
              | none => cfg.base.tapes.workTapes tj ((pj : ℤ) - (s : ℤ))
              | some o => o := by
            simp only [CatalyticAction.apply_eq, Action.apply_workTapes]
            cases (act.base.workTapes tj).1 with
            | none => rfl
            | some o => dsimp only; rw [hpj.1, Function.update_self]
          rw [hwt]
          cases hwo : (act.base.workTapes tj).1 with
          | none => simpa [tj, hp_eq, hwo] using hcell_old
          | some o =>
            have hq_eq : qidx = j * (2 * s + 1) + pj := by simp [qidx, tj, hp_eq]
            cases o with
            | none =>
              dsimp only
              rw [getD_bitsSet st.2.1 _ _ _ _ (by omega : j * (2 * s + 1) + pj < st.2.1.length)]
              simp [hq_eq]
            | some b =>
              dsimp only
              rw [getD_bitsSet st.2.1 _ _ _ _ (by omega : j * (2 * s + 1) + pj < st.2.1.length),
                getD_bitsSet st.2.2 _ _ _ _ (by omega : j * (2 * s + 1) + pj < st.2.2.length)]
              simp [hq_eq]
        · have hqne : qidx ≠ j * (2 * s + 1) + pj := by
            intro heq
            have h1 : qidx / (2 * s + 1) = i.val := by
              dsimp only [qidx]
              rw [mul_comm i.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.isLt, add_zero]
            have h2 : (j * (2 * s + 1) + pj) / (2 * s + 1) = j := by
              rw [mul_comm j, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
            have h3 : qidx % (2 * s + 1) = p.val := by
              dsimp only [qidx]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.isLt]
            have h4 : (j * (2 * s + 1) + pj) % (2 * s + 1) = pj := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            exact hip ⟨Fin.ext (by dsimp only [tj]; rw [← h1, ← h2, heq]),
              by rw [← h3, ← h4, heq]⟩
          have hcell_eq :
              (if (match (act.base.workTapes tj).1 with
                    | none => (st.2.1, st.2.2)
                    | some none => (bitsSet st.2.1 (j * (2 * s + 1) + pj) false, st.2.2)
                    | some (some b) =>
                      (bitsSet st.2.1 (j * (2 * s + 1) + pj) true,
                        bitsSet st.2.2 (j * (2 * s + 1) + pj) b)).1.getD qidx false
               then some ((match (act.base.workTapes tj).1 with
                    | none => (st.2.1, st.2.2)
                    | some none => (bitsSet st.2.1 (j * (2 * s + 1) + pj) false, st.2.2)
                    | some (some b) =>
                      (bitsSet st.2.1 (j * (2 * s + 1) + pj) true,
                        bitsSet st.2.2 (j * (2 * s + 1) + pj) b)).2.getD qidx false)
               else none) =
              (if i.val < j then (act.apply cfg.base).tapes.workTapes i
               else cfg.base.tapes.workTapes i) ((p.val : ℤ) - (s : ℤ)) := by
            rw [← hcell_old]
            cases (act.base.workTapes tj).1 with
            | none => rfl
            | some o =>
              cases o with
              | none =>
                dsimp only
                rw [getD_bitsSet st.2.1 _ _ _ _ (by omega : j * (2 * s + 1) + pj < st.2.1.length)]
                simp [hqne]
              | some b =>
                dsimp only
                rw [getD_bitsSet st.2.1 _ _ _ _ (by omega : j * (2 * s + 1) + pj < st.2.1.length),
                  getD_bitsSet st.2.2 _ _ _ _ (by omega : j * (2 * s + 1) + pj < st.2.2.length)]
                simp [hqne]
          have hcell_rhs :
              (if i.val < j then (act.apply cfg.base).tapes.workTapes i
               else cfg.base.tapes.workTapes i) ((p.val : ℤ) - (s : ℤ)) =
              (if i.val < j + 1 then (act.apply cfg.base).tapes.workTapes i
               else cfg.base.tapes.workTapes i) ((p.val : ℤ) - (s : ℤ)) := by
            by_cases hteq : i = tj
            · subst hteq
              have hp_ne : p.val ≠ pj := fun h => hip ⟨rfl, h⟩
              have hz_ne : (p.val : ℤ) - (s : ℤ) ≠ cfg.base.tapes.workTapePos tj := by
                change (p.val : ℤ) - (s : ℤ) ≠ cfg.base.tapes.workTapePos ⟨j, hjlt⟩
                rw [← hpj.1]; omega
              simp only [tj, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte,
                CatalyticAction.apply_eq, Action.apply_workTapes]
              cases (act.base.workTapes tj).1 with
              | none => rfl
              | some o => dsimp only; exact (Function.update_of_ne hz_ne _ _).symm
            · have hne : i.val ≠ j := fun h => hteq (Fin.ext h)
              have hiff : i.val < j + 1 ↔ i.val < j := by omega
              simp [hiff]
          exact hcell_eq.trans hcell_rhs
  have hfin := hloop k le_rfl
  refine ⟨hfin.1, hfin.2.1, fun i => ?_, hfin.2.2.2.1, hfin.2.2.2.2.1, fun i p => ?_⟩
  · have hi := hfin.2.2.1 i
    simp only [i.isLt, ↓reduceIte] at hi
    exact hi
  · have hip := hfin.2.2.2.2.2 i p
    simp only [i.isLt, ↓reduceIte] at hip
    exact hip

/-- One step of `flatOracleStepProg` against `languageOracle A` faithfully simulates `M.step A`. -/
theorem flatOracleStepProg_matches {k nQ catLen : ℕ} (hnQ : 0 < nQ)
    (A : Set (List Bool)) (M : CatalyticOracleTM k (Fin nQ)) {inp : List Bool} {s outCap : ℕ}
    {flat : FlatCatCfg} {cfg : CatalyticOracleCfg k (Fin nQ) inp catLen}
    (hm : FlatMatches s flat cfg)
    (hnext_fits : ∀ i : Fin k, ((M.step A cfg).base.tapes.workTapePos i).natAbs ≤ s)
    (hnext_out : (M.step A cfg).base.tapes.output.length ≤ outCap) :
    FlatMatches s
      (OracleComp.interpret (m := Id) (languageOracle A)
        (flatOracleStepProg k (trTableOf hnQ M) ⟨inp, s, outCap⟩ flat))
      (M.step A cfg) := by
  classical
  rw [flatOracleStepProg_eq]; dsimp only [CatalyticOracleTM.step_eq]
  cases hq : cfg.base.tapes.state with
  | none =>
    have hst : flat.st = none := by rw [hm.2.1, hq]; rfl
    simp only [hm.1, hst, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure]
    exact hm
  | some q =>
    have hst : flat.st = some q.val := by rw [hm.2.1, hq]; rfl
    have hinSym : readClamped inp flat.inPos = cfg.base.tapes.inputSymbol := by
      rw [hm.2.2.1]; exact readClamped_input cfg.base.tapes
    have hcatSym : readClamped flat.catTape flat.catPos = cfg.base.catSymbol := by
      rw [hm.2.2.2.1, hm.2.2.2.2.1]; exact readClamped_cat cfg.base
    have hworkSyms : (List.range k).map (flatReadWork s flat) =
        List.ofFn cfg.base.tapes.workTapeSymbols := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, flatReadWork_eq]
      let ti : Fin k := ⟨i, hi⟩
      have hp := hm.2.2.2.2.2.2.1 ti
      dsimp only [ti] at hp
      have hc := hm.2.2.2.2.2.2.2.2.2.1 ti ⟨flat.workPos.getD i 0, by omega⟩
      dsimp only at hc
      rw [hp.1] at hc
      exact hc
    have hlook : flatLookupAct k (trTableOf hnQ M) ⟨inp, s, outCap⟩ flat =
        flatActionOf (M.tr q cfg.base.tapes.inputSymbol cfg.base.tapes.workTapeSymbols
          cfg.base.catSymbol) := by
      rw [flatLookupAct_eq]
      simp only [hst, Option.getD_some, hinSym, hworkSyms, hcatSym]
      exact trTableOf_getD hnQ M q _ _ _
    simp only [hm.1, hst, Option.isSome_some, Bool.and_true, ↓reduceIte, hlook]
    cases htr : M.tr q cfg.base.tapes.inputSymbol cfg.base.tapes.workTapeSymbols
        cfg.base.catSymbol with
    | query nextNo nextYes =>
      simp only [flatActionOf_query, ↓reduceIte, OracleComp.interpret_map, interpret_queryBit,
        hm.2.2.2.2.2.2.2.2.2.2.2]
      change FlatMatches s
        { flat with
          ok := true,
          st := some (if decide (cfg.queryBuf ∈ A) then nextYes.val else nextNo.val),
          qBuf := [] } _
      refine ⟨rfl, ?_, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
      by_cases hmem : cfg.queryBuf ∈ A <;> simp [hmem]
    | step act qb =>
      simp only [flatActionOf_step, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
      change FlatMatches s
        (applyFlatStepAct k ⟨inp, s, outCap⟩ flat (flatActionOf (.step act qb))) _
      have hnf : ∀ i : Fin k, ((act.apply cfg.base).tapes.workTapePos i).natAbs ≤ s := by
        intro i
        have := hnext_fits i
        dsimp only [CatalyticOracleTM.step_eq] at this
        simp only [hq, htr] at this
        exact this
      have hno : (act.apply cfg.base).tapes.output.length ≤ outCap := by
        have := hnext_out
        dsimp only [CatalyticOracleTM.step_eq] at this
        simp only [hq, htr] at this
        exact this
      have hw := applyAllWork_matches hm act hnf
      rw [applyFlatStepAct_eq, flatActionOf_step]
      dsimp only
      have hout_eq :
          (match act.base.output with
           | none => (true, flat.out)
           | some b =>
             if flat.out.length < outCap then (true, flat.out ++ [b]) else (false, flat.out)) =
          (true, (act.apply cfg.base).tapes.output) := by
        cases hbo : act.base.output with
        | none =>
          simp [CatalyticAction.apply_eq, Action.apply, hbo, hm.2.2.2.2.2.2.2.2.2.2.1]
        | some b =>
          have hlt : flat.out.length < outCap := by
            simp only [CatalyticAction.apply_eq, Action.apply, hbo, List.length_append] at hno
            rw [hm.2.2.2.2.2.2.2.2.2.2.1]; simp at hno; omega
          rw [hm.2.2.2.2.2.2.2.2.2.2.1] at hlt
          simp only [CatalyticAction.apply_eq, Action.apply, hbo, Option.toList_some,
            hm.2.2.2.2.2.2.2.2.2.2.1, hlt, ↓reduceIte]
      change FlatMatches s _ _
      rw [hw.1]
      refine ⟨?_, rfl, ?_, ?_, ?_, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2,
        ?_, ?_⟩
      · exact congrArg Prod.fst hout_eq
      · rw [hm.2.2.1]; exact moveClamped_eq_moveInputPos cfg.base.tapes.inputPos act.base.inputTape
      · rw [hm.2.2.2.1, hm.2.2.2.2.1, List.length_ofFn]
        exact moveClamped_eq_moveInputPos cfg.base.catPos act.catMove
      · dsimp only [CatalyticAction.apply_eq]
        rw [hm.2.2.2.1, hm.2.2.2.2.1]
        cases hcw : act.catWrite with
        | none => rfl
        | some b =>
          by_cases h0 : cfg.base.catPos.val = 0
          · simp [h0]
          · by_cases hhi : cfg.base.catPos.val = catLen + 1
            · simp [hhi, List.length_ofFn]
            · have hlt : cfg.base.catPos.val < catLen + 1 := by
                have := cfg.base.catPos.isLt; omega
              have hcond : ¬ (cfg.base.catPos.val == 0 ||
                  (List.ofFn cfg.base.catTape).length + 1 ≤ cfg.base.catPos.val) := by
                simp only [List.length_ofFn, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
                omega
              simp only [hcond, h0, hhi, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
              refine List.ext_getElem (by rw [length_bitsSet, List.length_ofFn, List.length_ofFn])
                fun idx h1 h2 => ?_
              rw [List.length_ofFn] at h2
              have hgd := getD_bitsSet (List.ofFn cfg.base.catTape) (cfg.base.catPos.val - 1) idx b
                false (by rw [List.length_ofFn]; omega)
              rw [list_getD_of_lt _ _ _ h1,
                list_getD_of_lt _ _ _ (by rw [List.length_ofFn]; exact h2)] at hgd
              rw [hgd, List.getElem_ofFn, List.getElem_ofFn]
              by_cases he : idx = cfg.base.catPos.val - 1
              · simp [he]
              · have hne : (⟨idx, h2⟩ : Fin catLen) ≠ ⟨cfg.base.catPos.val - 1, by omega⟩ :=
                  fun h => he (congrArg Fin.val h)
                simp [he, hne]
      · exact congrArg Prod.snd hout_eq
      · rw [hm.2.2.2.2.2.2.2.2.2.2.2]
        cases qb <;> simp

private theorem interpret_id_iterate_eq {ι State : Type} {spec : OracleSpec.{0, 0} ι}
    (handler : (q : ι) → spec q) (n : ℕ) (step : State → OracleComp spec State) (x : State) :
    OracleComp.interpret (m := Id) handler (OracleComp.iterate n step x) =
      (fun st => OracleComp.interpret (m := Id) handler (step st))^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.interpret_bind, Function.iterate_succ_apply]
    exact ih _

/-- Multi-step oracle simulation faithfulness: `T` iterations of `flatOracleStepProg` against
`languageOracle A` faithfully match `M.run A inp τ T` whenever the run stays within work space `s`
and output cap `outCap`. -/
theorem flatOracle_iterate_matches {k nQ catLen : ℕ} (hnQ : 0 < nQ)
    (A : Set (List Bool)) (M : CatalyticOracleTM k (Fin nQ)) (inp : List Bool)
    (τ : Fin catLen → Bool) {s outCap T : ℕ}
    (hws : M.workSpace A (M.initCfg inp τ) T ≤ s)
    (hout : (M.run A inp τ T).base.tapes.output.length ≤ outCap) :
    FlatMatches s
      (OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate T (flatOracleStepProg k (trTableOf hnQ M) ⟨inp, s, outCap⟩)
          (flatInitCfg k M.q₀.val s (List.ofFn τ))))
      (M.run A inp τ T) := by
  have hout_le : ∀ j ≤ T, (M.run A inp τ j).base.tapes.output.length ≤ outCap := by
    have hmono : ∀ a b, a ≤ b →
        (M.run A inp τ a).base.tapes.output.length ≤
          (M.run A inp τ b).base.tapes.output.length := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        refine (ih (Nat.le_add_right a d)).trans ?_
        dsimp only [CatalyticOracleTM.run_eq]
        rw [← Nat.add_assoc, CatalyticOracleTM.runFrom_succ]
        dsimp only [CatalyticOracleTM.step_eq]
        cases hst : (M.runFrom A (M.initCfg inp τ) (a + d)).base.tapes.state with
        | none => simp
        | some q =>
          cases htr : M.tr q (M.runFrom A (M.initCfg inp τ) (a + d)).base.tapes.inputSymbol
              (M.runFrom A (M.initCfg inp τ) (a + d)).base.tapes.workTapeSymbols
              (M.runFrom A (M.initCfg inp τ) (a + d)).base.catSymbol with
          | query _ _ => simp [htr]
          | step act _ =>
            simp only [htr, CatalyticAction.apply_eq, Action.apply]
            cases act.base.output <;> simp
    intro j hj
    exact (hmono j T hj).trans hout
  have hind : ∀ j ≤ T, FlatMatches s
      (OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate j (flatOracleStepProg k (trTableOf hnQ M) ⟨inp, s, outCap⟩)
          (flatInitCfg k M.q₀.val s (List.ofFn τ))))
      (M.run A inp τ j) := by
    intro j hj
    rw [interpret_id_iterate_eq]
    induction j with
    | zero => exact flatMatches_init M inp τ s
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [CatalyticOracleTM.run_eq]
      rw [CatalyticOracleTM.runFrom_succ]
      exact flatOracleStepProg_matches hnQ A M (ih (by omega))
        (fun i => by
          simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_succ, Cfg.storage] using
            (M.storage_fitsIn A τ hws hj).pos_le i)
        (by
          simpa [CatalyticOracleTM.run_eq, CatalyticOracleTM.runFrom_succ] using hout_le (j + 1) hj)
  exact hind T le_rfl

/-- Multi-step deterministic simulation faithfulness for oracle-free `CatalyticTM`. -/
theorem flatDet_iterate_matches {k nQ catLen : ℕ} (hnQ : 0 < nQ)
    (M : CatalyticTM k (Fin nQ)) (inp : List Bool) (τ : Fin catLen → Bool) {s outCap T : ℕ}
    (hws : M.workSpace (M.initCfg inp τ) T ≤ s)
    (hout : (M.run inp τ T).tapes.output.length ≤ outCap) :
    FlatMatches s
      ((flatDetStep k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M)) ⟨inp, s, outCap⟩)^[T]
        (flatInitCfg k M.q₀.val s (List.ofFn τ)))
      ⟨M.run inp τ T, []⟩ := by
  have heq_step : ∀ flat : FlatCatCfg,
      OracleComp.interpret (m := Id) (languageOracle ∅)
        (flatOracleStepProg k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M))
          ⟨inp, s, outCap⟩ flat) =
      flatDetStep k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M)) ⟨inp, s, outCap⟩ flat := by
    intro flat
    rw [flatOracleStepProg_eq, flatDetStep_eq]
    by_cases h1 : (flat.ok && flat.st.isSome) = true
    · simp only [h1, ↓reduceIte]
      have hnotq : (flatLookupAct k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M))
          ⟨inp, s, outCap⟩ flat).isQuery = false := by
        rw [flatLookupAct_eq]
        dsimp only
        by_cases hlt : trKeyCode k (flat.st.getD 0) (readClamped inp flat.inPos)
            ((List.range k).map (flatReadWork s flat)) (readClamped flat.catTape flat.catPos) <
            (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M)).length
        · rw [list_getD_of_lt _ _ _ hlt]
          have hmem : (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M))[trKeyCode k
              (flat.st.getD 0) (readClamped inp flat.inPos)
              ((List.range k).map (flatReadWork s flat))
              (readClamped flat.catTape flat.catPos)]'hlt ∈
              (List.range (nQ * 3 ^ (k + 2))).map (fun idx => flatActionOf
                ((CatalyticOracleTM.liftCatalytic M).tr
                  ⟨idx / 3 / 3 ^ k / 3 % nQ, Nat.mod_lt _ hnQ⟩
                  (natToOptBool (idx / 3 / 3 ^ k % 3))
                  (decodeWorkSyms k (idx / 3 % 3 ^ k))
                  (natToOptBool (idx % 3)))) := List.getElem_mem hlt
          obtain ⟨_, -, hact⟩ := List.mem_map.mp hmem
          rw [← hact]; rfl
        · rw [list_getD_of_ge _ _ _ (by omega)]; rfl
      simp only [hnotq, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
      rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure]
      rfl
  have hrun_eq : (CatalyticOracleTM.liftCatalytic M).run ∅ inp τ T = ⟨M.run inp τ T, []⟩ := by
    dsimp only [CatalyticOracleTM.run_eq, CatalyticTM.run_eq]
    exact CatalyticOracleTM.runFrom_liftCatalytic ∅ M (M.initCfg inp τ) [] T
  have hws_eq : (CatalyticOracleTM.liftCatalytic M).workSpace ∅
      ((CatalyticOracleTM.liftCatalytic M).initCfg inp τ) T =
      M.workSpace (M.initCfg inp τ) T := by
    refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
    simp [CatalyticOracleTM.visitedByTape_eq, CatalyticTM.visitedByTape_eq,
      show ∀ j, (CatalyticOracleTM.liftCatalytic M).runFrom ∅
        ((CatalyticOracleTM.liftCatalytic M).initCfg inp τ) j = ⟨M.runFrom (M.initCfg inp τ) j, []⟩
      from fun j => CatalyticOracleTM.runFrom_liftCatalytic ∅ M (M.initCfg inp τ) [] j]
  have hmain := flatOracle_iterate_matches hnQ ∅ (CatalyticOracleTM.liftCatalytic M) inp τ
    (hws_eq.le.trans hws) (by simpa [hrun_eq] using hout)
  rw [interpret_id_iterate_eq] at hmain
  have hiter :
      ((fun st => OracleComp.interpret (m := Id) (languageOracle ∅)
          (flatOracleStepProg k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M))
            ⟨inp, s, outCap⟩ st))^[T]
        (flatInitCfg k M.q₀.val s (List.ofFn τ))) =
      ((flatDetStep k (trTableOf hnQ (CatalyticOracleTM.liftCatalytic M)) ⟨inp, s, outCap⟩)^[T]
        (flatInitCfg k M.q₀.val s (List.ofFn τ))) :=
    congrFun (congrArg (fun f => f^[T]) (funext heq_step)) _
  rw [← hiter, ← hrun_eq]
  exact hmain

end FlatSimFaithfulness

end Papers.arxiv_2512_09374
