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

public import Papers.arxiv_2512_09374.SearchApplicationsArbCircuitA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Logspace-Uniform `TC¹` Circuit for Weighted Spanning Arborescence Decision

Constructs the 8-stage logspace-uniform `LayeredBlock` (`arbCircuitUniform cW`) deciding weighted
spanning in-arborescence queries on polynomially weighted digraphs (`WeightedDigraphInst cW`) via
Tutte's directed matrix-tree theorem and `parBerkUniform`, plus the 1-layer arc-reversing wrapper
`arbOutCircuitUniform cW` for out-arborescences. Parameters and offsets live in
`SearchApplicationsArbCircuitA`; semantic evaluation and Corollary `cor:srchalgos` (Part 3) are
proved in `SearchApplicationsArb`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 3. Layers 1–7 Definitions and Logspace-Uniform Blocks -/

section ArbLayers

/-- Layer 1 wire weights (`arcEq`, `thrEq`, `rootCopy`, `rootGe1`, `rootLe1`). -/
@[expose] def arbL1WW (cW L dst src : ℕ) : ℕ :=
  let V := arbVL cW L
  let bW := arbBWL cW L
  let B := arbBL cW L
  let nInst := arbNInstL cW L
  let offT := arbOffTL cW L
  let off1T := arbOff1T cW L
  let off1R := arbOff1R cW L
  let off1RGe := arbOff1RGe cW L
  let off1RLe := arbOff1RLe cW L
  if L = arbQueryLen cW V then
    if dst < off1T then
      let e := dst / B
      let d := dst % B
      let u := e / V
      let v := e % V
      if u ≠ v then
        if src = 2 * (V + e) then 1
        else if 2 * (nInst + e * bW) ≤ src ∧ src < 2 * (nInst + (e + 1) * bW) then
          let rel := src - 2 * (nInst + e * bW)
          let bit := rel / 2
          let pol := rel % 2
          if pol = (if testBitClamp d bit bW then 0 else 1) then 1 else 0
        else 0
      else 0
    else if dst < off1R then
      let t := dst - off1T
      if 2 * offT ≤ src ∧ src < 2 * (offT + bW) then
        let rel := src - 2 * offT
        let bit := rel / 2
        let pol := rel % 2
        if pol = (if testBitClamp t bit bW then 0 else 1) then 1 else 0
      else 0
    else if dst < off1RGe then
      let r := dst - off1R
      if src = 2 * r then 1 else 0
    else if dst = off1RGe ∨ dst = off1RLe then
      if src < 2 * V ∧ src % 2 = 0 then 1 else 0
    else 0
  else 0

theorem arbL1WW_eq (cW L dst src : ℕ) :
    arbL1WW cW L dst src =
      let V := arbVL cW L
      let bW := arbBWL cW L
      let B := arbBL cW L
      let nInst := arbNInstL cW L
      let offT := arbOffTL cW L
      let off1T := arbOff1T cW L
      let off1R := arbOff1R cW L
      let off1RGe := arbOff1RGe cW L
      let off1RLe := arbOff1RLe cW L
      if L = arbQueryLen cW V then
        if dst < off1T then
          let e := dst / B
          let d := dst % B
          let u := e / V
          let v := e % V
          if u ≠ v then
            if src = 2 * (V + e) then 1
            else if 2 * (nInst + e * bW) ≤ src ∧ src < 2 * (nInst + (e + 1) * bW) then
              let rel := src - 2 * (nInst + e * bW)
              let bit := rel / 2
              let pol := rel % 2
              if pol = (if testBitClamp d bit bW then 0 else 1) then 1 else 0
            else 0
          else 0
        else if dst < off1R then
          let t := dst - off1T
          if 2 * offT ≤ src ∧ src < 2 * (offT + bW) then
            let rel := src - 2 * offT
            let bit := rel / 2
            let pol := rel % 2
            if pol = (if testBitClamp t bit bW then 0 else 1) then 1 else 0
          else 0
        else if dst < off1RGe then
          let r := dst - off1R
          if src = 2 * r then 1 else 0
        else if dst = off1RGe ∨ dst = off1RLe then
          if src < 2 * V ∧ src % 2 = 0 then 1 else 0
        else 0
      else 0 := rfl

/-- Arborescence circuit layer `L1` gate-threshold function. -/
@[expose] def arbL1Th (cW L dst : ℕ) : ℕ :=
  let V := arbVL cW L
  let bW := arbBWL cW L
  let B := arbBL cW L
  let off1T := arbOff1T cW L
  let off1R := arbOff1R cW L
  let off1RLe := arbOff1RLe cW L
  if L = arbQueryLen cW V then
    if dst < off1T then
      let e := dst / B
      if e / V ≠ e % V then bW + 1 else 1
    else if dst < off1R then bW
    else if dst = off1RLe then 2
    else 1
  else 1

theorem arbL1Th_eq (cW L dst : ℕ) :
    arbL1Th cW L dst =
      let V := arbVL cW L
      let bW := arbBWL cW L
      let B := arbBL cW L
      let off1T := arbOff1T cW L
      let off1R := arbOff1R cW L
      let off1RLe := arbOff1RLe cW L
      if L = arbQueryLen cW V then
        if dst < off1T then
          let e := dst / B
          if e / V ≠ e % V then bW + 1 else 1
        else if dst < off1R then bW
        else if dst = off1RLe then 2
        else 1
      else 1 := rfl

/-- Arborescence circuit layer `L1` gate-negation flag. -/
@[expose] def arbL1Neg (cW L dst : ℕ) : Bool :=
  decide (L = arbQueryLen cW (arbVL cW L) ∧ dst = arbOff1RLe cW L)

theorem arbL1Neg_eq (cW L dst : ℕ) :
    arbL1Neg cW L dst = decide (L = arbQueryLen cW (arbVL cW L) ∧ dst = arbOff1RLe cW L) := rfl

theorem arbL1WW_le_one (cW L dst src : ℕ) : arbL1WW cW L dst src ≤ 1 := by
  unfold arbL1WW; dsimp only; split_ifs <;> omega

/-- Arborescence circuit layer `L1` uniform `TC^1` block specification. -/
@[expose] def arbL1Uniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  UniformBlockSpec.oneLayer (encB := encNat) (arbWtot cW) (arbL1WW cW) (arbL1Th cW) (arbL1Neg cW)
    (arbWtot cW) (fun L dst => sum_le_width_of_le_one (arbL1WW_le_one cW L dst.val))
    (budget_arbWtot cW) (budget_arbWtot cW)
    (by
      have hL := ww3_L; have hdst := ww3_dst; have hsrc := ww3_src
      have hV := lift3 (budget_arbVL cW); have hbW := lift3 (budget_arbBWL cW)
      have hB := lift3 (budget_arbBL cW); have hnI := lift3 (budget_arbNInstL cW)
      have hoT := lift3 (budget_arbOffTL cW); have ho1T := lift3 (budget_arbOff1T cW)
      have ho1R := lift3 (budget_arbOff1R cW); have ho1Ge := lift3 (budget_arbOff1RGe cW)
      have ho1Le := lift3 (budget_arbOff1RLe cW)
      have hQL := budget_comp_linear (budget_arbQueryLen cW) hV
      have h0 := const3 0; have h1 := const3 1
      have h2 := const3 2
      have hbW_O : (fun p : ℕ × ℕ × ℕ => arbBWL cW p.1) ≼
          (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
        obtain ⟨c, hc⟩ := arbBWL_inO_encNat cW
        exact ⟨c, fun p => (hc p.1).trans (by simp only [length_encPair]; nlinarith)⟩
      -- Region 1a (`dst < off1T`)
      have he := budget_natDiv hdst hB; have hd := budget_natMod hdst hB
      have hu := budget_natDiv he hV; have hv := budget_natMod he hV
      have hne := budget_boolNot (budget_natEq hu hv)
      have hlo1 := budget_natMul h2 (budget_natAdd hnI (budget_natMul he hbW))
      have hhi1 := budget_natMul h2 (budget_natAdd hnI (budget_natMul (budget_natSucc he) hbW))
      have hrel1 := budget_natSub hsrc hlo1
      have hbit1 := budget_natDiv hrel1 h2; have hpol1 := budget_natMod hrel1 h2
      have hmin1 := budget_natMin hbit1 hbW
      have hmin1_O : (fun p : ℕ × ℕ × ℕ => min ((p.2.2 - 2 * (arbNInstL cW p.1 +
            (p.2.1 / arbBL cW p.1) * arbBWL cW p.1)) / 2) (arbBWL cW p.1)) ≼
          (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
        obtain ⟨c, hc⟩ := hbW_O; exact ⟨c, fun p => (min_le_right _ _).trans (hc p)⟩
      have htb1 :=
        budget_natEq (budget_natMod (budget_natDiv hd (budget_twoPow hmin1 hmin1_O)) h2) h1
      have hreg1a := budget_ite hne
        (budget_ite (budget_natEq hsrc (budget_natMul h2 (budget_natAdd hV he))) h1
          (budget_ite (budget_boolAnd (budget_natLe hlo1 hsrc) (budget_natLt hsrc hhi1))
            (budget_ite (budget_natEq hpol1 (budget_ite htb1 h0 h1)) h1 h0) h0)) h0
      -- Region 1b (`dst < off1R`)
      have ht := budget_natSub hdst ho1T
      have hlo2 := budget_natMul h2 hoT; have hhi2 := budget_natMul h2 (budget_natAdd hoT hbW)
      have hrel2 := budget_natSub hsrc hlo2
      have hbit2 := budget_natDiv hrel2 h2; have hpol2 := budget_natMod hrel2 h2
      have hmin2 := budget_natMin hbit2 hbW
      have hmin2_O : (fun p : ℕ × ℕ × ℕ => min ((p.2.2 - 2 * arbOffTL cW p.1) / 2)
            (arbBWL cW p.1)) ≼
          (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
        obtain ⟨c, hc⟩ := hbW_O; exact ⟨c, fun p => (min_le_right _ _).trans (hc p)⟩
      have htb2 :=
        budget_natEq (budget_natMod (budget_natDiv ht (budget_twoPow hmin2 hmin2_O)) h2) h1
      have hreg1b := budget_ite (budget_boolAnd (budget_natLe hlo2 hsrc) (budget_natLt hsrc hhi2))
        (budget_ite (budget_natEq hpol2 (budget_ite htb2 h0 h1)) h1 h0) h0
      -- Region 1c/1d
      have hreg1c :=
        budget_ite (budget_natEq hsrc (budget_natMul h2 (budget_natSub hdst ho1R))) h1 h0
      have hreg1d := budget_ite (budget_boolOr (budget_natEq hdst ho1Ge) (budget_natEq hdst ho1Le))
        (budget_ite (budget_boolAnd (budget_natLt hsrc (budget_natMul h2 hV))
          (budget_natEq (budget_natMod hsrc h2) h0)) h1 h0) h0
      have hfull := budget_ite (budget_natEq hL hQL)
        (budget_ite (budget_natLt hdst ho1T) hreg1a
          (budget_ite (budget_natLt hdst ho1R) hreg1b
            (budget_ite (budget_natLt hdst ho1Ge) hreg1c hreg1d))) h0
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL1WW; dsimp only [testBitClamp_eq]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not])
    (by
      have hL := th2_L; have hdst := th2_dst
      have hV := lift2 (budget_arbVL cW); have hbW := lift2 (budget_arbBWL cW)
      have hB := lift2 (budget_arbBL cW); have ho1T := lift2 (budget_arbOff1T cW)
      have ho1R := lift2 (budget_arbOff1R cW); have ho1Le := lift2 (budget_arbOff1RLe cW)
      have hQL := budget_comp_linear (budget_arbQueryLen cW) hV
      have h1 := const2 1; have h2 := const2 2
      have he := budget_natDiv hdst hB
      have hne := budget_boolNot (budget_natEq (budget_natDiv he hV) (budget_natMod he hV))
      have hfull := budget_ite (budget_natEq hL hQL)
        (budget_ite (budget_natLt hdst ho1T) (budget_ite hne (budget_natSucc hbW) h1)
          (budget_ite (budget_natLt hdst ho1R) hbW
            (budget_ite (budget_natEq hdst ho1Le) h2 h1))) h1
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL1Th
      simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not])
    (by
      have hL := th2_L; have hdst := th2_dst
      have hQL := budget_comp_linear (budget_arbQueryLen cW) (lift2 (budget_arbVL cW))
      have hfull := budget_boolAnd (budget_natEq hL hQL)
        (budget_natEq hdst (lift2 (budget_arbOff1RLe cW)))
      refine hfull.of_enc_eq fun p => congrArg encBool ?_
      unfold arbL1Neg
      by_cases h1 : p.1 = arbQueryLen cW (arbVL cW p.1)
      · by_cases h2 : p.2 = arbOff1RLe cW p.1
        · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true ⟨h1, h2⟩]; rfl
        · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false (fun h => h2 h.2)]; rfl
      · rw [decide_eq_false h1, decide_eq_false (fun h => h1 h.1)]; rfl)

/-- Layer 2 wire weights (`thrLe`, `validRoot`, `degGe`, `degLe`, copy `arcEq`, copy `rootCopy`). -/
@[expose] def arbL2WW (cW L dst src : ℕ) : ℕ :=
  let V := arbVL cW L
  let B := arbBL cW L
  let off1T := arbOff1T cW L
  let off1R := arbOff1R cW L
  let off1RGe := arbOff1RGe cW L
  let off1RLe := arbOff1RLe cW L
  let off2Ge := arbOff2Ge cW L
  let off2Le := arbOff2Le cW L
  let off2Arc := arbOff2Arc cW L
  let off2Root := arbOff2Root cW L
  let l2End := arbL2End cW L
  if dst < B then
    if off1T + dst ≤ src ∧ src < off1T + B then 1 else 0
  else if dst = B then
    if src = off1RGe ∨ src = off1RLe then 1 else 0
  else if dst < off2Arc then
    let rel := if dst < off2Le then dst - off2Ge else dst - off2Le
    let ud := rel / V
    let u := ud / B
    let d := ud % B
    if src < off1T ∧ (src / B) / V = u ∧ src % B = d then 1 else 0
  else if dst < off2Root then
    if src = dst - off2Arc then 1 else 0
  else if dst < l2End then
    if src = off1R + (dst - off2Root) then 1 else 0
  else 0

theorem arbL2WW_eq (cW L dst src : ℕ) :
    arbL2WW cW L dst src =
      let V := arbVL cW L
      let B := arbBL cW L
      let off1T := arbOff1T cW L
      let off1R := arbOff1R cW L
      let off1RGe := arbOff1RGe cW L
      let off1RLe := arbOff1RLe cW L
      let off2Ge := arbOff2Ge cW L
      let off2Le := arbOff2Le cW L
      let off2Arc := arbOff2Arc cW L
      let off2Root := arbOff2Root cW L
      let l2End := arbL2End cW L
      if dst < B then
        if off1T + dst ≤ src ∧ src < off1T + B then 1 else 0
      else if dst = B then
        if src = off1RGe ∨ src = off1RLe then 1 else 0
      else if dst < off2Arc then
        let rel := if dst < off2Le then dst - off2Ge else dst - off2Le
        let ud := rel / V
        let u := ud / B
        let d := ud % B
        if src < off1T ∧ (src / B) / V = u ∧ src % B = d then 1 else 0
      else if dst < off2Root then
        if src = dst - off2Arc then 1 else 0
      else if dst < l2End then
        if src = off1R + (dst - off2Root) then 1 else 0
      else 0 := rfl

/-- Arborescence circuit layer `L2` gate-threshold function. -/
@[expose] def arbL2Th (cW L dst : ℕ) : ℕ :=
  let V := arbVL cW L
  let B := arbBL cW L
  let off2Ge := arbOff2Ge cW L
  let off2Le := arbOff2Le cW L
  let off2Arc := arbOff2Arc cW L
  if dst < B then 1
  else if dst = B then 2
  else if dst < off2Le then (dst - off2Ge) % V
  else if dst < off2Arc then (dst - off2Le) % V + 1
  else 1

theorem arbL2Th_eq (cW L dst : ℕ) :
    arbL2Th cW L dst =
      let V := arbVL cW L
      let B := arbBL cW L
      let off2Ge := arbOff2Ge cW L
      let off2Le := arbOff2Le cW L
      let off2Arc := arbOff2Arc cW L
      if dst < B then 1
      else if dst = B then 2
      else if dst < off2Le then (dst - off2Ge) % V
      else if dst < off2Arc then (dst - off2Le) % V + 1
      else 1 := rfl

/-- Arborescence circuit layer `L2` gate-negation flag. -/
@[expose] def arbL2Neg (cW L dst : ℕ) : Bool :=
  decide (arbOff2Le cW L ≤ dst ∧ dst < arbOff2Arc cW L)

theorem arbL2Neg_eq (cW L dst : ℕ) :
    arbL2Neg cW L dst = decide (arbOff2Le cW L ≤ dst ∧ dst < arbOff2Arc cW L) := rfl

theorem arbL2WW_le_one (cW L dst src : ℕ) : arbL2WW cW L dst src ≤ 1 := by
  unfold arbL2WW; dsimp only; split_ifs <;> omega

/-- Arborescence circuit layer `L2` uniform `TC^1` block specification. -/
@[expose] def arbL2Uniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  UniformBlockSpec.oneLayer (encB := encNat) (arbWtot cW) (arbL2WW cW) (arbL2Th cW) (arbL2Neg cW)
    (arbWtot cW) (fun L dst => sum_le_width_of_le_one (arbL2WW_le_one cW L dst.val))
    (budget_arbWtot cW) (budget_arbWtot cW)
    (by
      have hdst := ww3_dst; have hsrc := ww3_src
      have hV := lift3 (budget_arbVL cW); have hB := lift3 (budget_arbBL cW)
      have ho1T := lift3 (budget_arbOff1T cW); have ho1R := lift3 (budget_arbOff1R cW)
      have ho1Ge := lift3 (budget_arbOff1RGe cW); have ho1Le := lift3 (budget_arbOff1RLe cW)
      have ho2Ge := lift3 (budget_arbOff2Ge cW); have ho2Le := lift3 (budget_arbOff2Le cW)
      have ho2Arc := lift3 (budget_arbOff2Arc cW); have ho2Root := lift3 (budget_arbOff2Root cW)
      have hEnd := lift3 (budget_arbL2End cW)
      have h0 := const3 0; have h1 := const3 1
      have hrel := budget_ite (budget_natLt hdst ho2Le) (budget_natSub hdst ho2Ge)
        (budget_natSub hdst ho2Le)
      have hud := budget_natDiv hrel hV
      have hu := budget_natDiv hud hB; have hd := budget_natMod hud hB
      have hdeg := budget_ite (budget_boolAnd (budget_natLt hsrc ho1T)
        (budget_boolAnd (budget_natEq (budget_natDiv (budget_natDiv hsrc hB) hV) hu)
          (budget_natEq (budget_natMod hsrc hB) hd))) h1 h0
      have hfull := budget_ite (budget_natLt hdst hB)
        (budget_ite (budget_boolAnd (budget_natLe (budget_natAdd ho1T hdst) hsrc)
          (budget_natLt hsrc (budget_natAdd ho1T hB))) h1 h0)
        (budget_ite (budget_natEq hdst hB)
          (budget_ite (budget_boolOr (budget_natEq hsrc ho1Ge) (budget_natEq hsrc ho1Le)) h1 h0)
          (budget_ite (budget_natLt hdst ho2Arc) hdeg
            (budget_ite (budget_natLt hdst ho2Root)
              (budget_ite (budget_natEq hsrc (budget_natSub hdst ho2Arc)) h1 h0)
              (budget_ite (budget_natLt hdst hEnd)
                (budget_ite (budget_natEq hsrc (budget_natAdd ho1R (budget_natSub hdst ho2Root)))
                  h1 h0) h0))))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL2WW
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])
    (by
      have hdst := th2_dst
      have hV := lift2 (budget_arbVL cW); have hB := lift2 (budget_arbBL cW)
      have ho2Ge := lift2 (budget_arbOff2Ge cW); have ho2Le := lift2 (budget_arbOff2Le cW)
      have ho2Arc := lift2 (budget_arbOff2Arc cW)
      have h1 := const2 1; have h2 := const2 2
      have hfull := budget_ite (budget_natLt hdst hB) h1
        (budget_ite (budget_natEq hdst hB) h2
          (budget_ite (budget_natLt hdst ho2Le) (budget_natMod (budget_natSub hdst ho2Ge) hV)
            (budget_ite (budget_natLt hdst ho2Arc)
              (budget_natSucc (budget_natMod (budget_natSub hdst ho2Le) hV)) h1)))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL2Th; simp only [decide_eq_true_eq])
    (by
      have hdst := th2_dst
      have hfull := budget_boolAnd (budget_natLe (lift2 (budget_arbOff2Le cW)) hdst)
        (budget_natLt hdst (lift2 (budget_arbOff2Arc cW)))
      refine hfull.of_enc_eq fun p => congrArg encBool ?_
      unfold arbL2Neg
      by_cases h1 : arbOff2Le cW p.1 ≤
        p.2 <;> by_cases h2 : p.2 < arbOff2Arc cW p.1 <;> simp [h1, h2])

/-- Layer 3 wire weights (carry `[0, B]`, `rOff[r, i, j, d]`, `rDiag[r, i, d, k]`). -/
@[expose] def arbL3WW (cW L dst src : ℕ) : ℕ :=
  let V := arbVL cW L
  let s := arbSL cW L
  let B := arbBL cW L
  let off2Ge := arbOff2Ge cW L
  let off2Le := arbOff2Le cW L
  let off2Arc := arbOff2Arc cW L
  let off2Root := arbOff2Root cW L
  let off3Off := arbOff3Off cW L
  let off3Diag := arbOff3Diag cW L
  let l3End := arbL3End cW L
  if dst < off3Off then
    if src = dst then 1 else 0
  else if 2 ≤ V then
    if dst < off3Diag then
      let rel := dst - off3Off
      let d := rel % B
      let q1 := rel / B
      let j := q1 % s
      let q2 := q1 / s
      let i := q2 % s
      let r := q2 / s
      if i ≠ j then
        let u := if i < r then i else i + 1
        let v := if j < r then j else j + 1
        if src = off2Root + r ∨ src = off2Arc + (u * V + v) * B + d then 1 else 0
      else 0
    else if dst < l3End then
      let rel := dst - off3Diag
      let k := rel % V
      let q1 := rel / V
      let d := q1 % B
      let q2 := q1 / B
      let i := q2 % s
      let r := q2 / s
      let u := if i < r then i else i + 1
      if src = off2Root + r ∨ src = off2Ge + (u * B + d) * V + k ∨
          src = off2Le + (u * B + d) * V + k then 1 else 0
    else 0
  else 0

theorem arbL3WW_eq (cW L dst src : ℕ) :
    arbL3WW cW L dst src =
      let V := arbVL cW L
      let s := arbSL cW L
      let B := arbBL cW L
      let off2Ge := arbOff2Ge cW L
      let off2Le := arbOff2Le cW L
      let off2Arc := arbOff2Arc cW L
      let off2Root := arbOff2Root cW L
      let off3Off := arbOff3Off cW L
      let off3Diag := arbOff3Diag cW L
      let l3End := arbL3End cW L
      if dst < off3Off then
        if src = dst then 1 else 0
      else if 2 ≤ V then
        if dst < off3Diag then
          let rel := dst - off3Off
          let d := rel % B
          let q1 := rel / B
          let j := q1 % s
          let q2 := q1 / s
          let i := q2 % s
          let r := q2 / s
          if i ≠ j then
            let u := if i < r then i else i + 1
            let v := if j < r then j else j + 1
            if src = off2Root + r ∨ src = off2Arc + (u * V + v) * B + d then 1 else 0
          else 0
        else if dst < l3End then
          let rel := dst - off3Diag
          let k := rel % V
          let q1 := rel / V
          let d := q1 % B
          let q2 := q1 / B
          let i := q2 % s
          let r := q2 / s
          let u := if i < r then i else i + 1
          if src = off2Root + r ∨ src = off2Ge + (u * B + d) * V + k ∨
              src = off2Le + (u * B + d) * V + k then 1 else 0
        else 0
      else 0 := rfl

/-- Arborescence circuit layer `L3` gate-threshold function. -/
@[expose] def arbL3Th (cW L dst : ℕ) : ℕ :=
  let V := arbVL cW L
  let s := arbSL cW L
  let B := arbBL cW L
  let off3Off := arbOff3Off cW L
  let off3Diag := arbOff3Diag cW L
  let l3End := arbL3End cW L
  if dst < off3Off then 1
  else if 2 ≤ V then
    if dst < off3Diag then
      let q1 := (dst - off3Off) / B
      if (q1 / s) % s ≠ q1 % s then 2 else 1
    else if dst < l3End then 3
    else 1
  else 1

theorem arbL3Th_eq (cW L dst : ℕ) :
    arbL3Th cW L dst =
      let V := arbVL cW L
      let s := arbSL cW L
      let B := arbBL cW L
      let off3Off := arbOff3Off cW L
      let off3Diag := arbOff3Diag cW L
      let l3End := arbL3End cW L
      if dst < off3Off then 1
      else if 2 ≤ V then
        if dst < off3Diag then
          let q1 := (dst - off3Off) / B
          if (q1 / s) % s ≠ q1 % s then 2 else 1
        else if dst < l3End then 3
        else 1
      else 1 := rfl

theorem arbL3WW_le_one (cW L dst src : ℕ) : arbL3WW cW L dst src ≤ 1 := by
  unfold arbL3WW; dsimp only; split_ifs <;> omega

/-- Arborescence circuit layer `L3` uniform `TC^1` block specification. -/
@[expose] def arbL3Uniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  UniformBlockSpec.oneLayer (encB := encNat) (arbWtot cW) (arbL3WW cW) (arbL3Th cW)
    (fun _ _ => false) (arbWtot cW)
    (fun L dst => sum_le_width_of_le_one (arbL3WW_le_one cW L dst.val))
    (budget_arbWtot cW) (budget_arbWtot cW)
    (by
      have hdst := ww3_dst; have hsrc := ww3_src
      have hV := lift3 (budget_arbVL cW); have hS := lift3 (budget_arbSL cW)
      have hB := lift3 (budget_arbBL cW)
      have ho2Ge := lift3 (budget_arbOff2Ge cW); have ho2Le := lift3 (budget_arbOff2Le cW)
      have ho2Arc := lift3 (budget_arbOff2Arc cW); have ho2Root := lift3 (budget_arbOff2Root cW)
      have ho3Off := lift3 (budget_arbOff3Off cW); have ho3Diag := lift3 (budget_arbOff3Diag cW)
      have hEnd := lift3 (budget_arbL3End cW)
      have h0 := const3 0; have h1 := const3 1
      have h2 := const3 2
      -- rOff
      have hrO := budget_natSub hdst ho3Off
      have hdO := budget_natMod hrO hB; have hq1O := budget_natDiv hrO hB
      have hjO := budget_natMod hq1O hS; have hq2O := budget_natDiv hq1O hS
      have hiO := budget_natMod hq2O hS; have hrO' := budget_natDiv hq2O hS
      have huO := budget_ite (budget_natLt hiO hrO') hiO (budget_natSucc hiO)
      have hvO := budget_ite (budget_natLt hjO hrO') hjO (budget_natSucc hjO)
      have haO := budget_natAdd (budget_natAdd ho2Arc
        (budget_natMul (budget_natAdd (budget_natMul huO hV) hvO) hB)) hdO
      have hOff := budget_ite (budget_boolNot (budget_natEq hiO hjO))
        (budget_ite (budget_boolOr (budget_natEq hsrc (budget_natAdd ho2Root hrO'))
          (budget_natEq hsrc haO)) h1 h0) h0
      -- rDiag
      have hrD := budget_natSub hdst ho3Diag
      have hkD := budget_natMod hrD hV; have hq1D := budget_natDiv hrD hV
      have hdD := budget_natMod hq1D hB; have hq2D := budget_natDiv hq1D hB
      have hiD := budget_natMod hq2D hS; have hrD' := budget_natDiv hq2D hS
      have huD := budget_ite (budget_natLt hiD hrD') hiD (budget_natSucc hiD)
      have hidxD := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul huD hB) hdD) hV) hkD
      have hDiag := budget_ite
        (budget_boolOr (budget_natEq hsrc (budget_natAdd ho2Root hrD'))
          (budget_boolOr (budget_natEq hsrc (budget_natAdd ho2Ge hidxD))
            (budget_natEq hsrc (budget_natAdd ho2Le hidxD)))) h1 h0
      have hfull := budget_ite (budget_natLt hdst ho3Off)
        (budget_ite (budget_natEq hsrc hdst) h1 h0)
        (budget_ite (budget_natLe h2 hV)
          (budget_ite (budget_natLt hdst ho3Diag) hOff
            (budget_ite (budget_natLt hdst hEnd) hDiag h0)) h0)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL3WW
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.add_assoc])
    (by
      have hdst := th2_dst
      have hV := lift2 (budget_arbVL cW); have hS := lift2 (budget_arbSL cW)
      have hB := lift2 (budget_arbBL cW)
      have ho3Off := lift2 (budget_arbOff3Off cW); have ho3Diag := lift2 (budget_arbOff3Diag cW)
      have hEnd := lift2 (budget_arbL3End cW)
      have h1 := const2 1; have h2 := const2 2
      have h3 := const2 3
      have hq1 := budget_natDiv (budget_natSub hdst ho3Off) hB
      have hne := budget_boolNot (budget_natEq (budget_natMod (budget_natDiv hq1 hS) hS)
        (budget_natMod hq1 hS))
      have hfull := budget_ite (budget_natLt hdst ho3Off) h1
        (budget_ite (budget_natLe h2 hV)
          (budget_ite (budget_natLt hdst ho3Diag) (budget_ite hne h2 h1)
            (budget_ite (budget_natLt hdst hEnd) h3 h1)) h1)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL3Th
      simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not])
    (budget_const (encB := encBool) false)

/-- Layer 4 wire weights preparing `parBerkBlock` inputs (`carry = B + 1` + `EncodesPolyMat`). -/
@[expose] def arbL4WW (cW L dst src : ℕ) : ℕ :=
  let V := arbVL cW L
  let s := arbSL cW L
  let B := arbBL cW L
  let copyW := arbCopyWL cW L
  let pbW := arbPBWL cW L
  let off3Off := arbOff3Off cW L
  let off3Diag := arbOff3Diag cW L
  let l3End := arbL3End cW L
  if dst < B + 1 then
    if src = dst then 1 else 0
  else if 2 ≤ V ∧ dst < pbW then
    let rel := dst - (B + 1)
    let p := rel / copyW
    let w := rel % copyW
    let p' := effPrime p
    if w < s * s * B * p' then
      let c := w % p'
      let q1 := w / p'
      let d := q1 % B
      let entry := q1 / B
      let i := entry / s
      let j := entry % s
      if i = j then
        if off3Diag ≤ src ∧ src < l3End then
          let srel := src - off3Diag
          let sk := srel % V
          let sq1 := srel / V
          let sd := sq1 % B
          let sq2 := sq1 / B
          let si := sq2 % s
          if si = i ∧ sd = d ∧ sk % p' = c then 1 else 0
        else 0
      else if c = p' - 1 ∨ c = 0 then
        if off3Off ≤ src ∧ src < off3Diag then
          let srel := src - off3Off
          let sd := srel % B
          let sq1 := srel / B
          let sj := sq1 % s
          let sq2 := sq1 / s
          let si := sq2 % s
          if si = i ∧ sj = j ∧ sd = d then 1 else 0
        else 0
      else 0
    else 0
  else 0

theorem arbL4WW_eq (cW L dst src : ℕ) :
    arbL4WW cW L dst src =
      let V := arbVL cW L
      let s := arbSL cW L
      let B := arbBL cW L
      let copyW := arbCopyWL cW L
      let pbW := arbPBWL cW L
      let off3Off := arbOff3Off cW L
      let off3Diag := arbOff3Diag cW L
      let l3End := arbL3End cW L
      if dst < B + 1 then
        if src = dst then 1 else 0
      else if 2 ≤ V ∧ dst < pbW then
        let rel := dst - (B + 1)
        let p := rel / copyW
        let w := rel % copyW
        let p' := effPrime p
        if w < s * s * B * p' then
          let c := w % p'
          let q1 := w / p'
          let d := q1 % B
          let entry := q1 / B
          let i := entry / s
          let j := entry % s
          if i = j then
            if off3Diag ≤ src ∧ src < l3End then
              let srel := src - off3Diag
              let sk := srel % V
              let sq1 := srel / V
              let sd := sq1 % B
              let sq2 := sq1 / B
              let si := sq2 % s
              if si = i ∧ sd = d ∧ sk % p' = c then 1 else 0
            else 0
          else if c = p' - 1 ∨ c = 0 then
            if off3Off ≤ src ∧ src < off3Diag then
              let srel := src - off3Off
              let sd := srel % B
              let sq1 := srel / B
              let sj := sq1 % s
              let sq2 := sq1 / s
              let si := sq2 % s
              if si = i ∧ sj = j ∧ sd = d then 1 else 0
            else 0
          else 0
        else 0
      else 0 := rfl

/-- Arborescence circuit layer `L4` gate-negation flag. -/
@[expose] def arbL4Neg (cW L dst : ℕ) : Bool :=
  let V := arbVL cW L
  let s := arbSL cW L
  let B := arbBL cW L
  let copyW := arbCopyWL cW L
  let pbW := arbPBWL cW L
  if B + 1 ≤ dst ∧ 2 ≤ V ∧ dst < pbW then
    let rel := dst - (B + 1)
    let p := rel / copyW
    let w := rel % copyW
    let p' := effPrime p
    if w < s * s * B * p' then
      let c := w % p'
      let entry := (w / p') / B
      decide (entry / s ≠ entry % s ∧ c = 0)
    else false
  else false

theorem arbL4Neg_eq (cW L dst : ℕ) :
    arbL4Neg cW L dst =
      let V := arbVL cW L
      let s := arbSL cW L
      let B := arbBL cW L
      let copyW := arbCopyWL cW L
      let pbW := arbPBWL cW L
      if B + 1 ≤ dst ∧ 2 ≤ V ∧ dst < pbW then
        let rel := dst - (B + 1)
        let p := rel / copyW
        let w := rel % copyW
        let p' := effPrime p
        if w < s * s * B * p' then
          let c := w % p'
          let entry := (w / p') / B
          decide (entry / s ≠ entry % s ∧ c = 0)
        else false
      else false := rfl

theorem arbL4WW_le_one (cW L dst src : ℕ) : arbL4WW cW L dst src ≤ 1 := by
  unfold arbL4WW; dsimp only; split_ifs <;> omega

/-- Arborescence circuit layer `L4` uniform `TC^1` block specification. -/
@[expose] def arbL4Uniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  UniformBlockSpec.oneLayer (encB := encNat) (arbWtot cW) (arbL4WW cW) (fun _ _ => 1)
    (arbL4Neg cW) (arbWtot cW)
    (fun L dst => sum_le_width_of_le_one (arbL4WW_le_one cW L dst.val))
    (budget_arbWtot cW) (budget_arbWtot cW)
    (by
      have hdst := ww3_dst; have hsrc := ww3_src
      have hV := lift3 (budget_arbVL cW); have hS := lift3 (budget_arbSL cW)
      have hB := lift3 (budget_arbBL cW); have hCW := lift3 (budget_arbCopyWL cW)
      have hPB := lift3 (budget_arbPBWL cW)
      have ho3Off := lift3 (budget_arbOff3Off cW); have ho3Diag := lift3 (budget_arbOff3Diag cW)
      have hEnd := lift3 (budget_arbL3End cW)
      have h0 := const3 0; have h1 := const3 1
      have h2 := const3 2
      have hB1 := budget_natSucc hB
      have hrel := budget_natSub hdst hB1
      have hp := budget_natDiv hrel hCW; have hw := budget_natMod hrel hCW
      have hp' := budget_effPrime hp
      have hc := budget_natMod hw hp'; have hq1 := budget_natDiv hw hp'
      have hd := budget_natMod hq1 hB; have hent := budget_natDiv hq1 hB
      have hi := budget_natDiv hent hS; have hj := budget_natMod hent hS
      -- Diag case
      have hsrelD := budget_natSub hsrc ho3Diag
      have hsk := budget_natMod hsrelD hV; have hsq1D := budget_natDiv hsrelD hV
      have hsdD := budget_natMod hsq1D hB; have hsq2D := budget_natDiv hsq1D hB
      have hsiD := budget_natMod hsq2D hS
      have hDiag := budget_ite (budget_boolAnd (budget_natLe ho3Diag hsrc) (budget_natLt hsrc hEnd))
        (budget_ite (budget_boolAnd (budget_natEq hsiD hi)
          (budget_boolAnd (budget_natEq hsdD hd) (budget_natEq (budget_natMod hsk hp') hc))) h1 h0)
        h0
      -- Off-diag case
      have hsrelO := budget_natSub hsrc ho3Off
      have hsdO := budget_natMod hsrelO hB; have hsq1O := budget_natDiv hsrelO hB
      have hsjO := budget_natMod hsq1O hS; have hsq2O := budget_natDiv hsq1O hS
      have hsiO := budget_natMod hsq2O hS
      have hOff := budget_ite (budget_boolOr (budget_natEq hc (budget_natPred hp'))
          (budget_natEq hc h0))
        (budget_ite (budget_boolAnd (budget_natLe ho3Off hsrc) (budget_natLt hsrc ho3Diag))
          (budget_ite (budget_boolAnd (budget_natEq hsiO hi)
            (budget_boolAnd (budget_natEq hsjO hj) (budget_natEq hsdO hd))) h1 h0) h0) h0
      have hwLim := budget_natMul (budget_natMul (budget_natMul hS hS) hB) hp'
      have hfull := budget_ite (budget_natLt hdst hB1)
        (budget_ite (budget_natEq hsrc hdst) h1 h0)
        (budget_ite (budget_boolAnd (budget_natLe h2 hV) (budget_natLt hdst hPB))
          (budget_ite (budget_natLt hw hwLim) (budget_ite (budget_natEq hi hj) hDiag hOff) h0) h0)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL4WW
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1)
    (by
      have hdst := th2_dst
      have hV := lift2 (budget_arbVL cW); have hS := lift2 (budget_arbSL cW)
      have hB := lift2 (budget_arbBL cW); have hCW := lift2 (budget_arbCopyWL cW)
      have hPB := lift2 (budget_arbPBWL cW)
      have h0 := const2 0; have h2 := const2 2
      have hB1 := budget_natSucc hB
      have hrel := budget_natSub hdst hB1
      have hp' := budget_effPrime (budget_natDiv hrel hCW)
      have hw := budget_natMod hrel hCW
      have hc := budget_natMod hw hp'; have hent := budget_natDiv (budget_natDiv hw hp') hB
      have hwLim := budget_natMul (budget_natMul (budget_natMul hS hS) hB) hp'
      have hcond := budget_boolAnd (budget_natLe hB1 hdst)
        (budget_boolAnd (budget_natLe h2 hV) (budget_natLt hdst hPB))
      have hres := budget_boolAnd (budget_boolNot (budget_natEq (budget_natDiv hent hS)
        (budget_natMod hent hS))) (budget_natEq hc h0)
      have hfull := budget_ite hcond
        (budget_ite (budget_natLt hw hwLim) hres (budget_const (encB := encBool) false))
        (budget_const (encB := encBool) false)
      refine hfull.of_enc_eq fun p => congrArg encBool ?_
      unfold arbL4Neg
      by_cases h1 : arbBL cW p.1 + 1 ≤ p.2 ∧ 2 ≤ arbVL cW p.1 ∧ p.2 < arbPBWL cW p.1
      · simp only [h1, Bool.and_eq_true, decide_eq_true_eq]
        set w := (p.2 - (arbBL cW p.1 + 1)) % arbCopyWL cW p.1
        set p' := effPrime ((p.2 - (arbBL cW p.1 + 1)) / arbCopyWL cW p.1)
        by_cases h2' : w < arbSL cW p.1 * arbSL cW p.1 * arbBL cW p.1 * p'
        · simp only [h2', ↓reduceIte]
          by_cases h3 : (w / p') / arbBL cW p.1 / arbSL cW p.1 =
              (w / p') / arbBL cW p.1 % arbSL cW p.1 <;>
            by_cases h4 : w % p' = 0 <;> simp [h3, h4]
        · simp [h2']
      · simp only [h1, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte])

/-- Layer 5: `parBerkUniform` padded to `arbWtot cW`. -/
@[expose] def arbL5Uniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  (parBerkUniform (fun L => arbBL cW L + 1) (arbPmaxL cW) (arbSL cW) (arbDL cW)
    (budget_natSucc (budget_arbBL cW)) (budget_arbPmaxL cW) (budget_arbSL cW) (budget_arbDL cW)
    (arbBerkLog_inO_encNat cW)).padRight (arbWtot cW)
    (fun L => by rw [← arbPBWL_eq]; exact arbPBWL_le_arbWtot cW L) (budget_arbWtot cW)

/-- Layer 6 wire weights (`wire 0 := validRoot`, `wires 1 .. L6End - 1 := nzHit[p, d, c]`). -/
@[expose] def arbL6WW (cW L dst src : ℕ) : ℕ :=
  let V := arbVL cW L
  let s := arbSL cW L
  let B := arbBL cW L
  let D := arbDL cW L
  let P2 := arbP2L cW L
  let copyW := arbCopyWL cW L
  let l6End := arbL6End cW L
  if dst = 0 then
    if src = B then 1 else 0
  else if dst < l6End then
    let rel := dst - 1
    let c := rel % P2
    let q1 := rel / P2
    let d := q1 % B
    let p := q1 / B
    if 2 ≤ V ∧ p.Prime ∧ 0 < c ∧ c < p then
      if src = B ∨ src = d ∨ src = (B + 1) + p * copyW + berkDetOutWire p s D d c then 1 else 0
    else 0
  else 0

theorem arbL6WW_eq (cW L dst src : ℕ) :
    arbL6WW cW L dst src =
      let V := arbVL cW L
      let s := arbSL cW L
      let B := arbBL cW L
      let D := arbDL cW L
      let P2 := arbP2L cW L
      let copyW := arbCopyWL cW L
      let l6End := arbL6End cW L
      if dst = 0 then
        if src = B then 1 else 0
      else if dst < l6End then
        let rel := dst - 1
        let c := rel % P2
        let q1 := rel / P2
        let d := q1 % B
        let p := q1 / B
        if 2 ≤ V ∧ p.Prime ∧ 0 < c ∧ c < p then
          if src = B ∨ src = d ∨ src = (B + 1) + p * copyW + berkDetOutWire p s D d c then 1 else 0
        else 0
      else 0 := rfl

/-- Arborescence circuit layer `L6` gate-threshold function. -/
@[expose] def arbL6Th (cW L dst : ℕ) : ℕ :=
  let V := arbVL cW L
  let B := arbBL cW L
  let P2 := arbP2L cW L
  let l6End := arbL6End cW L
  if dst = 0 then 1
  else if dst < l6End then
    let rel := dst - 1
    let c := rel % P2
    let p := (rel / P2) / B
    if 2 ≤ V ∧ p.Prime ∧ 0 < c ∧ c < p then 3 else 1
  else 1

theorem arbL6Th_eq (cW L dst : ℕ) :
    arbL6Th cW L dst =
      let V := arbVL cW L
      let B := arbBL cW L
      let P2 := arbP2L cW L
      let l6End := arbL6End cW L
      if dst = 0 then 1
      else if dst < l6End then
        let rel := dst - 1
        let c := rel % P2
        let p := (rel / P2) / B
        if 2 ≤ V ∧ p.Prime ∧ 0 < c ∧ c < p then 3 else 1
      else 1 := rfl

theorem arbL6WW_le_one (cW L dst src : ℕ) : arbL6WW cW L dst src ≤ 1 := by
  unfold arbL6WW; dsimp only; split_ifs <;> omega

/-- Arborescence circuit layer `L6` uniform `TC^1` block specification. -/
@[expose] def arbL6Uniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  UniformBlockSpec.oneLayer (encB := encNat) (arbWtot cW) (arbL6WW cW) (arbL6Th cW)
    (fun _ _ => false) (arbWtot cW)
    (fun L dst => sum_le_width_of_le_one (arbL6WW_le_one cW L dst.val))
    (budget_arbWtot cW) (budget_arbWtot cW)
    (by
      have hdst := ww3_dst; have hsrc := ww3_src
      have hV := lift3 (budget_arbVL cW); have hS := lift3 (budget_arbSL cW)
      have hB := lift3 (budget_arbBL cW); have hD := lift3 (budget_arbDL cW)
      have hP2 := lift3 (budget_arbP2L cW); have hCW := lift3 (budget_arbCopyWL cW)
      have hEnd := lift3 (budget_arbL6End cW)
      have h0 := const3 0; have h1 := const3 1
      have h2 := const3 2
      have hrel := budget_natSub hdst h1
      have hc := budget_natMod hrel hP2; have hq1 := budget_natDiv hrel hP2
      have hd := budget_natMod hq1 hB; have hp := budget_natDiv hq1 hB
      have hD1 := budget_natSucc hD
      have hN2 := budget_natMul (budget_natSucc hS) hD1
      have hout := budget_natAdd (budget_natMul (budget_natMul
        (budget_natAdd (budget_natMul hS hD1) hd) hN2) hp) hc
      have hwire := budget_natAdd (budget_natAdd (budget_natSucc hB) (budget_natMul hp hCW)) hout
      have hcond := budget_boolAnd (budget_natLe h2 hV)
        (budget_boolAnd (budget_comp_linear ComputableInSpace.natPrime hp)
          (budget_boolAnd (budget_natLt h0 hc) (budget_natLt hc hp)))
      have hfull := budget_ite (budget_natIsZero hdst) (budget_ite (budget_natEq hsrc hB) h1 h0)
        (budget_ite (budget_natLt hdst hEnd)
          (budget_ite hcond (budget_ite (budget_boolOr (budget_natEq hsrc hB)
            (budget_boolOr (budget_natEq hsrc hd) (budget_natEq hsrc hwire))) h1 h0) h0) h0)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL6WW; dsimp only [berkDetOutWire_eq, zmodMatWire_eq, berkN2_eq]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, zero_mul, zero_add,
        add_zero])
    (by
      have hdst := th2_dst
      have hV := lift2 (budget_arbVL cW); have hB := lift2 (budget_arbBL cW)
      have hP2 := lift2 (budget_arbP2L cW); have hEnd := lift2 (budget_arbL6End cW)
      have h0 := const2 0; have h1 := const2 1
      have h2 := const2 2; have h3 := const2 3
      have hrel := budget_natSub hdst h1
      have hc := budget_natMod hrel hP2; have hp := budget_natDiv (budget_natDiv hrel hP2) hB
      have hcond := budget_boolAnd (budget_natLe h2 hV)
        (budget_boolAnd (budget_comp_linear ComputableInSpace.natPrime hp)
          (budget_boolAnd (budget_natLt h0 hc) (budget_natLt hc hp)))
      have hfull := budget_ite (budget_natIsZero hdst) h1
        (budget_ite (budget_natLt hdst hEnd) (budget_ite hcond h3 h1) h1)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL6Th; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Layer 7 wire weights: output on wire `0` combines `V = 1` (`validRoot`) and `2 ≤ V`
(`OR nzHit`), outputting `false` on malformed lengths. -/
@[expose] def arbL7WW (cW L dst src : ℕ) : ℕ :=
  let V := arbVL cW L
  let l6End := arbL6End cW L
  if dst = 0 ∧ L = arbQueryLen cW V then
    if V = 1 then
      if src = 0 then 1 else 0
    else if 2 ≤ V then
      if 1 ≤ src ∧ src < l6End then 1 else 0
    else 0
  else 0

theorem arbL7WW_eq (cW L dst src : ℕ) :
    arbL7WW cW L dst src =
      let V := arbVL cW L
      let l6End := arbL6End cW L
      if dst = 0 ∧ L = arbQueryLen cW V then
        if V = 1 then
          if src = 0 then 1 else 0
        else if 2 ≤ V then
          if 1 ≤ src ∧ src < l6End then 1 else 0
        else 0
      else 0 := rfl

theorem arbL7WW_le_one (cW L dst src : ℕ) : arbL7WW cW L dst src ≤ 1 := by
  unfold arbL7WW; dsimp only; split_ifs <;> omega

/-- Arborescence circuit layer `L7` uniform `TC^1` block specification. -/
@[expose] def arbL7Uniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  UniformBlockSpec.oneLayer (encB := encNat) (arbWtot cW) (arbL7WW cW) (fun _ _ => 1)
    (fun _ _ => false) (arbWtot cW)
    (fun L dst => sum_le_width_of_le_one (arbL7WW_le_one cW L dst.val))
    (budget_arbWtot cW) (budget_arbWtot cW)
    (by
      have hL := ww3_L; have hdst := ww3_dst; have hsrc := ww3_src
      have hV := lift3 (budget_arbVL cW); have hEnd := lift3 (budget_arbL6End cW)
      have hQL := budget_comp_linear (budget_arbQueryLen cW) hV
      have h0 := const3 0; have h1 := const3 1
      have h2 := const3 2
      have hfull := budget_ite (budget_boolAnd (budget_natIsZero hdst) (budget_natEq hL hQL))
        (budget_ite (budget_natEq hV h1) (budget_ite (budget_natIsZero hsrc) h1 h0)
          (budget_ite (budget_natLe h2 hV)
            (budget_ite (budget_boolAnd (budget_natLe h1 hsrc) (budget_natLt hsrc hEnd)) h1 h0) h0))
        h0
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold arbL7WW; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1) (budget_const (encB := encBool) false)

/-- Complete 8-stage logspace-uniform `TC¹` block deciding weighted spanning in-arborescence
queries on `WeightedDigraphInst cW`. -/
@[expose] def arbCircuitUniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  (((((((litExpandUniform (arbWtot cW) (budget_arbWtot cW)).seq (arbL1Uniform cW)).seq
    (arbL2Uniform cW)).seq (arbL3Uniform cW)).seq (arbL4Uniform cW)).seq
    (arbL5Uniform cW)).seq (arbL6Uniform cW)).seq (arbL7Uniform cW)

theorem arbCircuitUniform_block (cW L : ℕ) :
    (arbCircuitUniform cW).block L =
      ((((((((litExpandUniform (arbWtot cW) (budget_arbWtot cW)).block L).seq
        ((arbL1Uniform cW).block L)).seq ((arbL2Uniform cW).block L)).seq
        ((arbL3Uniform cW).block L)).seq ((arbL4Uniform cW).block L)).seq
        ((arbL5Uniform cW).block L)).seq ((arbL6Uniform cW).block L)).seq
        ((arbL7Uniform cW).block L) := rfl

theorem arbCircuitUniform_depth (cW L : ℕ) :
    ((arbCircuitUniform cW).block L).depth = 8 * berkLog (arbSL cW L) + 9 := by
  rw [arbCircuitUniform_block]
  dsimp only [arbL5Uniform, arbL1Uniform, arbL2Uniform, arbL3Uniform,
    arbL4Uniform, arbL6Uniform, arbL7Uniform,
    UniformBlockSpec.padRight_block, UniformBlockSpec.oneLayer_block,
    LayeredBlock.seq_depth, LayeredBlock.padRight_depth, LayeredBlock.oneLayer_depth]
  rw [litExpandUniform_depth, parBerkUniform_depth]
  omega

theorem arbCircuitUniform_depth_le (cW L : ℕ) :
    ((arbCircuitUniform cW).block L).depth ≤ 40 * (Nat.log2 L + 1) := by
  rw [arbCircuitUniform_depth]
  have hV : arbVL cW L ≤ L := arbVL_le cW L
  have hlog : Nat.log2 (arbSL cW L + 2) ≤ Nat.log2 L + 2 := by
    have h1 : arbSL cW L + 2 < 2 ^ (Nat.log2 L + 2) := by
      have hL1 : L + 1 ≤ 2 ^ (Nat.log2 L + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
      have h2 : 2 ^ (Nat.log2 L + 1) * 2 = 2 ^ (Nat.log2 L + 2) :=
        (pow_succ 2 (Nat.log2 L + 1)).symm
      dsimp only [arbSL_eq]; omega
    exact le_of_lt ((Nat.log2_lt (by omega)).mpr h1)
  dsimp only [berkLog_eq]; omega

theorem arbCircuitUniform_fanIn_le (cW L : ℕ) :
    ((arbCircuitUniform cW).block L).fanInBound ≤
      max (arbWtot cW L) (immStepFanIn (arbP2L cW L) (berkN2 (arbSL cW L) (arbDL cW L))) := by
  rw [arbCircuitUniform_block]
  dsimp only [arbL5Uniform, arbL1Uniform, arbL2Uniform, arbL3Uniform,
    arbL4Uniform, arbL6Uniform, arbL7Uniform,
    UniformBlockSpec.padRight_block, UniformBlockSpec.oneLayer_block,
    LayeredBlock.seq_fanInBound, LayeredBlock.padRight_fanInBound, LayeredBlock.oneLayer_fanInBound]
  rw [litExpandUniform_fanIn, parBerkUniform_fanIn, arbP2L_eq]
  have hw := arbWtot_pos cW L
  omega

/-! ### 4. 1-Layer Arc-Reversing Input Route for Out-Arborescences -/

/-- Source-wire routing map swapping `(u, v) ↔ (v, u)` in adjacency, input weights, and query
weights of an encoded weighted digraph query of length `L = arbQueryLen cW V`. -/
@[expose] def arbRevSrc (cW L dst : ℕ) : Option ℕ :=
  let V := arbVL cW L
  let bIn := arbBInL cW L
  let bW := arbBWL cW L
  let nInst := arbNInstL cW L
  let offT := arbOffTL cW L
  if L = arbQueryLen cW V ∧ 1 ≤ V ∧ dst < L then
    if dst < V then some dst
    else if dst < V + V * V then
      let e := dst - V
      some (V + (e % V) * V + e / V)
    else if dst < nInst then
      if 0 < bIn then
        let rel := dst - (V + V * V)
        let e := rel / bIn
        some (V + V * V + ((e % V) * V + e / V) * bIn + rel % bIn)
      else none
    else if dst < offT then
      let rel := dst - nInst
      let e := rel / bW
      some (nInst + ((e % V) * V + e / V) * bW + rel % bW)
    else some dst
  else none

theorem arbRevSrc_eq (cW L dst : ℕ) :
    arbRevSrc cW L dst =
      let V := arbVL cW L
      let bIn := arbBInL cW L
      let bW := arbBWL cW L
      let nInst := arbNInstL cW L
      let offT := arbOffTL cW L
      if L = arbQueryLen cW V ∧ 1 ≤ V ∧ dst < L then
        if dst < V then some dst
        else if dst < V + V * V then
          let e := dst - V
          some (V + (e % V) * V + e / V)
        else if dst < nInst then
          if 0 < bIn then
            let rel := dst - (V + V * V)
            let e := rel / bIn
            some (V + V * V + ((e % V) * V + e / V) * bIn + rel % bIn)
          else none
        else if dst < offT then
          let rel := dst - nInst
          let e := rel / bW
          some (nInst + ((e % V) * V + e / V) * bW + rel % bW)
        else some dst
      else none := rfl

/-- 1-layer logspace-uniform routing block reversing all digraph arcs in an encoded query. -/
@[expose] def arbRevRouteUniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  UniformBlockSpec.routeLayer (encB := encNat) (arbWtot cW) (arbRevSrc cW) (fun _ _ => false)
    (budget_arbWtot cW)
    (by
      have hL := th2_L; have hdst := th2_dst
      have hV := lift2 (budget_arbVL cW); have hbIn := lift2 (budget_arbBInL cW)
      have hbW := lift2 (budget_arbBWL cW); have hnI := lift2 (budget_arbNInstL cW)
      have hoT := lift2 (budget_arbOffTL cW)
      have hQL := budget_comp_linear (budget_arbQueryLen cW) hV
      have h0 : ComputableInSpace (fun _ : ℕ × ℕ => (0 : ℕ))
          (encPair encNat encNat) encNat (fun p => (encPair encNat encNat p).length) :=
        budget_const (encB := encNat) 0
      have h1 : ComputableInSpace (fun _ : ℕ × ℕ => (1 : ℕ))
          (encPair encNat encNat) encNat (fun p => (encPair encNat encNat p).length) :=
        budget_const (encB := encNat) 1
      have hNone : ComputableInSpace (fun _ : ℕ × ℕ => (none : Option ℕ))
          (encPair encNat encNat) (encOption encNat) (fun p => (encPair encNat encNat p).length) :=
        budget_const (encB := encOption encNat) none
      have hV2 := budget_natMul hV hV
      have hVV2 := budget_natAdd hV hV2
      -- Adjacency swap
      have heA := budget_natSub hdst hV
      have hAdj := budget_optionSome (budget_natAdd (budget_natAdd hV
        (budget_natMul (budget_natMod heA hV) hV)) (budget_natDiv heA hV))
      -- Input weights swap
      have hrelI := budget_natSub hdst hVV2
      have heI := budget_natDiv hrelI hbIn
      have hWIn := budget_ite (budget_natLt h0 hbIn)
        (budget_optionSome (budget_natAdd (budget_natAdd hVV2
          (budget_natMul (budget_natAdd (budget_natMul (budget_natMod heI hV) hV)
            (budget_natDiv heI hV)) hbIn)) (budget_natMod hrelI hbIn))) hNone
      -- Query weights swap
      have hrelQ := budget_natSub hdst hnI
      have heQ := budget_natDiv hrelQ hbW
      have hWQ := budget_optionSome (budget_natAdd (budget_natAdd hnI
        (budget_natMul (budget_natAdd (budget_natMul (budget_natMod heQ hV) hV)
          (budget_natDiv heQ hV)) hbW)) (budget_natMod hrelQ hbW))
      have hcond := budget_boolAnd (budget_natEq hL hQL)
        (budget_boolAnd (budget_natLe h1 hV) (budget_natLt hdst hL))
      have hfull := budget_ite hcond
        (budget_ite (budget_natLt hdst hV) (budget_optionSome hdst)
          (budget_ite (budget_natLt hdst hVV2) hAdj
            (budget_ite (budget_natLt hdst hnI) hWIn
              (budget_ite (budget_natLt hdst hoT) hWQ (budget_optionSome hdst))))) hNone
      refine hfull.of_enc_eq fun p => congrArg (encOption encNat) ?_
      unfold arbRevSrc; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

theorem arbRevRouteUniform_block (cW L : ℕ) :
    (arbRevRouteUniform cW).block L =
      LayeredBlock.routeLayer (arbWtot cW L) (arbRevSrc cW L) (fun _ => false) := rfl

/-- Complete 9-stage logspace-uniform `TC¹` block deciding weighted spanning out-arborescence
queries on `WeightedDigraphInst cW`. -/
@[expose] def arbOutCircuitUniform (cW : ℕ) : UniformBlockSpec encNat (arbWtot cW) :=
  (arbRevRouteUniform cW).seq (arbCircuitUniform cW)

theorem arbOutCircuitUniform_block (cW L : ℕ) :
    (arbOutCircuitUniform cW).block L =
      ((arbRevRouteUniform cW).block L).seq ((arbCircuitUniform cW).block L) := rfl

end ArbLayers

end Papers.arxiv_2512_09374
