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

public import Papers.arxiv_2512_09374.SearchApplicationsPlanarCircuitA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Logspace-Uniform `TC¹` Circuit for Weighted Planar Matching & Red-Blue Exact Matching

Stages 5c–9 and assembly of the unified logspace-uniform `TC¹` block
`planarCircuitUniform cW isRB` deciding both weighted planar perfect matching (`isRB = false`,
Corollary `cor:srchalgos` Part 1) and weighted planar red-blue exact matching (`isRB = true`,
Corollary `cor:srchalgos` Part 2). Stages 1–5b live in `SearchApplicationsPlanarCircuitA`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

section PlanarLayers

/-- Stage 5c: computes `thrLe`, `kRedEq`, `compEven`, and the 4 signed edge-entry flags
`ePlus0, ePlus1, eMinus0, eMinus1`. -/
@[expose] def plS5cWW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let m := plML cW isRB L
  let V := plVL cW isRB L
  let B := plBL cW isRB L
  let MB := plMBL cW isRB L
  let o5bT := plOff5bT cW isRB L
  let o5bK := plOff5bK cW isRB L
  let o5bE0 := plOff5bE0 cW isRB L
  let o5bE1 := plOff5bE1 cW isRB L
  let o5bOP := plOff5bOriP cW isRB L
  let o5bON := plOff5bOriN cW isRB L
  let o5bSz := plOff5bSz cW isRB L
  let o5cK := plOff5cK cW isRB L
  let o5cEv := plOff5cEven cW isRB L
  let o5cP0 := plOff5cP0 cW isRB L
  let blk := plBlk5c cW isRB L
  let s5c := plS5cEnd cW isRB L
  if dst < o5cK then
    if o5bT + dst ≤ src ∧ src < o5bT + B then 1 else 0
  else if dst < o5cEv then
    if src = o5bK + (dst - o5cK) then 1 else 0
  else if dst < o5cP0 then
    let u := dst - o5cEv
    if o5bSz + u * (m + 1) ≤ src ∧ src < o5bSz + (u + 1) * (m + 1) then 1 else 0
  else if dst < s5c then
    let rel := dst - o5cP0
    let kind := rel / blk
    let idx := rel % blk
    let d := idx % MB
    let q1 := idx / MB
    let v := q1 % V
    let q2 := q1 / V
    let u := q2 % V
    let e := q2 / V
    let wE0 := o5bE0 + e * V + (if kind = 0 ∨ kind = 2 then u else v)
    let wE1 := o5bE1 + e * V + (if kind = 0 ∨ kind = 2 then v else u)
    let wOri := (if kind = 0 ∨ kind = 3 then o5bOP else o5bON) + e
    let wExp := e * MB + d
    if src = wE0 ∨ src = wE1 ∨ src = wOri ∨ src = wExp then 1 else 0
  else 0

theorem plS5cWW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS5cWW cW isRB L dst src =
      let m := plML cW isRB L
      let V := plVL cW isRB L
      let B := plBL cW isRB L
      let MB := plMBL cW isRB L
      let o5bT := plOff5bT cW isRB L
      let o5bK := plOff5bK cW isRB L
      let o5bE0 := plOff5bE0 cW isRB L
      let o5bE1 := plOff5bE1 cW isRB L
      let o5bOP := plOff5bOriP cW isRB L
      let o5bON := plOff5bOriN cW isRB L
      let o5bSz := plOff5bSz cW isRB L
      let o5cK := plOff5cK cW isRB L
      let o5cEv := plOff5cEven cW isRB L
      let o5cP0 := plOff5cP0 cW isRB L
      let blk := plBlk5c cW isRB L
      let s5c := plS5cEnd cW isRB L
      if dst < o5cK then
        if o5bT + dst ≤ src ∧ src < o5bT + B then 1 else 0
      else if dst < o5cEv then
        if src = o5bK + (dst - o5cK) then 1 else 0
      else if dst < o5cP0 then
        let u := dst - o5cEv
        if o5bSz + u * (m + 1) ≤ src ∧ src < o5bSz + (u + 1) * (m + 1) then 1 else 0
      else if dst < s5c then
        let rel := dst - o5cP0
        let kind := rel / blk
        let idx := rel % blk
        let d := idx % MB
        let q1 := idx / MB
        let v := q1 % V
        let q2 := q1 / V
        let u := q2 % V
        let e := q2 / V
        let wE0 := o5bE0 + e * V + (if kind = 0 ∨ kind = 2 then u else v)
        let wE1 := o5bE1 + e * V + (if kind = 0 ∨ kind = 2 then v else u)
        let wOri := (if kind = 0 ∨ kind = 3 then o5bOP else o5bON) + e
        let wExp := e * MB + d
        if src = wE0 ∨ src = wE1 ∨ src = wOri ∨ src = wExp then 1 else 0
      else 0 := rfl

/-- Planar matching `TC^1` stage `S5c` gate-threshold function. -/
@[expose] def plS5cTh (cW : ℕ) (isRB : Bool) (L dst : ℕ) : ℕ :=
  if dst < plOff5cP0 cW isRB L then 1
  else if dst < plS5cEnd cW isRB L then 4
  else 1

theorem plS5cTh_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS5cTh cW isRB L dst =
      if dst < plOff5cP0 cW isRB L then 1
      else if dst < plS5cEnd cW isRB L then 4
      else 1 := rfl

theorem plS5cWW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS5cWW cW isRB L dst src ≤ 1 := by
  unfold plS5cWW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S5c` uniform `TC^1` block specification. -/
@[expose] def plS5cUniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS5cWW cW isRB) (plS5cTh cW isRB)
    (fun _ _ => false) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS5cWW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hdst := pww3_dst; have hsrc := pww3_src
      have hm1 := budget_natSucc (plift3 (budget_plML cW isRB))
      have hV := plift3 (budget_plVL cW isRB); have hB := plift3 (budget_plBL cW isRB)
      have hMB := plift3 (budget_plMBL cW isRB)
      have ho5bT := plift3 (budget_plOff5bT cW isRB); have ho5bK := plift3 (budget_plOff5bK cW isRB)
      have ho5bE0 := plift3 (budget_plOff5bE0 cW isRB); have ho5bE1 :=
        plift3 (budget_plOff5bE1 cW isRB)
      have ho5bOP := plift3 (budget_plOff5bOriP cW isRB)
      have ho5bON := plift3 (budget_plOff5bOriN cW isRB)
      have ho5bSz := plift3 (budget_plOff5bSz cW isRB)
      have ho5cK := plift3 (budget_plBL cW isRB)
      have ho5cEv := plift3 (budget_plOff5cEven cW isRB)
      have ho5cP0 := plift3 (budget_plOff5cP0 cW isRB)
      have hblk := plift3 (budget_plBlk5c cW isRB); have hs5c := plift3 (budget_plS5cEnd cW isRB)
      have h0 := pconst3 0; have h1 := pconst3 1
      have h2 := pconst3 2; have h3 := pconst3 3
      have hu3 := budget_natSub hdst ho5cEv
      have hreg3 := budget_ite (budget_boolAnd
        (budget_natLe (budget_natAdd ho5bSz (budget_natMul hu3 hm1)) hsrc)
        (budget_natLt hsrc (budget_natAdd ho5bSz (budget_natMul (budget_natSucc hu3) hm1)))) h1 h0
      have hrel := budget_natSub hdst ho5cP0
      have hkind := budget_natDiv hrel hblk; have hidx := budget_natMod hrel hblk
      have hd := budget_natMod hidx hMB; have hq1 := budget_natDiv hidx hMB
      have hv := budget_natMod hq1 hV; have hq2 := budget_natDiv hq1 hV
      have hu := budget_natMod hq2 hV; have he := budget_natDiv hq2 hV
      have hk02 := budget_boolOr (budget_natEq hkind h0) (budget_natEq hkind h2)
      have hk03 := budget_boolOr (budget_natEq hkind h0) (budget_natEq hkind h3)
      have hwE0 := budget_natAdd (budget_natAdd ho5bE0 (budget_natMul he hV))
        (budget_ite hk02 hu hv)
      have hwE1 := budget_natAdd (budget_natAdd ho5bE1 (budget_natMul he hV))
        (budget_ite hk02 hv hu)
      have hwOri := budget_natAdd (budget_ite hk03 ho5bOP ho5bON) he
      have hwExp := budget_natAdd (budget_natMul he hMB) hd
      have hreg4 := budget_ite (budget_boolOr (budget_natEq hsrc hwE0)
        (budget_boolOr (budget_natEq hsrc hwE1)
          (budget_boolOr (budget_natEq hsrc hwOri) (budget_natEq hsrc hwExp)))) h1 h0
      have hfull := budget_ite (budget_natLt hdst ho5cK)
        (budget_ite (budget_boolAnd (budget_natLe (budget_natAdd ho5bT hdst) hsrc)
          (budget_natLt hsrc (budget_natAdd ho5bT hB))) h1 h0)
        (budget_ite (budget_natLt hdst ho5cEv)
          (budget_ite (budget_natEq hsrc (budget_natAdd ho5bK (budget_natSub hdst ho5cK))) h1 h0)
          (budget_ite (budget_natLt hdst ho5cP0) hreg3
            (budget_ite (budget_natLt hdst hs5c) hreg4 h0)))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS5cWW; dsimp only [plOff5cK_eq]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])
    (by
      have hdst := pth2_dst
      have ho5cP0 := plift2 (budget_plOff5cP0 cW isRB); have hs5c :=
        plift2 (budget_plS5cEnd cW isRB)
      have h1 := pconst2 1; have h4 := pconst2 4
      refine (budget_ite (budget_natLt hdst ho5cP0) h1
        (budget_ite (budget_natLt hdst hs5c) h4 h1)).of_enc_eq fun p => congrArg encNat ?_
      unfold plS5cTh; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 6: prepares carry `[0, B + mult + 1)` (`thrLe`, `kRedEq`, `allEven`) and `EncodesPolyMat`
for `kasteleynMatrix` truncated at degree `3 * Ddeg` across all primes `p ≤ Pmax`. -/
@[expose] def plS6WW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let V := plVL cW isRB L
  let B := plBL cW isRB L
  let mult := plMultL cW isRB L
  let MB := plMBL cW isRB L
  let D3 := 3 * plDdegL cW isRB L + 1
  let o5cEv := plOff5cEven cW isRB L
  let o5cP0 := plOff5cP0 cW isRB L
  let blk := plBlk5c cW isRB L
  let s5c := plS5cEnd cW isRB L
  let carry := plCarry6L cW isRB L
  let copyW := plCopyWL cW isRB L
  let psW := plPSWL cW isRB L
  if dst < B + mult then
    if src = dst then 1 else 0
  else if dst = B + mult then
    if o5cEv ≤ src ∧ src < o5cP0 then 1 else 0
  else if dst < psW then
    let rel := dst - carry
    let p := rel / copyW
    let w := rel % copyW
    let p' := effPrime p
    if w < V * V * D3 * p' then
      let c := w % p'
      let q1 := w / p'
      let d := q1 % D3
      let ent := q1 / D3
      let i := ent / V
      let j := ent % V
      if d < MB ∧ o5cP0 ≤ src ∧ src < s5c then
        let srel := src - o5cP0
        let skind := srel / blk
        let sidx := srel % blk
        let sd := sidx % MB
        let sq1 := sidx / MB
        let sj := sq1 % V
        let si := (sq1 / V) % V
        if si = i ∧ sj = j ∧ sd = d then
          if c = 1 then (if skind < 2 then 1 else 0)
          else if c = p' - 1 then (if 2 ≤ skind then 1 else 0)
          else if c = 0 then 1
          else 0
        else 0
      else 0
    else 0
  else 0

theorem plS6WW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS6WW cW isRB L dst src =
      let V := plVL cW isRB L
      let B := plBL cW isRB L
      let mult := plMultL cW isRB L
      let MB := plMBL cW isRB L
      let D3 := 3 * plDdegL cW isRB L + 1
      let o5cEv := plOff5cEven cW isRB L
      let o5cP0 := plOff5cP0 cW isRB L
      let blk := plBlk5c cW isRB L
      let s5c := plS5cEnd cW isRB L
      let carry := plCarry6L cW isRB L
      let copyW := plCopyWL cW isRB L
      let psW := plPSWL cW isRB L
      if dst < B + mult then
        if src = dst then 1 else 0
      else if dst = B + mult then
        if o5cEv ≤ src ∧ src < o5cP0 then 1 else 0
      else if dst < psW then
        let rel := dst - carry
        let p := rel / copyW
        let w := rel % copyW
        let p' := effPrime p
        if w < V * V * D3 * p' then
          let c := w % p'
          let q1 := w / p'
          let d := q1 % D3
          let ent := q1 / D3
          let i := ent / V
          let j := ent % V
          if d < MB ∧ o5cP0 ≤ src ∧ src < s5c then
            let srel := src - o5cP0
            let skind := srel / blk
            let sidx := srel % blk
            let sd := sidx % MB
            let sq1 := sidx / MB
            let sj := sq1 % V
            let si := (sq1 / V) % V
            if si = i ∧ sj = j ∧ sd = d then
              if c = 1 then (if skind < 2 then 1 else 0)
              else if c = p' - 1 then (if 2 ≤ skind then 1 else 0)
              else if c = 0 then 1
              else 0
            else 0
          else 0
        else 0
      else 0 := rfl

/-- Planar matching `TC^1` stage `S6` gate-threshold function. -/
@[expose] def plS6Th (cW : ℕ) (isRB : Bool) (L dst : ℕ) : ℕ :=
  let V := plVL cW isRB L
  let B := plBL cW isRB L
  let mult := plMultL cW isRB L
  let MB := plMBL cW isRB L
  let D3 := 3 * plDdegL cW isRB L + 1
  let carry := plCarry6L cW isRB L
  let copyW := plCopyWL cW isRB L
  let psW := plPSWL cW isRB L
  if dst < B + mult then 1
  else if dst = B + mult then V
  else if dst < psW then
    let rel := dst - carry
    let p := rel / copyW
    let w := rel % copyW
    let p' := effPrime p
    if w < V * V * D3 * p' then
      let c := w % p'
      let d := (w / p') % D3
      if MB ≤ d ∧ c = 0 then 0 else 1
    else 1
  else 1

theorem plS6Th_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS6Th cW isRB L dst =
      let V := plVL cW isRB L; let B := plBL cW isRB L; let mult := plMultL cW isRB L
      let MB := plMBL cW isRB L; let D3 := 3 * plDdegL cW isRB L + 1
      let carry := plCarry6L cW isRB L; let copyW := plCopyWL cW isRB L
      let psW := plPSWL cW isRB L
      if dst < B + mult then 1
      else if dst = B + mult then V
      else if dst < psW then
        let rel := dst - carry; let p := rel / copyW; let w := rel % copyW; let p' := effPrime p
        if w < V * V * D3 * p' then
          if MB ≤ (w / p') % D3 ∧ w % p' = 0 then 0 else 1
        else 1
      else 1 := rfl

/-- Planar matching `TC^1` stage `S6` gate-negation flag. -/
@[expose] def plS6Neg (cW : ℕ) (isRB : Bool) (L dst : ℕ) : Bool :=
  let V := plVL cW isRB L
  let MB := plMBL cW isRB L
  let D3 := 3 * plDdegL cW isRB L + 1
  let carry := plCarry6L cW isRB L
  let copyW := plCopyWL cW isRB L
  let psW := plPSWL cW isRB L
  if carry ≤ dst ∧ dst < psW then
    let rel := dst - carry
    let p := rel / copyW
    let w := rel % copyW
    let p' := effPrime p
    if w < V * V * D3 * p' then
      decide ((w / p') % D3 < MB ∧ w % p' = 0)
    else false
  else false

theorem plS6Neg_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS6Neg cW isRB L dst =
      let V := plVL cW isRB L; let MB := plMBL cW isRB L; let D3 := 3 * plDdegL cW isRB L + 1
      let carry := plCarry6L cW isRB L; let copyW := plCopyWL cW isRB L
      let psW := plPSWL cW isRB L
      if carry ≤ dst ∧ dst < psW then
        let rel := dst - carry; let p := rel / copyW; let w := rel % copyW; let p' := effPrime p
        if w < V * V * D3 * p' then decide ((w / p') % D3 < MB ∧ w % p' = 0) else false
      else false := rfl

theorem plS6WW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS6WW cW isRB L dst src ≤ 1 := by
  unfold plS6WW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S6` uniform `TC^1` block specification. -/
@[expose] def plS6Uniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS6WW cW isRB) (plS6Th cW isRB)
    (plS6Neg cW isRB) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS6WW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hdst := pww3_dst; have hsrc := pww3_src
      have hV := plift3 (budget_plVL cW isRB); have hB := plift3 (budget_plBL cW isRB)
      have hMult := plift3 (budget_plMultL cW isRB); have hMB := plift3 (budget_plMBL cW isRB)
      have hD3 := budget_natSucc (budget_natMul (pconst3 3)
        (plift3 (budget_plDdegL cW isRB)))
      have ho5cEv := plift3 (budget_plOff5cEven cW isRB)
      have ho5cP0 := plift3 (budget_plOff5cP0 cW isRB)
      have hblk := plift3 (budget_plBlk5c cW isRB); have hs5c := plift3 (budget_plS5cEnd cW isRB)
      have hcarry := plift3 (budget_plCarry6L cW isRB); have hCW := plift3 (budget_plCopyWL cW isRB)
      have hPS := plift3 (budget_plPSWL cW isRB)
      have h0 := pconst3 0; have h1 := pconst3 1
      have h2 := pconst3 2
      have hBM := budget_natAdd hB hMult
      have hrel := budget_natSub hdst hcarry
      have hp' := budget_effPrime (budget_natDiv hrel hCW)
      have hw := budget_natMod hrel hCW
      have hc := budget_natMod hw hp'; have hq1 := budget_natDiv hw hp'
      have hd := budget_natMod hq1 hD3; have hent := budget_natDiv hq1 hD3
      have hi := budget_natDiv hent hV; have hj := budget_natMod hent hV
      have hsrel := budget_natSub hsrc ho5cP0
      have hsk := budget_natDiv hsrel hblk; have hsidx := budget_natMod hsrel hblk
      have hsd := budget_natMod hsidx hMB; have hsq1 := budget_natDiv hsidx hMB
      have hsj := budget_natMod hsq1 hV; have hsi := budget_natMod (budget_natDiv hsq1 hV) hV
      have hbr := budget_ite (budget_natEq hc h1) (budget_ite (budget_natLt hsk h2) h1 h0)
        (budget_ite (budget_natEq hc (budget_natPred hp')) (budget_ite (budget_natLe h2 hsk) h1 h0)
          (budget_ite (budget_natEq hc h0) h1 h0))
      have hcondS := budget_boolAnd (budget_natLt hd hMB)
        (budget_boolAnd (budget_natLe ho5cP0 hsrc) (budget_natLt hsrc hs5c))
      have hmatch := budget_boolAnd (budget_natEq hsi hi)
        (budget_boolAnd (budget_natEq hsj hj) (budget_natEq hsd hd))
      have hwLim := budget_natMul (budget_natMul (budget_natMul hV hV) hD3) hp'
      have hfull := budget_ite (budget_natLt hdst hBM)
        (budget_ite (budget_natEq hsrc hdst) h1 h0)
        (budget_ite (budget_natEq hdst hBM)
          (budget_ite (budget_boolAnd (budget_natLe ho5cEv hsrc) (budget_natLt hsrc ho5cP0)) h1 h0)
          (budget_ite (budget_natLt hdst hPS)
            (budget_ite (budget_natLt hw hwLim)
              (budget_ite hcondS (budget_ite hmatch hbr h0) h0) h0) h0))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS6WW; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hdst := pth2_dst
      have hV := plift2 (budget_plVL cW isRB); have hB := plift2 (budget_plBL cW isRB)
      have hMult := plift2 (budget_plMultL cW isRB); have hMB := plift2 (budget_plMBL cW isRB)
      have hD3 := budget_natSucc (budget_natMul (pconst2 3)
        (plift2 (budget_plDdegL cW isRB)))
      have hcarry := plift2 (budget_plCarry6L cW isRB); have hCW := plift2 (budget_plCopyWL cW isRB)
      have hPS := plift2 (budget_plPSWL cW isRB)
      have h0 := pconst2 0; have h1 := pconst2 1
      have hBM := budget_natAdd hB hMult
      have hrel := budget_natSub hdst hcarry
      have hp' := budget_effPrime (budget_natDiv hrel hCW)
      have hw := budget_natMod hrel hCW
      have hc := budget_natMod hw hp'; have hd := budget_natMod (budget_natDiv hw hp') hD3
      have hwLim := budget_natMul (budget_natMul (budget_natMul hV hV) hD3) hp'
      have hfull := budget_ite (budget_natLt hdst hBM) h1
        (budget_ite (budget_natEq hdst hBM) hV
          (budget_ite (budget_natLt hdst hPS)
            (budget_ite (budget_natLt hw hwLim)
              (budget_ite (budget_boolAnd (budget_natLe hMB hd) (budget_natEq hc h0))
                h0 h1) h1) h1))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS6Th; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hdst := pth2_dst
      have hV := plift2 (budget_plVL cW isRB); have hMB := plift2 (budget_plMBL cW isRB)
      have hD3 := budget_natSucc (budget_natMul (pconst2 3)
        (plift2 (budget_plDdegL cW isRB)))
      have hcarry := plift2 (budget_plCarry6L cW isRB); have hCW := plift2 (budget_plCopyWL cW isRB)
      have hPS := plift2 (budget_plPSWL cW isRB)
      have h0 := pconst2 0
      have hrel := budget_natSub hdst hcarry
      have hp' := budget_effPrime (budget_natDiv hrel hCW)
      have hw := budget_natMod hrel hCW
      have hwLim := budget_natMul (budget_natMul (budget_natMul hV hV) hD3) hp'
      have hfull := budget_ite (budget_boolAnd (budget_natLe hcarry hdst) (budget_natLt hdst hPS))
        (budget_ite (budget_natLt hw hwLim)
          (budget_boolAnd (budget_natLt (budget_natMod (budget_natDiv hw hp') hD3) hMB)
            (budget_natEq (budget_natMod hw hp') h0))
          (budget_const (encB := encBool) false))
        (budget_const (encB := encBool) false)
      refine hfull.of_enc_eq fun p => congrArg encBool ?_
      unfold plS6Neg
      by_cases h1 : plCarry6L cW isRB p.1 ≤ p.2 ∧ p.2 < plPSWL cW isRB p.1
      · simp only [h1, Bool.and_eq_true, decide_eq_true_eq]
        set w := (p.2 - plCarry6L cW isRB p.1) % plCopyWL cW isRB p.1
        set p' := effPrime ((p.2 - plCarry6L cW isRB p.1) / plCopyWL cW isRB p.1)
        by_cases h2 : w < plVL cW isRB p.1 * plVL cW isRB p.1 * (3 * plDdegL cW isRB p.1 + 1) * p'
        · simp only [h2, ↓reduceIte]
          by_cases h3 : (w / p') % (3 * plDdegL cW isRB p.1 + 1) < plMBL cW isRB p.1 <;>
            by_cases h4 : w % p' = 0 <;> simp [h3, h4]
        · simp [h2]
      · simp only [h1, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte])

/-- Stage 7: parallel Berkowitz determinant + binomial square root across all primes `p ≤ Pmax`. -/
@[expose] def plS7Uniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  (parBerkDetSqrtUniform (plCarry6L cW isRB) (plPmaxL cW isRB) (plVL cW isRB) (plDdegL cW isRB)
    (budget_plCarry6L cW isRB) (budget_plPmaxL cW isRB) (budget_plVL cW isRB)
    (budget_plDdegL cW isRB)).padRight (plWtot cW isRB)
    (fun L => by dsimp only [plWtot_eq, plPSWL_eq]; omega) (budget_plWtot cW isRB)

/-- Stage 8: computes `hit[p, d] := allEven ∧ d / mult ≤ thr ∧ d % mult = kRed ∧ f.coeff d ≠ 0`
for `p ≤ Pmax`, `p.Prime`, `2 * Ddeg < p`, `d < mult * B`. -/
@[expose] def plS8WW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let B := plBL cW isRB L
  let mult := plMultL cW isRB L
  let MB := plMBL cW isRB L
  let Ddeg := plDdegL cW isRB L
  let carry := plCarry6L cW isRB L
  let copyW := plCopyWL cW isRB L
  let s8 := plS8End cW isRB L
  if dst < s8 then
    let p := dst / MB
    let d := dst % MB
    if p.Prime ∧ 2 * Ddeg < p then
      if src = B + mult ∨ src = d / mult ∨ src = B + d % mult ∨
          src = carry + p * copyW + d then 1 else 0
    else 0
  else 0

theorem plS8WW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS8WW cW isRB L dst src =
      let B := plBL cW isRB L
      let mult := plMultL cW isRB L
      let MB := plMBL cW isRB L
      let Ddeg := plDdegL cW isRB L
      let carry := plCarry6L cW isRB L
      let copyW := plCopyWL cW isRB L
      let s8 := plS8End cW isRB L
      if dst < s8 then
        let p := dst / MB
        let d := dst % MB
        if p.Prime ∧ 2 * Ddeg < p then
          if src = B + mult ∨ src = d / mult ∨ src = B + d % mult ∨
              src = carry + p * copyW + d then 1 else 0
        else 0
      else 0 := rfl

/-- Planar matching `TC^1` stage `S8` gate-threshold function. -/
@[expose] def plS8Th (cW : ℕ) (isRB : Bool) (L dst : ℕ) : ℕ :=
  let MB := plMBL cW isRB L
  let Ddeg := plDdegL cW isRB L
  let s8 := plS8End cW isRB L
  if dst < s8 then
    let p := dst / MB
    if p.Prime ∧ 2 * Ddeg < p then 4 else 1
  else 1

theorem plS8Th_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS8Th cW isRB L dst =
      let MB := plMBL cW isRB L
      let Ddeg := plDdegL cW isRB L
      let s8 := plS8End cW isRB L
      if dst < s8 then
        let p := dst / MB
        if p.Prime ∧ 2 * Ddeg < p then 4 else 1
      else 1 := rfl

theorem plS8WW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS8WW cW isRB L dst src ≤ 1 := by
  unfold plS8WW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S8` uniform `TC^1` block specification. -/
@[expose] def plS8Uniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS8WW cW isRB) (plS8Th cW isRB)
    (fun _ _ => false) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS8WW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hdst := pww3_dst; have hsrc := pww3_src
      have hB := plift3 (budget_plBL cW isRB); have hMult := plift3 (budget_plMultL cW isRB)
      have hMB := plift3 (budget_plMBL cW isRB); have hD := plift3 (budget_plDdegL cW isRB)
      have hcarry := plift3 (budget_plCarry6L cW isRB); have hCW := plift3 (budget_plCopyWL cW isRB)
      have hs8 := plift3 (budget_plS8End cW isRB)
      have h0 := pconst3 0; have h1 := pconst3 1
      have h2 := pconst3 2
      have hp := budget_natDiv hdst hMB; have hd := budget_natMod hdst hMB
      have hcond := budget_boolAnd (budget_comp_linear ComputableInSpace.natPrime hp)
        (budget_natLt (budget_natMul h2 hD) hp)
      have hw4 := budget_natAdd (budget_natAdd hcarry (budget_natMul hp hCW)) hd
      have hhit := budget_boolOr (budget_natEq hsrc (budget_natAdd hB hMult))
        (budget_boolOr (budget_natEq hsrc (budget_natDiv hd hMult))
          (budget_boolOr (budget_natEq hsrc (budget_natAdd hB (budget_natMod hd hMult)))
            (budget_natEq hsrc hw4)))
      have hfull := budget_ite (budget_natLt hdst hs8)
        (budget_ite hcond (budget_ite hhit h1 h0) h0) h0
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS8WW; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])
    (by
      have hdst := pth2_dst
      have hMB := plift2 (budget_plMBL cW isRB); have hD := plift2 (budget_plDdegL cW isRB)
      have hs8 := plift2 (budget_plS8End cW isRB)
      have h1 := pconst2 1; have h2 := pconst2 2
      have h4 := pconst2 4
      have hp := budget_natDiv hdst hMB
      have hcond := budget_boolAnd (budget_comp_linear ComputableInSpace.natPrime hp)
        (budget_natLt (budget_natMul h2 hD) hp)
      have hfull := budget_ite (budget_natLt hdst hs8) (budget_ite hcond h4 h1) h1
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS8Th; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 9: final OR over all `hit[p, d]` onto output wire `0`, rejecting invalid lengths. -/
@[expose] def plS9WW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let m := plML cW isRB L
  if dst = 0 ∧ L = planarQueryLen cW isRB m ∧ 1 ≤ m ∧ src < plS8End cW isRB L then 1 else 0

theorem plS9WW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS9WW cW isRB L dst src =
      let m := plML cW isRB L
      if dst = 0 ∧ L = planarQueryLen cW isRB m ∧ 1 ≤ m ∧ src < plS8End cW isRB L then 1 else 0 :=
        rfl

theorem plS9WW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS9WW cW isRB L dst src ≤ 1 := by
  unfold plS9WW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S9` uniform `TC^1` block specification. -/
@[expose] def plS9Uniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS9WW cW isRB) (fun _ _ => 1)
    (fun _ _ => false) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS9WW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hL := pww3_L; have hdst := pww3_dst; have hsrc := pww3_src
      have hm := plift3 (budget_plML cW isRB)
      have hQL := budget_comp_linear (budget_planarQueryLen cW isRB) hm
      have hs8 := plift3 (budget_plS8End cW isRB)
      have h0 := pconst3 0; have h1 := pconst3 1
      have hcond := budget_boolAnd (budget_natIsZero hdst)
        (budget_boolAnd (budget_natEq hL hQL)
          (budget_boolAnd (budget_natLe h1 hm) (budget_natLt hsrc hs8)))
      refine (budget_ite hcond h1 h0).of_enc_eq fun p => congrArg encNat ?_
      unfold plS9WW; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1) (budget_const (encB := encBool) false)

/-- Complete unified logspace-uniform `TC¹` block deciding weighted planar perfect matching
(`isRB = false`) and weighted planar red-blue exact matching (`isRB = true`). -/
@[expose] def planarCircuitUniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB)
  :=
  (((((((((((plS1Uniform cW isRB).seq (plS2Uniform cW isRB)).seq (plS3aUniform cW isRB)).seq
    (plS3bUniform cW isRB)).seq (plS4Uniform cW isRB)).seq (plS5aUniform cW isRB)).seq
    (plS5bUniform cW isRB)).seq (plS5cUniform cW isRB)).seq (plS6Uniform cW isRB)).seq
    (plS7Uniform cW isRB)).seq (plS8Uniform cW isRB)).seq (plS9Uniform cW isRB)

private theorem ubs_seq_depth {α : Type} {encB : α ↪ List Bool} {W : α → ℕ}
    (A B : UniformBlockSpec encB W) (x : α) :
    ((A.seq B).block x).depth = (A.block x).depth + (B.block x).depth := rfl

private theorem ubs_seq_fanIn {α : Type} {encB : α ↪ List Bool} {W : α → ℕ}
    (A B : UniformBlockSpec encB W) (x : α) :
    ((A.seq B).block x).fanInBound = max (A.block x).fanInBound (B.block x).fanInBound := rfl

private theorem ubs_padRight_depth {α : Type} {encB : α ↪ List Bool} {W W' : α → ℕ}
    (A : UniformBlockSpec encB W) (h : ∀ x, W x ≤ W' x) (hW') (x : α) :
    ((A.padRight W' h hW').block x).depth = (A.block x).depth := rfl

private theorem ubs_padRight_fanIn {α : Type} {encB : α ↪ List Bool} {W W' : α → ℕ}
    (A : UniformBlockSpec encB W) (h : ∀ x, W x ≤ W' x) (hW') (x : α) :
    ((A.padRight W' h hW').block x).fanInBound = max (A.block x).fanInBound 1 := rfl

private theorem ubs_shift_depth {α : Type} {encB : α ↪ List Bool} {W : α → ℕ}
    (A : UniformBlockSpec encB W) (off : α → ℕ) (hoff) (x : α) :
    ((A.shift off hoff).block x).depth = (A.block x).depth := rfl

private theorem ubs_shift_fanIn {α : Type} {encB : α ↪ List Bool} {W : α → ℕ}
    (A : UniformBlockSpec encB W) (off : α → ℕ) (hoff) (x : α) :
    ((A.shift off hoff).block x).fanInBound = max (A.block x).fanInBound 1 := rfl

private theorem ubs_comap_depth {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {W : β → ℕ} (A : UniformBlockSpec encB W) (f : α → β)
    (hf : ComputableInSpace f encA encB (fun a => (encA a).length)) (x : α) :
    ((A.comap f hf).block x).depth = (A.block (f x)).depth := rfl

private theorem ubs_comap_fanIn {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {W : β → ℕ} (A : UniformBlockSpec encB W) (f : α → β)
    (hf : ComputableInSpace f encA encB (fun a => (encA a).length)) (x : α) :
    ((A.comap f hf).block x).fanInBound = (A.block (f x)).fanInBound := rfl

private theorem ubs_parBerkDetSqrt_depth {carryFn PmaxFn sFn DFn : ℕ → ℕ}
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length)) (L : ℕ) :
    ((parBerkDetSqrtUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD).block L).depth =
      8 * berkLog (sFn L) + 4 * sqrtLog (DFn L) + 12 := rfl

private theorem ubs_parBerkDetSqrt_fanIn {carryFn PmaxFn sFn DFn : ℕ → ℕ}
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length)) (L : ℕ) :
    ((parBerkDetSqrtUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD).block L).fanInBound =
      max (parSqrtFanInBound (PmaxFn L) (sFn L) (DFn L)) 1 := rfl

private theorem ubs_parRep_depth {α : Type} {encB : α ↪ List Bool} {K W D fB : α → ℕ}
    (inner : UniformBlockSpec (encPair encB encNat) (fun q => W q.1))
    (hD hF hK hW hDin hFin) (x : α) :
    ((UniformBlockSpec.parRep K W D fB inner hD hF hK hW hDin hFin).block x).depth = D x := rfl

private theorem ubs_parRep_fanIn {α : Type} {encB : α ↪ List Bool} {K W D fB : α → ℕ}
    (inner : UniformBlockSpec (encPair encB encNat) (fun q => W q.1))
    (hD hF hK hW hDin hFin) (x : α) :
    ((UniformBlockSpec.parRep K W D fB inner hD hF hK hW hDin hFin).block x).fanInBound =
      fB x := rfl

private theorem ubs_oneLayer_depth {α : Type} {encB : α ↪ List Bool} (W : α → ℕ)
    (ww : α → ℕ → ℕ → ℕ) (th : α → ℕ → ℕ) (ng : α → ℕ → Bool) (fB : α → ℕ)
    (hfb hW hfB hww hth hng) (x : α) :
    ((UniformBlockSpec.oneLayer (encB := encB) W ww th ng fB hfb hW hfB hww hth hng).block
      x).depth = 1 := rfl

private theorem ubs_oneLayer_fanIn {α : Type} {encB : α ↪ List Bool} (W : α → ℕ)
    (ww : α → ℕ → ℕ → ℕ) (th : α → ℕ → ℕ) (ng : α → ℕ → Bool) (fB : α → ℕ)
    (hfb hW hfB hww hth hng) (x : α) :
    ((UniformBlockSpec.oneLayer (encB := encB) W ww th ng fB hfb hW hfB hww hth hng).block
      x).fanInBound = fB x := rfl

private theorem ubs_routeLayer_depth {α : Type} {encB : α ↪ List Bool} (W : α → ℕ)
    (src : α → ℕ → Option ℕ) (const : α → ℕ → Bool) (hW hsrc hconst) (x : α) :
    ((UniformBlockSpec.routeLayer (encB := encB) W src const hW hsrc hconst).block x).depth =
      1 := rfl

private theorem ubs_routeLayer_fanIn {α : Type} {encB : α ↪ List Bool} (W : α → ℕ)
    (src : α → ℕ → Option ℕ) (const : α → ℕ → Bool) (hW hsrc hconst) (x : α) :
    ((UniformBlockSpec.routeLayer (encB := encB) W src const hW hsrc hconst).block
      x).fanInBound = 1 := rfl

private theorem ubs_boolImm_depth {α : Type} {encB : α ↪ List Bool} (s L : α → ℕ)
    (hs hL hLog) (x : α) :
    ((UniformBlockSpec.boolImm (encB := encB) s L hs hL hLog).block x).depth = L x * 2 := rfl

private theorem ubs_boolImm_fanIn {α : Type} {encB : α ↪ List Bool} (s L : α → ℕ)
    (hs hL hLog) (x : α) :
    ((UniformBlockSpec.boolImm (encB := encB) s L hs hL hLog).block x).fanInBound =
      (boolImmBlock (s x) (L x)).fanInBound := rfl

private theorem plS1_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS1Uniform cW isRB).block L).depth = 1 := rfl
private theorem plS2_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS2Uniform cW isRB).block L).depth = (kasteleynOriBlock (plEcapL cW isRB L)).depth := by
  rw [plS2Uniform_block]
  dsimp only [LayeredBlock.padRight_depth, LayeredBlock.shift_depth]
  rw [kasteleynOriUniformBlock_block]
private theorem plS3a_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS3aUniform cW isRB).block L).depth = 1 := rfl
private theorem plS3b_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS3bUniform cW isRB).block L).depth = 1 := rfl
private theorem plS4_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS4Uniform cW isRB).block L).depth = 2 * plLreachL cW isRB L := by
  rw [plS4Uniform_block]
  dsimp only [LayeredBlock.padRight_depth, LayeredBlock.shift_depth]
  rw [ubs_boolImm_depth]; omega
private theorem plS5a_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS5aUniform cW isRB).block L).depth = 1 := rfl
private theorem plS5b_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS5bUniform cW isRB).block L).depth = 1 := rfl
private theorem plS5c_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS5cUniform cW isRB).block L).depth = 1 := rfl
private theorem plS6_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS6Uniform cW isRB).block L).depth = 1 := rfl
private theorem plS7_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS7Uniform cW isRB).block L).depth =
      8 * berkLog (plVL cW isRB L) + 4 * sqrtLog (plDdegL cW isRB L) + 12 := by
  unfold plS7Uniform; rw [ubs_padRight_depth, ubs_parBerkDetSqrt_depth]
private theorem plS8_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS8Uniform cW isRB).block L).depth = 1 := rfl
private theorem plS9_depth (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS9Uniform cW isRB).block L).depth = 1 := rfl

private theorem plS1_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS1Uniform cW isRB).block L).fanInBound = 1 := rfl
private theorem plS2_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS2Uniform cW isRB).block L).fanInBound =
      max (max (kasteleynOriBlock (plEcapL cW isRB L)).fanInBound 1) 1 := by
  rw [plS2Uniform_block]
  dsimp only [LayeredBlock.padRight_fanInBound, LayeredBlock.shift_fanInBound]
  rw [kasteleynOriUniformBlock_block]
private theorem plS3a_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS3aUniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl
private theorem plS3b_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS3bUniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl
private theorem plS4_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS4Uniform cW isRB).block L).fanInBound =
      max (max (boolImmBlock (plVL cW isRB L) (plLreachL cW isRB L)).fanInBound 1) 1 := by
  rw [plS4Uniform_block]
  dsimp only [LayeredBlock.padRight_fanInBound, LayeredBlock.shift_fanInBound]
  rw [ubs_boolImm_fanIn]
private theorem plS5a_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS5aUniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl
private theorem plS5b_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS5bUniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl
private theorem plS5c_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS5cUniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl
private theorem plS6_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS6Uniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl
private theorem plS7_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS7Uniform cW isRB).block L).fanInBound =
      max (max (parSqrtFanInBound (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L)) 1)
        1 := by
  unfold plS7Uniform; rw [ubs_padRight_fanIn, ubs_parBerkDetSqrt_fanIn]
private theorem plS8_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS8Uniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl
private theorem plS9_fanIn (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((plS9Uniform cW isRB).block L).fanInBound = plWtot cW isRB L := rfl

theorem planarCircuitUniform_depth_le (cW : ℕ) (isRB : Bool) :
    ∃ cD : ℕ, ∀ L, ((planarCircuitUniform cW isRB).block L).depth ≤ cD * (Nat.log2 L + 1) := by
  refine ⟨8 * cW + 250, fun L => ?_⟩
  have hd_eq : ((planarCircuitUniform cW isRB).block L).depth =
      (kasteleynOriBlock (plEcapL cW isRB L)).depth +
      2 * plLreachL cW isRB L +
      (8 * berkLog (plVL cW isRB L) + 4 * sqrtLog (plDdegL cW isRB L) + 12) + 9 := by
    unfold planarCircuitUniform
    simp only [ubs_seq_depth, plS1_depth, plS2_depth, plS3a_depth, plS3b_depth, plS4_depth,
      plS5a_depth, plS5b_depth, plS5c_depth, plS6_depth, plS7_depth, plS8_depth, plS9_depth]
    omega
  rw [hd_eq, kasteleynOriBlock_depth]
  have hm := plML_le cW isRB L
  have hL1 : L + 1 ≤ 2 ^ (Nat.log2 L + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have hkas : kasL (plEcapL cW isRB L) ≤ 2 * (Nat.log2 L + 1) + 5 := by
    have h1 : kasD (plEcapL cW isRB L) + 1 ≤ 9 * (L + 1) ^ 2 := by
      dsimp only [kasD_eq]; dsimp only [plEcapL_eq, planarEcap_eq]; nlinarith
    have h2 : (L + 1) ^ 2 ≤ 2 ^ (2 * (Nat.log2 L + 1)) := by
      calc _ ≤ (2 ^ (Nat.log2 L + 1)) ^ 2 := Nat.pow_le_pow_left hL1 2
        _ = 2 ^ (2 * (Nat.log2 L + 1)) := by rw [← pow_mul, mul_comm]
    have h3 : kasD (plEcapL cW isRB L) + 1 < 2 ^ (2 * (Nat.log2 L + 1) + 4) := by
      rw [pow_add]; omega
    have h4 := (Nat.log2_lt (by omega)).mpr h3
    dsimp only [kasL_eq]; omega
  have hlr : plLreachL cW isRB L ≤ Nat.log2 L + 4 := by
    have hlt : plVL cW isRB L + 1 < 2 ^ (Nat.log2 L + 3) := by
      dsimp only [plVL_eq, planarV_eq]
      have : 2 ^ (Nat.log2 L + 3) = 4 * 2 ^ (Nat.log2 L + 1) := by rw [pow_add]; ring
      omega
    have h1 := (Nat.log2_lt (by omega)).mpr hlt
    dsimp only [plLreachL_eq]; omega
  have hbk : berkLog (plVL cW isRB L) ≤ Nat.log2 L + 4 := by
    have hlt : plVL cW isRB L + 2 < 2 ^ (Nat.log2 L + 3) := by
      dsimp only [plVL_eq, planarV_eq]
      have : 2 ^ (Nat.log2 L + 3) = 4 * 2 ^ (Nat.log2 L + 1) := by rw [pow_add]; ring
      omega
    have h1 := (Nat.log2_lt (by omega)).mpr hlt
    dsimp only [berkLog_eq]; omega
  have hsq : sqrtLog (plDdegL cW isRB L) ≤ (2 * cW + 25) * (Nat.log2 L + 1) := by
    have h1 : plDdegL cW isRB L + 1 ≤ 8000 * 2 ^ cW * (L + 1) ^ (cW + 7) := by
      rw [plDdegL_add_one]; exact plMBL_poly_bound cW isRB L
    have h2 := log2_poly_le (8000 * 2 ^ cW) (cW + 7) L (v := plDdegL cW isRB L + 1) h1
    have hlogC : Nat.log2 (8000 * 2 ^ cW + 2) ≤ cW + 14 := by
      have hlt : 8000 * 2 ^ cW + 2 < 2 ^ (cW + 14) := by
        have h14 : 2 ^ (cW + 14) = 16384 * 2 ^ cW := by rw [pow_add]; ring
        have : 1 ≤ 2 ^ cW := Nat.one_le_two_pow; omega
      exact le_of_lt ((Nat.log2_lt (by omega)).mpr hlt)
    have hmono := ComputableInSpace.nat_log2_mono (show plDdegL cW isRB L + 1 ≤
      plDdegL cW isRB L + 1 + 2 by omega)
    dsimp only [sqrtLog_eq]; nlinarith
  nlinarith

private theorem lb_seq_fanIn {W : ℕ} (A B : LayeredBlock W) :
    (A.seq B).fanInBound = max A.fanInBound B.fanInBound := rfl

private theorem kasImmStage_fanIn (Ecap : ℕ) :
    (kasImmStage Ecap).fanInBound =
      max (max (boolImmBlock (kasD Ecap) (kasL Ecap)).fanInBound 1) 1 := rfl

private theorem kasteleynOriBlock_fanIn_le (Ecap : ℕ) :
    (kasteleynOriBlock Ecap).fanInBound ≤
      max (kasWidth Ecap) (max (kasD Ecap + 3)
        (boolImmBlock (kasD Ecap) (kasL Ecap)).fanInBound) := by
  have hD2 : kasD Ecap * kasD Ecap + 1 ≤ kasWidth Ecap := by
    have hce := kasCarryEnd_lt_kasWimm Ecap
    have hww := kasWimm_le_kasWidth Ecap
    dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hce; omega
  set M := max (kasWidth Ecap) (max (kasD Ecap + 3)
    (boolImmBlock (kasD Ecap) (kasL Ecap)).fanInBound)
  have hW : kasWidth Ecap ≤ M := le_max_left _ _
  have hD3 : kasD Ecap + 3 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hB : (boolImmBlock (kasD Ecap) (kasL Ecap)).fanInBound ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hImm : (kasImmStage Ecap).fanInBound ≤ M := by
    rw [kasImmStage_fanIn]; exact max_le (max_le hB (by omega)) (by omega)
  have h1 : (kasS1Block Ecap).fanInBound ≤ M := by
    change 1 ≤ M; omega
  have h3a : (kasS3aBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h3b : (kasS3bBlock Ecap).fanInBound ≤ M := by
    change 3 ≤ M; omega
  have h4a : (kasS4aBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 2 ≤ M; omega
  have h4b : (kasS4bBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 3 ≤ M; exact hD3
  have h4c : (kasS4cBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h6a : (kasS6aBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h6b : (kasS6bBlock Ecap).fanInBound ≤ M := by
    change 2 ≤ M; omega
  have h6c : (kasS6cBlock Ecap).fanInBound ≤ M := by
    change 2 ≤ M; omega
  have h6d : (kasS6dBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h7a : (kasS7aBlock Ecap).fanInBound ≤ M := by
    change 2 ≤ M; omega
  have h7b : (kasS7bBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h8a : (kasS8aBlock Ecap).fanInBound ≤ M := by
    change 3 ≤ M; omega
  have h8b : (kasS8bBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap * kasD Ecap + 1 ≤ M; exact hD2.trans hW
  have h8c : (kasS8cBlock Ecap).fanInBound ≤ M := by
    change 2 ≤ M; omega
  have h8d : (kasS8dBlock Ecap).fanInBound ≤ M := by
    change 2 ≤ M; omega
  have h8e : (kasS8eBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h11a : (kasS11aBlock Ecap).fanInBound ≤ M := by
    change 3 ≤ M; omega
  have h11b : (kasS11bBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h11c : (kasS11cBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  have h11d : (kasS11dBlock Ecap).fanInBound ≤ M := by
    change 2 ≤ M; omega
  have h11e : (kasS11eBlock Ecap).fanInBound ≤ M := by
    change kasD Ecap + 1 ≤ M; omega
  dsimp only [kasteleynOriBlock_eq]
  simp only [lb_seq_fanIn]
  repeat' (first | apply max_le | assumption)

theorem planarCircuitUniform_fanIn_le (cW : ℕ) (isRB : Bool) (L : ℕ) :
    ((planarCircuitUniform cW isRB).block L).fanInBound ≤
      max (plWtot cW isRB L)
        (parSqrtFanInBound (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L)) := by
  have hw : 1 ≤ plWtot cW isRB L := plWtot_pos cW isRB L
  have hkas_fi : (kasteleynOriBlock (plEcapL cW isRB L)).fanInBound ≤ plWtot cW isRB L := by
    have hkw : kasWidth (plEcapL cW isRB L) ≤ plWtot cW isRB L := by
      dsimp only [plWtot_eq, plKasEnd_eq]; omega
    have hce := kasCarryEnd_lt_kasWimm (plEcapL cW isRB L)
    have hww := kasWimm_le_kasWidth (plEcapL cW isRB L)
    have hD2 : kasD (plEcapL cW isRB L) * kasD (plEcapL cW isRB L) + 1 ≤
      kasWidth (plEcapL cW isRB L) := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hce; omega
    have hD3 : kasD (plEcapL cW isRB L) + 3 ≤ plWtot cW isRB L := by
      dsimp only [kasD_eq] at hD2 ⊢
      by_cases h0 : plEcapL cW isRB L = 0
      · have hW : 3 ≤ plWtot cW isRB L := by
          dsimp only [plWtot_eq, plS5bEnd_eq, plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq,
            plOff5bE1_eq, plOff5bE0_eq, plOff5bK_eq, plOff5bT_eq]
          have := plBL_pos cW isRB L
          have h3 := plBWL_ge_three cW isRB L
          have h8 : 8 ≤ plBL cW isRB L := by
            calc 8 = 2 ^ 3 := rfl
              _ ≤ 2 ^ plBWL cW isRB L := Nat.pow_le_pow_right (by omega) h3
          omega
        rw [h0]; omega
      · have h2 : 2 ≤ 2 * plEcapL cW isRB L := by omega
        have hmul := Nat.mul_le_mul_right (2 * plEcapL cW isRB L) h2
        omega
    have hbi_kas := boolImmBlock_fanInBound (kasD (plEcapL cW isRB L)) (kasL (plEcapL cW isRB L))
    exact (kasteleynOriBlock_fanIn_le (plEcapL cW isRB L)).trans
      (max_le hkw (max_le hD3 (by omega)))
  have hbi_fi : (boolImmBlock (plVL cW isRB L) (plLreachL cW isRB L)).fanInBound ≤
      plWtot cW isRB L := by
    have h1 := boolImmBlock_fanInBound (plVL cW isRB L) (plLreachL cW isRB L)
    have h2 : plVL cW isRB L + 2 ≤ plWtot cW isRB L := by
      dsimp only [plWtot_eq, plS5bEnd_eq, plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq,
        plOff5bE1_eq, plOff5bE0_eq, plOff5bK_eq, plOff5bT_eq]
      have h3 := plBWL_ge_three cW isRB L
      have h8 : 8 ≤ plBL cW isRB L := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ plBWL cW isRB L := Nat.pow_le_pow_right (by omega) h3
      have hVm : plVL cW isRB L ≤ plVL cW isRB L * (plML cW isRB L + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    omega
  set M := max (plWtot cW isRB L)
    (parSqrtFanInBound (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L))
  have hW_M : plWtot cW isRB L ≤ M := le_max_left _ _
  have h1_M : 1 ≤ M := hw.trans hW_M
  have hP_M : parSqrtFanInBound (plPmaxL cW isRB L) (plVL cW isRB L) (plDdegL cW isRB L) ≤ M :=
    le_max_right _ _
  have hS1 : ((plS1Uniform cW isRB).block L).fanInBound ≤ M := by rw [plS1_fanIn]; exact h1_M
  have hS2 : ((plS2Uniform cW isRB).block L).fanInBound ≤ M := by
    rw [plS2_fanIn]; exact max_le (max_le (hkas_fi.trans hW_M) h1_M) h1_M
  have hS3a : ((plS3aUniform cW isRB).block L).fanInBound ≤ M := by rw [plS3a_fanIn]; exact hW_M
  have hS3b : ((plS3bUniform cW isRB).block L).fanInBound ≤ M := by rw [plS3b_fanIn]; exact hW_M
  have hS4 : ((plS4Uniform cW isRB).block L).fanInBound ≤ M := by
    rw [plS4_fanIn]; exact max_le (max_le (hbi_fi.trans hW_M) h1_M) h1_M
  have hS5a : ((plS5aUniform cW isRB).block L).fanInBound ≤ M := by rw [plS5a_fanIn]; exact hW_M
  have hS5b : ((plS5bUniform cW isRB).block L).fanInBound ≤ M := by rw [plS5b_fanIn]; exact hW_M
  have hS5c : ((plS5cUniform cW isRB).block L).fanInBound ≤ M := by rw [plS5c_fanIn]; exact hW_M
  have hS6 : ((plS6Uniform cW isRB).block L).fanInBound ≤ M := by rw [plS6_fanIn]; exact hW_M
  have hS7 : ((plS7Uniform cW isRB).block L).fanInBound ≤ M := by
    rw [plS7_fanIn]; exact max_le (max_le hP_M h1_M) h1_M
  have hS8 : ((plS8Uniform cW isRB).block L).fanInBound ≤ M := by rw [plS8_fanIn]; exact hW_M
  have hS9 : ((plS9Uniform cW isRB).block L).fanInBound ≤ M := by rw [plS9_fanIn]; exact hW_M
  unfold planarCircuitUniform
  simp only [ubs_seq_fanIn]
  exact max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le
    (max_le hS1 hS2) hS3a) hS3b) hS4) hS5a) hS5b) hS5c) hS6) hS7) hS8) hS9

theorem plS5cUniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS5cUniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS5cWW cW isRB L dst.val src.val)
        (fun dst => plS5cTh cW isRB L dst.val) (fun _ => false) (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS5cWW_le_one cW isRB L dst.val)) := rfl

theorem plS6Uniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS6Uniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS6WW cW isRB L dst.val src.val)
        (fun dst => plS6Th cW isRB L dst.val) (fun dst => plS6Neg cW isRB L dst.val)
        (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS6WW_le_one cW isRB L dst.val)) := rfl

theorem plS7Uniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS7Uniform cW isRB).block L =
      ((parBerkDetSqrtUniform (plCarry6L cW isRB) (plPmaxL cW isRB) (plVL cW isRB)
        (plDdegL cW isRB) (budget_plCarry6L cW isRB) (budget_plPmaxL cW isRB)
        (budget_plVL cW isRB) (budget_plDdegL cW isRB)).block L).padRight
        (W' := plWtot cW isRB L) (by rw [plWtot_eq, plPSWL_eq]; omega) := rfl

theorem plS8Uniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS8Uniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS8WW cW isRB L dst.val src.val)
        (fun dst => plS8Th cW isRB L dst.val) (fun _ => false) (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS8WW_le_one cW isRB L dst.val)) := rfl

theorem plS9Uniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS9Uniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS9WW cW isRB L dst.val src.val)
        (fun _ => 1) (fun _ => false) (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS9WW_le_one cW isRB L dst.val)) := rfl

theorem planarCircuitUniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (planarCircuitUniform cW isRB).block L =
      ((((((((((((plS1Uniform cW isRB).block L).seq ((plS2Uniform cW isRB).block L)).seq
        ((plS3aUniform cW isRB).block L)).seq ((plS3bUniform cW isRB).block L)).seq
        ((plS4Uniform cW isRB).block L)).seq ((plS5aUniform cW isRB).block L)).seq
        ((plS5bUniform cW isRB).block L)).seq ((plS5cUniform cW isRB).block L)).seq
        ((plS6Uniform cW isRB).block L)).seq ((plS7Uniform cW isRB).block L)).seq
        ((plS8Uniform cW isRB).block L)).seq ((plS9Uniform cW isRB).block L) := by
  unfold planarCircuitUniform; simp only [UniformBlockSpec.seq_block]

end PlanarLayers

end Papers.arxiv_2512_09374
