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

public import Papers.arxiv_2512_09374.SearchApplicationsPlanarParams
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Logspace-Uniform `TC¹` Circuit for Weighted Planar Matching & Red-Blue Exact Matching

Constructs the unified logspace-uniform `TC¹` block `planarCircuitUniform cW isRB` deciding both
weighted planar perfect matching (`isRB = false`, Corollary `cor:srchalgos` Part 1) and weighted
planar red-blue exact matching (`isRB = true`, Corollary `cor:srchalgos` Part 2) via
`kasteleynOriUniformBlock`, `UniformBlockSpec.boolImm` primal component-parity verification, and
`parBerkDetSqrtUniform`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 3. Stages 1–9 of `planarCircuitUniform` -/

section PlanarLayers

/-- Stage 1 routing: keeps raw input `[0, L)` and places `faceNext` + `edgePres` at
`[L, L+kasW)`. -/
@[expose] def plS1Src (cW : ℕ) (isRB : Bool) (L dst : ℕ) : Option ℕ :=
  let V := plVL cW isRB L
  let Ecap := plEcapL cW isRB L
  let D := plDkasL cW isRB L
  if dst < L then some dst
  else if dst < L + D * D then
    some (Ecap + Ecap * V + Ecap * V + (dst - L))
  else if dst < L + D * D + Ecap then
    some (dst - (L + D * D))
  else none

theorem plS1Src_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS1Src cW isRB L dst =
      let V := plVL cW isRB L
      let Ecap := plEcapL cW isRB L
      let D := plDkasL cW isRB L
      if dst < L then some dst
      else if dst < L + D * D then
        some (Ecap + Ecap * V + Ecap * V + (dst - L))
      else if dst < L + D * D + Ecap then
        some (dst - (L + D * D))
      else none := rfl

/-- Planar matching `TC^1` stage `S1` uniform `TC^1` block specification. -/
@[expose] def plS1Uniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.routeLayer (encB := encNat) (plWtot cW isRB) (plS1Src cW isRB) (fun _ _ => false)
    (budget_plWtot cW isRB)
    (by
      have hL := pth2_L; have hdst := pth2_dst
      have hV := plift2 (budget_plVL cW isRB); have hE := plift2 (budget_plEcapL cW isRB)
      have hD := plift2 (budget_plDkasL cW isRB)
      have hD2 := budget_natMul hD hD; have hEV := budget_natMul hE hV
      have hLD2 := budget_natAdd hL hD2
      have hnone : ComputableInSpace (fun _ : ℕ × ℕ => (none : Option ℕ)) (encPair encNat encNat)
          (encOption encNat) (fun p => (encPair encNat encNat p).length) :=
        budget_const (encB := encOption encNat) none
      have hfull := budget_ite (budget_natLt hdst hL) (budget_optionSome hdst)
        (budget_ite (budget_natLt hdst hLD2)
          (budget_optionSome (budget_natAdd (budget_natAdd (budget_natAdd hE hEV) hEV)
            (budget_natSub hdst hL)))
          (budget_ite (budget_natLt hdst (budget_natAdd hLD2 hE))
            (budget_optionSome (budget_natSub hdst hLD2)) hnone))
      refine hfull.of_enc_eq fun p => congrArg (encOption encNat) ?_
      unfold plS1Src; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 2: shifted `kasteleynOriUniformBlock` computing `ori` on `[L, L + Ecap)`. -/
@[expose] def plS2Uniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  ((kasteleynOriUniformBlock.comap _ (budget_plEcapL cW isRB)).shift
    (fun L => L) hidL).padRight (plWtot cW isRB)
    (fun L => by dsimp only [plWtot_eq, plKasEnd_eq]; omega) (budget_plWtot cW isRB)

/-- Stage 3a: copies `[0, L + Ecap)` and computes `endPair[e, u, v] = (u_e = u ∧ v_e = v)`. -/
@[expose] def plS3aWW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let V := plVL cW isRB L
  let Ecap := plEcapL cW isRB L
  let s3a := plS3aEnd cW isRB L
  if dst < L + Ecap then
    if src = dst then 1 else 0
  else if dst < s3a then
    let rel := dst - (L + Ecap)
    let v := rel % V
    let q1 := rel / V
    let u := q1 % V
    let e := q1 / V
    if src = Ecap + e * V + u ∨ src = Ecap + Ecap * V + e * V + v then 1 else 0
  else 0

theorem plS3aWW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS3aWW cW isRB L dst src =
      let V := plVL cW isRB L
      let Ecap := plEcapL cW isRB L
      let s3a := plS3aEnd cW isRB L
      if dst < L + Ecap then
        if src = dst then 1 else 0
      else if dst < s3a then
        let rel := dst - (L + Ecap)
        let v := rel % V
        let q1 := rel / V
        let u := q1 % V
        let e := q1 / V
        if src = Ecap + e * V + u ∨ src = Ecap + Ecap * V + e * V + v then 1 else 0
      else 0 := rfl

/-- Planar matching `TC^1` stage `S3a` gate-threshold function. -/
@[expose] def plS3aTh (cW : ℕ) (isRB : Bool) (L dst : ℕ) : ℕ :=
  if dst < L + plEcapL cW isRB L then 1
  else if dst < plS3aEnd cW isRB L then 2
  else 1

theorem plS3aTh_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS3aTh cW isRB L dst =
      if dst < L + plEcapL cW isRB L then 1
      else if dst < plS3aEnd cW isRB L then 2
      else 1 := rfl

theorem plS3aWW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS3aWW cW isRB L dst src ≤ 1 := by
  unfold plS3aWW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S3a` uniform `TC^1` block specification. -/
@[expose] def plS3aUniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS3aWW cW isRB) (plS3aTh cW isRB)
    (fun _ _ => false) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS3aWW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hL := pww3_L; have hdst := pww3_dst; have hsrc := pww3_src
      have hV := plift3 (budget_plVL cW isRB); have hE := plift3 (budget_plEcapL cW isRB)
      have hs3 := plift3 (budget_plS3aEnd cW isRB)
      have h0 := pconst3 0; have h1 := pconst3 1
      have hLE := budget_natAdd hL hE
      have hrel := budget_natSub hdst hLE
      have hv := budget_natMod hrel hV; have hq1 := budget_natDiv hrel hV
      have hu := budget_natMod hq1 hV; have he := budget_natDiv hq1 hV
      have hEV := budget_natMul hE hV
      have ha := budget_natAdd (budget_natAdd hE (budget_natMul he hV)) hu
      have hb := budget_natAdd (budget_natAdd (budget_natAdd hE hEV) (budget_natMul he hV)) hv
      have hfull := budget_ite (budget_natLt hdst hLE)
        (budget_ite (budget_natEq hsrc hdst) h1 h0)
        (budget_ite (budget_natLt hdst hs3)
          (budget_ite (budget_boolOr (budget_natEq hsrc ha) (budget_natEq hsrc hb)) h1 h0) h0)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS3aWW; simp only [Bool.or_eq_true, decide_eq_true_eq])
    (by
      have hL := pth2_L; have hdst := pth2_dst
      have hLE := budget_natAdd hL (plift2 (budget_plEcapL cW isRB))
      have hs3 := plift2 (budget_plS3aEnd cW isRB)
      have h1 := pconst2 1; have h2 := pconst2 2
      refine (budget_ite (budget_natLt hdst hLE) h1
        (budget_ite (budget_natLt hdst hs3) h2 h1)).of_enc_eq fun p => congrArg encNat ?_
      unfold plS3aTh; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 3b: copies `[0, L + Ecap)` and populates `2^Lreach` copies of reflexive primal adj. -/
@[expose] def plS3bWW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let V := plVL cW isRB L
  let Ecap := plEcapL cW isRB L
  let Lr := plLreachL cW isRB L
  let s3a := plS3aEnd cW isRB L
  if dst < L + Ecap then
    if src = dst then 1 else 0
  else if dst < L + Ecap + 2 ^ Lr * V * V then
    let rel := dst - (L + Ecap)
    let v := rel % V
    let u := (rel / V) % V
    if u ≠ v ∧ L + Ecap ≤ src ∧ src < s3a then
      let srel := src - (L + Ecap)
      let sv := srel % V
      let su := (srel / V) % V
      if (su = u ∧ sv = v) ∨ (su = v ∧ sv = u) then 1 else 0
    else 0
  else 0

theorem plS3bWW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS3bWW cW isRB L dst src =
      let V := plVL cW isRB L
      let Ecap := plEcapL cW isRB L
      let Lr := plLreachL cW isRB L
      let s3a := plS3aEnd cW isRB L
      if dst < L + Ecap then
        if src = dst then 1 else 0
      else if dst < L + Ecap + 2 ^ Lr * V * V then
        let rel := dst - (L + Ecap)
        let v := rel % V
        let u := (rel / V) % V
        if u ≠ v ∧ L + Ecap ≤ src ∧ src < s3a then
          let srel := src - (L + Ecap)
          let sv := srel % V
          let su := (srel / V) % V
          if (su = u ∧ sv = v) ∨ (su = v ∧ sv = u) then 1 else 0
        else 0
      else 0 := rfl

/-- Planar matching `TC^1` stage `S3b` gate-threshold function. -/
@[expose] def plS3bTh (cW : ℕ) (isRB : Bool) (L dst : ℕ) : ℕ :=
  let V := plVL cW isRB L
  let Ecap := plEcapL cW isRB L
  let Lr := plLreachL cW isRB L
  if dst < L + Ecap then 1
  else if dst < L + Ecap + 2 ^ Lr * V * V then
    let rel := dst - (L + Ecap)
    if (rel / V) % V = rel % V then 0 else 1
  else 1

theorem plS3bTh_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS3bTh cW isRB L dst =
      let V := plVL cW isRB L
      let Ecap := plEcapL cW isRB L
      let Lr := plLreachL cW isRB L
      if dst < L + Ecap then 1
      else if dst < L + Ecap + 2 ^ Lr * V * V then
        let rel := dst - (L + Ecap)
        if (rel / V) % V = rel % V then 0 else 1
      else 1 := rfl

theorem plS3bWW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS3bWW cW isRB L dst src ≤ 1 := by
  unfold plS3bWW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S3b` uniform `TC^1` block specification. -/
@[expose] def plS3bUniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS3bWW cW isRB) (plS3bTh cW isRB)
    (fun _ _ => false) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS3bWW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hL := pww3_L; have hdst := pww3_dst; have hsrc := pww3_src
      have hV := plift3 (budget_plVL cW isRB); have hE := plift3 (budget_plEcapL cW isRB)
      have hs3 := plift3 (budget_plS3aEnd cW isRB)
      have h2Lr := plift3 (budget_twoPow (budget_plLreachL cW isRB) (plLreachL_inO_encNat cW isRB))
      have h0 := pconst3 0; have h1 := pconst3 1
      have hLE := budget_natAdd hL hE
      have hlim := budget_natAdd hLE (budget_natMul (budget_natMul h2Lr hV) hV)
      have hrel := budget_natSub hdst hLE
      have hv := budget_natMod hrel hV; have hu := budget_natMod (budget_natDiv hrel hV) hV
      have hsrel := budget_natSub hsrc hLE
      have hsv := budget_natMod hsrel hV; have hsu := budget_natMod (budget_natDiv hsrel hV) hV
      have hmatch := budget_boolOr
        (budget_boolAnd (budget_natEq hsu hu) (budget_natEq hsv hv))
        (budget_boolAnd (budget_natEq hsu hv) (budget_natEq hsv hu))
      have hcond := budget_boolAnd (budget_boolNot (budget_natEq hu hv))
        (budget_boolAnd (budget_natLe hLE hsrc) (budget_natLt hsrc hs3))
      have hfull := budget_ite (budget_natLt hdst hLE)
        (budget_ite (budget_natEq hsrc hdst) h1 h0)
        (budget_ite (budget_natLt hdst hlim)
          (budget_ite hcond (budget_ite hmatch h1 h0) h0) h0)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS3bWW
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not])
    (by
      have hL := pth2_L; have hdst := pth2_dst
      have hV := plift2 (budget_plVL cW isRB); have hE := plift2 (budget_plEcapL cW isRB)
      have h2Lr := plift2 (budget_twoPow (budget_plLreachL cW isRB) (plLreachL_inO_encNat cW isRB))
      have h0 := pconst2 0; have h1 := pconst2 1
      have hLE := budget_natAdd hL hE
      have hlim := budget_natAdd hLE (budget_natMul (budget_natMul h2Lr hV) hV)
      have hrel := budget_natSub hdst hLE
      have hfull := budget_ite (budget_natLt hdst hLE) h1
        (budget_ite (budget_natLt hdst hlim)
          (budget_ite (budget_natEq (budget_natMod (budget_natDiv hrel hV) hV)
            (budget_natMod hrel hV)) h0 h1) h1)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS3bTh; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 4: shifted `boolImm` computing primal connected-component reachability on
`[L + Ecap, L + Ecap + V * V)`. -/
@[expose] def plS4Uniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  ((UniformBlockSpec.boolImm (plVL cW isRB) (plLreachL cW isRB)
      (budget_plVL cW isRB) (budget_plLreachL cW isRB) (plLreachL_inO_encNat cW isRB)).shift
    (fun L => L + plEcapL cW isRB L) (budget_natAdd hidL (budget_plEcapL cW isRB))).padRight
    (plWtot cW isRB) (fun L => by
      dsimp only [plWtot_eq, plS3bEnd_eq]; omega) (budget_plWtot cW isRB)

/-- Stage 5a: expands `[0, L + Ecap)` to literals and computes component-size bounds
`szGe[u, c]` (`2*c ≤ compSize u`) and `szLe[u, c]` (`compSize u ≤ 2*c`). -/
@[expose] def plS5aWW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let m := plML cW isRB L
  let V := plVL cW isRB L
  let Ecap := plEcapL cW isRB L
  let oGe := plOff5Ge cW isRB L
  let oLe := plOff5Le cW isRB L
  let s5a := plS5aEnd cW isRB L
  if dst < oGe then
    if src = dst / 2 then 1 else 0
  else if dst < s5a then
    let rel := if dst < oLe then dst - oGe else dst - oLe
    let u := rel / (m + 1)
    if L + Ecap + u * V ≤ src ∧ src < L + Ecap + (u + 1) * V then 1 else 0
  else 0

theorem plS5aWW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS5aWW cW isRB L dst src =
      let m := plML cW isRB L
      let V := plVL cW isRB L
      let Ecap := plEcapL cW isRB L
      let oGe := plOff5Ge cW isRB L
      let oLe := plOff5Le cW isRB L
      let s5a := plS5aEnd cW isRB L
      if dst < oGe then
        if src = dst / 2 then 1 else 0
      else if dst < s5a then
        let rel := if dst < oLe then dst - oGe else dst - oLe
        let u := rel / (m + 1)
        if L + Ecap + u * V ≤ src ∧ src < L + Ecap + (u + 1) * V then 1 else 0
      else 0 := rfl

/-- Planar matching `TC^1` stage `S5a` gate-threshold function. -/
@[expose] def plS5aTh (cW : ℕ) (isRB : Bool) (L dst : ℕ) : ℕ :=
  let m := plML cW isRB L
  let oGe := plOff5Ge cW isRB L
  let oLe := plOff5Le cW isRB L
  let s5a := plS5aEnd cW isRB L
  if dst < oGe then 1
  else if dst < oLe then 2 * ((dst - oGe) % (m + 1))
  else if dst < s5a then 2 * ((dst - oLe) % (m + 1)) + 1
  else 1

theorem plS5aTh_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS5aTh cW isRB L dst =
      let m := plML cW isRB L
      let oGe := plOff5Ge cW isRB L
      let oLe := plOff5Le cW isRB L
      let s5a := plS5aEnd cW isRB L
      if dst < oGe then 1
      else if dst < oLe then 2 * ((dst - oGe) % (m + 1))
      else if dst < s5a then 2 * ((dst - oLe) % (m + 1)) + 1
      else 1 := rfl

/-- Planar matching `TC^1` stage `S5a` gate-negation flag. -/
@[expose] def plS5aNeg (cW : ℕ) (isRB : Bool) (L dst : ℕ) : Bool :=
  let oGe := plOff5Ge cW isRB L
  let oLe := plOff5Le cW isRB L
  let s5a := plS5aEnd cW isRB L
  if dst < oGe then decide (dst % 2 = 1)
  else decide (oLe ≤ dst ∧ dst < s5a)

theorem plS5aNeg_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS5aNeg cW isRB L dst =
      let oGe := plOff5Ge cW isRB L
      let oLe := plOff5Le cW isRB L
      let s5a := plS5aEnd cW isRB L
      if dst < oGe then decide (dst % 2 = 1)
      else decide (oLe ≤ dst ∧ dst < s5a) := rfl

theorem plS5aWW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS5aWW cW isRB L dst src ≤ 1 := by
  unfold plS5aWW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S5a` uniform `TC^1` block specification. -/
@[expose] def plS5aUniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS5aWW cW isRB) (plS5aTh cW isRB)
    (plS5aNeg cW isRB) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS5aWW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hL := pww3_L; have hdst := pww3_dst; have hsrc := pww3_src
      have hm := plift3 (budget_plML cW isRB); have hV := plift3 (budget_plVL cW isRB)
      have hE := plift3 (budget_plEcapL cW isRB)
      have hoGe := plift3 (budget_plOff5Ge cW isRB); have hoLe := plift3 (budget_plOff5Le cW isRB)
      have hs5 := plift3 (budget_plS5aEnd cW isRB)
      have h0 := pconst3 0; have h1 := pconst3 1
      have h2 := pconst3 2
      have hLE := budget_natAdd hL hE
      have hrel := budget_ite (budget_natLt hdst hoLe) (budget_natSub hdst hoGe)
        (budget_natSub hdst hoLe)
      have hu := budget_natDiv hrel (budget_natSucc hm)
      have hlo := budget_natAdd hLE (budget_natMul hu hV)
      have hhi := budget_natAdd hLE (budget_natMul (budget_natSucc hu) hV)
      have hfull := budget_ite (budget_natLt hdst hoGe)
        (budget_ite (budget_natEq hsrc (budget_natDiv hdst h2)) h1 h0)
        (budget_ite (budget_natLt hdst hs5)
          (budget_ite (budget_boolAnd (budget_natLe hlo hsrc) (budget_natLt hsrc hhi)) h1 h0) h0)
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS5aWW; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hdst := pth2_dst
      have hm1 := budget_natSucc (plift2 (budget_plML cW isRB))
      have hoGe := plift2 (budget_plOff5Ge cW isRB); have hoLe := plift2 (budget_plOff5Le cW isRB)
      have hs5 := plift2 (budget_plS5aEnd cW isRB)
      have h1 := pconst2 1; have h2 := pconst2 2
      have hfull := budget_ite (budget_natLt hdst hoGe) h1
        (budget_ite (budget_natLt hdst hoLe)
          (budget_natMul h2 (budget_natMod (budget_natSub hdst hoGe) hm1))
          (budget_ite (budget_natLt hdst hs5)
            (budget_natSucc (budget_natMul h2 (budget_natMod (budget_natSub hdst hoLe) hm1))) h1))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS5aTh; simp only [decide_eq_true_eq])
    (by
      have hdst := pth2_dst
      have hoGe := plift2 (budget_plOff5Ge cW isRB); have hoLe := plift2 (budget_plOff5Le cW isRB)
      have hs5 := plift2 (budget_plS5aEnd cW isRB)
      have h1 := pconst2 1; have h2 := pconst2 2
      have hfull := budget_ite (budget_natLt hdst hoGe) (budget_natEq (budget_natMod hdst h2) h1)
        (budget_boolAnd (budget_natLe hoLe hdst) (budget_natLt hdst hs5))
      refine hfull.of_enc_eq fun p => congrArg encBool ?_
      unfold plS5aNeg
      by_cases h1' : p.2 < plOff5Ge cW isRB p.1
      · simp [h1']
      · by_cases h2' : plOff5Le cW isRB p.1 ≤ p.2 <;>
          by_cases h3' : p.2 < plS5aEnd cW isRB p.1 <;> simp [h1', h2', h3'])

/-- Stage 5b: computes `edgeExpEq[e, d]`, `thrEq[t]`, `kRedEq[r]`, `end0`, `end1`, `oriPos`,
`oriNeg`, and `szEq[u, c]`. -/
@[expose] def plS5bWW (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : ℕ :=
  let V := plVL cW isRB L
  let Ecap := plEcapL cW isRB L
  let bW := plBWL cW isRB L
  let mult := plMultL cW isRB L
  let MB := plMBL cW isRB L
  let nInst := plNInstL cW isRB L
  let offRed := plOffRedL cW isRB L
  let offT := plOffTL cW isRB L
  let oGe := plOff5Ge cW isRB L
  let oLe := plOff5Le cW isRB L
  let o5bT := plOff5bT cW isRB L
  let o5bK := plOff5bK cW isRB L
  let o5bE0 := plOff5bE0 cW isRB L
  let o5bE1 := plOff5bE1 cW isRB L
  let o5bOP := plOff5bOriP cW isRB L
  let o5bON := plOff5bOriN cW isRB L
  let o5bSz := plOff5bSz cW isRB L
  let s5b := plS5bEnd cW isRB L
  if dst < o5bT then
    let e := dst / MB
    let d := dst % MB
    let qW := d / mult
    let rC := d % mult
    if !isRB ∨ rC < 2 then
      if src = 2 * e then 1
      else if 2 * (nInst + e * bW) ≤ src ∧ src < 2 * (nInst + (e + 1) * bW) then
        let rel := src - 2 * (nInst + e * bW)
        let bit := rel / 2
        let pol := rel % 2
        if pol = (if decide ((qW / 2 ^ min bit bW) % 2 = 1) then 0 else 1) then 1 else 0
      else if isRB ∧ src = 2 * (offRed + e) + (if rC = 1 then 0 else 1) then 1
      else 0
    else 0
  else if dst < o5bK then
    let t := dst - o5bT
    if 2 * offT ≤ src ∧ src < 2 * (offT + bW) then
      let rel := src - 2 * offT
      let bit := rel / 2
      let pol := rel % 2
      if pol = (if decide ((t / 2 ^ min bit bW) % 2 = 1) then 0 else 1) then 1 else 0
    else 0
  else if dst < o5bE0 then
    if isRB then
      if src = 2 * (offRed + Ecap + (dst - o5bK)) then 1 else 0
    else 0
  else if dst < o5bE1 then
    if src = 2 * (Ecap + (dst - o5bE0)) then 1 else 0
  else if dst < o5bOP then
    if src = 2 * (Ecap + Ecap * V + (dst - o5bE1)) then 1 else 0
  else if dst < o5bON then
    if src = 2 * (L + (dst - o5bOP)) then 1 else 0
  else if dst < o5bSz then
    if src = 2 * (L + (dst - o5bON)) + 1 then 1 else 0
  else if dst < s5b then
    let rel := dst - o5bSz
    if src = oGe + rel ∨ src = oLe + rel then 1 else 0
  else 0

theorem plS5bWW_eq (cW : ℕ) (isRB : Bool) (L dst src : ℕ) :
    plS5bWW cW isRB L dst src =
      let V := plVL cW isRB L
      let Ecap := plEcapL cW isRB L
      let bW := plBWL cW isRB L
      let mult := plMultL cW isRB L
      let MB := plMBL cW isRB L
      let nInst := plNInstL cW isRB L
      let offRed := plOffRedL cW isRB L
      let offT := plOffTL cW isRB L
      let oGe := plOff5Ge cW isRB L
      let oLe := plOff5Le cW isRB L
      let o5bT := plOff5bT cW isRB L
      let o5bK := plOff5bK cW isRB L
      let o5bE0 := plOff5bE0 cW isRB L
      let o5bE1 := plOff5bE1 cW isRB L
      let o5bOP := plOff5bOriP cW isRB L
      let o5bON := plOff5bOriN cW isRB L
      let o5bSz := plOff5bSz cW isRB L
      let s5b := plS5bEnd cW isRB L
      if dst < o5bT then
        let e := dst / MB
        let d := dst % MB
        let qW := d / mult
        let rC := d % mult
        if !isRB ∨ rC < 2 then
          if src = 2 * e then 1
          else if 2 * (nInst + e * bW) ≤ src ∧ src < 2 * (nInst + (e + 1) * bW) then
            let rel := src - 2 * (nInst + e * bW)
            let bit := rel / 2
            let pol := rel % 2
            if pol = (if decide ((qW / 2 ^ min bit bW) % 2 = 1) then 0 else 1) then 1 else 0
          else if isRB ∧ src = 2 * (offRed + e) + (if rC = 1 then 0 else 1) then 1
          else 0
        else 0
      else if dst < o5bK then
        let t := dst - o5bT
        if 2 * offT ≤ src ∧ src < 2 * (offT + bW) then
          let rel := src - 2 * offT
          let bit := rel / 2
          let pol := rel % 2
          if pol = (if decide ((t / 2 ^ min bit bW) % 2 = 1) then 0 else 1) then 1 else 0
        else 0
      else if dst < o5bE0 then
        if isRB then
          if src = 2 * (offRed + Ecap + (dst - o5bK)) then 1 else 0
        else 0
      else if dst < o5bE1 then
        if src = 2 * (Ecap + (dst - o5bE0)) then 1 else 0
      else if dst < o5bOP then
        if src = 2 * (Ecap + Ecap * V + (dst - o5bE1)) then 1 else 0
      else if dst < o5bON then
        if src = 2 * (L + (dst - o5bOP)) then 1 else 0
      else if dst < o5bSz then
        if src = 2 * (L + (dst - o5bON)) + 1 then 1 else 0
      else if dst < s5b then
        let rel := dst - o5bSz
        if src = oGe + rel ∨ src = oLe + rel then 1 else 0
      else 0 := rfl

/-- Planar matching `TC^1` stage `S5b` gate-threshold function. -/
@[expose] def plS5bTh (cW : ℕ) (isRB : Bool) (L dst : ℕ) : ℕ :=
  let bW := plBWL cW isRB L
  let mult := plMultL cW isRB L
  let MB := plMBL cW isRB L
  let o5bT := plOff5bT cW isRB L
  let o5bK := plOff5bK cW isRB L
  let o5bE0 := plOff5bE0 cW isRB L
  let o5bSz := plOff5bSz cW isRB L
  let s5b := plS5bEnd cW isRB L
  if dst < o5bT then
    if !isRB then bW + 1
    else if (dst % MB) % mult < 2 then bW + 2
    else 1
  else if dst < o5bK then bW
  else if dst < o5bE0 then if isRB then 1 else 0
  else if dst < o5bSz then 1
  else if dst < s5b then 2
  else 1

theorem plS5bTh_eq (cW : ℕ) (isRB : Bool) (L dst : ℕ) :
    plS5bTh cW isRB L dst =
      let bW := plBWL cW isRB L
      let mult := plMultL cW isRB L
      let MB := plMBL cW isRB L
      let o5bT := plOff5bT cW isRB L
      let o5bK := plOff5bK cW isRB L
      let o5bE0 := plOff5bE0 cW isRB L
      let o5bSz := plOff5bSz cW isRB L
      let s5b := plS5bEnd cW isRB L
      if dst < o5bT then
        if !isRB then bW + 1
        else if (dst % MB) % mult < 2 then bW + 2
        else 1
      else if dst < o5bK then bW
      else if dst < o5bE0 then if isRB then 1 else 0
      else if dst < o5bSz then 1
      else if dst < s5b then 2
      else 1 := rfl

theorem plS5bWW_le_one (cW : ℕ) (isRB : Bool) (L dst src : ℕ) : plS5bWW cW isRB L dst src ≤ 1 := by
  unfold plS5bWW; dsimp only; split_ifs <;> omega

/-- Planar matching `TC^1` stage `S5b` uniform `TC^1` block specification. -/
@[expose] def plS5bUniform (cW : ℕ) (isRB : Bool) : UniformBlockSpec encNat (plWtot cW isRB) :=
  UniformBlockSpec.oneLayer (encB := encNat) (plWtot cW isRB) (plS5bWW cW isRB) (plS5bTh cW isRB)
    (fun _ _ => false) (plWtot cW isRB)
    (fun L dst => pl_sum_le_width (plS5bWW_le_one cW isRB L dst.val))
    (budget_plWtot cW isRB) (budget_plWtot cW isRB)
    (by
      have hL := pww3_L; have hdst := pww3_dst; have hsrc := pww3_src
      have hV := plift3 (budget_plVL cW isRB); have hE := plift3 (budget_plEcapL cW isRB)
      have hbW := plift3 (budget_plBWL cW isRB); have hMult := plift3 (budget_plMultL cW isRB)
      have hMB := plift3 (budget_plMBL cW isRB); have hnI := plift3 (budget_plNInstL cW isRB)
      have hoRed := plift3 (budget_plOffRedL cW isRB); have hoT := plift3 (budget_plOffTL cW isRB)
      have hoGe := plift3 (budget_plOff5Ge cW isRB); have hoLe := plift3 (budget_plOff5Le cW isRB)
      have ho5bT := plift3 (budget_plOff5bT cW isRB); have ho5bK := plift3 (budget_plOff5bK cW isRB)
      have ho5bE0 := plift3 (budget_plOff5bE0 cW isRB); have ho5bE1 :=
        plift3 (budget_plOff5bE1 cW isRB)
      have ho5bOP := plift3 (budget_plOff5bOriP cW isRB)
      have ho5bON := plift3 (budget_plOff5bOriN cW isRB)
      have ho5bSz := plift3 (budget_plOff5bSz cW isRB); have hs5b :=
        plift3 (budget_plS5bEnd cW isRB)
      have h0 := pconst3 0; have h1 := pconst3 1
      have h2 := pconst3 2
      have hRB := pconst3B isRB
      have hbW_O : (fun p : ℕ × ℕ × ℕ => plBWL cW isRB p.1) ≼
          (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
        obtain ⟨c, hc⟩ := plBWL_inO_encNat cW isRB
        exact ⟨c, fun p => (hc p.1).trans (by simp only [length_encPair]; nlinarith)⟩
      -- Region 5b-1: `edgeExpEq`
      have he := budget_natDiv hdst hMB; have hd := budget_natMod hdst hMB
      have hqW := budget_natDiv hd hMult; have hrC := budget_natMod hd hMult
      have hlo1 := budget_natMul h2 (budget_natAdd hnI (budget_natMul he hbW))
      have hhi1 := budget_natMul h2 (budget_natAdd hnI (budget_natMul (budget_natSucc he) hbW))
      have hrel1 := budget_natSub hsrc hlo1
      have hbit1 := budget_natDiv hrel1 h2; have hpol1 := budget_natMod hrel1 h2
      have hmin1 := budget_natMin hbit1 hbW
      have hmin1_O : (fun p : ℕ × ℕ × ℕ => min ((p.2.2 - 2 * (plNInstL cW isRB p.1 +
            (p.2.1 / plMBL cW isRB p.1) * plBWL cW isRB p.1)) / 2) (plBWL cW isRB p.1)) ≼
          (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
        obtain ⟨c, hc⟩ := hbW_O; exact ⟨c, fun p => (min_le_right _ _).trans (hc p)⟩
      have htb1 := budget_natEq (budget_natMod (budget_natDiv hqW
        (budget_twoPow hmin1 hmin1_O)) h2) h1
      have hredSrc := budget_natAdd (budget_natMul h2 (budget_natAdd hoRed he))
        (budget_ite (budget_natEq hrC h1) h0 h1)
      have hreg1 := budget_ite (budget_boolOr (budget_boolNot hRB) (budget_natLt hrC h2))
        (budget_ite (budget_natEq hsrc (budget_natMul h2 he)) h1
          (budget_ite (budget_boolAnd (budget_natLe hlo1 hsrc) (budget_natLt hsrc hhi1))
            (budget_ite (budget_natEq hpol1 (budget_ite htb1 h0 h1)) h1 h0)
            (budget_ite (budget_boolAnd hRB (budget_natEq hsrc hredSrc)) h1 h0))) h0
      -- Region 5b-2: `thrEq`
      have ht := budget_natSub hdst ho5bT
      have hlo2 := budget_natMul h2 hoT; have hhi2 := budget_natMul h2 (budget_natAdd hoT hbW)
      have hrel2 := budget_natSub hsrc hlo2
      have hbit2 := budget_natDiv hrel2 h2; have hpol2 := budget_natMod hrel2 h2
      have hmin2 := budget_natMin hbit2 hbW
      have hmin2_O : (fun p : ℕ × ℕ × ℕ => min ((p.2.2 - 2 * plOffTL cW isRB p.1) / 2)
            (plBWL cW isRB p.1)) ≼
          (fun p => (encPair encNat (encPair encNat encNat) p).length) := by
        obtain ⟨c, hc⟩ := hbW_O; exact ⟨c, fun p => (min_le_right _ _).trans (hc p)⟩
      have htb2 := budget_natEq (budget_natMod (budget_natDiv ht
        (budget_twoPow hmin2 hmin2_O)) h2) h1
      have hreg2 := budget_ite (budget_boolAnd (budget_natLe hlo2 hsrc) (budget_natLt hsrc hhi2))
        (budget_ite (budget_natEq hpol2 (budget_ite htb2 h0 h1)) h1 h0) h0
      -- Regions 5b-3 .. 5b-8
      have hreg3 := budget_ite hRB (budget_ite (budget_natEq hsrc (budget_natMul h2
        (budget_natAdd (budget_natAdd hoRed hE) (budget_natSub hdst ho5bK)))) h1 h0) h0
      have hreg4 := budget_ite (budget_natEq hsrc (budget_natMul h2
        (budget_natAdd hE (budget_natSub hdst ho5bE0)))) h1 h0
      have hreg5 := budget_ite (budget_natEq hsrc (budget_natMul h2
        (budget_natAdd (budget_natAdd hE (budget_natMul hE hV)) (budget_natSub hdst ho5bE1)))) h1 h0
      have hreg6 := budget_ite (budget_natEq hsrc (budget_natMul h2
        (budget_natAdd hL (budget_natSub hdst ho5bOP)))) h1 h0
      have hreg7 := budget_ite (budget_natEq hsrc (budget_natSucc (budget_natMul h2
        (budget_natAdd hL (budget_natSub hdst ho5bON))))) h1 h0
      have hrel8 := budget_natSub hdst ho5bSz
      have hreg8 := budget_ite (budget_boolOr (budget_natEq hsrc (budget_natAdd hoGe hrel8))
        (budget_natEq hsrc (budget_natAdd hoLe hrel8))) h1 h0
      have hfull := budget_ite (budget_natLt hdst ho5bT) hreg1
        (budget_ite (budget_natLt hdst ho5bK) hreg2
          (budget_ite (budget_natLt hdst ho5bE0) hreg3
            (budget_ite (budget_natLt hdst ho5bE1) hreg4
              (budget_ite (budget_natLt hdst ho5bOP) hreg5
                (budget_ite (budget_natLt hdst ho5bON) hreg6
                  (budget_ite (budget_natLt hdst ho5bSz) hreg7
                    (budget_ite (budget_natLt hdst hs5b) hreg8 h0)))))))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS5bWW
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq])
    (by
      have hdst := pth2_dst
      have hbW := plift2 (budget_plBWL cW isRB); have hMult := plift2 (budget_plMultL cW isRB)
      have hMB := plift2 (budget_plMBL cW isRB)
      have ho5bT := plift2 (budget_plOff5bT cW isRB); have ho5bK := plift2 (budget_plOff5bK cW isRB)
      have ho5bE0 := plift2 (budget_plOff5bE0 cW isRB); have ho5bSz :=
        plift2 (budget_plOff5bSz cW isRB)
      have hs5b := plift2 (budget_plS5bEnd cW isRB)
      have h0 := pconst2 0; have h1 := pconst2 1
      have h2 := pconst2 2
      have hRB := pconst2B isRB
      have hrC := budget_natMod (budget_natMod hdst hMB) hMult
      have hfull := budget_ite (budget_natLt hdst ho5bT)
        (budget_ite (budget_boolNot hRB) (budget_natSucc hbW)
          (budget_ite (budget_natLt hrC h2) (budget_natAdd hbW h2) h1))
        (budget_ite (budget_natLt hdst ho5bK) hbW
          (budget_ite (budget_natLt hdst ho5bE0) (budget_ite hRB h1 h0)
            (budget_ite (budget_natLt hdst ho5bSz) h1
              (budget_ite (budget_natLt hdst hs5b) h2 h1))))
      refine hfull.of_enc_eq fun p => congrArg encNat ?_
      unfold plS5bTh
      simp only [Bool.not_eq_true', decide_eq_true_eq])
    (budget_const (encB := encBool) false)


theorem plS1Uniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS1Uniform cW isRB).block L =
      LayeredBlock.routeLayer (plWtot cW isRB L) (plS1Src cW isRB L) (fun _ => false) := rfl

theorem plS2Uniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS2Uniform cW isRB).block L =
      ((kasteleynOriUniformBlock.block (plEcapL cW isRB L)).shift L).padRight
        (W' := plWtot cW isRB L) (by rw [plWtot_eq, plKasEnd_eq]; omega) := rfl

theorem plS3aUniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS3aUniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS3aWW cW isRB L dst.val src.val)
        (fun dst => plS3aTh cW isRB L dst.val) (fun _ => false) (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS3aWW_le_one cW isRB L dst.val)) := rfl

theorem plS3bUniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS3bUniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS3bWW cW isRB L dst.val src.val)
        (fun dst => plS3bTh cW isRB L dst.val) (fun _ => false) (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS3bWW_le_one cW isRB L dst.val)) := rfl

theorem plS4Uniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS4Uniform cW isRB).block L =
      (((UniformBlockSpec.boolImm (plVL cW isRB) (plLreachL cW isRB)
          (budget_plVL cW isRB) (budget_plLreachL cW isRB)
            (plLreachL_inO_encNat cW isRB)).block L).shift
        (L + plEcapL cW isRB L)).padRight (W' := plWtot cW isRB L)
        (by rw [plWtot_eq, plS3bEnd_eq]; omega) := rfl

theorem plS5aUniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS5aUniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS5aWW cW isRB L dst.val src.val)
        (fun dst => plS5aTh cW isRB L dst.val) (fun dst => plS5aNeg cW isRB L dst.val)
        (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS5aWW_le_one cW isRB L dst.val)) := rfl

theorem plS5bUniform_block (cW : ℕ) (isRB : Bool) (L : ℕ) :
    (plS5bUniform cW isRB).block L =
      LayeredBlock.oneLayer (fun dst src => plS5bWW cW isRB L dst.val src.val)
        (fun dst => plS5bTh cW isRB L dst.val) (fun _ => false) (plWtot cW isRB L)
        (fun dst => pl_sum_le_width (plS5bWW_le_one cW isRB L dst.val)) := rfl

end PlanarLayers

end Papers.arxiv_2512_09374
