module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kudinov, M. Rybakov, "Complexity of the
   variable-free fragments of non-normal modal logics (extended version)", arXiv:2507.09136,
   https://arxiv.org/abs/2507.09136. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_09136/README.md.
-/

public import Papers.arxiv_2507_09136.WitnessGrid

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic

/-!
# Polynomial-Time Witness Verification and Complexity Upper Bounds for Non-Normal Logics

Polynomial-time bit-string witness verification for Vardi's (1989) small-model theorem over all 16
non-normal modal logics `nonNormalLogic spec` ($\mathrm{E}$, $\mathrm{EM}$, $\mathrm{EN}$,
$\mathrm{EMN}$, with $+4$ and/or $+\mathrm{D}$):

1. **Polynomial-time witness verifier**: `witnessWorlds`, `witnessGridLen`, `witnessBit`,
   `modalInBit`, `modalOutBit`, `verifyGridBounds`, `verifyGridCong`, `verifyGridProp`,
   `verifyGridModalE`, `verifyGridModalM`, `verifyGridModalN`, `verifyGridModalD`,
   `verifyGridModal4NonM`, `verifyGridModal4M`, `verifyGridWitnessBits`, and its polynomial-time
   computability `computableInPolyTime_verifyGridWitnessBits`.
2. **Complexity upper bounds**: `vardiWitnessPoly`,
   `not_mem_nonNormalLogic_iff_exists_gridWitnessBits`, `nonNormalLogic_compl_inNP`,
   `nonNormalLogic_inCoNP`, and `modalSatSet_nonNormalLogic_inNP`.

## Main declarations

- `witnessWorlds`, `witnessGridLen`, `witnessBit`, `verifyGridWitnessBits`,
  `computableInPolyTime_verifyGridWitnessBits`.
- `vardiWitnessPoly`, `not_mem_nonNormalLogic_iff_exists_gridWitnessBits`.
- `nonNormalLogic_compl_inNP`, `nonNormalLogic_inCoNP`, `modalSatSet_nonNormalLogic_inNP`.

## Source correspondence

- `main-3-eng-ds-3-arXiv.tex` (citing Vardi 1989):
  $\mathrm{coNP}$ membership of `nonNormalLogic spec` (`nonNormalLogic_inCoNP`) and $\mathrm{NP}$
  membership of `modalSatSet (nonNormalLogic spec)` (`modalSatSet_nonNormalLogic_inNP`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_09136

open Computability

section PolyHelpers
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma poly_formulaToken {α αΓ : Type} {ea : α → List αΓ}
    {fbs : α → List Bool} {fr : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs) (hfr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ formulaToken (fbs x) (fr x)) :=
  (hfbs.prodMk hfr).comp computableInPolyTime_formulaToken
private lemma poly_subEnd {α αΓ : Type} {ea : α → List αΓ}
    {fbs : α → List Bool} {fr : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs) (hfr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ subEnd (fbs x) (fr x)) :=
  (padd hfr ((hfbs.prodMk hfr).comp computableInPolyTime_subSize)).of_eq fun x ↦
    (subEnd_def (fbs x) (fr x)).symm
private lemma poly_gridFormEq {α αΓ : Type} {ea : α → List αΓ}
    {fbs : α → List Bool} {fi fj : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs)
    (hfi : ComputableInPolyTime ea unaryUnit fi) (hfj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ gridFormEq (fbs x) (fi x) (fj x)) :=
  ((hfbs.prodMk hfi).prodMk hfj).comp computableInPolyTime_gridFormEq
end PolyHelpers

/-! ### Section 1: Bit-String Witness Verifier `verifyGridWitnessBits` and Polynomial Time -/

/-- Number of worlds `m` decoded from the leading unary token of witness `w`. -/
def witnessWorlds (w : List Bool) : ℕ := nthUnaryToken w 0

/-- Total grid size `3 * formulaNumTokens bs + 2` for formula bit-string `bs`. -/
def witnessGridLen (bs : List Bool) : ℕ := 3 * formulaNumTokens bs + 2

/-- Truth bit for world `u` and grid index `idx` stored after the leading `m + 1` bits of `w`. -/
def witnessBit (bs w : List Bool) (u idx : ℕ) : Bool :=
  w.getD (witnessWorlds w + 1 + u * witnessGridLen bs + idx) false

/-- Polarity-adjusted modal premise bit at token `r` (`.box` uses `r + 1`; `.dia` negates it). -/
def modalInBit (bs w : List Bool) (r u : ℕ) : Bool :=
  if decide (formulaToken bs r = 3) then witnessBit bs w u (r + 1)
  else !(witnessBit bs w u (r + 1))

/-- Polarity-adjusted modal conclusion bit at token `r` (`.box` uses `r`; `.dia` negates it). -/
def modalOutBit (bs w : List Bool) (r u : ℕ) : Bool :=
  if decide (formulaToken bs r = 3) then witnessBit bs w u r else !(witnessBit bs w u r)

/-- Whether token `t` is `.box` (`3`) or `.dia` (`4`). -/
def isModalTok (t : ℕ) : Bool := decide (t = 3) || decide (t = 4)

/-- Checks world count bounds `1 ≤ m ≤ (extCard bs)^2 + 2` and root falsity at `(0, 0)`. -/
def verifyGridBounds (bs w : List Bool) : Bool :=
  let m := witnessWorlds w; let e := extCard bs
  decide (1 ≤ m) && decide (m ≤ e * e + 2) && !(witnessBit bs w 0 0)

/-- Checks witness congruence across duplicate formula indices in `gridList`. -/
def verifyGridCong (bs w : List Bool) : Bool :=
  let m := witnessWorlds w; let G := witnessGridLen bs
  (List.range m).all fun u ↦ (List.range G).all fun i ↦ (List.range G).all fun j ↦
    !(gridFormEq bs i j) || decide (witnessBit bs w u i = witnessBit bs w u j)

/-- Checks Boolean consistency (`.top`, `.bot`, `.and`, `.or`, `.neg`, and $\Diamond$-extras). -/
def verifyGridProp (bs w : List Bool) : Bool :=
  let L := formulaNumTokens bs; let G := witnessGridLen bs; let m := witnessWorlds w
  (List.range m).all fun u ↦
    ((List.range G).all fun i ↦
      (!(gridFormEq bs i (3 * L)) || witnessBit bs w u i) &&
      (!(gridFormEq bs i (3 * L + 1)) || !(witnessBit bs w u i))) &&
    ((List.range L).all fun i ↦
      (!(decide (formulaToken bs i = 5)) ||
        (witnessBit bs w u i == (witnessBit bs w u (i + 1) &&
          witnessBit bs w u (subEnd bs (i + 1))))) &&
      (!(decide (formulaToken bs i = 6)) ||
        (witnessBit bs w u i == (witnessBit bs w u (i + 1) ||
          witnessBit bs w u (subEnd bs (i + 1))))) &&
      (!(decide (formulaToken bs i = 2)) ||
        (witnessBit bs w u i == !(witnessBit bs w u (i + 1)))) &&
      (!(decide (formulaToken bs i = 4)) ||
        ((witnessBit bs w u (L + i) == !(witnessBit bs w u (i + 1))) &&
         (witnessBit bs w u (2 * L + i) == !(witnessBit bs w u i)))))

/-- Checks congruence `(E)` over modal subformula pairs. -/
def verifyGridModalE (bs w : List Bool) : Bool :=
  let L := formulaNumTokens bs; let m := witnessWorlds w
  (List.range L).all fun i ↦ (List.range L).all fun j ↦
    !(isModalTok (formulaToken bs i) && isModalTok (formulaToken bs j)) ||
      !((List.range m).all fun u ↦ modalInBit bs w i u == modalInBit bs w j u) ||
      ((List.range m).all fun u ↦ modalOutBit bs w i u == modalOutBit bs w j u)

/-- Checks monotonicity `(M)` over modal subformula pairs. -/
def verifyGridModalM (bs w : List Bool) : Bool :=
  let L := formulaNumTokens bs; let m := witnessWorlds w
  (List.range L).all fun i ↦ (List.range L).all fun j ↦
    !(isModalTok (formulaToken bs i) && isModalTok (formulaToken bs j)) ||
      !((List.range m).all fun u ↦ !(modalInBit bs w i u) || modalInBit bs w j u) ||
      ((List.range m).all fun u ↦ !(modalOutBit bs w i u) || modalOutBit bs w j u)

/-- Checks necessitation `(N)` over modal subformulas. -/
def verifyGridModalN (bs w : List Bool) : Bool :=
  let L := formulaNumTokens bs; let m := witnessWorlds w
  (List.range L).all fun i ↦
    !(isModalTok (formulaToken bs i)) ||
      !((List.range m).all fun u ↦ modalInBit bs w i u) ||
      ((List.range m).all fun u ↦ modalOutBit bs w i u)

/-- Checks seriality `(D)` over modal subformulas. -/
def verifyGridModalD (bs w : List Bool) : Bool :=
  let L := formulaNumTokens bs; let m := witnessWorlds w
  (List.range L).all fun i ↦
    !(isModalTok (formulaToken bs i)) ||
      !((List.range m).all fun u ↦ !(modalInBit bs w i u)) ||
      ((List.range m).all fun u ↦ !(modalOutBit bs w i u))

/-- Checks non-monotonic transitivity `(4, ¬M)` over modal subformula pairs. -/
def verifyGridModal4NonM (bs w : List Bool) : Bool :=
  let L := formulaNumTokens bs; let m := witnessWorlds w
  (List.range L).all fun i ↦ (List.range L).all fun j ↦
    !(isModalTok (formulaToken bs i) && isModalTok (formulaToken bs j)) ||
      !((List.range m).all fun u ↦ modalOutBit bs w i u == modalInBit bs w j u) ||
      ((List.range m).all fun u ↦ !(modalOutBit bs w i u) || modalOutBit bs w j u)

/-- Checks monotonic transitivity `(4, M)` over modal subformula pairs. -/
def verifyGridModal4M (bs w : List Bool) : Bool :=
  let L := formulaNumTokens bs; let m := witnessWorlds w
  (List.range L).all fun i ↦ (List.range L).all fun j ↦
    !(isModalTok (formulaToken bs i) && isModalTok (formulaToken bs j)) ||
      !((List.range m).all fun u ↦ !(modalOutBit bs w i u) || modalInBit bs w j u) ||
      ((List.range m).all fun u ↦ !(modalOutBit bs w i u) || modalOutBit bs w j u)

/-- Polynomial-time witness table verifier on formula bit-string `bs` and witness `w`. -/
def verifyGridWitnessBits (spec : LogicSpec) (bs w : List Bool) : Bool :=
  verifyGridBounds bs w && verifyGridCong bs w && verifyGridProp bs w && verifyGridModalE bs w &&
    (if spec.hasM then verifyGridModalM bs w else true) &&
    (if spec.hasN then verifyGridModalN bs w else true) &&
    (if spec.hasD then verifyGridModalD bs w else true) &&
    (if spec.has4 && !spec.hasM then verifyGridModal4NonM bs w else true) &&
    (if spec.has4 && spec.hasM then verifyGridModal4M bs w else true)

private lemma poly_witnessWorlds {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fw : α → List Bool} (hfw : ComputableInPolyTime ea id fw) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ witnessWorlds (fw x)) :=
  (hfw.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken

private lemma poly_witnessGridLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbs : α → List Bool} (hfbs : ComputableInPolyTime ea id fbs) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ witnessGridLen (fbs x)) :=
  padd (pmul (pconst 3) (hfbs.comp computableInPolyTime_formulaNumTokens)) (pconst 2)

private lemma poly_witnessBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbs fw : α → List Bool} {fu fi : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs) (hfw : ComputableInPolyTime ea id fw)
    (hfu : ComputableInPolyTime ea unaryUnit fu) (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ witnessBit (fbs x) (fw x) (fu x) (fi x)) :=
  pgetD hfw (padd (padd (padd (poly_witnessWorlds hfw) (pconst 1))
    (pmul hfu (poly_witnessGridLen hfbs))) hfi)

private lemma poly_modalInBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbs fw : α → List Bool} {fr fu : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs) (hfw : ComputableInPolyTime ea id fw)
    (hfr : ComputableInPolyTime ea unaryUnit fr) (hfu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea encodeBool (fun x ↦ modalInBit (fbs x) (fw x) (fr x) (fu x)) :=
  ComputableInPolyTime.ite (peq (poly_formulaToken hfbs hfr) (pconst 3))
    (poly_witnessBit hfbs hfw hfu (padd hfr (pconst 1)))
    (poly_witnessBit hfbs hfw hfu (padd hfr (pconst 1))).not

private lemma poly_modalOutBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbs fw : α → List Bool} {fr fu : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs) (hfw : ComputableInPolyTime ea id fw)
    (hfr : ComputableInPolyTime ea unaryUnit fr) (hfu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea encodeBool (fun x ↦ modalOutBit (fbs x) (fw x) (fr x) (fu x)) :=
  ComputableInPolyTime.ite (peq (poly_formulaToken hfbs hfr) (pconst 3))
    (poly_witnessBit hfbs hfw hfu hfr) (poly_witnessBit hfbs hfw hfu hfr).not

private lemma poly_isModalTok {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbs : α → List Bool} {fr : α → ℕ}
    (hfbs : ComputableInPolyTime ea id fbs) (hfr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isModalTok (formulaToken (fbs x) (fr x))) :=
  (peq (poly_formulaToken hfbs hfr) (pconst 3)).or (peq (poly_formulaToken hfbs hfr) (pconst 4))

private abbrev BoolPairEnc :=
  encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)

private lemma computableInPolyTime_verifyGridBounds :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridBounds p.1 p.2) := by
  have hbs : ComputableInPolyTime BoolPairEnc (id : List Bool → List Bool) Prod.fst := pfst
  have hw : ComputableInPolyTime BoolPairEnc (id : List Bool → List Bool) Prod.snd := psnd
  have hm := poly_witnessWorlds hw
  have he := hbs.comp computableInPolyTime_extCard
  exact ((ple (pconst 1) hm).and (ple hm (padd (pmul he he) (pconst 2)))).and
    (poly_witnessBit hbs hw (pconst 0) (pconst 0)).not

private lemma computableInPolyTime_verifyGridCong :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridCong p.1 p.2) := by
  let enc1 := encodeProdList BoolPairEnc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hbs3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun z ↦ z.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun z ↦ z.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hinner : ComputableInPolyTime enc3 encodeBool _ :=
    (poly_gridFormEq hbs3 (pfst.comp psnd) psnd).not.or
      ((poly_witnessBit hbs3 hw3 (pfst.comp (pfst.comp psnd)) (pfst.comp psnd)).beq_bool
        (poly_witnessBit hbs3 hw3 (pfst.comp (pfst.comp psnd)) psnd))
  have hG2 : ComputableInPolyTime enc2 unaryUnit (fun z ↦ witnessGridLen z.1.1.1) :=
    poly_witnessGridLen (pfst.comp (pfst.comp pfst))
  have hG1 : ComputableInPolyTime enc1 unaryUnit (fun z ↦ witnessGridLen z.1.1) :=
    poly_witnessGridLen (pfst.comp pfst)
  have hm0 : ComputableInPolyTime BoolPairEnc unaryUnit (fun p ↦ witnessWorlds p.2) :=
    poly_witnessWorlds psnd
  exact (hm0.forall_lt (hG1.forall_lt (hG2.forall_lt hinner))).of_eq fun ⟨bs, w⟩ ↦ by
    simp [verifyGridCong, Bool.beq_eq_decide_eq]

private lemma computableInPolyTime_verifyGridProp :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridProp p.1 p.2) := by
  let enc1 := encodeProdList BoolPairEnc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbs2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun z ↦ z.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun z ↦ z.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun z ↦ z.1.2) := pfst.comp psnd
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun z ↦ z.2) := psnd
  have hL2 := hbs2.comp computableInPolyTime_formulaNumTokens
  have htopBot := ((poly_gridFormEq hbs2 hi2 (pmul (pconst 3) hL2)).not.or
      (poly_witnessBit hbs2 hw2 hu2 hi2)).and
    ((poly_gridFormEq hbs2 hi2 (padd (pmul (pconst 3) hL2) (pconst 1))).not.or
      (poly_witnessBit hbs2 hw2 hu2 hi2).not)
  have htok := poly_formulaToken hbs2 hi2
  have hb_i := poly_witnessBit hbs2 hw2 hu2 hi2
  have hb_i1 := poly_witnessBit hbs2 hw2 hu2 (padd hi2 (pconst 1))
  have hb_snd := poly_witnessBit hbs2 hw2 hu2 (poly_subEnd hbs2 (padd hi2 (pconst 1)))
  have hb_L := poly_witnessBit hbs2 hw2 hu2 (padd hL2 hi2)
  have hb_2L := poly_witnessBit hbs2 hw2 hu2 (padd (pmul (pconst 2) hL2) hi2)
  have handC := (peq htok (pconst 5)).not.or (hb_i.beq_bool (hb_i1.and hb_snd))
  have horC := (peq htok (pconst 6)).not.or (hb_i.beq_bool (hb_i1.or hb_snd))
  have hnegC := (peq htok (pconst 2)).not.or (hb_i.beq_bool hb_i1.not)
  have hdiaC := (peq htok (pconst 4)).not.or
    ((hb_L.beq_bool hb_i1.not).and (hb_2L.beq_bool hb_i.not))
  have hL1 : ComputableInPolyTime enc1 unaryUnit (fun z ↦ formulaNumTokens z.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_formulaNumTokens
  have hG1 : ComputableInPolyTime enc1 unaryUnit (fun z ↦ witnessGridLen z.1.1) :=
    poly_witnessGridLen (pfst.comp pfst)
  have hm0 : ComputableInPolyTime BoolPairEnc unaryUnit (fun p ↦ witnessWorlds p.2) :=
    poly_witnessWorlds psnd
  exact hm0.forall_lt
    ((hG1.forall_lt htopBot).and (hL1.forall_lt (((handC.and horC).and hnegC).and hdiaC)))

private abbrev EncPair3 :=
  encodeProdList (encodeProdList (encodeProdList BoolPairEnc unaryUnit) unaryUnit) unaryUnit
private lemma enc3_bs : ComputableInPolyTime EncPair3 (id : List Bool → List Bool)
    (fun z : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1) :=
  pfst.comp (pfst.comp (pfst.comp pfst))
private lemma enc3_w : ComputableInPolyTime EncPair3 (id : List Bool → List Bool)
    (fun z : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦ z.1.1.1.2) :=
  pfst.comp (pfst.comp (pfst.comp psnd))
private lemma enc3_i : ComputableInPolyTime EncPair3 unaryUnit
    (fun z : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦ z.1.1.2) := pfst.comp (pfst.comp psnd)
private lemma enc3_j : ComputableInPolyTime EncPair3 unaryUnit
    (fun z : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦ z.1.2) := pfst.comp psnd

private lemma poly_modalPairCheck
    {P Q : (((List Bool × List Bool) × ℕ) × ℕ) × ℕ → Bool}
    (hP : ComputableInPolyTime EncPair3 encodeBool P)
    (hQ : ComputableInPolyTime EncPair3 encodeBool Q) :
    ComputableInPolyTime BoolPairEnc encodeBool
      (fun p ↦ (List.range (formulaNumTokens p.1)).all fun i ↦
        (List.range (formulaNumTokens p.1)).all fun j ↦
          !(isModalTok (formulaToken p.1 i) && isModalTok (formulaToken p.1 j)) ||
            !((List.range (witnessWorlds p.2)).all fun u ↦ P (((p, i), j), u)) ||
            ((List.range (witnessWorlds p.2)).all fun u ↦ Q (((p, i), j), u))) := by
  let enc1 := encodeProdList BoolPairEnc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbs2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun z ↦ z.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hm2 : ComputableInPolyTime enc2 unaryUnit (fun z ↦ witnessWorlds z.1.1.2) :=
    poly_witnessWorlds (pfst.comp (pfst.comp psnd))
  have hL1 : ComputableInPolyTime enc1 unaryUnit (fun z ↦ formulaNumTokens z.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_formulaNumTokens
  have hL0 : ComputableInPolyTime BoolPairEnc unaryUnit (fun p ↦ formulaNumTokens p.1) :=
    pfst.comp computableInPolyTime_formulaNumTokens
  have htok := (poly_isModalTok hbs2 (pfst.comp psnd)).and (poly_isModalTok hbs2 psnd)
  exact hL0.forall_lt (hL1.forall_lt ((htok.not.or (hm2.forall_lt hP).not).or (hm2.forall_lt hQ)))

private lemma poly_modalSingleCheck
    {P Q : ((List Bool × List Bool) × ℕ) × ℕ → Bool}
    (hP : ComputableInPolyTime
      (encodeProdList (encodeProdList BoolPairEnc unaryUnit) unaryUnit) encodeBool P)
    (hQ : ComputableInPolyTime
      (encodeProdList (encodeProdList BoolPairEnc unaryUnit) unaryUnit) encodeBool Q) :
    ComputableInPolyTime BoolPairEnc encodeBool
      (fun p ↦ (List.range (formulaNumTokens p.1)).all fun i ↦
        !(isModalTok (formulaToken p.1 i)) ||
          !((List.range (witnessWorlds p.2)).all fun u ↦ P ((p, i), u)) ||
          ((List.range (witnessWorlds p.2)).all fun u ↦ Q ((p, i), u))) := by
  let enc1 := encodeProdList BoolPairEnc unaryUnit
  have hm1 : ComputableInPolyTime enc1 unaryUnit (fun z ↦ witnessWorlds z.1.2) :=
    poly_witnessWorlds (pfst.comp psnd)
  have hL0 : ComputableInPolyTime BoolPairEnc unaryUnit (fun p ↦ formulaNumTokens p.1) :=
    pfst.comp computableInPolyTime_formulaNumTokens
  have htok : ComputableInPolyTime enc1 encodeBool (fun z ↦ isModalTok (formulaToken z.1.1 z.2)) :=
    poly_isModalTok (pfst.comp pfst) psnd
  exact hL0.forall_lt ((htok.not.or (hm1.forall_lt hP).not).or (hm1.forall_lt hQ))

private lemma computableInPolyTime_verifyGridModalE :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridModalE p.1 p.2) :=
  poly_modalPairCheck
    ((poly_modalInBit enc3_bs enc3_w enc3_i psnd).beq_bool
      (poly_modalInBit enc3_bs enc3_w enc3_j psnd))
    ((poly_modalOutBit enc3_bs enc3_w enc3_i psnd).beq_bool
      (poly_modalOutBit enc3_bs enc3_w enc3_j psnd))

private lemma computableInPolyTime_verifyGridModalM :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridModalM p.1 p.2) :=
  poly_modalPairCheck
    ((poly_modalInBit enc3_bs enc3_w enc3_i psnd).not.or
      (poly_modalInBit enc3_bs enc3_w enc3_j psnd))
    ((poly_modalOutBit enc3_bs enc3_w enc3_i psnd).not.or
      (poly_modalOutBit enc3_bs enc3_w enc3_j psnd))

private lemma computableInPolyTime_verifyGridModalN :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridModalN p.1 p.2) := by
  let enc2 := encodeProdList (encodeProdList BoolPairEnc unaryUnit) unaryUnit
  have hbs : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun z : ((List Bool × List Bool) × ℕ) × ℕ ↦ z.1.1.1) := pfst.comp (pfst.comp pfst)
  have hw : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun z : ((List Bool × List Bool) × ℕ) × ℕ ↦ z.1.1.2) := pfst.comp (pfst.comp psnd)
  exact poly_modalSingleCheck
    (poly_modalInBit hbs hw (pfst.comp psnd) psnd) (poly_modalOutBit hbs hw (pfst.comp psnd) psnd)

private lemma computableInPolyTime_verifyGridModalD :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridModalD p.1 p.2) := by
  let enc2 := encodeProdList (encodeProdList BoolPairEnc unaryUnit) unaryUnit
  have hbs : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun z : ((List Bool × List Bool) × ℕ) × ℕ ↦ z.1.1.1) := pfst.comp (pfst.comp pfst)
  have hw : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun z : ((List Bool × List Bool) × ℕ) × ℕ ↦ z.1.1.2) := pfst.comp (pfst.comp psnd)
  exact poly_modalSingleCheck
    (poly_modalInBit hbs hw (pfst.comp psnd) psnd).not
    (poly_modalOutBit hbs hw (pfst.comp psnd) psnd).not

private lemma computableInPolyTime_verifyGridModal4NonM :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridModal4NonM p.1 p.2) :=
  poly_modalPairCheck
    ((poly_modalOutBit enc3_bs enc3_w enc3_i psnd).beq_bool
      (poly_modalInBit enc3_bs enc3_w enc3_j psnd))
    ((poly_modalOutBit enc3_bs enc3_w enc3_i psnd).not.or
      (poly_modalOutBit enc3_bs enc3_w enc3_j psnd))

private lemma computableInPolyTime_verifyGridModal4M :
    ComputableInPolyTime BoolPairEnc encodeBool (fun p ↦ verifyGridModal4M p.1 p.2) :=
  poly_modalPairCheck
    ((poly_modalOutBit enc3_bs enc3_w enc3_i psnd).not.or
      (poly_modalInBit enc3_bs enc3_w enc3_j psnd))
    ((poly_modalOutBit enc3_bs enc3_w enc3_i psnd).not.or
      (poly_modalOutBit enc3_bs enc3_w enc3_j psnd))

/-- `verifyGridWitnessBits spec` is computable in polynomial time under `encodeModalFormula`. -/
theorem computableInPolyTime_verifyGridWitnessBits (spec : LogicSpec) :
    ComputableInPolyTime (encodeProdList encodeModalFormula (id : List Bool → List Bool))
      encodeBool (fun p ↦ verifyGridWitnessBits spec (encodeModalFormula p.1) p.2) := by
  have hM : ComputableInPolyTime BoolPairEnc encodeBool
      (fun p ↦ if spec.hasM then verifyGridModalM p.1 p.2 else true) := by
    cases spec.hasM <;> first | exact pconst true | exact computableInPolyTime_verifyGridModalM
  have hN : ComputableInPolyTime BoolPairEnc encodeBool
      (fun p ↦ if spec.hasN then verifyGridModalN p.1 p.2 else true) := by
    cases spec.hasN <;> first | exact pconst true | exact computableInPolyTime_verifyGridModalN
  have hD : ComputableInPolyTime BoolPairEnc encodeBool
      (fun p ↦ if spec.hasD then verifyGridModalD p.1 p.2 else true) := by
    cases spec.hasD <;> first | exact pconst true | exact computableInPolyTime_verifyGridModalD
  have h4n : ComputableInPolyTime BoolPairEnc encodeBool
      (fun p ↦ if spec.has4 && !spec.hasM then verifyGridModal4NonM p.1 p.2 else true) := by
    cases spec.has4 <;> cases spec.hasM <;>
      first | exact pconst true | exact computableInPolyTime_verifyGridModal4NonM
  have h4m : ComputableInPolyTime BoolPairEnc encodeBool
      (fun p ↦ if spec.has4 && spec.hasM then verifyGridModal4M p.1 p.2 else true) := by
    cases spec.has4 <;> cases spec.hasM <;>
      first | exact pconst true | exact computableInPolyTime_verifyGridModal4M
  have hbits := (((((((computableInPolyTime_verifyGridBounds.and
    computableInPolyTime_verifyGridCong).and computableInPolyTime_verifyGridProp).and
    computableInPolyTime_verifyGridModalE).and hM).and hN).and hD).and h4n).and h4m
  exact ((pfst.comp modalFormula_encode_id).prodMk psnd).comp hbits

/-! ### Section 2: Witness Equivalence and $\mathrm{coNP}$/$\mathrm{NP}$ Upper Bounds -/

/-- Polynomial upper bound on the bit-length of a grid witness table for `φ`. -/
noncomputable def vardiWitnessPoly : Polynomial ℕ :=
  ((Polynomial.C 3 * Polynomial.X + Polynomial.C 2) ^ 2 + Polynomial.C 2) *
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 3)

private noncomputable def gridToExt (φ : ModalFormula ℕ) (idx : ℕ) :
    Fin (subformulaExtList φ).length :=
  (findFinIdx? (gridEntry φ idx) (subformulaExtList φ)).getD
    ⟨0, length_subformulaExtList_pos φ⟩

private lemma subformulaExtList_getElem_gridToExt (φ : ModalFormula ℕ) {idx : ℕ}
    (hidx : idx < 3 * φ.subformulaList.length + 2) :
    (subformulaExtList φ)[(gridToExt φ idx).1] = gridEntry φ idx := by
  have hmem : gridEntry φ idx ∈ subformulaExtList φ :=
    (mem_gridList_iff φ _).mp (gridEntry_mem_gridList φ hidx)
  obtain ⟨k, hk, hget⟩ := exists_findFinIdx?_of_mem hmem
  simp [gridToExt, hk, hget]

private lemma length_flatMap_range_map {α : Type*} (m G : ℕ) (f : ℕ → ℕ → α) :
    ((List.range m).flatMap fun u ↦ (List.range G).map fun idx ↦ f u idx).length = m * G := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      List.length_map, List.length_range, Nat.add_one_mul]

private lemma getD_flatMap_range_map (m G : ℕ) (f : ℕ → ℕ → Bool) {u idx : ℕ}
    (hu : u < m) (hidx : idx < G) :
    ((List.range m).flatMap fun u' ↦ (List.range G).map fun j ↦ f u' j).getD (u * G + idx) false =
      f u idx := by
  induction m generalizing u with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hum : u < m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left]
      · rw [← List.getD_eq_getElem?_getD]; exact ih hum
      · rw [length_flatMap_range_map]; nlinarith
    · have hmu : u = m := by omega
      rw [hmu, List.getD_eq_getElem?_getD, List.getElem?_append_right]
      · rw [length_flatMap_range_map, show m * G + idx - m * G = idx by omega,
          List.getElem?_eq_getElem (by simp [hidx])]
        simp
      · rw [length_flatMap_range_map]; omega

private lemma getD_encodeUnaryNat_append_right (m : ℕ) (rest : List Bool) (q : ℕ) :
    (encodeUnaryNat m ++ rest).getD (m + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_encodeUnaryNat]; omega)]
  simp [length_encodeUnaryNat]

private lemma witness_to_verify (spec : LogicSpec) (φ : ModalFormula ℕ) (vw : ValidWitness spec φ)
    (hm_le : vw.m ≤ (subformulaExtList φ).length ^ 2 + 1) :
    ∃ w : List Bool, w.length ≤ vardiWitnessPoly.eval (encodeModalFormula φ).length ∧
      verifyGridWitnessBits spec (encodeModalFormula φ) w = true := by
  set bs := encodeModalFormula φ; set L := φ.subformulaList.length; set G := 3 * L + 2
  have hL_def : L = φ.subformulaList.length := rfl
  have hG_def : G = 3 * L + 2 := rfl
  let flatBits : List Bool := (List.range vw.m).flatMap fun u ↦
    (List.range G).map fun idx ↦ if hu : u < vw.m then vw.val ⟨u, hu⟩ (gridToExt φ idx) else false
  let w := encodeUnaryNat vw.m ++ flatBits
  refine ⟨w, ?_, ?_⟩
  · have hlen_w : w.length = vw.m + 1 + vw.m * G := by
      simp [w, flatBits, length_encodeUnaryNat]
    have hm_G : vw.m ≤ G ^ 2 + 1 :=
      hm_le.trans (Nat.add_le_add_right (Nat.pow_le_pow_left (length_subformulaExtList_le φ) 2) 1)
    have hG_bs : G ≤ 3 * bs.length + 2 := by
      have hbs_len : bs.length = (encodeModalFormula φ).length := rfl
      have := le_length_encodeModalFormula φ; omega
    have hv_eq : vardiWitnessPoly.eval bs.length =
        ((3 * bs.length + 2) ^ 2 + 2) * (3 * bs.length + 3) := by simp [vardiWitnessPoly]
    rw [hlen_w, hv_eq]
    have h1 : vw.m + 1 + vw.m * G = vw.m * (G + 1) + 1 := by ring
    have h2 : vw.m * (G + 1) + 1 ≤ (G ^ 2 + 2) * (G + 1) := by nlinarith [vw.hm_pos]
    exact h1 ▸ h2.trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_left hG_bs 2) 2)
      (by omega))
  · have hmw : witnessWorlds w = vw.m := by
      rw [witnessWorlds]; dsimp only [w]; rw [nthUnaryToken_encodeUnaryNat_append]
    have hGb : witnessGridLen bs = G := by rw [witnessGridLen, formulaNumTokens_encodeModalFormula]
    have hLb : formulaNumTokens bs = L := formulaNumTokens_encodeModalFormula φ
    have hbit : ∀ (u idx : ℕ) (hu : u < vw.m), idx < G →
        witnessBit bs w u idx = vw.val ⟨u, hu⟩ (gridToExt φ idx) := fun u idx hu hidx ↦ by
      rw [witnessBit, hmw, hGb]; dsimp only [w]
      rw [show vw.m + 1 + u * G + idx = vw.m + 1 + (u * G + idx) by omega,
        getD_encodeUnaryNat_append_right, getD_flatMap_range_map vw.m G _ hu hidx]
      simp only [hu, ↓reduceDIte]
    have hmod_pair : ∀ r : ℕ, (hr : r < L) → isModalTok (formulaToken bs r) = true →
        ∃ (i₀ : Fin (subformulaExtList φ).length) (X B : Set (Fin vw.m)),
          boxPair φ vw.val i₀ = some (X, B) ∧
          (∀ u : Fin vw.m, (u ∈ X ↔ modalInBit bs w r u.1 = true) ∧
            (u ∈ B ↔ modalOutBit bs w r u.1 = true)) := by
      intro r hr hm
      simp only [isModalTok, Bool.or_eq_true, decide_eq_true_eq] at hm
      rcases hm with ht3 | ht4
      · obtain ⟨ψ, hψ⟩ := (formulaToken_eq_three_iff φ hr).mp ht3
        obtain ⟨hr1, hget1⟩ := box_child_at φ hr hψ
        let i₀ := gridToExt φ r; let j₀ := gridToExt φ (r + 1)
        have hi₀ : (subformulaExtList φ)[i₀.1] = .box ψ := by
          rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hr, hψ]
        have hj₀ : (subformulaExtList φ)[j₀.1] = ψ := by
          rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hr1, hget1]
        refine ⟨i₀, _, _, boxPair_eq_some_iff.mpr (Or.inl ⟨ψ, j₀, hi₀, hj₀, rfl, rfl⟩), fun u ↦ ?_⟩
        simp [i₀, j₀, modalInBit, modalOutBit, ht3, hbit u.1 (r + 1) u.2 (by omega),
          hbit u.1 r u.2 (by omega)]
      · obtain ⟨ψ, hψ⟩ := (formulaToken_eq_four_iff φ hr).mp ht4
        obtain ⟨hr1, hget1⟩ := dia_child_at φ hr hψ
        let i₀ := gridToExt φ r; let j₀ := gridToExt φ (r + 1)
        have hi₀ : (subformulaExtList φ)[i₀.1] = .dia ψ := by
          rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hr, hψ]
        have hj₀ : (subformulaExtList φ)[j₀.1] = ψ := by
          rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hr1, hget1]
        refine ⟨i₀, _, _, boxPair_eq_some_iff.mpr (Or.inr ⟨ψ, j₀, hi₀, hj₀, rfl, rfl⟩), fun u ↦ ?_⟩
        simp [i₀, j₀, modalInBit, modalOutBit, ht4, hbit u.1 (r + 1) u.2 (by omega),
          hbit u.1 r u.2 (by omega)]
    have hB : verifyGridBounds bs w = true := by
      simp only [verifyGridBounds, hmw, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      rw [extCard_encodeModalFormula φ]
      have h0eq : gridToExt φ 0 = ⟨0, length_subformulaExtList_pos φ⟩ := by
        have hfind : findFinIdx? (gridEntry φ 0) (subformulaExtList φ) =
            some ⟨0, length_subformulaExtList_pos φ⟩ :=
          (findFinIdx?_eq_some_iff_of_nodup (nodup_subformulaExtList φ)).mpr (by
            rw [gridEntry_zero, head_subformulaExtList])
        simp only [gridToExt, hfind, Option.getD_some]
      refine ⟨⟨vw.hm_pos, by simpa [sq] using vw.hm_bound⟩, ?_⟩
      rw [hbit 0 0 vw.hm_pos (by omega), h0eq, vw.root_false]
    have hC : verifyGridCong bs w = true := by
      simp only [verifyGridCong, hmw, hGb, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      intro u hu i hi j hj
      by_cases heq : gridFormEq bs i j = true
      · right; have hge := (gridFormEq_encodeModalFormula_iff φ hi hj).mp heq
        rw [hbit u i hu hi, hbit u j hu hj]
        have hext : (subformulaExtList φ)[(gridToExt φ i).1] =
            (subformulaExtList φ)[(gridToExt φ j).1] := by
          rw [subformulaExtList_getElem_gridToExt φ hi, subformulaExtList_getElem_gridToExt φ hj,
            hge]
        rw [Fin.ext ((nodup_subformulaExtList φ).getElem_inj_iff.mp hext)]
      · exact Or.inl (Bool.eq_false_iff.mpr heq)
    have hP : verifyGridProp bs w = true := by
      simp only [verifyGridProp, hmw, hGb, hLb, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      intro u hu; constructor
      · intro i hi; constructor
        · by_cases htop : gridFormEq bs i (3 * L) = true
          · right; rw [hbit u i hu hi]; apply vw.top_ok
            rw [subformulaExtList_getElem_gridToExt φ hi,
              (gridFormEq_encodeModalFormula_iff φ hi (by omega)).mp htop, gridEntry_top_slot φ]
          · exact Or.inl (Bool.eq_false_iff.mpr htop)
        · by_cases hbot : gridFormEq bs i (3 * L + 1) = true
          · right; rw [hbit u i hu hi]; apply vw.bot_ok
            rw [subformulaExtList_getElem_gridToExt φ hi,
              (gridFormEq_encodeModalFormula_iff φ hi (by omega)).mp hbot, gridEntry_bot_slot φ]
          · exact Or.inl (Bool.eq_false_iff.mpr hbot)
      · intro i hi; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · by_cases ht : formulaToken bs i = 5
          · right; obtain ⟨ψ, χ, hψχ⟩ := (formulaToken_eq_five_iff φ hi).mp ht
            obtain ⟨h1, h2, hget1, hget2⟩ := and_children_at φ hi hψχ
            have h2G : subEnd bs (i + 1) < G := by
              have h2eq : subEnd bs (i + 1) = subEnd (encodeModalFormula φ) (i + 1) := rfl
              omega
            rw [hbit u i hu (by omega), hbit u (i + 1) hu (by omega),
              hbit u (subEnd bs (i + 1)) hu h2G]
            refine vw.and_ok ⟨u, hu⟩ (gridToExt φ i) (gridToExt φ (i + 1))
              (gridToExt φ (subEnd bs (i + 1))) ψ χ ?_ ?_ ?_
            · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hi, hψχ]
            · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ h1, hget1]
            · rw [subformulaExtList_getElem_gridToExt φ h2G, gridEntry_lt φ h2, hget2]
          · exact Or.inl (decide_eq_false ht)
        · by_cases ht : formulaToken bs i = 6
          · right; obtain ⟨ψ, χ, hψχ⟩ := (formulaToken_eq_six_iff φ hi).mp ht
            obtain ⟨h1, h2, hget1, hget2⟩ := or_children_at φ hi hψχ
            have h2G : subEnd bs (i + 1) < G := by
              have h2eq : subEnd bs (i + 1) = subEnd (encodeModalFormula φ) (i + 1) := rfl
              omega
            rw [hbit u i hu (by omega), hbit u (i + 1) hu (by omega),
              hbit u (subEnd bs (i + 1)) hu h2G]
            refine vw.or_ok ⟨u, hu⟩ (gridToExt φ i) (gridToExt φ (i + 1))
              (gridToExt φ (subEnd bs (i + 1))) ψ χ ?_ ?_ ?_
            · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hi, hψχ]
            · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ h1, hget1]
            · rw [subformulaExtList_getElem_gridToExt φ h2G, gridEntry_lt φ h2, hget2]
          · exact Or.inl (decide_eq_false ht)
        · by_cases ht : formulaToken bs i = 2
          · right; obtain ⟨ψ, hψ⟩ := (formulaToken_eq_two_iff φ hi).mp ht
            obtain ⟨h1, hget1⟩ := neg_child_at φ hi hψ
            rw [hbit u i hu (by omega), hbit u (i + 1) hu (by omega)]
            refine vw.neg_ok ⟨u, hu⟩ (gridToExt φ i) (gridToExt φ (i + 1)) ψ ?_ ?_
            · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hi, hψ]
            · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ h1, hget1]
          · exact Or.inl (decide_eq_false ht)
        · by_cases ht : formulaToken bs i = 4
          · right; obtain ⟨ψ, hψ⟩ := (formulaToken_eq_four_iff φ hi).mp ht
            obtain ⟨h1, hget1⟩ := dia_child_at φ hi hψ
            rw [hbit u (L + i) hu (by omega), hbit u (i + 1) hu (by omega),
              hbit u (2 * L + i) hu (by omega), hbit u i hu (by omega)]
            constructor
            · refine vw.neg_ok ⟨u, hu⟩ (gridToExt φ (L + i)) (gridToExt φ (i + 1)) ψ ?_ ?_
              · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_dia_neg φ hi hψ]
              · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ h1, hget1]
            · refine vw.neg_ok ⟨u, hu⟩ (gridToExt φ (2 * L + i)) (gridToExt φ i) ψ.dia ?_ ?_
              · rw [subformulaExtList_getElem_gridToExt φ (by omega),
                  gridEntry_dia_dia_neg φ hi hψ]
              · rw [subformulaExtList_getElem_gridToExt φ (by omega), gridEntry_lt φ hi, hψ]
          · exact Or.inl (decide_eq_false ht)
    have hE : verifyGridModalE bs w = true := by
      simp only [verifyGridModalE, hLb, hmw, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq]
      intro i hi j hj
      by_cases hmi : isModalTok (formulaToken bs i) = true
      · by_cases hmj : isModalTok (formulaToken bs j) = true
        · by_cases hin : ∀ u < vw.m, modalInBit bs w i u = modalInBit bs w j u
          · right; obtain ⟨i₀, Xi, Bi, hbpi, hri⟩ := hmod_pair i hi hmi
            obtain ⟨j₀, Xj, Bj, hbpj, hrj⟩ := hmod_pair j hj hmj
            have hX : Xi = Xj := Set.ext fun u ↦ by rw [(hri u).1, (hrj u).1, hin u.1 u.2]
            have hB := vw.cong_ok i₀ j₀ Xi Bi Xj Bj hbpi hbpj hX
            intro u hu
            have hmem : (⟨u, hu⟩ : Fin vw.m) ∈ Bi ↔ (⟨u, hu⟩ : Fin vw.m) ∈ Bj := by rw [hB]
            simpa [(hri ⟨u, hu⟩).2, (hrj ⟨u, hu⟩).2] using hmem
          · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr fun h ↦ hin fun u hu ↦ by
              simpa [beq_iff_eq] using List.all_eq_true.mp h u (List.mem_range.mpr hu)))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
            hmj (by simp only [Bool.and_eq_true] at h; exact h.2)))
      · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
          hmi (by simp only [Bool.and_eq_true] at h; exact h.1)))
    have hM : (if spec.hasM then verifyGridModalM bs w else true) = true := by
      split_ifs with hsM
      · simp only [verifyGridModalM, hLb, hmw, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true']
        intro i hi j hj
        by_cases hmi : isModalTok (formulaToken bs i) = true
        · by_cases hmj : isModalTok (formulaToken bs j) = true
          · by_cases hin : ∀ u < vw.m, modalInBit bs w i u = true → modalInBit bs w j u = true
            · right; obtain ⟨i₀, Xi, Bi, hbpi, hri⟩ := hmod_pair i hi hmi
              obtain ⟨j₀, Xj, Bj, hbpj, hrj⟩ := hmod_pair j hj hmj
              have hX : Xi ⊆ Xj := fun u hu ↦ (hrj u).1.mpr (hin u.1 u.2 ((hri u).1.mp hu))
              have hB := vw.mono_ok hsM i₀ j₀ Xi Bi Xj Bj hbpi hbpj hX
              intro u hu; by_cases hoi : modalOutBit bs w i u = true
              · exact Or.inr ((hrj ⟨u, hu⟩).2.mp (hB ((hri ⟨u, hu⟩).2.mpr hoi)))
              · exact Or.inl (Bool.eq_false_iff.mpr hoi)
            · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr fun h ↦ hin fun u hu hi' ↦ by
                have hu' := List.all_eq_true.mp h u (List.mem_range.mpr hu)
                simp only [hi', Bool.not_true, Bool.false_or] at hu'; exact hu'))
          · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
            hmj (by simp only [Bool.and_eq_true] at h; exact h.2)))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
          hmi (by simp only [Bool.and_eq_true] at h; exact h.1)))
      · rfl
    have hN : (if spec.hasN then verifyGridModalN bs w else true) = true := by
      split_ifs with hsN
      · simp only [verifyGridModalN, hLb, hmw, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true']
        intro i hi
        by_cases hmi : isModalTok (formulaToken bs i) = true
        · by_cases hin : ∀ u < vw.m, modalInBit bs w i u = true
          · right; obtain ⟨i₀, Xi, Bi, hbpi, hri⟩ := hmod_pair i hi hmi
            have hX : Xi = Set.univ :=
              Set.eq_univ_iff_forall.mpr fun u ↦ (hri u).1.mpr (hin u.1 u.2)
            have hB := vw.nec_ok hsN i₀ Xi Bi hbpi hX
            intro u hu; exact (hri ⟨u, hu⟩).2.mp (hB ▸ Set.mem_univ _)
          · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr fun h ↦ hin fun u hu ↦
              List.all_eq_true.mp h u (List.mem_range.mpr hu)))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hmi))
      · rfl
    have hD : (if spec.hasD then verifyGridModalD bs w else true) = true := by
      split_ifs with hsD
      · simp only [verifyGridModalD, hLb, hmw, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true']
        intro i hi
        by_cases hmi : isModalTok (formulaToken bs i) = true
        · by_cases hin : ∀ u < vw.m, modalInBit bs w i u = false
          · right; obtain ⟨i₀, Xi, Bi, hbpi, hri⟩ := hmod_pair i hi hmi
            have hX : Xi = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
              have := (hri u).1.mp hu; rw [hin u.1 u.2] at this; cases this
            have hB := vw.serial_ok hsD i₀ Xi Bi hbpi hX
            intro u hu; by_contra hnot
            have hmem : (⟨u, hu⟩ : Fin vw.m) ∈ Bi := (hri ⟨u, hu⟩).2.mpr (by simpa using hnot)
            rw [hB] at hmem; exact hmem
          · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr fun h ↦ hin fun u hu ↦ by
              have hu' := List.all_eq_true.mp h u (List.mem_range.mpr hu)
              simpa using hu'))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hmi))
      · rfl
    have h4n : (if spec.has4 && !spec.hasM then verifyGridModal4NonM bs w else true) = true := by
      split_ifs with hs4n
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs4n
        simp only [verifyGridModal4NonM, hLb, hmw, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, Bool.not_eq_true']
        intro i hi j hj
        by_cases hmi : isModalTok (formulaToken bs i) = true
        · by_cases hmj : isModalTok (formulaToken bs j) = true
          · by_cases hin : ∀ u < vw.m, modalOutBit bs w i u = modalInBit bs w j u
            · right; obtain ⟨i₀, Xi, Bi, hbpi, hri⟩ := hmod_pair i hi hmi
              obtain ⟨j₀, Xj, Bj, hbpj, hrj⟩ := hmod_pair j hj hmj
              have hBX : Bi = Xj := Set.ext fun u ↦ by rw [(hri u).2, (hrj u).1, hin u.1 u.2]
              have hB := vw.trans_nonMono_ok hs4n.1 hs4n.2 i₀ j₀ Xi Bi Xj Bj hbpi hbpj hBX
              intro u hu; by_cases hoi : modalOutBit bs w i u = true
              · exact Or.inr ((hrj ⟨u, hu⟩).2.mp (hB ((hri ⟨u, hu⟩).2.mpr hoi)))
              · exact Or.inl (Bool.eq_false_iff.mpr hoi)
            · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr fun h ↦ hin fun u hu ↦ by
                simpa [beq_iff_eq] using List.all_eq_true.mp h u (List.mem_range.mpr hu)))
          · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
            hmj (by simp only [Bool.and_eq_true] at h; exact h.2)))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
          hmi (by simp only [Bool.and_eq_true] at h; exact h.1)))
      · rfl
    have h4m : (if spec.has4 && spec.hasM then verifyGridModal4M bs w else true) = true := by
      split_ifs with hs4m
      · simp only [Bool.and_eq_true] at hs4m
        simp only [verifyGridModal4M, hLb, hmw, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true']
        intro i hi j hj
        by_cases hmi : isModalTok (formulaToken bs i) = true
        · by_cases hmj : isModalTok (formulaToken bs j) = true
          · by_cases hin : ∀ u < vw.m, modalOutBit bs w i u = true → modalInBit bs w j u = true
            · right; obtain ⟨i₀, Xi, Bi, hbpi, hri⟩ := hmod_pair i hi hmi
              obtain ⟨j₀, Xj, Bj, hbpj, hrj⟩ := hmod_pair j hj hmj
              have hBX : Bi ⊆ Xj := fun u hu ↦ (hrj u).1.mpr (hin u.1 u.2 ((hri u).2.mp hu))
              have hB := vw.trans_mono_ok hs4m.1 hs4m.2 i₀ j₀ Xi Bi Xj Bj hbpi hbpj hBX
              intro u hu; by_cases hoi : modalOutBit bs w i u = true
              · exact Or.inr ((hrj ⟨u, hu⟩).2.mp (hB ((hri ⟨u, hu⟩).2.mpr hoi)))
              · exact Or.inl (Bool.eq_false_iff.mpr hoi)
            · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr fun h ↦ hin fun u hu hi' ↦ by
                have hu' := List.all_eq_true.mp h u (List.mem_range.mpr hu)
                simp only [hi', Bool.not_true, Bool.false_or] at hu'; exact hu'))
          · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
            hmj (by simp only [Bool.and_eq_true] at h; exact h.2)))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr fun h ↦
          hmi (by simp only [Bool.and_eq_true] at h; exact h.1)))
      · rfl
    simp only [verifyGridWitnessBits, hB, hC, hP, hE, hM, hN, hD, h4n, h4m, Bool.and_true]

private noncomputable def extToGrid (φ : ModalFormula ℕ) (k : Fin (subformulaExtList φ).length) :
    ℕ :=
  ((findFinIdx? (subformulaExtList φ)[k.1] (gridList φ)).getD
    ⟨0, by rw [length_gridList]; omega⟩).1

private lemma extToGrid_lt (φ : ModalFormula ℕ) (k : Fin (subformulaExtList φ).length) :
    extToGrid φ k < 3 * φ.subformulaList.length + 2 := by
  have hlt := ((findFinIdx? (subformulaExtList φ)[k.1] (gridList φ)).getD
    ⟨0, by rw [length_gridList]; omega⟩).2
  rw [← length_gridList φ]
  exact hlt

private lemma gridEntry_extToGrid (φ : ModalFormula ℕ) (k : Fin (subformulaExtList φ).length) :
    gridEntry φ (extToGrid φ k) = (subformulaExtList φ)[k.1] := by
  have hmem : (subformulaExtList φ)[k.1] ∈ gridList φ :=
    (mem_gridList_iff φ _).mpr (List.getElem_mem k.2)
  obtain ⟨j, hj, hget⟩ := exists_findFinIdx?_of_mem hmem
  simp only [extToGrid, hj, Option.getD_some]
  simpa [getElem_gridList φ j.2] using hget

private lemma verify_to_not_mem (spec : LogicSpec) (φ : ModalFormula ℕ) (w : List Bool)
    (hv : verifyGridWitnessBits spec (encodeModalFormula φ) w = true) :
    φ ∉ nonNormalLogic spec := by
  set bs := encodeModalFormula φ; set L := φ.subformulaList.length; set G := 3 * L + 2
  set m := witnessWorlds w
  have hL_def : L = φ.subformulaList.length := rfl
  have hG_def : G = 3 * L + 2 := rfl
  have hL : formulaNumTokens bs = L := formulaNumTokens_encodeModalFormula φ
  have hG : witnessGridLen bs = G := by rw [witnessGridLen, hL]
  simp only [verifyGridWitnessBits, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hB, hC⟩, hP⟩, hE⟩, hM⟩, hN⟩, hD⟩, h4n⟩, h4m⟩
  simp only [verifyGridBounds, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hB
  rcases hB with ⟨⟨hm_pos, hm_bound⟩, hroot⟩
  have hcong : ∀ u < m, ∀ i < G, ∀ j < G,
      gridEntry φ i = gridEntry φ j → witnessBit bs w u i = witnessBit bs w u j := by
    simp only [verifyGridCong, hG, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hC
    intro u hu i hi j hj hge
    have hfeq := (gridFormEq_encodeModalFormula_iff φ hi hj).mpr hge
    rcases hC u hu i hi j hj with hbad | heq
    · rw [hfeq] at hbad; cases hbad
    · exact heq
  simp only [verifyGridProp, hL, hG, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hP
  let val : Fin m → Fin (subformulaExtList φ).length → Bool :=
    fun u k ↦ witnessBit bs w u.1 (extToGrid φ k)
  have hval_eq : ∀ (u : Fin m) (k : Fin (subformulaExtList φ).length) {idx : ℕ},
      idx < 3 * L + 2 → (subformulaExtList φ)[k.1] = gridEntry φ idx →
      val u k = witnessBit bs w u.1 idx :=
    fun u k idx hidx hge ↦ hcong u.1 u.2 (extToGrid φ k) (extToGrid_lt φ k) idx hidx
      ((gridEntry_extToGrid φ k).trans hge)
  have hltG : ∀ {x : ℕ}, x < L → x < 3 * L + 2 := fun hx ↦ by omega
  have hbox_tok : ∀ (i : Fin (subformulaExtList φ).length) (Xi Bi : Set (Fin m)),
      boxPair φ val i = some (Xi, Bi) →
      ∃ (r : ℕ) (hr : r < L), isModalTok (formulaToken bs r) = true ∧
        (∀ u : Fin m, (u ∈ Xi ↔ modalInBit bs w r u.1 = true) ∧
          (u ∈ Bi ↔ modalOutBit bs w r u.1 = true)) := by
    intro i Xi Bi hbp
    rcases boxPair_eq_some_iff.mp hbp with ⟨ψ, j, hi, hj, rfl, rfl⟩ | ⟨ψ, j, hi, hj, rfl, rfl⟩
    · have hmem : ψ.box ∈ φ.subformulaList := by
        rcases (mem_subformulaExtList_iff φ ψ.box).mp (hi ▸ List.getElem_mem i.2) with
          h | ⟨_, _, h | h⟩ | h | h <;> first | exact h | cases h
      obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hmem
      obtain ⟨hr1, hget1⟩ := box_child_at φ hr hSr
      have ht3 : formulaToken bs r = 3 := (formulaToken_eq_three_iff φ hr).mpr ⟨ψ, hSr⟩
      refine ⟨r, hr, by simp [isModalTok, ht3], fun u ↦ ?_⟩
      have hvi := hval_eq u i (hltG hr) (by rw [hi, gridEntry_lt φ hr, hSr])
      have hvj := hval_eq u j (hltG hr1) (by rw [hj, gridEntry_lt φ hr1, hget1])
      simp [modalInBit, modalOutBit, ht3, hvi, hvj]
    · have hmem : ψ.dia ∈ φ.subformulaList := by
        rcases (mem_subformulaExtList_iff φ ψ.dia).mp (hi ▸ List.getElem_mem i.2) with
          h | ⟨_, _, h | h⟩ | h | h <;> first | exact h | cases h
      obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hmem
      obtain ⟨hr1, hget1⟩ := dia_child_at φ hr hSr
      have ht4 : formulaToken bs r = 4 := (formulaToken_eq_four_iff φ hr).mpr ⟨ψ, hSr⟩
      refine ⟨r, hr, by simp [isModalTok, ht4], fun u ↦ ?_⟩
      have hvi := hval_eq u i (hltG hr) (by rw [hi, gridEntry_lt φ hr, hSr])
      have hvj := hval_eq u j (hltG hr1) (by rw [hj, gridEntry_lt φ hr1, hget1])
      simp [modalInBit, modalOutBit, ht4, hvi, hvj]
  refine witness_implies_not_mem (spec := spec) (φ := φ) {
    m := m
    hm_pos := hm_pos
    hm_bound := by rw [extCard_encodeModalFormula φ] at hm_bound; simpa [sq] using hm_bound
    val := val
    root_false := by
      rw [hval_eq ⟨0, hm_pos⟩ ⟨0, length_subformulaExtList_pos φ⟩ (Nat.zero_lt_succ _)
        (by rw [head_subformulaExtList, gridEntry_zero]), hroot]
    top_ok := fun u i hi ↦ by
      rw [hval_eq u i (by omega) (hi.trans (gridEntry_top_slot φ).symm)]
      have hfeq : gridFormEq bs (3 * L) (3 * L) = true :=
        (gridFormEq_encodeModalFormula_iff φ (by omega) (by omega)).mpr rfl
      rcases ((hP u.1 u.2).1 (3 * L) (by omega)).1 with hbad | ht
      · rw [hfeq] at hbad; cases hbad
      · exact ht
    bot_ok := fun u i hi ↦ by
      rw [hval_eq u i (by omega) (hi.trans (gridEntry_bot_slot φ).symm)]
      have hfeq : gridFormEq bs (3 * L + 1) (3 * L + 1) = true :=
        (gridFormEq_encodeModalFormula_iff φ (by omega) (by omega)).mpr rfl
      rcases ((hP u.1 u.2).1 (3 * L + 1) (by omega)).2 with hbad | hf
      · rw [hfeq] at hbad; cases hbad
      · exact hf
    and_ok := fun u i j₁ j₂ α β hi hj₁ hj₂ ↦ by
      have hmem : (α.and β) ∈ φ.subformulaList := by
        rcases (mem_subformulaExtList_iff φ (α.and β)).mp (hi ▸ List.getElem_mem i.2) with
          h | ⟨_, _, h | h⟩ | h | h <;> first | exact h | cases h
      obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hmem
      obtain ⟨h1, h2, hget1, hget2⟩ := and_children_at φ hr hSr
      have ht5 : formulaToken bs r = 5 := (formulaToken_eq_five_iff φ hr).mpr ⟨α, β, hSr⟩
      rw [hval_eq u i (hltG hr) (by rw [hi, gridEntry_lt φ hr, hSr]),
        hval_eq u j₁ (hltG h1) (by rw [hj₁, gridEntry_lt φ h1, hget1]),
        hval_eq u j₂ (hltG h2) (by rw [hj₂, gridEntry_lt φ h2, hget2])]
      rcases ((hP u.1 u.2).2 r hr).1.1.1 with hbad | heq
      · simp [ht5] at hbad
      · exact heq
    or_ok := fun u i j₁ j₂ α β hi hj₁ hj₂ ↦ by
      have hmem : (α.or β) ∈ φ.subformulaList := by
        rcases (mem_subformulaExtList_iff φ (α.or β)).mp (hi ▸ List.getElem_mem i.2) with
          h | ⟨_, _, h | h⟩ | h | h <;> first | exact h | cases h
      obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hmem
      obtain ⟨h1, h2, hget1, hget2⟩ := or_children_at φ hr hSr
      have ht6 : formulaToken bs r = 6 := (formulaToken_eq_six_iff φ hr).mpr ⟨α, β, hSr⟩
      rw [hval_eq u i (hltG hr) (by rw [hi, gridEntry_lt φ hr, hSr]),
        hval_eq u j₁ (hltG h1) (by rw [hj₁, gridEntry_lt φ h1, hget1]),
        hval_eq u j₂ (hltG h2) (by rw [hj₂, gridEntry_lt φ h2, hget2])]
      rcases ((hP u.1 u.2).2 r hr).1.1.2 with hbad | heq
      · simp [ht6] at hbad
      · exact heq
    neg_ok := fun u i j α hi hj ↦ by
      rcases (mem_subformulaExtList_iff φ α.neg).mp (hi ▸ List.getElem_mem i.2) with
        hmem | ⟨ψ, hdia, heq1 | heq2⟩ | htop | hbot
      · obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hmem
        obtain ⟨h1, hget1⟩ := neg_child_at φ hr hSr
        have ht2 : formulaToken bs r = 2 := (formulaToken_eq_two_iff φ hr).mpr ⟨α, hSr⟩
        rw [hval_eq u i (hltG hr) (by rw [hi, gridEntry_lt φ hr, hSr]),
          hval_eq u j (hltG h1) (by rw [hj, gridEntry_lt φ h1, hget1])]
        rcases ((hP u.1 u.2).2 r hr).1.2 with hbad | heq
        · simp [ht2] at hbad
        · exact heq
      · obtain rfl : α = ψ := ModalFormula.neg.inj heq1
        obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hdia
        obtain ⟨h1, hget1⟩ := dia_child_at φ hr hSr
        have ht4 : formulaToken bs r = 4 := (formulaToken_eq_four_iff φ hr).mpr ⟨α, hSr⟩
        have hrL : r < L := hr
        have hLi : gridEntry φ (L + r) = α.neg := gridEntry_dia_neg φ hr hSr
        rw [hval_eq u i (by omega) (hi.trans hLi.symm),
          hval_eq u j (hltG h1) (by rw [hj, gridEntry_lt φ h1, hget1])]
        rcases ((hP u.1 u.2).2 r hr).2 with hbad | ⟨heq, _⟩
        · simp [ht4] at hbad
        · exact heq
      · obtain rfl : α = ψ.dia := ModalFormula.neg.inj heq2
        obtain ⟨r, hr, hSr⟩ := List.getElem_of_mem hdia
        have ht4 : formulaToken bs r = 4 := (formulaToken_eq_four_iff φ hr).mpr ⟨ψ, hSr⟩
        have hrL : r < L := hr
        have h2Li : gridEntry φ (2 * L + r) = ψ.dia.neg := gridEntry_dia_dia_neg φ hr hSr
        rw [hval_eq u i (by omega) (hi.trans h2Li.symm),
          hval_eq u j (hltG hr) (by rw [hj, gridEntry_lt φ hr, hSr])]
        rcases ((hP u.1 u.2).2 r hr).2 with hbad | ⟨_, heq⟩
        · simp [ht4] at hbad
        · exact heq
      · cases htop
      · cases hbot
    cong_ok := fun i j Xi Bi Xj Bj hbpi hbpj hXeq ↦ by
      obtain ⟨r₁, hr₁, hm₁, hri₁⟩ := hbox_tok i Xi Bi hbpi
      obtain ⟨r₂, hr₂, hm₂, hrj₂⟩ := hbox_tok j Xj Bj hbpj
      simp only [verifyGridModalE, hL, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hE
      rcases hE r₁ hr₁ r₂ hr₂ with (hbad | hbad) | hout
      · exact False.elim (by simp [hm₁, hm₂] at hbad)
      · have hall : ((List.range m).all fun u ↦ modalInBit bs w r₁ u == modalInBit bs w r₂ u) =
            true := List.all_eq_true.mpr fun u hu ↦ by
          have hu' := List.mem_range.mp hu
          have hmem : (⟨u, hu'⟩ : Fin m) ∈ Xi ↔ (⟨u, hu'⟩ : Fin m) ∈ Xj := by rw [hXeq]
          simp only [beq_iff_eq]
          have := hmem; simp only [(hri₁ ⟨u, hu'⟩).1, (hrj₂ ⟨u, hu'⟩).1] at this
          cases h1 : modalInBit bs w r₁ u <;> cases h2 : modalInBit bs w r₂ u <;> simp_all
        rw [hall] at hbad; cases hbad
      · ext u; simpa [(hri₁ u).2, (hrj₂ u).2] using hout u.1 u.2
    mono_ok := fun hsM i j Xi Bi Xj Bj hbpi hbpj hXsub ↦ by
      simp only [hsM, ↓reduceIte] at hM
      obtain ⟨r₁, hr₁, hm₁, hri₁⟩ := hbox_tok i Xi Bi hbpi
      obtain ⟨r₂, hr₂, hm₂, hrj₂⟩ := hbox_tok j Xj Bj hbpj
      simp only [verifyGridModalM, hL, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at hM
      rcases hM r₁ hr₁ r₂ hr₂ with (hbad | hbad) | hout
      · exact False.elim (by simp [hm₁, hm₂] at hbad)
      · have hall : ((List.range m).all fun u ↦ !modalInBit bs w r₁ u || modalInBit bs w r₂ u) =
            true := List.all_eq_true.mpr fun u hu ↦ by
          have hu' := List.mem_range.mp hu
          simp only [Bool.or_eq_true, Bool.not_eq_true']
          by_cases h1 : modalInBit bs w r₁ u = true
          · exact Or.inr ((hrj₂ ⟨u, hu'⟩).1.mp (hXsub ((hri₁ ⟨u, hu'⟩).1.mpr h1)))
          · exact Or.inl (Bool.eq_false_iff.mpr h1)
        rw [hall] at hbad; cases hbad
      · intro u hu; rcases hout u.1 u.2 with hbad | hok
        · exact False.elim (by simp [(hri₁ u).2.mp hu] at hbad)
        · exact (hrj₂ u).2.mpr hok
    nec_ok := fun hsN i Xi Bi hbpi hXuniv ↦ by
      simp only [hsN, ↓reduceIte] at hN
      obtain ⟨r, hr, hm, hri⟩ := hbox_tok i Xi Bi hbpi
      simp only [verifyGridModalN, hL, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at hN
      rcases hN r hr with (hbad | hbad) | hout
      · exact False.elim (by simp [hm] at hbad)
      · have hall : ((List.range m).all fun u ↦ modalInBit bs w r u) = true :=
          List.all_eq_true.mpr fun u hu ↦
            (hri ⟨u, List.mem_range.mp hu⟩).1.mp (hXuniv ▸ Set.mem_univ _)
        rw [hall] at hbad; cases hbad
      · exact Set.eq_univ_iff_forall.mpr fun u ↦ (hri u).2.mpr (hout u.1 u.2)
    serial_ok := fun hsD i Xi Bi hbpi hXemp ↦ by
      simp only [hsD, ↓reduceIte] at hD
      obtain ⟨r, hr, hm, hri⟩ := hbox_tok i Xi Bi hbpi
      simp only [verifyGridModalD, hL, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at hD
      rcases hD r hr with (hbad | hbad) | hout
      · exact False.elim (by simp [hm] at hbad)
      · have hall : ((List.range m).all fun u ↦ !modalInBit bs w r u) = true :=
          List.all_eq_true.mpr fun u hu ↦ by
            have hu' := List.mem_range.mp hu
            simp only [Bool.not_eq_true']; by_contra hnot
            have hmem : (⟨u, hu'⟩ : Fin m) ∈ Xi := (hri ⟨u, hu'⟩).1.mpr (by simpa using hnot)
            rw [hXemp] at hmem; exact hmem
        rw [hall] at hbad; cases hbad
      · refine Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
        have := (hri u).2.mp hu; simp [hout u.1 u.2] at this
    trans_nonMono_ok := fun hs4 hsMf i j Xi Bi Xj Bj hbpi hbpj hBX ↦ by
      simp only [hs4, hsMf, Bool.not_false, and_self, ↓reduceIte] at h4n
      obtain ⟨r₁, hr₁, hm₁, hri₁⟩ := hbox_tok i Xi Bi hbpi
      obtain ⟨r₂, hr₂, hm₂, hrj₂⟩ := hbox_tok j Xj Bj hbpj
      simp only [verifyGridModal4NonM, hL, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at h4n
      rcases h4n r₁ hr₁ r₂ hr₂ with (hbad | hbad) | hout
      · exact False.elim (by simp [hm₁, hm₂] at hbad)
      · have hall : ((List.range m).all fun u ↦ modalOutBit bs w r₁ u == modalInBit bs w r₂ u) =
            true := List.all_eq_true.mpr fun u hu ↦ by
          have hu' := List.mem_range.mp hu
          have hmem : (⟨u, hu'⟩ : Fin m) ∈ Bi ↔ (⟨u, hu'⟩ : Fin m) ∈ Xj := by rw [hBX]
          simp only [beq_iff_eq]
          have := hmem; simp only [(hri₁ ⟨u, hu'⟩).2, (hrj₂ ⟨u, hu'⟩).1] at this
          cases h1 : modalOutBit bs w r₁ u <;> cases h2 : modalInBit bs w r₂ u <;> simp_all
        rw [hall] at hbad; cases hbad
      · intro u hu; rcases hout u.1 u.2 with hbad | hok
        · exact False.elim (by simp [(hri₁ u).2.mp hu] at hbad)
        · exact (hrj₂ u).2.mpr hok
    trans_mono_ok := fun hs4 hsM i j Xi Bi Xj Bj hbpi hbpj hBX ↦ by
      simp only [hs4, hsM, and_self, ↓reduceIte] at h4m
      obtain ⟨r₁, hr₁, hm₁, hri₁⟩ := hbox_tok i Xi Bi hbpi
      obtain ⟨r₂, hr₂, hm₂, hrj₂⟩ := hbox_tok j Xj Bj hbpj
      simp only [verifyGridModal4M, hL, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at h4m
      rcases h4m r₁ hr₁ r₂ hr₂ with (hbad | hbad) | hout
      · exact False.elim (by simp [hm₁, hm₂] at hbad)
      · have hall : ((List.range m).all fun u ↦ !modalOutBit bs w r₁ u || modalInBit bs w r₂ u) =
            true := List.all_eq_true.mpr fun u hu ↦ by
          have hu' := List.mem_range.mp hu
          simp only [Bool.or_eq_true, Bool.not_eq_true']
          by_cases h1 : modalOutBit bs w r₁ u = true
          · exact Or.inr ((hrj₂ ⟨u, hu'⟩).1.mp (hBX ((hri₁ ⟨u, hu'⟩).2.mpr h1)))
          · exact Or.inl (Bool.eq_false_iff.mpr h1)
        rw [hall] at hbad; cases hbad
      · intro u hu; rcases hout u.1 u.2 with hbad | hok
        · exact False.elim (by simp [(hri₁ u).2.mp hu] at hbad)
        · exact (hrj₂ u).2.mpr hok
  }

/-- Bit-string witness equivalence for all 16 non-normal modal logics:
`φ ∉ nonNormalLogic spec` holds iff there exists a binary witness `w` of length at most
`vardiWitnessPoly.eval (encodeModalFormula φ).length` accepted by `verifyGridWitnessBits`. -/
theorem not_mem_nonNormalLogic_iff_exists_gridWitnessBits (spec : LogicSpec)
    (φ : ModalFormula ℕ) :
    φ ∉ nonNormalLogic spec ↔
      ∃ w : List Bool, w.length ≤ vardiWitnessPoly.eval (encodeModalFormula φ).length ∧
        verifyGridWitnessBits spec (encodeModalFormula φ) w = true := by
  constructor
  · intro hnot
    obtain ⟨vw, hm_le⟩ := not_mem_implies_small_witness hnot
    exact witness_to_verify spec φ vw hm_le
  · rintro ⟨w, _, hw⟩
    exact verify_to_not_mem spec φ w hw

/-- The complement `(nonNormalLogic spec)ᶜ` of every one of the 16 non-normal modal logics
belongs to `InNP encodeModalFormula`. -/
theorem nonNormalLogic_compl_inNP (spec : LogicSpec) :
    InNP encodeModalFormula (nonNormalLogic spec)ᶜ :=
  inNP_iff.mpr ⟨vardiWitnessPoly, fun p ↦ verifyGridWitnessBits spec (encodeModalFormula p.1) p.2,
    computableInPolyTime_verifyGridWitnessBits spec,
    not_mem_nonNormalLogic_iff_exists_gridWitnessBits spec⟩

/-- Vardi's (1989) upper bound: every one of the 16 non-normal modal logics
`nonNormalLogic spec` belongs to `InCoNP encodeModalFormula`. -/
theorem nonNormalLogic_inCoNP (spec : LogicSpec) :
    InCoNP encodeModalFormula (nonNormalLogic spec) :=
  inCoNP_iff_compl_inNP.mpr (nonNormalLogic_compl_inNP spec)

/-- Satisfiability `modalSatSet (nonNormalLogic spec)` for every one of the 16 non-normal modal
logics belongs to `InNP encodeModalFormula`. -/
theorem modalSatSet_nonNormalLogic_inNP (spec : LogicSpec) :
    InNP encodeModalFormula (modalSatSet (nonNormalLogic spec)) := by
  have hred : PolyTimeManyOneReducible encodeModalFormula encodeModalFormula
      (modalSatSet (nonNormalLogic spec)) (nonNormalLogic spec)ᶜ :=
    polyTimeManyOneReducible_iff.mpr
      ⟨ModalFormula.neg, computableInPolyTime_neg, fun _ ↦ Iff.rfl⟩
  exact InNP.of_manyOneReducible hred (nonNormalLogic_compl_inNP spec)

end Papers.arxiv_2507_09136
