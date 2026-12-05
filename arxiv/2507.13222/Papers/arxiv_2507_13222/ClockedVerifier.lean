module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.ClockedHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clocked Arthur–Merlin Verifier, Complexity Bundle, Completeness, and Soundness

Defines the clocked Arthur–Merlin verifier (`clockedV_AM`) used in `ClockedReduction.lean`,
establishes its `ComputableInO` complexity bundle (`ClockedAMTimeBundle`), and proves its
completeness (`≥ 2 / 3`) and perfect soundness.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal Finset
open scoped ENNReal NNReal

attribute [local irreducible] ComputableInPolyTime

/-- Input encoding for the Arthur–Merlin verifier `((z, ρ), y)`. -/
abbrev clockedEAM : ((List Bool × List Bool) × List Bool) ↪ List Bool :=
  encPair (encPair encBits encBits) encBits

theorem length_clockedEAM (p : (List Bool × List Bool) × List Bool) :
    (clockedEAM p).length = 2 * (2 * p.1.1.length + 1 + p.1.2.length) + 1 + p.2.length := by
  simp only [clockedEAM, length_encPair, encBits_apply]

/-- Learning simulation step clock `CL * (b + 1)`. -/
@[expose] def clockedClockL (CL b : ℕ) : ℕ := CL * (b + 1)

theorem clockedClockL_eq (CL b : ℕ) : clockedClockL CL b = CL * (b + 1) := rfl

/-- Hypothesis-evaluation step clock `CE * ((b + 1) * Nat.size (b + 1) + 1)`. -/
@[expose] def clockedClockE (CE b : ℕ) : ℕ := CE * ((b + 1) * Nat.size (b + 1) + 1)

theorem clockedClockE_eq (CE b : ℕ) :
    clockedClockE CE b = CE * ((b + 1) * Nat.size (b + 1) + 1) := rfl

/-- Clocked universal evaluator unpacking `(h, clk)` from `frame h ++ (encNat clk).reverse`. -/
@[expose] def clockedEval (dE : Desc) (pIn : (ℕ × List Bool) × List Bool) : Bool :=
  let n := pIn.1.1
  let h := unframe pIn.1.2
  let clk := BitString.binaryValue (unframeTail pIn.1.2)
  let x := pIn.2
  let res := Universal.universal (dE, (encEvalIn ((n, h), x)).map eBit, clk)
  (unmapEBit res.1).headD false

/-- Arthur's coin length `m |z| * idxBits E ℓ |z| + coins |z|`. -/
@[expose] def clockedR (E : EfficientBinaryECC) (ℓ m coins : ℕ → ℕ) (z : List Bool) : ℕ :=
  m z.length * idxBits E ℓ z.length + coins z.length

theorem clockedR_eq (E : EfficientBinaryECC) (ℓ m coins : ℕ → ℕ) (z : List Bool) :
    clockedR E ℓ m coins z = m z.length * idxBits E ℓ z.length + coins z.length := rfl

/-- Merlin's proof length `Nat.size (m |z|) + m |z|`. -/
@[expose] def clockedQ (m : ℕ → ℕ) (z : List Bool) : ℕ :=
  Nat.size (m z.length) + m z.length

theorem clockedQ_eq (m : ℕ → ℕ) (z : List Bool) :
    clockedQ m z = Nat.size (m z.length) + m z.length := rfl

/-- Clocked Arthur–Merlin verifier decoding Merlin's sample count `s` and sample labels, simulating
the learner with clock `clockedClockL CL (B |z|)` and hypothesis queries with clock
`clockedClockE CE (B |z|)`, decoding the ECC codeword, and running `V`. -/
@[expose] def clockedV_AM (E : EfficientBinaryECC) (ℓ m B : ℕ → ℕ)
    (V : List Bool × List Bool → Bool) (dL dE : Desc) (CL CE : ℕ)
    (pIn : (List Bool × List Bool) × List Bool) : Bool :=
  let z := pIn.1.1
  let n := z.length
  let ρ := pIn.1.2
  let y := pIn.2
  let Mn := m n
  let wS := Nat.size Mn
  let s := BitString.binaryValue (y.take wS)
  let R := E.rateConst * ℓ n
  let kIdx := idxBits E ℓ n
  let S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
  let ρc := ρ.drop (Mn * kIdx)
  let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit, clockedClockL CL (B n))
  let hPack := frame (unmapEBit resL.1) ++ (encNat (clockedClockE CE (B n))).reverse
  let w := E.dec (queryCodeword (clockedEval dE) n R kIdx hPack z [])
  if ℓ n = 0 then V (z, [])
  else if s ≤ Mn then
    if resL.2 then
      if w.length = ℓ n then V (z, w) else false
    else false
  else false

/-- Complexity bundle for `clockedR`, `clockedQ`, and `clockedV_AM`, carrying all intermediate
time functions and their explicit unfolded algebraic equations. -/
structure ClockedAMTimeBundle (E : EfficientBinaryECC) (ℓ m B coins : ℕ → ℕ)
    (V : List Bool × List Bool → Bool) (dL dE : Desc) (CL CE : ℕ)
    (Tℓ : List Bool → ℕ) (Tv : List Bool × List Bool → ℕ)
    (Tc Tm TB : ℕ → ℕ) where
  /-- Polynomial time degree for `BitString.binaryValue`. -/
  dbv : ℕ
  /-- Polynomial output-length degree for `BitString.binaryValue`. -/
  ebv : ℕ
  /-- Polynomial degree for `queryCodeword` index-generation overhead. -/
  dq : ℕ
  /-- Polynomial degree for fast unary multiplication. -/
  dm : ℕ
  /-- Polynomial time degree for `E.dec`. -/
  ddec : ℕ
  /-- Polynomial output-length degree for `E.dec`. -/
  edec : ℕ
  /-- Leading output-length constant for `E.dec`. -/
  ce_dec : ℕ
  /-- Polynomial degree for learner clock computation `clockedClockL`. -/
  dcL : ℕ
  /-- Polynomial degree for evaluator clock computation `clockedClockE`. -/
  dcE : ℕ
  /-- Polynomial degree for reversed-bit decoding `bitsRevNat`. -/
  drev : ℕ
  /-- Output-length constant for universal simulation. -/
  cU_len : ℕ
  /-- Time bound for `clockedEval`. -/
  Tev : (ℕ × List Bool) × List Bool → ℕ
  /-- Time bound for Arthur randomness length `clockedR`. -/
  Tr_AM : List Bool → ℕ
  /-- Space bound for Arthur randomness length `clockedR`. -/
  Sr_AM : List Bool → ℕ
  /-- Time bound for Merlin proof length `clockedQ`. -/
  Tq_AM : List Bool → ℕ
  /-- Space bound for Merlin proof length `clockedQ`. -/
  Sq_AM : List Bool → ℕ
  /-- Time bound for computing binary certificate length `ℓ n`. -/
  T_ℓnat : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing unary sample bound `m n`. -/
  T_m : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing binary sample bound `m n`. -/
  T_mnat : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing sample-count header width. -/
  T_wS : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for extracting sample-count header bits from Merlin's proof. -/
  T_sBits : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for decoding binary sample count `s`. -/
  T_sNat : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for converting sample count `s` to unary. -/
  T_sUn : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing codeword length `R = E.rateConst * ℓ n`. -/
  T_Rnat : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing index bit-width `idxBits E ℓ n`. -/
  T_kIdx : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing `s * idxBits E ℓ n`. -/
  T_sk : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing `m n * idxBits E ℓ n`. -/
  T_mk : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for slicing Arthur's sample-index random tape `ρidx`. -/
  T_ρidx : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for slicing Arthur's learner-coin random tape `ρc`. -/
  T_ρc : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for dropping header bits from Merlin's proof. -/
  T_yDrop : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for taking `s` label bits from Merlin's proof. -/
  T_yLbl : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for assembling the labeled training sample `S`. -/
  T_S : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for computing binary runtime bound `B n`. -/
  T_B : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for universally simulating the clocked learner. -/
  T_resL : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for extracting the learned hypothesis bitstring `h`. -/
  T_h : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for framing `h` with the evaluator clock. -/
  T_hPack : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for querying the learned hypothesis across the codeword. -/
  T_ycw : (List Bool × List Bool) × List Bool → ℕ
  /-- Time bound for decoding the candidate witness `w = E.dec y_cw`. -/
  T_w : (List Bool × List Bool) × List Bool → ℕ
  /-- Overall time bound for the clocked Arthur–Merlin verifier `clockedV_AM`. -/
  T_full : (List Bool × List Bool) × List Bool → ℕ
  /-- Overall space bound for the clocked Arthur–Merlin verifier `clockedV_AM`. -/
  S_full : (List Bool × List Bool) × List Bool → ℕ
  hr_inO : ComputableInO (clockedR E ℓ m coins) encBits encUnary Tr_AM Sr_AM
  hq_inO : ComputableInO (clockedQ m) encBits encUnary Tq_AM Sq_AM
  hAM_full : ComputableInO (clockedV_AM E ℓ m B V dL dE CL CE) clockedEAM encBool T_full S_full
  hce_dec : ∀ y : List Bool, (E.dec y).length ≤ ce_dec * (y.length + 1) ^ edec + ce_dec
  hcU_len : ∀ inp : Desc × List ℕ × ℕ,
    (eOut (Universal.universal inp)).length ≤
      cU_len * ((eIn inp).length +
        (descLen inp.1 + listMax id inp.2.1 + 2) ^ 6 *
          ((inp.2.2 + 1) * (Nat.log 2 (inp.2.2 + 1) + 1)) + 1)
  hTev_le : ∀ pIn, Tev pIn ≤
    5 * (encEvalIn pIn).length + ((unframeTail pIn.1.2).length + 1) ^ dbv +
      (eIn (dE, (encEvalIn ((pIn.1.1, unframe pIn.1.2), pIn.2)).map eBit,
        BitString.binaryValue (unframeTail pIn.1.2))).length +
      (descLen dE + listMax id ((encEvalIn ((pIn.1.1, unframe pIn.1.2), pIn.2)).map eBit) + 2) ^ 6 *
        ((BitString.binaryValue (unframeTail pIn.1.2) + 1) *
          (Nat.log 2 (BitString.binaryValue (unframeTail pIn.1.2) + 1) + 1))
  hTr_AM : ∀ z, Tr_AM z =
    ((z.length + Tm z.length) + (Tℓ z + ℓ z.length + E.rateConst * ℓ z.length) +
      (m z.length + idxBits E ℓ z.length + m z.length * idxBits E ℓ z.length +
        ((encNat (m z.length)).length + (encNat (idxBits E ℓ z.length)).length + 2) ^ dm)) +
      (z.length + Tc z.length)
  hTq_AM : ∀ z, Tq_AM z = ((z.length + Tm z.length) + m z.length) + (z.length + Tm z.length)
  hT_ℓnat : ∀ pIn, T_ℓnat pIn = (clockedEAM pIn).length + Tℓ pIn.1.1 + ℓ pIn.1.1.length
  hT_m : ∀ pIn, T_m pIn = (clockedEAM pIn).length + Tm pIn.1.1.length
  hT_mnat : ∀ pIn, T_mnat pIn = T_m pIn + m pIn.1.1.length
  hT_wS : ∀ pIn, T_wS pIn = T_mnat pIn
  hT_sBits : ∀ pIn, T_sBits pIn =
    ((clockedEAM pIn).length + T_wS pIn) +
      (encPair encBits encUnary (pIn.2, Nat.size (m pIn.1.1.length))).length
  hT_sNat : ∀ pIn, T_sNat pIn =
    T_sBits pIn + ((pIn.2.take (Nat.size (m pIn.1.1.length))).length + 1) ^ dbv
  hT_sUn : ∀ pIn, T_sUn pIn =
    T_sNat pIn + BitString.binaryValue (pIn.2.take (Nat.size (m pIn.1.1.length)))
  hT_Rnat : ∀ pIn, T_Rnat pIn =
    ((clockedEAM pIn).length + Tℓ pIn.1.1 + ℓ pIn.1.1.length) + E.rateConst * ℓ pIn.1.1.length
  hT_kIdx : ∀ pIn, T_kIdx pIn = T_Rnat pIn
  hT_sk : ∀ pIn,
    let s := BitString.binaryValue (pIn.2.take (Nat.size (m pIn.1.1.length)))
    let kIdx := idxBits E ℓ pIn.1.1.length
    T_sk pIn = (T_sUn pIn + T_kIdx pIn) +
      (s + kIdx + s * kIdx + ((encNat s).length + (encNat kIdx).length + 2) ^ dm)
  hT_mk : ∀ pIn,
    let Mn := m pIn.1.1.length
    let kIdx := idxBits E ℓ pIn.1.1.length
    T_mk pIn = (T_m pIn + T_kIdx pIn) +
      (Mn + kIdx + Mn * kIdx + ((encNat Mn).length + (encNat kIdx).length + 2) ^ dm)
  hT_ρidx : ∀ pIn,
    let s := BitString.binaryValue (pIn.2.take (Nat.size (m pIn.1.1.length)))
    let kIdx := idxBits E ℓ pIn.1.1.length
    T_ρidx pIn = ((clockedEAM pIn).length + T_sk pIn) +
      (encPair encBits encUnary (pIn.1.2, s * kIdx)).length
  hT_ρc : ∀ pIn,
    let Mn := m pIn.1.1.length
    let kIdx := idxBits E ℓ pIn.1.1.length
    T_ρc pIn = ((clockedEAM pIn).length + T_mk pIn) +
      (encPair encBits encUnary (pIn.1.2, Mn * kIdx)).length
  hT_yDrop : ∀ pIn,
    let wS := Nat.size (m pIn.1.1.length)
    T_yDrop pIn = ((clockedEAM pIn).length + T_wS pIn) +
      (encPair encBits encUnary (pIn.2, wS)).length
  hT_yLbl : ∀ pIn,
    let wS := Nat.size (m pIn.1.1.length)
    let s := BitString.binaryValue (pIn.2.take wS)
    T_yLbl pIn = (T_yDrop pIn + T_sUn pIn) +
      (encPair encBits encUnary (pIn.2.drop wS, s)).length
  hT_S : ∀ pIn,
    let z := pIn.1.1
    let wS := Nat.size (m z.length)
    let s := BitString.binaryValue (pIn.2.take wS)
    let kIdx := idxBits E ℓ z.length
    let ρidx := pIn.1.2.take (s * kIdx)
    let yLbl := (pIn.2.drop wS).take s
    T_S pIn = (T_yLbl pIn + ((clockedEAM pIn).length + (T_kIdx pIn + T_ρidx pIn))) +
      ((encPair encBits (encPair encBits (encPair encUnary encBits))
        (yLbl, (z, (kIdx, ρidx)))).length +
        (encList encBits (chunkPrefix kIdx z ρidx)).length)
  hT_B : ∀ pIn, T_B pIn = (clockedEAM pIn).length + TB pIn.1.1.length
  hT_resL : ∀ pIn,
    let z := pIn.1.1
    let n := z.length
    let Mn := m n
    let wS := Nat.size Mn
    let s := BitString.binaryValue (pIn.2.take wS)
    let kIdx := idxBits E ℓ n
    let S := buildSample kIdx z (pIn.1.2.take (s * kIdx)) ((pIn.2.drop wS).take s)
    let ρc := pIn.1.2.drop (Mn * kIdx)
    let clkL := clockedClockL CL (B n)
    let xL := (encLearnIn ((n, S), ρc)).map eBit
    T_resL pIn =
      ((clockedEAM pIn).length +
        ((((clockedEAM pIn).length + T_S pIn) + T_ρc pIn) +
          (T_B pIn + ((encNat (B n)).length + 1) ^ dcL))) +
      ((eIn (dL, xL, clkL)).length +
        (descLen dL + listMax id xL + 2) ^ 6 * ((clkL + 1) * (Nat.log 2 (clkL + 1) + 1)))
  hT_h : ∀ pIn, T_h pIn = T_resL pIn
  hT_hPack : ∀ pIn,
    let n := pIn.1.1.length
    let clkE := clockedClockE CE (B n)
    T_hPack pIn = T_h pIn +
      ((T_B pIn + ((encNat (B n)).length + 1) ^ dcE) + ((encNat clkE).length + 1) ^ drev)
  hT_ycw : ∀ pIn,
    let z := pIn.1.1
    let n := z.length
    let Mn := m n
    let wS := Nat.size Mn
    let s := BitString.binaryValue (pIn.2.take wS)
    let R := E.rateConst * ℓ n
    let kIdx := idxBits E ℓ n
    let S := buildSample kIdx z (pIn.1.2.take (s * kIdx)) ((pIn.2.drop wS).take s)
    let ρc := pIn.1.2.drop (Mn * kIdx)
    let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit,
      clockedClockL CL (B n))
    let hPack := frame (unmapEBit resL.1) ++ (encNat (clockedClockE CE (B n))).reverse
    T_ycw pIn =
      (T_Rnat pIn + (((clockedEAM pIn).length + T_hPack pIn) +
        (T_kIdx pIn + ((clockedEAM pIn).length + (clockedEAM pIn).length)))) +
      (R + 1) *
        ((encPair encNat (encPair (encPair encUnary encBits)
          (encPair encUnary (encPair encBits encBits)))
          (R, ((n, hPack), (kIdx, (z, []))))).length + R +
          (kIdx + (encNat R).length + 2) ^ dq +
          ((Finset.range (R + 1)).sup fun i =>
            Tev ((n, hPack), z ++ BitString.binaryWord kIdx i ++ [])))
  hT_w : ∀ pIn,
    let z := pIn.1.1
    let n := z.length
    let Mn := m n
    let wS := Nat.size Mn
    let s := BitString.binaryValue (pIn.2.take wS)
    let R := E.rateConst * ℓ n
    let kIdx := idxBits E ℓ n
    let S := buildSample kIdx z (pIn.1.2.take (s * kIdx)) ((pIn.2.drop wS).take s)
    let ρc := pIn.1.2.drop (Mn * kIdx)
    let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit,
      clockedClockL CL (B n))
    let hPack := frame (unmapEBit resL.1) ++ (encNat (clockedClockE CE (B n))).reverse
    let y_cw := queryCodeword (clockedEval dE) n R kIdx hPack z []
    T_w pIn = T_ycw pIn + (y_cw.length + 1) ^ ddec
  hT_full_ℓ0 : ∀ z ρ y, ℓ z.length = 0 →
    T_full ((z, ρ), y) = T_ℓnat ((z, ρ), y) +
      (((clockedEAM ((z, ρ), y)).length + (clockedEAM ((z, ρ), y)).length) + Tv (z, []))
  hT_full_sGt : ∀ z ρ y, ℓ z.length ≠ 0 →
    ¬(BitString.binaryValue (y.take (Nat.size (m z.length))) ≤ m z.length) →
    let s := BitString.binaryValue (y.take (Nat.size (m z.length)))
    T_full ((z, ρ), y) = T_ℓnat ((z, ρ), y) +
      (((T_sNat ((z, ρ), y) + T_mnat ((z, ρ), y)) +
        (encPair encNat encNat (s, m z.length)).length) + (clockedEAM ((z, ρ), y)).length)
  hT_full_noHalt : ∀ z ρ y, ℓ z.length ≠ 0 →
    let n := z.length
    let Mn := m n
    let wS := Nat.size Mn
    let s := BitString.binaryValue (y.take wS)
    let kIdx := idxBits E ℓ n
    let S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
    let ρc := ρ.drop (Mn * kIdx)
    let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit,
      clockedClockL CL (B n))
    s ≤ Mn → resL.2 ≠ true →
    T_full ((z, ρ), y) = T_ℓnat ((z, ρ), y) +
      (((T_sNat ((z, ρ), y) + T_mnat ((z, ρ), y)) + (encPair encNat encNat (s, Mn)).length) +
        (T_resL ((z, ρ), y) + (clockedEAM ((z, ρ), y)).length))
  hT_full_wNe : ∀ z ρ y, ℓ z.length ≠ 0 →
    let n := z.length
    let Mn := m n
    let wS := Nat.size Mn
    let s := BitString.binaryValue (y.take wS)
    let R := E.rateConst * ℓ n
    let kIdx := idxBits E ℓ n
    let S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
    let ρc := ρ.drop (Mn * kIdx)
    let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit,
      clockedClockL CL (B n))
    let hPack := frame (unmapEBit resL.1) ++ (encNat (clockedClockE CE (B n))).reverse
    let wT := E.dec (queryCodeword (clockedEval dE) n R kIdx hPack z [])
    s ≤ Mn → resL.2 = true → wT.length ≠ ℓ n →
    T_full ((z, ρ), y) = T_ℓnat ((z, ρ), y) +
      (((T_sNat ((z, ρ), y) + T_mnat ((z, ρ), y)) + (encPair encNat encNat (s, Mn)).length) +
        (T_resL ((z, ρ), y) + (((T_w ((z, ρ), y) + T_ℓnat ((z, ρ), y)) +
          (encPair encNat encNat (wT.length, ℓ n)).length) + (clockedEAM ((z, ρ), y)).length)))
  hT_full_wEq : ∀ z ρ y, ℓ z.length ≠ 0 →
    let n := z.length
    let Mn := m n
    let wS := Nat.size Mn
    let s := BitString.binaryValue (y.take wS)
    let R := E.rateConst * ℓ n
    let kIdx := idxBits E ℓ n
    let S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
    let ρc := ρ.drop (Mn * kIdx)
    let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit,
      clockedClockL CL (B n))
    let hPack := frame (unmapEBit resL.1) ++ (encNat (clockedClockE CE (B n))).reverse
    let wT := E.dec (queryCodeword (clockedEval dE) n R kIdx hPack z [])
    s ≤ Mn → resL.2 = true → wT.length = ℓ n →
    T_full ((z, ρ), y) = T_ℓnat ((z, ρ), y) +
      (((T_sNat ((z, ρ), y) + T_mnat ((z, ρ), y)) + (encPair encNat encNat (s, Mn)).length) +
        (T_resL ((z, ρ), y) + (((T_w ((z, ρ), y) + T_ℓnat ((z, ρ), y)) +
          (encPair encNat encNat (wT.length, ℓ n)).length) +
          (((clockedEAM ((z, ρ), y)).length + T_w ((z, ρ), y)) + Tv (z, wT)))))

/-- Constructs the `ComputableInO` complexity bundle for `clockedR`, `clockedQ`, and
`clockedV_AM`. -/
theorem clockedAM_computableInO (E : EfficientBinaryECC) {ℓ m B coins : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} (dL dE : Desc) (CL CE : ℕ)
    {Tℓ Sℓ : List Bool → ℕ} {Tv Sv : List Bool × List Bool → ℕ}
    {Tc Sc Tm Sm TB SB : ℕ → ℕ}
    (hℓ_inO : ComputableInO (fun z : List Bool => ℓ z.length) encBits encUnary Tℓ Sℓ)
    (hV_inO : ComputableInO V (encPair encBits encBits) encBool Tv Sv)
    (hcoins_inO : ComputableInO coins encUnary encUnary Tc Sc)
    (hm_comp : ComputableInO m encUnary encUnary Tm Sm)
    (hB_comp : ComputableInO B encUnary encNat TB SB) :
    Nonempty (ClockedAMTimeBundle E ℓ m B coins V dL dE CL CE Tℓ Tv Tc Tm TB) := by
  have hℓ_inO' := computableInO_space_le_time hℓ_inO
  have hV_inO' := computableInO_space_le_time hV_inO
  have hcoins_inO' := computableInO_space_le_time hcoins_inO
  have hm_inO' := computableInO_space_le_time hm_comp
  have hB_inO' := computableInO_space_le_time hB_comp
  obtain ⟨dbv, ebv, hbv_deg⟩ := ComputableInPolyTime.bitsBinaryValue.exists_degree
  have hev_n := (ComputableInO.fst encUnary encBits).comp_linear
    (ComputableInO.fst (encPair encUnary encBits) encBits)
  have hev_pack := (ComputableInO.snd encUnary encBits).comp_linear
    (ComputableInO.fst (encPair encUnary encBits) encBits)
  have hev_x := ComputableInO.snd (encPair encUnary encBits) encBits
  have hev_h := ComputableInO.unframe' hev_pack
  have hev_tail := computableInO_unframeTail.comp_linear hev_pack
  have hev_clk := hbv_deg.inO.comp hev_tail
  have hev_inp := Universal.computableInO_map_eBit.comp_linear
    ((ComputableInO.of_eq (f := encEvalIn) (encIn := encEvalIn) (encMid := encBits)
      fun _ => rfl).comp_linear ((hev_n.prod hev_h).prod hev_x))
  have hev_dE := ComputableInO.const (encIn := encEvalIn) (encMid := eDesc) dE
  have hev_u := computableInO_universal_nlogn.comp (hev_dE.prod (hev_inp.prod hev_clk))
  have hev_bits := computableInO_unmapEBit.comp_linear
    ((ComputableInO.fst (encList encUnary) encBool).comp_linear hev_u)
  obtain ⟨Tev, Sev, hTev, hev_out⟩ := abstract_inO (clockedEval dE)
    (computableInO_headD_bits.comp_linear hev_bits)
    (fun pIn => by simp only [Function.comp_apply, clockedEval])
  obtain ⟨dq, hquery_inO⟩ := computableInO_queryCodeword hev_out
  obtain ⟨dm, hmul_fast⟩ := computableInO_unary_mul_fast
  obtain ⟨ddec, edec, hdec_deg⟩ := E.dec_poly.exists_degree
  obtain ⟨ce_dec, hce_dec⟩ := hdec_deg.2
  obtain ⟨dcL, ecL, hcL_deg⟩ := (computableInPolyTime_clockL CL).exists_degree
  obtain ⟨dcE, ecE, hcE_deg⟩ := (computableInPolyTime_clockE CE).exists_degree
  obtain ⟨drev, erev, hrev_deg⟩ := computableInPolyTime_bitsRevNat.exists_degree
  obtain ⟨cU_len, hcU_len⟩ := computableInO_universal_nlogn.length_le_time
  let fℓ : (List Bool × List Bool) × List Bool → ℕ := fun pIn => ℓ pIn.1.1.length
  let fm : (List Bool × List Bool) × List Bool → ℕ := fun pIn => m pIn.1.1.length
  let fwS : (List Bool × List Bool) × List Bool → ℕ := fun pIn => Nat.size (fm pIn)
  let fsBits : (List Bool × List Bool) × List Bool → List Bool := fun pIn => pIn.2.take (fwS pIn)
  let fs : (List Bool × List Bool) × List Bool → ℕ := fun pIn => BitString.binaryValue (fsBits pIn)
  let fR : (List Bool × List Bool) × List Bool → ℕ := fun pIn => E.rateConst * fℓ pIn
  let fkIdx : (List Bool × List Bool) × List Bool → ℕ := fun pIn => idxBits E ℓ pIn.1.1.length
  let fsk : (List Bool × List Bool) × List Bool → ℕ := fun pIn => fs pIn * fkIdx pIn
  let fmk : (List Bool × List Bool) × List Bool → ℕ := fun pIn => fm pIn * fkIdx pIn
  let fρidx : (List Bool × List Bool) × List Bool → List Bool := fun pIn => pIn.1.2.take (fsk pIn)
  let fρc : (List Bool × List Bool) × List Bool → List Bool := fun pIn => pIn.1.2.drop (fmk pIn)
  let fyDrop : (List Bool × List Bool) × List Bool → List Bool := fun pIn => pIn.2.drop (fwS pIn)
  let fyLbl : (List Bool × List Bool) × List Bool → List Bool :=
    fun pIn => (fyDrop pIn).take (fs pIn)
  let fS : (List Bool × List Bool) × List Bool → List (List Bool × Bool) :=
    fun pIn => buildSample (fkIdx pIn) pIn.1.1 (fρidx pIn) (fyLbl pIn)
  let fB : (List Bool × List Bool) × List Bool → ℕ := fun pIn => B pIn.1.1.length
  let fResL : (List Bool × List Bool) × List Bool → List ℕ × Bool := fun pIn =>
    Universal.universal (dL, (encLearnIn ((pIn.1.1.length, fS pIn), fρc pIn)).map eBit,
      clockedClockL CL (fB pIn))
  let fh : (List Bool × List Bool) × List Bool → List Bool := fun pIn => unmapEBit (fResL pIn).1
  let fhPack : (List Bool × List Bool) × List Bool → List Bool :=
    fun pIn => frame (fh pIn) ++ (encNat (clockedClockE CE (fB pIn))).reverse
  let fycw : (List Bool × List Bool) × List Bool → List Bool := fun pIn =>
    queryCodeword (clockedEval dE) pIn.1.1.length (fR pIn) (fkIdx pIn) (fhPack pIn) pIn.1.1 []
  let fw : (List Bool × List Bool) × List Bool → List Bool := fun pIn => E.dec (fycw pIn)
  have hz_len := ComputableInO.lengthUnary
  have hm_z := hm_inO'.comp hz_len
  have hm_nat_z := ComputableInO.unaryToNat.comp hm_z
  have hwS_z : ComputableInO (fun z : List Bool => Nat.size (m z.length)) encBits encUnary _ _ :=
    (ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hm_nat_z)).of_enc_eq fun z => by
      simp only [Function.comp_apply, encNat_apply, Nat.size_eq_bits_len]
  obtain ⟨Tq_AM, Sq_AM, hTq_AM, hq_inO⟩ := abstract_inO (clockedQ m)
    (hwS_z.append hm_z (encOut := encUnary) (g := clockedQ m) fun z => by
      simp only [clockedQ, Function.comp_apply, encUnary_apply, List.replicate_add])
    (fun _ => rfl)
  have hR_z := (computableInO_const_mul_unary E.rateConst).comp hℓ_inO'
  have hR_nat_z := ComputableInO.unaryToNat.comp hR_z
  have hkIdx_z : ComputableInO (fun z : List Bool => idxBits E ℓ z.length) encBits encUnary _ _ :=
    (ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hR_nat_z)).of_enc_eq fun z => by
      simp only [Function.comp_apply, idxBits_eq_length_encNat]
  have hmk_z := hmul_fast.comp (hm_z.prod hkIdx_z)
  have hcoins_z := hcoins_inO'.comp hz_len
  obtain ⟨Tr_AM, Sr_AM, hTr_AM, hr_inO⟩ := abstract_inO (clockedR E ℓ m coins)
    (hmk_z.append hcoins_z (encOut := encUnary) (g := clockedR E ℓ m coins) fun z => by
      simp only [clockedR, Function.comp_apply, encUnary_apply, List.replicate_add])
    (fun _ => rfl)
  have hAM_z : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.1)
      clockedEAM encBits (fun pIn => (clockedEAM pIn).length)
      (fun pIn => (clockedEAM pIn).length) :=
    (ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
  have hAM_ρ : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.2)
      clockedEAM encBits (fun pIn => (clockedEAM pIn).length)
      (fun pIn => (clockedEAM pIn).length) :=
    (ComputableInO.snd encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
  have hAM_y : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.2)
      clockedEAM encBits (fun pIn => (clockedEAM pIn).length)
      (fun pIn => (clockedEAM pIn).length) :=
    ComputableInO.snd (encPair encBits encBits) encBits
  have hAM_n : ComputableInO (fun pIn : (List Bool × List Bool) × List Bool => pIn.1.1.length)
      clockedEAM encUnary (fun pIn => (clockedEAM pIn).length)
      (fun pIn => (clockedEAM pIn).length) :=
    ComputableInO.lengthUnary.comp_linear hAM_z
  have hAM_ℓ := hℓ_inO'.comp hAM_z
  obtain ⟨T_ℓnat, S_ℓnat, hT_ℓnat, hAM_ℓnat⟩ := abstract_inO fℓ
    (ComputableInO.unaryToNat.comp hAM_ℓ) (fun _ => rfl)
  have hAM_isZero := (ComputableInDegree.natIsZero).inO_one.comp_linear hAM_ℓnat
  have hAM_Vnil := hV_inO'.comp
    (hAM_z.prod (ComputableInO.const (encIn := clockedEAM) (encMid := encBits) ([] : List Bool)))
  obtain ⟨T_m, S_m, hT_m, hAM_m⟩ := abstract_inO fm (hm_inO'.comp hAM_n) (fun _ => rfl)
  obtain ⟨T_mnat, S_mnat, hT_mnat, hAM_mnat⟩ := abstract_inO fm
    (ComputableInO.unaryToNat.comp hAM_m) (fun _ => rfl)
  obtain ⟨T_wS, S_wS, hT_wS, hAM_wS⟩ := abstract_inO fwS
    (ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hAM_mnat))
    (fun pIn => by simp only [Function.comp_apply, encNat_apply, Nat.size_eq_bits_len, fwS, fm])
  obtain ⟨T_sBits, S_sBits, hT_sBits, hAM_sBits⟩ := abstract_inO fsBits
    ((ComputableInDegree.bitsTake).inO_one.comp (hAM_y.prod hAM_wS)) (fun _ => rfl)
  obtain ⟨T_sNat, S_sNat, hT_sNat, hAM_sNat⟩ := abstract_inO fs
    (hbv_deg.inO.comp hAM_sBits) (fun _ => rfl)
  have hAM_sLe := (ComputableInDegree.natLe).inO_one.comp (hAM_sNat.prod hAM_mnat)
  obtain ⟨T_sUn, S_sUn, hT_sUn, hAM_sUn⟩ := abstract_inO fs
    (ComputableInO.natToUnary.comp hAM_sNat) (fun _ => rfl)
  have hAM_R := (computableInO_const_mul_unary E.rateConst).comp hAM_ℓ
  obtain ⟨T_Rnat, S_Rnat, hT_Rnat, hAM_Rnat⟩ := abstract_inO fR
    (ComputableInO.unaryToNat.comp hAM_R) (fun _ => rfl)
  obtain ⟨T_kIdx, S_kIdx, hT_kIdx, hAM_kIdx⟩ := abstract_inO fkIdx
    (ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
        fun _ => rfl).comp_linear hAM_Rnat))
    (fun pIn => by simp only [Function.comp_apply, fkIdx, fR, fℓ, idxBits_eq_length_encNat])
  obtain ⟨T_sk, S_sk, hT_sk, hAM_sk⟩ := abstract_inO fsk
    (hmul_fast.comp (hAM_sUn.prod hAM_kIdx)) (fun _ => rfl)
  obtain ⟨T_mk, S_mk, hT_mk, hAM_mk⟩ := abstract_inO fmk
    (hmul_fast.comp (hAM_m.prod hAM_kIdx)) (fun _ => rfl)
  obtain ⟨T_ρidx, S_ρidx, hT_ρidx, hAM_ρidx⟩ := abstract_inO fρidx
    ((ComputableInDegree.bitsTake).inO_one.comp (hAM_ρ.prod hAM_sk)) (fun _ => rfl)
  obtain ⟨T_ρc, S_ρc, hT_ρc, hAM_ρc⟩ := abstract_inO fρc
    ((ComputableInDegree.bitsDrop).inO_one.comp (hAM_ρ.prod hAM_mk)) (fun _ => rfl)
  obtain ⟨T_yDrop, S_yDrop, hT_yDrop, hAM_yDrop⟩ := abstract_inO fyDrop
    ((ComputableInDegree.bitsDrop).inO_one.comp (hAM_y.prod hAM_wS)) (fun _ => rfl)
  obtain ⟨T_yLbl, S_yLbl, hT_yLbl, hAM_yLbl⟩ := abstract_inO fyLbl
    ((ComputableInDegree.bitsTake).inO_one.comp (hAM_yDrop.prod hAM_sUn)) (fun _ => rfl)
  obtain ⟨T_S, S_S, hT_S, hAM_S⟩ := abstract_inO fS
    (computableInO_buildSample.comp (hAM_yLbl.prod (hAM_z.prod (hAM_kIdx.prod hAM_ρidx))))
    (fun _ => rfl)
  have hAM_learnSym := Universal.computableInO_map_eBit.comp_linear
    ((ComputableInO.of_eq (f := encLearnIn) (encIn := encLearnIn) (encMid := encBits)
      fun _ => rfl).comp_linear ((hAM_n.prod hAM_S).prod hAM_ρc))
  obtain ⟨T_B, S_B, hT_B, hAM_B⟩ := abstract_inO fB (hB_inO'.comp hAM_n) (fun _ => rfl)
  have hAM_clkL := hcL_deg.inO.comp hAM_B
  have hAM_dL := ComputableInO.const (encIn := clockedEAM) (encMid := eDesc) dL
  obtain ⟨T_resL, S_resL, hT_resL, hAM_resL⟩ := abstract_inO fResL
    (computableInO_universal_nlogn.comp (hAM_dL.prod (hAM_learnSym.prod hAM_clkL)))
    (fun _ => rfl)
  have hAM_halted := (ComputableInO.snd (encList encUnary) encBool).comp_linear hAM_resL
  obtain ⟨T_h, S_h, hT_h, hAM_h⟩ := abstract_inO fh
    (computableInO_unmapEBit.comp_linear
      ((ComputableInO.fst (encList encUnary) encBool).comp_linear hAM_resL))
    (fun _ => rfl)
  have hAM_clkE := hcE_deg.inO.comp hAM_B
  obtain ⟨T_hPack, S_hPack, hT_hPack, hAM_hPack⟩ := abstract_inO fhPack
    (ComputableInO.bitsAppend' (ComputableInO.frame' hAM_h) (hrev_deg.inO.comp hAM_clkE))
    (fun _ => rfl)
  obtain ⟨T_ycw, S_ycw, hT_ycw, hAM_ycw⟩ := abstract_inO fycw
    (hquery_inO.comp (hAM_Rnat.prod ((hAM_n.prod hAM_hPack).prod
      (hAM_kIdx.prod (hAM_z.prod
        (ComputableInO.const (encIn := clockedEAM) (encMid := encBits) ([] : List Bool)))))))
    (fun _ => rfl)
  obtain ⟨T_w, S_w, hT_w, hAM_w⟩ := abstract_inO fw (hdec_deg.inO.comp hAM_ycw) (fun _ => rfl)
  have hAM_wlen := ComputableInO.lengthNat.comp_linear hAM_w
  have hAM_lenEq := (ComputableInDegree.natEq).inO_one.comp (hAM_wlen.prod hAM_ℓnat)
  have hAM_Vw := hV_inO'.comp (hAM_z.prod hAM_w)
  have hAM_checkW := hAM_lenEq.ite hAM_Vw
    (ComputableInO.const (encIn := clockedEAM) (encMid := encBool) false)
  have hAM_checkHalt := hAM_halted.ite hAM_checkW
    (ComputableInO.const (encIn := clockedEAM) (encMid := encBool) false)
  have hAM_checkS := hAM_sLe.ite hAM_checkHalt
    (ComputableInO.const (encIn := clockedEAM) (encMid := encBool) false)
  obtain ⟨T_full, S_full, hT_full, hAM_full⟩ := abstract_inO (clockedV_AM E ℓ m B V dL dE CL CE)
    (hAM_isZero.ite hAM_Vnil hAM_checkS)
    (fun pIn => by
      simp only [Function.comp_apply, clockedV_AM, decide_eq_true_eq, fℓ, fm, fwS, fsBits, fs,
        fR, fkIdx, fsk, fmk, fρidx, fρc, fyDrop, fyLbl, fS, fB, fResL, fh, fhPack, fycw, fw])
  refine ⟨{
    dbv := dbv, ebv := ebv, dq := dq, dm := dm, ddec := ddec, edec := edec, ce_dec := ce_dec
    dcL := dcL, dcE := dcE, drev := drev, cU_len := cU_len
    Tev := Tev, Tr_AM := Tr_AM, Sr_AM := Sr_AM, Tq_AM := Tq_AM, Sq_AM := Sq_AM
    T_ℓnat := T_ℓnat, T_m := T_m, T_mnat := T_mnat, T_wS := T_wS, T_sBits := T_sBits
    T_sNat := T_sNat, T_sUn := T_sUn, T_Rnat := T_Rnat, T_kIdx := T_kIdx, T_sk := T_sk
    T_mk := T_mk, T_ρidx := T_ρidx, T_ρc := T_ρc, T_yDrop := T_yDrop, T_yLbl := T_yLbl
    T_S := T_S, T_B := T_B, T_resL := T_resL, T_h := T_h, T_hPack := T_hPack, T_ycw := T_ycw
    T_w := T_w, T_full := T_full, S_full := S_full
    hr_inO := hr_inO, hq_inO := hq_inO, hAM_full := hAM_full
    hce_dec := fun y =>
      (by simpa [encBits_apply] using hce_dec y :
        (E.dec y).length ≤ ce_dec * (y.length + 1) ^ edec).trans (Nat.le_add_right _ _)
    hcU_len := hcU_len
    hTev_le := fun pIn => by
      rw [hTev]; simp only [Function.comp_apply, encEvalIn_eq_pair, encBits_apply]; omega
    hTr_AM := fun z => by rw [hTr_AM]; rfl
    hTq_AM := fun z => by rw [hTq_AM]; rfl
    hT_ℓnat := fun pIn => by rw [hT_ℓnat]; rfl
    hT_m := fun pIn => by rw [hT_m]
    hT_mnat := fun pIn => by rw [hT_mnat]
    hT_wS := fun pIn => by rw [hT_wS]
    hT_sBits := fun pIn => by rw [hT_sBits]
    hT_sNat := fun pIn => by rw [hT_sNat]; rfl
    hT_sUn := fun pIn => by rw [hT_sUn]
    hT_Rnat := fun pIn => by rw [hT_Rnat]; rfl
    hT_kIdx := fun pIn => by rw [hT_kIdx]
    hT_sk := fun pIn => by rw [hT_sk]
    hT_mk := fun pIn => by rw [hT_mk]
    hT_ρidx := fun pIn => by rw [hT_ρidx]
    hT_ρc := fun pIn => by rw [hT_ρc]
    hT_yDrop := fun pIn => by rw [hT_yDrop]
    hT_yLbl := fun pIn => by rw [hT_yLbl]
    hT_S := fun pIn => by rw [hT_S]
    hT_B := fun pIn => by rw [hT_B]
    hT_resL := fun pIn => by rw [hT_resL]; rfl
    hT_h := fun pIn => by rw [hT_h]
    hT_hPack := fun pIn => by rw [hT_hPack]; rfl
    hT_ycw := fun pIn => by rw [hT_ycw]
    hT_w := fun pIn => by rw [hT_w]; rfl
    hT_full_ℓ0 := fun z ρ y hℓ0 => by
      rw [hT_full]; simp only [Function.comp_apply, fℓ, hℓ0, decide_true, ↓reduceIte]
    hT_full_sGt := fun z ρ y hℓ0 hs => by
      rw [hT_full]
      simp only [Function.comp_apply, fℓ, fs, fsBits, fwS, fm, hℓ0, hs,
        decide_false, Bool.false_eq_true, ↓reduceIte]
    hT_full_noHalt := fun z ρ y hℓ0 hs hHalt => by
      rw [hT_full]
      simp only [Function.comp_apply, fℓ, fs, fsBits, fwS, fm, fResL, fS, fρidx, fyLbl, fyDrop,
        fρc, fsk, fmk, fkIdx, fB, hℓ0, hs, hHalt, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte]
    hT_full_wNe := fun z ρ y hℓ0 hs hHalt hwNe => by
      rw [hT_full]
      simp only [Function.comp_apply, fℓ, fs, fsBits, fwS, fm, fResL, fS, fρidx, fyLbl, fyDrop,
        fρc, fsk, fmk, fkIdx, fB, fw, fycw, fR, fhPack, fh, hℓ0, hs, hHalt, hwNe,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    hT_full_wEq := fun z ρ y hℓ0 hs hHalt hwEq => by
      rw [hT_full]
      simp only [Function.comp_apply, fℓ, fs, fsBits, fwS, fm, fResL, fS, fρidx, fyLbl, fyDrop,
        fρc, fsk, fmk, fkIdx, fB, fw, fycw, fR, fhPack, fh, hℓ0, hs, hHalt, hwEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
  }⟩

/-- Completeness of `clockedV_AM`: for every `z ∈ L`, at least a `2 / 3` fraction of Arthur's
random strings admit a Merlin proof accepted by `clockedV_AM`. -/
theorem clockedAM_completeness (E : EfficientBinaryECC) {ℓ m T B : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)}
    {alg : CompPACLearner (certDim E ℓ)}
    {kL kE : ℕ} {StateL StateE : Type} [Fintype StateL] [Fintype StateE]
    {tmL : MultiTapeTM kL Bool StateL} {tmE : MultiTapeTM kE Bool StateE}
    {eSL : StateL ↪ ℕ} {eSE : StateE ↪ ℕ}
    {cL_tm cE_tm cA : ℕ} {Tl Sl : (ℕ × List (List Bool × Bool)) × List Bool → ℕ}
    {Te Se : (ℕ × List Bool) × List Bool → ℕ}
    (hV_iff : ∀ z : List Bool, z ∈ L ↔ ∃ w : List Bool, w.length = ℓ z.length ∧ V (z, w) = true)
    (hm_samp : ∀ n, alg.samples n ≤ m n)
    (hTB : ∀ n, T n ≤ B n)
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3))
    (htmL : ∀ x,
      tmL.ComputesInTimeAndSpace (encLearnIn x) (encBits (alg.learn x))
        (cL_tm * (Tl x + 1)) (cL_tm * (Sl x + 1)))
    (htmE : ∀ x,
      tmE.ComputesInTimeAndSpace (encEvalIn x) (encBool (alg.evalHyp x))
        (cE_tm * (Te x + 1)) (cE_tm * (Se x + 1)))
    (hTl_le : ∀ n S ρ, S.length = alg.samples n → (∀ e ∈ S, e.1.length = certDim E ℓ n) →
      ρ.length = alg.coins n → Tl ((n, S), ρ) ≤ cA * T n + cA)
    (hTe_le : ∀ n S ρ x, S.length = alg.samples n → (∀ e ∈ S, e.1.length = certDim E ℓ n) →
      ρ.length = alg.coins n → x.length = certDim E ℓ n →
      Te ((n, alg.learn ((n, S), ρ)), x) ≤ cA * ((T n + 1) * (Nat.log 2 (T n + 1) + 1)) + cA) :
    ∀ z ∈ L,
      2 * 2 ^ clockedR E ℓ m alg.coins z ≤
        3 * #{ρ : Fin (clockedR E ℓ m alg.coins z) → Bool |
          ∃ y : Fin (clockedQ m z) → Bool,
            clockedV_AM E ℓ m B V (desc eSL eBit tmL) (desc eSE eBit tmE)
              (cL_tm * (cA + 1) + 1) (cE_tm * (cA + 1) + 1)
              ((z, List.ofFn ρ), List.ofFn y) = true} := by
  classical
  intro z hzL
  set dL : Desc := desc eSL eBit tmL
  set dE : Desc := desc eSE eBit tmE
  set CL : ℕ := cL_tm * (cA + 1) + 1
  set CE : ℕ := cE_tm * (cA + 1) + 1
  set r := clockedR E ℓ m alg.coins
  set q := clockedQ m
  set V_AM := clockedV_AM E ℓ m B V dL dE CL CE
  set n := z.length
  rcases Nat.eq_zero_or_pos (ℓ n) with hℓ0 | hℓpos
  · obtain ⟨w, hw_len, hw_acc⟩ := (hV_iff z).mp hzL
    have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [n, hℓ0] using hw_len)
    subst hw_nil
    have hall : ∀ ρ : Fin (r z) → Bool,
        ∃ y : Fin (q z) → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true := fun _ =>
      ⟨fun _ => false, by simp [V_AM, clockedV_AM, n, hℓ0, hw_acc]⟩
    rw [Finset.filter_true_of_mem fun ρ _ => hall ρ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    omega
  · set R := E.rateConst * ℓ n
    set kIdx := idxBits E ℓ n
    set s := alg.samples n
    set Mn := m n
    set Bn := B n
    have hs_le : s ≤ Mn := hm_samp n
    have hkIdx_pos : 0 < kIdx := Nat.size_pos.mpr (Nat.mul_pos E.rateConst_pos hℓpos)
    have hex_w : ∃ w : List Bool, w.length = ℓ n ∧ V (z, w) = true := (hV_iff z).mp hzL
    obtain ⟨w, hw_first⟩ : ∃ w, lexFirstWitness V ℓ z = some w :=
      Option.isSome_iff_exists.mp (lexFirstWitness_isSome_iff.mpr hex_w)
    obtain ⟨hw_len, hw_acc, -⟩ := lexFirstWitness_eq_some_iff.mp hw_first
    set zFin : Fin n → Bool := BitString.ofList n z
    have hzFin : List.ofFn zFin = z := by
      rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length le_rfl,
        List.take_of_length_le le_rfl]
    set f := certConcept E V ℓ n zFin
    set D := (PMF.uniformOfFintype (Fin kIdx → Bool)).map
      fun idx => mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))
    have hfail := hLearn n D f ⟨zFin, rfl⟩
    rw [failProb_of_uniform_map alg n
      (fun idx : Fin kIdx → Bool =>
        mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn idx))) f (eccErrorConst E)]
      at hfail
    have hthird : ENNReal.ofReal (1 / 3) = (3 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hthird] at hfail
    set GoodSmall : (Fin (s * kIdx + alg.coins n) → Bool) → Prop := fun ρ' =>
      conceptError D f
        (alg.hyp n f
          (fun j => mkCertInput E ℓ n zFin
            (BitString.binaryValue (List.ofFn
              (BitString.block (fun i : Fin (s * kIdx) => ρ' ⟨i.val, by omega⟩) j))))
          (fun i => ρ' ⟨s * kIdx + i.val, by omega⟩)) ≤ ENNReal.ofReal (eccErrorConst E)
    have hgood_small : 2 * 2 ^ (s * kIdx + alg.coins n) ≤
        3 * #{ρ' : Fin (s * kIdx + alg.coins n) → Bool | GoodSmall ρ'} := by
      set badCard := #{ρ' : Fin (s * kIdx + alg.coins n) → Bool | ¬GoodSmall ρ'}
      have hbad_eq : badCard = #{ρ' : Fin (s * kIdx + alg.coins n) → Bool |
          ENNReal.ofReal (eccErrorConst E) < conceptError D f
            (alg.hyp n f
              (fun j => mkCertInput E ℓ n zFin
                (BitString.binaryValue (List.ofFn
                  (BitString.block (fun i : Fin (s * kIdx) => ρ' ⟨i.val, by omega⟩) j))))
              (fun i => ρ' ⟨s * kIdx + i.val, by omega⟩))} := by
        dsimp only [badCard]; congr 1; ext ρ'; simp [GoodSmall]
      have hbad_le : 3 * badCard ≤ 2 ^ (s * kIdx + alg.coins n) := by
        rw [hbad_eq]
        have hpow_ne0 : (2 : ℝ≥0∞) ^ (s * kIdx + alg.coins n) ≠ 0 := pow_ne_zero _ two_ne_zero
        have hpow_top : (2 : ℝ≥0∞) ^ (s * kIdx + alg.coins n) ≠ ⊤ :=
          ENNReal.pow_ne_top ENNReal.ofNat_ne_top
        have h1 := (ENNReal.mul_inv_le_iff hpow_ne0 hpow_top).mp hfail
        rw [mul_comm (3 : ℝ≥0∞)⁻¹, ← div_eq_mul_inv,
          ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h1
        exact Nat.cast_le.mp (show ((3 * _ : ℕ) : ℝ≥0∞) ≤ _ by simpa [mul_comm] using h1)
      have hcompl : #{ρ' : Fin (s * kIdx + alg.coins n) → Bool | GoodSmall ρ'} +
          badCard = 2 ^ (s * kIdx + alg.coins n) := by
        have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun ρ' : Fin (s * kIdx + alg.coins n) → Bool => GoodSmall ρ')
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
        exact h
      omega
    let proj : (Fin (Mn * kIdx + alg.coins n) → Bool) →
        (Fin (s * kIdx + alg.coins n) → Bool) := fun ρ i =>
      if h : i.val < s * kIdx then ρ ⟨i.val, by have := Nat.mul_le_mul_right kIdx hs_le; omega⟩
      else ρ ⟨Mn * kIdx + (i.val - s * kIdx), by omega⟩
    have hmarg := card_filter_marginal (c := alg.coins n) (k := kIdx) hs_le GoodSmall
    have hgood_sub : (Finset.univ.filter fun ρ : Fin (r z) → Bool => GoodSmall (proj ρ)) ⊆
        (Finset.univ.filter fun ρ : Fin (r z) → Bool =>
          ∃ y : Fin (q z) → Bool, V_AM ((z, List.ofFn ρ), List.ofFn y) = true) := by
      intro ρ hρ_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ_mem ⊢
      set ρ' := proj ρ
      set blocks : Fin s → Fin kIdx → Bool :=
        BitString.block (fun i : Fin (s * kIdx) => ρ' ⟨i.val, by omega⟩)
      set xs : Fin s → Fin (certDim E ℓ n) → Bool :=
        fun j => mkCertInput E ℓ n zFin (BitString.binaryValue (List.ofFn (blocks j)))
      set rCoins : Fin (alg.coins n) → Bool := fun i => ρ' ⟨s * kIdx + i.val, by omega⟩
      have hs_lt : s < 2 ^ Nat.size Mn := lt_of_le_of_lt hs_le (Nat.lt_size_self Mn)
      let yList : List Bool :=
        BitString.binaryWord (Nat.size Mn) s ++
          (List.ofFn fun j : Fin s => f (xs j)) ++ List.replicate (Mn - s) false
      have hyList_len : yList.length = q z := by
        have hq : q z = Nat.size Mn + Mn := rfl
        rw [hq]
        simp only [yList, List.length_append, BitString.length_binaryWord hs_lt,
          List.length_ofFn, List.length_replicate]
        omega
      refine ⟨BitString.ofList (q z) yList, ?_⟩
      have hy_ofFn : List.ofFn (BitString.ofList (q z) yList) = yList := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length hyList_len.ge,
          List.take_of_length_le hyList_len.le]
      have hy_take : yList.take (Nat.size Mn) = BitString.binaryWord (Nat.size Mn) s := by
        simp only [yList, List.append_assoc]
        rw [List.take_append_of_le_length (BitString.length_binaryWord hs_lt).ge,
          List.take_of_length_le (BitString.length_binaryWord hs_lt).le]
      have hy_s : BitString.binaryValue (yList.take (Nat.size Mn)) = s := by
        rw [hy_take, BitString.binaryValue_binaryWord]
      have hy_lbl : (yList.drop (Nat.size Mn)).take s = List.ofFn fun j : Fin s => f (xs j) := by
        simp only [yList, List.append_assoc]
        rw [List.drop_append_of_le_length (BitString.length_binaryWord hs_lt).ge,
          List.drop_of_length_le (BitString.length_binaryWord hs_lt).le, List.nil_append,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have hρ_take : (List.ofFn ρ).take (s * kIdx) =
          List.flatten (List.ofFn fun j : Fin s => List.ofFn (blocks j)) := by
        rw [← ofFn_eq_flatten_block]
        have hsk_le_r : s * kIdx ≤ r z := by
          change s * kIdx ≤ Mn * kIdx + alg.coins n
          have := Nat.mul_le_mul_right kIdx hs_le; omega
        apply List.ext_getElem
        · simp [hsk_le_r]
        · intro i hi1 hi2
          simp only [List.length_ofFn] at hi2
          simp only [List.getElem_take, List.getElem_ofFn, ρ', proj, hi2, ↓reduceDIte]
          rfl
      have hρ_drop : (List.ofFn ρ).drop (Mn * kIdx) = List.ofFn rCoins := by
        apply List.ext_getElem
        · simp [r, clockedR, Mn, kIdx, n]
        · intro i hi1 hi2
          simp only [List.length_ofFn] at hi2
          have hnot : ¬(s * kIdx + i < s * kIdx) := by omega
          simp only [List.getElem_drop, List.getElem_ofFn, rCoins, ρ', proj, hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      have hS_eq : buildSample kIdx z ((List.ofFn ρ).take (s * kIdx))
          ((yList.drop (Nat.size Mn)).take s) = alg.sampleList n f xs := by
        rw [hρ_take, hy_lbl, buildSample_flatten_ofFn hkIdx_pos, CompPACLearner.sampleList_eq_ofFn]
        apply List.ext_getElem (by simp [s])
        intro j hj1 hj2
        simp only [List.getElem_ofFn, Prod.mk.injEq, and_true]
        have hlt : BitString.binaryValue (List.ofFn (blocks ⟨j, by simpa using hj1⟩)) <
            2 ^ kIdx := by
          have := BitString.binaryValue_lt_two_pow (List.ofFn (blocks ⟨j, by simpa using hj1⟩))
          simpa using this
        rw [ofFn_mkCertInput E ℓ n zFin hlt, hzFin]
        congr 1
        have hbw := binaryWord_binaryValue_eq (List.ofFn (blocks ⟨j, by simpa using hj1⟩))
        simpa using hbw.symm
      have hTl_bd := hTl_le n (alg.sampleList n f xs) (List.ofFn rCoins)
        (alg.length_sampleList n f xs) (fun e he => alg.sampleList_mem_length n f xs he) (by simp)
      have htimeL_le : cL_tm * (Tl ((n, alg.sampleList n f xs), List.ofFn rCoins) + 1) ≤
          clockedClockL CL Bn := by
        have hTBn := hTB n
        have h1 : Tl ((n, alg.sampleList n f xs), List.ofFn rCoins) + 1 ≤
            (cA + 1) * (Bn + 1) := by nlinarith only [hTl_bd, hTBn]
        have h2 : cL_tm * ((cA + 1) * (Bn + 1)) = (cL_tm * (cA + 1)) * (Bn + 1) := by ring
        dsimp only [clockedClockL, CL]
        nlinarith only [h1, h2]
      obtain ⟨hhaltL, houtL⟩ :=
        (htmL ((n, alg.sampleList n f xs), List.ofFn rCoins)).runFrom_of_le htimeL_le
      have hresL_eq : Universal.universal (dL,
          (encLearnIn ((n, alg.sampleList n f xs), List.ofFn rCoins)).map eBit,
          clockedClockL CL Bn) =
          ((alg.learn ((n, alg.sampleList n f xs), List.ofFn rCoins)).map eBit, true) := by
        rw [Universal.universal_desc, houtL, hhaltL]
        simp only [encBits_apply, Option.isNone_none]
      set h := alg.learn ((n, alg.sampleList n f xs), List.ofFn rCoins)
      set hPack := frame h ++ (encNat (clockedClockE CE Bn)).reverse
      have hycw_eq : queryCodeword (clockedEval dE) n R kIdx hPack z [] =
          queryCodeword alg.evalHyp n R kIdx h z [] := by
        apply List.ext_getElem (by simp [length_queryCodeword])
        intro i hi1 hi2
        rw [length_queryCodeword] at hi1
        rw [getElem_queryCodeword _ _ _ _ _ _ _ hi1, getElem_queryCodeword _ _ _ _ _ _ _ hi1]
        have hi_lt : i < 2 ^ kIdx := lt_trans hi1 (lt_two_pow_idxBits E ℓ n)
        have hx_len : (z ++ BitString.binaryWord kIdx i ++ []).length = certDim E ℓ n := by
          rw [List.append_nil, List.length_append, BitString.length_binaryWord hi_lt,
            certDim_eq_add]
        have hTe_bd := hTe_le n (alg.sampleList n f xs) (List.ofFn rCoins) _
          (alg.length_sampleList n f xs) (fun e he => alg.sampleList_mem_length n f xs he)
          (by simp) hx_len
        have htimeE_le : cE_tm * (Te ((n, h), z ++ BitString.binaryWord kIdx i ++ []) + 1) ≤
            clockedClockE CE Bn := by
          have hlog_mono : Nat.log 2 (T n + 1) + 1 ≤ Nat.size (Bn + 1) := by
            rw [size_succ_eq_log_succ]
            exact Nat.add_le_add_right (Nat.log_mono_right (by have := hTB n; omega)) 1
          have hprod : (T n + 1) * (Nat.log 2 (T n + 1) + 1) ≤ (Bn + 1) * Nat.size (Bn + 1) :=
            Nat.mul_le_mul (by have := hTB n; omega) hlog_mono
          have h1 : Te ((n, h), z ++ BitString.binaryWord kIdx i ++ []) + 1 ≤
              (cA + 1) * ((Bn + 1) * Nat.size (Bn + 1) + 1) := by
            nlinarith only [hTe_bd, hprod]
          have h2 : cE_tm * ((cA + 1) * ((Bn + 1) * Nat.size (Bn + 1) + 1)) =
              (cE_tm * (cA + 1)) * ((Bn + 1) * Nat.size (Bn + 1) + 1) := by ring
          dsimp only [clockedClockE, CE]
          nlinarith only [h1, h2]
        obtain ⟨-, houtE⟩ := (htmE ((n, h), z ++ BitString.binaryWord kIdx i ++ [])).runFrom_of_le
          htimeE_le
        dsimp only [clockedEval]
        rw [unframe_frame_append, unframeTail_frame_append, encNat_apply,
          BitString.binaryValue_reverse_bits, Universal.universal_desc, houtE, encBool_apply]
        simp only [List.map_cons, List.map_nil, unmapEBit_singleton, eBit]
        cases alg.evalHyp ((n, h), z ++ BitString.binaryWord kIdx i ++ []) <;> rfl
      have hdec : E.dec (queryCodeword alg.evalHyp n R kIdx h z []) = w :=
        dec_queryCodeword_eq_of_conceptError_le hℓpos z rfl hw_len hw_first h hρ_mem
      dsimp only [V_AM, clockedV_AM]
      rw [show z.length = n from rfl, show m n = Mn from rfl, show B n = Bn from rfl,
        show E.rateConst * ℓ n = R from rfl, show idxBits E ℓ n = kIdx from rfl,
        hy_ofFn, hy_s, hρ_drop, hS_eq, hresL_eq, unmapEBit_map_eBit]
      simp only [Nat.ne_of_gt hℓpos, hs_le, ↓reduceIte]
      rw [show frame (alg.learn ((n, alg.sampleList n f xs), List.ofFn rCoins)) ++
          (encNat (clockedClockE CE Bn)).reverse = hPack from rfl, hycw_eq, hdec]
      simp only [hw_len, hw_acc, n, ↓reduceIte]
    have hcard_le := Finset.card_le_card hgood_sub
    have hmarg' : #{ρ : Fin (r z) → Bool | GoodSmall (proj ρ)} =
        2 ^ ((Mn - s) * kIdx) * #{ρ' : Fin (s * kIdx + alg.coins n) → Bool | GoodSmall ρ'} :=
      hmarg
    have hpow_split : 2 ^ r z = 2 ^ ((Mn - s) * kIdx) * 2 ^ (s * kIdx + alg.coins n) := by
      rw [← pow_add]; congr 1; dsimp only [r, clockedR, Mn, kIdx, n]
      have hsub : (Mn - s) * kIdx + s * kIdx = Mn * kIdx := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hs_le]
      linarith only [hsub]
    rw [hpow_split]
    have hmul := Nat.mul_le_mul_left (2 ^ ((Mn - s) * kIdx)) hgood_small
    have h1 : 2 ^ ((Mn - s) * kIdx) * (2 * 2 ^ (s * kIdx + alg.coins n)) =
        2 * (2 ^ ((Mn - s) * kIdx) * 2 ^ (s * kIdx + alg.coins n)) := by ring
    have h2 : 2 ^ ((Mn - s) * kIdx) *
        (3 * #{ρ' : Fin (s * kIdx + alg.coins n) → Bool | GoodSmall ρ'}) =
        3 * (2 ^ ((Mn - s) * kIdx) *
          #{ρ' : Fin (s * kIdx + alg.coins n) → Bool | GoodSmall ρ'}) := by ring
    linarith only [hcard_le, hmul, h1, h2, hmarg']

/-- Perfect soundness of `clockedV_AM`: for every `z ∉ L`, `clockedV_AM` rejects every coin string
`ρ` and Merlin proof `y`. -/
theorem clockedAM_soundness (E : EfficientBinaryECC) {ℓ m B coins : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (dL dE : Desc) (CL CE : ℕ)
    (hV_iff : ∀ z : List Bool, z ∈ L ↔ ∃ w : List Bool, w.length = ℓ z.length ∧ V (z, w) = true) :
    ∀ z ∉ L, ∀ (ρ : Fin (clockedR E ℓ m coins z) → Bool) (y : Fin (clockedQ m z) → Bool),
      clockedV_AM E ℓ m B V dL dE CL CE ((z, List.ofFn ρ), List.ofFn y) = false := by
  intro z hzNotL ρ y
  have hno : ∀ w : List Bool, w.length = ℓ z.length → V (z, w) = false := fun w hw => by
    cases hVw : V (z, w) with
    | false => rfl
    | true => exact absurd ((hV_iff z).mpr ⟨w, hw, hVw⟩) hzNotL
  dsimp only [clockedV_AM]; split_ifs with hℓ0 hsLe hHalt hwEq
  · exact hno [] (by simp [hℓ0])
  · exact hno _ hwEq
  all_goals rfl

end Papers.arxiv_2507_13222
