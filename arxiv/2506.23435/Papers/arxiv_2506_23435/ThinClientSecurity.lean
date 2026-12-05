module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayder Tirmazi, "All Proof of Work But No
   Proof of Play", arXiv:2506.23435, https://arxiv.org/abs/2506.23435. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.OneWay
public import Papers.arxiv_2506_23435.Construction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Thin Client Security Reduction (`arXiv:2506.23435`, Theorem 1)

This module proves the computational security reduction and the sharp repaired version of
Theorem 1 from Hayder Tirmazi, *All Proof of Work But No Proof of Play* (`arXiv:2506.23435`,
Section 2, `main.tex:188-198`), building on the authenticated speedrun construction in
`Papers.arxiv_2506_23435.Construction`.

## Main definitions

* `thinClientToMacForger`: uniform oracle-PPT reduction turning any thin-client adversary against
  `authenticatedConstruction` into a `Forger` against length-prepended CBC-MAC (`macSufCmaGameOn`).

## Main results

* `isOraclePPT_thinClientToMacForger`: `thinClientToMacForger` is uniformly oracle-PPT whenever
  the underlying adversary is oracle-PPT and `qBound` is unary polynomial-time.
* `succProbability_thinClientGame_le_macSufCmaGameOn`: exact finite-`λ` reduction bound showing
  that for `1 ≤ λ` and `t < 2 ^ λ`, the thin-client winning probability against
  `authenticatedConstruction` is bounded by the `SUFCMA` forgery probability of
  `thinClientToMacForger` against `lengthPrependedCbcMacFamily`.
* `authenticatedConstruction_isThinClientNegligiblySecure`: `authenticatedConstruction` is
  `(t, negl)`-secure under `ThinClientGame` for every `t : ℕ` when `family` is a PRF.
* `thinClientSecurity_of_oneWay`: **Repaired Theorem 1** (`main.tex:190-192`) — assuming a uniform
  one-way function exists (`∃ f₀, OneWay f₀`), every speedrun construction on a geometry with
  positive pixel depth and bit capacity `λ ≤ w(λ) * h(λ) * n_p(λ)` admits a perfectly complete
  modified construction `C'` that is `(t, negl)`-secure under `ThinClientGame` for every `t` and
  modifies at most `⌈λ / n_p(λ)⌉` pixels per screenshot.
-/

public section

namespace Papers.arxiv_2506_23435

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Reduction from `ThinClientGame` to Length-Prepended CBC-MAC `SUFCMA` -/

/-- Caller tuple passed to the stateful thin-client simulator inside `thinClientToMacForger`:
`(λ, sk₀, σ₀, shot₀)`. -/
private abbrev SimCaller : Type := ℕ × List Bool × List Bool × List Bool

/-- Encoding of `SimCaller`. -/
private abbrev encSimCaller : SimCaller ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

/-- Stateful open handler simulating `C'`'s thin-client oracle on top of an external MAC signing
oracle. Requests are truncated to `qBound lam` bits so state growth stays polynomially bounded on
arbitrary inputs while remaining distributionally identical on `adversary`'s bounded queries. -/
private def simHandler (geom : ScreenGeometry) (C : SpeedrunConstruction geom) (t : ℕ)
    (qBound : ℕ → ℕ) (caller : SimCaller) (request : Unit × List Bool) :
    StateT (ℕ × List Bool) (WordOracleComp Unit) (List Bool) :=
  fun (tau, state) =>
    if tau < t then do
      let lam := caller.1
      let sk₀ := caller.2.1
      let key := request.2.take (qBound lam)
      let nextState ← ProbOracleComp.sample
        (C.game.transition lam sk₀ (C.game.systemTime lam tau) tau state key)
      let base := (C.screenshot lam nextState).toBits
      let msg := authMsg geom lam (tau + 1) (base.drop lam)
      let tag ← List.take lam <$> ProbOracleComp.query ((), msg)
      let shot := overwritePrefixBits (tag.take (geom.totalBits lam)) base
      return (shot, (tau + 1, nextState))
    else
      return ([], (tau, state))

/-- Oracle-PPT MAC forger built from a thin-client adversary `adversary` at target game time `t`
and query-length cap `qBound`. -/
def thinClientToMacForger (geom : ScreenGeometry) (C : SpeedrunConstruction geom) (t : ℕ)
    (qBound : ℕ → ℕ) (adversary : ThinClientAdversary) : Forger :=
  fun lam _ => do
    let keys₀ ← ProbOracleComp.sample (C.keyGen lam)
    let σ₀ ← ProbOracleComp.sample (C.game.initState lam keys₀.2)
    let base₀ := (C.screenshot lam σ₀).toBits
    let msg₀ := authMsg geom lam 0 (base₀.drop lam)
    let tag₀ ← List.take lam <$> ProbOracleComp.query ((), msg₀)
    let shot₀ := overwritePrefixBits (tag₀.take (geom.totalBits lam)) base₀
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (simHandler geom C t qBound (lam, keys₀.2, σ₀, shot₀)))
      (adversary lam shot₀)).run (0, σ₀)
    let challenge := out.1
    return (authMsg geom lam t (challenge.drop lam), challenge.take lam)

private theorem runWith_congr_of_queriesSatisfy {Query State α : Type} {spec : Query → Type}
    {p : Query → Prop} {oracle₁ oracle₂ : (q : Query) → StateT State PMF (spec q)}
    (hagree : ∀ q s, p q → oracle₁ q s = oracle₂ q s)
    (program : ProbOracleComp spec α) (hprog : program.QueriesSatisfy p) (s : State) :
    ProbOracleComp.runWith oracle₁ program s = ProbOracleComp.runWith oracle₂ program s := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  induction program generalizing s with
  | pure a => rfl
  | liftBind q next ih =>
    obtain ⟨hq, hnext⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    have hstep (oracle : (q : Query) → StateT State PMF (spec q)) :
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
          (PFunctor.FreeM.liftBind q next)).run s =
        ((OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle q).run
          s).bind fun first => (OracleComp.interpret
            (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
            (next first.1)).run first.2 := rfl
    rw [hstep oracle₁, hstep oracle₂]
    cases q with
    | inl n =>
      apply PMF.bind_congr_on_support
      intro r _
      exact ih r.1 (hnext r.1) r.2
    | inr q =>
      change (oracle₁ q s).bind _ = (oracle₂ q s).bind _
      rw [hagree q s hq]
      apply PMF.bind_congr_on_support
      intro r _
      exact ih r.1 (hnext r.1) r.2

/-- Polynomial-time efficiency of `simHandler`. -/
private theorem isOraclePPTOn_simHandler (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (t : ℕ) {qBound : ℕ → ℕ} (hqBound : ComputableInPolyTime qBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall encSimCaller (encFinEnum Unit) (encPair encUnary encBits))
      (encPair encBits (encPair encUnary encBits))
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) =>
        simHandler geom C t qBound x.1 x.2.1 x.2.2) := by
  have htr := C.game.transition_ppt
  have hclk := C.game.systemTime_polyTime
  have hshot := C.screenshot_polyTime
  have htot := geom.computableInPolyTime_totalBits
  have hauth := computableInPolyTime_authMsg geom
  have htoBin := ComputableInPolyTime.unary_to_binary
  let encIn := encHandlerCall encSimCaller (encFinEnum Unit) (encPair encUnary encBits)
  have hx1 : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => x.1) encIn encSimCaller :=
    ComputableInPolyTime.fst _ _
  have hx2 : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => x.2)
      encIn (encPair (encPair (encFinEnum Unit) encBits) (encPair encUnary encBits)) :=
    ComputableInPolyTime.snd _ _
  have hlam : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => x.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hx1
  have hsk : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => x.1.2.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hx1)
  have hreq : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => x.2.1.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hx2)
  have htau : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => x.2.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hx2)
  have hst : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => x.2.2.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hx2)
  have hcond : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => decide (x.2.2.1 < t))
      encIn encBool :=
    ComputableInPolyTime.unary_lt' htau (ComputableInPolyTime.const t)
  have hstep₁ : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) =>
        ProbOracleComp.sample
          (C.game.transition x.1.1 x.1.2.1
            (C.game.systemTime x.1.1 x.2.2.1) x.2.2.1 x.2.2.2 (x.2.1.2.take (qBound x.1.1)))) := by
    have htauBin := htoBin.comp htau
    have hts := hclk.comp (hlam.prod htauBin)
    have hkey := ComputableInPolyTime.bitsTakeWithInput hreq (hqBound.comp hlam)
    have hprep : ComputableInPolyTime
        (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) =>
          (x.1.1, x.1.2.1, C.game.systemTime x.1.1 x.2.2.1, x.2.2.1, x.2.2.2,
            x.2.1.2.take (qBound x.1.1)))
        encIn encKeyedTransition :=
      hlam.prod (hsk.prod (hts.prod (htauBin.prod (hst.prod hkey))))
    exact (htr.preprocess hprep).isOraclePPTOn (Operation := Unit)
  have hstep₂ : IsOraclePPTOn (Operation := Unit) (encPair encIn encBits)
      (encPair encBits (encPair encUnary encBits))
      (fun q : (SimCaller × (Unit × List Bool) × (ℕ × List Bool)) × List Bool => do
        let base := (C.screenshot q.1.1.1 q.2).toBits
        let msg := authMsg geom q.1.1.1 (q.1.2.2.1 + 1) (base.drop q.1.1.1)
        let tag ← List.take q.1.1.1 <$> ProbOracleComp.query ((), msg)
        let shot := overwritePrefixBits (tag.take (geom.totalBits q.1.1.1)) base
        return (shot, (q.1.2.2.1 + 1, q.2))) := by
    let encQ := encPair encIn encBits
    have hfstQ := ComputableInPolyTime.fst encIn encBits
    have hsndQ := ComputableInPolyTime.snd encIn encBits
    have hlamQ := hlam.comp hfstQ
    have htauQ := htau.comp hfstQ
    have hbase := hshot.comp (hlamQ.prod hsndQ)
    have htau1 := ComputableInPolyTime.unary_add' htauQ (ComputableInPolyTime.const 1)
    have htau1Bin := htoBin.comp htau1
    have hdrop := ComputableInPolyTime.bitsDropWithInput hbase hlamQ
    have hmsg := hauth.comp (hlamQ.prod (htau1Bin.prod hdrop))
    have hquery : IsOraclePPTOn (Operation := Unit) encQ encBits
        (fun q : (SimCaller × (Unit × List Bool) × (ℕ × List Bool)) × List Bool =>
          List.take q.1.1.1 <$>
            ProbOracleComp.query ((),
              authMsg geom q.1.1.1 (q.1.2.2.1 + 1)
                ((C.screenshot q.1.1.1 q.2).toBits.drop q.1.1.1))) :=
      IsOraclePPTOn.query_take () hmsg hlamQ
    let encR := encPair encQ encBits
    have hfstR := ComputableInPolyTime.fst encQ encBits
    have hsndR := ComputableInPolyTime.snd encQ encBits
    have hlamR := hlamQ.comp hfstR
    have htau1R := htau1.comp hfstR
    have hsigR := hsndQ.comp hfstR
    have hbase' := hbase.comp hfstR
    have htag' := ComputableInPolyTime.bitsTakeWithInput hsndR (htot.comp hlamR)
    have hov := computableInPolyTime_overwritePrefixBits htag' hbase'
    have hpost : ComputableInPolyTime
        (fun r : ((SimCaller × (Unit × List Bool) × (ℕ × List Bool)) × List Bool) × List Bool =>
          (overwritePrefixBits (r.2.take (geom.totalBits r.1.1.1.1))
            (C.screenshot r.1.1.1.1 r.1.2).toBits,
            (r.1.1.2.2.1 + 1, r.1.2)))
        encR (encPair encBits (encPair encUnary encBits)) :=
      hov.prod (htau1R.prod hsigR)
    exact hquery.bind_with hpost.isOraclePPTOn
  have helse : ComputableInPolyTime
      (fun x : SimCaller × (Unit × List Bool) × (ℕ × List Bool) => ([], (x.2.2.1, x.2.2.2)))
      encIn (encPair encBits (encPair encUnary encBits)) :=
    (ComputableInPolyTime.const []).prod (htau.prod hst)
  unfold simHandler
  exact IsOraclePPTOn.ite hcond (hstep₁.bind_with hstep₂) helse.isOraclePPTOn

/-- Monotone iterated polynomial bound covering `k` transitions of `C.game`. -/
private def iterStateBound (c d N : ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => iterStateBound c d N k + c * (N + iterStateBound c d N k + 1) ^ d

private theorem iterStateBound_mono {c d N : ℕ} :
    ∀ {a b : ℕ}, a ≤ b → iterStateBound c d N a ≤ iterStateBound c d N b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private theorem iterStateBound_polyBounded (c d : ℕ) :
    ∀ k : ℕ, PolyBounded (fun N : ℕ => N) (fun N => iterStateBound c d N k)
  | 0 => PolyBounded.self
  | k + 1 => by
    have ih := iterStateBound_polyBounded c d k
    have hsum : PolyBounded (fun N : ℕ => N) (fun N => N + iterStateBound c d N k + 1) :=
      (PolyBounded.self.add ih).add (PolyBounded.const 1)
    exact ih.add ((PolyBounded.const c).mul (hsum.pow d))

/-- `thinClientToMacForger` is uniformly strict oracle-PPT whenever `adversary` is oracle-PPT and
`qBound` is unary polynomial-time. -/
theorem isOraclePPT_thinClientToMacForger (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (t : ℕ) {qBound : ℕ → ℕ} (hqBound : ComputableInPolyTime qBound encUnary encUnary)
    {adversary : ThinClientAdversary} (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT (encPair encBits encBits) (thinClientToMacForger geom C t qBound adversary) := by
  have hkg := C.keyGen_ppt
  have hinit := C.game.initState_ppt
  have hshot := C.screenshot_polyTime
  have htot := geom.computableInPolyTime_totalBits
  have hauth := computableInPolyTime_authMsg geom
  obtain ⟨cT, dT, hTlen⟩ := C.game.transition_ppt.length_le
  obtain ⟨cClk, dClk, hClkLen⟩ := C.game.systemTime_polyTime.polyBounded_length.exists_le
  obtain ⟨cQ, dQ, hQLen⟩ := hqBound.polyBounded.exists_le
  let E : ℕ := max dClk (max dQ 1)
  let cLin : ℕ := 2 * cClk * (2 * t + 4) ^ dClk + 2 * cQ + 4 * t + 20
  let dStep : ℕ := E * dT
  let cStep : ℕ := cT * cLin ^ dT
  have hstepBound : ∀ (caller : SimCaller) (tau : ℕ) (state key : List Bool),
      tau < t → key.length ≤ qBound caller.1 →
      ∀ nextState ∈ (ProbComp.eval
        (C.game.transition caller.1 caller.2.1
          (C.game.systemTime caller.1 tau) tau state key)).support,
      nextState.length ≤
        cStep * ((encSimCaller caller).length + state.length + 1) ^ dStep := by
    intro caller tau state key htau hkey nextState hnext
    let N := (encSimCaller caller).length
    have hlamLe : caller.1 ≤ N := by
      simp only [N, length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hskLe : caller.2.1.length ≤ N := by
      simp only [N, length_encPair, encBits_apply]
      omega
    have htauBitsLe : (encNat tau).length ≤ t + 1 := by
      have h1 : (encNat tau).length ≤ tau := length_encNat_le_self tau
      omega
    have hclkPairLe : (encPair encUnary encNat (caller.1, tau)).length + 1 ≤
        2 * N + 2 * t + 4 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    have htsLen : (encNat (C.game.systemTime caller.1 tau)).length ≤
        cClk * (2 * N + 2 * t + 4) ^ dClk :=
      (hClkLen (caller.1, tau)).trans
        (Nat.mul_le_mul_left cClk (Nat.pow_le_pow_left hclkPairLe dClk))
    have hqLen' : key.length ≤ cQ * (N + 1) ^ dQ := by
      have hq1 := hQLen caller.1
      have hq2 : (encUnary caller.1).length + 1 ≤ N + 1 := by
        simp only [encUnary_apply, List.length_replicate]; omega
      exact hkey.trans (hq1.trans (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left hq2 dQ)))
    let M := N + state.length + 1
    have hMpos : 1 ≤ M := by omega
    have hE1 : dClk ≤ E := le_max_left _ _
    have hE2 : dQ ≤ E := le_trans (le_max_left _ _) (le_max_right _ _)
    have hE3 : 1 ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
    have hpow_ts : (2 * N + 2 * t + 4) ^ dClk ≤ (2 * t + 4) ^ dClk * M ^ E := by
      have hbase : 2 * N + 2 * t + 4 ≤ (2 * t + 4) * M := by
        dsimp only [M]
        nlinarith
      calc (2 * N + 2 * t + 4) ^ dClk
          ≤ ((2 * t + 4) * M) ^ dClk := Nat.pow_le_pow_left hbase dClk
        _ = (2 * t + 4) ^ dClk * M ^ dClk := Nat.mul_pow _ _ _
        _ ≤ (2 * t + 4) ^ dClk * M ^ E :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMpos hE1)
    have hinputLen :
        (encKeyedTransition (caller.1, caller.2.1, C.game.systemTime caller.1 tau,
          tau, state, key)).length + 1 ≤ cLin * M ^ E := by
      have hlenEq := length_encKeyedTransition caller.1 caller.2.1
        (C.game.systemTime caller.1 tau) tau state key
      have hMleE : M ≤ M ^ E := Nat.le_self_pow (by omega) M
      have hpow_q : (N + 1) ^ dQ ≤ M ^ E :=
        (Nat.pow_le_pow_left (by omega : N + 1 ≤ M) dQ).trans (Nat.pow_le_pow_right hMpos hE2)
      have htsBound : 2 * (encNat (C.game.systemTime caller.1 tau)).length ≤
          2 * cClk * (2 * t + 4) ^ dClk * M ^ E := by
        calc 2 * (encNat (C.game.systemTime caller.1 tau)).length
            ≤ 2 * (cClk * (2 * N + 2 * t + 4) ^ dClk) := Nat.mul_le_mul_left 2 htsLen
          _ ≤ 2 * (cClk * ((2 * t + 4) ^ dClk * M ^ E)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left cClk hpow_ts)
          _ = 2 * cClk * (2 * t + 4) ^ dClk * M ^ E := by ring
      have hqBound2 : key.length ≤ 2 * cQ * M ^ E := by
        calc key.length ≤ cQ * (N + 1) ^ dQ := hqLen'
          _ ≤ cQ * M ^ E := Nat.mul_le_mul_left cQ hpow_q
          _ ≤ 2 * cQ * M ^ E := Nat.mul_le_mul_right _ (by omega)
      have hlin : 2 * caller.1 + 2 * caller.2.1.length + 2 * (encNat tau).length +
          2 * state.length + 6 ≤ (4 * t + 20) * M ^ E := by
        have h1 : 2 * caller.1 + 2 * caller.2.1.length + 2 * state.length ≤ 4 * M := by omega
        have h2 : 2 * (encNat tau).length + 6 ≤ 2 * t + 8 := by omega
        have h3 : 4 * M + (2 * t + 8) ≤ (4 * t + 20) * M := by nlinarith
        exact (by omega : 2 * caller.1 + 2 * caller.2.1.length + 2 * (encNat tau).length +
          2 * state.length + 6 ≤ 4 * M + (2 * t + 8)).trans
          (h3.trans (Nat.mul_le_mul_left _ hMleE))
      rw [hlenEq]
      dsimp only [cLin]
      nlinarith
    have hT := hTlen (caller.1, caller.2.1, C.game.systemTime caller.1 tau, tau, state, key)
      nextState hnext
    simp only [encBits_apply] at hT
    calc nextState.length
        ≤ cT * ((encKeyedTransition (caller.1, caller.2.1, C.game.systemTime caller.1 tau,
            tau, state, key)).length + 1) ^ dT := hT
      _ ≤ cT * (cLin * M ^ E) ^ dT := Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hinputLen dT)
      _ = cStep * M ^ dStep := by
        dsimp only [cStep, dStep]
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  -- Now prove the inner interpreted run is `IsOraclePPTOn encSimCaller`
  let inv : SimCaller → ℕ × List Bool → Prop := fun caller st =>
    st.1 ≤ t ∧ st.2.length ≤ iterStateBound cStep dStep (encSimCaller caller).length st.1
  let res : SimCaller → List Bool → ℕ := fun caller _ =>
    2 * geom.totalBits caller.1 + (2 * (t + 1) + 1 +
      iterStateBound cStep dStep (encSimCaller caller).length t)
  have hresPoly : PolyBounded (fun pair : SimCaller × List Bool =>
      (encPair encSimCaller encBits pair).length) (fun pair => res pair.1 pair.2) := by
    have hprojSize : PolyBounded
        (fun pair : SimCaller × List Bool => (encPair encSimCaller encBits pair).length)
        (fun pair => (encSimCaller pair.1).length) :=
      PolyBounded.self.mono fun pair => by
        simp only [length_encPair]; omega
    have hlamSize : PolyBounded
        (fun pair : SimCaller × List Bool => (encPair encSimCaller encBits pair).length)
        (fun pair => (encUnary pair.1.1).length) :=
      hprojSize.mono fun pair => by
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have htotPoly : PolyBounded
        (fun pair : SimCaller × List Bool => (encPair encSimCaller encBits pair).length)
        (fun pair => geom.totalBits pair.1.1) :=
      htot.polyBounded.comp hlamSize
    have hiterPoly : PolyBounded
        (fun pair : SimCaller × List Bool => (encPair encSimCaller encBits pair).length)
        (fun pair => iterStateBound cStep dStep (encSimCaller pair.1).length t) :=
      (iterStateBound_polyBounded cStep dStep t).comp hprojSize
    exact ((PolyBounded.const 2).mul htotPoly).add
      ((PolyBounded.const (2 * (t + 1) + 1)).add hiterPoly)
  have hlamC : ComputableInPolyTime (fun c : SimCaller => c.1) encSimCaller encUnary :=
    ComputableInPolyTime.fst _ _
  have hr2C : ComputableInPolyTime (fun c : SimCaller => c.2.2)
      encSimCaller (encPair encBits encBits) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hsigC : ComputableInPolyTime (fun c : SimCaller => c.2.2.1) encSimCaller encBits :=
    (ComputableInPolyTime.fst _ _).comp hr2C
  have hshotC : ComputableInPolyTime (fun c : SimCaller => c.2.2.2) encSimCaller encBits :=
    (ComputableInPolyTime.snd _ _).comp hr2C
  have hinner : IsOraclePPTOn (Operation := Unit) encSimCaller
      (encPair encBits (encPair encUnary encBits))
      (fun caller : SimCaller =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (simHandler geom C t qBound caller))
          (adversary caller.1 caller.2.2.2)).run (0, caller.2.2.1)) := by
    refine hadversary.run_interpret_preprocess_open_of_polyBounded
      (input := encSimCaller) (operationEncoding := encFinEnum Unit)
      (stateEncoding := encPair encUnary encBits)
      (prepare := fun c : SimCaller => (c.1, c.2.2.2))
      (initial := fun c : SimCaller => (0, c.2.2.1))
      (resources := res) (hlamC.prod hshotC)
      (isOraclePPTOn_simHandler geom C t hqBound)
      ((ComputableInPolyTime.const 0).prod hsigC) inv ?_ hresPoly ?_
    · intro caller
      refine ⟨Nat.zero_le t, ?_⟩
      simp only [iterStateBound, length_encPair, encBits_apply]
      omega
    · intro caller request ⟨tau, state⟩ ⟨htauLe, hstateLe⟩ result hres
      dsimp only at htauLe hstateLe
      dsimp only [simHandler] at hres
      split_ifs at hres with hlt
      · obtain ⟨nextState, hnextSupp, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
        have hnextProb : nextState ∈ (ProbComp.eval
            (C.game.transition caller.1 caller.2.1
              (C.game.systemTime caller.1 tau) tau state
              (request.2.take (qBound caller.1)))).support := by
          change nextState ∈ OracleComp.support _ at hnextSupp
          rwa [ProbOracleComp.support_sample] at hnextSupp
        obtain ⟨tag, _, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
        have hnextLen : nextState.length ≤
            cStep * ((encSimCaller caller).length + state.length + 1) ^ dStep :=
          hstepBound caller tau state (request.2.take (qBound caller.1)) hlt
            (List.length_take_le _ _) nextState hnextProb
        have hnextIter : nextState.length ≤
            iterStateBound cStep dStep (encSimCaller caller).length (tau + 1) := by
          have h1 : (encSimCaller caller).length + state.length + 1 ≤
              (encSimCaller caller).length +
                iterStateBound cStep dStep (encSimCaller caller).length tau + 1 := by omega
          have h2 := hnextLen.trans
            (Nat.mul_le_mul_left cStep (Nat.pow_le_pow_left h1 dStep))
          exact h2.trans (Nat.le_add_left _ _)
        have hnextT : nextState.length ≤
            iterStateBound cStep dStep (encSimCaller caller).length t :=
          hnextIter.trans (iterStateBound_mono hlt)
        refine ⟨⟨hlt, hnextIter⟩, ?_, ?_⟩
        · have htakeLe : (tag.take (geom.totalBits caller.1)).length ≤
              (C.screenshot caller.1 nextState).toBits.length := by
            rw [Screenshot.length_toBits_geom]
            exact List.length_take_le _ _
          rw [length_overwritePrefixBits htakeLe, Screenshot.length_toBits_geom]
          dsimp only [res]
          omega
        · have hpairLen : (encPair encUnary encBits (tau + 1, nextState)).length =
              2 * (tau + 1) + 1 + nextState.length := by
            simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
          rw [hpairLen]
          dsimp only [res]
          omega
      · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact ⟨⟨htauLe, hstateLe⟩, Nat.zero_le _, Nat.le_add_right _ _⟩
  -- Chain the outer setup + initial MAC query + inner simulation + forgery extraction
  have houter : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits)
      (encPair encBits encBits)
      (fun input : ℕ × List Bool =>
        thinClientToMacForger geom C t qBound adversary input.1 input.2) := by
    let enc0 := encPair encUnary encBits
    let enc1 := encPair enc0 (encPair encBits encBits)
    let enc2 := encPair enc1 encBits
    let enc3 := encPair enc2 encBits
    let enc4 := encPair enc3 (encPair encBits (encPair encUnary encBits))
    have hlam0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) enc0 encUnary :=
      ComputableInPolyTime.fst _ _
    have hs1 : IsOraclePPTOn (Operation := Unit) enc0 (encPair encBits encBits)
        (fun p : ℕ × List Bool => ProbOracleComp.sample (C.keyGen p.1)) :=
      (hkg.preprocess hlam0).isOraclePPTOn (Operation := Unit)
    have hlam1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => p.1.1) enc1 encUnary :=
      hlam0.comp (ComputableInPolyTime.fst _ _)
    have hsk1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) => p.2.2) enc1 encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hs2 : IsOraclePPTOn (Operation := Unit) enc1 encBits
        (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
          ProbOracleComp.sample (C.game.initState p.1.1 p.2.2)) :=
      (hinit.preprocess (hlam1.prod hsk1)).isOraclePPTOn (Operation := Unit)
    have hlam2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.1.1)
        enc2 encUnary :=
      hlam1.comp (ComputableInPolyTime.fst _ _)
    have hsk2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.2.2)
        enc2 encBits :=
      hsk1.comp (ComputableInPolyTime.fst _ _)
    have hsig2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.2)
        enc2 encBits :=
      ComputableInPolyTime.snd _ _
    have hbase2 := hshot.comp (hlam2.prod hsig2)
    have hdrop2 := ComputableInPolyTime.bitsDropWithInput hbase2 hlam2
    have hmsg0 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool =>
          authMsg geom p.1.1.1 0 ((C.screenshot p.1.1.1 p.2).toBits.drop p.1.1.1))
        enc2 encBits :=
      hauth.comp (hlam2.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod hdrop2))
    have hs3 : IsOraclePPTOn (Operation := Unit) enc2 encBits
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool =>
          List.take p.1.1.1 <$> ProbOracleComp.query ((),
            authMsg geom p.1.1.1 0 ((C.screenshot p.1.1.1 p.2).toBits.drop p.1.1.1))) :=
      IsOraclePPTOn.query_take () hmsg0 hlam2
    have hf3 := ComputableInPolyTime.fst enc2 encBits
    have htag3 := ComputableInPolyTime.snd enc2 encBits
    have hlam3 := hlam2.comp hf3
    have hsk3 := hsk2.comp hf3
    have hsig3 := hsig2.comp hf3
    have hbase3 := hbase2.comp hf3
    have htagTake3 := ComputableInPolyTime.bitsTakeWithInput htag3 (htot.comp hlam3)
    have hov3 := computableInPolyTime_overwritePrefixBits htagTake3 hbase3
    have hcallerPrep : ComputableInPolyTime
        (fun p : (((ℕ × List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
          ((p.1.1.1.1, p.1.1.2.2, p.1.2,
            overwritePrefixBits (p.2.take (geom.totalBits p.1.1.1.1))
              (C.screenshot p.1.1.1.1 p.1.2).toBits) : SimCaller))
        enc3 encSimCaller :=
      hlam3.prod (hsk3.prod (hsig3.prod hov3))
    have hs4 : IsOraclePPTOn (Operation := Unit) enc3
        (encPair encBits (encPair encUnary encBits))
        (fun p : (((ℕ × List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (simHandler geom C t qBound
                (p.1.1.1.1, p.1.1.2.2, p.1.2,
                  overwritePrefixBits (p.2.take (geom.totalBits p.1.1.1.1))
                    (C.screenshot p.1.1.1.1 p.1.2).toBits)))
            (adversary p.1.1.1.1
              (overwritePrefixBits (p.2.take (geom.totalBits p.1.1.1.1))
                (C.screenshot p.1.1.1.1 p.1.2).toBits))).run (0, p.1.2)) :=
      hinner.preprocess hcallerPrep
    have hf4 := ComputableInPolyTime.fst enc3 (encPair encBits (encPair encUnary encBits))
    have hchal4 := (ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp
      (ComputableInPolyTime.snd enc3 (encPair encBits (encPair encUnary encBits)))
    have hlam4 := hlam3.comp hf4
    have hdrop4 := ComputableInPolyTime.bitsDropWithInput hchal4 hlam4
    have htake4 := ComputableInPolyTime.bitsTakeWithInput hchal4 hlam4
    have hmsgOut := hauth.comp
      (hlam4.prod ((ComputableInPolyTime.const (encOut := encNat) t).prod hdrop4))
    have hpost : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × (List Bool × List Bool)) × List Bool) × List Bool) ×
            (List Bool × (ℕ × List Bool)) =>
          (authMsg geom q.1.1.1.1.1 t (q.2.1.drop q.1.1.1.1.1), q.2.1.take q.1.1.1.1.1))
        enc4 (encPair encBits encBits) :=
      hmsgOut.prod htake4
    exact hs1.bind_with (hs2.bind_with (hs3.bind_with (hs4.bind_with hpost.isOraclePPTOn)))
  exact houter.isOraclePPT

/-! ### Exact Simulation and Security Reduction -/

/-- Joint transition oracle on `((tau, σ), issued)` used to couple `thinClientGame C'` and
`macSufCmaGameOn _ (lengthPrependedCbcMacFamily family) (thinClientToMacForger ...)`. -/
private noncomputable def coupledOracle (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool) (t lam : ℕ) (sk₀ macKey : List Bool)
    (qBound : ℕ → ℕ) (request : Unit × List Bool) :
    StateT ((ℕ × List Bool) × List (List Bool × List Bool)) PMF (List Bool) :=
  fun ((tau, state), issued) =>
    if tau < t then
      (ProbComp.eval (C.game.transition lam sk₀ (C.game.systemTime lam tau) tau state
          (request.2.take (qBound lam)))).map fun nextState =>
        let base := (C.screenshot lam nextState).toBits
        let msg := authMsg geom lam (tau + 1) (base.drop lam)
        let tag := lengthPrependedCbcMacFamily family macKey msg
        let shot := overwritePrefixBits (tag.take (geom.totalBits lam)) base
        (shot, ((tau + 1, nextState), (msg, tag) :: issued))
    else
      PMF.pure ([], ((tau, state), issued))

/-- Untruncated coupled oracle (identical to `coupledOracle` on bounded queries). -/
private noncomputable def exactCoupledOracle (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool) (t lam : ℕ) (sk₀ macKey : List Bool)
    (request : Unit × List Bool) :
    StateT ((ℕ × List Bool) × List (List Bool × List Bool)) PMF (List Bool) :=
  fun ((tau, state), issued) =>
    if tau < t then
      (ProbComp.eval (C.game.transition lam sk₀ (C.game.systemTime lam tau) tau state
          request.2)).map fun nextState =>
        let base := (C.screenshot lam nextState).toBits
        let msg := authMsg geom lam (tau + 1) (base.drop lam)
        let tag := lengthPrependedCbcMacFamily family macKey msg
        let shot := overwritePrefixBits (tag.take (geom.totalBits lam)) base
        (shot, ((tau + 1, nextState), (msg, tag) :: issued))
    else
      PMF.pure ([], ((tau, state), issued))

/-- State invariant linking the logical counter `tau`, current state `σ`, and MAC query log
`issued` during the coupled execution. -/
private def CoupledInv (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool) (t lam : ℕ) (macKey : List Bool)
    (st : (ℕ × List Bool) × List (List Bool × List Bool)) : Prop :=
  st.1.1 ≤ t ∧
    ∀ m tg, (m, tg) ∈ st.2 →
      ∃ tau' payload', tau' ≤ st.1.1 ∧ payload'.length = geom.totalBits lam - lam ∧
        m = authMsg geom lam tau' payload' ∧
        (tau' = st.1.1 →
          payload' = (C.screenshot lam st.1.2).toBits.drop lam ∧
          tg = lengthPrependedCbcMacFamily family macKey m)

private theorem coupledInv_init (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool) (t lam : ℕ) (macKey σ₀ : List Bool) :
    CoupledInv geom C family t lam macKey
      ((0, σ₀), [(authMsg geom lam 0 ((C.screenshot lam σ₀).toBits.drop lam),
        lengthPrependedCbcMacFamily family macKey
          (authMsg geom lam 0 ((C.screenshot lam σ₀).toBits.drop lam)))]) := by
  refine ⟨Nat.zero_le t, fun m tg hmem => ?_⟩
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩
  refine ⟨0, (C.screenshot lam σ₀).toBits.drop lam, le_rfl, ?_, rfl, fun _ => ⟨rfl, rfl⟩⟩
  rw [List.length_drop, Screenshot.length_toBits_geom]

private theorem coupledInv_step (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool) (t lam : ℕ) (sk₀ macKey : List Bool) :
    ∀ q s, CoupledInv geom C family t lam macKey s →
      ∀ a s', (a, s') ∈ (exactCoupledOracle geom C family t lam sk₀ macKey q s).support →
        CoupledInv geom C family t lam macKey s' := by
  rintro ⟨⟨⟩, k⟩ ⟨⟨tau, state⟩, issued⟩ ⟨htauLe, hlog⟩ a s' hmem
  dsimp only [exactCoupledOracle] at hmem
  split_ifs at hmem with hlt
  · simp only [PMF.mem_support_map_iff] at hmem
    obtain ⟨nextState, _, hEq⟩ := hmem
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨_, rfl⟩
    refine ⟨hlt, fun m tg hm => ?_⟩
    rcases List.mem_cons.mp hm with hhead | htail
    · simp only [Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      refine ⟨tau + 1, (C.screenshot lam nextState).toBits.drop lam, le_rfl, ?_, rfl,
        fun _ => ⟨rfl, rfl⟩⟩
      rw [List.length_drop, Screenshot.length_toBits_geom]
    · obtain ⟨tau', payload', hle', hlen', rfl, _⟩ := hlog m tg htail
      refine ⟨tau', payload', hle'.trans (Nat.le_succ tau), hlen', rfl, fun heq => ?_⟩
      dsimp only at hle' heq
      omega
  · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact ⟨htauLe, hlog⟩

/-- Exact reduction bound: for every `1 ≤ lam`, `t < 2 ^ lam`, and every adversary whose queries on
valid initial screenshots have length at most `qBound lam`, the `ThinClientGame` win probability
against `authenticatedConstruction` is at most the `SUFCMA` forgery probability of
`thinClientToMacForger` against `lengthPrependedCbcMacFamily` on `blockCount geom`-block
messages. -/
theorem succProbability_thinClientGame_le_macSufCmaGameOn {geom : ScreenGeometry}
    (hcap : geom.HasTagCapacity) (C : SpeedrunConstruction geom)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (t : ℕ) (qBound : ℕ → ℕ) (adversary : ThinClientAdversary)
    {lam : ℕ} (hlam : 1 ≤ lam) (ht : t < 2 ^ lam)
    (hq : ∀ shot₀ : List Bool, shot₀.length = geom.totalBits lam →
      (adversary lam shot₀).QueriesSatisfy (fun q => q.2.length ≤ qBound lam)) :
    Game.succProbability (ProbComp.eval
      (thinClientGame (authenticatedConstruction geom C family hpoly) adversary t lam)) ≤
    Game.succProbability (ProbComp.eval
      (macSufCmaGameOn (fun m msg => msg.length == blockCount geom m * m)
        (lengthPrependedCbcMacFamily family)
        (thinClientToMacForger geom C t qBound adversary) lam)) := by
  let valid : ℕ → List Bool → Bool := fun m msg => msg.length == blockCount geom m * m
  let C' := authenticatedConstruction geom C family hpoly
  let tagFn : List Bool → List Bool → List Bool := lengthPrependedCbcMacFamily family
  have htagLen : ∀ macKey msg, macKey.length = lam → (tagFn macKey msg).length = lam := by
    intro macKey msg hmk
    rw [length_lengthPrependedCbcMacFamily hlen, hmk]
  have hmsgValid : ∀ tau payload, valid lam (authMsg geom lam tau payload) = true := by
    intro tau payload
    simp only [valid, length_authMsg, beq_self_eq_true]
  -- Define win predicates on the coupled outcome `(challenge, (tau, finalσ), issued)`
  let thinWin (macKey : List Bool)
      (r : List Bool × (ℕ × List Bool) × List (List Bool × List Bool)) : Bool :=
    let (challenge, (tau, finalσ), _) := r
    let base := (C.screenshot lam finalσ).toBits
    let tag := tagFn macKey (authMsg geom lam tau (base.drop lam))
    let honestShot := overwritePrefixBits (tag.take (geom.totalBits lam)) base
    let normChallenge := (Screenshot.ofBits (geom.width lam) (geom.height lam)
      (geom.pixelDepth lam) challenge).toBits
    (challenge.length == geom.totalBits lam) &&
      (tagFn macKey (authMsg geom lam t (normChallenge.drop lam)) == normChallenge.take lam) &&
      (decide (tau < t) || (challenge != honestShot))
  let macWin (macKey : List Bool)
      (r : List Bool × (ℕ × List Bool) × List (List Bool × List Bool)) : Bool :=
    let (challenge, _, issued) := r
    let msgStar := authMsg geom lam t (challenge.drop lam)
    let tagStar := challenge.take lam
    valid lam msgStar && !issued.contains (msgStar, tagStar) &&
      (tagFn macKey msgStar == tagStar)
  -- Express `thinClientGame C' adversary t lam` via `exactCoupledOracle`
  have hthinEval : ProbComp.eval (thinClientGame C' adversary t lam) =
      (ProbComp.eval (BitString.sampleList lam)).bind fun macKey =>
        (ProbComp.eval (C.keyGen lam)).bind fun keys₀ =>
          (ProbComp.eval (C.game.initState lam keys₀.2)).bind fun σ₀ =>
            let base₀ := (C.screenshot lam σ₀).toBits
            let msg₀ := authMsg geom lam 0 (base₀.drop lam)
            let tag₀ := tagFn macKey msg₀
            let shot₀ := overwritePrefixBits (tag₀.take (geom.totalBits lam)) base₀
            (ProbOracleComp.runWith (exactCoupledOracle geom C family t lam keys₀.2 macKey)
              (adversary lam shot₀) ((0, σ₀), [(msg₀, tag₀)])).map (thinWin macKey) := by
    rw [thinClientGame_eq]
    simp only [C', authenticatedConstruction_keyGen, authenticatedConstruction_game,
      authenticatedConstruction_screenshot, authenticatedConstruction_verify,
      authenticatedGame_initState, unframe_encPair_encBits, dropFrame_encPair_encBits,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun macKey _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun keys₀ _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun σ₀ _ => ?_
    let base₀ := (C.screenshot lam σ₀).toBits
    let msg₀ := authMsg geom lam 0 (base₀.drop lam)
    let tag₀ := tagFn macKey msg₀
    let shot₀ := overwritePrefixBits (tag₀.take (geom.totalBits lam)) base₀
    have hshot₀Eq : (overwritePrefix (geom.width lam) (geom.height lam) (geom.pixelDepth lam)
        (tag₀.take (geom.totalBits lam)) (C.screenshot lam σ₀)).toBits = shot₀ :=
      Screenshot.toBits_overwritePrefix (C.screenshot lam σ₀) (List.length_take_le _ _)
    rw [hshot₀Eq, ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
    let rep : (ℕ × List Bool) × List (List Bool × List Bool) → ℕ × List Bool :=
      fun ((tau, σ), _) =>
        (tau, encPair encBits encBits (σ,
          tagFn macKey (authMsg geom lam tau ((C.screenshot lam σ).toBits.drop lam))))
    have hmapStep : ∀ q s,
        (exactCoupledOracle geom C family t lam keys₀.2 macKey q s).map
          (fun (a, s') => (a, rep s')) =
        ProbComp.eval (thinClientOracle C' lam (encPair encBits encBits (keys₀.2, macKey)) t q
          (rep s)) := by
      rintro ⟨⟨⟩, k⟩ ⟨⟨tau, σ⟩, issued⟩
      rw [thinClientOracle_apply]
      dsimp only [exactCoupledOracle, rep]
      split_ifs with hlt
      · simp only [C', authenticatedConstruction_game, authenticatedConstruction_screenshot,
          authenticatedGame_transition, authenticatedGame_systemTime, unframe_encPair_encBits,
          dropFrame_encPair_encBits, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp,
          Function.comp_def, PMF.bind_bind, PMF.pure_bind]
        change PMF.map _ _ = PMF.map _ _
        refine congrArg (fun f => PMF.map f _) (funext fun σ' => ?_)
        have hshotEq := Screenshot.toBits_overwritePrefix (C.screenshot lam σ')
          (List.length_take_le (geom.totalBits lam)
            (tagFn macKey (authMsg geom lam (tau + 1) ((C.screenshot lam σ').toBits.drop lam))))
        simp only [hshotEq, tagFn]
      · simp only [ProbComp.eval_pure, PMF.pure_map]
    have hsim := ProbOracleComp.runWith_map_state
      (exactCoupledOracle geom C family t lam keys₀.2 macKey)
      (fun q st => ProbComp.eval
        (thinClientOracle C' lam (encPair encBits encBits (keys₀.2, macKey)) t q st))
      rep hmapStep (adversary lam shot₀) ((0, σ₀), [(msg₀, tag₀)])
    rw [← hsim, PMF.bind_map]
    change (ProbOracleComp.runWith (exactCoupledOracle geom C family t lam keys₀.2 macKey)
        (adversary lam shot₀) ((0, σ₀), [(msg₀, tag₀)])).map _ = _
    refine congrArg (fun f => PMF.map f _) (funext fun ⟨challenge, ⟨tau, finalσ⟩, issued⟩ => ?_)
    have hhonest := Screenshot.toBits_overwritePrefix (C.screenshot lam finalσ)
      (List.length_take_le (geom.totalBits lam)
        (tagFn macKey (authMsg geom lam tau ((C.screenshot lam finalσ).toBits.drop lam))))
    simp only [rep, unframe_encPair_encBits, dropFrame_encPair_encBits, hhonest, thinWin, tagFn]
  -- Express `macSufCmaGameOn valid tagFn (thinClientToMacForger ...) lam` via `exactCoupledOracle`
  have hmacEval : ProbComp.eval
      (macSufCmaGameOn valid tagFn (thinClientToMacForger geom C t qBound adversary) lam) =
      (ProbComp.eval (BitString.sampleList lam)).bind fun macKey =>
        (ProbComp.eval (C.keyGen lam)).bind fun keys₀ =>
          (ProbComp.eval (C.game.initState lam keys₀.2)).bind fun σ₀ =>
            let base₀ := (C.screenshot lam σ₀).toBits
            let msg₀ := authMsg geom lam 0 (base₀.drop lam)
            let tag₀ := tagFn macKey msg₀
            let shot₀ := overwritePrefixBits (tag₀.take (geom.totalBits lam)) base₀
            (ProbOracleComp.runWith (exactCoupledOracle geom C family t lam keys₀.2 macKey)
              (adversary lam shot₀) ((0, σ₀), [(msg₀, tag₀)])).map (macWin macKey) := by
    simp only [macSufCmaGameOn, thinClientToMacForger,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run_interpret,
      OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun macKey hmacKey => ?_
    have hmkLen : macKey.length = lam :=
      BitString.length_of_mem_support_uniformList (by simpa using hmacKey)
    have hsampleStep : ∀ {α : Type} (p : ProbComp α) (s : List (List Bool × List Bool)),
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (fun q st => ProbComp.eval (macSigningPairOracleOn valid tagFn lam macKey q st)))
          (ProbOracleComp.sample p)).run s =
        (ProbComp.eval p).map (·, s) := by
      intro α p s
      simpa only [← ProbOracleComp.runWith_eq_run_interpret] using
        ProbOracleComp.runWith_sample
          (fun q st => ProbComp.eval (macSigningPairOracleOn valid tagFn lam macKey q st)) p s
    have hsignEval : ∀ (msg : List Bool) (s : List (List Bool × List Bool)),
        valid lam msg = true →
        ProbComp.eval (macSigningPairOracleOn valid tagFn lam macKey ((), msg) s) =
          PMF.pure (tagFn macKey msg, (msg, tagFn macKey msg) :: s) := by
      intro msg s hml
      simp only [macSigningPairOracleOn, hml, ↓reduceIte, ProbComp.eval_pure]
    -- Unroll `keys₀`, `σ₀`, and the initial MAC query `tag₀`
    rw [hsampleStep (C.keyGen lam) [], PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun keys₀ _ => ?_
    dsimp only [Function.comp_def]
    rw [hsampleStep (C.game.initState lam keys₀.2) [], PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun σ₀ _ => ?_
    dsimp only [Function.comp_def]
    let base₀ := (C.screenshot lam σ₀).toBits
    let msg₀ := authMsg geom lam 0 (base₀.drop lam)
    let tag₀ := tagFn macKey msg₀
    let shot₀ := overwritePrefixBits (tag₀.take (geom.totalBits lam)) base₀
    have htag₀Take : tag₀.take lam = tag₀ := List.take_of_length_le (htagLen macKey msg₀ hmkLen).le
    have hquery₀ : (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun q st => ProbComp.eval (macSigningPairOracleOn valid tagFn lam macKey q st)))
        (List.take lam <$> ProbOracleComp.query ((), msg₀))).run [] =
        PMF.pure (tag₀, [(msg₀, tag₀)]) := by
      simp only [interp_norm, pmf_norm]
      dsimp only [StateT.run]
      rw [hsignEval msg₀ [] (hmsgValid 0 _)]
      simp only [pmf_norm]
      exact congrArg PMF.pure (Prod.ext htag₀Take rfl)
    rw [hquery₀, PMF.pure_bind]
    dsimp only
    -- Collapse the nested interpretation via `run_interpret_run_interpret`
    rw [ProbOracleComp.run_interpret_run_interpret]
    have hjointEq :
        (fun q (st : (ℕ × List Bool) × List (List Bool × List Bool)) =>
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
              (fun q' log =>
                ProbComp.eval (macSigningPairOracleOn valid tagFn lam macKey q' log)))
            ((simHandler geom C t qBound (lam, keys₀.2, σ₀, shot₀) q).run st.1)).run st.2).map
              fun ((reply, inner), log) => (reply, inner, log)) =
        coupledOracle geom C family t lam keys₀.2 macKey qBound := by
      funext ⟨⟨⟩, k⟩ ⟨⟨tau, state⟩, issued⟩
      change ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (fun q' log =>
              ProbComp.eval (macSigningPairOracleOn valid tagFn lam macKey q' log)))
          (simHandler geom C t qBound (lam, keys₀.2, σ₀, shot₀) ((), k) (tau, state))).run
            issued).map (fun ((reply, inner), log) => (reply, inner, log)) =
        coupledOracle geom C family t lam keys₀.2 macKey qBound ((), k) ((tau, state), issued)
      dsimp only [simHandler, coupledOracle]
      split_ifs with hlt
      · simp only [interp_norm, pmf_norm]
        change (ProbComp.eval _).bind _ = (ProbComp.eval _).bind _
        refine PMF.bind_congr_on_support _ _ _ fun nextState _ => ?_
        have hmsgNextValid := hmsgValid (tau + 1) ((C.screenshot lam nextState).toBits.drop lam)
        have htagNextTake :
            (tagFn macKey (authMsg geom lam (tau + 1)
              ((C.screenshot lam nextState).toBits.drop lam))).take lam =
            tagFn macKey (authMsg geom lam (tau + 1)
              ((C.screenshot lam nextState).toBits.drop lam)) :=
          List.take_of_length_le (htagLen macKey _ hmkLen).le
        dsimp only [StateT.run]
        simp only [hsignEval _ issued hmsgNextValid, pmf_norm, htagNextTake, tagFn]
      · simp only [interp_norm, pmf_norm]
    rw [hjointEq, ← ProbOracleComp.runWith_eq_run_interpret]
    have hshot₀Len : shot₀.length = geom.totalBits lam := by
      have hle : (tag₀.take (geom.totalBits lam)).length ≤ base₀.length := by
        rw [Screenshot.length_toBits_geom]
        exact List.length_take_le _ _
      rw [show shot₀ = overwritePrefixBits (tag₀.take (geom.totalBits lam)) base₀ from rfl,
        length_overwritePrefixBits hle, Screenshot.length_toBits_geom]
    have hcongr := runWith_congr_of_queriesSatisfy
      (oracle₁ := coupledOracle geom C family t lam keys₀.2 macKey qBound)
      (oracle₂ := exactCoupledOracle geom C family t lam keys₀.2 macKey)
      (p := fun q => q.2.length ≤ qBound lam)
      (fun ⟨⟨⟩, k⟩ st hk => by
        simp only [coupledOracle, exactCoupledOracle, List.take_of_length_le hk])
      (adversary lam shot₀) (hq shot₀ hshot₀Len) ((0, σ₀), [(msg₀, tag₀)])
    rw [hcongr]
    simp only [PMF.bind_map, Function.comp_def]
    rfl
  -- Compare `thinWin` and `macWin` pointwise on the support using `CoupledInv`
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rw [hthinEval, hmacEval]
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun macKey => ?_
  by_cases hmacKey : macKey ∈ (ProbComp.eval (BitString.sampleList lam)).support
  · have hmkLen : macKey.length = lam :=
      BitString.length_of_mem_support_uniformList (by simpa using hmacKey)
    refine mul_le_mul_right ?_ _
    refine tsum_le_tsum fun keys₀ => mul_le_mul_right ?_ _
    refine tsum_le_tsum fun σ₀ => mul_le_mul_right ?_ _
    refine PMF.map_true_mono _ fun r hr hwin => ?_
    obtain ⟨challenge, ⟨tau, finalσ⟩, issued⟩ := r
    have hinv : CoupledInv geom C family t lam macKey ((tau, finalσ), issued) :=
      ProbOracleComp.runWith_invariant (exactCoupledOracle geom C family t lam keys₀.2 macKey)
        (CoupledInv geom C family t lam macKey)
        (coupledInv_step geom C family t lam keys₀.2 macKey)
        (adversary lam _) _ (coupledInv_init geom C family t lam macKey σ₀)
        challenge ((tau, finalσ), issued) hr
    simp only [thinWin, macWin, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hwin ⊢
    obtain ⟨⟨hchalLen, hverify⟩, hfreshOrNe⟩ := hwin
    have hnormEq : (Screenshot.ofBits (geom.width lam) (geom.height lam)
        (geom.pixelDepth lam) challenge).toBits = challenge :=
      Screenshot.toBits_ofBits_geom geom lam hchalLen
    rw [hnormEq] at hverify
    refine ⟨⟨hmsgValid t (challenge.drop lam), ?_⟩, hverify⟩
    -- Prove `(authMsg geom lam t (challenge.drop lam), challenge.take lam) ∉ issued`
    rw [Bool.eq_false_iff]
    intro hcont
    have hmemIssued : (authMsg geom lam t (challenge.drop lam), challenge.take lam) ∈ issued :=
      List.contains_iff_mem.mp hcont
    obtain ⟨tau', payload', htau'Le, hpayLen, hmsgEq, htopEq⟩ := hinv.2 _ _ hmemIssued
    have htau'Lt : tau' < 2 ^ lam := lt_of_le_of_lt (htau'Le.trans hinv.1) ht
    have hdropLen : (challenge.drop lam).length = payload'.length := by
      rw [List.length_drop, hchalLen, hpayLen]
    have hdropLe : (challenge.drop lam).length ≤ geom.totalBits lam := by
      rw [List.length_drop, hchalLen]; omega
    obtain ⟨htEq, hpayEq⟩ := authMsg_injective geom hlam ht htau'Lt hdropLen hdropLe hmsgEq
    have htauEq : tau = t := le_antisymm hinv.1 (htEq ▸ htau'Le)
    have htau'Eq : tau' = tau := htEq.symm.trans htauEq.symm
    obtain ⟨hpayHonest, htagHonest⟩ := htopEq htau'Eq
    rcases hfreshOrNe with hlt | hne
    · omega
    · apply hne
      have htagHonLen : (tagFn macKey
          (authMsg geom lam tau ((C.screenshot lam finalσ).toBits.drop lam))).length ≤
          geom.totalBits lam := by
        rw [htagLen macKey _ hmkLen]
        exact hcap.lam_le_totalBits lam
      have htakeEq : challenge.take lam =
          tagFn macKey (authMsg geom lam tau ((C.screenshot lam finalσ).toBits.drop lam)) := by
        rw [htagHonest, htauEq, hpayEq, hpayHonest]
      have hdropEq : challenge.drop lam = (C.screenshot lam finalσ).toBits.drop lam :=
        hpayEq.trans hpayHonest
      calc challenge
          = challenge.take lam ++ challenge.drop lam := (List.take_append_drop lam challenge).symm
        _ = tagFn macKey (authMsg geom lam tau ((C.screenshot lam finalσ).toBits.drop lam)) ++
              (C.screenshot lam finalσ).toBits.drop lam := by rw [htakeEq, hdropEq]
        _ = overwritePrefixBits
              ((tagFn macKey (authMsg geom lam tau
                ((C.screenshot lam finalσ).toBits.drop lam))).take (geom.totalBits lam))
              (C.screenshot lam finalσ).toBits := by
            rw [List.take_of_length_le htagHonLen, overwritePrefixBits_eq_append,
              htagLen macKey _ hmkLen]
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hmacKey
    simp only [hmacKey, zero_mul, le_refl]

/-- **`authenticatedConstruction` is `(t, negl)`-secure under `ThinClientGame` for every `t : ℕ`**
whenever `family` is a `PseudorandomFunction` and `geom.HasTagCapacity`. -/
theorem authenticatedConstruction_isThinClientNegligiblySecure {geom : ScreenGeometry}
    (hcap : geom.HasTagCapacity) (C : SpeedrunConstruction geom)
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family) (t : ℕ) :
    (authenticatedConstruction geom C family hF.polyTime).IsThinClientNegligiblySecure t := by
  rw [SpeedrunConstruction.isThinClientNegligiblySecure_iff]
  intro adversary hadversary
  obtain ⟨cA, dA, hbounds⟩ := hadversary.query_bounds
  let qBound : ℕ → ℕ := fun lam => cA * (lam + geom.totalBits lam + 2) ^ dA
  have htot := geom.computableInPolyTime_totalBits
  have hqBound : ComputableInPolyTime qBound encUnary encUnary := by
    have hsum : ComputableInPolyTime (fun lam => lam + geom.totalBits lam + 2)
        encUnary encUnary := by
      polytime
    have hpow : ComputableInPolyTime (fun lam => (lam + geom.totalBits lam + 2) ^ dA)
        encUnary encUnary :=
      (ComputableInPolyTime.unary_pow dA).comp hsum
    polytime [qBound]
  have hbc := computableInPolyTime_blockCount geom
  let valid : ℕ → List Bool → Bool := fun m msg => msg.length == blockCount geom m * m
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encPair encUnary encBits) encBool := by
    polytime [valid]
  have hforgerPPT := isOraclePPT_thinClientToMacForger geom C t hqBound hadversary
  let dist := macToPrfOnDistinguisher valid (thinClientToMacForger geom C t qBound adversary)
  have hprf := (hF.prfOver_lengthPrependedCbcMac hbc).secure dist
    (isOraclePPT_macToPrfOnDistinguisher hvalid hforgerPPT)
  simp only [← eval_prfRealGameOn_length_eq, ← eval_prfIdealGameOn_length_eq] at hprf
  have hmacNeg : Negligible fun lam =>
      Game.succProbability (ProbComp.eval
        (macSufCmaGameOn valid (lengthPrependedCbcMacFamily family)
          (thinClientToMacForger geom C t qBound adversary) lam)) := by
    refine negligible_of_le (hprf.add (negligible_inv_two_pow_of_le (fun _ => le_rfl))) fun lam =>
      succProbability_macSufCmaGameOn_le
        (fun key query _ => length_lengthPrependedCbcMacFamily hF.length_eq key query)
        (thinClientToMacForger geom C t qBound adversary) lam
  refine negligible_of_eventually_le hmacNeg ?_
  filter_upwards [Filter.eventually_ge_atTop (max (t + 1) 1)] with lam hlamGe
  have hlam1 : 1 ≤ lam := le_trans (le_max_right _ _) hlamGe
  have htLe : t ≤ lam := by have := le_trans (le_max_left _ _) hlamGe; omega
  have htLt : t < 2 ^ lam :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) htLe)
  refine succProbability_thinClientGame_le_macSufCmaGameOn hcap C hF.polyTime hF.length_eq
    t qBound adversary hlam1 htLt ?_
  intro shot₀ hshot₀Len
  simpa only [qBound, hshot₀Len] using (hbounds lam shot₀).2

/-! ### Repaired Theorem 1 (`main.tex:190-192`) -/

/-- **Repaired Theorem 1 (`main.tex:190-192`, `arXiv:2506.23435`)**:
Let `C = (G, V, f)` be any speedrun construction over a screen geometry `geom` with positive pixel
depth `n_p(λ) > 0` and bit capacity `λ ≤ w(λ) * h(λ) * n_p(λ)`. Assuming a uniform one-way
function exists (`∃ f₀, OneWay f₀`), there exists a polynomial-time modified speedrun construction
`C'` (uniformly independent of `t`) such that:
1. `C'` is perfectly complete (`C'.IsComplete`);
2. `C'` is `(t, negl)`-secure under `ThinClientGame` for every `t : ℕ`; and
3. every speedrun trace produced by `C'` corresponds frame-by-frame to a speedrun trace of `C`
   on the same keystrokes such that each screenshot modifies at most `⌈λ / n_p(λ)⌉` pixels.

Note: `main.tex:188, 191, 196` states the inverted bound `n_p / λ` and outlines a verifier that
only checks the tag pixels without binding non-tag screenshot bits or logical time `t`; see
`Papers/arxiv_2506_23435/FormalizationNotes.lean` and `README.md` (`## Formalization Notes`) for
compiling counterexamples under standard Lean axioms. -/
theorem thinClientSecurity_of_oneWay {geom : ScreenGeometry} (hcap : geom.HasTagCapacity)
    (C : SpeedrunConstruction geom) (hOWF : ∃ f₀, OneWay f₀) :
    ∃ C' : SpeedrunConstruction geom,
      C'.IsComplete ∧
      (∀ t : ℕ, C'.IsThinClientNegligiblySecure t) ∧
      (∀ (lam : ℕ) (vk' sk' : List Bool),
        (vk', sk') ∈ (ProbComp.eval (C'.keyGen lam)).support →
        ∀ (keys : List (List Bool)) (trace' : List (List Bool)),
          trace' ∈ (ProbComp.eval (C'.game.runTrace lam sk' keys)).support →
          ∃ (vk₀ sk₀ : List Bool), (vk₀, sk₀) ∈ (ProbComp.eval (C.keyGen lam)).support ∧
            ∃ trace, trace ∈ (ProbComp.eval (C.game.runTrace lam sk₀ keys)).support ∧
              List.Forall₂ (fun σ σ' =>
                modifiedPixelCount (C.screenshot lam σ) (C'.screenshot lam σ') ≤
                  ⌈(lam : ℝ) / (geom.pixelDepth lam : ℝ)⌉₊) trace trace') := by
  obtain ⟨_, hf₀⟩ := hOWF
  obtain ⟨family, hF⟩ := hf₀.exists_pseudorandomFunction
  refine ⟨authenticatedConstruction geom C family hF.polyTime,
    authenticatedConstruction_isComplete hcap C hF.polyTime hF.length_eq,
    fun t => authenticatedConstruction_isThinClientNegligiblySecure hcap C hF t,
    fun lam vk' sk' hkeys keys trace' htrace' =>
      authenticatedConstruction_trace_modifiedPixelCount_le_ceil hcap C hF.polyTime
        hF.length_eq lam vk' sk' hkeys keys trace' htrace'⟩

end Papers.arxiv_2506_23435
