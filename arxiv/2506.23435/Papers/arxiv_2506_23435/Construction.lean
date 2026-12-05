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

public import CslibFrontier.Crypto.Computational.CBCMAC
public import Papers.arxiv_2506_23435.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Authenticated Thin-Client Construction (`arXiv:2506.23435`, Theorem 1)

This module constructs the polynomial-time authenticated game `authenticatedGame` and modified
speedrun construction `authenticatedConstruction` from Hayder Tirmazi, *All Proof of Work But No
Proof of Play* (`arXiv:2506.23435`, Section 2, `main.tex:188-198`), using a length-preserving
keyed family `family` via `lengthPrependedCbcMacFamily`.

## Main definitions

* `payloadBlocks`, `blockCount`, `padPayload`, `authMsg`: fixed-block injective message framing
  for `(τ, payload)` combining the `λ`-bit little-endian logical frame number `τ` and all
  non-tag screenshot bits `payload = s.toBits.drop λ`.
* `authenticatedGame`: modified keyed video game storing `(σ_τ, tag_τ)` in each state.
* `authenticatedConstruction`: modified speedrun construction `C' = (G', V', f')` writing the
  `λ`-bit tag into the first `λ` bits (modifying at most `⌈λ / n_p(λ)⌉` pixels) and checking
  deterministic equality of the tag against `(t, s*.toBits.drop λ)`.

## Main results

* `authMsg_injective`: injectivity of `authMsg geom λ` on `(τ, payload)` for `1 ≤ λ` and
  `τ < 2 ^ λ`.
* `authenticatedConstruction_isComplete`: perfect honest-playthrough completeness of `C'`.
* `authenticatedConstruction_trace_modifiedPixelCount_le_ceil`: every speedrun trace of `C'`
  corresponds frame-by-frame to a speedrun trace of `C` modifying at most `⌈λ / n_p(λ)⌉` pixels
  per screenshot.
-/

public section

namespace Papers.arxiv_2506_23435

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Block-Aligned Message Encoding for `(τ, payload)` -/

/-- Number of `λ`-bit blocks reserved for the padded non-tag screenshot bits. -/
@[expose]
def payloadBlocks (geom : ScreenGeometry) (lam : ℕ) : ℕ :=
  geom.totalBits lam / lam + 1

/-- Total number of `λ`-bit blocks in `authMsg geom lam tau payload` (`1` block for the `λ`-bit
little-endian frame index `τ`, plus `payloadBlocks geom lam` blocks for the padded payload). -/
@[expose]
def blockCount (geom : ScreenGeometry) (lam : ℕ) : ℕ :=
  payloadBlocks geom lam + 1

/-- Pad and truncate `payload` to exact length `payloadBlocks geom lam * lam`. -/
def padPayload (geom : ScreenGeometry) (lam : ℕ) (payload : List Bool) : List Bool :=
  (payload ++ List.replicate (payloadBlocks geom lam * lam) false).take
    (payloadBlocks geom lam * lam)

/-- Block-aligned authentication message combining logical frame time `tau` (as `λ`-bit
little-endian `BitString.lowBits lam tau`) and the padded non-tag screenshot bits `payload`. -/
def authMsg (geom : ScreenGeometry) (lam tau : ℕ) (payload : List Bool) : List Bool :=
  BitString.lowBits lam tau ++ padPayload geom lam payload

/-- `payloadBlocks geom` is computable in unary polynomial time. -/
theorem computableInPolyTime_payloadBlocks (geom : ScreenGeometry) :
    ComputableInPolyTime (payloadBlocks geom) encUnary encUnary := by
  have htot := geom.computableInPolyTime_totalBits
  polytime [payloadBlocks]

/-- `blockCount geom` is computable in unary polynomial time. -/
theorem computableInPolyTime_blockCount (geom : ScreenGeometry) :
    ComputableInPolyTime (blockCount geom) encUnary encUnary := by
  have hpb := computableInPolyTime_payloadBlocks geom
  polytime [blockCount]

/-- `padPayload geom lam payload` always has exact length `payloadBlocks geom lam * lam`. -/
theorem length_padPayload (geom : ScreenGeometry) (lam : ℕ) (payload : List Bool) :
    (padPayload geom lam payload).length = payloadBlocks geom lam * lam := by
  simp only [padPayload, List.length_take, List.length_append, List.length_replicate]
  omega

/-- `authMsg geom lam tau payload` always has exact length `blockCount geom lam * lam`. -/
theorem length_authMsg (geom : ScreenGeometry) (lam tau : ℕ) (payload : List Bool) :
    (authMsg geom lam tau payload).length = blockCount geom lam * lam := by
  rw [authMsg, List.length_append, BitString.length_lowBits, length_padPayload, blockCount,
    Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- For `1 ≤ lam`, `payloadBlocks geom lam * lam` strictly exceeds `geom.totalBits lam`. -/
theorem totalBits_lt_payloadBlocks_mul (geom : ScreenGeometry) {lam : ℕ} (hlam : 1 ≤ lam) :
    geom.totalBits lam < payloadBlocks geom lam * lam := by
  have hpos : 0 < lam := hlam
  have hdiv := Nat.div_add_mod (geom.totalBits lam) lam
  have hmod := Nat.mod_lt (geom.totalBits lam) hpos
  unfold payloadBlocks
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (geom.totalBits lam / lam) lam]
  omega

/-- Injectivity of `padPayload` on bit lists of the same length at most `geom.totalBits lam`. -/
theorem padPayload_injective (geom : ScreenGeometry) {lam : ℕ} (hlam : 1 ≤ lam)
    {p₁ p₂ : List Bool} (hlen : p₁.length = p₂.length) (hle : p₁.length ≤ geom.totalBits lam)
    (heq : padPayload geom lam p₁ = padPayload geom lam p₂) : p₁ = p₂ := by
  have hcap : p₁.length ≤ payloadBlocks geom lam * lam :=
    hle.trans (Nat.le_of_lt (totalBits_lt_payloadBlocks_mul geom hlam))
  have htake := congrArg (List.take p₁.length) heq
  simp only [padPayload, List.take_take, Nat.min_eq_left hcap] at htake
  rw [List.take_left, hlen, List.take_left] at htake
  exact htake

/-- Injectivity of `authMsg geom lam` on `(tau, payload)` when `1 ≤ lam`, `tau₁, tau₂ < 2 ^ lam`,
and `payload₁, payload₂` share a common length at most `geom.totalBits lam`. -/
theorem authMsg_injective (geom : ScreenGeometry) {lam tau₁ tau₂ : ℕ} (hlam : 1 ≤ lam)
    (htau₁ : tau₁ < 2 ^ lam) (htau₂ : tau₂ < 2 ^ lam)
    {p₁ p₂ : List Bool} (hlen : p₁.length = p₂.length) (hle : p₁.length ≤ geom.totalBits lam)
    (heq : authMsg geom lam tau₁ p₁ = authMsg geom lam tau₂ p₂) :
    tau₁ = tau₂ ∧ p₁ = p₂ := by
  have hlow : BitString.lowBits lam tau₁ = BitString.lowBits lam tau₂ := by
    have htake := congrArg (List.take lam) heq
    simpa only [authMsg, List.take_left' (BitString.length_lowBits lam _)] using htake
  have hpad : padPayload geom lam p₁ = padPayload geom lam p₂ := by
    have hdrop := congrArg (List.drop lam) heq
    simpa only [authMsg, List.drop_left' (BitString.length_lowBits lam _)] using hdrop
  exact ⟨BitString.lowBits_injective_of_lt htau₁ htau₂ hlow,
    padPayload_injective geom hlam hlen hle hpad⟩

/-- `authMsg geom` is computable in polynomial time on `(lam, tau, payload)`. -/
theorem computableInPolyTime_authMsg (geom : ScreenGeometry) :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool => authMsg geom x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encNat encBits)) encBits := by
  have hpb := computableInPolyTime_payloadBlocks geom
  have hlam : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => x.1)
      (encPair encUnary (encPair encNat encBits)) encUnary :=
    ComputableInPolyTime.fst _ _
  have htau : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => x.2.1)
      (encPair encUnary (encPair encNat encBits)) encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpay : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => x.2.2)
      (encPair encUnary (encPair encNat encBits)) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hlow : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => BitString.lowBits x.1 x.2.1)
      (encPair encUnary (encPair encNat encBits)) encBits :=
    ComputableInPolyTime.bitsLow hlam htau
  have hlen : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => payloadBlocks geom x.1 * x.1)
      (encPair encUnary (encPair encNat encBits)) encUnary :=
    ComputableInPolyTime.unary_mul' (hpb.comp hlam) hlam
  have hrep : ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool => List.replicate (payloadBlocks geom x.1 * x.1) false)
      (encPair encUnary (encPair encNat encBits)) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hlen
  have hpad : ComputableInPolyTime (fun x : ℕ × ℕ × List Bool => padPayload geom x.1 x.2.2)
      (encPair encUnary (encPair encNat encBits)) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (hpay.bitsAppend hrep) hlen
  exact hlow.bitsAppend hpad

/-! ### Authenticated Game & Speedrun Construction (`main.tex:196`) -/

/-- Helper proving polynomial-time computability of `encPair encBits encBits (f a, g a)`. -/
private theorem computableInPolyTime_encBitsPair {α : Type} {encIn : α ↪ List Bool}
    {f g : α → List Bool} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun a => encPair encBits encBits (f a, g a)) encIn encBits := by
  have hfr : ComputableInPolyTime (fun a => frame (f a)) encIn encBits :=
    (ComputableInPolyTime.bitsFrame encBits).comp hf
  simpa only [encPair_apply, encBits_apply] using hfr.bitsAppend hg

/-- The modified keyed video game `G'` (`main.tex:196`): unpacks `(sk₀, macKey)` from the
embedded binary key, runs `C.game`'s transition `σ_{t+1} ← T(t_s, t, σ_t, k_t)`, computes the
`λ`-bit length-prepended CBC-MAC tag on `(t+1, payload)` using `family` and `macKey`, and stores
`encPair encBits encBits (σ_{t+1}, tag)`. -/
def authenticatedGame (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) : KeyedVideoGame where
  initState lam sk' := do
    let σ₀ ← C.game.initState lam (unframe sk')
    let base := (C.screenshot lam σ₀).toBits
    let tag := lengthPrependedCbcMacFamily family (dropFrame sk')
      (authMsg geom lam 0 (base.drop lam))
    return encPair encBits encBits (σ₀, tag)
  transition lam sk' ts tau state' key := do
    let σ' ← C.game.transition lam (unframe sk') ts tau (unframe state') key
    let base := (C.screenshot lam σ').toBits
    let tag := lengthPrependedCbcMacFamily family (dropFrame sk')
      (authMsg geom lam (tau + 1) (base.drop lam))
    return encPair encBits encBits (σ', tag)
  systemTime := C.game.systemTime
  initState_ppt := by
    have hinit := C.game.initState_ppt
    have hshot := C.screenshot_polyTime
    have hauth := computableInPolyTime_authMsg geom
    have hmac := computableInPolyTime_lengthPrependedCbcMacFamily hpoly
    have hlam0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst _ _
    have hsk0 : ComputableInPolyTime (fun p : ℕ × List Bool => unframe p.2)
        (encPair encUnary encBits) encBits :=
      ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd _ _)
    have hstep₁ : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => C.game.initState p.1 (unframe p.2)) :=
      hinit.preprocess (hlam0.prod hsk0)
    let encQ := encPair (encPair encUnary encBits) encBits
    have hlamQ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1.1)
        encQ encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hskQ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => dropFrame q.1.2)
        encQ encBits :=
      ComputableInPolyTime.dropFrame.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hsigQ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2)
        encQ encBits := ComputableInPolyTime.snd _ _
    have hbase : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool => (C.screenshot q.1.1 q.2).toBits) encQ encBits :=
      hshot.comp (hlamQ.prod hsigQ)
    have hdrop : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool => (C.screenshot q.1.1 q.2).toBits.drop q.1.1)
        encQ encBits :=
      ComputableInPolyTime.bitsDropWithInput hbase hlamQ
    have hmsg : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool =>
          authMsg geom q.1.1 0 ((C.screenshot q.1.1 q.2).toBits.drop q.1.1)) encQ encBits :=
      hauth.comp (hlamQ.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod hdrop))
    have htag : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool =>
          lengthPrependedCbcMacFamily family (dropFrame q.1.2)
            (authMsg geom q.1.1 0 ((C.screenshot q.1.1 q.2).toBits.drop q.1.1))) encQ encBits :=
      hmac.comp (hskQ.prod hmsg)
    exact hstep₁.bind_with (computableInPolyTime_encBitsPair hsigQ htag).isPPTOn
  transition_ppt := by
    have htr := C.game.transition_ppt
    have hshot := C.screenshot_polyTime
    have hauth := computableInPolyTime_authMsg geom
    have hmac := computableInPolyTime_lengthPrependedCbcMacFamily hpoly
    have hlam : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool => x.1)
        encKeyedTransition encUnary := ComputableInPolyTime.fst _ _
    have hr1 := ComputableInPolyTime.snd encUnary
      (encPair encBits (encPair encNat (encPair encNat (encPair encBits encBits))))
    have hsk : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool => unframe x.2.1)
        encKeyedTransition encBits :=
      ComputableInPolyTime.unframe.comp ((ComputableInPolyTime.fst _ _).comp hr1)
    have hr2 := (ComputableInPolyTime.snd encBits
      (encPair encNat (encPair encNat (encPair encBits encBits)))).comp hr1
    have hts : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool => x.2.2.1)
        encKeyedTransition encNat := (ComputableInPolyTime.fst _ _).comp hr2
    have hr3 :=
      (ComputableInPolyTime.snd encNat (encPair encNat (encPair encBits encBits))).comp hr2
    have htau : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool => x.2.2.2.1)
        encKeyedTransition encNat := (ComputableInPolyTime.fst _ _).comp hr3
    have hr4 := (ComputableInPolyTime.snd encNat (encPair encBits encBits)).comp hr3
    have hst : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool => unframe x.2.2.2.2.1)
        encKeyedTransition encBits :=
      ComputableInPolyTime.unframe.comp ((ComputableInPolyTime.fst _ _).comp hr4)
    have hkey : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool => x.2.2.2.2.2)
        encKeyedTransition encBits := (ComputableInPolyTime.snd _ _).comp hr4
    have hstep₁ : IsPPTOn encKeyedTransition encBits
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool =>
          C.game.transition x.1 (unframe x.2.1) x.2.2.1 x.2.2.2.1
            (unframe x.2.2.2.2.1) x.2.2.2.2.2) :=
      htr.preprocess (hlam.prod (hsk.prod (hts.prod (htau.prod (hst.prod hkey)))))
    let encQ := encPair encKeyedTransition encBits
    have hfst := ComputableInPolyTime.fst encKeyedTransition encBits
    have hlamQ := hlam.comp hfst
    have htauQ := htau.comp hfst
    have hmkQ : ComputableInPolyTime
        (fun q : (ℕ × List Bool × ℕ × ℕ × List Bool × List Bool) × List Bool => dropFrame q.1.2.1)
        encQ encBits :=
      ComputableInPolyTime.dropFrame.comp (((ComputableInPolyTime.fst _ _).comp hr1).comp hfst)
    have hsigQ : ComputableInPolyTime
        (fun q : (ℕ × List Bool × ℕ × ℕ × List Bool × List Bool) × List Bool => q.2)
        encQ encBits := ComputableInPolyTime.snd _ _
    have hbase := hshot.comp (hlamQ.prod hsigQ)
    have hdrop := ComputableInPolyTime.bitsDropWithInput hbase hlamQ
    have htau1 := ComputableInPolyTime.binary_add' htauQ (ComputableInPolyTime.const 1)
    have hmsg := hauth.comp (hlamQ.prod (htau1.prod hdrop))
    have htag := hmac.comp (hmkQ.prod hmsg)
    exact hstep₁.bind_with (computableInPolyTime_encBitsPair hsigQ htag).isPPTOn
  systemTime_polyTime := C.game.systemTime_polyTime

/-- Initial-state equation for `authenticatedGame`. -/
theorem authenticatedGame_initState (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) (lam : ℕ) (sk' : List Bool) :
    (authenticatedGame geom C family hpoly).initState lam sk' =
      (do
        let σ₀ ← C.game.initState lam (unframe sk')
        let base := (C.screenshot lam σ₀).toBits
        let tag := lengthPrependedCbcMacFamily family (dropFrame sk')
          (authMsg geom lam 0 (base.drop lam))
        return encPair encBits encBits (σ₀, tag)) := by rfl

/-- Transition equation for `authenticatedGame`. -/
theorem authenticatedGame_transition (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) (lam : ℕ) (sk' : List Bool) (ts tau : ℕ)
    (state' key : List Bool) :
    (authenticatedGame geom C family hpoly).transition lam sk' ts tau state' key =
      (do
        let σ' ← C.game.transition lam (unframe sk') ts tau (unframe state') key
        let base := (C.screenshot lam σ').toBits
        let tag := lengthPrependedCbcMacFamily family (dropFrame sk')
          (authMsg geom lam (tau + 1) (base.drop lam))
        return encPair encBits encBits (σ', tag)) := by rfl

/-- System-clock equation for `authenticatedGame`. -/
@[simp]
theorem authenticatedGame_systemTime (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) (lam t : ℕ) :
    (authenticatedGame geom C family hpoly).systemTime lam t = C.game.systemTime lam t := by rfl

/-- The modified speedrun construction `C' = (G', V', f')` (`main.tex:190-198`):
- `keyGen λ` samples `(vk₀, sk₀) ← C.keyGen λ` and a fresh `λ`-bit MAC key `macKey`;
- `game` is `authenticatedGame geom C family hpoly`;
- `screenshot λ state'` invokes `C.screenshot λ (unframe state')` and writes the `λ`-bit tag
  `dropFrame state'` into the first `λ` bits (modifying at most `⌈λ / n_p(λ)⌉` pixels);
- `verify λ vk' t s*` checks deterministic equality of the first `λ` bits of `s*` against the
  length-prepended CBC-MAC tag on `(t, s*.toBits.drop λ)`. -/
noncomputable def authenticatedConstruction (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) : SpeedrunConstruction geom where
  keyGen lam := do
    let keys₀ ← C.keyGen lam
    let macKey ← BitString.sampleList lam
    return (encPair encBits encBits (keys₀.1, macKey), encPair encBits encBits (keys₀.2, macKey))
  game := authenticatedGame geom C family hpoly
  screenshot lam state' :=
    overwritePrefix (geom.width lam) (geom.height lam) (geom.pixelDepth lam)
      ((dropFrame state').take (geom.totalBits lam)) (C.screenshot lam (unframe state'))
  verify lam vk' t s :=
    let bits := s.toBits
    lengthPrependedCbcMacFamily family (dropFrame vk') (authMsg geom lam t (bits.drop lam)) ==
      bits.take lam
  keyGen_ppt := by
    have hkg := C.keyGen_ppt
    let encQ := encPair (encPair encUnary (encPair encBits encBits)) encBits
    have hfst := ComputableInPolyTime.fst (encPair encUnary (encPair encBits encBits)) encBits
    have hkeys := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hfst
    have hvk0 : ComputableInPolyTime (fun q : (ℕ × (List Bool × List Bool)) × List Bool => q.1.2.1)
        encQ encBits := (ComputableInPolyTime.fst _ _).comp hkeys
    have hsk0 : ComputableInPolyTime (fun q : (ℕ × (List Bool × List Bool)) × List Bool => q.1.2.2)
        encQ encBits := (ComputableInPolyTime.snd _ _).comp hkeys
    have hmk : ComputableInPolyTime (fun q : (ℕ × (List Bool × List Bool)) × List Bool => q.2)
        encQ encBits := ComputableInPolyTime.snd _ _
    have hpair : ComputableInPolyTime
        (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
          (encPair encBits encBits (q.1.2.1, q.2), encPair encBits encBits (q.1.2.2, q.2)))
        encQ (encPair encBits encBits) :=
      (computableInPolyTime_encBitsPair hvk0 hmk).prod (computableInPolyTime_encBitsPair hsk0 hmk)
    have hsample : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
        (fun q : ℕ × (List Bool × List Bool) => BitString.sampleList q.1) :=
      isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst _ _)
    exact hkg.bind_with (hsample.bind_with hpair.isPPTOn)
  screenshot_polyTime := by
    have hshot := C.screenshot_polyTime
    have htot := geom.computableInPolyTime_totalBits
    have hlam : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst _ _
    have hst : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        (encPair encUnary encBits) encBits := ComputableInPolyTime.snd _ _
    have heq : (fun p : ℕ × List Bool =>
        (overwritePrefix (geom.width p.1) (geom.height p.1) (geom.pixelDepth p.1)
          ((dropFrame p.2).take (geom.totalBits p.1)) (C.screenshot p.1 (unframe p.2))).toBits) =
        fun p : ℕ × List Bool =>
          overwritePrefixBits ((dropFrame p.2).take (geom.totalBits p.1))
            (C.screenshot p.1 (unframe p.2)).toBits := by
      funext ⟨lam, state'⟩
      exact Screenshot.toBits_overwritePrefix (C.screenshot lam (unframe state'))
        (List.length_take_le _ _)
    rw [heq]
    have htag : ComputableInPolyTime
        (fun p : ℕ × List Bool => (dropFrame p.2).take (geom.totalBits p.1))
        (encPair encUnary encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.dropFrame.comp hst)
        (htot.comp hlam)
    have hbase : ComputableInPolyTime
        (fun p : ℕ × List Bool => (C.screenshot p.1 (unframe p.2)).toBits)
        (encPair encUnary encBits) encBits :=
      hshot.comp (hlam.prod (ComputableInPolyTime.unframe.comp hst))
    exact computableInPolyTime_overwritePrefixBits htag hbase
  verify_polyTime := by
    have htot := geom.computableInPolyTime_totalBits
    have hauth := computableInPolyTime_authMsg geom
    have hmac := computableInPolyTime_lengthPrependedCbcMacFamily hpoly
    have heq : (fun x : ℕ × List Bool × ℕ × List Bool =>
        let bits := (Screenshot.ofBits (geom.width x.1) (geom.height x.1)
          (geom.pixelDepth x.1) x.2.2.2).toBits
        lengthPrependedCbcMacFamily family (dropFrame x.2.1)
          (authMsg geom x.1 x.2.2.1 (bits.drop x.1)) == bits.take x.1) =
        fun x : ℕ × List Bool × ℕ × List Bool =>
          let bits := (x.2.2.2 ++ List.replicate (geom.totalBits x.1) false).take
            (geom.totalBits x.1)
          lengthPrependedCbcMacFamily family (dropFrame x.2.1)
            (authMsg geom x.1 x.2.2.1 (bits.drop x.1)) == bits.take x.1 := by
      funext ⟨lam, vk', t, bs⟩
      simp only [Screenshot.toBits_ofBits_eq_pad_geom]
    rw [heq]
    have hlam : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ × List Bool => x.1)
        encVerifyInput encUnary := ComputableInPolyTime.fst _ _
    have hr1 := ComputableInPolyTime.snd encUnary (encPair encBits (encPair encNat encBits))
    have hmk : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ × List Bool => dropFrame x.2.1)
        encVerifyInput encBits :=
      ComputableInPolyTime.dropFrame.comp ((ComputableInPolyTime.fst _ _).comp hr1)
    have hr2 := (ComputableInPolyTime.snd encBits (encPair encNat encBits)).comp hr1
    have ht : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ × List Bool => x.2.2.1)
        encVerifyInput encNat := (ComputableInPolyTime.fst _ _).comp hr2
    have hbs : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ × List Bool => x.2.2.2)
        encVerifyInput encBits := (ComputableInPolyTime.snd _ _).comp hr2
    have htotX := htot.comp hlam
    have hrep := (ComputableInPolyTime.bitsReplicate false).comp htotX
    have hbits := ComputableInPolyTime.bitsTakeWithInput (hbs.bitsAppend hrep) htotX
    have hdrop := ComputableInPolyTime.bitsDropWithInput hbits hlam
    have htake := ComputableInPolyTime.bitsTakeWithInput hbits hlam
    have hmsg := hauth.comp (hlam.prod (ht.prod hdrop))
    have htag := hmac.comp (hmk.prod hmsg)
    exact htag.beq htake

/-- Key-generation equation for `authenticatedConstruction`. -/
theorem authenticatedConstruction_keyGen (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) (lam : ℕ) :
    (authenticatedConstruction geom C family hpoly).keyGen lam =
      (do
        let keys₀ ← C.keyGen lam
        let macKey ← BitString.sampleList lam
        return (encPair encBits encBits (keys₀.1, macKey),
          encPair encBits encBits (keys₀.2, macKey))) := by rfl

/-- Game projection for `authenticatedConstruction`. -/
@[simp]
theorem authenticatedConstruction_game (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) :
    (authenticatedConstruction geom C family hpoly).game =
      authenticatedGame geom C family hpoly := by rfl

/-- Screenshotting equation for `authenticatedConstruction`. -/
theorem authenticatedConstruction_screenshot (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) (lam : ℕ) (state' : List Bool) :
    (authenticatedConstruction geom C family hpoly).screenshot lam state' =
      overwritePrefix (geom.width lam) (geom.height lam) (geom.pixelDepth lam)
        ((dropFrame state').take (geom.totalBits lam)) (C.screenshot lam (unframe state')) := by rfl

/-- Verifier equation for `authenticatedConstruction`. -/
theorem authenticatedConstruction_verify (geom : ScreenGeometry) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits) (lam : ℕ) (vk' : List Bool) (t : ℕ)
    (s : Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam)) :
    (authenticatedConstruction geom C family hpoly).verify lam vk' t s =
      (lengthPrependedCbcMacFamily family (dropFrame vk')
        (authMsg geom lam t (s.toBits.drop lam)) == s.toBits.take lam) := by rfl

/-! ### Completeness and Pixel-Modification Bound -/

/-- Pointwise pixel-modification bound: for any state `σ` and any `λ`-bit tag, the authenticated
screenshot modifies at most `⌈λ / n_p(λ)⌉` pixels relative to `C.screenshot lam σ`. -/
theorem authenticatedConstruction_screenshot_modifiedPixelCount_le {geom : ScreenGeometry}
    (hcap : geom.HasTagCapacity) (C : SpeedrunConstruction geom)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    (lam : ℕ) (σ tag : List Bool) (htag : tag.length = lam) :
    modifiedPixelCount (C.screenshot lam σ)
      ((authenticatedConstruction geom C family hpoly).screenshot lam
        (encPair encBits encBits (σ, tag))) ≤
      ⌈(lam : ℝ) / (geom.pixelDepth lam : ℝ)⌉₊ := by
  have hle : tag.length ≤ geom.totalBits lam := htag.symm ▸ hcap.lam_le_totalBits lam
  have htake : tag.take (geom.totalBits lam) = tag := List.take_of_length_le hle
  rw [authenticatedConstruction_screenshot, unframe_encPair_encBits, dropFrame_encPair_encBits,
    htake]
  simpa only [htag] using
    modifiedPixelCount_overwritePrefix_le_ceil (hcap.pixelDepth_pos lam) (C.screenshot lam σ) hle

private theorem mem_support_authenticatedGame_runFrom {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    {lam : ℕ} {sk₀ macKey : List Bool} {tau : ℕ} {σ : List Bool}
    (keys : List (List Bool)) {finalState' : List Bool}
    (hmem : finalState' ∈ (ProbComp.eval
      ((authenticatedGame geom C family hpoly).runFrom lam
        (encPair encBits encBits (sk₀, macKey)) tau
        (encPair encBits encBits (σ, lengthPrependedCbcMacFamily family macKey
          (authMsg geom lam tau ((C.screenshot lam σ).toBits.drop lam))))
        keys)).support) :
    ∃ finalσ, finalσ ∈ (ProbComp.eval (C.game.runFrom lam sk₀ tau σ keys)).support ∧
      finalState' = encPair encBits encBits (finalσ, lengthPrependedCbcMacFamily family macKey
        (authMsg geom lam (tau + keys.length) ((C.screenshot lam finalσ).toBits.drop lam))) := by
  induction keys generalizing tau σ with
  | nil =>
    simp only [KeyedVideoGame.runFrom_nil, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      List.length_nil, Nat.add_zero] at hmem ⊢
    exact ⟨σ, rfl, hmem⟩
  | cons k ks ih =>
    simp only [KeyedVideoGame.runFrom_cons, authenticatedGame_transition,
      authenticatedGame_systemTime, unframe_encPair_encBits, dropFrame_encPair_encBits,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨next', ⟨σ', hσ', rfl⟩, hrest⟩ := hmem
    obtain ⟨finalσ, hfinalσ, hfinalEq⟩ := ih hrest
    refine ⟨finalσ, ?_, ?_⟩
    · simp only [KeyedVideoGame.runFrom_cons, ProbComp.eval_bind, PMF.mem_support_bind_iff]
      exact ⟨σ', hσ', hfinalσ⟩
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ks.length] using hfinalEq

private theorem mem_support_authenticatedGame_runTraceFrom {geom : ScreenGeometry}
    (hcap : geom.HasTagCapacity) (C : SpeedrunConstruction geom)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {lam : ℕ} {sk₀ macKey : List Bool} (hmk : macKey.length = lam) {tau : ℕ} {σ : List Bool}
    (keys : List (List Bool)) {trace' : List (List Bool)}
    (hmem : trace' ∈ (ProbComp.eval
      ((authenticatedGame geom C family hpoly).runTraceFrom lam
        (encPair encBits encBits (sk₀, macKey)) tau
        (encPair encBits encBits (σ, lengthPrependedCbcMacFamily family macKey
          (authMsg geom lam tau ((C.screenshot lam σ).toBits.drop lam))))
        keys)).support) :
    ∃ trace, trace ∈ (ProbComp.eval (C.game.runTraceFrom lam sk₀ tau σ keys)).support ∧
      List.Forall₂ (fun s s' =>
        modifiedPixelCount (C.screenshot lam s)
          ((authenticatedConstruction geom C family hpoly).screenshot lam s') ≤
          ⌈(lam : ℝ) / (geom.pixelDepth lam : ℝ)⌉₊) trace trace' := by
  induction keys generalizing tau σ trace' with
  | nil =>
    simp only [KeyedVideoGame.runTraceFrom_nil, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    subst hmem
    refine ⟨[σ], by simp, List.Forall₂.cons ?_ List.Forall₂.nil⟩
    have htagLen : (lengthPrependedCbcMacFamily family macKey
        (authMsg geom lam tau ((C.screenshot lam σ).toBits.drop lam))).length = lam := by
      rw [length_lengthPrependedCbcMacFamily hlen, hmk]
    exact authenticatedConstruction_screenshot_modifiedPixelCount_le hcap C family hpoly
      lam σ _ htagLen
  | cons k ks ih =>
    simp only [KeyedVideoGame.runTraceFrom_cons, authenticatedGame_transition,
      authenticatedGame_systemTime, unframe_encPair_encBits, dropFrame_encPair_encBits,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨next', ⟨σ', hσ', rfl⟩, rest', hrest', rfl⟩ := hmem
    obtain ⟨rest, hrest, hrel⟩ := ih hrest'
    refine ⟨σ :: rest, ?_, List.Forall₂.cons ?_ hrel⟩
    · simp only [KeyedVideoGame.runTraceFrom_cons, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨σ', hσ', rest, hrest, rfl⟩
    · have htagLen : (lengthPrependedCbcMacFamily family macKey
          (authMsg geom lam tau ((C.screenshot lam σ).toBits.drop lam))).length = lam := by
        rw [length_lengthPrependedCbcMacFamily hlen, hmk]
      exact authenticatedConstruction_screenshot_modifiedPixelCount_le hcap C family hpoly
        lam σ _ htagLen

/-- **Perfect completeness of `authenticatedConstruction`**: under `HasTagCapacity` and
length-preservation of `family`, every honest playthrough state is accepted by the modified
verifier with probability `1`. -/
theorem authenticatedConstruction_isComplete {geom : ScreenGeometry} (hcap : geom.HasTagCapacity)
    (C : SpeedrunConstruction geom) {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length) :
    (authenticatedConstruction geom C family hpoly).IsComplete := by
  rw [SpeedrunConstruction.isComplete_iff]
  intro lam vk' sk' hkeys keys state' hstate'
  rw [authenticatedConstruction_keyGen] at hkeys
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  obtain ⟨keys₀, _, macKey, hmacKey, rfl, rfl⟩ := hkeys
  have hmkLen : macKey.length = lam :=
    BitString.length_of_mem_support_uniformList (by simpa using hmacKey)
  rw [authenticatedConstruction_game, KeyedVideoGame.run_eq, authenticatedGame_initState] at hstate'
  simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstate'
  obtain ⟨init', ⟨σ₀, _, rfl⟩, hrun⟩ := hstate'
  obtain ⟨finalσ, _, rfl⟩ := mem_support_authenticatedGame_runFrom C hpoly keys hrun
  rw [Nat.zero_add]
  have htagLen : (lengthPrependedCbcMacFamily family macKey
      (authMsg geom lam keys.length
        ((C.screenshot lam finalσ).toBits.drop lam))).length = lam := by
    rw [length_lengthPrependedCbcMacFamily hlen, hmkLen]
  have hle : (lengthPrependedCbcMacFamily family macKey
      (authMsg geom lam keys.length
        ((C.screenshot lam finalσ).toBits.drop lam))).length ≤ geom.totalBits lam :=
    htagLen.symm ▸ hcap.lam_le_totalBits lam
  rw [authenticatedConstruction_verify, authenticatedConstruction_screenshot,
    unframe_encPair_encBits, dropFrame_encPair_encBits, dropFrame_encPair_encBits,
    List.take_of_length_le hle]
  have htake := Screenshot.take_toBits_overwritePrefix (C.screenshot lam finalσ) hle
  have hdrop := Screenshot.drop_toBits_overwritePrefix (C.screenshot lam finalσ) hle
  rw [htagLen] at htake hdrop
  rw [htake, hdrop, beq_self_eq_true]

/-- **Trace-wide pixel-modification bound**: every speedrun trace produced by
`authenticatedConstruction` corresponds frame-by-frame to a speedrun trace of `C` on the same
keystroke sequence such that every screenshot differs in at most `⌈λ / n_p(λ)⌉` pixels. -/
theorem authenticatedConstruction_trace_modifiedPixelCount_le_ceil {geom : ScreenGeometry}
    (hcap : geom.HasTagCapacity) (C : SpeedrunConstruction geom)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (lam : ℕ) (vk' sk' : List Bool)
    (hkeys : (vk', sk') ∈
      (ProbComp.eval ((authenticatedConstruction geom C family hpoly).keyGen lam)).support)
    (keys : List (List Bool)) (trace' : List (List Bool))
    (htrace' : trace' ∈
      (ProbComp.eval ((authenticatedConstruction geom C family hpoly).game.runTrace
        lam sk' keys)).support) :
    ∃ (vk₀ sk₀ : List Bool), (vk₀, sk₀) ∈ (ProbComp.eval (C.keyGen lam)).support ∧
      ∃ trace, trace ∈ (ProbComp.eval (C.game.runTrace lam sk₀ keys)).support ∧
        List.Forall₂ (fun σ σ' =>
          modifiedPixelCount (C.screenshot lam σ)
            ((authenticatedConstruction geom C family hpoly).screenshot lam σ') ≤
            ⌈(lam : ℝ) / (geom.pixelDepth lam : ℝ)⌉₊) trace trace' := by
  rw [authenticatedConstruction_keyGen] at hkeys
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  obtain ⟨⟨vk₀, sk₀⟩, hkeys₀, macKey, hmacKey, rfl, rfl⟩ := hkeys
  have hmkLen : macKey.length = lam :=
    BitString.length_of_mem_support_uniformList (by simpa using hmacKey)
  rw [authenticatedConstruction_game, KeyedVideoGame.runTrace_eq,
    authenticatedGame_initState] at htrace'
  simp only [unframe_encPair_encBits, dropFrame_encPair_encBits, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htrace'
  obtain ⟨init', ⟨σ₀, hσ₀, rfl⟩, hrun⟩ := htrace'
  obtain ⟨trace, htrace, hrel⟩ :=
    mem_support_authenticatedGame_runTraceFrom hcap C hpoly hlen hmkLen keys hrun
  refine ⟨vk₀, sk₀, hkeys₀, trace, ?_, hrel⟩
  rw [KeyedVideoGame.runTrace_eq]
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨σ₀, hσ₀, htrace⟩

end Papers.arxiv_2506_23435
