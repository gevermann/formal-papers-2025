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

public import Papers.arxiv_2506_23435.Construction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes, Counterexamples, and Non-Vacuity Witnesses (`arXiv:2506.23435`)

This module provides:

1. Concrete non-degenerate intended-domain witnesses (`lilypondGeometry`, `lilypondGame`,
   `lilypondConstruction`) modeled after the running example in Section 1 (`main.tex:113, 115`),
   proving joint non-vacuity of all definitions and hypotheses in `Defs.lean` and
   `ThinClientSecurity.lean`.
2. Compiling counterexample theorems under standard Lean axioms establishing the exact necessity
   of each clarification documented in `Papers/arxiv_2506_23435/README.md` (`## Formalization
   Notes`) for Theorem 1 (`main.tex:188-198`):
   * `inverted_pixel_bound_forces_zero` and `counterexample_zero_pixel_modification_insecure`:
     the literal ratio `n_p / λ` in `main.tex:188, 191, 196` is `< 1` whenever `λ > n_p` (e.g.,
     `n_p = 24, λ = 128`), permitting `0` modified pixels, under which no complete construction
     preserving `lilypondGame`'s two-state dynamics can be `(1, negl)`-secure.
   * `counterexample_tag_only_verifier_malleable`: a verifier that inspects only the first `λ`
     tag bits (as described in `main.tex:196`) without authenticating the remaining screenshot bits
     is broken with probability `1` by a uniform oracle-PPT single-bit-flip adversary whenever
     `λ < w(λ) * h(λ) * n_p(λ)`.
   * `counterexample_timestamp_blind_replay`: a complete verifier that ignores the logical frame
     index `t` is broken with probability `1` at `t = 1` by a uniform oracle-PPT replay adversary
     whenever frames `0` and `1` have distinct screenshots.
   * `counterexample_trivial_rejecting_verifier_secure`: without completeness in Definition 2
     (`main.tex:177-181`), a constantly rejecting verifier achieves winning probability `0` with
     `0` modified pixels and without one-way functions.
   * `counterexample_thickClient_authenticatedConstruction_insecure`: our thin-client construction
     is broken with probability `1` under `ThickClientGame` (`main.tex:166-173, 213`), witnessing
     the thin-client vs. thick-client separation discussed in Section 3 (Problem 3).

## Main definitions

* `lilypondGeometry`, `lilypondGame`, `lilypondScreenshot`, `lilypondConstruction`: concrete
  24-bit RGB screen geometry and interactive two-key video game.
* `flipBitAt`, `playIdleSteps`, `bitFlipAdversary`, `zeroPixelAdversary`, `replayAdversary`,
  `thickForkAdversary`: explicit uniform oracle-PPT adversaries for the counterexamples.

## Main results

* `nonvacuity_screenGeometry_hasTagCapacity`, `nonvacuity_speedrunConstruction`,
  `nonvacuity_authenticatedConstruction_witness`: unconditional intended-domain witnesses.
* `inverted_pixel_bound_forces_zero`, `counterexample_zero_pixel_modification_insecure`,
  `counterexample_tag_only_verifier_malleable`, `counterexample_timestamp_blind_replay`,
  `counterexample_trivial_rejecting_verifier_secure`,
  `counterexample_thickClient_authenticatedConstruction_insecure`.
-/

public section

namespace Papers.arxiv_2506_23435

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete Intended-Domain Running Example (24-bit RGB Lilypond Model) -/

/-- A concrete 24-bit RGB screen geometry with width `λ + 2`, height `1`, and pixel depth
`n_p = 24` bits per pixel (`totalBits λ = 24 * (λ + 2) > λ`). -/
def lilypondGeometry : ScreenGeometry where
  width lam := lam + 2
  height _ := 1
  pixelDepth _ := 24
  width_polyTime := by polytime
  height_polyTime := ComputableInPolyTime.const 1
  pixelDepth_polyTime := ComputableInPolyTime.const 24

/-- `lilypondGeometry` satisfies `HasTagCapacity` at every security parameter `λ`. -/
theorem lilypondGeometry_hasTagCapacity : lilypondGeometry.HasTagCapacity := by
  rw [ScreenGeometry.hasTagCapacity_iff]
  refine ⟨fun _ => Nat.succ_pos 23, fun lam => ?_⟩
  change lam ≤ (lam + 2) * 1 * 24
  omega

/-- `lilypondGeometry` has strictly more screenshot bits than `λ` (at least `48` extra bits,
i.e., two full 24-bit pixels beyond the `λ`-bit tag) for every `λ`. -/
theorem lilypondGeometry_lam_lt_totalBits (lam : ℕ) :
    lam < lilypondGeometry.totalBits lam := by
  change lam < (lam + 2) * 1 * 24
  omega

/-- Concrete interactive video game inspired by Lilypond (`main.tex:113`): starts in state
`[false]` (start of level); pressing key `[true]` (move right) transitions to `[true]`, while any
other keystroke transitions to `[false]`. -/
def lilypondGame : VideoGame where
  initState _ := pure [false]
  transition _ _ _ _ key := pure [key.headD false]
  systemTime _ t := t
  initState_ppt := (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits)
    [false]).isPPTOn
  transition_ppt := by
    have hhead : ComputableInPolyTime
        (fun x : ℕ × ℕ × ℕ × List Bool × List Bool => x.2.2.2.2.headD false)
        encGameTransition encBool := by
      have hget : ComputableInPolyTime
          (fun x : ℕ × ℕ × ℕ × List Bool × List Bool => x.2.2.2.2[0]?)
          encGameTransition (encOption encBool) :=
        ComputableInPolyTime.bitsGetElem? (by polytime) (ComputableInPolyTime.const 0)
      have heq : (fun x : ℕ × ℕ × ℕ × List Bool × List Bool => x.2.2.2.2.headD false) =
          fun x => (x.2.2.2.2[0]?).getD false := by
        funext ⟨_, _, _, _, key⟩
        cases key <;> rfl
      rw [heq]
      polytime
    have hsing : ComputableInPolyTime
        (fun x : ℕ × ℕ × ℕ × List Bool × List Bool => [x.2.2.2.2.headD false])
        encGameTransition encBits :=
      ComputableInPolyTime.of_enc_eq hhead (fun _ => rfl)
    exact hsing.isPPTOn
  systemTime_polyTime := by polytime

/-- Concrete screenshotting function for `lilypondGame`: renders state `[true]` as an all-ones
screenshot and state `[false]` as an all-zeros screenshot. -/
def lilypondScreenshot (lam : ℕ) (state : List Bool) :
    Screenshot (lilypondGeometry.width lam) (lilypondGeometry.height lam)
      (lilypondGeometry.pixelDepth lam) :=
  Screenshot.ofBits (lilypondGeometry.width lam) (lilypondGeometry.height lam)
    (lilypondGeometry.pixelDepth lam)
    (List.replicate (lilypondGeometry.totalBits lam) (state.headD false))

/-- Flattened bits of `lilypondScreenshot lam state`. -/
theorem lilypondScreenshot_toBits (lam : ℕ) (state : List Bool) :
    (lilypondScreenshot lam state).toBits =
      List.replicate (lilypondGeometry.totalBits lam) (state.headD false) :=
  Screenshot.toBits_ofBits_geom lilypondGeometry lam List.length_replicate

/-- `lilypondScreenshot` distinguishes state `[false]` from state `[true]` at every `λ`. -/
theorem lilypondScreenshot_false_ne_true (lam : ℕ) :
    lilypondScreenshot lam [false] ≠ lilypondScreenshot lam [true] := by
  intro hEq
  have hbits := congrArg Screenshot.toBits hEq
  rw [lilypondScreenshot_toBits, lilypondScreenshot_toBits] at hbits
  have hpos : 0 < lilypondGeometry.totalBits lam := by
    have := lilypondGeometry_lam_lt_totalBits lam
    omega
  have h0 := congrArg (fun l : List Bool => l.headD false) hbits
  cases htot : lilypondGeometry.totalBits lam with
  | zero => omega
  | succ k =>
    simp [htot, List.replicate_succ] at h0

/-- Concrete unkeyed speedrun construction for `lilypondGame` with permissive verifier. -/
def lilypondConstruction : SpeedrunConstruction lilypondGeometry :=
  SpeedrunConstruction.ofUnkeyed lilypondGame lilypondScreenshot (fun _ _ _ => true)
    (by
      have htot := lilypondGeometry.computableInPolyTime_totalBits
      have hhead : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
          (encPair encUnary encBits) encBool := by
        have hget : ComputableInPolyTime (fun p : ℕ × List Bool => p.2[0]?)
            (encPair encUnary encBits) (encOption encBool) :=
          ComputableInPolyTime.bitsGetElem? (by polytime) (ComputableInPolyTime.const 0)
        have heq : (fun p : ℕ × List Bool => p.2.headD false) =
            fun p => (p.2[0]?).getD false := by
          funext ⟨_, st⟩
          cases st <;> rfl
        rw [heq]
        polytime
      have heq : (fun p : ℕ × List Bool => (lilypondScreenshot p.1 p.2).toBits) =
          fun p => if p.2.headD false then List.replicate (lilypondGeometry.totalBits p.1) true
            else List.replicate (lilypondGeometry.totalBits p.1) false := by
        funext ⟨lam, st⟩
        rw [lilypondScreenshot_toBits]
        cases st.headD false <;> rfl
      rw [heq]
      have hrepT : ComputableInPolyTime
          (fun p : ℕ × List Bool => List.replicate (lilypondGeometry.totalBits p.1) true)
          (encPair encUnary encBits) encBits :=
        (ComputableInPolyTime.bitsReplicate true).comp
          (htot.comp (ComputableInPolyTime.fst _ _))
      have hrepF : ComputableInPolyTime
          (fun p : ℕ × List Bool => List.replicate (lilypondGeometry.totalBits p.1) false)
          (encPair encUnary encBits) encBits :=
        (ComputableInPolyTime.bitsReplicate false).comp
          (htot.comp (ComputableInPolyTime.fst _ _))
      polytime)
    (ComputableInPolyTime.const true)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Unconditional intended-domain witness that `ScreenGeometry.HasTagCapacity` is inhabited on
24-bit RGB screens with nontrivial capacity `λ < totalBits λ`. -/
theorem nonvacuity_screenGeometry_hasTagCapacity :
    ∃ geom : ScreenGeometry, geom.HasTagCapacity ∧
      (∀ lam, 24 ≤ geom.pixelDepth lam) ∧ (∀ lam, lam < geom.totalBits lam) :=
  ⟨lilypondGeometry, lilypondGeometry_hasTagCapacity, fun _ => le_rfl,
    lilypondGeometry_lam_lt_totalBits⟩

/-- Unconditional intended-domain witness that `SpeedrunConstruction` and `IsComplete` are
jointly inhabited by a nontrivial interactive game with distinct screenshots. -/
theorem nonvacuity_speedrunConstruction :
    ∃ C : SpeedrunConstruction lilypondGeometry,
      C.IsComplete ∧ ∀ lam, C.screenshot lam [false] ≠ C.screenshot lam [true] := by
  refine ⟨lilypondConstruction, ?_, fun lam => ?_⟩
  · rw [SpeedrunConstruction.isComplete_iff]
    intro _ _ _ _ _ _ _
    simp only [lilypondConstruction, SpeedrunConstruction.ofUnkeyed_verify]
  · simp only [lilypondConstruction, SpeedrunConstruction.ofUnkeyed_screenshot]
    exact lilypondScreenshot_false_ne_true lam

/-- Unconditional intended-domain witness instantiating `authenticatedConstruction` on
`lilypondConstruction` with a concrete polynomial-time length-preserving family (`fun k _ => k`),
witnessing completeness, the pixel modification bound `≤ ⌈λ / 24⌉`, and the concrete benchmark
`⌈128 / 24⌉ = 6` at `λ = 128, n_p = 24`. -/
theorem nonvacuity_authenticatedConstruction_witness :
    ∃ C' : SpeedrunConstruction lilypondGeometry,
      C'.IsComplete ∧
      (⌈(128 : ℝ) / (lilypondGeometry.pixelDepth 128 : ℝ)⌉₊ = 6) ∧
      (∀ lam σ tag, tag.length = lam →
        modifiedPixelCount (lilypondConstruction.screenshot lam σ)
          (C'.screenshot lam (encPair encBits encBits (σ, tag))) ≤
          ⌈(lam : ℝ) / (lilypondGeometry.pixelDepth lam : ℝ)⌉₊) := by
  have hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
      (encPair encBits encBits) encBits := by polytime
  refine ⟨authenticatedConstruction lilypondGeometry lilypondConstruction (fun k _ => k) hpoly,
    authenticatedConstruction_isComplete lilypondGeometry_hasTagCapacity lilypondConstruction hpoly
      (fun _ _ _ => rfl),
    ?_,
    fun lam σ tag htag =>
      authenticatedConstruction_screenshot_modifiedPixelCount_le lilypondGeometry_hasTagCapacity
        lilypondConstruction (fun k _ => k) hpoly lam σ tag htag⟩
  change ⌈((128 : ℕ) : ℝ) / ((24 : ℕ) : ℝ)⌉₊ = 6
  rw [← ceilDiv_eq_natCeil (by decide : 0 < 24)]
  decide

/-! ### Counterexample 1: Inverted Pixel Bound `n_p / λ` (`main.tex:188, 191, 196`) -/

/-- Elementary arithmetic refutation of the literal `n_p / λ` pixel bound (`main.tex:188, 191,
196`): for standard 24-bit RGB pixels (`n_p = 24`) and any security parameter `λ ≥ 25` (e.g.,
`λ = 128`), `n_p / λ < 1`, so any integer pixel modification budget `k ≤ n_p / λ` forces `k = 0`.
-/
theorem inverted_pixel_bound_forces_zero {lam k : ℕ} (hlam : 25 ≤ lam)
    (hk : (k : ℝ) ≤ (24 : ℝ) / (lam : ℝ)) : k = 0 := by
  have hpos : (0 : ℝ) < (lam : ℝ) := by positivity
  have hlt : (24 : ℝ) / (lam : ℝ) < 1 := by
    rw [div_lt_one hpos]
    exact_mod_cast (by omega : 24 < lam)
  have hklt : (k : ℝ) < 1 := lt_of_le_of_lt hk hlt
  have hknat : k < 1 := by exact_mod_cast hklt
  omega

/-- Uniform oracle-PPT adversary that queries key `[false]` at frame `0` (reaching `[false]`) and
submits the all-ones screenshot of `[true]` as challenge `s*`. -/
def zeroPixelAdversary : ThinClientAdversary :=
  fun lam _ => do
    let _ ← List.take (lilypondGeometry.totalBits lam) <$> ProbOracleComp.query ((), [false])
    return List.replicate (lilypondGeometry.totalBits lam) true

/-- `zeroPixelAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_zeroPixelAdversary : IsOraclePPT encBits zeroPixelAdversary := by
  have htot := lilypondGeometry.computableInPolyTime_totalBits
  have hq : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take (lilypondGeometry.totalBits p.1) <$> ProbOracleComp.query ((), [false])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const [false]) (by polytime)
  have hret : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        List.replicate (lilypondGeometry.totalBits q.1.1) true)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp
      (htot.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  exact (hq.bind_with hret.isOraclePPTOn).isOraclePPT

/-- **Counterexample 1 (`main.tex:188, 191, 196`)**: If a complete speedrun construction `C'` on
`lilypondGeometry` preserves `lilypondGame`'s dynamics and modifies `0` pixels in every screenshot
(as forced by the literal bound `k ≤ n_p / λ` whenever `λ > n_p`), then `zeroPixelAdversary` wins
`ThinClientGame` at `t = 1` with probability `1` for every `λ`, so `C'` is not `(1, negl)`-secure.
-/
theorem counterexample_zero_pixel_modification_insecure
    (C' : SpeedrunConstruction lilypondGeometry) (hcomp : C'.IsComplete)
    (hgame : C'.game = lilypondGame.toKeyed)
    (hzero : ∀ lam state,
      modifiedPixelCount (lilypondConstruction.screenshot lam state)
        (C'.screenshot lam state) = 0) :
    (∀ lam,
      Game.succProbability (ProbComp.eval (thinClientGame C' zeroPixelAdversary 1 lam)) = 1) ∧
      ¬ C'.IsThinClientNegligiblySecure 1 := by
  have hshotEq : ∀ lam state, C'.screenshot lam state = lilypondScreenshot lam state :=
    fun lam st => by
      simpa only [lilypondConstruction, SpeedrunConstruction.ofUnkeyed_screenshot] using
        (modifiedPixelCount_eq_zero_iff.mp (hzero lam st)).symm
  have hprob : ∀ lam,
      Game.succProbability (ProbComp.eval (thinClientGame C' zeroPixelAdversary 1 lam)) = 1 := by
    intro lam
    have heval : ProbComp.eval (thinClientGame C' zeroPixelAdversary 1 lam) = PMF.pure true := by
      rw [thinClientGame_eq]
      simp only [hgame, VideoGame.toKeyed_initState, lilypondGame, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind]
      trans (ProbComp.eval (C'.keyGen lam)).bind fun _ => PMF.pure true
      · refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, sk⟩ hkeys => ?_
        have hverTrue : C'.verify lam vk 1 (lilypondScreenshot lam [true]) = true := by
          rw [SpeedrunConstruction.isComplete_iff] at hcomp
          have hmem : [true] ∈ (ProbComp.eval (C'.game.run lam sk [[true]])).support := by
            rw [hgame, KeyedVideoGame.run_eq]
            simp [lilypondGame]
          simpa only [List.length_singleton, hshotEq] using
            hcomp lam vk sk hkeys [[true]] [true] hmem
        have hlenTrue : (List.replicate (lilypondGeometry.totalBits lam) true).length =
            lilypondGeometry.totalBits lam := List.length_replicate
        have hneBits : List.replicate (lilypondGeometry.totalBits lam) true ≠
            List.replicate (lilypondGeometry.totalBits lam) false := by
          intro hEq
          have := lilypondScreenshot_false_ne_true lam
          apply this
          apply Screenshot.toBits_injective
          rw [lilypondScreenshot_toBits, lilypondScreenshot_toBits]
          exact hEq.symm
        simp only [zeroPixelAdversary, interp_norm, pmf_norm]
        dsimp only [StateT.run]
        simp only [thinClientOracle_apply, hgame, VideoGame.toKeyed_transition, lilypondGame,
          Nat.zero_lt_one, ↓reduceIte, pmf_norm, hshotEq, lilypondScreenshot_toBits,
          List.headD_cons, hlenTrue, beq_self_eq_true, Bool.true_and, Nat.lt_irrefl, decide_false,
          Bool.false_or]
        rw [bne_iff_ne.mpr hneBits, Bool.and_true]
        change PMF.pure (C'.verify lam vk 1 (lilypondScreenshot lam [true])) = PMF.pure true
        rw [hverTrue]
      · simp [PMF.bind_const]
    rw [heval]
    simp [Game.succProbability]
  refine ⟨hprob, fun hsec => ?_⟩
  rw [SpeedrunConstruction.isThinClientNegligiblySecure_iff] at hsec
  have hneg := hsec zeroPixelAdversary isOraclePPT_zeroPixelAdversary
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    simpa only [hprob] using hneg
  exact not_negligible_const one_ne_zero hconst

/-! ### Counterexample 2: Tag-Only Verifier Malleability (`main.tex:196`) -/

/-- Flip the bit at index `idx` of a bit-string `bs`, leaving all indices `< idx` and the total
length unchanged. -/
def flipBitAt (idx : ℕ) (bs : List Bool) : List Bool :=
  if idx < bs.length then
    bs.take idx ++ [!(bs.getD idx false)] ++ bs.drop (idx + 1)
  else
    bs

/-- `flipBitAt` preserves bit-string length. -/
theorem length_flipBitAt (idx : ℕ) (bs : List Bool) :
    (flipBitAt idx bs).length = bs.length := by
  unfold flipBitAt
  split_ifs with hlt
  · simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
    omega
  · rfl

/-- `flipBitAt idx bs` leaves the first `idx` bits unchanged. -/
theorem take_flipBitAt (idx : ℕ) (bs : List Bool) :
    (flipBitAt idx bs).take idx = bs.take idx := by
  unfold flipBitAt
  split_ifs with hlt
  · have hlen : (bs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt)
    rw [List.append_assoc, List.take_left' hlen]
  · rfl

/-- Whenever `idx < bs.length`, `flipBitAt idx bs` strictly differs from `bs`. -/
theorem flipBitAt_ne {idx : ℕ} {bs : List Bool} (hlt : idx < bs.length) :
    flipBitAt idx bs ≠ bs := by
  intro hEq
  have hlen : (bs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt)
  have hget := congrArg (fun l : List Bool => l.getD idx false) hEq
  simp only [flipBitAt, hlt, ↓reduceIte, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hlen.le, hlen, Nat.sub_self] at hget
  have hgetBs : bs[idx]?.getD false = bs[idx] := by simp [List.getElem?_eq_getElem hlt]
  rw [hgetBs] at hget
  cases h : bs[idx] <;> simp [h] at hget

/-- `flipBitAt` is computable in polynomial time. -/
theorem computableInPolyTime_flipBitAt :
    ComputableInPolyTime (fun p : ℕ × List Bool => flipBitAt p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hget : ComputableInPolyTime (fun p : ℕ × List Bool => p.2[p.1]?)
      (encPair encUnary encBits) (encOption encBool) :=
    ComputableInPolyTime.bitsGetElem? (by polytime) (by polytime)
  have hneg : ComputableInPolyTime (fun p : ℕ × List Bool => !(p.2.getD p.1 false))
      (encPair encUnary encBits) encBool := by
    have heq : (fun p : ℕ × List Bool => !(p.2.getD p.1 false)) =
        fun p => !(p.2[p.1]?.getD false) := by
      funext ⟨idx, bs⟩
      simp [List.getD_eq_getElem?_getD]
    rw [heq]
    polytime
  have hsing : ComputableInPolyTime
      (fun p : ℕ × List Bool => [!(p.2.getD p.1 false)])
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.of_enc_eq hneg (fun _ => rfl)
  unfold flipBitAt
  polytime

/-- Query the thin-client oracle `k` times with the idle keystroke `[]`, returning the resulting
screenshot bit-string. -/
def playIdleSteps (geom : ScreenGeometry) (lam : ℕ) :
    ℕ → List Bool → WordOracleComp Unit (List Bool)
  | 0, shot => pure shot
  | k + 1, _ => do
    let nextShot ← List.take (geom.totalBits lam) <$> ProbOracleComp.query ((), [])
    playIdleSteps geom lam k nextShot

/-- Uniform oracle-PPT adversary that plays `t` idle frames to receive `s_t` and flips bit index
`λ` (outside the first `λ` tag bits). -/
def bitFlipAdversary (geom : ScreenGeometry) (t : ℕ) : ThinClientAdversary :=
  fun lam initShot => do
    let finalShot ← playIdleSteps geom lam t initShot
    return flipBitAt lam finalShot

private theorem isOraclePPTOn_playIdleSteps (geom : ScreenGeometry) :
    ∀ k : ℕ, IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => playIdleSteps geom p.1 k p.2)
  | 0 => ComputableInPolyTime.isOraclePPTOn (by polytime)
  | k + 1 => by
    have htot := geom.computableInPolyTime_totalBits
    have hq : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool =>
          List.take (geom.totalBits p.1) <$> ProbOracleComp.query ((), [])) :=
      IsOraclePPTOn.query_take () (ComputableInPolyTime.const []) (by polytime)
    have ih := isOraclePPTOn_playIdleSteps geom k
    exact hq.bind_with (ih.preprocess
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))

/-- `bitFlipAdversary geom t` is uniformly strict oracle-PPT for every `t : ℕ`. -/
theorem isOraclePPT_bitFlipAdversary (geom : ScreenGeometry) (t : ℕ) :
    IsOraclePPT encBits (bitFlipAdversary geom t) := by
  have hplay := isOraclePPTOn_playIdleSteps geom t
  have hflip : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => flipBitAt q.1.1 q.2)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    computableInPolyTime_flipBitAt.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  exact (hplay.bind_with hflip.isOraclePPTOn).isOraclePPT

private theorem run_playIdleSteps_eq {geom : ScreenGeometry} (C' : SpeedrunConstruction geom)
    (lam : ℕ) (sk : List Bool) (t : ℕ) :
    ∀ (k tau : ℕ) (state : List Bool), tau + k = t →
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (fun q st => ProbComp.eval (thinClientOracle C' lam sk t q st)))
        (playIdleSteps geom lam k (C'.screenshot lam state).toBits)).run (tau, state) =
      (ProbComp.eval (C'.game.runFrom lam sk tau state (List.replicate k []))).map
        fun finalState => ((C'.screenshot lam finalState).toBits, (t, finalState))
  | 0, tau, state, hsum => by
    have htau : tau = t := by omega
    subst htau
    simp [playIdleSteps, KeyedVideoGame.runFrom_nil]
  | k + 1, tau, state, hsum => by
    have hlt : tau < t := by omega
    simp only [playIdleSteps, interp_norm, pmf_norm, List.replicate_succ,
      KeyedVideoGame.runFrom_cons]
    dsimp only [StateT.run]
    simp only [thinClientOracle_apply, hlt, ↓reduceIte, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun nextState _ => ?_
    have htake : (C'.screenshot lam nextState).toBits.take (geom.totalBits lam) =
        (C'.screenshot lam nextState).toBits := by
      rw [List.take_of_length_le (by rw [Screenshot.length_toBits_geom])]
    rw [htake]
    exact run_playIdleSteps_eq C' lam sk t k (tau + 1) nextState (by omega)

/-- **Counterexample 2 (`main.tex:196`)**: On any screen geometry with at least one bit outside
the `λ`-bit tag (`∀ lam, lam < geom.totalBits lam`), any complete speedrun construction `C'`
whose verifier inspects only the first `λ` bits of `s*` (without authenticating the remaining
screenshot bits) is broken with probability `1` at every game time `t : ℕ` by `bitFlipAdversary`,
and hence is not `(t, negl)`-secure. -/
theorem counterexample_tag_only_verifier_malleable {geom : ScreenGeometry}
    (hstrict : ∀ lam, lam < geom.totalBits lam) (C' : SpeedrunConstruction geom)
    (hcomp : C'.IsComplete)
    (htagOnly : ∀ lam vk t s₁ s₂,
      s₁.toBits.take lam = s₂.toBits.take lam → C'.verify lam vk t s₁ = C'.verify lam vk t s₂)
    (t : ℕ) :
    (∀ lam, Game.succProbability (ProbComp.eval
      (thinClientGame C' (bitFlipAdversary geom t) t lam)) = 1) ∧
      ¬ C'.IsThinClientNegligiblySecure t := by
  have hprob : ∀ lam,
      Game.succProbability (ProbComp.eval
        (thinClientGame C' (bitFlipAdversary geom t) t lam)) = 1 := by
    intro lam
    have heval : ProbComp.eval (thinClientGame C' (bitFlipAdversary geom t) t lam) =
        PMF.pure true := by
      rw [thinClientGame_eq]
      simp only [bitFlipAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbOracleComp.eval_run_interpret, OracleComp.interpret_bind, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, PMF.bind_bind, PMF.pure_bind]
      trans (ProbComp.eval (C'.keyGen lam)).bind fun _ => PMF.pure true
      · refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, sk⟩ hkeys => ?_
        trans (ProbComp.eval (C'.game.initState lam sk)).bind fun _ => PMF.pure true
        · refine PMF.bind_congr_on_support _ _ _ fun init hinit => ?_
          rw [run_playIdleSteps_eq C' lam sk t t 0 init (Nat.zero_add t), PMF.bind_map]
          trans (ProbComp.eval (C'.game.runFrom lam sk 0 init (List.replicate t []))).bind
            fun _ => PMF.pure true
          · refine PMF.bind_congr_on_support _ _ _ fun finalState hfinal => ?_
            have hrunMem : finalState ∈
                (ProbComp.eval (C'.game.run lam sk (List.replicate t []))).support := by
              rw [KeyedVideoGame.run_eq]
              simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
              exact ⟨init, hinit, hfinal⟩
            rw [SpeedrunConstruction.isComplete_iff] at hcomp
            have hhonestVer : C'.verify lam vk t (C'.screenshot lam finalState) = true := by
              simpa only [List.length_replicate] using
                hcomp lam vk sk hkeys (List.replicate t []) finalState hrunMem
            let honestBits := (C'.screenshot lam finalState).toBits
            have hhonLen : honestBits.length = geom.totalBits lam :=
              Screenshot.length_toBits_geom geom lam _
            have hflipLen : (flipBitAt lam honestBits).length = geom.totalBits lam := by
              rw [length_flipBitAt, hhonLen]
            have hflipNe : flipBitAt lam honestBits ≠ honestBits :=
              flipBitAt_ne (hhonLen ▸ hstrict lam)
            have htakeEq : (Screenshot.ofBits (geom.width lam) (geom.height lam)
                (geom.pixelDepth lam) (flipBitAt lam honestBits)).toBits.take lam =
                (C'.screenshot lam finalState).toBits.take lam := by
              rw [Screenshot.toBits_ofBits_geom geom lam hflipLen, take_flipBitAt]
            have hflipVer : C'.verify lam vk t
                (Screenshot.ofBits (geom.width lam) (geom.height lam)
                  (geom.pixelDepth lam) (flipBitAt lam honestBits)) = true := by
              rw [htagOnly lam vk t _ _ htakeEq, hhonestVer]
            dsimp only [Function.comp_def]
            simp only [honestBits, hflipLen, beq_self_eq_true, hflipVer, Bool.and_self,
              Nat.lt_irrefl, decide_false, Bool.false_or, Bool.true_and]
            exact congrArg PMF.pure (bne_iff_ne.mpr hflipNe)
          · simp [PMF.bind_const]
        · simp [PMF.bind_const]
      · simp [PMF.bind_const]
    rw [heval]
    simp [Game.succProbability]
  refine ⟨hprob, fun hsec => ?_⟩
  rw [SpeedrunConstruction.isThinClientNegligiblySecure_iff] at hsec
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    simpa only [hprob] using hsec (bitFlipAdversary geom t) (isOraclePPT_bitFlipAdversary geom t)
  exact not_negligible_const one_ne_zero hconst

/-! ### Counterexample 3: Timestamp-Blind Verifier Replay Attack (`main.tex:159-164, 196`) -/

/-- Uniform oracle-PPT replay adversary that queries key `[true]` once to reach frame `1` and
replays the initial frame-`0` screenshot `initShot` as challenge `s*`. -/
def replayAdversary (geom : ScreenGeometry) : ThinClientAdversary :=
  fun lam initShot => do
    let _ ← List.take (geom.totalBits lam) <$> ProbOracleComp.query ((), [true])
    return initShot

/-- `replayAdversary geom` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_replayAdversary (geom : ScreenGeometry) :
    IsOraclePPT encBits (replayAdversary geom) := by
  have htot := geom.computableInPolyTime_totalBits
  have hq : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take (geom.totalBits p.1) <$> ProbOracleComp.query ((), [true])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const [true]) (by polytime)
  exact (hq.bind_with (ComputableInPolyTime.isOraclePPTOn (by polytime))).isOraclePPT

/-- **Counterexample 3 (`main.tex:159-164, 196`)**: Any complete speedrun construction `C'` whose
verifier ignores the logical frame timestamp `t` and whose frame-`0` and frame-`1` screenshots
differ under keystroke `[true]` is broken with probability `1` at `t = 1` by `replayAdversary`,
and hence is not `(1, negl)`-secure. -/
theorem counterexample_timestamp_blind_replay {geom : ScreenGeometry}
    (C' : SpeedrunConstruction geom) (hcomp : C'.IsComplete)
    (hblind : ∀ lam vk t₁ t₂ s, C'.verify lam vk t₁ s = C'.verify lam vk t₂ s)
    (hdiff : ∀ lam vk sk, (vk, sk) ∈ (ProbComp.eval (C'.keyGen lam)).support →
      ∀ σ₀ ∈ (ProbComp.eval (C'.game.initState lam sk)).support,
      ∀ σ₁ ∈ (ProbComp.eval
        (C'.game.transition lam sk (C'.game.systemTime lam 0) 0 σ₀ [true])).support,
        C'.screenshot lam σ₀ ≠ C'.screenshot lam σ₁) :
    (∀ lam, Game.succProbability (ProbComp.eval
      (thinClientGame C' (replayAdversary geom) 1 lam)) = 1) ∧
      ¬ C'.IsThinClientNegligiblySecure 1 := by
  have hprob : ∀ lam,
      Game.succProbability (ProbComp.eval
        (thinClientGame C' (replayAdversary geom) 1 lam)) = 1 := by
    intro lam
    have heval : ProbComp.eval (thinClientGame C' (replayAdversary geom) 1 lam) =
        PMF.pure true := by
      rw [thinClientGame_eq]
      simp only [replayAdversary, interp_norm, pmf_norm]
      trans (ProbComp.eval (C'.keyGen lam)).bind fun _ => PMF.pure true
      · refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, sk⟩ hkeys => ?_
        trans (ProbComp.eval (C'.game.initState lam sk)).bind fun _ => PMF.pure true
        · refine PMF.bind_congr_on_support _ _ _ fun σ₀ hσ₀ => ?_
          dsimp only [StateT.run]
          simp only [thinClientOracle_apply, Nat.zero_lt_one, ↓reduceIte, pmf_norm]
          trans (ProbComp.eval
            (C'.game.transition lam sk (C'.game.systemTime lam 0) 0 σ₀ [true])).bind
            fun _ => PMF.pure true
          · refine PMF.bind_congr_on_support _ _ _ fun σ₁ hσ₁ => ?_
            rw [SpeedrunConstruction.isComplete_iff] at hcomp
            have hmem0 : σ₀ ∈ (ProbComp.eval (C'.game.run lam sk [])).support := by
              rw [KeyedVideoGame.run_eq]
              simpa only [KeyedVideoGame.runFrom_nil, ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.bind_pure] using hσ₀
            have hver0 : C'.verify lam vk 0 (C'.screenshot lam σ₀) = true := by
              simpa only [List.length_nil] using hcomp lam vk sk hkeys [] σ₀ hmem0
            have hver1 : C'.verify lam vk 1 (C'.screenshot lam σ₀) = true := by
              rw [hblind lam vk 1 0, hver0]
            have hneBits : (C'.screenshot lam σ₀).toBits ≠ (C'.screenshot lam σ₁).toBits :=
              fun hEq => hdiff lam vk sk hkeys σ₀ hσ₀ σ₁ hσ₁ (Screenshot.toBits_injective hEq)
            simp only [Screenshot.length_toBits_geom, beq_self_eq_true, Screenshot.ofBits_toBits,
              hver1, Bool.and_self, Nat.lt_irrefl, decide_false, Bool.false_or, Bool.true_and]
            exact congrArg PMF.pure (bne_iff_ne.mpr hneBits)
          · simp [PMF.bind_const]
        · simp [PMF.bind_const]
      · simp [PMF.bind_const]
    rw [heval]
    simp [Game.succProbability]
  refine ⟨hprob, fun hsec => ?_⟩
  rw [SpeedrunConstruction.isThinClientNegligiblySecure_iff] at hsec
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    simpa only [hprob] using hsec (replayAdversary geom) (isOraclePPT_replayAdversary geom)
  exact not_negligible_const one_ne_zero hconst

/-! ### Counterexample 4: Completeness Omission in Definition 2 (`main.tex:177-181`) -/

/-- Replacing `V` with the constantly rejecting verifier `fun _ _ _ _ => false` (modifying `0`
pixels and using no one-way function) yields a trivially `(t, 0)`-secure and `(t, negl)`-secure
construction for all `t`, demonstrating why completeness is required for a nontrivial theorem. -/
theorem counterexample_trivial_rejecting_verifier_secure {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) :
    ∃ C' : SpeedrunConstruction geom,
      (∀ lam state, modifiedPixelCount (C.screenshot lam state) (C'.screenshot lam state) = 0) ∧
      (∀ t, C'.IsThinClientSecure t (fun _ => 0)) ∧
      (∀ t, C'.IsThinClientNegligiblySecure t) ∧
      ¬ C'.IsComplete := by
  let C' : SpeedrunConstruction geom :=
    { keyGen := C.keyGen
      game := C.game
      screenshot := C.screenshot
      verify := fun _ _ _ _ => false
      keyGen_ppt := C.keyGen_ppt
      screenshot_polyTime := C.screenshot_polyTime
      verify_polyTime := ComputableInPolyTime.const false }
  have hsec : ∀ t, C'.IsThinClientSecure t (fun _ => 0) := by
    intro t
    rw [SpeedrunConstruction.isThinClientSecure_iff]
    intro adversary _ lam
    have hfalse : ProbComp.eval (thinClientGame C' adversary t lam) = PMF.pure false := by
      rw [thinClientGame_eq]
      simp only [C', Bool.and_false, Bool.false_and, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_const]
    rw [hfalse]
    simp [Game.succProbability]
  refine ⟨C', fun lam state => modifiedPixelCount_self _, hsec,
    fun t => (hsec t).negligiblySecure negligible_zero, ?_⟩
  rw [SpeedrunConstruction.isComplete_iff]
  intro hcomp
  obtain ⟨⟨vk, sk⟩, hkeys⟩ := (ProbComp.eval (C.keyGen 0)).support_nonempty
  obtain ⟨state, hstate⟩ := (ProbComp.eval (C.game.run 0 sk [])).support_nonempty
  have h := hcomp 0 vk sk hkeys [] state hstate
  simp [C'] at h

/-! ### Counterexample 5: Thick-Client Insecurity Separation (`main.tex:166-173, 213`) -/

/-- Uniform oracle-PPT thick-client adversary that forks frame `0` by querying `𝒪₂` on
`(ts = 0, tau = 0, σ₀, [true])` and then `(ts = 0, tau = 0, σ₀, [false])`, outputting the
authenticated screenshot for the first fork while `𝒪₂`'s final state is the second fork. -/
def thickForkAdversary : ThickClientAdversary :=
  fun lam initState => do
    let qTrue := encThickQuery (0, 0, initState, [true])
    let qFalse := encThickQuery (0, 0, initState, [false])
    let stateTrue ← List.take (2 * lam + 2 * initState.length + 10) <$>
      ProbOracleComp.query ((), qTrue)
    let _ ← List.take (2 * lam + 2 * initState.length + 10) <$>
      ProbOracleComp.query ((), qFalse)
    let tagTrue := (dropFrame stateTrue).take (lilypondGeometry.totalBits lam)
    return overwritePrefixBits tagTrue (List.replicate (lilypondGeometry.totalBits lam) true)

/-- `thickForkAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_thickForkAdversary : IsOraclePPT encBits thickForkAdversary := by
  have htot := lilypondGeometry.computableInPolyTime_totalBits
  have hdrop := ComputableInPolyTime.dropFrame
  have hqT : ComputableInPolyTime
      (fun p : ℕ × List Bool => encThickQuery (0, 0, p.2, [true]))
      (encPair encUnary encBits) encBits :=
    computableInPolyTime_encThickQuery
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const [true])
  have hqF : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => encThickQuery (0, 0, q.1.2, [false]))
      (encPair (encPair encUnary encBits) encBits) encBits :=
    computableInPolyTime_encThickQuery
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.const [false])
  have hs1 : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take (2 * p.1 + 2 * p.2.length + 10) <$>
          ProbOracleComp.query ((), encThickQuery (0, 0, p.2, [true]))) :=
    IsOraclePPTOn.query_take () hqT (by polytime)
  have hs2 : IsOraclePPTOn (Operation := Unit) (encPair (encPair encUnary encBits) encBits) encBits
      (fun q : (ℕ × List Bool) × List Bool =>
        List.take (2 * q.1.1 + 2 * q.1.2.length + 10) <$>
          ProbOracleComp.query ((), encThickQuery (0, 0, q.1.2, [false]))) :=
    IsOraclePPTOn.query_take () hqF (by polytime)
  have hret : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × List Bool =>
        overwritePrefixBits ((dropFrame r.1.2).take (lilypondGeometry.totalBits r.1.1.1))
          (List.replicate (lilypondGeometry.totalBits r.1.1.1) true))
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits := by
    let encR := encPair (encPair (encPair encUnary encBits) encBits) encBits
    have hlam : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool => r.1.1.1) encR encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hst : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool => r.1.2) encR encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have htotR := htot.comp hlam
    have htag : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool =>
          (dropFrame r.1.2).take (lilypondGeometry.totalBits r.1.1.1)) encR encBits :=
      ComputableInPolyTime.bitsTakeWithInput (hdrop.comp hst) htotR
    have hrepT : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List Bool) × List Bool =>
          List.replicate (lilypondGeometry.totalBits r.1.1.1) true) encR encBits :=
      (ComputableInPolyTime.bitsReplicate true).comp htotR
    exact computableInPolyTime_overwritePrefixBits htag hrepT
  exact (hs1.bind_with (hs2.bind_with hret.isOraclePPTOn)).isOraclePPT

/-- **Thick-client separation (`main.tex:166-173, 213`, Problem 3)**: For any polynomial-time
length-preserving `family`, `authenticatedConstruction lilypondGeometry lilypondConstruction
family hpoly` is broken under `ThickClientGame` at `t = 1` with probability `1` by
`thickForkAdversary`, illustrating why thin-client security does not transfer to `ThickClientGame`.
-/
theorem counterexample_thickClient_authenticatedConstruction_insecure
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length) :
    let C' := authenticatedConstruction lilypondGeometry lilypondConstruction family hpoly
    (∀ lam, Game.succProbability (ProbComp.eval (thickClientGame C' thickForkAdversary 1 lam)) = 1)
      ∧ ¬ C'.IsThickClientNegligiblySecure 1 := by
  intro C'
  have hprob : ∀ lam,
      Game.succProbability (ProbComp.eval (thickClientGame C' thickForkAdversary 1 lam)) = 1 := by
    intro lam
    have heval : ProbComp.eval (thickClientGame C' thickForkAdversary 1 lam) = PMF.pure true := by
      rw [thickClientGame_eq]
      simp only [C', authenticatedConstruction_keyGen, authenticatedConstruction_game,
        authenticatedConstruction_screenshot, authenticatedConstruction_verify,
        authenticatedGame_initState, lilypondConstruction,
        SpeedrunConstruction.ofUnkeyed_keyGen, SpeedrunConstruction.ofUnkeyed_game,
        SpeedrunConstruction.ofUnkeyed_screenshot, VideoGame.toKeyed_initState,
        lilypondGame, pmf_norm, dropFrame_encPair_encBits]
      trans (ProbComp.eval (BitString.sampleList lam)).bind fun _ => PMF.pure true
      · refine PMF.bind_congr_on_support _ _ _ fun macKey hmacKey => ?_
        have hmkLen : macKey.length = lam :=
          BitString.length_of_mem_support_uniformList (by simpa using hmacKey)
        let tagFn := lengthPrependedCbcMacFamily family
        let baseF := List.replicate (lilypondGeometry.totalBits lam) false
        let baseT := List.replicate (lilypondGeometry.totalBits lam) true
        let tag0 := tagFn macKey (authMsg lilypondGeometry lam 0 (baseF.drop lam))
        let tagT := tagFn macKey (authMsg lilypondGeometry lam 1 (baseT.drop lam))
        let tagF := tagFn macKey (authMsg lilypondGeometry lam 1 (baseF.drop lam))
        have htag0Len : tag0.length = lam := by rw [length_lengthPrependedCbcMacFamily hlen, hmkLen]
        have htagTLen : tagT.length = lam := by rw [length_lengthPrependedCbcMacFamily hlen, hmkLen]
        have htagFLen : tagF.length = lam := by rw [length_lengthPrependedCbcMacFamily hlen, hmkLen]
        have hcapLam : lam ≤ lilypondGeometry.totalBits lam :=
          lilypondGeometry_hasTagCapacity.lam_le_totalBits lam
        have hstateTrueLen :
            (encPair encBits encBits ([true], tagT)).length ≤
              2 * lam + 2 * (encPair encBits encBits ([false], tag0)).length + 10 := by
          simp only [length_encPair, encBits_apply, List.length_singleton, htag0Len, htagTLen]
          omega
        have htakeT : tagT.take (lilypondGeometry.totalBits lam) = tagT :=
          List.take_of_length_le (by rw [htagTLen]; exact hcapLam)
        have htagFLe : tagF.length ≤ lilypondGeometry.totalBits lam := by
          rw [htagFLen]; exact hcapLam
        have htakeF : tagF.take (lilypondGeometry.totalBits lam) = tagF :=
          List.take_of_length_le htagFLe
        have htagTLeBase : tagT.length ≤ baseT.length := by
          simpa only [baseT, List.length_replicate, htagTLen] using hcapLam
        have hchalLen : (overwritePrefixBits tagT baseT).length =
            lilypondGeometry.totalBits lam := by
          rw [length_overwritePrefixBits htagTLeBase]
          exact List.length_replicate
        have hneChal : overwritePrefixBits tagT baseT ≠ overwritePrefixBits tagF baseF := by
          intro hEq
          have hdrop := congrArg (List.drop lam) hEq
          have hdropT : (overwritePrefixBits tagT baseT).drop lam = baseT.drop lam := by
            simpa only [htagTLen] using drop_overwritePrefixBits tagT baseT
          have hdropF : (overwritePrefixBits tagF baseF).drop lam = baseF.drop lam := by
            simpa only [htagFLen] using drop_overwritePrefixBits tagF baseF
          rw [hdropT, hdropF] at hdrop
          simp only [baseT, baseF, List.drop_replicate] at hdrop
          have hpos : 0 < lilypondGeometry.totalBits lam - lam := by
            have := lilypondGeometry_lam_lt_totalBits lam; omega
          have h0 := congrArg (fun l : List Bool => l.headD false) hdrop
          cases hk : lilypondGeometry.totalBits lam - lam with
          | zero => omega
          | succ m => simp [hk, List.replicate_succ] at h0
        have htakeOvT : (overwritePrefixBits tagT baseT).take lam = tagT := by
          simpa only [htagTLen] using take_overwritePrefixBits tagT baseT
        have hdropOvT : (overwritePrefixBits tagT baseT).drop lam = baseT.drop lam := by
          simpa only [htagTLen] using drop_overwritePrefixBits tagT baseT
        simp only [thickForkAdversary, interp_norm, pmf_norm]
        dsimp only [StateT.run]
        simp only [thickClientOracle_apply, decodeThickQuery_encThickQuery,
          authenticatedConstruction_game, authenticatedGame_transition,
          SpeedrunConstruction.ofUnkeyed_game, SpeedrunConstruction.ofUnkeyed_screenshot,
          VideoGame.toKeyed_transition, unframe_encPair_encBits,
          dropFrame_encPair_encBits, lilypondScreenshot_toBits, List.headD_cons, Nat.zero_add,
          pmf_norm]
        dsimp only [tagFn, baseF, baseT, tag0, tagT, tagF] at *
        simp only [List.take_of_length_le hstateTrueLen,
          dropFrame_encPair_encBits, htakeT, htakeF, hchalLen,
          beq_self_eq_true, Bool.true_and,
          Screenshot.toBits_ofBits_geom lilypondGeometry lam hchalLen,
          Screenshot.toBits_overwritePrefix (lilypondScreenshot lam [false]) htagFLe,
          lilypondScreenshot_toBits, List.headD_cons]
        simp only [htakeOvT, hdropOvT, beq_self_eq_true, Bool.true_and]
        exact congrArg PMF.pure (bne_iff_ne.mpr hneChal)
      · simp [PMF.bind_const]
    rw [heval]
    simp [Game.succProbability]
  refine ⟨hprob, fun hsec => ?_⟩
  rw [SpeedrunConstruction.isThickClientNegligiblySecure_iff] at hsec
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    simpa only [hprob] using hsec thickForkAdversary isOraclePPT_thickForkAdversary
  exact not_negligible_const one_ne_zero hconst

end Papers.arxiv_2506_23435
