module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Sperling, Sandeep S. Kulkarni, "SONNI:
   Secure Oblivious Neural Network Inference", arXiv:2504.18974,
   https://arxiv.org/abs/2504.18974. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Order
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2504_18974.Combinatorics

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Security Analysis of SONNI: Theorems 1 and 2

This module formalizes the two main security theorems of Section 4.4 (`sec:security`,
`main.tex:503-534`) of Luke Sperling and Sandeep S. Kulkarni, *SONNI: Secure Oblivious Neural
Network Inference* (`arXiv:2504.18974`), together with non-degenerate intended-domain
instantiations and tightness witnesses:

1. **Theorem 1 (`\label{theorem:silverplatter}`, `main.tex:516-522`)**: Against a malicious server
   colluding with a malicious client attempting to steal `k` scalar model parameters across
   adaptive multi-round SONNI executions with `d` client data slots and `m` verification slots, the
   probability of succeeding undetected is upper bounded by
   $$\left(\frac{d}{d + m}\right)^k + \epsilon_1 + \epsilon_2,$$
   where `\epsilon_1` bounds the adversary's advantage in breaking FHE ciphertext
   indistinguishability (distinguishing the real permuted ciphertexts from permutation-independent
   simulated ciphertexts) and `\epsilon_2` bounds the adversary's probability of finding a hash
   collision during result checking.
2. **Theorem 2 (`main.tex:525-534`)**: Against a malicious provider colluding with a malicious
   server attempting to steal any target function of client data `x` or `f(x)`, both the target
   recovery probability and the semantic-security distinguishing advantage are upper bounded by
   $$\epsilon_1 + \epsilon_2,$$
   where `\epsilon_1` bounds the FHE ciphertext indistinguishability advantage on `enc_c(x)` and
   `\epsilon_2` bounds the hash-breaking (preimage recovery or digest distinguishing) advantage on
   the single hash digest `h(q(·))` returned by the client in Step 11.

## Main definitions

- `Papers.arxiv_2504_18974.SilverPlatterAdversary`: adaptive multi-round colluding `(S, C)`
  adversary.
- `Papers.arxiv_2504_18974.silverPlatterGame`, `silverPlatterHashCollisionGame`: real,
  ideal-FHE, and hash-collision games for Theorem 1 (`Cslib.Crypto.Game`).
- `Papers.arxiv_2504_18974.ClientPrivacyAdversary`, `ClientDistinguishAdversary`: two-stage
  colluding `(P, S)` adversaries for Theorem 2.
- `Papers.arxiv_2504_18974.clientStealingGame`, `clientDistinguishGame`: recovery and
  semantic-security games for Theorem 2.

## Main results

- `Papers.arxiv_2504_18974.silverPlatter_security_bound`: **Theorem 1**
  (`theorem:silverplatter`, `main.tex:516-518`).
- `Papers.arxiv_2504_18974.silverPlatter_security_bound_of_perRound_closeTo`: explicit
  per-round FHE hybrid reduction yielding `(d / (d + m)) ^ k + rounds * δ + ε₂`.
- `Papers.arxiv_2504_18974.clientPrivacy_stealing_bound`: **Theorem 2** (recovery formulation,
  `main.tex:525-528`).
- `Papers.arxiv_2504_18974.clientPrivacy_distinguish_bound`: **Theorem 2** (indistinguishability
  formulation, `main.tex:525-528`).
- `Papers.arxiv_2504_18974.silverPlatter_witness_nondegenerate`,
  `Papers.arxiv_2504_18974.clientPrivacy_witness_nondegenerate`: concrete non-degenerate
  intended-domain witnesses over `ZMod 7` and `ZMod 5` verifying joint hypothesis satisfiability
  and tightness of Theorem 1.
-/

public section

namespace Papers.arxiv_2504_18974

open Cslib.Crypto
open Cslib.Probability

/-! ### Theorem 1: Silver Platter Security Bound (`theorem:silverplatter`, `main.tex:516-522`) -/

/-- An adaptive, randomized multi-round Silver Platter adversary (colluding server `S` and client
`C`) interacting with SONNI. In each round, given its persistent `State` and the Step 5 ciphertext
`View`, the adversary samples:
- a tampered slot subset `T : Finset (Fin (d + m))` where it substitutes model parameters,
- the resulting quantized check vector `forgedCheck : CheckSubset d m → Q` observed at Step 10,
- a state update `next : CheckSubset d m → State` carried forward if the round passes Step 14. -/
structure SilverPlatterAdversary (d m : ℕ) (View Q State : Type*) where
  /-- Randomized single-round attack action given persistent state and ciphertext view. -/
  step : State → View →
    PMF (Finset (Fin (d + m)) × (CheckSubset d m → Q) × (CheckSubset d m → State))

/-- Multi-round Silver Platter attack game against SONNI (`Cslib.Crypto.Game`):
in each round (up to `rounds`), the provider samples a fresh uniform verification slot subset
`S ← uniformCheckSubset d m` and generates Step 5 ciphertexts `v ← viewDist S`. The adversary
executes `adv.step st v`; the round passes Step 14 iff
`hash (forgedCheck S) = hash (honestCheck S)`,
in which case the adversary steals `T.card` scalar parameters and continues; otherwise the provider
aborts (`PMF.pure false`). The adversary wins (`PMF.pure true`) upon stealing at least `k`
parameters undetected. -/
noncomputable def silverPlatterGame (d m : ℕ) {View Q D State : Type*} [DecidableEq D]
    (viewDist : CheckSubset d m → PMF View) (honestCheck : CheckSubset d m → Q)
    (hash : Q → D) (adv : SilverPlatterAdversary d m View Q State) :
    ℕ → ℕ → State → Game
  | _, 0, _ => PMF.pure true
  | 0, _ + 1, _ => PMF.pure false
  | r + 1, rem + 1, st =>
      (uniformCheckSubset d m).bind fun S ↦
        (viewDist S).bind fun v ↦
          (adv.step st v).bind fun act ↦
            if hash (act.2.1 S) = hash (honestCheck S) then
              silverPlatterGame d m viewDist honestCheck hash adv r (rem + 1 - act.1.card)
                (act.2.2 S)
            else
              PMF.pure false

@[simp]
theorem silverPlatterGame_zero_rem (d m : ℕ) {View Q D State : Type*} [DecidableEq D]
    (viewDist : CheckSubset d m → PMF View) (honestCheck : CheckSubset d m → Q)
    (hash : Q → D) (adv : SilverPlatterAdversary d m View Q State) (rounds : ℕ) (st : State) :
    silverPlatterGame d m viewDist honestCheck hash adv rounds 0 st = PMF.pure true := by
  cases rounds <;> rfl

@[simp]
theorem silverPlatterGame_zero_rounds (d m : ℕ) {View Q D State : Type*} [DecidableEq D]
    (viewDist : CheckSubset d m → PMF View) (honestCheck : CheckSubset d m → Q)
    (hash : Q → D) (adv : SilverPlatterAdversary d m View Q State) (rem : ℕ) (st : State) :
    silverPlatterGame d m viewDist honestCheck hash adv 0 (rem + 1) st = PMF.pure false := by
  rfl

/-- Unfolding equation for one active round of `silverPlatterGame`. -/
theorem silverPlatterGame_succ_succ (d m : ℕ) {View Q D State : Type*} [DecidableEq D]
    (viewDist : CheckSubset d m → PMF View) (honestCheck : CheckSubset d m → Q)
    (hash : Q → D) (adv : SilverPlatterAdversary d m View Q State) (r rem : ℕ) (st : State) :
    silverPlatterGame d m viewDist honestCheck hash adv (r + 1) (rem + 1) st =
      (uniformCheckSubset d m).bind fun S ↦
        (viewDist S).bind fun v ↦
          (adv.step st v).bind fun act ↦
            if hash (act.2.1 S) = hash (honestCheck S) then
              silverPlatterGame d m viewDist honestCheck hash adv r (rem + 1 - act.1.card)
                (act.2.2 S)
            else
              PMF.pure false := by
  rfl

/-- Explicit hash-collision breaking game extracted from the ideal-FHE SONNI execution: outputs
`true` iff in some round before abort or completion, the adversary produces a genuine hash
collision `act.2.1 S ≠ honestCheck S ∧ hash (act.2.1 S) = hash (honestCheck S)`. -/
noncomputable def silverPlatterHashCollisionGame (d m : ℕ) {View Q D State : Type*}
    [DecidableEq Q] [DecidableEq D]
    (simView : PMF View) (honestCheck : CheckSubset d m → Q)
    (hash : Q → D) (adv : SilverPlatterAdversary d m View Q State) :
    ℕ → ℕ → State → Game
  | _, 0, _ => PMF.pure false
  | 0, _ + 1, _ => PMF.pure false
  | r + 1, rem + 1, st =>
      (uniformCheckSubset d m).bind fun S ↦
        simView.bind fun v ↦
          (adv.step st v).bind fun act ↦
            if hash (act.2.1 S) = hash (honestCheck S) then
              if act.2.1 S ≠ honestCheck S then
                PMF.pure true
              else
                silverPlatterHashCollisionGame d m simView honestCheck hash adv r
                  (rem + 1 - act.1.card) (act.2.2 S)
            else
              PMF.pure false

/-- The combinatorial adaptive smuggling strategy induced by running `adv` on the
permutation-independent simulated ciphertext distribution `simView`. -/
noncomputable def idealSmugglingStrategy {d m : ℕ} {View Q State : Type*}
    (simView : PMF View) (adv : SilverPlatterAdversary d m View Q State) :
    AdaptiveSmugglingStrategy d m State where
  choose st := simView.bind fun v ↦ (adv.step st v).map fun act ↦ (act.1, act.2.2)

/-- Structural hybrid decomposition in the ideal-FHE world: the adversary succeeds in
`silverPlatterGame` with `simView` only by either evading every verification slot (captured by
`adaptiveSmugglingGame`) or triggering a genuine hash collision (captured by
`silverPlatterHashCollisionGame`). -/
theorem silverPlatterIdealFHE_le_adaptive_add_hashCollision {d m : ℕ} {View Q D State : Type*}
    [DecidableEq Q] [DecidableEq D]
    (simView : PMF View) (honestCheck : CheckSubset d m → Q)
    (hash : Q → D) (adv : SilverPlatterAdversary d m View Q State)
    (htamper : ∀ st v act, act ∈ (adv.step st v).support →
      ∀ S : CheckSubset d m, ¬ Disjoint act.1 S.1 → act.2.1 S ≠ honestCheck S)
    (rounds k : ℕ) (st : State) :
    (silverPlatterGame d m (fun _ ↦ simView) honestCheck hash adv rounds k st) true ≤
      (adaptiveSmugglingGame d m (idealSmugglingStrategy simView adv) rounds k st) true +
        (silverPlatterHashCollisionGame d m simView honestCheck hash adv rounds k st) true := by
  induction rounds generalizing k st with
  | zero =>
    cases k with
    | zero =>
      simp [silverPlatterGame, silverPlatterHashCollisionGame]
    | succ k' =>
      simp [silverPlatterGame, silverPlatterHashCollisionGame]
  | succ r ih =>
    cases k with
    | zero =>
      simp [silverPlatterGame, silverPlatterHashCollisionGame]
    | succ k' =>
      -- Rewrite the adaptive smuggling game so `uniformCheckSubset` sits outermost, matching the
      -- ideal-FHE and hash-collision games via `PMF.bind_comm`.
      have hadapt_eq :
          adaptiveSmugglingGame d m (idealSmugglingStrategy simView adv) (r + 1) (k' + 1) st =
            (uniformCheckSubset d m).bind fun S ↦
              simView.bind fun v ↦
                (adv.step st v).bind fun act ↦
                  if Disjoint act.1 S.1 then
                    adaptiveSmugglingGame d m (idealSmugglingStrategy simView adv) r
                      (k' + 1 - act.1.card) (act.2.2 S)
                  else
                    PMF.pure false := by
        rw [adaptiveSmugglingGame_succ_succ]
        have hchoose : (idealSmugglingStrategy simView adv).choose st =
            simView.bind fun v ↦ (adv.step st v).map fun act ↦ (act.1, act.2.2) := rfl
        rw [hchoose, PMF.bind_bind]
        have hmap : ∀ v,
            ((PMF.map (fun act ↦ (act.1, act.2.2)) (adv.step st v)).bind fun act ↦
              (uniformCheckSubset d m).bind fun S ↦
                if Disjoint act.1 S.1 then
                  adaptiveSmugglingGame d m (idealSmugglingStrategy simView adv) r
                    (k' + 1 - act.1.card) (act.2 S)
                else PMF.pure false) =
            (uniformCheckSubset d m).bind fun S ↦
              (adv.step st v).bind fun act ↦
                if Disjoint act.1 S.1 then
                  adaptiveSmugglingGame d m (idealSmugglingStrategy simView adv) r
                    (k' + 1 - act.1.card) (act.2.2 S)
                else PMF.pure false := by
          intro v
          rw [PMF.map, PMF.bind_bind]
          simp only [Function.comp_apply, PMF.pure_bind]
          exact PMF.bind_comm (adv.step st v) (uniformCheckSubset d m) _
        simp_rw [hmap]
        exact PMF.bind_comm simView (uniformCheckSubset d m) _
      rw [hadapt_eq]
      simp only [silverPlatterGame, silverPlatterHashCollisionGame]
      refine Cslib.Probability.PMF.bind_apply_le_add_on_support (uniformCheckSubset d m) true
        (fun S _ ↦ ?_)
      refine Cslib.Probability.PMF.bind_apply_le_add_on_support simView true (fun v _ ↦ ?_)
      refine Cslib.Probability.PMF.bind_apply_le_add_on_support (adv.step st v) true
        (fun act hact ↦ ?_)
      by_cases hhash : hash (act.2.1 S) = hash (honestCheck S)
      · simp only [hhash, ↓reduceIte]
        by_cases hneq : act.2.1 S ≠ honestCheck S
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneq h), PMF.pure_apply_self]
          exact le_trans (PMF.coe_le_one _ true) (le_add_left le_rfl)
        · have hdisj : Disjoint act.1 S.1 := by
            by_contra hndisj
            exact hneq (htamper st v act hact S hndisj)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdisj h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)]
          exact ih (k' + 1 - act.1.card) (act.2.2 S)
      · simp only [hhash, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, zero_le]

/-- **Theorem 1 (`\label{theorem:silverplatter}`, Section 4.4, `main.tex:516-518`)**:
Let `d` be the dimensionality of the client's secret data `x` and `m` be the number of ciphertext
slots dedicated to verification values `y` (with `0 < d + m`). For any adaptive multi-round
colluding `(Server, Client)` adversary `adv` attempting to steal `k` scalar model parameters across
up to `rounds` SONNI transactions:
- if tampering any verification slot alters the quantized check value (`htamper`),
- if the adversary's advantage in distinguishing real FHE ciphertexts `fheView` from
  permutation-independent simulated ciphertexts `simView` is at most `ε₁` (`hFHE`), and
- if the adversary's probability of finding a hash collision in `hash` is at most `ε₂` (`hHash`),

then the probability of successfully performing the Silver Platter attack against SONNI to steal
`k` scalar model parameters is upper bounded by `(d / (d + m)) ^ k + ε₁ + ε₂`. -/
theorem silverPlatter_security_bound {d m : ℕ} (hpos : 0 < d + m)
    {View Q D State : Type*} [DecidableEq Q] [DecidableEq D]
    (fheView : CheckSubset d m → PMF View) (simView : PMF View)
    (honestCheck : CheckSubset d m → Q) (hash : Q → D)
    (adv : SilverPlatterAdversary d m View Q State) (rounds k : ℕ) (st : State)
    {ε₁ ε₂ : ℝ}
    (htamper : ∀ st' v act, act ∈ (adv.step st' v).support →
      ∀ S : CheckSubset d m, ¬ Disjoint act.1 S.1 → act.2.1 S ≠ honestCheck S)
    (hFHE :
      (Game.advantage
        (silverPlatterGame d m fheView honestCheck hash adv rounds k st)
        (silverPlatterGame d m (fun _ ↦ simView) honestCheck hash adv rounds k st) : ℝ) ≤ ε₁)
    (hHash :
      (Game.succProbability
        (silverPlatterHashCollisionGame d m simView honestCheck hash adv rounds k st) : ℝ) ≤ ε₂) :
    (Game.succProbability
      (silverPlatterGame d m fheView honestCheck hash adv rounds k st) : ℝ) ≤
      ((d : ℝ) / (d + m : ℝ)) ^ k + ε₁ + ε₂ := by
  have hhop := Game.coe_succProbability_le_add_of_advantage_le hFHE
  have hideal_enn := silverPlatterIdealFHE_le_adaptive_add_hashCollision
    simView honestCheck hash adv htamper rounds k st
  have hne1 :
      (adaptiveSmugglingGame d m (idealSmugglingStrategy simView adv) rounds k st) true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hne2 :
      (silverPlatterHashCollisionGame d m simView honestCheck hash adv rounds k st) true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hideal_real :
      (Game.succProbability
        (silverPlatterGame d m (fun _ ↦ simView) honestCheck hash adv rounds k st) : ℝ) ≤
        (Game.succProbability
          (adaptiveSmugglingGame d m (idealSmugglingStrategy simView adv) rounds k st) : ℝ) +
        (Game.succProbability
          (silverPlatterHashCollisionGame d m simView honestCheck hash adv rounds k st) : ℝ) := by
    simp only [Game.coe_succProbability]
    rw [← ENNReal.toReal_add hne1 hne2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hideal_enn
  have hcomb := adaptiveSmugglingGame_succProbability_le hpos
    (idealSmugglingStrategy simView adv) rounds k st
  linarith

/-- Multi-round FHE hybrid lemma: if each single round's ciphertext view `fheView S` is within
statistical distance `δ` of the permutation-independent simulator `simView`, then across `rounds`
adaptive rounds the FHE distinguishing advantage is at most `rounds * δ`. -/
theorem silverPlatter_fheAdvantage_le_of_perRound_closeTo {d m : ℕ}
    {View : Type} {Q D State : Type*} [DecidableEq D]
    (fheView : CheckSubset d m → PMF View) (simView : PMF View)
    (honestCheck : CheckSubset d m → Q) (hash : Q → D)
    (adv : SilverPlatterAdversary d m View Q State) {δ : NNReal}
    (hclose : ∀ S : CheckSubset d m, CloseTo (fheView S) simView δ)
    (rounds k : ℕ) (st : State) :
    (Game.advantage
      (silverPlatterGame d m fheView honestCheck hash adv rounds k st)
      (silverPlatterGame d m (fun _ ↦ simView) honestCheck hash adv rounds k st) : ℝ) ≤
      (rounds : ℝ) * (δ : ℝ) := by
  induction rounds generalizing k st with
  | zero =>
    cases k <;> simp [silverPlatterGame]
  | succ r ih =>
    cases k with
    | zero =>
      simp only [silverPlatterGame, Game.advantage_self, NNReal.coe_zero]
      positivity
    | succ k' =>
      simp only [silverPlatterGame]
      refine Game.advantage_bind_le (uniformCheckSubset d m) _ _ (fun S ↦ ?_)
      let contReal : View → Game := fun v ↦
        (adv.step st v).bind fun act ↦
          if hash (act.2.1 S) = hash (honestCheck S) then
            silverPlatterGame d m fheView honestCheck hash adv r (k' + 1 - act.1.card) (act.2.2 S)
          else
            PMF.pure false
      let contSim : View → Game := fun v ↦
        (adv.step st v).bind fun act ↦
          if hash (act.2.1 S) = hash (honestCheck S) then
            silverPlatterGame d m (fun _ ↦ simView) honestCheck hash adv r
              (k' + 1 - act.1.card) (act.2.2 S)
          else
            PMF.pure false
      have htri :
          (Game.advantage ((fheView S).bind contReal) (simView.bind contSim) : ℝ) ≤
            (Game.advantage ((fheView S).bind contReal) (simView.bind contReal) : ℝ) +
            (Game.advantage (simView.bind contReal) (simView.bind contSim) : ℝ) := by
        exact_mod_cast Game.advantage_triangle
          ((fheView S).bind contReal) (simView.bind contReal) (simView.bind contSim)
      have h1 :
          (Game.advantage ((fheView S).bind contReal) (simView.bind contReal) : ℝ) ≤ (δ : ℝ) := by
        exact_mod_cast Game.advantage_bind_le_of_closeTo (hclose S) contReal
      have h2 :
          (Game.advantage (simView.bind contReal) (simView.bind contSim) : ℝ) ≤
            (r : ℝ) * (δ : ℝ) := by
        refine Game.advantage_bind_le simView contReal contSim (fun v ↦ ?_)
        refine Game.advantage_bind_le (adv.step st v) _ _ (fun act ↦ ?_)
        by_cases hhash : hash (act.2.1 S) = hash (honestCheck S)
        · simp only [hhash, ↓reduceIte]
          exact ih (k' + 1 - act.1.card) (act.2.2 S)
        · simp only [hhash, ↓reduceIte, Game.advantage_self, NNReal.coe_zero]
          positivity
      have hcast : ((r + 1 : ℕ) : ℝ) * (δ : ℝ) = (r : ℝ) * (δ : ℝ) + (δ : ℝ) := by
        push_cast
        ring
      linarith

/-- Per-round corollary of Theorem 1: if each round's FHE ciphertext distribution is `δ`-close to a
permutation-independent distribution, then the Silver Platter success probability is bounded by
`(d / (d + m)) ^ k + rounds * δ + ε₂`. -/
theorem silverPlatter_security_bound_of_perRound_closeTo {d m : ℕ} (hpos : 0 < d + m)
    {View : Type} {Q D State : Type*} [DecidableEq Q] [DecidableEq D]
    (fheView : CheckSubset d m → PMF View) (simView : PMF View)
    (honestCheck : CheckSubset d m → Q) (hash : Q → D)
    (adv : SilverPlatterAdversary d m View Q State) (rounds k : ℕ) (st : State)
    {δ : NNReal} {ε₂ : ℝ}
    (htamper : ∀ st' v act, act ∈ (adv.step st' v).support →
      ∀ S : CheckSubset d m, ¬ Disjoint act.1 S.1 → act.2.1 S ≠ honestCheck S)
    (hclose : ∀ S : CheckSubset d m, CloseTo (fheView S) simView δ)
    (hHash :
      (Game.succProbability
        (silverPlatterHashCollisionGame d m simView honestCheck hash adv rounds k st) : ℝ) ≤ ε₂) :
    (Game.succProbability
      (silverPlatterGame d m fheView honestCheck hash adv rounds k st) : ℝ) ≤
      ((d : ℝ) / (d + m : ℝ)) ^ k + (rounds : ℝ) * (δ : ℝ) + ε₂ :=
  silverPlatter_security_bound hpos fheView simView honestCheck hash adv rounds k st htamper
    (silverPlatter_fheAdvantage_le_of_perRound_closeTo fheView simView honestCheck hash adv
      hclose rounds k st)
    hHash

/-! ### Theorem 2: Client Privacy Against Colluding Provider and Server (`main.tex:525-534`) -/

/-- A two-stage colluding `(Provider, Server)` adversary attacking client privacy in SONNI
(Section 4.4, `main.tex:525-534`):
- `stage1`: observes the client's Step 1 ciphertext `enc_c(x[0], ..., x[d-1], 0, ..., 0)` and
  arbitrarily manipulates the protocol messages so the honest client decrypts and quantizes some
  induced function `inducedQ : X → Q` (such as `q(g'(y))`, `q(f'(x))`, or `q(x)`).
- `stage2`: observes ONLY its saved `State` and the single Step 11 hash digest `hash (inducedQ x)`
  sent by the client, and outputs a guess for `target x` (which may represent `x`, `f(x)`, or any
  partial projection of `x` or `f(x)`). -/
structure ClientPrivacyAdversary (X Ct Q D Target State : Type*) where
  /-- Stage 1: observe `enc_c(x)` and induce the client's Step 10–11 quantized vector. -/
  stage1 : Ct → PMF (State × (X → Q))
  /-- Stage 2: observe saved state and Step 11 hash digest `h(q(·))`, then output a guess. -/
  stage2 : State → D → PMF Target

/-- The SONNI client-data stealing game (`Cslib.Crypto.Game`) parameterized by the ciphertext
distribution `ctDist : X → PMF Ct`: the client draws `x ← clientDist`, sends `c ← ctDist x`,
returns only `hash (inducedQ x)`, and the coalition `(P, S)` wins iff its guess equals `target x`.
Setting `ctDist = encClient` gives the real protocol; setting `ctDist = fun _ ↦ dummyEnc` gives
the pure hash-inversion game where `c` carries zero information about `x`. -/
noncomputable def clientStealingGame {X Ct Q D Target State : Type*} [DecidableEq Target]
    (clientDist : PMF X) (ctDist : X → PMF Ct) (hash : Q → D) (target : X → Target)
    (adv : ClientPrivacyAdversary X Ct Q D Target State) : Game :=
  clientDist.bind fun x ↦
    (ctDist x).bind fun c ↦
      (adv.stage1 c).bind fun s1 ↦
        (adv.stage2 s1.1 (hash (s1.2 x))).map fun guess ↦ decide (guess = target x)

/-- **Theorem 2 (Recovery Formulation, Section 4.4, `main.tex:525-528`)**:
Let `encClient` be the client's FHE encryption of `x` and `dummyEnc` be an encryption independent
of `x`. If the colluding `(Provider, Server)` coalition's advantage in distinguishing the real
ciphertext `encClient x` from `dummyEnc` is at most `ε₁` (`hEnc`), and its probability of
recovering `target x` from the Step 11 hash digest `hash (inducedQ x)` alone is at most `ε₂`
(`hHash`), then its probability of stealing `target x` (any amount of `x` or `f(x)`) in SONNI is
upper bounded by `ε₁ + ε₂`. -/
theorem clientPrivacy_stealing_bound {X Ct Q D Target State : Type*} [DecidableEq Target]
    (clientDist : PMF X) (encClient : X → PMF Ct) (dummyEnc : PMF Ct)
    (hash : Q → D) (target : X → Target)
    (adv : ClientPrivacyAdversary X Ct Q D Target State) {ε₁ ε₂ : ℝ}
    (hEnc :
      (Game.advantage
        (clientStealingGame clientDist encClient hash target adv)
        (clientStealingGame clientDist (fun _ ↦ dummyEnc) hash target adv) : ℝ) ≤ ε₁)
    (hHash :
      (Game.succProbability
        (clientStealingGame clientDist (fun _ ↦ dummyEnc) hash target adv) : ℝ) ≤ ε₂) :
    (Game.succProbability
      (clientStealingGame clientDist encClient hash target adv) : ℝ) ≤ ε₁ + ε₂ := by
  have hhop := Game.coe_succProbability_le_add_of_advantage_le hEnc
  linarith

/-- Statistical-hiding corollary of Theorem 2: if every client ciphertext `encClient x` is within
statistical distance `ε₁` of `dummyEnc` (e.g., `ε₁ = 0` for a one-time pad), then `hEnc` holds
automatically and the stealing probability is at most `ε₁ + ε₂`. -/
theorem clientPrivacy_stealing_of_closeTo {X Q D Target State : Type*} {Ct : Type}
    [DecidableEq Target]
    (clientDist : PMF X) (encClient : X → PMF Ct) (dummyEnc : PMF Ct)
    (hash : Q → D) (target : X → Target)
    (adv : ClientPrivacyAdversary X Ct Q D Target State) {ε₁ : NNReal} {ε₂ : ℝ}
    (hclose : ∀ x, CloseTo (encClient x) dummyEnc ε₁)
    (hHash :
      (Game.succProbability
        (clientStealingGame clientDist (fun _ ↦ dummyEnc) hash target adv) : ℝ) ≤ ε₂) :
    (Game.succProbability
      (clientStealingGame clientDist encClient hash target adv) : ℝ) ≤ (ε₁ : ℝ) + ε₂ := by
  refine clientPrivacy_stealing_bound clientDist encClient dummyEnc hash target adv ?_ hHash
  refine Game.advantage_bind_le clientDist _ _ (fun x ↦ ?_)
  exact_mod_cast Game.advantage_bind_le_of_closeTo (hclose x)
    (fun c ↦ (adv.stage1 c).bind fun s1 ↦
      (adv.stage2 s1.1 (hash (s1.2 x))).map fun guess ↦ decide (guess = target x))

/-- Two-stage colluding `(Provider, Server)` distinguishing adversary for the semantic-security
formulation of Theorem 2 (`main.tex:525-534`). -/
structure ClientDistinguishAdversary (X Ct Q D State : Type*) where
  /-- Stage 1: observe Step 1 ciphertext `enc_c(x)` and choose induced quantized evaluation. -/
  stage1 : Ct → PMF (State × (X → Q))
  /-- Stage 2: observe saved state and Step 11 hash digest `h(q(·))`, output distinguishing bit. -/
  stage2 : State → D → Game

/-- Parameterized hybrid game for semantic-security client privacy: encrypts `xCt` in Step 1 and
hashes `inducedQ xHash` in Step 11. -/
noncomputable def clientDistinguishGame {X Ct Q D State : Type*}
    (encClient : X → PMF Ct) (hash : Q → D)
    (adv : ClientDistinguishAdversary X Ct Q D State) (xCt xHash : X) : Game :=
  (encClient xCt).bind fun c ↦
    (adv.stage1 c).bind fun s1 ↦
      adv.stage2 s1.1 (hash (s1.2 xHash))

/-- **Theorem 2 (Semantic Security / Indistinguishability Formulation, Section 4.4,
`main.tex:525-534`)**: For any two client inputs `x₀, x₁ : X`, the advantage of a colluding
`(Provider, Server)` coalition in distinguishing `x₀` from `x₁` during SONNI is at most
`ε₁ + ε₂`, where `ε₁` bounds the encryption distinguishing advantage (Hop 1: changing `enc_c(x₀)`
to `enc_c(x₁)`) and `ε₂` bounds the hash distinguishing advantage (Hop 2: changing `h(q(v(x₀)))`
to `h(q(v(x₁)))`). -/
theorem clientPrivacy_distinguish_bound {X Ct Q D State : Type*}
    (encClient : X → PMF Ct) (hash : Q → D)
    (adv : ClientDistinguishAdversary X Ct Q D State) (x₀ x₁ : X) {ε₁ ε₂ : ℝ}
    (hEnc :
      (Game.advantage
        (clientDistinguishGame encClient hash adv x₀ x₀)
        (clientDistinguishGame encClient hash adv x₁ x₀) : ℝ) ≤ ε₁)
    (hHash :
      (Game.advantage
        (clientDistinguishGame encClient hash adv x₁ x₀)
        (clientDistinguishGame encClient hash adv x₁ x₁) : ℝ) ≤ ε₂) :
    (Game.advantage
      (clientDistinguishGame encClient hash adv x₀ x₀)
      (clientDistinguishGame encClient hash adv x₁ x₁) : ℝ) ≤ ε₁ + ε₂ := by
  have htri :
      (Game.advantage
        (clientDistinguishGame encClient hash adv x₀ x₀)
        (clientDistinguishGame encClient hash adv x₁ x₁) : ℝ) ≤
        (Game.advantage
          (clientDistinguishGame encClient hash adv x₀ x₀)
          (clientDistinguishGame encClient hash adv x₁ x₀) : ℝ) +
        (Game.advantage
          (clientDistinguishGame encClient hash adv x₁ x₀)
          (clientDistinguishGame encClient hash adv x₁ x₁) : ℝ) := by
    exact_mod_cast Game.advantage_triangle
      (clientDistinguishGame encClient hash adv x₀ x₀)
      (clientDistinguishGame encClient hash adv x₁ x₀)
      (clientDistinguishGame encClient hash adv x₁ x₁)
  linarith

/-! ### Non-Degenerate Intended-Domain Witnesses and Sharpness -/

/-- Concrete one-time-pad ciphertext distribution over `Fin n → ZMod q`: masks any plaintext vector
with a uniformly random vector in `Fin n → ZMod q`. -/
noncomputable def zmodOTPEnc (n q : ℕ) [NeZero q] (v : Fin n → ZMod q) : PMF (Fin n → ZMod q) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).map (fun k ↦ v + k)

/-- Perfect hiding of `zmodOTPEnc`: for every plaintext `v`, `zmodOTPEnc n q v` equals the exact
uniform distribution on `Fin n → ZMod q`, independent of `v`. -/
theorem zmodOTPEnc_eq_uniform (n q : ℕ) [NeZero q] (v : Fin n → ZMod q) :
    zmodOTPEnc n q v = Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) :=
  Cslib.Probability.PMF.uniformOfFintype_map_add_left v

/-- Concrete non-degenerate Theorem 1 adversary on `d = 4` client slots, `m = 2` verification slots
(`Fin 6 → ZMod 7`): tampers with slot `0` in every round and returns a distinct check value `1`
whenever slot `0` hits a verification slot `S`. -/
noncomputable def concreteSilverPlatterAdv :
    SilverPlatterAdversary 4 2 (Fin 6 → ZMod 7) (ZMod 7) Unit where
  step _ _ := PMF.pure
    ({(0 : Fin 6)},
     fun S ↦ if (0 : Fin 6) ∈ S.1 then (1 : ZMod 7) else 0,
     fun _ ↦ ())

@[simp]
theorem concreteSilverPlatterAdv_step (u : Unit) (v : Fin 6 → ZMod 7) :
    concreteSilverPlatterAdv.step u v =
      PMF.pure ({(0 : Fin 6)},
        fun S ↦ if (0 : Fin 6) ∈ S.1 then (1 : ZMod 7) else 0,
        fun _ ↦ ()) := by
  rfl

/-- **Joint Non-Vacuity and Exact Tightness Witness for Theorem 1 (`d = 4, m = 2, k = 2, R = 3`)**:
Over the non-degenerate 6-slot vector space `Fin 6 → ZMod 7` with perfectly hiding OTP FHE
(`ε₁ = 0`) and injective hash `id : ZMod 7 → ZMod 7` (`ε₂ = 0`), all hypotheses of
`silverPlatter_security_bound` are jointly satisfied AND the real Silver Platter success
probability equals the exact Theorem 1 upper bound `(4 / (4 + 2)) ^ 2 = 4 / 9`. -/
theorem silverPlatter_witness_nondegenerate :
    let simView := Cslib.Probability.PMF.uniformOfFintype (Fin 6 → ZMod 7)
    let fheView : CheckSubset 4 2 → PMF (Fin 6 → ZMod 7) :=
      fun S ↦ zmodOTPEnc 6 7 (fun i ↦ if i ∈ S.1 then 1 else 0)
    let honestCheck : CheckSubset 4 2 → ZMod 7 := fun _ ↦ 0
    (∀ st' v act, act ∈ (concreteSilverPlatterAdv.step st' v).support →
      ∀ S : CheckSubset 4 2, ¬ Disjoint act.1 S.1 → act.2.1 S ≠ honestCheck S) ∧
    (Game.advantage
      (silverPlatterGame 4 2 fheView honestCheck id concreteSilverPlatterAdv 3 2 ())
      (silverPlatterGame 4 2 (fun _ ↦ simView) honestCheck id concreteSilverPlatterAdv 3 2 ()) :
        ℝ) = 0 ∧
    (Game.succProbability
      (silverPlatterHashCollisionGame 4 2 simView honestCheck id
        concreteSilverPlatterAdv 3 2 ()) : ℝ) = 0 ∧
    (Game.succProbability
      (silverPlatterGame 4 2 fheView honestCheck id concreteSilverPlatterAdv 3 2 ()) : ℝ) =
      ((4 : ℝ) / (4 + 2 : ℝ)) ^ 2 := by
  intro simView fheView honestCheck
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  have hfhe_eq : fheView = fun _ ↦ simView := by
    funext S
    exact zmodOTPEnc_eq_uniform 6 7 _
  have htamper : ∀ st' v act, act ∈ (concreteSilverPlatterAdv.step st' v).support →
      ∀ S : CheckSubset 4 2, ¬ Disjoint act.1 S.1 → act.2.1 S ≠ honestCheck S := by
    intro _ _ act hact S hndisj
    simp only [concreteSilverPlatterAdv, PMF.support_pure, Set.mem_singleton_iff] at hact
    subst hact
    have hmem : (0 : Fin 6) ∈ S.1 := by simpa using hndisj
    simp [honestCheck, hmem, h10]
  have hadv :
      (Game.advantage
        (silverPlatterGame 4 2 fheView honestCheck id concreteSilverPlatterAdv 3 2 ())
        (silverPlatterGame 4 2 (fun _ ↦ simView) honestCheck id concreteSilverPlatterAdv 3 2 ()) :
          ℝ) = 0 := by
    rw [hfhe_eq, Game.advantage_self]
    rfl
  have hcoll_zero : ∀ r k,
      silverPlatterHashCollisionGame 4 2 simView honestCheck id concreteSilverPlatterAdv r k () =
        PMF.pure false := by
    intro r
    induction r with
    | zero =>
      intro k
      cases k <;> rfl
    | succ r' ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [silverPlatterHashCollisionGame, concreteSilverPlatterAdv, id_eq, PMF.pure_bind]
        have hinner : ∀ S : CheckSubset 4 2,
            (if (if (0 : Fin 6) ∈ S.1 then (1 : ZMod 7) else 0) = honestCheck S then
              if (if (0 : Fin 6) ∈ S.1 then (1 : ZMod 7) else 0) ≠ honestCheck S then
                PMF.pure true
              else
                silverPlatterHashCollisionGame 4 2 simView honestCheck id
                  concreteSilverPlatterAdv r' (k' + 1 - ({(0 : Fin 6)} : Finset (Fin 6)).card) ()
            else PMF.pure false) = PMF.pure false := by
          intro S
          by_cases hmem : (0 : Fin 6) ∈ S.1
          · simp [honestCheck, hmem, h10]
          · simp [honestCheck, hmem, ih]
        have hconst : ∀ (α : Type) (μ : PMF α), (μ.bind fun _ ↦ PMF.pure false) = PMF.pure false :=
          fun _ μ ↦ by ext b; simp
        have hstep :
            ((uniformCheckSubset 4 2).bind fun S ↦
              simView.bind fun _ ↦
                if (if (0 : Fin 6) ∈ S.1 then (1 : ZMod 7) else 0) = honestCheck S then
                  if (if (0 : Fin 6) ∈ S.1 then (1 : ZMod 7) else 0) ≠ honestCheck S then
                    PMF.pure true
                  else
                    silverPlatterHashCollisionGame 4 2 simView honestCheck id
                      concreteSilverPlatterAdv r'
                      (k' + 1 - ({(0 : Fin 6)} : Finset (Fin 6)).card) ()
                else PMF.pure false) = PMF.pure false := by
          simp_rw [hinner]
          rw [show (fun _ : CheckSubset 4 2 ↦ simView.bind fun _ ↦ PMF.pure false) =
              fun _ ↦ PMF.pure false from funext fun _ ↦ hconst _ _]
          exact hconst _ _
        exact hstep
  have hcoll_prob :
      (Game.succProbability
        (silverPlatterHashCollisionGame 4 2 simView honestCheck id
          concreteSilverPlatterAdv 3 2 ()) : ℝ) = 0 := by
    rw [hcoll_zero 3 2, Game.coe_succProbability]
    simp
  have hgame_eq_single : ∀ r k,
      silverPlatterGame 4 2 (fun _ ↦ simView) honestCheck id concreteSilverPlatterAdv r k () =
        adaptiveSmugglingGame 4 2 (singleSlotStrategy 4 2 (by omega)) r k () := by
    intro r
    induction r with
    | zero =>
      intro k
      cases k with
      | zero => simp [silverPlatterGame]
      | succ k' => simp [silverPlatterGame]
    | succ r' ih =>
      intro k
      cases k with
      | zero => simp [silverPlatterGame]
      | succ k' =>
        rw [adaptiveSmugglingGame_succ_succ]
        simp only [silverPlatterGame, concreteSilverPlatterAdv,
          singleSlotStrategy_choose, id_eq, PMF.pure_bind]
        congr 1
        funext S
        have hbind_const : ∀ (g : Game), (simView.bind fun _ ↦ g) = g :=
          fun g ↦ by ext b; simp
        rw [hbind_const]
        have h0 : (⟨0, by omega⟩ : Fin 6) = (0 : Fin 6) := rfl
        rw [h0]
        by_cases hmem : (0 : Fin 6) ∈ S.1
        · simp [honestCheck, hmem, h10]
        · simp only [honestCheck, hmem, ↓reduceIte, Finset.disjoint_singleton_left]
          exact ih _
  have hreal_exact :
      (Game.succProbability
        (silverPlatterGame 4 2 fheView honestCheck id concreteSilverPlatterAdv 3 2 ()) : ℝ) =
        ((4 : ℝ) / (4 + 2 : ℝ)) ^ 2 := by
    rw [hfhe_eq, hgame_eq_single 3 2]
    exact singleSlotStrategy_succProbability_eq (d := 4) (m := 2) (by omega) 3 2 (by omega)
  exact ⟨htamper, hadv, hcoll_prob, hreal_exact⟩

/-- **Joint Non-Vacuity Witness for Theorem 2**: Over the non-degenerate 25-element client input
space `Fin 2 → ZMod 5` with OTP encryption (`ε₁ = 0`) and a constant/hiding digest (where the
best hash-inversion probability is `ε₂ = 1 / 25`), all hypotheses of `clientPrivacy_stealing_bound`
hold jointly and yield a concrete security bound `≤ 1 / 25`. -/
theorem clientPrivacy_witness_nondegenerate :
    let X := Fin 2 → ZMod 5
    let clientDist := Cslib.Probability.PMF.uniformOfFintype X
    let encClient : X → PMF X := zmodOTPEnc 2 5
    let dummyEnc : PMF X := Cslib.Probability.PMF.uniformOfFintype X
    let hash : X → Unit := fun _ ↦ ()
    let adv : ClientPrivacyAdversary X X X Unit X Unit :=
      { stage1 := fun _ ↦ PMF.pure ((), id)
        stage2 := fun _ _ ↦ PMF.pure (fun _ ↦ (0 : ZMod 5)) }
    (∀ x, CloseTo (encClient x) dummyEnc 0) ∧
    (Game.succProbability
      (clientStealingGame clientDist (fun _ ↦ dummyEnc) hash id adv) : ℝ) = 1 / 25 ∧
    (Game.succProbability
      (clientStealingGame clientDist encClient hash id adv) : ℝ) ≤ (0 : ℝ) + 1 / 25 := by
  intro X clientDist encClient dummyEnc hash adv
  have hclose : ∀ x : X, CloseTo (encClient x) dummyEnc 0 := by
    intro x
    change CloseTo (zmodOTPEnc 2 5 x) dummyEnc 0
    rw [zmodOTPEnc_eq_uniform]
    exact CloseTo.refl _
  have hhash_eq :
      (Game.succProbability
        (clientStealingGame clientDist (fun _ ↦ dummyEnc) hash id adv) : ℝ) = 1 / 25 := by
    have hgame :
        clientStealingGame clientDist (fun _ ↦ dummyEnc) hash id adv =
          clientDist.map (fun x : X ↦ decide ((fun _ : Fin 2 ↦ (0 : ZMod 5)) = x)) := by
      simp only [clientStealingGame, adv, id_eq, PMF.map, PMF.pure_bind]
      congr 1
      funext x
      ext b
      simp
    rw [hgame, Game.coe_succProbability]
    have happly :
        (clientDist.map (fun x : X ↦ decide ((fun _ : Fin 2 ↦ (0 : ZMod 5)) = x))) true =
          clientDist.toOuterMeasure {x : X | (fun _ : Fin 2 ↦ (0 : ZMod 5)) = x} := by
      rw [PMF.map_apply, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      congr 1
      funext x
      by_cases hx : (fun _ : Fin 2 ↦ (0 : ZMod 5)) = x
      · simp [hx]
      · simp [hx]
    rw [happly, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hfilter :
        (Finset.univ.filter (fun x : X ↦ (fun _ : Fin 2 ↦ (0 : ZMod 5)) = x)).card = 1 := by
      have hset :
          Finset.univ.filter (fun x : X ↦ (fun _ : Fin 2 ↦ (0 : ZMod 5)) = x) =
            {fun _ : Fin 2 ↦ (0 : ZMod 5)} := by
        ext x
        simp [eq_comm]
      rw [hset, Finset.card_singleton]
    have hcard : Fintype.card X = 25 := by
      simp [X]
    simp only [Set.mem_ofPred_eq]
    rw [hfilter, hcard]
    norm_num
  have hbound := clientPrivacy_stealing_of_closeTo clientDist encClient dummyEnc hash id adv
    hclose (le_of_eq hhash_eq)
  exact ⟨hclose, hhash_eq, by simpa using hbound⟩

end Papers.arxiv_2504_18974
