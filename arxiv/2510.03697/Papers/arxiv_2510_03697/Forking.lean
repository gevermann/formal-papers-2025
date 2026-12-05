module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, Paolo Serafino, "A
   Time-Bound Signature Scheme for Blockchains", arXiv:2510.03697v1,
   https://arxiv.org/abs/2510.03697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03697.Defs
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature
public import CslibFrontier.Probability.Forking
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signing-Oracle Simulation, Time-Bound Forking Lemma, and Concrete Extraction

Formalizes Sections 4.5.1–4.5.3 and the algebraic extraction step of Section 4.5.4
(`main.tex:272-399`) of Benjamin Marsh and Paolo Serafino, *"A Time-Bound Signature Scheme for
Blockchains"* (`arXiv:2510.03697`).

## Main definitions

* `Papers.arxiv_2510_03697.tbRomScheme`: typed TB-Sig scheme in `ROMSignature.Scheme`
  (`sec:EUF-CMA-game`, `main.tex:272-311`).
* `Papers.arxiv_2510_03697.tbSignSim`, `Papers.arxiv_2510_03697.tbRealTranscript`:
  Algorithm 1 witness-free signing-oracle simulator (`alg:signsim`, `main.tex:317-333`).
* `Papers.arxiv_2510_03697.tbGuessingForger`: 1-query, 0-signing-query forger refuting the
  literal unadjusted lower bound $\ge \varepsilon^2 / (q_H + q_S + 1)$ of Lemma 1.
* `Papers.arxiv_2510_03697.tbRomReduction`: concrete Fiat–Shamir forking reduction from a
  typed TB-Sig forger to discrete logarithm extraction.

## Main results

* `Papers.arxiv_2510_03697.tbRomScheme_correctOn`: completeness of `tbRomScheme` for all
  non-expired message-expiry pairs `tcStar ≤ te`.
* `Papers.arxiv_2510_03697.tbSignSim_accepts`,
  `Papers.arxiv_2510_03697.tbSignSim_eq_real_transcript`: Algorithm 1 produces valid
  transcripts distributed identically to real TB-Sig signing (`main.tex:328-333`).
* `Papers.arxiv_2510_03697.forking_literal_bound_false`,
  `Papers.arxiv_2510_03697.tbRom_literal_forking_bound_false`: counterexamples showing the
  literal unadjusted lower bound $\ge \varepsilon^2 / (q_H + q_S + 1)$ in Lemma 1 (`lem:tbFork`)
  fails without subtracting the challenge-collision term $\varepsilon / \lvert H \rvert$.
* `Papers.arxiv_2510_03697.timeBound_forking_lemma_abstract`,
  `Papers.arxiv_2510_03697.tbRom_eufCma_bound`: sharp repaired Time-Bound Forking Lemma and
  concrete EUF-CMA reduction bound (`lem:tbFork`, `main.tex:336-373`).
* `Papers.arxiv_2510_03697.tbExtract_eq_secret`: discrete-logarithm extraction
  $s = (z_1 - z_2) / (c_1 - c_2)$ from two forked TB-Sig transcripts (`main.tex:389-390`).
-/

public section

namespace Papers.arxiv_2510_03697

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Crypto.Protocols.ROMSignature Cslib.OracleComp Cslib.Probability
open scoped NNReal ENNReal

/-! ### Typed TB-Sig scheme in the random-oracle EUF-CMA game (`sec:EUF-CMA-game`) -/

section TypedScheme

variable {q : ℕ} [Fact q.Prime] {G Msg C : Type} [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G]

/-- The typed time-bound Schnorr signature scheme in `ROMSignature.Scheme`
(`sec:EUF-CMA-game`, `main.tex:272-311`). Signing queries receive `(m, t_e)` and fix the
time-check flag to `true` (`main.tex:284-285`), hashing `(R, Y, m, t_e, true)` and returning
`⟨R, z, t_e⟩`. Verification at experiment height `tcStar` hashes
`(R, Y, m, σ.expiry, timeCheck tcStar σ.expiry)` and checks `σ.expiry = t_e` together with the
Schnorr equation. -/
noncomputable def tbRomScheme (g : G) (ι : C ↪ ZMod q) (tcStar : ℕ) :
    ROMSignature.Scheme G (ZMod q × G) (Msg × ℕ) (TBSignature G q)
      (TBChallengeInput G Msg) C where
  keyGen := (schnorrKeyGen g).map fun key => (key.2, key)
  SignCoins := G × (schnorr ι g).State
  signCoins sk _ := (schnorr ι g).commit sk.1 sk.2
  sign sk mt coins :=
    (fun c => ⟨coins.1, (schnorr ι g).respond sk.1 sk.2 coins.2 c, mt.2⟩) <$>
      OracleComp.query (spec := fun _ : TBChallengeInput G Msg => C)
        ⟨coins.1, sk.2, mt.1, mt.2, true⟩
  verify Y mt σ :=
    (fun c => decide (σ.expiry = mt.2) && (schnorr ι g).verify Y σ.commitment c σ.response) <$>
      OracleComp.query (spec := fun _ : TBChallengeInput G Msg => C)
        ⟨σ.commitment, Y, mt.1, σ.expiry, timeCheck tcStar σ.expiry⟩

/-- **Correctness of `tbRomScheme`** for all non-expired message-expiry pairs `tcStar ≤ mt.2`:
every honest signature produced by `tbRomScheme` verifies in the shared random oracle. -/
theorem tbRomScheme_correctOn [DecidableEq Msg] [Fintype C] [Nonempty C]
    (g : G) (ι : C ↪ ZMod q) (tcStar : ℕ) :
    (tbRomScheme (Msg := Msg) g ι tcStar).CorrectOn (fun mt => tcStar ≤ mt.2) := by
  intro _ hkeys mt hmt coins hcoins _ _ hsigned _ hverified
  obtain ⟨key, hkey, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  simp only [tbRomScheme, interpret_map, interpret_query, StateT.run_map,
    PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hsigned hverified
  obtain ⟨r, hr, rfl⟩ := hsigned
  obtain ⟨r', hr', rfl⟩ := hverified
  dsimp only at hr' ⊢
  rw [timeCheck_of_le hmt] at hr'
  change r' ∈ (oracle C ⟨coins.1, key.2, mt.1, mt.2, true⟩ r.2).support at hr'
  rw [oracle, memoize_of_some _ _ _ _ (lookup_of_mem_support_oracle hr),
    PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hr'
  subst hr'
  have hacc : (schnorr ι g).Accepts key.2 coins.1 r.1
      ((schnorr ι g).respond key.1 key.2 coins.2 r.1) :=
    schnorr_complete.accepts_of_mem_support_commit (mem_support_schnorrKeyGen hkey) hcoins r.1
  simp only [SigmaProtocol.Accepts] at hacc
  simp [hacc]

end TypedScheme

/-! ### Algorithm 1: Signing-oracle simulation (`alg:signsim`, `main.tex:317-333`) -/

section SigningSim

variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
  [Fintype C] [Nonempty C]

/-- **Algorithm 1 (`alg:signsim`, `main.tex:317-326`)**: signing-oracle simulator
$\mathcal{S}.\mathsf{Sign}(m, t_e)$ without knowledge of the secret key $s$. It draws uniform
$c \leftarrow C$ and $z \leftarrow \mathbb{Z}_q$, sets $R = z \cdot g - \iota(c) \cdot Y$, and
returns the signature $\sigma = (R, z, t_e)$ together with the programmed challenge $c$ for
$H(R, Y, m, t_e, 1) := c$. -/
noncomputable def tbSignSim (g : G) (ι : C ↪ ZMod q) (Y : G) (te : ℕ) :
    PMF (TBSignature G q × C) := do
  let c ← PMF.uniformOfFintype C
  let z ← PMF.uniformOfFintype (ZMod q)
  return (⟨z • g - ι c • Y, z, te⟩, c)

/-- Honest `(σ, c)` transcript distribution of TB-Sig for a secret key `s` (`Y = s • g`) under
a fresh uniform random-oracle challenge `c`. -/
noncomputable def tbRealTranscript (g : G) (ι : C ↪ ZMod q) (s : ZMod q) (te : ℕ) :
    PMF (TBSignature G q × C) := do
  let c ← PMF.uniformOfFintype C
  let k ← PMF.uniformOfFintype (ZMod q)
  return (⟨k • g, k + ι c * s, te⟩, c)

/-- **Algorithm 1 verification (`main.tex:328-330`)**: every simulated `(σ, c)` in the support
of `tbSignSim` satisfies the Schnorr verification equation `σ.response • g = σ.commitment +
ι c • Y` and commits to the requested expiry `σ.expiry = te`. -/
theorem tbSignSim_accepts (g : G) (ι : C ↪ ZMod q) (Y : G) (te : ℕ)
    {p : TBSignature G q × C} (hp : p ∈ (tbSignSim g ι Y te).support) :
    p.1.response • g = p.1.commitment + ι p.2 • Y ∧ p.1.expiry = te := by
  simp only [tbSignSim, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  obtain ⟨c, -, z, -, rfl⟩ := hp
  exact ⟨(sub_add_cancel (z • g) (ι c • Y)).symm, rfl⟩

/-- **Algorithm 1 perfect simulation (`main.tex:330-333`)**: for any key pair `(s, Y)` with
`Y = s • g`, the simulated transcript distribution `tbSignSim g ι Y te` is identical to the
real honest transcript distribution `tbRealTranscript g ι s te` (via `schnorr_specialHVZK`). -/
theorem tbSignSim_eq_real_transcript (g : G) (ι : C ↪ ZMod q) (s : ZMod q) (te : ℕ) :
    tbSignSim g ι (s • g) te = tbRealTranscript g ι s te := by
  classical
  have hconv := (schnorr_specialHVZK (ι := ι) (g := g)).conversation_eq (x := s) (y := s • g) rfl
  have hmap := congrArg (PMF.map fun (tcz : G × C × ZMod q) =>
    ((⟨tcz.1, tcz.2.2, te⟩ : TBSignature G q), tcz.2.1)) hconv
  have hlhs : (PMF.map (fun (tcz : G × C × ZMod q) =>
      ((⟨tcz.1, tcz.2.2, te⟩ : TBSignature G q), tcz.2.1))
      ((schnorr ι g).conversation s (s • g))) = tbRealTranscript g ι s te := by
    rw [SigmaProtocol.conversation_eq_bind_transcript]
    simp only [tbRealTranscript, schnorr, linear_transcript, LinearMap.toSpanSingleton_apply,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      Function.comp_apply, PMF.pure_map, smul_eq_mul]
  have hrhs : (PMF.map (fun (tcz : G × C × ZMod q) =>
      ((⟨tcz.1, tcz.2.2, te⟩ : TBSignature G q), tcz.2.1))
      (do
        let c ← PMF.uniformOfFintype C
        let tz ← linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id ι (s • g) c
        return (tz.1, c, tz.2))) = tbSignSim g ι (s • g) te := by
    simp only [tbSignSim, linearSimulate, LinearMap.toSpanSingleton_apply, id_eq,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      Function.comp_apply, PMF.pure_map]
  rw [← hrhs, ← hlhs, hmap]

end SigningSim

/-! ### Lemma 1 (`lem:tbFork`): Case-1 counterexamples & sharp repaired bound -/

/-- **Case-1 counterexample to Lemma 1's literal unadjusted bound (abstract level,
`main.tex:336-373`)**: for any query count `q ≥ 1` and any finite challenge space `H` of size
`≥ 2`, there exists an algorithm whose single-run acceptance probability is
`ε = 1 / Fintype.card H > 0` while its forking probability `Forking.fork` is literally `0`,
strictly violating `Pr[fork] ≥ ε² / q` unless the challenge-collision term `-ε / |H|` is
subtracted. -/
theorem forking_literal_bound_false {H : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    (hcard : 2 ≤ Fintype.card H) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (A : Unit → (Fin q → H) → Option (Fin q) × H),
      0 < (Probability.Forking.accept (PMF.pure ()) A true).toReal ∧
      ((Probability.Forking.fork (PMF.pure ()) A).map Option.isSome true).toReal = 0 ∧
      ((Probability.Forking.fork (PMF.pure ()) A).map Option.isSome true).toReal <
        (Probability.Forking.accept (PMF.pure ()) A true).toReal ^ 2 / q := by
  let c₀ : H := Classical.arbitrary H
  let j₀ : Fin q := ⟨0, hq⟩
  let A : Unit → (Fin q → H) → Option (Fin q) × H :=
    fun _ h => (if h j₀ = c₀ then some j₀ else none, h j₀)
  have hacc_eq : Probability.Forking.accept (PMF.pure ()) A true =
      (Fintype.card H : ℝ≥0∞)⁻¹ := by
    simp only [Probability.Forking.accept, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind]
    have hmap : ((PMF.uniformOfFintype (Fin q → H)).bind fun h =>
        PMF.pure (A () h).1.isSome) =
        ((PMF.uniformOfFintype (Fin q → H)).map fun h => h j₀).map
          (fun c => decide (c = c₀)) := by
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      congr 1
      funext h
      by_cases hc : h j₀ = c₀ <;> simp [A, hc]
    have hpi : PMF.uniformOfFintype (Fin q → H) =
        Cslib.Probability.PMF.pi (fun _ : Fin q => PMF.uniformOfFintype H) :=
      Cslib.Probability.PMF.pi_uniformOfFintype.symm
    rw [hmap, hpi, Cslib.Probability.PMF.pi_map_eval]
    rw [PMF.map_apply, tsum_eq_single c₀]
    · simp [PMF.uniformOfFintype_apply]
    · intro c hc
      simp [hc]
  have hacc_pos : 0 < (Probability.Forking.accept (PMF.pure ()) A true).toReal := by
    rw [hacc_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hcpos : (0 : ℝ) < Fintype.card H := by exact_mod_cast (by omega : 0 < Fintype.card H)
    positivity
  have hfork_zero : ((Probability.Forking.fork (PMF.pure ()) A).map Option.isSome true).toReal =
      0 := by
    have hzero : (Probability.Forking.fork (PMF.pure ()) A).map Option.isSome true = 0 := by
      rw [PMF.apply_eq_zero_iff]
      intro hmem
      obtain ⟨r, hr, htrue⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      simp only [Probability.Forking.fork, Probability.Forking.onTapes,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨h, -, h', -, rfl⟩ := hr
      by_cases h1 : h j₀ = c₀
      · simp only [A, h1, ↓reduceIte] at htrue
        by_cases h2 : h' j₀ = c₀
        · simp only [Probability.Forking.splice, lt_self_iff_false, ↓reduceIte, h2,
            Option.isSome_ite] at htrue
          exact htrue.2 rfl
        · have hsp : Probability.Forking.splice j₀ h h' j₀ = h' j₀ := by
            simp [Probability.Forking.splice]
          simp [hsp, h2] at htrue
      · simp [A, h1] at htrue
    rw [hzero, ENNReal.toReal_zero]
  refine ⟨A, hacc_pos, hfork_zero, ?_⟩
  rw [hfork_zero]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  positivity

/-- Concrete 1-query, 0-signing-query constant-output guessing forger against `tbRomScheme`:
queries the random oracle once at `(0, Y, m₀, 0, true)` and outputs `((m₀, 0), ⟨0, 1, 0⟩)`. -/
noncomputable def tbGuessingForger {q : ℕ} {G Msg C : Type} [AddCommGroup G] (m₀ : Msg) :
    Forger G (Msg × ℕ) (TBSignature G q) (TBChallengeInput G Msg) C where
  Coins := Unit
  coins := PMF.pure ()
  forge Y _ :=
    (fun _ => ((m₀, 0), (⟨0, 1, 0⟩ : TBSignature G q))) <$>
      OracleComp.query (spec := ForgerSpec (Msg × ℕ) (TBChallengeInput G Msg)
        (TBSignature G q) C) (Sum.inr ⟨0, Y, m₀, 0, true⟩)

/-- `tbGuessingForger` makes `0` signing queries and at most `1` random-oracle query. -/
theorem callBounded_tbGuessingForger {q : ℕ} {G Msg C : Type} [AddCommGroup G] (m₀ : Msg) :
    (tbGuessingForger (q := q) (G := G) (C := C) m₀).CallBounded 0 1 := by
  intro Y _
  refine ⟨?_, ?_⟩
  · change IsCostBounded signingCost ((fun _ => ((m₀, 0), (⟨0, 1, 0⟩ : TBSignature G q))) <$>
      OracleComp.query (spec := ForgerSpec (Msg × ℕ) (TBChallengeInput G Msg)
        (TBSignature G q) C) (Sum.inr ⟨0, Y, m₀, 0, true⟩)) 0
    rw [isCostBounded_map_iff]
    exact IsCostBounded.query (cost := signingCost) _
  · change IsCostBounded hashCost ((fun _ => ((m₀, 0), (⟨0, 1, 0⟩ : TBSignature G q))) <$>
      OracleComp.query (spec := ForgerSpec (Msg × ℕ) (TBChallengeInput G Msg)
        (TBSignature G q) C) (Sum.inr ⟨0, Y, m₀, 0, true⟩)) 1
    rw [isCostBounded_map_iff]
    exact IsCostBounded.query (cost := hashCost) _

/-- **Case-1 counterexample to Lemma 1's literal unadjusted bound (concrete TB-Sig EUF-CMA
level, `main.tex:336-373`)**: over *any* prime-order group `G` (`g ≠ 0`), any message `m₀`,
and any challenge embedding `ι : C ↪ ZMod q` whose image contains `1`, the 1-query,
0-signing-query forger `tbGuessingForger m₀` has strictly positive EUF-CMA forgery probability
`ε > 0` (hence `ε² / (q_H + q_S + 1) > 0`), yet **no** pair of accepting transcripts
`(0, c₁, 1, 0)` and `(0, c₂, 1, 0)` with `c₁ ≠ c₂` exists for any key `Y = s • g`, so
any rewinding/forking algorithm outputting two transcripts of `tbGuessingForger` succeeds with
probability `0 < ε² / (1 + 0 + 1)`. -/
theorem tbRom_literal_forking_bound_false {q : ℕ} [Fact q.Prime] {G Msg C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype C] [Nonempty C] {g : G} (hg : g ≠ 0) (ι : C ↪ ZMod q)
    (m₀ : Msg) (hc₁ : ∃ c₁ : C, ι c₁ = 1) :
    let A := tbGuessingForger (q := q) (G := G) (C := C) m₀
    A.CallBounded 0 1 ∧
      (0 < (Game.succProbability (eufCmaGame (tbRomScheme g ι 0) A) : ℝ) ^ 2 / (1 + 0 + 1)) ∧
      (∀ (s : ZMod q) (c₁ c₂ : C),
        (schnorr ι g).Accepts (s • g) 0 c₁ 1 →
        (schnorr ι g).Accepts (s • g) 0 c₂ 1 →
        c₁ = c₂) := by
  refine ⟨callBounded_tbGuessingForger m₀, ?_, ?_⟩
  · obtain ⟨c₁, hc₁⟩ := hc₁
    have hpos : (0 : ℝ≥0∞) < eufCmaGame (tbRomScheme g ι 0) (tbGuessingForger m₀) true := by
      rw [pos_iff_ne_zero, ← PMF.mem_support_iff]
      simp only [eufCmaGame, tbRomScheme, tbGuessingForger, schnorrKeyGen,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind,
        PMF.mem_support_bind_iff, Function.comp_apply]
      refine ⟨(1 : ZMod q), PMF.mem_support_uniformOfFintype _, ?_⟩
      simp only [interpret_map, interpret_query, StateT.run_map, handler, oracle,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      refine ⟨(((m₀, 0), ⟨0, 1, 0⟩), ([(⟨0, (1 : ZMod q) • g, m₀, 0, true⟩, c₁)], [])), ?_, ?_⟩
      · simp only [PMF.monad_map_eq_map, PMF.mem_support_map_iff]
        refine ⟨(c₁, ([(⟨0, (1 : ZMod q) • g, m₀, 0, true⟩, c₁)], [])), ?_, rfl⟩
        simp only [StateT.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
        refine ⟨(c₁, [(⟨0, (1 : ZMod q) • g, m₀, 0, true⟩, c₁)]), ?_, rfl⟩
        change (c₁, [(TBChallengeInput.mk 0 ((1 : ZMod q) • g) m₀ 0 true, c₁)]) ∈
          (memoize (fun _ => PMF.uniformOfFintype C)
            (TBChallengeInput.mk 0 ((1 : ZMod q) • g) m₀ 0 true) []).support
        rw [memoize_of_none _ _ _ rfl]
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff]
        exact ⟨c₁, PMF.mem_support_uniformOfFintype _, rfl⟩
      · simp only [PMF.monad_map_eq_map, PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
        refine ⟨(true, [(TBChallengeInput.mk 0 ((1 : ZMod q) • g) m₀ 0 true, c₁)]), ?_, ?_⟩
        · refine ⟨(c₁, [(TBChallengeInput.mk 0 ((1 : ZMod q) • g) m₀ 0 true, c₁)]), ?_, ?_⟩
          · change (c₁, [(TBChallengeInput.mk 0 ((1 : ZMod q) • g) m₀ 0 true, c₁)]) ∈
              (memoize (fun _ => PMF.uniformOfFintype C)
                (TBChallengeInput.mk 0 ((1 : ZMod q) • g) m₀ 0 (timeCheck 0 0))
                [(TBChallengeInput.mk 0 ((1 : ZMod q) • g) m₀ 0 true, c₁)]).support
            rw [timeCheck_self, memoize_of_some _ _ _ c₁ (by simp [List.lookup])]
            simp
          · simp only [Prod.mk.injEq, and_true]
            have hacc : (schnorr ι g).Accepts g 0 c₁ 1 := by
              rw [schnorr_accepts_iff, hc₁, zero_add, one_smul]
            simp only [SigmaProtocol.Accepts] at hacc
            simp [one_smul, hacc]
        · simp
    have hreal_pos : (0 : ℝ) <
        (Game.succProbability (eufCmaGame (tbRomScheme g ι 0) (tbGuessingForger m₀)) : ℝ) := by
      simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
      exact ENNReal.toReal_pos (ne_of_gt hpos) (PMF.apply_ne_top _ _)
    positivity
  · intro s c₁ c₂ h₁ h₂
    rw [schnorr_accepts_iff, zero_add, one_smul, smul_smul] at h₁ h₂
    have hsub : (ι c₁ * s - ι c₂ * s) • g = 0 := by
      rw [sub_smul, ← h₁, ← h₂, sub_self]
    have hmul : (ι c₁ - ι c₂) * s = 0 := by
      rw [sub_mul]
      exact (smul_eq_zero.mp hsub).resolve_right hg
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, mul_zero, zero_smul] at h₁
      exact hg h₁
    exact ι.injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs))

/-- **Sharp Repaired Time-Bound Forking Lemma (abstract Bellare–Neven form, `lem:tbFork`,
`main.tex:336-373`)**: for any algorithm making `qH` random-oracle queries and `qS`
signing queries (so `qH + 1 ≤ qH + qS + 1` oracle positions), the forking probability
`frk` satisfies
$$\frac{\varepsilon^2}{q_H + q_S + 1} - \frac{\varepsilon}{\lvert H \rvert} \le
  \frac{\varepsilon^2}{q_H + 1} - \frac{\varepsilon}{\lvert H \rvert} \le \mathrm{frk}.$$ -/
theorem timeBound_forking_lemma_abstract {S H β : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    (qH qS : ℕ) (first : PMF S)
    (A : S → (Fin (qH + 1) → H) → Option (Fin (qH + 1)) × β) :
    (Probability.Forking.accept first A true).toReal ^ 2 / (qH + qS + 1 : ℕ) -
        (Probability.Forking.accept first A true).toReal / Fintype.card H ≤
      ((Probability.Forking.fork first A).map Option.isSome true).toReal := by
  have hbn := Probability.Forking.sq_div_sub_le_fork first A
  have hle : (Probability.Forking.accept first A true).toReal ^ 2 / (qH + qS + 1 : ℕ) ≤
      (Probability.Forking.accept first A true).toReal ^ 2 / (qH + 1 : ℕ) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact_mod_cast (show qH + 1 ≤ qH + qS + 1 by omega)
  linarith

/-! ### Concrete TB-Sig EUF-CMA reduction bound (`lem:tbFork` + `FiatShamir`) -/

section ConcreteBound

variable {q : ℕ} {G Msg C : Type}

/-- Embedding `((m, te, b), R) ↦ ⟨R, Y, m, te, b⟩` for a fixed public key `Y`, connecting
`tbRomScheme` directly to `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir`. -/
def tbFullHashEmbed (Y : G) : ((Msg × ℕ × Bool) × G) ↪ TBChallengeInput G Msg where
  toFun p := ⟨p.2, Y, p.1.1, p.1.2.1, p.1.2.2⟩
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨⟨m₁, te₁, b₁⟩, R₁⟩
    rcases p₂ with ⟨⟨m₂, te₂, b₂⟩, R₂⟩
    have hR := congrArg TBChallengeInput.commitment h
    have hm := congrArg TBChallengeInput.message h
    have hte := congrArg TBChallengeInput.expiry h
    have hb := congrArg TBChallengeInput.timeValid h
    dsimp only at hR hm hte hb
    subst hR hm hte hb
    rfl

/-- Adapt a `tbRomScheme` forger to a `fiatShamir` forger on messages `Msg × ℕ × Bool`,
tagging signing queries with `timeValid = true` and final verification with
`timeCheck tcStar σ.expiry`. -/
def tbToFiatShamirForger (tcStar : ℕ)
    (A : Forger G (Msg × ℕ) (TBSignature G q) (TBChallengeInput G Msg) C) :
    Forger G (Msg × ℕ × Bool) (G × ZMod q) (TBChallengeInput G Msg) C where
  Coins := A.Coins
  coins := A.coins
  forge Y coins :=
    (fun out : (Msg × ℕ) × TBSignature G q =>
      ((out.1.1, out.2.expiry, timeCheck tcStar out.2.expiry),
        (out.2.commitment, out.2.response))) <$>
    OracleComp.interpret (sumHandler
      (fun mt : Msg × ℕ => (fun rz : G × ZMod q => (⟨rz.1, rz.2, mt.2⟩ : TBSignature G q)) <$>
        OracleComp.query (spec := ForgerSpec (Msg × ℕ × Bool) (TBChallengeInput G Msg)
          (G × ZMod q) C) (Sum.inl (mt.1, mt.2, true)))
      (fun qry : TBChallengeInput G Msg =>
        OracleComp.query (spec := ForgerSpec (Msg × ℕ × Bool)
          (TBChallengeInput G Msg) (G × ZMod q) C) (Sum.inr qry)))
      (A.forge Y coins)

/-- `tbToFiatShamirForger` preserves both signing and random-oracle query budgets. -/
theorem callBounded_tbToFiatShamirForger (tcStar : ℕ)
    (A : Forger G (Msg × ℕ) (TBSignature G q) (TBChallengeInput G Msg) C) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (tbToFiatShamirForger tcStar A).CallBounded Qs Qro := by
  intro Y coins
  have hroute (cost : (Msg × ℕ × Bool) ⊕ TBChallengeInput G Msg → ℕ)
      (cost' : (Msg × ℕ) ⊕ TBChallengeInput G Msg → ℕ)
      (hl : ∀ mt, cost (Sum.inl (mt.1, mt.2, true)) = cost' (Sum.inl mt))
      (hr : ∀ qry, cost (Sum.inr qry) = cost' (Sum.inr qry))
      (req : (Msg × ℕ) ⊕ TBChallengeInput G Msg) :
      IsCostBounded cost (sumHandler
        (fun mt : Msg × ℕ => (fun rz : G × ZMod q => (⟨rz.1, rz.2, mt.2⟩ : TBSignature G q)) <$>
          OracleComp.query (spec := ForgerSpec (Msg × ℕ × Bool) (TBChallengeInput G Msg)
            (G × ZMod q) C) (Sum.inl (mt.1, mt.2, true)))
        (fun qry : TBChallengeInput G Msg =>
          OracleComp.query (spec := ForgerSpec (Msg × ℕ × Bool)
            (TBChallengeInput G Msg) (G × ZMod q) C) (Sum.inr qry)) req) (cost' req) := by
    cases req with
    | inl mt =>
      dsimp only [sumHandler]
      rw [isCostBounded_map_iff, ← hl mt]
      exact IsCostBounded.query (cost := cost) (Sum.inl (mt.1, mt.2, true))
    | inr qry =>
      dsimp only [sumHandler]
      rw [← hr qry]
      exact IsCostBounded.query (cost := cost) (Sum.inr qry)
  exact ⟨(isCostBounded_map_iff _ _ _).mpr
      (IsCostBounded.interpret (hroute signingCost signingCost (fun _ => rfl) (fun _ => rfl))
        (hA Y coins).1),
    (isCostBounded_map_iff _ _ _).mpr
      (IsCostBounded.interpret (hroute hashCost hashCost (fun _ => rfl) (fun _ => rfl))
        (hA Y coins).2)⟩

variable [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]

/-- One-way discrete-logarithm reduction built from a typed `tbRomScheme` forger via
`FiatShamir.reduction`. -/
noncomputable def tbRomReduction [DecidableEq G] [DecidableEq Msg] [Fintype C] [Nonempty C]
    [DecidableEq C] (g : G) (ι : C ↪ ZMod q) (tcStar : ℕ)
    (A : Forger G (Msg × ℕ) (TBSignature G q) (TBChallengeInput G Msg) C)
    (Qs Qro : ℕ) (Y : G) : PMF (ZMod q) :=
  FiatShamir.reduction (tbFullHashEmbed Y) (schnorr ι g)
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id ι)
    (linearExtract ι) 0 (tbToFiatShamirForger tcStar A) Qs Qro Y

/-- Fixed-key comparison: for any fixed key pair `(s, Y)` with `Y = s • g`, winning
`tbRomScheme` occurs at most as often as winning `fiatShamir (tbFullHashEmbed Y)` with the
adapted forger `tbToFiatShamirForger`. -/
private theorem tbRom_fixedKey_le_fiatShamir [DecidableEq G] [DecidableEq Msg]
    [Fintype C] [Nonempty C] (g : G) (ι : C ↪ ZMod q) (tcStar : ℕ)
    (A : Forger G (Msg × ℕ) (TBSignature G q) (TBChallengeInput G Msg) C)
    (s : ZMod q) :
    let Y := s • g
    (A.coins.bind fun coins =>
      ((OracleComp.interpret (handler (tbRomScheme g ι tcStar) (s, Y))
        (A.forge Y coins)).run ([], [])).bind fun forged =>
        ((OracleComp.interpret (oracle C)
          ((tbRomScheme g ι tcStar).verify Y forged.1.1 forged.1.2)).run forged.2.1).map
            fun verified => verified.1 && !(forged.2.2.contains forged.1.1)) true ≤
    eufCmaGame (fiatShamir (tbFullHashEmbed Y) (schnorr ι g) (PMF.pure (s, Y)))
      (tbToFiatShamirForger tcStar A) true := by
  intro Y
  simp only [eufCmaGame, fiatShamir, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.pure_map, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun coins _ => ?_
  have hsim :
      ((OracleComp.interpret (handler (tbRomScheme g ι tcStar) (s, Y))
          (A.forge Y coins)).run ([], [])).map
        (fun x => (((x.1.1.1, x.1.2.expiry, timeCheck tcStar x.1.2.expiry),
            (x.1.2.commitment, x.1.2.response)),
          (x.2.1, x.2.2.map fun mt => (mt.1, mt.2, true)))) =
      ((OracleComp.interpret
        (handler (fiatShamir (tbFullHashEmbed Y) (schnorr ι g) (PMF.pure (s, Y))) (s, Y))
        ((tbToFiatShamirForger tcStar A).forge Y coins)).run ([], [])) := by
    let fsHandler :=
      handler (fiatShamir (tbFullHashEmbed (Msg := Msg) Y) (schnorr ι g) (PMF.pure (s, Y))) (s, Y)
    let translate : (req : (Msg × ℕ) ⊕ TBChallengeInput G Msg) →
        OracleComp (ForgerSpec (Msg × ℕ × Bool) (TBChallengeInput G Msg) (G × ZMod q) C)
          (ForgerSpec (Msg × ℕ) (TBChallengeInput G Msg) (TBSignature G q) C req) :=
      sumHandler
        (fun mt : Msg × ℕ => (fun rz : G × ZMod q => (⟨rz.1, rz.2, mt.2⟩ : TBSignature G q)) <$>
          OracleComp.query (spec := ForgerSpec (Msg × ℕ × Bool) (TBChallengeInput G Msg)
            (G × ZMod q) C) (Sum.inl (mt.1, mt.2, true)))
        (fun qry : TBChallengeInput G Msg =>
          OracleComp.query (spec := ForgerSpec (Msg × ℕ × Bool) (TBChallengeInput G Msg)
            (G × ZMod q) C) (Sum.inr qry))
    let fsOracle' : (req : (Msg × ℕ) ⊕ TBChallengeInput G Msg) →
        StateT (List (TBChallengeInput G Msg × C) × List (Msg × ℕ × Bool)) PMF
          (ForgerSpec (Msg × ℕ) (TBChallengeInput G Msg) (TBSignature G q) C req) :=
      fun req => OracleComp.interpret fsHandler (translate req)
    have hmap := OracleComp.run_interpret_map_state
      (oracle := handler (tbRomScheme g ι tcStar) (s, Y))
      (oracle' := fsOracle')
      (represent := fun st : List (TBChallengeInput G Msg × C) × List (Msg × ℕ) =>
        (st.1, st.2.map fun mt => (mt.1, mt.2, true)))
      (step := fun req ⟨cache, signed⟩ => by
        cases req with
        | inl mt =>
          simp only [fsOracle', fsHandler, translate, sumHandler, interpret_map, interpret_query]
          change _ = StateT.run
            ((fun rz : G × ZMod q => (⟨rz.1, rz.2, mt.2⟩ : TBSignature G q)) <$>
              handler (fiatShamir (tbFullHashEmbed (Msg := Msg) Y) (schnorr ι g)
                (PMF.pure (s, Y))) (s, Y) (Sum.inl (mt.1, mt.2, true)))
            (cache, signed.map fun mt => (mt.1, mt.2, true))
          rw [StateT.run_map]
          simp only [handler, tbRomScheme, fiatShamir, tbFullHashEmbed, interpret_map,
            interpret_query, StateT.run_map]
          simp only [StateT.run, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.monad_map_eq_map, PMF.bind_map]
          change PMF.map _ (PMF.bind _ _) = PMF.map _ (PMF.bind _ _)
          rw [PMF.map_bind, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun coins => ?_)
          rw [PMF.map_bind, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun res => ?_)
          simp [PMF.pure_map]
        | inr qry =>
          simp only [fsOracle', fsHandler, translate, handler, sumHandler, interpret_query,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map])
      (program := A.forge Y coins) (s := ([], []))
    simp only [List.map_nil] at hmap
    have hrun : (OracleComp.interpret fsHandler
        ((tbToFiatShamirForger tcStar A).forge Y coins)).run ([], []) =
        ((OracleComp.interpret fsOracle' (A.forge Y coins)).run ([], [])).map (Prod.map
            (fun out : (Msg × ℕ) × TBSignature G q =>
              ((out.1.1, out.2.expiry, timeCheck tcStar out.2.expiry),
                (out.2.commitment, out.2.response))) id) := by
      simp only [tbToFiatShamirForger, fsOracle', translate, interpret_map, interpret_interpret,
        StateT.run_map, PMF.monad_map_eq_map]
      rfl
    rw [hrun, ← hmap, PMF.map_comp]
    rfl
  change _ ≤ ((OracleComp.interpret
      (handler (fiatShamir (tbFullHashEmbed Y) (schnorr ι g) (PMF.pure (s, Y))) (s, Y))
      ((tbToFiatShamirForger tcStar A).forge Y coins)).run ([], [])).bind _ true
  rw [← hsim, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun forged _ => ?_
  rcases forged with ⟨⟨⟨m, te⟩, σ⟩, cache, signed⟩
  simp only [tbRomScheme, tbFullHashEmbed, interpret_map, interpret_query,
    StateT.run_map, PMF.monad_map_eq_map, Function.comp_apply,
    ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
  by_cases heq : σ.expiry = te
  · subst heq
    by_cases hmem : (m, σ.expiry) ∈ signed
    · simp [List.contains_eq_mem, hmem]
    · have hmem' : (m, σ.expiry, timeCheck tcStar σ.expiry) ∉
          signed.map (fun mt => (mt.1, mt.2, true)) := by
        intro h
        obtain ⟨⟨m', te'⟩, h', heq'⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at heq'
        exact hmem (heq'.1 ▸ heq'.2.1 ▸ h')
      simp [List.contains_eq_mem, hmem, hmem']
  · simp [heq]

/-- **Sharp Repaired Time-Bound Forking / EUF-CMA Reduction Bound (`lem:tbFork`,
`main.tex:336-373`)**: for any `CallBounded Qs Qro` forger `A` against `tbRomScheme g ι tcStar`
over a prime-order group (`g ≠ 0`), its EUF-CMA success probability satisfies the exact
concrete bound
$$\varepsilon \le \frac{Q_s (Q_s + Q_{\mathrm{ro}})}{q}
  + \frac{Q_{\mathrm{ro}} + 1}{\lvert C \rvert}
  + \sqrt{(Q_{\mathrm{ro}} + 1)\,\varepsilon_{\mathrm{DL}}},$$
where $\varepsilon_{\mathrm{DL}}$ is the discrete-logarithm extraction probability of
`tbRomReduction g ι tcStar A Qs Qro`. -/
theorem tbRom_eufCma_bound [DecidableEq G] [DecidableEq Msg] [Fintype C] [Nonempty C]
    [DecidableEq C] {g : G} (hg : g ≠ 0) (ι : C ↪ ZMod q) (tcStar : ℕ)
    (A : Forger G (Msg × ℕ) (TBSignature G q) (TBChallengeInput G Msg) C)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (tbRomScheme g ι tcStar) A) : ℝ) ≤
      Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability (oneWayGame (schnorrKeyGen g)
          (fun α u => α • g = u) (tbRomReduction g ι tcStar A Qs Qro))) := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hqne_nat : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hqne : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hqne_nat
  have hqinv_ne_top : (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast hqne_nat)
  let epsKey : ZMod q → ℝ := fun s =>
    ((A.coins.bind fun coins =>
      ((OracleComp.interpret (handler (tbRomScheme g ι tcStar) (s, s • g))
        (A.forge (s • g) coins)).run ([], [])).bind fun forged =>
        ((OracleComp.interpret (oracle C)
          ((tbRomScheme g ι tcStar).verify (s • g) forged.1.1 forged.1.2)).run forged.2.1).map
            fun verified => verified.1 && !(forged.2.2.contains forged.1.1)) true).toReal
  let owKey : ZMod q → ℝ := fun s =>
    (Game.succProbability (oneWayGame (PMF.pure (s, s • g)) (fun α u => α • g = u)
      (tbRomReduction g ι tcStar A Qs Qro)) : ℝ)
  have hperKey : ∀ s : ZMod q,
      epsKey s ≤ Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C +
        √((Qro + 1) * owKey s) := by
    intro s
    have hstep1 : epsKey s ≤
        (Game.succProbability (eufCmaGame (fiatShamir (tbFullHashEmbed (s • g)) (schnorr ι g)
          (PMF.pure (s, s • g))) (tbToFiatShamirForger tcStar A)) : ℝ) := by
      simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, epsKey]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (tbRom_fixedKey_le_fiatShamir g ι tcStar A s)
    have hstep2 := succProbability_eufCmaGame_le (P := schnorr ι g) (δ := (q : ℝ≥0)⁻¹)
      (keyGen := PMF.pure (s, s • g)) (tbFullHashEmbed (s • g))
      (fun key hkey => by
        rw [PMF.mem_support_pure_iff] at hkey
        subst hkey; rfl)
      (schnorr_specialSoundness.specialSoundOn (PMF.pure (s, s • g)))
      schnorr_specialHVZK
      (fun key _ t => by
        rw [ENNReal.coe_inv hqne, ENNReal.coe_natCast]
        exact schnorr_commit_map_fst_le (ι := ι) hg key.1 key.2 t)
      0 (tbToFiatShamirForger tcStar A) (callBounded_tbToFiatShamirForger tcStar A hA)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← div_eq_mul_inv] at hstep2
    have how_eq : oneWayGame (PMF.pure (s, s • g)) (fun α u => α • g = u)
        (FiatShamir.reduction (tbFullHashEmbed (s • g)) (schnorr ι g)
          (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id ι)
          (linearExtract ι) 0 (tbToFiatShamirForger tcStar A) Qs Qro) =
        oneWayGame (PMF.pure (s, s • g)) (fun α u => α • g = u)
          (tbRomReduction g ι tcStar A Qs Qro) := by
      simp only [oneWayGame, tbRomReduction, PMF.monad_bind_eq_bind, PMF.pure_bind]
    rw [how_eq] at hstep2
    exact hstep1.trans hstep2
  have heps_avg :
      (Game.succProbability (eufCmaGame (tbRomScheme g ι tcStar) A) : ℝ) =
        (∑ s : ZMod q, epsKey s) / q := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, eufCmaGame, tbRomScheme,
      schnorrKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
      PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top hqinv_ne_top (PMF.apply_ne_top _ _))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum,
      div_eq_inv_mul]
    rfl
  have how_avg :
      (Game.succProbability (oneWayGame (schnorrKeyGen g) (fun α u => α • g = u)
        (tbRomReduction g ι tcStar A Qs Qro)) : ℝ) =
        (∑ s : ZMod q, owKey s) / q := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, oneWayGame, schnorrKeyGen,
      owKey, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind]
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ZMod.card]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top hqinv_ne_top (PMF.apply_ne_top _ _))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum,
      div_eq_inv_mul, Function.comp_apply]
  have hsum_le : ∑ s : ZMod q, epsKey s ≤
      q * (Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C) +
        ∑ s : ZMod q, √((Qro + 1) * owKey s) := by
    calc ∑ s : ZMod q, epsKey s
        ≤ ∑ s : ZMod q, (Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C +
            √((Qro + 1) * owKey s)) := Finset.sum_le_sum fun s _ => hperKey s
      _ = q * (Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C) +
            ∑ s : ZMod q, √((Qro + 1) * owKey s) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hcs : (∑ s : ZMod q, √((Qro + 1) * owKey s)) / q ≤
      √((Qro + 1) * ((∑ s : ZMod q, owKey s) / q)) := by
    have hsq : (∑ s : ZMod q, √((Qro + 1) * owKey s)) ^ 2 ≤
        (q : ℝ) * ∑ s : ZMod q, (Qro + 1) * owKey s := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod q)))
        (f := fun s => √((Qro + 1) * owKey s))
      simp only [Finset.card_univ, ZMod.card] at h
      refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun s _ => ?_))
      exact Real.sq_sqrt (mul_nonneg (by positivity) (NNReal.coe_nonneg _))
    rw [← Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (le_of_lt hqpos))]
    apply Real.sqrt_le_sqrt
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hqpos)]
    calc (∑ s : ZMod q, √((Qro + 1) * owKey s)) ^ 2
        ≤ (q : ℝ) * ∑ s : ZMod q, (Qro + 1) * owKey s := hsq
      _ = (Qro + 1) * ((∑ s : ZMod q, owKey s) / q) * (q : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
          field_simp [ne_of_gt hqpos]
  rw [heps_avg, how_avg]
  calc (∑ s : ZMod q, epsKey s) / q
      ≤ (q * (Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C) +
          ∑ s : ZMod q, √((Qro + 1) * owKey s)) / q :=
        div_le_div_of_nonneg_right hsum_le (le_of_lt hqpos)
    _ = Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C +
          (∑ s : ZMod q, √((Qro + 1) * owKey s)) / q := by
        rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hqpos)]
    _ ≤ Qs * (Qs + Qro) / q + (Qro + 1) / Fintype.card C +
          √((Qro + 1) * ((∑ s : ZMod q, owKey s) / q)) := by
        linarith

/-! ### Theorem 1 (Algebraic Extraction Step, `main.tex:389-390`) -/

/-- **Theorem 1 extraction step (`main.tex:389-390`)**: from two accepting TB-Sig transcripts
`(R*, c₁, z₁, t_e*)` and `(R*, c₂, z₂, t_e*)` sharing commitment `R*` with distinct challenges
`c₁ ≠ c₂` against `Y = s • g` (`g ≠ 0`), we obtain `(z₁ - z₂) • g = (ι c₁ - ι c₂) • Y` and
recover the unique discrete logarithm `s = (ι c₁ - ι c₂)⁻¹ * (z₁ - z₂)`. -/
theorem tbExtract_eq_secret {g : G} (hg : g ≠ 0) (ι : C ↪ ZMod q)
    {s : ZMod q} {R : G} {c₁ c₂ : C} {z₁ z₂ : ZMod q} (hne : c₁ ≠ c₂)
    (h₁ : z₁ • g = R + ι c₁ • (s • g)) (h₂ : z₂ • g = R + ι c₂ • (s • g)) :
    (z₁ - z₂) • g = (ι c₁ - ι c₂) • (s • g) ∧
      (ι c₁ - ι c₂)⁻¹ * (z₁ - z₂) = s := by
  have hdiff : (z₁ - z₂) • g = (ι c₁ - ι c₂) • (s • g) := by
    rw [sub_smul, h₁, h₂, add_sub_add_left_eq_sub, ← sub_smul]
  refine ⟨hdiff, ?_⟩
  have hsc : (ι c₁ - ι c₂)⁻¹ • (z₁ - z₂) • g = s • g := by
    rw [hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (ι.injective.ne hne)), one_smul]
  rw [smul_smul] at hsc
  have hzero : ((ι c₁ - ι c₂)⁻¹ * (z₁ - z₂) - s) • g = 0 := by
    rw [sub_smul, hsc, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hg)

end ConcreteBound

end Papers.arxiv_2510_03697
