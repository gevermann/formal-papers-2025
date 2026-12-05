module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Xuan Son, Nguyen Quoc Anh, Phat T.
   Tran-Truong, Le Thanh Tuan, Pham Thanh Nghiem, "SLIE: A Secure and Lightweight Cryptosystem
   for Data Sharing in IoT Healthcare Services", arXiv:2510.14708,
   https://arxiv.org/abs/2510.14708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game.Experiment
public import Papers.arxiv_2510_14708.Scheme
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Selective-ID WKD-IBE Security Reduction to Decision BDH

This module formalizes selective-identity indistinguishability under chosen-plaintext and
adaptive wildcard key-derivation queries (IND-sID-CPA) for SLIE's pairing-based WKD-IBE scheme
(`arXiv:2510.14708`, Section 1 `main.tex:116` and Section 3.2 `main.tex:201-218`), and proves a
tight factor-2 reduction to the Decision Bilinear Diffie–Hellman (DBDH) distinguishing advantage
(Boneh–Shoup Attack Game 15.8) and asymptotic `Cslib.Crypto.Negligible` security via
`Cslib.Crypto.Game.Indistinguishable`.

## Main definitions

- `Papers.arxiv_2510_14708.dbdhRealExperiment`,
  `Papers.arxiv_2510_14708.dbdhRandomExperiment`,
  `Papers.arxiv_2510_14708.dbdhAdvantage`: fixed-group Decision BDH experiments and advantage
  over any `BilinearPairingGroup`.
- `Papers.arxiv_2510_14708.SelectiveWKDAdversary`: adaptive interactive two-phase adversary
  committing selectively to a target identity `target : Fin ℓ → (ZMod B.q)ˣ` and issuing arbitrary
  wildcard key-derivation queries before and after receiving the challenge ciphertext.
- `Papers.arxiv_2510_14708.selectiveWKDExperiment`,
  `Papers.arxiv_2510_14708.selectiveWKDAdvantage`: the IND-sID-CPA experiment and advantage.
- `Papers.arxiv_2510_14708.dbdhDistinguisher`, `Papers.arxiv_2510_14708.DecisionBDHOn`:
  Boneh–Boyen (`BB₁`) DBDH reduction and asymptotic DBDH hardness predicate via
  `Cslib.Crypto.Game.Indistinguishable`.

## Main results

- `Papers.arxiv_2510_14708.eval_realSim_eq_selectiveWKD`: exact `PMF` equality between the real
  DBDH simulation and the real selective-ID WKD-IBE game.
- `Papers.arxiv_2510_14708.eval_randSim_false_eq_true`: exact `PMF` indistinguishability (zero
  advantage) in the random DBDH world.
- `Papers.arxiv_2510_14708.selectiveWKD_advantage_le_two_mul_dbdh`: tight fixed-group reduction
  `selectiveWKDAdvantage B ℓ A ≤ 2 * dbdhAdvantage B (dbdhDistinguisher B ℓ A)`.
- `Papers.arxiv_2510_14708.familySelectiveWKD_advantage_le_two_mul_dbdh` and
  `Papers.arxiv_2510_14708.selectiveWKD_negligible_of_decisionBDH`: asymptotic IND-sID-CPA
  security under `DecisionBDHOn`.
-/

public section

namespace Papers.arxiv_2510_14708

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal Cslib.Probability.PMF

section DBDH

variable (B : BilinearPairingGroup)

/-- Real world of the Decision Bilinear Diffie–Hellman experiment (Boneh–Shoup Attack Game 15.8):
draws uniform `a, b, c : ZMod B.q` and feeds `(a • g₀, a • g₁, b • g₀, c • g₁, (a * b * c) • gT)`
to `D`. -/
noncomputable def dbdhRealExperiment
    (D : B.G₀ → B.G₁ → B.G₀ → B.G₁ → B.GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod B.q
  let b ← $ᵗ ZMod B.q
  let c ← $ᵗ ZMod B.q
  D (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁) ((a * b * c) • B.gT)

/-- Random world of the Decision Bilinear Diffie–Hellman experiment (Boneh–Shoup Attack Game 15.8):
draws uniform `a, b, c, d : ZMod B.q` and feeds `(a • g₀, a • g₁, b • g₀, c • g₁, d • gT)` to `D`.
-/
noncomputable def dbdhRandomExperiment
    (D : B.G₀ → B.G₁ → B.G₀ → B.G₁ → B.GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod B.q
  let b ← $ᵗ ZMod B.q
  let c ← $ᵗ ZMod B.q
  let d ← $ᵗ ZMod B.q
  D (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁) (d • B.gT)

/-- Fixed-group Decision BDH distinguishing advantage of `D`. -/
noncomputable def dbdhAdvantage
    (D : B.G₀ → B.G₁ → B.G₀ → B.G₁ → B.GT → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage (dbdhRealExperiment B D) (dbdhRandomExperiment B D)

/-- `PMF` law of `dbdhRealExperiment`. -/
theorem eval_dbdhRealExperiment
    (D : B.G₀ → B.G₁ → B.G₀ → B.G₁ → B.GT → ProbComp Bool) :
    ProbComp.eval (dbdhRealExperiment B D) =
      (PMF.uniformOfFintype (ZMod B.q)).bind fun a ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
            ProbComp.eval
              (D (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁) ((a * b * c) • B.gT)) := by
  simp only [dbdhRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- `PMF` law of `dbdhRandomExperiment`. -/
theorem eval_dbdhRandomExperiment
    (D : B.G₀ → B.G₁ → B.G₀ → B.G₁ → B.GT → ProbComp Bool) :
    ProbComp.eval (dbdhRandomExperiment B D) =
      (PMF.uniformOfFintype (ZMod B.q)).bind fun a ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
            (PMF.uniformOfFintype (ZMod B.q)).bind fun d ↦
              ProbComp.eval
                (D (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁) (d • B.gT)) := by
  simp only [dbdhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

end DBDH

/-- An adaptive two-phase selective-ID WKD-IBE adversary over pairing group `B` and pattern length
`ℓ`. It commits to a full target pattern `target` before setup, makes `preQueryCount` adaptive
wildcard key-derivation queries before choosing `(m₀, m₁)`, makes `postQueryCount` adaptive
wildcard key-derivation queries after seeing the challenge ciphertext, and outputs a guess bit. -/
structure SelectiveWKDAdversary (B : BilinearPairingGroup) (ℓ : ℕ) (σ₁ σ₂ : Type) where
  /-- Selectively chosen full target identity committed before `Setup`. -/
  target : Fin ℓ → (ZMod B.q)ˣ
  /-- Number of Phase-1 (pre-challenge) wildcard key-derivation queries. -/
  preQueryCount : ℕ
  /-- Number of Phase-2 (post-challenge) wildcard key-derivation queries. -/
  postQueryCount : ℕ
  /-- Initialize Phase-1 state from master public parameters `mpk`. -/
  init : SLIEPublicKey B ℓ → ProbComp σ₁
  /-- Phase-1 query step returning a WKD-IBE pattern query and state continuation. -/
  preStep : σ₁ → ProbComp (WKDPattern B.q ℓ × (Option (SLIESecretKey B ℓ) → σ₁))
  /-- Choose two challenge messages `(m₀, m₁) ∈ GT × GT` and transition to Phase-2 state `σ₂`. -/
  choose : σ₁ → ProbComp ((B.GT × B.GT) × σ₂)
  /-- Phase-2 query step given current state and challenge ciphertext. -/
  postStep :
    σ₂ → SLIECiphertext B ℓ → ProbComp (WKDPattern B.q ℓ × (Option (SLIESecretKey B ℓ) → σ₂))
  /-- Final distinguishing guess bit. -/
  guess : σ₂ → SLIECiphertext B ℓ → ProbComp Bool

section FixedGroupSecurity

variable (B : BilinearPairingGroup) (ℓ : ℕ)

/-- Run `n` adaptive interactive key-derivation queries against a WKD-IBE key oracle. -/
noncomputable def runQueries {σ : Type}
    (oracle : WKDPattern B.q ℓ → ProbComp (Option (SLIESecretKey B ℓ)))
    (step : σ → ProbComp (WKDPattern B.q ℓ × (Option (SLIESecretKey B ℓ) → σ))) :
    ℕ → σ → ProbComp σ
  | 0, st => pure st
  | n + 1, st => do
    let ⟨pat, next⟩ ← step st
    let ans ← oracle pat
    runQueries oracle step n (next ans)

/-- Pointwise `PMF`-equal key oracles induce identical `PMF`s over any `n`-query interaction. -/
theorem eval_runQueries_congr {σ : Type}
    {o₁ o₂ : WKDPattern B.q ℓ → ProbComp (Option (SLIESecretKey B ℓ))}
    (ho : ∀ pat, ProbComp.eval (o₁ pat) = ProbComp.eval (o₂ pat))
    (step : σ → ProbComp (WKDPattern B.q ℓ × (Option (SLIESecretKey B ℓ) → σ)))
    (n : ℕ) (st : σ) :
    ProbComp.eval (runQueries B ℓ o₁ step n st) =
      ProbComp.eval (runQueries B ℓ o₂ step n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [runQueries, ProbComp.eval_bind]
    congr 1
    funext p
    rw [ho p.1]
    congr 1
    funext ans
    exact ih (p.2 ans)

/-- Guarded real WKD-IBE key oracle: refuses any query `pat` that refines `targetPat` and
otherwise answers using `slieKeyDer`. -/
noncomputable def guardedRealOracle (mk : SLIEMasterKey B ℓ) (targetPat : WKDPattern B.q ℓ)
    (pat : WKDPattern B.q ℓ) : ProbComp (Option (SLIESecretKey B ℓ)) :=
  if pat.Refines targetPat then pure none else some <$> slieKeyDer B ℓ mk pat

/-- Selective-ID WKD-IBE indistinguishability experiment for challenge bit `bit : Bool`. -/
noncomputable def selectiveWKDExperiment {σ₁ σ₂ : Type}
    (A : SelectiveWKDAdversary B ℓ σ₁ σ₂) (bit : Bool) : Experiment := do
  let ⟨mpk, mk⟩ ← slieSetup B ℓ
  let targetPat := WKDPattern.ofFull A.target
  let st₁ ← A.init mpk
  let st₁' ← runQueries B ℓ (guardedRealOracle B ℓ mk targetPat) A.preStep A.preQueryCount st₁
  let ⟨⟨m₀, m₁⟩, st₂⟩ ← A.choose st₁'
  let msg := if bit then m₁ else m₀
  let ct ← slieEncrypt B ℓ mpk targetPat msg
  let st₂' ← runQueries B ℓ (guardedRealOracle B ℓ mk targetPat) (fun s ↦ A.postStep s ct)
    A.postQueryCount st₂
  A.guess st₂' ct

/-- Fixed-group selective-ID WKD-IBE distinguishing advantage of `A`. -/
noncomputable def selectiveWKDAdvantage {σ₁ σ₂ : Type}
    (A : SelectiveWKDAdversary B ℓ σ₁ σ₂) : ℝ≥0 :=
  Experiment.advantage (selectiveWKDExperiment B ℓ A false) (selectiveWKDExperiment B ℓ A true)

/-- Simulated master public key programmed around target `xstar` using DBDH inputs `(u₀, u₁, w₁)`
and fresh blinding exponents `y : Fin ℓ → ZMod B.q`. -/
def simPublicKey (u₀ : B.G₀) (u₁ w₁ : B.G₁) (xstar : Fin ℓ → (ZMod B.q)ˣ)
    (y : Fin ℓ → ZMod B.q) : SLIEPublicKey B ℓ where
  g1G0 := u₀
  g1G1 := u₁
  g2G1 := w₁
  hG0 i := (-(xstar i : ZMod B.q)) • u₀ + y i • B.g₀
  hG1 i := (-(xstar i : ZMod B.q)) • u₁ + y i • B.g₁

/-- Algebraic equivalence between `simPublicKey` on `(a • g₀, a • g₁, c • g₁)` and `mkPublicKey`
with shifted slot exponents `β i = y i - a * xstar i`. -/
theorem simPublicKey_eq_mkPublicKey (a c : ZMod B.q) (xstar : Fin ℓ → (ZMod B.q)ˣ)
    (y : Fin ℓ → ZMod B.q) :
    simPublicKey B ℓ (a • B.g₀) (a • B.g₁) (c • B.g₁) xstar y =
      mkPublicKey B ℓ a c (fun i ↦ y i - a * (xstar i : ZMod B.q)) := by
  ext i
  · simp only [simPublicKey, mkPublicKey_g1G0]
  · simp only [simPublicKey, mkPublicKey_g1G1]
  · simp only [simPublicKey, mkPublicKey_g2G1]
  · simp only [simPublicKey, mkPublicKey_hG0, smul_smul, ← add_smul]
    congr 1
    ring
  · simp only [simPublicKey, mkPublicKey_hG1, smul_smul, ← add_smul]
    congr 1
    ring

/-- Simulated Boneh–Boyen secret key for a pattern `pat` mismatching `xstar` at slot `j` with
nonzero difference `Δ = pat(j) - xstar(j)`. -/
noncomputable def mkSimSecretKey (mpk : SLIEPublicKey B ℓ) (w₁ : B.G₁)
    (y : Fin ℓ → ZMod B.q) (pat : WKDPattern B.q ℓ) (j : Fin ℓ) (Δ : ZMod B.q)
    (r : Fin ℓ → ZMod B.q) : SLIESecretKey B ℓ where
  pat := pat
  a0 := (∑ i : Fin ℓ, match pat i with
      | some v => r i • slotHashG1 B ℓ mpk i (v : ZMod B.q)
      | none => 0) - (y j * Δ⁻¹) • w₁
  a1 i := if i = j then r j • B.g₁ - Δ⁻¹ • w₁
    else match pat i with
      | some _ => r i • B.g₁
      | none => 0

/-- Master algebraic cancellation lemma: for any mismatching slot `j` with `pat j = some u` and
`Δ = u - xstar j ≠ 0`, `mkSimSecretKey` equals `mkSecretKey` with randomness shifted by
`-c * Δ⁻¹` at slot `j`. -/
theorem mkSimSecretKey_eq_mkSecretKey (a c : ZMod B.q) (xstar : Fin ℓ → (ZMod B.q)ˣ)
    (y : Fin ℓ → ZMod B.q) (pat : WKDPattern B.q ℓ) {j : Fin ℓ} {u : (ZMod B.q)ˣ}
    (hj : pat j = some u) (hne : u ≠ xstar j) (r : Fin ℓ → ZMod B.q) :
    let β := fun i ↦ y i - a * (xstar i : ZMod B.q)
    let mpk := mkPublicKey B ℓ a c β
    let Δ : ZMod B.q := (u : ZMod B.q) - (xstar j : ZMod B.q)
    mkSimSecretKey B ℓ mpk (c • B.g₁) y pat j Δ r =
      mkSecretKey B ℓ mpk ((a * c) • B.g₁) pat (Function.update r j (r j - c * Δ⁻¹)) := by
  intro β mpk Δ
  have hΔ : Δ ≠ 0 := by
    intro h0
    have hval : (u : ZMod B.q) = (xstar j : ZMod B.q) := sub_eq_zero.mp h0
    exact hne (Units.ext hval)
  have hhash_j : slotHashG1 B ℓ mpk j (u : ZMod B.q) = (Δ * a + y j) • B.g₁ := by
    rw [slotHashG1_mkPublicKey]
    congr 1
    simp only [β, Δ]
    ring
  ext i
  · simp only [mkSimSecretKey, mkSecretKey_pat]
  · simp only [mkSimSecretKey, mkSecretKey_a0]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have herase :
        ∑ k ∈ Finset.univ.erase j, (match pat k with
          | some v => r k • slotHashG1 B ℓ mpk k (v : ZMod B.q)
          | none => 0) =
        ∑ k ∈ Finset.univ.erase j, (match pat k with
          | some v =>
            Function.update r j (r j - c * Δ⁻¹) k • slotHashG1 B ℓ mpk k (v : ZMod B.q)
          | none => 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp only [Function.update_of_ne hkj]
    rw [herase, hj, Function.update_self]
    dsimp only
    rw [hhash_j]
    have hcoeff :
        r j • ((Δ * a + y j) • B.g₁) - (y j * Δ⁻¹) • (c • B.g₁) =
          (a * c) • B.g₁ + (r j - c * Δ⁻¹) • ((Δ * a + y j) • B.g₁) := by
      rw [smul_smul, smul_smul, smul_smul, ← sub_smul, ← add_smul]
      congr 1
      have : Fact B.q.Prime := ⟨B.prime_q⟩
      have hmul : Δ⁻¹ * Δ = 1 := inv_mul_cancel₀ hΔ
      calc
        r j * (Δ * a + y j) - y j * Δ⁻¹ * c
            = a * c + r j * (Δ * a + y j) - c * (Δ⁻¹ * Δ) * a - c * Δ⁻¹ * y j := by
              rw [hmul]; ring
        _ = a * c + (r j - c * Δ⁻¹) * (Δ * a + y j) := by ring
    rw [add_sub_right_comm, hcoeff, add_assoc]
    congr 2
  · simp only [mkSimSecretKey, mkSecretKey_a1]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hj, Function.update_self, smul_smul, ← sub_smul]
      congr 1
      ring
    · simp only [hij, ↓reduceIte, Function.update_of_ne hij]
      cases pat i <;> rfl

/-- Guarded simulated WKD-IBE key oracle using DBDH element `w₁` and blinding vector `y` without
knowledge of `MSK`. -/
noncomputable def guardedSimOracle (mpk : SLIEPublicKey B ℓ) (w₁ : B.G₁)
    (xstar : Fin ℓ → (ZMod B.q)ˣ) (y : Fin ℓ → ZMod B.q) (pat : WKDPattern B.q ℓ) :
    ProbComp (Option (SLIESecretKey B ℓ)) :=
  if h : pat.Refines (WKDPattern.ofFull xstar) then
    pure none
  else
    let hex := WKDPattern.not_refines_ofFull_iff.mp h
    let j := Classical.choose hex
    let u := Classical.choose (Classical.choose_spec hex)
    let Δ : ZMod B.q := (u : ZMod B.q) - (xstar j : ZMod B.q)
    some <$> (do
      let r ← $ᵗ (Fin ℓ → ZMod B.q)
      return mkSimSecretKey B ℓ mpk w₁ y pat j Δ r)

/-- Exact `PMF` equality between `guardedSimOracle` and `guardedRealOracle` for every WKD-IBE
pattern query `pat`. -/
theorem eval_guardedSimOracle_eq_guardedRealOracle (a c : ZMod B.q)
    (xstar : Fin ℓ → (ZMod B.q)ˣ) (y : Fin ℓ → ZMod B.q) (pat : WKDPattern B.q ℓ) :
    let β := fun i ↦ y i - a * (xstar i : ZMod B.q)
    ProbComp.eval (guardedSimOracle B ℓ (mkPublicKey B ℓ a c β) (c • B.g₁) xstar y pat) =
      ProbComp.eval
        (guardedRealOracle B ℓ (mkMasterKey B ℓ a c β) (WKDPattern.ofFull xstar) pat) := by
  intro β
  by_cases h : pat.Refines (WKDPattern.ofFull xstar)
  · simp only [guardedSimOracle, guardedRealOracle, h, ↓reduceDIte, ↓reduceIte]
  · simp only [guardedSimOracle, guardedRealOracle, h, ↓reduceDIte, ↓reduceIte]
    set hex := WKDPattern.not_refines_ofFull_iff.mp h
    set j := Classical.choose hex
    set u := Classical.choose (Classical.choose_spec hex)
    have hspec : pat j = some u ∧ u ≠ xstar j := Classical.choose_spec (Classical.choose_spec hex)
    set Δ : ZMod B.q := (u : ZMod B.q) - (xstar j : ZMod B.q)
    simp only [ProbComp.eval_map, eval_slieKeyDer, mkMasterKey_mpk, mkMasterKey_msk,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    let shift : Fin ℓ → ZMod B.q := fun i ↦ if i = j then c * Δ⁻¹ else 0
    let e : (Fin ℓ → ZMod B.q) ≃ (Fin ℓ → ZMod B.q) := Equiv.subRight shift
    have heq_fn :
        (fun r : Fin ℓ → ZMod B.q ↦
          PMF.pure (mkSimSecretKey B ℓ (mkPublicKey B ℓ a c β) (c • B.g₁) y pat j Δ r)) =
        (fun r : Fin ℓ → ZMod B.q ↦
          PMF.pure (mkSecretKey B ℓ (mkPublicKey B ℓ a c β) ((a * c) • B.g₁) pat (e r))) := by
      funext r
      rw [mkSimSecretKey_eq_mkSecretKey B ℓ a c xstar y pat hspec.1 hspec.2 r]
      congr 2
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        change r j - c * Δ⁻¹ = r j - (if j = j then c * Δ⁻¹ else 0)
        simp only [↓reduceIte]
      · rw [Function.update_of_ne hij]
        change r i = r i - (if i = j then c * Δ⁻¹ else 0)
        simp only [hij, ↓reduceIte, sub_zero]
    change ((PMF.uniformOfFintype (Fin ℓ → ZMod B.q)).bind
      (fun r ↦ PMF.pure (mkSimSecretKey B ℓ (mkPublicKey B ℓ a c β) (c • B.g₁) y pat j Δ r))).map
        some =
      ((PMF.uniformOfFintype (Fin ℓ → ZMod B.q)).bind
        (fun r ↦ PMF.pure (mkSecretKey B ℓ (mkPublicKey B ℓ a c β) ((a * c) • B.g₁) pat r))).map
        some
    rw [heq_fn, PMF.uniformOfFintype_bind_equiv e
      (fun r ↦ PMF.pure (mkSecretKey B ℓ (mkPublicKey B ℓ a c β) ((a * c) • B.g₁) pat r))]

/-- Simulated challenge ciphertext constructed from DBDH inputs `(v₀, Z)` and blinding exponents
`y`. -/
def simChallengeCiphertext (v₀ : B.G₀) (Z : B.GT) (y : Fin ℓ → ZMod B.q) (msg : B.GT) :
    SLIECiphertext B ℓ where
  c0 := msg + Z
  c1 := v₀
  c2 i := y i • v₀

/-- In the real DBDH world `(v₀ = b • g₀, Z = (a * b * c) • gT)`, `simChallengeCiphertext` equals
the exact real encryption `mkCiphertext` under `WKDPattern.ofFull xstar` with randomness `b`. -/
theorem simChallengeCiphertext_eq_mkCiphertext (a b c : ZMod B.q)
    (xstar : Fin ℓ → (ZMod B.q)ˣ) (y : Fin ℓ → ZMod B.q) (msg : B.GT) :
    let β := fun i ↦ y i - a * (xstar i : ZMod B.q)
    simChallengeCiphertext B ℓ (b • B.g₀) ((a * b * c) • B.gT) y msg =
      mkCiphertext B ℓ (mkPublicKey B ℓ a c β) (WKDPattern.ofFull xstar) msg b := by
  intro β
  ext i
  · simp only [simChallengeCiphertext, mkCiphertext_c0, mkPublicKey_g1G0, mkPublicKey_g2G1,
      B.pair_smul_gen, smul_smul]
    congr 2
    ring
  · simp only [simChallengeCiphertext, mkCiphertext_c1]
  · simp only [simChallengeCiphertext, mkCiphertext_c2, WKDPattern.ofFull_apply,
      slotHashG0_mkPublicKey, β, smul_smul]
    congr 1
    ring

/-- Fixed-bit DBDH simulation runner for selective WKD-IBE adversary `A`. -/
noncomputable def simGameWithBit {σ₁ σ₂ : Type} (A : SelectiveWKDAdversary B ℓ σ₁ σ₂)
    (bit : Bool) (u₀ : B.G₀) (u₁ : B.G₁) (v₀ : B.G₀) (w₁ : B.G₁) (Z : B.GT) :
    ProbComp Bool := do
  let y ← $ᵗ (Fin ℓ → ZMod B.q)
  let mpk := simPublicKey B ℓ u₀ u₁ w₁ A.target y
  let st₁ ← A.init mpk
  let st₁' ← runQueries B ℓ (guardedSimOracle B ℓ mpk w₁ A.target y) A.preStep A.preQueryCount st₁
  let ⟨⟨m₀, m₁⟩, st₂⟩ ← A.choose st₁'
  let msg := if bit then m₁ else m₀
  let ct := simChallengeCiphertext B ℓ v₀ Z y msg
  let st₂' ← runQueries B ℓ (guardedSimOracle B ℓ mpk w₁ A.target y) (fun s ↦ A.postStep s ct)
    A.postQueryCount st₂
  A.guess st₂' ct

/-- Concrete DBDH distinguisher built from any selective-ID WKD-IBE adversary `A`: samples a
uniform hidden challenge bit `bit`, runs `simGameWithBit`, and outputs `guess ^^ bit`. -/
noncomputable def dbdhDistinguisher {σ₁ σ₂ : Type} (A : SelectiveWKDAdversary B ℓ σ₁ σ₂)
    (u₀ : B.G₀) (u₁ : B.G₁) (v₀ : B.G₀) (w₁ : B.G₁) (Z : B.GT) : ProbComp Bool := do
  let bit ← $ᵗ Bool
  let guess ← simGameWithBit B ℓ A bit u₀ u₁ v₀ w₁ Z
  return guess ^^ bit

/-- Exact `PMF` identity between running `simGameWithBit` in `dbdhRealExperiment` and running the
real `selectiveWKDExperiment`. -/
theorem eval_realSim_eq_selectiveWKD {σ₁ σ₂ : Type}
    (A : SelectiveWKDAdversary B ℓ σ₁ σ₂) (bit : Bool) :
    ProbComp.eval (dbdhRealExperiment B (simGameWithBit B ℓ A bit)) =
      ProbComp.eval (selectiveWKDExperiment B ℓ A bit) := by
  rw [eval_dbdhRealExperiment]
  simp only [simGameWithBit, selectiveWKDExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    eval_slieSetup, eval_slieEncrypt, PMF.bind_bind, PMF.pure_bind]
  refine congrArg ((PMF.uniformOfFintype (ZMod B.q)).bind) (funext fun a ↦ ?_)
  rw [PMF.bind_comm]
  refine congrArg ((PMF.uniformOfFintype (ZMod B.q)).bind) (funext fun c ↦ ?_)
  rw [PMF.bind_comm]
  let shiftY : Fin ℓ → ZMod B.q := fun i ↦ a * (A.target i : ZMod B.q)
  let e : (Fin ℓ → ZMod B.q) ≃ (Fin ℓ → ZMod B.q) := Equiv.subRight shiftY
  have hreidx :
      ((PMF.uniformOfFintype (Fin ℓ → ZMod B.q)).bind fun y ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
          let mpk := simPublicKey B ℓ (a • B.g₀) (a • B.g₁) (c • B.g₁) A.target y
          (ProbComp.eval (A.init mpk)).bind fun st₁ ↦
            (ProbComp.eval (runQueries B ℓ
              (guardedSimOracle B ℓ mpk (c • B.g₁) A.target y)
              A.preStep A.preQueryCount st₁)).bind fun st₁' ↦
              (ProbComp.eval (A.choose st₁')).bind fun p ↦
                let ct := simChallengeCiphertext B ℓ (b • B.g₀) ((a * b * c) • B.gT) y
                  (if bit then p.1.2 else p.1.1)
                (ProbComp.eval (runQueries B ℓ
                  (guardedSimOracle B ℓ mpk (c • B.g₁) A.target y)
                  (fun s ↦ A.postStep s ct) A.postQueryCount p.2)).bind fun st₂' ↦
                  ProbComp.eval (A.guess st₂' ct)) =
      ((PMF.uniformOfFintype (Fin ℓ → ZMod B.q)).bind fun y ↦
        (ProbComp.eval (A.init (mkPublicKey B ℓ a c (e y)))).bind fun st₁ ↦
          (ProbComp.eval (runQueries B ℓ
            (guardedRealOracle B ℓ (mkMasterKey B ℓ a c (e y)) (WKDPattern.ofFull A.target))
            A.preStep A.preQueryCount st₁)).bind fun st₁' ↦
            (ProbComp.eval (A.choose st₁')).bind fun p ↦
              (PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
                let ct := mkCiphertext B ℓ (mkPublicKey B ℓ a c (e y))
                  (WKDPattern.ofFull A.target) (if bit then p.1.2 else p.1.1) b
                (ProbComp.eval (runQueries B ℓ
                  (guardedRealOracle B ℓ (mkMasterKey B ℓ a c (e y)) (WKDPattern.ofFull A.target))
                  (fun s ↦ A.postStep s ct) A.postQueryCount p.2)).bind fun st₂' ↦
                  ProbComp.eval (A.guess st₂' ct)) := by
    refine congrArg ((PMF.uniformOfFintype (Fin ℓ → ZMod B.q)).bind) (funext fun y ↦ ?_)
    have he_eq : e y = fun i ↦ y i - a * (A.target i : ZMod B.q) := rfl
    have hmpk : simPublicKey B ℓ (a • B.g₀) (a • B.g₁) (c • B.g₁) A.target y =
        mkPublicKey B ℓ a c (e y) := by
      rw [he_eq]
      exact simPublicKey_eq_mkPublicKey B ℓ a c A.target y
    have horacle : ∀ pat,
        ProbComp.eval (guardedSimOracle B ℓ (mkPublicKey B ℓ a c (e y)) (c • B.g₁) A.target y pat) =
        ProbComp.eval (guardedRealOracle B ℓ (mkMasterKey B ℓ a c (e y))
          (WKDPattern.ofFull A.target) pat) := by
      intro pat
      rw [he_eq]
      exact eval_guardedSimOracle_eq_guardedRealOracle B ℓ a c A.target y pat
    simp only [hmpk]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun st₁ ↦ ?_)
    rw [eval_runQueries_congr B ℓ horacle A.preStep A.preQueryCount st₁, PMF.bind_comm]
    refine congrArg _ (funext fun st₁' ↦ ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun p ↦ ?_)
    refine congrArg _ (funext fun b ↦ ?_)
    have hct : simChallengeCiphertext B ℓ (b • B.g₀) ((a * b * c) • B.gT) y
        (if bit then p.1.2 else p.1.1) =
        mkCiphertext B ℓ (mkPublicKey B ℓ a c (e y)) (WKDPattern.ofFull A.target)
          (if bit then p.1.2 else p.1.1) b := by
      rw [he_eq]
      exact simChallengeCiphertext_eq_mkCiphertext B ℓ a b c A.target y _
    simp only [hct]
    rw [eval_runQueries_congr B ℓ horacle _ A.postQueryCount p.2]
  rw [hreidx]
  exact PMF.uniformOfFintype_bind_equiv e (fun β ↦
    (ProbComp.eval (A.init (mkPublicKey B ℓ a c β))).bind fun st₁ ↦
      (ProbComp.eval (runQueries B ℓ
        (guardedRealOracle B ℓ (mkMasterKey B ℓ a c β) (WKDPattern.ofFull A.target))
        A.preStep A.preQueryCount st₁)).bind fun st₁' ↦
        (ProbComp.eval (A.choose st₁')).bind fun p ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
            let ct := mkCiphertext B ℓ (mkPublicKey B ℓ a c β)
              (WKDPattern.ofFull A.target) (if bit then p.1.2 else p.1.1) b
            (ProbComp.eval (runQueries B ℓ
              (guardedRealOracle B ℓ (mkMasterKey B ℓ a c β) (WKDPattern.ofFull A.target))
              (fun s ↦ A.postStep s ct) A.postQueryCount p.2)).bind fun st₂' ↦
              ProbComp.eval (A.guess st₂' ct))

/-- Exact `PMF` indistinguishability in the random DBDH world: because `Z = δ • gT` is uniform and
independent of `(a, b, c, y, m₀, m₁)`, the challenge component `msg + δ • gT` is identically
distributed for `bit = false` and `bit = true`. -/
theorem eval_randSim_false_eq_true {σ₁ σ₂ : Type}
    (A : SelectiveWKDAdversary B ℓ σ₁ σ₂) :
    ProbComp.eval (dbdhRandomExperiment B (simGameWithBit B ℓ A false)) =
      ProbComp.eval (dbdhRandomExperiment B (simGameWithBit B ℓ A true)) := by
  rw [eval_dbdhRandomExperiment, eval_dbdhRandomExperiment]
  simp only [simGameWithBit, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg _ (funext fun a ↦ ?_)
  refine congrArg _ (funext fun b ↦ ?_)
  refine congrArg _ (funext fun c ↦ ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q)) (PMF.uniformOfFintype (Fin ℓ → ZMod B.q))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q)) (PMF.uniformOfFintype (Fin ℓ → ZMod B.q))]
  refine congrArg _ (funext fun y ↦ ?_)
  set mpk := simPublicKey B ℓ (a • B.g₀) (a • B.g₁) (c • B.g₁) A.target y
  set orc := guardedSimOracle B ℓ mpk (c • B.g₁) A.target y
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q)) (ProbComp.eval (A.init mpk))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q)) (ProbComp.eval (A.init mpk))]
  refine congrArg _ (funext fun st₁ ↦ ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q))
    (ProbComp.eval (runQueries B ℓ orc A.preStep A.preQueryCount st₁))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q))
    (ProbComp.eval (runQueries B ℓ orc A.preStep A.preQueryCount st₁))]
  refine congrArg _ (funext fun st₁' ↦ ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q)) (ProbComp.eval (A.choose st₁'))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod B.q)) (ProbComp.eval (A.choose st₁'))]
  refine congrArg _ (funext fun p ↦ ?_)
  obtain ⟨k₀, hk₀⟩ := B.bijective_gT.2 p.1.1
  obtain ⟨k₁, hk₁⟩ := B.bijective_gT.2 p.1.2
  let e : ZMod B.q ≃ ZMod B.q := Equiv.addLeft (k₁ - k₀)
  have hshift :
      (fun d : ZMod B.q ↦
        (ProbComp.eval (runQueries B ℓ orc
          (fun s ↦ A.postStep s
            (simChallengeCiphertext B ℓ (b • B.g₀) (d • B.gT) y p.1.2))
          A.postQueryCount p.2)).bind fun st₂' ↦
          ProbComp.eval (A.guess st₂'
            (simChallengeCiphertext B ℓ (b • B.g₀) (d • B.gT) y p.1.2))) =
      (fun d : ZMod B.q ↦
        (ProbComp.eval (runQueries B ℓ orc
          (fun s ↦ A.postStep s
            (simChallengeCiphertext B ℓ (b • B.g₀) ((e d) • B.gT) y p.1.1))
          A.postQueryCount p.2)).bind fun st₂' ↦
          ProbComp.eval (A.guess st₂'
            (simChallengeCiphertext B ℓ (b • B.g₀) ((e d) • B.gT) y p.1.1))) := by
    funext d
    have hct :
        simChallengeCiphertext B ℓ (b • B.g₀) (d • B.gT) y p.1.2 =
          simChallengeCiphertext B ℓ (b • B.g₀) ((e d) • B.gT) y p.1.1 := by
      ext i
      · simp only [simChallengeCiphertext, e, Equiv.coe_addLeft]
        rw [← hk₀, ← hk₁, ← add_smul, ← add_smul]
        congr 1
        ring
      · rfl
      · rfl
    simp only [hct]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hshift]
  exact (PMF.uniformOfFintype_bind_equiv e
    (fun d ↦
      (ProbComp.eval (runQueries B ℓ orc
        (fun s ↦ A.postStep s
          (simChallengeCiphertext B ℓ (b • B.g₀) (d • B.gT) y p.1.1))
        A.postQueryCount p.2)).bind fun st₂' ↦
        ProbComp.eval (A.guess st₂'
          (simChallengeCiphertext B ℓ (b • B.g₀) (d • B.gT) y p.1.1)))).symm

private theorem eval_dbdhReal_distinguisher {σ₁ σ₂ : Type}
    (A : SelectiveWKDAdversary B ℓ σ₁ σ₂) :
    ProbComp.eval (dbdhRealExperiment B (dbdhDistinguisher B ℓ A)) =
      (PMF.uniformOfFintype Bool).bind fun bit ↦
        (ProbComp.eval (dbdhRealExperiment B (simGameWithBit B ℓ A bit))).map
          (fun guess ↦ guess ^^ bit) := by
  simp only [eval_dbdhRealExperiment, dbdhDistinguisher, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  have h1 : ∀ a b : ZMod B.q,
      ((PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
        (PMF.uniformOfFintype Bool).bind fun bit ↦
          (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
            ((a * b * c) • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
          (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
            ((a * b * c) • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit) :=
    fun _ _ ↦ PMF.bind_comm _ _ _
  simp_rw [h1]
  have h2 : ∀ a : ZMod B.q,
      ((PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
        (PMF.uniformOfFintype Bool).bind fun bit ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
            (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
              ((a * b * c) • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
            (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
              ((a * b * c) • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit) :=
    fun _ ↦ PMF.bind_comm _ _ _
  simp_rw [h2]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun bit ↦ ?_)
  simp only [PMF.map_bind]
  rfl

private theorem eval_dbdhRandom_distinguisher {σ₁ σ₂ : Type}
    (A : SelectiveWKDAdversary B ℓ σ₁ σ₂) :
    ProbComp.eval (dbdhRandomExperiment B (dbdhDistinguisher B ℓ A)) =
      (PMF.uniformOfFintype Bool).bind fun bit ↦
        (ProbComp.eval (dbdhRandomExperiment B (simGameWithBit B ℓ A bit))).map
          (fun guess ↦ guess ^^ bit) := by
  simp only [eval_dbdhRandomExperiment, dbdhDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  have h1 : ∀ a b c : ZMod B.q,
      ((PMF.uniformOfFintype (ZMod B.q)).bind fun d ↦
        (PMF.uniformOfFintype Bool).bind fun bit ↦
          (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
            (d • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun d ↦
          (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
            (d • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit) :=
    fun _ _ _ ↦ PMF.bind_comm _ _ _
  simp_rw [h1]
  have h2 : ∀ a b : ZMod B.q,
      ((PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
        (PMF.uniformOfFintype Bool).bind fun bit ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun d ↦
            (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
              (d • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun d ↦
            (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
              (d • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit) :=
    fun _ _ ↦ PMF.bind_comm _ _ _
  simp_rw [h2]
  have h3 : ∀ a : ZMod B.q,
      ((PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
        (PMF.uniformOfFintype Bool).bind fun bit ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
            (PMF.uniformOfFintype (ZMod B.q)).bind fun d ↦
              (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
                (d • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit)) =
      (PMF.uniformOfFintype Bool).bind fun bit ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun b ↦
          (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
            (PMF.uniformOfFintype (ZMod B.q)).bind fun d ↦
              (ProbComp.eval (simGameWithBit B ℓ A bit (a • B.g₀) (a • B.g₁) (b • B.g₀) (c • B.g₁)
                (d • B.gT))).bind fun guess ↦ PMF.pure (guess ^^ bit) :=
    fun _ ↦ PMF.bind_comm _ _ _
  simp_rw [h3]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun bit ↦ ?_)
  simp only [PMF.map_bind]
  rfl

/-- Tight fixed-group DBDH security reduction for SLIE's WKD-IBE (`main.tex:116`,
`main.tex:201-218`): for every adaptive selective-ID WKD-IBE adversary `A` (with arbitrary Phase-1
and Phase-2 wildcard key-derivation queries), its distinguishing advantage is bounded by twice the
Decision BDH advantage of `dbdhDistinguisher B ℓ A`. -/
theorem selectiveWKD_advantage_le_two_mul_dbdh {σ₁ σ₂ : Type}
    (A : SelectiveWKDAdversary B ℓ σ₁ σ₂) :
    selectiveWKDAdvantage B ℓ A ≤
      2 * dbdhAdvantage B (dbdhDistinguisher B ℓ A) := by
  let g₀ : Bool → Game := fun bit ↦
    ProbComp.eval (dbdhRealExperiment B (simGameWithBit B ℓ A bit))
  let g₁ : Bool → Game := fun bit ↦
    ProbComp.eval (dbdhRandomExperiment B (simGameWithBit B ℓ A bit))
  have hbound := Game.advantage_le_two_mul_uniform_bool_xor g₀ g₁
  have hzero : Game.advantage (g₁ false) (g₁ true) = 0 := by
    rw [show g₁ false = g₁ true from eval_randSim_false_eq_true B ℓ A, Game.advantage_self]
  rw [hzero, add_zero] at hbound
  have hlhs : selectiveWKDAdvantage B ℓ A = Game.advantage (g₀ false) (g₀ true) := by
    simp only [selectiveWKDAdvantage, Experiment.advantage, g₀,
      eval_realSim_eq_selectiveWKD B ℓ A]
  have hrhs :
      Game.advantage
        ((PMF.uniformOfFintype Bool).bind fun bit ↦ (g₀ bit).map (fun guess ↦ guess ^^ bit))
        ((PMF.uniformOfFintype Bool).bind fun bit ↦ (g₁ bit).map (fun guess ↦ guess ^^ bit)) =
      dbdhAdvantage B (dbdhDistinguisher B ℓ A) := by
    simp only [dbdhAdvantage, Experiment.advantage, g₀, g₁,
      eval_dbdhReal_distinguisher B ℓ A, eval_dbdhRandom_distinguisher B ℓ A]
  rw [hlhs, ← hrhs]
  exact hbound

end FixedGroupSecurity

section AsymptoticSecurity

variable {Desc : Type} (B : Desc → BilinearPairingGroup) (ℓ : ℕ)

/-- A family-level Decision BDH distinguisher indexed by security parameter `n` and public pairing
group parameters `d : Desc`. -/
abbrev FamilyDBDHDistinguisher (B : Desc → BilinearPairingGroup) : Type :=
  (n : ℕ) → (d : Desc) →
    (B d).G₀ → (B d).G₁ → (B d).G₀ → (B d).G₁ → (B d).GT → ProbComp Bool

/-- Real asymptotic DBDH game over pairing-group setup distribution `setup`. -/
noncomputable def familyDBDHRealGame (setup : ℕ → PMF Desc)
    (D : FamilyDBDHDistinguisher B) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d ↦ dbdhRealExperiment (B d) (D n d)

/-- Random asymptotic DBDH game over pairing-group setup distribution `setup`. -/
noncomputable def familyDBDHRandomGame (setup : ℕ → PMF Desc)
    (D : FamilyDBDHDistinguisher B) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d ↦ dbdhRandomExperiment (B d) (D n d)

/-- Asymptotic Decision BDH assumption relative to an admissibility class `Admissible` of
distinguishers, formulated directly via `Cslib.Crypto.Game.Indistinguishable`. -/
def DecisionBDHOn (setup : ℕ → PMF Desc)
    (Admissible : FamilyDBDHDistinguisher B → Prop) : Prop :=
  Game.Indistinguishable (familyDBDHRealGame B setup) (familyDBDHRandomGame B setup) Admissible

/-- Family-level DBDH distinguisher induced by a family of selective WKD-IBE adversaries. -/
noncomputable def familyDBDHDistinguisher {σ₁ σ₂ : ℕ → Desc → Type}
    (A : (n : ℕ) → (d : Desc) → SelectiveWKDAdversary (B d) ℓ (σ₁ n d) (σ₂ n d)) :
    FamilyDBDHDistinguisher B :=
  fun n d u₀ u₁ v₀ w₁ Z ↦ dbdhDistinguisher (B d) ℓ (A n d) u₀ u₁ v₀ w₁ Z

/-- Family-level selective-ID WKD-IBE game over group-parameter distribution `setup`. -/
noncomputable def familySelectiveWKDGame (setup : ℕ → PMF Desc)
    {σ₁ σ₂ : ℕ → Desc → Type}
    (A : (n : ℕ) → (d : Desc) → SelectiveWKDAdversary (B d) ℓ (σ₁ n d) (σ₂ n d))
    (bit : Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d ↦ selectiveWKDExperiment (B d) ℓ (A n d) bit

/-- Family-level factor-2 advantage bound lifting `selectiveWKD_advantage_le_two_mul_dbdh` across
any parameter distribution `setup : ℕ → PMF Desc`. -/
theorem familySelectiveWKD_advantage_le_two_mul_dbdh (setup : ℕ → PMF Desc)
    {σ₁ σ₂ : ℕ → Desc → Type}
    (A : (n : ℕ) → (d : Desc) → SelectiveWKDAdversary (B d) ℓ (σ₁ n d) (σ₂ n d)) (n : ℕ) :
    Game.advantage (familySelectiveWKDGame B ℓ setup A false n)
        (familySelectiveWKDGame B ℓ setup A true n) ≤
      2 * Game.advantage
        (familyDBDHRealGame B setup (familyDBDHDistinguisher B ℓ A) n)
        (familyDBDHRandomGame B setup (familyDBDHDistinguisher B ℓ A) n) := by
  let g₀ : Bool → Game := fun bit ↦ familySelectiveWKDGame B ℓ setup A bit n
  let g₁ : Bool → Game := fun bit ↦
    Game.withSetup (setup n) fun d ↦
      dbdhRandomExperiment (B d) (simGameWithBit (B d) ℓ (A n d) bit)
  have hbound := Game.advantage_le_two_mul_uniform_bool_xor g₀ g₁
  have hzero : Game.advantage (g₁ false) (g₁ true) = 0 := by
    have hEq : g₁ false = g₁ true := by
      simp only [g₁, Game.withSetup]
      refine congrArg ((setup n).bind) (funext fun d ↦ ?_)
      exact eval_randSim_false_eq_true (B d) ℓ (A n d)
    rw [hEq, Game.advantage_self]
  rw [hzero, add_zero] at hbound
  have hreal :
      (PMF.uniformOfFintype Bool).bind (fun bit ↦ (g₀ bit).map (fun guess ↦ guess ^^ bit)) =
        familyDBDHRealGame B setup (familyDBDHDistinguisher B ℓ A) n := by
    simp only [g₀, familySelectiveWKDGame, familyDBDHRealGame, Game.withSetup, PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg ((setup n).bind) (funext fun d ↦ ?_)
    have heq := eval_dbdhReal_distinguisher (B d) ℓ (A n d)
    have hsim : ∀ bit,
        ProbComp.eval (selectiveWKDExperiment (B d) ℓ (A n d) bit) =
          ProbComp.eval (dbdhRealExperiment (B d) (simGameWithBit (B d) ℓ (A n d) bit)) :=
      fun bit ↦ (eval_realSim_eq_selectiveWKD (B d) ℓ (A n d) bit).symm
    simp_rw [hsim]
    exact heq.symm
  have hrand :
      (PMF.uniformOfFintype Bool).bind (fun bit ↦ (g₁ bit).map (fun guess ↦ guess ^^ bit)) =
        familyDBDHRandomGame B setup (familyDBDHDistinguisher B ℓ A) n := by
    simp only [g₁, familyDBDHRandomGame, Game.withSetup, PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg ((setup n).bind) (funext fun d ↦ ?_)
    exact (eval_dbdhRandom_distinguisher (B d) ℓ (A n d)).symm
  rw [hreal, hrand] at hbound
  exact hbound

/-- Asymptotic IND-sID-CPA security under `DecisionBDHOn` (`main.tex:116`, `main.tex:201-218`): if
`DecisionBDHOn B setup Admissible` holds and `familyDBDHDistinguisher B ℓ A` is admissible, then
`A` has `Cslib.Crypto.Negligible` selective-ID WKD-IBE advantage. -/
theorem selectiveWKD_negligible_of_decisionBDH {setup : ℕ → PMF Desc}
    {Admissible : FamilyDBDHDistinguisher B → Prop}
    (hDBDH : DecisionBDHOn B setup Admissible) {σ₁ σ₂ : ℕ → Desc → Type}
    (A : (n : ℕ) → (d : Desc) → SelectiveWKDAdversary (B d) ℓ (σ₁ n d) (σ₂ n d))
    (hAdm : Admissible (familyDBDHDistinguisher B ℓ A)) :
    Negligible fun n ↦
      Game.advantage (familySelectiveWKDGame B ℓ setup A false n)
        (familySelectiveWKDGame B ℓ setup A true n) := by
  have hneg := hDBDH (familyDBDHDistinguisher B ℓ A) hAdm
  refine negligible_of_le (hneg.add hneg) fun n ↦ ?_
  calc
    Game.advantage (familySelectiveWKDGame B ℓ setup A false n)
        (familySelectiveWKDGame B ℓ setup A true n)
      ≤ 2 * Game.advantage
          (familyDBDHRealGame B setup (familyDBDHDistinguisher B ℓ A) n)
          (familyDBDHRandomGame B setup (familyDBDHDistinguisher B ℓ A) n) :=
        familySelectiveWKD_advantage_le_two_mul_dbdh B ℓ setup A n
    _ = _ := two_mul _

end AsymptoticSecurity

end Papers.arxiv_2510_14708
