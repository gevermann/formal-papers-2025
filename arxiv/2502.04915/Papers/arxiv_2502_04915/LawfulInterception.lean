module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilu Dong, Rouzbeh Behnia, Attila A. Yavuz,
   Syed Rafiul Hussain, "Securing 5G Bootstrapping: A Two-Layer IBS Authentication Protocol",
   arXiv:2502.04915, https://arxiv.org/abs/2502.04915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature
public import Papers.arxiv_2502_04915.Correctness

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corollary 1 (Robust Security Against Compromised PKG) and 5G Instantiation

Formalizes Corollary 1 (`main.tex:482-488`) and Section 5 (`main.tex:536-601`) of
`arXiv:2502.04915`:

- **ECDL solver negation invariance (`ecdlGame_negSolver`)**: wrapping a Schnorr discrete-log
  solver via `Q ↦ (B (-Q)).map (-·)` preserves `ecdlGame` success probability.
- **Corollary 1 (`alg2_robust_security_compromised_pkg`, `alg2_robust_security_negligible`)**:
  even a fully compromised adaptive PKG that knows `msk`, chooses `(mpk, idx, B_U, z_U)` after
  seeing the honest user's commitment `Q_U = u₁ • P`, and queries the user's signing oracle `Qs`
  times and `H₂` `Qh2` times cannot forge a signature under Algorithm 2 (`alg:IBS_lawful`)
  without solving ECDL on `Q_U`, with concrete Bellare–Neven bound
  `Qs * (2 * Qs + Qh2) / p + (Qs + Qh2 + 1) / |Ch| + √((Qs + Qh2 + 1) * ε_ECDL)`.
- **5G Instantiation (`BSIdentity`, `bsIdentity_bitLength_le_nine_bytes`, `TimeBoundParams`,
  `verify5GBroadcast`, `e2ibs_5g_communication_overhead`)**: formalizes the 5G base-station
  identity encoding (`NRCell_ID` 36 bits + expiry 32 bits = 68 bits ≤ 9 bytes, `main.tex:537`),
  expiry and time-bounded relay protection `T_current < T_sign + Δt` (`main.tex:584, 600`), and
  broadcast overhead accounting (`111 < 150` bytes, `111 ≤ 372` bytes in SIB1,
  `main.tex:514, 531, 667`).
-/

public section

namespace Papers.arxiv_2502_04915

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal ENNReal

/-! ## Shared Negated-Challenge ECDL Wrapper -/

/-- Transform a discrete-log solver for `Y = -Q` into a solver for `Q` by negating both the
input point and the returned exponent. -/
@[expose] noncomputable def negEcdlSolver {p : ℕ} {G : Type} [AddCommGroup G]
    (solver : G → PMF (ZMod p)) (Q : G) : PMF (ZMod p) :=
  (solver (-Q)).map Neg.neg

/-- Negating the ECDL challenge and output preserves the exact `ecdlGame` law. -/
theorem ecdlGame_negSolver {p : ℕ} [NeZero p] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    (P : G) (solver : G → PMF (ZMod p)) :
    ecdlGame P (negEcdlSolver solver) = ecdlGame P solver := by
  rw [ecdlGame_eq_oneWayGame, ecdlGame_eq_oneWayGame]
  unfold oneWayGame schnorrKeyGen negEcdlSolver
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map]
  rw [← PMF.uniformOfFintype_bind_equiv (Equiv.neg (ZMod p))]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [Function.comp_apply, Equiv.neg_apply, neg_smul, neg_neg]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  simp only [Function.comp_apply, neg_smul, neg_inj]

/-! ## Corollary 1: Compromised-PKG Reduction to Schnorr / ECDL (`main.tex:482-488`) -/

/-- Translate Stage 2 of a compromised-PKG adversary (which expects `E2IBS` signatures under
`x_U = u₁ + z_U`) into an `OracleComp` over the standard Schnorr signing and hash oracles
(`Y = -Q_U = (-u₁) • P`) by shifting each Schnorr response `z_sch` by `- ι h * z_U`. -/
@[expose] def translatePkgQuery {p : ℕ} {G Msg Ch : Type}
    (ι : Ch ↪ ZMod p) (zU : ZMod p) :
    (q : Msg ⊕ (Msg × G)) →
      OracleComp (ForgerSpec Msg (Msg × G) (G × ZMod p) Ch)
        (ForgerSpec Msg (Msg × G) (ZMod p × Ch) Ch q)
  | .inl m => do
    let sig ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch) (.inl m)
    let h ← OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch) (.inr (m, sig.1))
    return (sig.2 - ι h * zU, h)
  | .inr q₂ =>
    OracleComp.query (spec := ForgerSpec Msg (Msg × G) (G × ZMod p) Ch) (.inr q₂)

/-- Translate a compromised-PKG adversary into a standard `ROMSignature.Forger` against
`schnorrROMScheme ι P` (`Y = -Q_U`). -/
@[expose] noncomputable def compromisedPkgToSchnorrForger {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (ι : Ch ↪ ZMod p) (A : CompromisedPKGForger p t k G ID Msg Ch) :
    ROMSignature.Forger G Msg (G × ZMod p) (Msg × G) Ch where
  Coins := A.Coins
  coins := A.coins
  forge Y coins := do
    let (mpk, idx, out, st) := A.issue (-Y) coins
    let (mStar, sigStar) ← interpret (translatePkgQuery ι out.partialSecret) (A.forge st)
    let R' := sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idx out.combinedComm
    return (mStar, (R', sigStar.1 + ι sigStar.2 * out.partialSecret))

/-- Explicit black-box ECDL solver (`main.tex:482-488`) constructed from a compromised-PKG
adversary against Algorithm 2 (`alg:IBS_lawful`) via Bellare–Neven forking on `schnorrROMScheme`. -/
@[expose] noncomputable def compromisedPkgEcdlSolver {p t k : ℕ} [Fact p.Prime]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (A : CompromisedPKGForger p t k G ID Msg Ch)
    (Qs Qh2 : ℕ) : G → PMF (ZMod p) :=
  negEcdlSolver <|
    FiatShamir.reduction (Function.Embedding.refl _) (schnorr ι P)
      (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod p) G P) id ι)
      (linearExtract ι) 0 (compromisedPkgToSchnorrForger P ι A) Qs (Qs + Qh2)

private theorem isCostBounded_translatePkg_signing {p : ℕ} {G Msg Ch α : Type}
    (ι : Ch ↪ ZMod p) (zU : ZMod p)
    {prog : OracleComp (ForgerSpec Msg (Msg × G) (ZMod p × Ch) Ch) α} {Qs : ℕ}
    (h : IsCostBounded signingCost prog Qs) :
    IsCostBounded signingCost (interpret (translatePkgQuery ι zU) prog) Qs := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind q cont n hcont ih =>
    rw [interpret_bind, interpret_query]
    cases q with
    | inl m =>
      simp only [translatePkgQuery, signingCost, bind_assoc, pure_bind]
      refine .liftBind (Sum.inl m) _ n fun sig => ?_
      simpa only [signingCost, Nat.add_zero] using
        (.liftBind (Sum.inr (m, sig.1)) _ n fun h => ih (sig.2 - ι h * zU, h))
    | inr q₂ =>
      simp only [translatePkgQuery, signingCost]
      exact .liftBind (Sum.inr q₂) _ n ih

private theorem isCostBounded_translatePkg_hash_aux {p : ℕ} {G Msg Ch α : Type}
    (ι : Ch ↪ ZMod p) (zU : ZMod p)
    {prog : OracleComp (ForgerSpec Msg (Msg × G) (ZMod p × Ch) Ch) α} {Q : ℕ}
    (hsum : IsCostBounded (fun q => signingCost q + hashCost q) prog Q) :
    IsCostBounded hashCost (interpret (translatePkgQuery ι zU) prog) Q := by
  induction hsum with
  | pure a n => exact .pure a n
  | liftBind q cont n _ ih =>
    rw [interpret_bind, interpret_query]
    cases q with
    | inl m =>
      simp only [translatePkgQuery, signingCost, hashCost, Nat.add_zero, bind_assoc, pure_bind]
      refine .liftBind (Sum.inl m) _ (n + 1) fun sig => ?_
      simpa only [hashCost] using
        (.liftBind (Sum.inr (m, sig.1)) _ n fun h => ih (sig.2 - ι h * zU, h))
    | inr q₂ =>
      simp only [translatePkgQuery, signingCost, hashCost, Nat.zero_add]
      exact .liftBind (Sum.inr q₂) _ n ih

/-- Query-budget preservation: a `(Qs, Qh2)`-bounded compromised-PKG adversary yields a
`(Qs, Qs + Qh2)`-bounded Schnorr ROM forger. -/
theorem compromisedPkgToSchnorrForger_callBounded {p t k : ℕ} {G ID Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G]
    (P : G) (ι : Ch ↪ ZMod p) (A : CompromisedPKGForger p t k G ID Msg Ch)
    {Qs Qh2 : ℕ} (hA : A.CallBounded Qs Qh2) :
    (compromisedPkgToSchnorrForger P ι A).CallBounded Qs (Qs + Qh2) := by
  intro Y coins
  have ⟨hs, hh⟩ := hA (-Y) coins
  constructor
  · exact (isCostBounded_translatePkg_signing ι _ hs).bind fun _ => .pure _ 0
  · exact (isCostBounded_translatePkg_hash_aux ι _ (hs.add hh)).bind fun _ => .pure _ 0

/-- Exact per-step simulation identity: running `translatePkgQuery ι zU` against
`ROMSignature.handler (schnorrROMScheme ι P) (α, α • P)` has the exact same law as running
`compromisedPkgHandler P ι (cmpKey (-α) zU)`. -/
private theorem run_interpret_translatePkgQuery {p : ℕ} [Fact p.Prime] {G Msg Ch α : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype Ch] [Nonempty Ch]
    (P : G) (ι : Ch ↪ ZMod p) (a zU : ZMod p)
    (prog : OracleComp (ForgerSpec Msg (Msg × G) (ZMod p × Ch) Ch) α)
    (st : List ((Msg × G) × Ch) × List Msg) :
    (interpret (ROMSignature.handler (schnorrROMScheme ι P) (a, a • P))
      (interpret (translatePkgQuery ι zU) prog)).run st =
    (interpret (compromisedPkgHandler P ι (cmpKey (-a) zU)) prog).run st := by
  induction prog generalizing st with
  | pure x => rfl
  | liftBind q cont ih =>
    rcases st with ⟨cache, signed⟩
    change (interpret (ROMSignature.handler (schnorrROMScheme ι P) (a, a • P))
      (interpret (translatePkgQuery ι zU) (OracleComp.query q >>= cont))).run (cache, signed) =
      (interpret (compromisedPkgHandler P ι (cmpKey (-a) zU))
        (OracleComp.query q >>= cont)).run (cache, signed)
    simp only [interpret_bind, interpret_query, StateT.run_bind, PMF.monad_bind_eq_bind]
    cases q with
    | inl m =>
      simp only [translatePkgQuery, interpret_bind, interpret_query, interpret_pure,
        StateT.run_bind, StateT.run_pure, cmpKey_eq_add,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      conv_lhs =>
        arg 1
        simp only [ROMSignature.handler, schnorrROMScheme, fiatShamir, schnorr, linear,
          LinearMap.toSpanSingleton_apply, interpret_map, interpret_query, StateT.run_map,
          PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
          Function.Embedding.refl_apply, Function.comp_apply]
      simp only [StateT.run, ROMSignature.handler, compromisedPkgHandler_inl,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      simp only [Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun hc hhc => ?_
      have hlook : hc.2.lookup (m, r • P) = some hc.1 := lookup_of_mem_support_oracle hhc
      have hrun : oracle Ch (m, r • P) hc.2 = PMF.pure (hc.1, hc.2) :=
        run_oracle_of_lookup_eq_some hlook
      rw [hrun, PMF.pure_bind]
      have hscalar : r + ι hc.1 * a - ι hc.1 * zU = r - ι hc.1 * (-a + zU) := by ring
      simpa only [smul_eq_mul, hscalar, cmpKey_eq_add, StateT.run] using
        ih (r - ι hc.1 * (-a + zU), hc.1) (hc.2, m :: signed)
    | inr q₂ =>
      simp only [translatePkgQuery, interpret_query, StateT.run, ROMSignature.handler,
        compromisedPkgHandler_inr, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
        PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun hc => ?_)
      exact ih hc.1 (hc.2, signed)

/-- The compromised-PKG winning probability is bounded above by the `schnorrROMScheme` EUF-CMA
winning probability of `compromisedPkgToSchnorrForger`. -/
theorem succProbability_compromisedPkgGame_le_schnorr {p t k : ℕ} [Fact p.Prime]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (A : CompromisedPKGForger p t k G ID Msg Ch) :
    Game.succProbability (compromisedPkgGame P ι A) ≤
      Game.succProbability (eufCmaGame (schnorrROMScheme ι P)
        (compromisedPkgToSchnorrForger P ι A)) := by
  change (compromisedPkgGame P ι A true).toNNReal ≤
    (eufCmaGame (schnorrROMScheme ι P) (compromisedPkgToSchnorrForger P ι A) true).toNNReal
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rw [compromisedPkgGame_eq_bind, userKeyGen_eq_schnorrKeyGen]
  unfold eufCmaGame compromisedPkgToSchnorrForger schnorrKeyGen
  rw [show (schnorrROMScheme (M := Msg) ι P).keyGen =
      (PMF.uniformOfFintype (ZMod p)).map fun a => (a • P, (a, a • P)) by
    simp [schnorrROMScheme, fiatShamir, schnorrKeyGen, PMF.map_comp, Function.comp_def]]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map]
  rw [← PMF.uniformOfFintype_bind_equiv (Equiv.neg (ZMod p))]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun a _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun coins _ => ?_
  simp only [Equiv.neg_apply, neg_smul, interpret_bind,
    interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  rw [run_interpret_translatePkgQuery P ι a (A.issue (-(a • P)) coins).2.2.1.partialSecret
    (A.forge (A.issue (-(a • P)) coins).2.2.2) ([], [])]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun res _ => ?_
  rcases res with ⟨⟨mStar, sigStar⟩, cache, signed⟩
  simp only [schnorrROMScheme, fiatShamir, interpret_map, interpret_query, StateT.run_map,
    PMF.monad_map_eq_map, PMF.bind_map, Function.Embedding.refl_apply]
  dsimp only [StateT.run]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun vh _ => ?_
  set issueOut := A.issue (-(a • P)) coins
  set mpk := issueOut.1
  set idx := issueOut.2.1
  set out := issueOut.2.2.1
  by_cases hwin : arisPartialKeyVerify P mpk (-(a • P)) idx out = true ∧
      sigStar.2 = vh.1 ∧ mStar ∉ signed
  · obtain ⟨haris, hch, hnotmem⟩ := hwin
    have haris' : arisPartialKeyVerify P mpk ((-a) • P) idx out = true := by
      simpa [neg_smul] using haris
    have hpk := cmpKey_effectivePK_eq P mpk (-a) idx out haris'
    have hsch : (sigStar.1 + ι sigStar.2 * out.partialSecret) • P =
        (sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idx out.combinedComm) +
          ι vh.1 • (a • P) := by
      rw [← hch, ← hpk, cmpKey_eq_add, smul_smul, smul_smul, ← add_smul, ← add_smul]
      congr 1
      ring
    have hver : (schnorr ι P).verify (a • P)
        (sigStar.1 • P + ι sigStar.2 • e2ibsEffectivePK mpk idx out.combinedComm)
        vh.1 (sigStar.1 + ι sigStar.2 * out.partialSecret) = true := by
      simp only [schnorr, linear, LinearMap.toSpanSingleton_apply, id, decide_eq_true_eq]
      exact hsch
    simp [haris, hch, hnotmem, hch ▸ hver]
  · have hneg : ¬((arisPartialKeyVerify P mpk (-(a • P)) idx out = true ∧ sigStar.2 = vh.1) ∧
        mStar ∉ signed) := fun ⟨⟨h1, h2⟩, h3⟩ => hwin ⟨h1, h2, h3⟩
    simp [hneg]

/-- **Corollary 1 (`main.tex:482-488`) — Robust security of Algorithm 2 against a compromised
PKG**: for any prime-order group `(G, P)` with `P ≠ 0` and any `(Qs, Qh2)`-bounded adaptive
compromised-PKG adversary `A`, the probability that `A` forges a valid `E2IBS` signature under
Algorithm 2 (`alg:IBS_lawful`) is bounded by the Bellare–Neven forking reduction to ECDL:
`Qs * (2 * Qs + Qh2) / p + (Qs + Qh2 + 1) / |Ch| + √((Qs + Qh2 + 1) * Pr[ECDL(C)])`. -/
theorem alg2_robust_security_compromised_pkg {p t k : ℕ} [Fact p.Prime]
    {G ID Msg Ch : Type} [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G]
    [DecidableEq Msg] [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    {P : G} (hP : P ≠ 0) (ι : Ch ↪ ZMod p)
    (A : CompromisedPKGForger p t k G ID Msg Ch) {Qs Qh2 : ℕ} (hA : A.CallBounded Qs Qh2) :
    (Game.succProbability (compromisedPkgGame P ι A) : ℝ) ≤
      (Qs : ℝ) * (2 * Qs + Qh2) / p + ((Qs + Qh2 : ℕ) + 1 : ℝ) / Fintype.card Ch +
        √(((Qs + Qh2 : ℕ) + 1 : ℝ) *
          Game.succProbability (ecdlGame P (compromisedPkgEcdlSolver P ι A Qs Qh2))) := by
  have h1 : (Game.succProbability (compromisedPkgGame P ι A) : ℝ) ≤
      Game.succProbability (eufCmaGame (schnorrROMScheme ι P)
        (compromisedPkgToSchnorrForger P ι A)) := by
    exact_mod_cast succProbability_compromisedPkgGame_le_schnorr P ι A
  have h2 := schnorr_succProbability_eufCmaGame_le_ideal (ι := ι) hP
    (compromisedPkgToSchnorrForger P ι A) (compromisedPkgToSchnorrForger_callBounded P ι A hA)
  have hecdl : ecdlGame P (compromisedPkgEcdlSolver P ι A Qs Qh2) =
      oneWayGame (schnorrKeyGen P) (fun α u => α • P = u)
        (FiatShamir.reduction (Function.Embedding.refl _) (schnorr ι P)
          (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod p) G P) id ι)
          (linearExtract ι) 0 (compromisedPkgToSchnorrForger P ι A) Qs (Qs + Qh2)) :=
    ecdlGame_negSolver P _
  rw [hecdl]
  have hring : (Qs : ℝ) * ((Qs : ℝ) + ((Qs + Qh2 : ℕ) : ℝ)) = (Qs : ℝ) * (2 * Qs + Qh2) := by
    push_cast; ring
  have hle := h1.trans h2
  rw [hring] at hle
  exact hle

/-- **Asymptotic `Negligible` form of Corollary 1 (`main.tex:482-488`)**: if the query counts
`Qs, Qh2` are polynomially bounded, `1 / p` and `1 / |Ch|` are negligible, and the constructed
ECDL solver `compromisedPkgEcdlSolver` succeeds with negligible probability, then the
compromised-PKG adversary succeeds with negligible probability. -/
theorem alg2_robust_security_negligible
    {p t k : ℕ → ℕ} [∀ n, Fact (p n).Prime]
    {G ID Msg Ch : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (p n)) (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, DecidableEq (Msg n)] [∀ n, Fintype (Ch n)] [∀ n, Nonempty (Ch n)]
    [∀ n, DecidableEq (Ch n)]
    (P : ∀ n, G n) (hP : ∀ n, P n ≠ 0) (ι : ∀ n, Ch n ↪ ZMod (p n))
    (A : ∀ n, CompromisedPKGForger (p n) (t n) (k n) (G n) (ID n) (Msg n) (Ch n))
    {Qs Qh2 : ℕ → ℕ} (hA : ∀ n, (A n).CallBounded (Qs n) (Qh2 n))
    (hQs : PolynomiallyBounded Qs) (hQh2 : PolynomiallyBounded Qh2)
    (hp : Negligible fun n => (1 / (p n : ℝ≥0)))
    (hCh : Negligible fun n => (1 / (Fintype.card (Ch n) : ℝ≥0)))
    (hECDL : Negligible fun n =>
      Game.succProbability (ecdlGame (P n) (compromisedPkgEcdlSolver (P n) (ι n) (A n)
        (Qs n) (Qh2 n)))) :
    Negligible fun n => Game.succProbability (compromisedPkgGame (P n) (ι n) (A n)) := by
  have hQ1 : PolynomiallyBounded (fun n => Qs n * (2 * Qs n + Qh2 n)) :=
    hQs.mul ((PolynomiallyBounded.const 2 |>.mul hQs).add hQh2)
  have hQ2 : PolynomiallyBounded (fun n => Qs n + Qh2 n + 1) :=
    (hQs.add hQh2).add (PolynomiallyBounded.const 1)
  have hterm1 : Negligible fun n =>
      ((Qs n * (2 * Qs n + Qh2 n) : ℕ) : ℝ≥0) * (1 / (p n : ℝ≥0)) :=
    hp.polynomiallyBounded_mul hQ1
  have hterm2 : Negligible fun n =>
      ((Qs n + Qh2 n + 1 : ℕ) : ℝ≥0) * (1 / (Fintype.card (Ch n) : ℝ≥0)) :=
    hCh.polynomiallyBounded_mul hQ2
  have hterm3 : Negligible fun n =>
      NNReal.sqrt (((Qs n + Qh2 n + 1 : ℕ) : ℝ≥0) *
        Game.succProbability (ecdlGame (P n) (compromisedPkgEcdlSolver (P n) (ι n) (A n)
          (Qs n) (Qh2 n)))) :=
    (hECDL.polynomiallyBounded_mul hQ2).sqrt
  refine negligible_of_le ((hterm1.add_fun hterm2).add_fun hterm3) fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hbound := alg2_robust_security_compromised_pkg (hP n) (ι n) (A n) (hA n)
  refine hbound.trans_eq ?_
  push_cast
  ring

/-! ## Section 5: 5G Broadcast Authentication Protocol Instantiation (`main.tex:536-601`) -/

/-- **5G base-station identity `U_BS` (`main.tex:537, 569`)**: concatenation of a 36-bit
`NRCell_ID` and a 32-bit key-expiry timestamp (`68` bits total, fitting in `9` bytes). -/
@[ext] structure BSIdentity where
  /-- 36-bit 5G `NRCell_ID` uniquely identifying a base station (`main.tex:537`). -/
  nrCellId : Fin (2 ^ 36)
  /-- 32-bit expiry timestamp for the base station's key pair (`main.tex:537`). -/
  expiryTimestamp : Fin (2 ^ 32)
  deriving DecidableEq

/-- Total bit length of `U_BS = NRCell_ID ‖ Expiry_Timestamp` (`36 + 32 = 68` bits) fits in at
most `9` bytes (`main.tex:537`). -/
theorem bsIdentity_bitLength_le_nine_bytes : 36 + 32 ≤ 9 * 8 := by decide

/-- **Relay-attack time-bounding parameters (`main.tex:600`)**: validity window
`Δt = Δt_conf + Δt_sign` combining configuration-specific transmission delay and cryptographic
signature delay. -/
@[ext] structure TimeBoundParams where
  /-- Configuration-specific transmission delay `Δt_conf`. -/
  deltaConf : ℕ
  /-- Cryptographic signing delay `Δt_sign`. -/
  deltaSign : ℕ

/-- Total broadcast validity window `Δt = Δt_conf + Δt_sign` (`main.tex:600`). -/
@[expose] def TimeBoundParams.validityWindow (tb : TimeBoundParams) : ℕ :=
  tb.deltaConf + tb.deltaSign

/-- **5G UE Broadcast Verification (`main.tex:583-590, 600`)**: verifies (1) base-station key
freshness `tCurrent < u.expiryTimestamp.val`, (2) time-bounded relay protection
`tCurrent < tSign + tb.validityWindow`, and (3) `E2IBS.Verify` on `(mib, sib1, tSign, tb)`! -/
@[expose] def verify5GBroadcast {p t k : ℕ} {G Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (mpk : Fin t → G)
    (u : BSIdentity) (comm : G) (msg : Msg) (tSign tCurrent : ℕ) (tb : TimeBoundParams)
    (sig : ZMod p × Ch) :
    OracleComp (TwoOracleSpec (BSIdentity × G) (Fin k → Fin t) ((Msg × ℕ × ℕ) × G) Ch) Bool :=
  if tCurrent < u.expiryTimestamp.val ∧ tCurrent < tSign + tb.validityWindow then
    e2ibsVerify P ι mpk u comm (msg, tSign, tb.validityWindow) sig
  else
    pure false

/-- **Expired-key rejection (`main.tex:336, 584`)**: if the current time has reached or passed
the base station's expiry timestamp, `verify5GBroadcast` unconditionally rejects. -/
theorem verify5GBroadcast_rejects_expired {p t k : ℕ} {G Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (mpk : Fin t → G)
    (u : BSIdentity) (comm : G) (msg : Msg) (tSign tCurrent : ℕ) (tb : TimeBoundParams)
    (sig : ZMod p × Ch) (hexp : u.expiryTimestamp.val ≤ tCurrent) :
    verify5GBroadcast (k := k) P ι mpk u comm msg tSign tCurrent tb sig = pure false := by
  have hnot : ¬ (tCurrent < u.expiryTimestamp.val ∧ tCurrent < tSign + tb.validityWindow) :=
    fun h => Nat.not_lt.mpr hexp h.1
  simp [verify5GBroadcast, hnot]

/-- **Delayed/relayed message rejection (`main.tex:600`)**: if the message arrives at or after
`tSign + Δt_conf + Δt_sign`, `verify5GBroadcast` unconditionally rejects. -/
theorem verify5GBroadcast_rejects_relayed {p t k : ℕ} {G Msg Ch : Type}
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (mpk : Fin t → G)
    (u : BSIdentity) (comm : G) (msg : Msg) (tSign tCurrent : ℕ) (tb : TimeBoundParams)
    (sig : ZMod p × Ch) (hrel : tSign + tb.validityWindow ≤ tCurrent) :
    verify5GBroadcast (k := k) P ι mpk u comm msg tSign tCurrent tb sig = pure false := by
  have hnot : ¬ (tCurrent < u.expiryTimestamp.val ∧ tCurrent < tSign + tb.validityWindow) :=
    fun h => Nat.not_lt.mpr hrel h.2
  simp [verify5GBroadcast, hnot]

/-- **5G broadcast completeness (`main.tex:555-590, 600`)**: a non-expired, timely broadcast signed
honestly by a base station with its extracted `E2IBS` key always passes `verify5GBroadcast`. -/
theorem verify5GBroadcast_accepts_honest {p t k : ℕ} [NeZero p] [NeZero t]
    {Key G Msg Ch : Type} [Fintype Key] [Nonempty Key]
    [AddCommGroup G] [Module (ZMod p) G] [DecidableEq G] [DecidableEq Msg]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    (P : G) (ι : Ch ↪ ZMod p) (F : Key → (Fin t ⊕ BSIdentity) → ZMod p)
    (u : BSIdentity) (msg : Msg) (tSign tCurrent : ℕ) (tb : TimeBoundParams)
    (hfresh : tCurrent < u.expiryTimestamp.val)
    (htimely : tCurrent < tSign + tb.validityWindow)
    {keys : Key × (Fin t → G)}
    (hkeys : keys ∈ (e2ibsScheme (k := k) (Msg := Msg × ℕ × ℕ) P ι F).setup.support)
    (caches : List ((BSIdentity × G) × (Fin k → Fin t)) × List (((Msg × ℕ × ℕ) × G) × Ch))
    {ext : (ZMod p × G) ×
      (List ((BSIdentity × G) × (Fin k → Fin t)) × List (((Msg × ℕ × ℕ) × G) × Ch))}
    (hext : ext ∈ ((interpret (twoOracle (Fin k → Fin t) Ch)
      ((e2ibsScheme (k := k) (Msg := Msg × ℕ × ℕ) P ι F).extract keys.1 u ())).run caches).support)
    (r : ZMod p)
    {signed : (ZMod p × Ch) ×
      (List ((BSIdentity × G) × (Fin k → Fin t)) × List (((Msg × ℕ × ℕ) × G) × Ch))}
    (hsigned : signed ∈ ((interpret (twoOracle (Fin k → Fin t) Ch)
      ((e2ibsScheme (k := k) (Msg := Msg × ℕ × ℕ) P ι F).sign ext.1.1
        (msg, tSign, tb.validityWindow) r)).run ext.2).support)
    {verified : Bool ×
      (List ((BSIdentity × G) × (Fin k → Fin t)) × List (((Msg × ℕ × ℕ) × G) × Ch))}
    (hverified : verified ∈ ((interpret (twoOracle (Fin k → Fin t) Ch)
      (verify5GBroadcast P ι keys.2 u ext.1.2 msg tSign tCurrent tb signed.1)).run
      signed.2).support) :
    verified.1 = true := by
  have hcond : tCurrent < u.expiryTimestamp.val ∧ tCurrent < tSign + tb.validityWindow :=
    ⟨hfresh, htimely⟩
  simp only [verify5GBroadcast, hcond, and_self, ↓reduceIte] at hverified
  exact e2ibsScheme_correct (k := k) (Msg := Msg × ℕ × ℕ) P ι F keys hkeys u ()
    (by
      change () ∈ (PMF.pure ()).support
      exact (PMF.mem_support_pure_iff () ()).mpr rfl) caches ext hext
    (msg, tSign, tb.validityWindow) r
    (PMF.mem_support_uniformOfFintype r) signed hsigned verified hverified

/-- **5G SIB1 communication overhead accounting (`main.tex:514, 531, 667`)**: the over-the-air
authentication payload (`64`B signature + `9`B `U_BS` + `32`B `PK_BS` + `4`B timestamp + `2`B `Δt`)
equals `111` bytes, strictly less than `Schnorr-HIBS` (`150` bytes) and within the `372`-byte
SIB1 message limit. -/
theorem e2ibs_5g_communication_overhead :
    64 + 9 + 32 + 4 + 2 = 111 ∧ 111 < 150 ∧ 111 ≤ 372 := by decide

end Papers.arxiv_2502_04915
