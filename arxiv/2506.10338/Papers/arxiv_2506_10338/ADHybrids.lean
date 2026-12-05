module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10338.ADConstruction
public import Papers.arxiv_2506_10338.SSReductions
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Adaptive CCA Hybrid Games, OTS Forgery Hop, and SKE OMI Reductions (Section 5.2)

This module formalizes the hybrid game sequence `G₀, G₁, G₂, G₃, G₄` (and their challenge-`VK*`
rejecting counterparts `G₀', …, G₄'`) for Theorem 5.2 of Kwangsu Lee, *Adaptive Chosen-Ciphertext
Security of Distributed Broadcast Encryption* (`arXiv:2506.10338`), together with:

- Stateful identical-until-bad oracle detection (`runStateDetect`) extending `runDetect` to
  stateful `StateT σ ProbComp` oracles.
- Equivalence of `G₀` with the AD-CCA experiment of `DBE_AD` (`eval_adGameWorld_g0_eq_adCcaWorld`).
- Zero adversary advantage in the final games `G₄` and `G₄'` (`adGameExpOpt_g4_advantage_eq_zero`).
- Strong unforgeability (OTS SUF) forgery reduction (`adOtsForgerExp`,
  `adGameExp_noVK_advantage_le`) bounding the gap between each `G_j` and `G_j'`.
- Lemma 5.4 (`lem:dbe-adcca-g2-g3`): SKE OMI reduction between `G₂` and `G₃` (and `G₂'` and `G₃'`).
- Lemma 5.5 (`lem:dbe-adcca-g3-g4`): SKE OMI reduction between `G₃` and `G₄` (and `G₃'` and `G₄'`).

## Main definitions

- `Papers.arxiv_2506_10338.ADGameMode`, `adGameChallengeBody`, `adGameWorldOpt`, `adGameExpOpt`:
  unified hybrid games `G₀..G₄` (`rejectVK = false`) and `G₀'..G₄'` (`rejectVK = true`).
- `Papers.arxiv_2506_10338.adOtsForgerExp`: explicit one-time signature forger (`B₂`, Lemma 5.2).
- `Papers.arxiv_2506_10338.adOmiAdversary23`, `adOmiAdversary34`: explicit SKE OMI adversaries
  for Lemmas 5.4 and 5.5.

## Main results

- `Papers.arxiv_2506_10338.eval_adGameWorld_g0_eq_adCcaWorld`: `G₀` equals `adCcaWorld`.
- `Papers.arxiv_2506_10338.adGameExpOpt_g4_advantage_eq_zero`: `Adv^{G₄} = Adv^{G₄'} = 0`.
- `Papers.arxiv_2506_10338.adGameExp_noVK_advantage_le`: `|Pr[G_j] - Pr[G_j']| ≤ Adv^{SUF}`.
- `Papers.arxiv_2506_10338.adCca_g2_g3_eq`: Lemma 5.4 (`lem:dbe-adcca-g2-g3`).
- `Papers.arxiv_2506_10338.adCca_g3_g4_eq`: Lemma 5.5 (`lem:dbe-adcca-g3-g4`).
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

private theorem bind_apply_le_add_bind' {α : Type} (p : PMF α) (f g h : α → PMF Bool)
    (hle : ∀ a, f a true ≤ g a true + h a true) :
    (p.bind f) true ≤ (p.bind g) true + (p.bind h) true := by
  simp only [PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun a ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hle a) zero_le

/-! ### Stateful Identical-Until-Bad Oracle Detection -/

section StateDetect

variable {Q σ α : Type} {spec : OracleSpec Q}

/-- Stateful wrapper for an oracle `O : (q : Q) → StateT σ ProbComp (spec q)` that records the
first query `q` for which `isBad q st = true` on the pre-query state `st`. -/
@[expose] def runStateDetectHandler (O : (q : Q) → StateT σ ProbComp (spec q))
    (isBad : Q → σ → Bool) (q : Q) : StateT (σ × Option Q) ProbComp (spec q) := fun ⟨st, bad⟩ ↦ do
  let (r, st') ← (O q).run st
  let bad' := bad.elim (if isBad q st then some q else none) some
  return (r, (st', bad'))

/-- Run `prog` against a stateful oracle `O` starting at `st₀`, returning `((a, st'), bad)` where
`bad` records the first query satisfying `isBad`. -/
@[expose] def runStateDetect (O : (q : Q) → StateT σ ProbComp (spec q))
    (isBad : Q → σ → Bool) (prog : ProbOracleComp spec α) (st₀ : σ) :
    ProbComp ((α × σ) × Option Q) := do
  let (a, (st', bad)) ← (prog.runState (runStateDetectHandler O isBad)).run (st₀, none)
  return ((a, st'), bad)

private theorem runState_step_inl (O : (q : Q) → StateT σ ProbComp (spec q)) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp spec α) (s : σ) :
    (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O).run s =
    ProbComp.unifFin n >>= fun x ↦ (ProbOracleComp.runState (cont x) O).run s := by
  rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
  have hq : ProbOracleComp.runState (OracleComp.query (Sum.inl n) : ProbOracleComp spec _) O =
      StateT.lift (ProbComp.unifFin n) := by
    rw [ProbOracleComp.runState, OracleComp.interpret_query]
  rw [hq]
  simp [StateT.run_bind]

private theorem runState_step_inr (O : (q : Q) → StateT σ ProbComp (spec q)) (q : Q)
    (cont : spec q → ProbOracleComp spec α) (s : σ) :
    (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont) O).run s =
    (O q).run s >>= fun p ↦ (ProbOracleComp.runState (cont p.1) O).run p.2 := by
  rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
  have hq : ProbOracleComp.runState (OracleComp.query (Sum.inr q) : ProbOracleComp spec _) O =
      O q := by
    rw [ProbOracleComp.runState, OracleComp.interpret_query]
  rw [hq, StateT.run_bind]

private theorem runStateDetect_step_inr (O : (q : Q) → StateT σ ProbComp (spec q))
    (isBad : Q → σ → Bool) (q : Q) (cont : spec q → ProbOracleComp spec α) (s : σ × Option Q) :
    (ProbOracleComp.runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)
      (runStateDetectHandler O isBad)).run s =
    (O q).run s.1 >>= fun p ↦
      (ProbOracleComp.runState (cont p.1) (runStateDetectHandler O isBad)).run
        (p.2, s.2.elim (if isBad q s.1 then some q else none) some) := by
  rw [runState_step_inr]
  simp only [runStateDetectHandler, StateT.run, bind_assoc, pure_bind]

private theorem runStateDetect_apply (O : (q : Q) → StateT σ ProbComp (spec q))
    (isBad : Q → σ → Bool) (prog : ProbOracleComp spec α) (st₀ : σ)
    (a : α) (st' : σ) (o : Option Q) :
    ProbComp.eval (runStateDetect O isBad prog st₀) ((a, st'), o) =
      ProbComp.eval ((prog.runState (runStateDetectHandler O isBad)).run (st₀, none))
        (a, (st', o)) := by
  simp only [runStateDetect, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
  rw [tsum_eq_single (a, (st', o))]
  · simp
  · intro ⟨a', st'', o'⟩ hne
    simp only [PMF.pure_apply]
    split_ifs with h
    · exfalso; apply hne
      rcases Prod.mk.inj h with ⟨h1, rfl⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rfl
    · simp

/-- Dropping the recorded bad query from `runStateDetect` recovers `(prog.runState O).run st₀`. -/
theorem eval_runStateDetect_map_fst (O : (q : Q) → StateT σ ProbComp (spec q))
    (isBad : Q → σ → Bool) (prog : ProbOracleComp spec α) (st₀ : σ) :
    (ProbComp.eval (runStateDetect O isBad prog st₀)).map Prod.fst =
      ProbComp.eval ((prog.runState O).run st₀) := by
  have hgen : ∀ (s : σ × Option Q),
      (ProbComp.eval ((prog.runState (runStateDetectHandler O isBad)).run s)).map
        (fun p ↦ (p.1, p.2.1)) = ProbComp.eval ((prog.runState O).run s.1) := by
    induction prog using OracleComp.induction with
    | pure a => intro s; simp [ProbOracleComp.runState]
    | query_bind q cont ih =>
      intro s
      rcases q with n | q
      · rw [runState_step_inl, runState_step_inl]
        simp only [ProbComp.eval_bind, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun x ↦ ih x s)
      · rw [runStateDetect_step_inr, runState_step_inr]
        simp only [ProbComp.eval_bind, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun p ↦ ih p.1 _)
  rw [← hgen (st₀, none)]
  simp only [runStateDetect, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rfl

/-- If two stateful oracles agree on every `(q, st)` with `isBad q st = false`, then
`runStateDetect` assigns identical probabilities to every clean outcome `(x, none)`. -/
theorem eval_runStateDetect_none_eq {O₁ O₂ : (q : Q) → StateT σ ProbComp (spec q)}
    {isBad : Q → σ → Bool}
    (hagree : ∀ q st, isBad q st = false →
      ProbComp.eval ((O₁ q).run st) = ProbComp.eval ((O₂ q).run st))
    (prog : ProbOracleComp spec α) (st₀ : σ) (x : α × σ) :
    ProbComp.eval (runStateDetect O₁ isBad prog st₀) (x, none) =
      ProbComp.eval (runStateDetect O₂ isBad prog st₀) (x, none) := by
  rcases x with ⟨a, st'⟩
  rw [runStateDetect_apply, runStateDetect_apply]
  have habsorb : ∀ (O : (q : Q) → StateT σ ProbComp (spec q)) (p' : ProbOracleComp spec α)
      (st : σ) (q0 : Q),
      ProbComp.eval ((p'.runState (runStateDetectHandler O isBad)).run (st, some q0))
        (a, (st', none)) = 0 := by
    intro O p'
    induction p' using OracleComp.induction with
    | pure b => intro st q0; simp [ProbOracleComp.runState]
    | query_bind q cont ih =>
      intro st q0
      rcases q with n | q
      · rw [runState_step_inl, ProbComp.eval_bind, PMF.bind_apply]
        simp [ih _ st q0]
      · rw [runStateDetect_step_inr, ProbComp.eval_bind, PMF.bind_apply]
        simp [ih _ _ q0]
  suffices hgen : ∀ (st : σ) (o : Option Q),
      ProbComp.eval ((prog.runState (runStateDetectHandler O₁ isBad)).run (st, o))
        (a, (st', none)) =
      ProbComp.eval ((prog.runState (runStateDetectHandler O₂ isBad)).run (st, o))
        (a, (st', none)) from hgen st₀ none
  induction prog using OracleComp.induction with
  | pure b => intro st o; rfl
  | query_bind q cont ih =>
    intro st o
    cases o with
    | some q0 =>
      rw [habsorb O₁ _ st q0, habsorb O₂ _ st q0]
    | none =>
      rcases q with n | q
      · rw [runState_step_inl, runState_step_inl, ProbComp.eval_bind, ProbComp.eval_bind,
          PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun y ↦ ?_
        rw [ih y st none]
      · by_cases hb : isBad q st = true
        · rw [runStateDetect_step_inr, runStateDetect_step_inr, ProbComp.eval_bind,
            ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
          simp [hb, habsorb]
        · have hf : isBad q st = false := Bool.eq_false_iff.mpr hb
          rw [runStateDetect_step_inr, runStateDetect_step_inr, ProbComp.eval_bind,
            ProbComp.eval_bind, hagree q st hf, PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun p ↦ ?_
          simp only [Option.elim_none, hf, Bool.false_eq_true, ↓reduceIte]
          rw [ih p.1 p.2 none]

/-- Any query `q` recorded in the `some q` slot of `runStateDetect` satisfies every query-only
property `P` implied by `isBad q st = true`. -/
theorem runStateDetect_some_prop (O : (q : Q) → StateT σ ProbComp (spec q))
    (isBad : Q → σ → Bool) (P : Q → Prop) (hP : ∀ q st, isBad q st = true → P q)
    (prog : ProbOracleComp spec α) (st₀ : σ)
    (x : (α × σ) × Option Q) (hx : x ∈ (ProbComp.eval (runStateDetect O isBad prog st₀)).support)
    (q : Q) (hq : x.2 = some q) : P q := by
  rcases x with ⟨⟨a, st'⟩, o⟩
  subst hq
  rw [PMF.mem_support_iff, runStateDetect_apply] at hx
  have hgen : ∀ (p' : ProbOracleComp spec α) (st : σ) (o : Option Q),
      (∀ q0, o = some q0 → P q0) →
      ProbComp.eval ((p'.runState (runStateDetectHandler O isBad)).run (st, o))
        (a, (st', some q)) ≠ 0 → P q := by
    intro p'
    induction p' using OracleComp.induction with
    | pure b =>
      intro st o ho hne
      simp only [ProbOracleComp.runState, OracleComp.interpret_pure, StateT.run_pure,
        ProbComp.eval_pure, PMF.pure_apply] at hne
      by_cases heq : (a, (st', some q)) = (b, (st, o))
      · rcases Prod.mk.inj heq with ⟨-, h2⟩
        rcases Prod.mk.inj h2 with ⟨-, h3⟩
        exact ho q h3.symm
      · simp [heq] at hne
    | query_bind q' cont ih =>
      intro st o ho hne
      rcases q' with n | q'
      · rw [runState_step_inl, ProbComp.eval_bind, ← PMF.mem_support_iff,
          PMF.mem_support_bind_iff] at hne
        obtain ⟨y, -, hy⟩ := hne
        exact ih y st o ho ((PMF.mem_support_iff _ _).mp hy)
      · rw [runStateDetect_step_inr, ProbComp.eval_bind, ← PMF.mem_support_iff,
          PMF.mem_support_bind_iff] at hne
        obtain ⟨p, -, hp⟩ := hne
        refine ih p.1 p.2 (o.elim (if isBad q' st then some q' else none) some) ?_
          ((PMF.mem_support_iff _ _).mp hp)
        intro q0 hq0
        cases o with
        | some q1 =>
          simp only [Option.elim_some, Option.some.injEq] at hq0
          exact ho q0 (hq0 ▸ rfl)
        | none =>
          simp only [Option.elim_none] at hq0
          split_ifs at hq0 with hb
          · cases hq0; exact hP q' st hb
  exact hgen prog st₀ none (fun _ h ↦ by cases h) hx

end StateDetect

/-! ### Hybrid Games `G₀..G₄` and `G₀'..G₄'` for Section 5.2 -/

/-- Index of the five hybrid games `G₀, G₁, G₂, G₃, G₄` in the proof of Theorem 5.2. -/
inductive ADGameMode : Type where
  /-- `G₀`: real AD-CCA security game (`CT₀ = Enc(CK_{SS,0}, CK)`, `CT₁ = Enc(CK_{SS,1}, CK)`). -/
  | g0
  /-- `G₁`: `CT₀` encrypted under fresh random `RK_{SS,0}`. -/
  | g1
  /-- `G₂`: both `CT₀, CT₁` encrypted under fresh random `RK_{SS,0}, RK_{SS,1}`. -/
  | g2
  /-- `G₃`: `CT₀` encrypts fresh random `RK₀` instead of `CK`. -/
  | g3
  /-- `G₄`: both `CT₀, CT₁` encrypt fresh random `RK₀, RK₁` (zero adversary advantage). -/
  | g4

section ADHybrids

variable {L : ℕ} {PP USK_SS UPK_SS CH_SS K_SS CK CT_SKE VK SK_OTS Sig AU σ : Type}
  [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK]

/-- Phase-1 AD-CCA oracle for `DBE_AD`, parameterized by `rejectVK`: when `rejectVK = true`,
decryption queries carrying `ch.vk = vkStar` return `none` while still recording `i ∈ dq`. -/
@[expose] noncomputable def adPhase1OracleOpt [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (vkStar : VK) (pp : PP)
    (q : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) ProbComp
      (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU q) :=
  fun st ↦
  match q with
  | .genKey i =>
    if i ∉ st.kq then do
      let (sk, pk) ← dbeADGenKey dbeSS i pp
      let st' : ADState L (ADUSK USK_SS) (ADUPK UPK_SS) := {
        st with
        kq := insert i st.kq
        sks := updateFin st.sks i (some sk)
        pks := updateFin st.pks i (some pk)
      }
      return (some pk, st')
    else
      return (none, st)
  | .corrupt i =>
    if i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq then
      return (st.sks i, { st with cq := insert i st.cq })
    else
      return (none, st)
  | .decaps S ch i au =>
    if S ⊆ st.kq \ st.cq ∧ i ∈ S then
      match st.sks i with
      | some sk =>
        if rejectVK && decide (ch.vk = vkStar) then
          return (none, { st with dq := insert i st.dq })
        else do
          let res ← dbeADDecaps dbeSS ske ots S ch i sk (restrictKeys S st.pks) pp au
          return (res, { st with dq := insert i st.dq })
      | none => return (none, st)
    else
      return (none, st)

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
/-- `adPhase1OracleOpt` behavior on key-generation queries. -/
theorem adPhase1OracleOpt_genKey [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (vkStar : VK) (pp : PP) (i : Fin L)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) :
    (adPhase1OracleOpt (AU := AU) dbeSS ske ots rejectVK vkStar pp (.genKey i)).run st =
      if i ∉ st.kq then do
        let (sk, pk) ← dbeADGenKey dbeSS i pp
        let st' : ADState L (ADUSK USK_SS) (ADUPK UPK_SS) :=
          { st with
            kq := insert i st.kq, sks := updateFin st.sks i (some sk),
            pks := updateFin st.pks i (some pk) }
        return (some pk, st')
      else return (none, st) := rfl

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
/-- `adPhase1OracleOpt` behavior on corruption queries. -/
theorem adPhase1OracleOpt_corrupt [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (vkStar : VK) (pp : PP) (i : Fin L)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) :
    (adPhase1OracleOpt (AU := AU) dbeSS ske ots rejectVK vkStar pp (.corrupt i)).run st =
      if i ∈ st.kq ∧ i ∉ st.cq ∧ i ∉ st.dq then
        return (st.sks i, { st with cq := insert i st.cq })
      else return (none, st) := rfl

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
/-- `adPhase1OracleOpt` behavior on decryption queries. -/
theorem adPhase1OracleOpt_decaps [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (vkStar : VK) (pp : PP)
    (S : Finset (Fin L)) (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (au : AU)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) :
    (adPhase1OracleOpt (AU := AU) dbeSS ske ots rejectVK vkStar pp (.decaps S ch i au)).run st =
      if S ⊆ st.kq \ st.cq ∧ i ∈ S then
        match st.sks i with
        | some sk =>
          if rejectVK && decide (ch.vk = vkStar) then
            return (none, { st with dq := insert i st.dq })
          else do
            let res ← dbeADDecaps dbeSS ske ots S ch i sk (restrictKeys S st.pks) pp au
            return (res, { st with dq := insert i st.dq })
        | none => return (none, st)
      else return (none, st) := rfl

/-- Phase-2 AD-CCA oracle for `DBE_AD`, parameterized by `rejectVK`. -/
@[expose] def adPhase2OracleOpt [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (vkStar : VK) (pp : PP)
    (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU) :
    StateT (ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) ProbComp (Option CK) := fun st ↦
  if q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then
    match st.sks q.idx with
    | some sk =>
      if rejectVK && decide (q.header.vk = vkStar) then
        return (none, { st with dq := insert q.idx st.dq })
      else do
        let res ← dbeADDecaps dbeSS ske ots q.users q.header q.idx sk
          (restrictKeys q.users st.pks) pp q.aux
        return (res, { st with dq := insert q.idx st.dq })
    | none => return (none, st)
  else
    return (none, st)

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
/-- State-transition law for `adPhase2OracleOpt`. -/
theorem adPhase2OracleOpt_run [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) :
    (adPhase2OracleOpt dbeSS ske ots rejectVK vkStar pp chStar q).run st =
      if q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar then
        match st.sks q.idx with
        | some sk =>
          if rejectVK && decide (q.header.vk = vkStar) then
            return (none, { st with dq := insert q.idx st.dq })
          else do
            let res ← dbeADDecaps dbeSS ske ots q.users q.header q.idx sk
              (restrictKeys q.users st.pks) pp q.aux
            return (res, { st with dq := insert q.idx st.dq })
        | none => return (none, st)
      else return (none, st) := rfl

/-- Core challenge-message generator for hybrid game `mode ∈ {G₀, G₁, G₂, G₃, G₄}` given `vkStar`.
Returns `(CM*, CK_real)` before signing with `skStar`. -/
@[expose] noncomputable def adGameChallengeBody
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (mode : ADGameMode) (sStar : Finset (Fin L))
    (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (vkStar : VK) :
    ProbComp (ADCM L CH_SS CT_SKE × CK) := do
  let zRaw ← $ᵗ (Fin L → Bool)
  let z := maskBits sStar zRaw
  let s0 := adSubset0 sStar z
  let s1 := adSubset1 sStar z
  let ssPks := expandADKeys pks
  let (ch0, ckSS0) ← dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vkStar
  let (ch1, ckSS1) ← dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vkStar
  let rkSS0 ← $ᵗ K_SS
  let rkSS1 ← $ᵗ K_SS
  let ck ← $ᵗ CK
  let rk0 ← $ᵗ CK
  let rk1 ← $ᵗ CK
  let k0 := match mode with | .g0 => ckSS0 | _ => rkSS0
  let k1 := match mode with | .g0 | .g1 => ckSS1 | _ => rkSS1
  let m0 := match mode with | .g0 | .g1 | .g2 => ck | .g3 | .g4 => rk0
  let m1 := match mode with | .g4 => rk1 | _ => ck
  let ct0 ← ske.cipher.encrypt k0 m0
  let ct1 ← ske.cipher.encrypt k1 m1
  return (⟨ch0, ch1, ct0, ct1, z⟩, ck)

/-- Evaluation law for `adGameChallengeBody`. -/
theorem eval_adGameChallengeBody
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE) (mode : ADGameMode) (sStar : Finset (Fin L))
    (pks : Fin L → Option (ADUPK UPK_SS)) (pp : PP) (vkStar : VK) :
    ProbComp.eval (adGameChallengeBody dbeSS ske mode sStar pks pp vkStar) =
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun zRaw ↦
        let z := maskBits sStar zRaw
        let s0 := adSubset0 sStar z; let s1 := adSubset1 sStar z
        let ssPks := expandADKeys pks
        (ProbComp.eval (dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vkStar)).bind fun ⟨ch0, c0⟩ ↦
          (ProbComp.eval (dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vkStar)).bind fun ⟨ch1, c1⟩ ↦
            (PMF.uniformOfFintype K_SS).bind fun rk0 ↦ (PMF.uniformOfFintype K_SS).bind fun rk1 ↦
              (PMF.uniformOfFintype CK).bind fun ck ↦
                (PMF.uniformOfFintype CK).bind fun r0 ↦ (PMF.uniformOfFintype CK).bind fun r1 ↦
                  let k0 := match mode with | .g0 => c0 | _ => rk0
                  let k1 := match mode with | .g0 | .g1 => c1 | _ => rk1
                  let m0 := match mode with | .g0 | .g1 | .g2 => ck | .g3 | .g4 => r0
                  let m1 := match mode with | .g4 => r1 | _ => ck
                  (ProbComp.eval (ske.cipher.encrypt k0 m0)).bind fun ct0 ↦
                    (ProbComp.eval (ske.cipher.encrypt k1 m1)).bind fun ct1 ↦
                      PMF.pure (⟨ch0, ch1, ct0, ct1, z⟩, ck) := by
  simp only [adGameChallengeBody, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- The `μ`-world of hybrid game `mode` (`rejectVK = false` gives `G_j`; `rejectVK = true` gives
`G_j'`). -/
@[expose] noncomputable def adGameWorldOpt [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (mode : ADGameMode)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ)
    (μ : Bool) : Experiment := do
  let (vkStar, skStar) ← ots.keyGen
  let pp ← dbeSS.setup
  let ((sStar, stA), st) ← ((A.phase1 pp).runState
    (adPhase1OracleOpt dbeSS ske ots rejectVK vkStar pp)).run
      (ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS))
  if sStar ⊆ st.kq \ st.cq then
    let (cmStar, ckReal) ←
      adGameChallengeBody dbeSS ske mode sStar (restrictKeys sStar st.pks) pp vkStar
    let sigStar ← ots.sign skStar cmStar
    let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
    let ckRand ← $ᵗ CK
    let ckChal := if μ then ckRand else ckReal
    let (guess, _) ← ((A.phase2 stA (chStar, ckChal)).runState
      (adPhase2OracleOpt dbeSS ske ots rejectVK vkStar pp chStar)).run st
    return guess
  else
    return false

/-- Bit-guessing experiment for hybrid game `mode` (`rejectVK = false` is `G_j`, `true` is `G_j'`).
-/
@[expose] noncomputable def adGameExpOpt [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (mode : ADGameMode)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) : Experiment :=
  Experiment.guessBit (adGameWorldOpt dbeSS ske ots rejectVK mode A)

/-- Evaluation law for `adGameExpOpt`. -/
theorem eval_adGameExpOpt [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK] (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool) (mode : ADGameMode)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (adGameExpOpt dbeSS ske ots rejectVK mode A) =
      (PMF.uniformOfFintype Bool).bind fun μ ↦
        (ProbComp.eval ots.keyGen).bind fun ⟨vkStar, skStar⟩ ↦
          (ProbComp.eval dbeSS.setup).bind fun pp ↦
            (ProbComp.eval (((A.phase1 pp).runState
              (adPhase1OracleOpt dbeSS ske ots rejectVK vkStar pp)).run
                (ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS)))).bind fun a ↦
              (ProbComp.eval (if a.1.1 ⊆ a.2.kq \ a.2.cq then do
                let (cmStar, ckReal) ← adGameChallengeBody dbeSS ske mode a.1.1
                  (restrictKeys a.1.1 a.2.pks) pp vkStar
                let sigStar ← ots.sign skStar cmStar
                let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
                let ckRand ← $ᵗ CK
                let (guess, _) ← ((A.phase2 a.1.2 (chStar, if μ then ckRand else ckReal)).runState
                  (adPhase2OracleOpt dbeSS ske ots rejectVK vkStar pp chStar)).run a.2
                return guess
              else pure false)).map (· == μ) := by
  simp only [adGameExpOpt, Experiment.guessBit, adGameWorldOpt, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_map, PMF.map_bind]

/-! ### Equivalence of `G₀` with `AD-CCA` and Zero Advantage of `G₄`, `G₄'` -/

omit [Fintype K_SS] [Nonempty K_SS] in
private theorem adPhase1OracleOpt_false_eq [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) :
    adPhase1OracleOpt (AU := AU) dbeSS ske ots false vkStar pp =
      adPhase1Oracle (dbeADScheme (AU := AU) dbeSS ske ots) pp := by
  funext q st
  cases q with
  | genKey i => rfl
  | corrupt i => rfl
  | decaps S ch i au =>
    change (adPhase1OracleOpt (AU := AU) dbeSS ske ots false vkStar pp (.decaps S ch i au)).run st =
      (adPhase1Oracle (dbeADScheme (AU := AU) dbeSS ske ots) pp (.decaps S ch i au)).run st
    rw [adPhase1OracleOpt_decaps, adPhase1Oracle_decaps]
    simp only [dbeADScheme_decaps, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · cases st.sks i <;> rfl
    · rfl

omit [Fintype K_SS] [Nonempty K_SS] in
private theorem adPhase2OracleOpt_false_eq [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK) :
    adPhase2OracleOpt (AU := AU) dbeSS ske ots false vkStar pp chStar =
      adPhase2Oracle (dbeADScheme (AU := AU) dbeSS ske ots) pp chStar := by
  funext q st
  change (adPhase2OracleOpt (AU := AU) dbeSS ske ots false vkStar pp chStar q).run st =
    (adPhase2Oracle (dbeADScheme (AU := AU) dbeSS ske ots) pp chStar q).run st
  rw [adPhase2OracleOpt_run, adPhase2Oracle_run]
  simp only [dbeADScheme_decaps, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · cases st.sks q.idx <;> rfl
  · rfl

/-- Game `G₀` (`rejectVK = false`, `mode = .g0`) has the exact same output distribution as
`adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A μ`. -/
theorem eval_adGameWorld_g0_eq_adCcaWorld [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (au₀ : AU)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ)
    (μ : Bool) :
    ProbComp.eval (adGameWorldOpt dbeSS ske ots false .g0 A μ) =
      ProbComp.eval (adCcaWorld (dbeADScheme dbeSS ske ots) au₀ A μ) := by
  rw [eval_adCcaWorld]
  simp only [adGameWorldOpt, dbeADScheme_setup, dbeADScheme_encaps, adPhase1OracleOpt_false_eq,
    adPhase2OracleOpt_false_eq, ProbComp.eval_bind]
  rw [PMF.bind_comm (ProbComp.eval ots.keyGen) (ProbComp.eval dbeSS.setup)]
  refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
  rw [PMF.bind_comm (ProbComp.eval ots.keyGen)]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, stA⟩, st⟩ ↦ ?_)
  by_cases hs : sStar ⊆ st.kq \ st.cq
  · simp only [hs, ↓reduceIte, adGameChallengeBody, eval_dbeADEncaps, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun zRaw ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ⟨ch0, ckSS0⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ⟨ch1, ckSS1⟩ ↦ ?_)
    rw [PMF.bind_const, PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun ck ↦ ?_)
    rw [PMF.bind_const, PMF.bind_const]
  · simp only [hs, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

/-- Game `G₀` bit-guessing experiment equals `adCcaExperiment (dbeADScheme dbeSS ske ots) au₀ A`.
-/
theorem eval_adGameExp_g0_eq_adCcaExperiment [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (au₀ : AU)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (adGameExpOpt dbeSS ske ots false .g0 A) =
      ProbComp.eval (adCcaExperiment (dbeADScheme dbeSS ske ots) au₀ A) := by
  rw [eval_adCcaExperiment]
  simp only [adGameExpOpt, Experiment.eval_guessBit]
  refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
  rw [eval_adGameWorld_g0_eq_adCcaWorld]

/-- In Game `G₄` (and `G₄'`), the `μ = false` and `μ = true` worlds are identically distributed
because neither `CT₀` nor `CT₁` depends on the real session key `CK`. -/
theorem eval_adGameWorldOpt_g4_false_eq_true [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (adGameWorldOpt dbeSS ske ots rejectVK .g4 A false) =
      ProbComp.eval (adGameWorldOpt dbeSS ske ots rejectVK .g4 A true) := by
  simp only [adGameWorldOpt, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, stA⟩, st⟩ ↦ ?_)
  dsimp only
  by_cases hs : sStar ⊆ st.kq \ st.cq
  · simp only [hs, ↓reduceIte, adGameChallengeBody, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun zRaw ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ⟨ch0, ckSS0⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ⟨ch1, ckSS1⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun rkSS0 ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun rkSS1 ↦ ?_)
    -- On RHS (`μ = true`), `ck` is unused and drops out immediately; on LHS (`μ = false`),
    -- commute `ck` past `rk0, rk1, ct0, ct1, sigStar` and drop unused `ckRand`.
    conv_rhs => rw [PMF.bind_const]
    conv_lhs => rw [PMF.bind_comm (PMF.uniformOfFintype CK) (PMF.uniformOfFintype CK)]
    refine congrArg (PMF.bind _) (funext fun rk0 ↦ ?_)
    conv_lhs => rw [PMF.bind_comm (PMF.uniformOfFintype CK) (PMF.uniformOfFintype CK)]
    refine congrArg (PMF.bind _) (funext fun rk1 ↦ ?_)
    conv_lhs => rw [PMF.bind_comm (PMF.uniformOfFintype CK)]
    refine congrArg (PMF.bind _) (funext fun ct0 ↦ ?_)
    conv_lhs => rw [PMF.bind_comm (PMF.uniformOfFintype CK)]
    refine congrArg (PMF.bind _) (funext fun ct1 ↦ ?_)
    conv_lhs => rw [PMF.bind_comm (PMF.uniformOfFintype CK)]
    refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ck ↦ ?_)
    exact PMF.bind_const _ _
  · simp only [hs, ↓reduceIte]

/-- Both `G₄` (`rejectVK = false`) and `G₄'` (`rejectVK = true`) have zero guessing advantage. -/
theorem adGameExpOpt_g4_advantage_eq_zero [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    Game.guessingAdvantage (ProbComp.eval (adGameExpOpt dbeSS ske ots rejectVK .g4 A)) = 0 := by
  have h2 := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
    (adGameWorldOpt dbeSS ske ots rejectVK .g4 A)
  have h0 : Experiment.advantage
      (adGameWorldOpt dbeSS ske ots rejectVK .g4 A false)
      (adGameWorldOpt dbeSS ske ots rejectVK .g4 A true) = 0 := by
    simp only [Experiment.advantage, eval_adGameWorldOpt_g4_false_eq_true, Game.advantage_self]
  rw [h0] at h2
  have hzero : 2 * Game.guessingAdvantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots rejectVK .g4 A)) = 0 := h2.symm
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

/-! ### OTS Strong Unforgeability Reduction (`G_j` vs `G_j'`) -/

/-- Phase-1 bad query predicate: an admissible decryption query whose verification key equals
`vkStar` and whose signature verifies under `vkStar`. -/
@[expose] def adIsBad1 [DecidableEq VK]
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (vkStar : VK)
    (q : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) : Bool :=
  match q with
  | .decaps S ch i _ =>
    decide (S ⊆ st.kq \ st.cq ∧ i ∈ S ∧ (st.sks i).isSome ∧ ch.vk = vkStar ∧
      ots.verify ch.vk ch.cm ch.sig = true)
  | _ => false

/-- Phase-2 bad query predicate: an admissible non-challenge decryption query whose verification
key equals `vkStar` and whose signature verifies under `vkStar`. -/
@[expose] def adIsBad2 [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (vkStar : VK)
    (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) : Bool :=
  decide (q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar ∧
    (st.sks q.idx).isSome ∧ q.header.vk = vkStar ∧
    ots.verify q.header.vk q.header.cm q.header.sig = true)

/-- Explicit one-time signature forger (`B₂` in Lemmas 5.2 and 5.3): runs `A` in game `mode` using
its challenge `vkStar` and at most one signing query on `CM*`, outputting the first valid signature
pair `(CM, σ)` under `vkStar` submitted to the decryption oracle. -/
@[expose] noncomputable def adOtsForgerExp [Inhabited Sig] [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    OTSForger VK (ADCM L CH_SS CT_SKE) Sig := fun vkStar ↦ do
  let pp ← ProbOracleComp.sample dbeSS.setup
  let (((sStar, stA), st), bad1) ← ProbOracleComp.sample
    (runStateDetect (adPhase1OracleOpt dbeSS ske ots false vkStar pp)
      (adIsBad1 ots vkStar) (A.phase1 pp) (ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS)))
  match bad1 with
  | some (.decaps _ ch _ _) => return (ch.cm, ch.sig)
  | some _ =>
    let (cmDum, _) ← ProbOracleComp.sample
      (adGameChallengeBody dbeSS ske mode ∅ (fun _ ↦ none) pp vkStar)
    return (cmDum, default)
  | none =>
    if sStar ⊆ st.kq \ st.cq then
      let (cmStar, ckReal) ← ProbOracleComp.sample
        (adGameChallengeBody dbeSS ske mode sStar (restrictKeys sStar st.pks) pp vkStar)
      let sigStar ← ProbOracleComp.query cmStar
      let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
      let ckRand ← ProbOracleComp.sample ($ᵗ CK)
      let μ ← ProbOracleComp.sample ($ᵗ Bool)
      let ckChal := if μ then ckRand else ckReal
      let (_, bad2) ← ProbOracleComp.sample
        (runStateDetect (adPhase2OracleOpt dbeSS ske ots false vkStar pp chStar)
          (adIsBad2 ots vkStar chStar) (A.phase2 stA (chStar, ckChal)) st)
      match bad2 with
      | some q => return (q.header.cm, q.header.sig)
      | none => return (cmStar, sigStar)
    else
      let (cmDum, _) ← ProbOracleComp.sample
        (adGameChallengeBody dbeSS ske mode ∅ (fun _ ↦ none) pp vkStar)
      return (cmDum, default)

private theorem runLogWith_sample_bind [Inhabited Sig] {α β : Type}
    (O : List (ADCM L CH_SS CT_SKE × Sig) → ADCM L CH_SS CT_SKE → Option (ProbComp Sig))
    (p : ProbComp α) (f : α → ProbOracleComp (fun _ : ADCM L CH_SS CT_SKE ↦ Sig) β)
    (log : List (ADCM L CH_SS CT_SKE × Sig)) :
    ((ProbOracleComp.sample p >>= f).runState (ProbOracleComp.logOracle O)).run log =
      p >>= fun x ↦ ((f x).runState (ProbOracleComp.logOracle O)).run log := by
  rw [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, StateT.run_bind]
  simp

private theorem runLogWith_query_oneTime_nil [Inhabited Sig] {β : Type}
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig) (sk : SK_OTS)
    (m : ADCM L CH_SS CT_SKE)
    (f : Sig → ProbOracleComp (fun _ : ADCM L CH_SS CT_SKE ↦ Sig) β) :
    ((ProbOracleComp.query m >>= f).runState
      (ProbOracleComp.logOracle ((Signer.ofSign ots.sign).oneTime sk))).run [] =
      ots.sign sk m >>= fun sig ↦
        ((f sig).runState
          (ProbOracleComp.logOracle ((Signer.ofSign ots.sign).oneTime sk))).run [(m, sig)] := by
  rw [ProbOracleComp.runState_bind, ProbOracleComp.runState_query, StateT.run_bind]
  simp [ProbOracleComp.logOracle_run, Signer.oneTime_nil, Signer.ofSign_apply, bind_assoc,
    map_eq_bind_pure_comp]

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
private theorem adPhase1OracleOpt_agree_of_not_bad [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP)
    (q : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS))
    (hnb : adIsBad1 ots vkStar q st = false) :
    ProbComp.eval ((adPhase1OracleOpt dbeSS ske ots false vkStar pp q).run st) =
      ProbComp.eval ((adPhase1OracleOpt dbeSS ske ots true vkStar pp q).run st) := by
  cases q with
  | genKey i => rfl
  | corrupt i => rfl
  | decaps S ch i au =>
    simp only [adPhase1OracleOpt, StateT.run, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and]
    by_cases hadm : S ⊆ st.kq \ st.cq ∧ i ∈ S
    · rw [ite_eq_left hadm, ite_eq_left hadm]
      cases hsk : st.sks i with
      | none => rfl
      | some sk =>
        by_cases hvk : ch.vk = vkStar
        · simp only [hvk, decide_true, ↓reduceIte]
          have hvf : ots.verify ch.vk ch.cm ch.sig = false := by
            by_contra hvt
            have hvt' : ots.verify ch.vk ch.cm ch.sig = true := Bool.eq_true_of_not_eq_false hvt
            simp only [adIsBad1, decide_eq_false_iff_not] at hnb
            exact hnb ⟨hadm.1, hadm.2, by simp [hsk], hvk, hvt'⟩
          simp [hvf]
        · simp only [hvk, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [ite_eq_right hadm, ite_eq_right hadm]

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
private theorem adPhase2OracleOpt_agree_of_not_bad [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (q : ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU)
    (st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS))
    (hnb : adIsBad2 ots vkStar chStar q st = false) :
    ProbComp.eval ((adPhase2OracleOpt dbeSS ske ots false vkStar pp chStar q).run st) =
      ProbComp.eval ((adPhase2OracleOpt dbeSS ske ots true vkStar pp chStar q).run st) := by
  simp only [adPhase2OracleOpt, StateT.run, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.true_and]
  by_cases hadm : q.users ⊆ st.kq \ st.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar
  · rw [ite_eq_left hadm, ite_eq_left hadm]
    cases hsk : st.sks q.idx with
    | none => rfl
    | some sk =>
      by_cases hvk : q.header.vk = vkStar
      · simp only [hvk, decide_true, ↓reduceIte]
        have hvf : ots.verify q.header.vk q.header.cm q.header.sig = false := by
          by_contra hvt
          have hvt' : ots.verify q.header.vk q.header.cm q.header.sig = true :=
            Bool.eq_true_of_not_eq_false hvt
          simp only [adIsBad2, decide_eq_false_iff_not] at hnb
          exact hnb ⟨hadm.1, hadm.2.1, hadm.2.2, by simp [hsk], hvk, hvt'⟩
        simp [hvf]
      · simp only [hvk, decide_false, Bool.false_eq_true, ↓reduceIte]
  · rw [ite_eq_right hadm, ite_eq_right hadm]

/-- OTS Forgery Hop (used in Lemmas 5.2 and 5.3 and Theorem 5.2): for every hybrid mode `mode`,
rejecting decryption queries with `ch.vk = vkStar` changes the success probability by at most
`otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots mode A)`. -/
theorem adGameExp_noVK_advantage_le [Inhabited Sig] [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    Experiment.advantage
      (adGameExpOpt dbeSS ske ots false mode A)
      (adGameExpOpt dbeSS ske ots true mode A) ≤
    otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots mode A) := by
  let st0 := ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS)
  -- Rewrite `adGameExpOpt` with `(vkStar, skStar)` and `pp` outside `μ`.
  have hGame (rej : Bool) :
      ProbComp.eval (adGameExpOpt dbeSS ske ots rej mode A) =
      (ProbComp.eval ots.keyGen).bind fun ⟨vkStar, skStar⟩ ↦
        (ProbComp.eval dbeSS.setup).bind fun pp ↦
          (ProbComp.eval (((A.phase1 pp).runState
            (adPhase1OracleOpt dbeSS ske ots rej vkStar pp)).run st0)).bind fun ⟨⟨sStar, stA⟩, st⟩ ↦
              if sStar ⊆ st.kq \ st.cq then
                (ProbComp.eval (adGameChallengeBody dbeSS ske mode sStar
                  (restrictKeys sStar st.pks) pp vkStar)).bind fun ⟨cmStar, ckReal⟩ ↦
                  (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
                    let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
                    (PMF.uniformOfFintype CK).bind fun ckRand ↦
                      (PMF.uniformOfFintype Bool).bind fun μ ↦
                        let ckChal := if μ then ckRand else ckReal
                        (ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
                          (adPhase2OracleOpt dbeSS ske ots rej vkStar pp chStar)).run st)).bind
                            fun p ↦ PMF.pure (p.1 == μ)
              else
                (PMF.uniformOfFintype Bool).bind fun μ ↦ PMF.pure (false == μ) := by
    simp only [adGameExpOpt, Experiment.guessBit, adGameWorldOpt, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_map, PMF.map_bind, st0]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval ots.keyGen)]
    refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval dbeSS.setup)]
    refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, stA⟩, st⟩ ↦ ?_)
    by_cases hs : sStar ⊆ st.kq \ st.cq
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map]
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
      refine congrArg (PMF.bind _) (funext fun ⟨cmStar, ckReal⟩ ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
      refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
    · simp only [hs, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
  -- Evaluate `otsSufExperiment` for `adOtsForgerExp`.
  have hForge :
      ProbComp.eval (otsSufExperiment ots (adOtsForgerExp dbeSS ske ots mode A)) =
      (ProbComp.eval ots.keyGen).bind fun ⟨vkStar, skStar⟩ ↦
        (ProbComp.eval dbeSS.setup).bind fun pp ↦
          (ProbComp.eval (runStateDetect (adPhase1OracleOpt dbeSS ske ots false vkStar pp)
            (adIsBad1 ots vkStar) (A.phase1 pp) st0)).bind fun x ↦
              x.2.elim
                (if x.1.1.1 ⊆ x.1.2.kq \ x.1.2.cq then
                  (ProbComp.eval (adGameChallengeBody dbeSS ske mode x.1.1.1
                    (restrictKeys x.1.1.1 x.1.2.pks) pp vkStar)).bind fun ⟨cmStar, ckReal⟩ ↦
                    (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
                      let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
                      (PMF.uniformOfFintype CK).bind fun ckRand ↦
                        (PMF.uniformOfFintype Bool).bind fun μ ↦
                          let ckChal := if μ then ckRand else ckReal
                          (ProbComp.eval (runStateDetect
                            (adPhase2OracleOpt dbeSS ske ots false vkStar pp chStar)
                            (adIsBad2 ots vkStar chStar)
                            (A.phase2 x.1.1.2 (chStar, ckChal)) x.1.2)).bind fun y ↦
                              y.2.elim
                                (PMF.pure (ots.verify vkStar cmStar sigStar &&
                                  freshPair cmStar sigStar [(cmStar, sigStar)]))
                                (fun q ↦ PMF.pure (ots.verify vkStar q.header.cm q.header.sig &&
                                  freshPair q.header.cm q.header.sig [(cmStar, sigStar)]))
                else
                  (ProbComp.eval (adGameChallengeBody dbeSS ske mode ∅ (fun _ ↦ none) pp
                    vkStar)).bind fun ⟨cmDum, _⟩ ↦
                      PMF.pure (ots.verify vkStar cmDum (default : Sig) &&
                        freshPair cmDum (default : Sig) []))
                (fun q1 ↦ match q1 with
                  | .decaps _ ch _ _ =>
                    PMF.pure (ots.verify vkStar ch.cm ch.sig && freshPair ch.cm ch.sig [])
                  | _ =>
                    (ProbComp.eval (adGameChallengeBody dbeSS ske mode ∅ (fun _ ↦ none) pp
                      vkStar)).bind fun ⟨cmDum, _⟩ ↦
                        PMF.pure (ots.verify vkStar cmDum (default : Sig) &&
                          freshPair cmDum (default : Sig) [])) := by
    simp only [eval_otsSufExperiment, adOtsForgerExp, ProbOracleComp.runLogWith,
      runLogWith_sample_bind, ProbComp.eval_bind, PMF.map_bind, st0]
    refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
    refine congrArg (PMF.bind _) (funext fun ⟨⟨⟨sStar, stA⟩, st⟩, bad1⟩ ↦ ?_)
    cases bad1 with
    | some q1 =>
      cases q1 with
      | genKey _ =>
        simp only [Option.elim_some, runLogWith_sample_bind, ProbOracleComp.runState_pure,
          StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      | corrupt _ =>
        simp only [Option.elim_some, runLogWith_sample_bind, ProbOracleComp.runState_pure,
          StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      | decaps _ ch _ _ =>
        simp only [Option.elim_some, ProbOracleComp.runState_pure, StateT.run_pure,
          ProbComp.eval_pure, PMF.pure_map]
    | none =>
      simp only [Option.elim_none]
      by_cases hs : sStar ⊆ st.kq \ st.cq
      · simp only [hs, ↓reduceIte, runLogWith_sample_bind, runLogWith_query_oneTime_nil,
          ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨cmStar, ckReal⟩ ↦ ?_)
        refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
        refine congrArg (PMF.bind _) (funext fun ckRand ↦ ?_)
        refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
        refine congrArg (PMF.bind _) (funext fun ⟨p2, bad2⟩ ↦ ?_)
        cases bad2 with
        | some q =>
          simp only [Option.elim_some, ProbOracleComp.runState_pure, StateT.run_pure,
            ProbComp.eval_pure, PMF.pure_map]
        | none =>
          simp only [Option.elim_none, ProbOracleComp.runState_pure, StateT.run_pure,
            ProbComp.eval_pure, PMF.pure_map]
      · simp only [hs, ↓reduceIte, runLogWith_sample_bind, ProbOracleComp.runState_pure,
          StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  -- Pointwise identical-until-bad bound for fixed `(vkStar, skStar, pp)`.
  have hinner (vkStar : VK) (skStar : SK_OTS) (pp : PP) :
      let O1F := adPhase1OracleOpt dbeSS ske ots false vkStar pp
      let O1T := adPhase1OracleOpt dbeSS ske ots true vkStar pp
      let O2F := adPhase2OracleOpt dbeSS ske ots false vkStar pp
      let O2T := adPhase2OracleOpt dbeSS ske ots true vkStar pp
      let g1 (O2 : ADCH L CH_SS CT_SKE Sig VK → ADQuery2 L (ADCH L CH_SS CT_SKE Sig VK) AU →
          StateT (ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) ProbComp (Option CK))
          (x : (Finset (Fin L) × σ) × ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) : PMF Bool :=
        if x.1.1 ⊆ x.2.kq \ x.2.cq then
          (ProbComp.eval (adGameChallengeBody dbeSS ske mode x.1.1
            (restrictKeys x.1.1 x.2.pks) pp vkStar)).bind fun ⟨cmStar, ckReal⟩ ↦
            (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
              let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
              (PMF.uniformOfFintype CK).bind fun ckRand ↦
                (PMF.uniformOfFintype Bool).bind fun μ ↦
                  let ckChal := if μ then ckRand else ckReal
                  (ProbComp.eval (((A.phase2 x.1.2 (chStar, ckChal)).runState
                    (O2 chStar)).run x.2)).bind fun p ↦ PMF.pure (p.1 == μ)
        else
          (PMF.uniformOfFintype Bool).bind fun μ ↦ PMF.pure (false == μ)
      let b2 (x : (Finset (Fin L) × σ) × ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) : PMF Bool :=
        if x.1.1 ⊆ x.2.kq \ x.2.cq then
          (ProbComp.eval (adGameChallengeBody dbeSS ske mode x.1.1
            (restrictKeys x.1.1 x.2.pks) pp vkStar)).bind fun ⟨cmStar, ckReal⟩ ↦
            (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
              let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
              (PMF.uniformOfFintype CK).bind fun ckRand ↦
                (PMF.uniformOfFintype Bool).bind fun μ ↦
                  let ckChal := if μ then ckRand else ckReal
                  (ProbComp.eval (runStateDetect (O2F chStar) (adIsBad2 ots vkStar chStar)
                    (A.phase2 x.1.2 (chStar, ckChal)) x.2)).map (·.2.isSome)
        else PMF.pure false
      let μ1F := ProbComp.eval (runStateDetect O1F (adIsBad1 ots vkStar) (A.phase1 pp) st0)
      let fBad : PMF Bool := μ1F.bind fun x ↦ x.2.elim (b2 x.1) fun _ ↦ PMF.pure true
      ((ProbComp.eval (((A.phase1 pp).runState O1F).run st0)).bind (g1 O2F)) true ≤
        ((ProbComp.eval (((A.phase1 pp).runState O1T).run st0)).bind (g1 O2T)) true + fBad true ∧
      ((ProbComp.eval (((A.phase1 pp).runState O1T).run st0)).bind (g1 O2T)) true ≤
        ((ProbComp.eval (((A.phase1 pp).runState O1F).run st0)).bind (g1 O2F)) true + fBad true ∧
      fBad true ≤
        (μ1F.bind fun x ↦
          x.2.elim
            (if x.1.1.1 ⊆ x.1.2.kq \ x.1.2.cq then
              (ProbComp.eval (adGameChallengeBody dbeSS ske mode x.1.1.1
                (restrictKeys x.1.1.1 x.1.2.pks) pp vkStar)).bind fun ⟨cmStar, ckReal⟩ ↦
                (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
                  let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
                  (PMF.uniformOfFintype CK).bind fun ckRand ↦
                    (PMF.uniformOfFintype Bool).bind fun μ ↦
                      let ckChal := if μ then ckRand else ckReal
                      (ProbComp.eval (runStateDetect (O2F chStar) (adIsBad2 ots vkStar chStar)
                        (A.phase2 x.1.1.2 (chStar, ckChal)) x.1.2)).bind fun y ↦
                          y.2.elim
                            (PMF.pure (ots.verify vkStar cmStar sigStar &&
                              freshPair cmStar sigStar [(cmStar, sigStar)]))
                            (fun q ↦ PMF.pure (ots.verify vkStar q.header.cm q.header.sig &&
                              freshPair q.header.cm q.header.sig [(cmStar, sigStar)]))
            else
              (ProbComp.eval (adGameChallengeBody dbeSS ske mode ∅ (fun _ ↦ none) pp vkStar)).bind
                fun ⟨cmDum, _⟩ ↦
                  PMF.pure (ots.verify vkStar cmDum (default : Sig) &&
                    freshPair cmDum (default : Sig) []))
            (fun q1 ↦ match q1 with
              | .decaps _ ch _ _ =>
                PMF.pure (ots.verify vkStar ch.cm ch.sig && freshPair ch.cm ch.sig [])
              | _ =>
                (ProbComp.eval (adGameChallengeBody dbeSS ske mode ∅ (fun _ ↦ none) pp
                  vkStar)).bind fun ⟨cmDum, _⟩ ↦
                    PMF.pure (ots.verify vkStar cmDum (default : Sig) &&
                      freshPair cmDum (default : Sig) [])))
          true := by
    intro O1F O1T O2F O2T g1 b2 μ1F fBad
    let μ1T := ProbComp.eval (runStateDetect O1T (adIsBad1 ots vkStar) (A.phase1 pp) st0)
    have hnone1 : ∀ x, μ1F (x, none) = μ1T (x, none) :=
      eval_runStateDetect_none_eq (adPhase1OracleOpt_agree_of_not_bad dbeSS ske ots vkStar pp)
        (A.phase1 pp) st0
    have hphase2 (x : (Finset (Fin L) × σ) × ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) :
        g1 O2F x true ≤ g1 O2T x true + b2 x true ∧
        g1 O2T x true ≤ g1 O2F x true + b2 x true := by
      by_cases hs : x.1.1 ⊆ x.2.kq \ x.2.cq
      · simp only [g1, b2, hs, ↓reduceIte]
        have hstep (cmStar : ADCM L CH_SS CT_SKE) (ckReal : CK) (sigStar : Sig)
            (ckRand : CK) (μ : Bool) :
            let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
            let ckChal := if μ then ckRand else ckReal
            let νF := ProbComp.eval (runStateDetect (O2F chStar) (adIsBad2 ots vkStar chStar)
              (A.phase2 x.1.2 (chStar, ckChal)) x.2)
            ((ProbComp.eval (((A.phase2 x.1.2 (chStar, ckChal)).runState
                (O2F chStar)).run x.2)).bind
              fun p ↦ PMF.pure (p.1 == μ)) true ≤
              ((ProbComp.eval (((A.phase2 x.1.2 (chStar, ckChal)).runState (O2T chStar)).run
                x.2)).bind fun p ↦ PMF.pure (p.1 == μ)) true + (νF.map (·.2.isSome)) true ∧
            ((ProbComp.eval (((A.phase2 x.1.2 (chStar, ckChal)).runState
                (O2T chStar)).run x.2)).bind
              fun p ↦ PMF.pure (p.1 == μ)) true ≤
              ((ProbComp.eval (((A.phase2 x.1.2 (chStar, ckChal)).runState (O2F chStar)).run
                x.2)).bind fun p ↦ PMF.pure (p.1 == μ)) true + (νF.map (·.2.isSome)) true := by
          intro chStar ckChal νF
          let νT := ProbComp.eval (runStateDetect (O2T chStar) (adIsBad2 ots vkStar chStar)
            (A.phase2 x.1.2 (chStar, ckChal)) x.2)
          have hn2 : ∀ p, νF (p, none) = νT (p, none) :=
            eval_runStateDetect_none_eq
              (adPhase2OracleOpt_agree_of_not_bad dbeSS ske ots vkStar pp chStar) _ x.2
          have h1 := apply_true_le_of_none_eq νF νT hn2 (fun p ↦ PMF.pure (p.1 == μ))
          have h2 := apply_true_le_of_none_eq νT νF (fun p ↦ (hn2 p).symm)
            (fun p ↦ PMF.pure (p.1 == μ))
          rw [isSome_eq_of_none_eq νT νF (fun p ↦ (hn2 p).symm)] at h2
          have hmF := eval_runStateDetect_map_fst (O2F chStar) (adIsBad2 ots vkStar chStar)
            (A.phase2 x.1.2 (chStar, ckChal)) x.2
          have hmT := eval_runStateDetect_map_fst (O2T chStar) (adIsBad2 ots vkStar chStar)
            (A.phase2 x.1.2 (chStar, ckChal)) x.2
          rw [← hmF, ← hmT, PMF.bind_map, PMF.bind_map]
          exact ⟨h1, h2⟩
        constructor
        · exact bind_apply_le_add_bind' _ _ _ _ fun ⟨cmStar, ckReal⟩ ↦
            bind_apply_le_add_bind' _ _ _ _ fun sigStar ↦
              bind_apply_le_add_bind' _ _ _ _ fun ckRand ↦
                bind_apply_le_add_bind' _ _ _ _ fun μ ↦ (hstep cmStar ckReal sigStar ckRand μ).1
        · exact bind_apply_le_add_bind' _ _ _ _ fun ⟨cmStar, ckReal⟩ ↦
            bind_apply_le_add_bind' _ _ _ _ fun sigStar ↦
              bind_apply_le_add_bind' _ _ _ _ fun ckRand ↦
                bind_apply_le_add_bind' _ _ _ _ fun μ ↦ (hstep cmStar ckReal sigStar ckRand μ).2
      · simp [g1, b2, hs]
    have hm1F := eval_runStateDetect_map_fst O1F (adIsBad1 ots vkStar) (A.phase1 pp) st0
    have hm1T := eval_runStateDetect_map_fst O1T (adIsBad1 ots vkStar) (A.phase1 pp) st0
    have hdiff1 :
        ((ProbComp.eval (((A.phase1 pp).runState O1F).run st0)).bind (g1 O2F)) true ≤
        ((ProbComp.eval (((A.phase1 pp).runState O1T).run st0)).bind (g1 O2T)) true +
          fBad true := by
      rw [← hm1F, ← hm1T, PMF.bind_map, PMF.bind_map]
      exact apply_true_le_of_none_eq_two_phase μ1F μ1T hnone1 (g1 O2F) (g1 O2T) b2
        (fun x ↦ (hphase2 x).1)
    have hdiff2 :
        ((ProbComp.eval (((A.phase1 pp).runState O1T).run st0)).bind (g1 O2T)) true ≤
        ((ProbComp.eval (((A.phase1 pp).runState O1F).run st0)).bind (g1 O2F)) true +
          fBad true := by
      rw [← hm1F, ← hm1T, PMF.bind_map, PMF.bind_map]
      have h2 := apply_true_le_of_none_eq_two_phase μ1T μ1F (fun x ↦ (hnone1 x).symm)
        (g1 O2T) (g1 O2F) b2 (fun x ↦ (hphase2 x).2)
      rwa [two_phase_bad_eq_of_none_eq μ1T μ1F (fun x ↦ (hnone1 x).symm) b2] at h2
    refine ⟨hdiff1, hdiff2, ?_⟩
    -- Compare `fBad` to the forger's success probability on the support of `μ1F`.
    simp only [fBad, PMF.bind_apply]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ μ1F.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      rcases x with ⟨a, o⟩
      cases o with
      | some q1 =>
        let P1 : ADQuery1 L (ADCH L CH_SS CT_SKE Sig VK) AU → Prop := fun q ↦
          match q with
          | .decaps _ ch _ _ => ch.vk = vkStar ∧ ots.verify vkStar ch.cm ch.sig = true
          | _ => False
        have hP1 : P1 q1 := by
          refine runStateDetect_some_prop O1F (adIsBad1 ots vkStar) P1
            (fun q st hb ↦ ?_) (A.phase1 pp) st0 (a, some q1) hx q1 rfl
          cases q with
          | genKey _ => simp [adIsBad1] at hb
          | corrupt _ => simp [adIsBad1] at hb
          | decaps S ch i au =>
            simp only [adIsBad1, decide_eq_true_eq] at hb
            exact ⟨hb.2.2.2.1, hb.2.2.2.1 ▸ hb.2.2.2.2⟩
        cases q1 with
        | genKey _ => exact False.elim hP1
        | corrupt _ => exact False.elim hP1
        | decaps S ch i au =>
          simp only [Option.elim_some, hP1.2, freshPair, List.not_mem_nil, not_false_eq_true,
            decide_true, Bool.and_self, le_refl]
      | none =>
        simp only [Option.elim_none, b2]
        by_cases hs : a.1.1 ⊆ a.2.kq \ a.2.cq
        · simp only [hs, ↓reduceIte, PMF.bind_apply]
          refine tsum_le_tsum fun ⟨cmStar, ckReal⟩ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          refine tsum_le_tsum fun sigStar ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          refine tsum_le_tsum fun ckRand ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          refine tsum_le_tsum fun μ ↦ mul_le_mul_of_nonneg_left ?_ zero_le
          set chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
          set νF := ProbComp.eval (runStateDetect (O2F chStar) (adIsBad2 ots vkStar chStar)
            (A.phase2 a.1.2 (chStar, if μ then ckRand else ckReal)) a.2)
          rw [PMF.map_apply]
          refine tsum_le_tsum fun y ↦ ?_
          by_cases hy : y ∈ νF.support
          · rcases y with ⟨p2, oy⟩
            cases oy with
            | none => simp
            | some q2 =>
              have hP2 : q2.header ≠ chStar ∧ q2.header.vk = vkStar ∧
                  ots.verify vkStar q2.header.cm q2.header.sig = true := by
                refine runStateDetect_some_prop (O2F chStar) (adIsBad2 ots vkStar chStar)
                  (fun q ↦ q.header ≠ chStar ∧ q.header.vk = vkStar ∧
                    ots.verify vkStar q.header.cm q.header.sig = true)
                  (fun q st hb ↦ ?_) _ a.2 (p2, some q2) hy q2 rfl
                simp only [adIsBad2, decide_eq_true_eq] at hb
                exact ⟨hb.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.1 ▸ hb.2.2.2.2.2⟩
              have hfresh : freshPair q2.header.cm q2.header.sig [(cmStar, sigStar)] = true := by
                simp only [freshPair, List.mem_singleton, decide_eq_true_eq]
                intro hpair
                rcases Prod.mk.inj hpair with ⟨hcm, hsig⟩
                exact hP2.1 (ADCH.ext hcm hsig hP2.2.1)
              simp only [Option.isSome_some, ↓reduceIte, Option.elim_some, hP2.2.2, hfresh,
                Bool.and_self, PMF.pure_apply, mul_one, le_refl]
          · have hy0 : νF y = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hy)
            refine le_trans ?_ zero_le
            split_ifs
            · exact le_of_eq hy0
            · exact le_rfl
        · simp [hs]
    · have hx0 : μ1F x = 0 := not_not.mp (mt (PMF.mem_support_iff _ _).mpr hx)
      simp [hx0]
  -- Average over `ots.keyGen` and `dbeSS.setup` and apply `Game.advantage_le_of_apply_le`.
  have hle1 :
      ProbComp.eval (adGameExpOpt dbeSS ske ots false mode A) true ≤
        ProbComp.eval (adGameExpOpt dbeSS ske ots true mode A) true +
        ProbComp.eval (otsSufExperiment ots (adOtsForgerExp dbeSS ske ots mode A)) true := by
    rw [hGame false, hGame true, hForge]
    refine bind_apply_le_add_bind' _ _ _ _ fun ⟨vkStar, skStar⟩ ↦
      bind_apply_le_add_bind' _ _ _ _ fun pp ↦ ?_
    have h := hinner vkStar skStar pp
    exact h.1.trans (add_le_add le_rfl h.2.2)
  have hle2 :
      ProbComp.eval (adGameExpOpt dbeSS ske ots true mode A) true ≤
        ProbComp.eval (adGameExpOpt dbeSS ske ots false mode A) true +
        ProbComp.eval (otsSufExperiment ots (adOtsForgerExp dbeSS ske ots mode A)) true := by
    rw [hGame false, hGame true, hForge]
    refine bind_apply_le_add_bind' _ _ _ _ fun ⟨vkStar, skStar⟩ ↦
      bind_apply_le_add_bind' _ _ _ _ fun pp ↦ ?_
    have h := hinner vkStar skStar pp
    exact h.2.1.trans (add_le_add le_rfl h.2.2)
  exact_mod_cast Game.advantage_le_of_apply_le (PMF.apply_ne_top _ _) hle1 hle2

/-! ### Lemmas 5.4 and 5.5 (`lem:dbe-adcca-g2-g3`, `lem:dbe-adcca-g3-g4`): SKE OMI Reductions -/

/-- Saved state for the SKE OMI reduction `adOmiAdversary23` (Lemma 5.4). -/
structure ADOMIData23 (L : ℕ) (PP USK_SS UPK_SS CH_SS CT_SKE CK VK SK_OTS σ : Type) where
  /-- Challenge OTS verification key `VK*`. -/
  vkStar : VK
  /-- Challenge OTS signing key `SK*`. -/
  skStar : SK_OTS
  /-- Public parameters `PP`. -/
  pp : PP
  /-- Saved adversary state after Phase 1. -/
  stA : σ
  /-- Challenger state after Phase 1. -/
  st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)
  /-- Semi-static header `CH_{SS, 0}`. -/
  ch0 : CH_SS
  /-- Semi-static header `CH_{SS, 1}`. -/
  ch1 : CH_SS
  /-- Precomputed second symmetric ciphertext `CT₁ = SKE.Encrypt(RK_{SS, 1}, CK)`. -/
  ct1 : CT_SKE
  /-- Masked challenge bit vector `z*`. -/
  z : Fin L → Bool
  /-- Real session key `CK*`. -/
  ckReal : CK

/-- Explicit SKE OMI adversary for Lemma 5.4 (`lem:dbe-adcca-g2-g3`), bridging `G₂` and `G₃`
(when `rejectVK = false`) or `G₂'` and `G₃'` (when `rejectVK = true`). -/
@[expose] noncomputable def adOmiAdversary23 [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    SKEScheme.OMIAdversary CK CT_SKE
      (Bool × Option (ADOMIData23 L PP USK_SS UPK_SS CH_SS CT_SKE CK VK SK_OTS σ)) where
  choose _ := do
    let (vkStar, skStar) ← ots.keyGen
    let pp ← dbeSS.setup
    let ((sStar, stA), st) ← ((A.phase1 pp).runState
      (adPhase1OracleOpt dbeSS ske ots rejectVK vkStar pp)).run
        (ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS))
    let μ ← $ᵗ Bool
    if sStar ⊆ st.kq \ st.cq then
      let zRaw ← $ᵗ (Fin L → Bool)
      let z := maskBits sStar zRaw
      let s0 := adSubset0 sStar z
      let s1 := adSubset1 sStar z
      let ssPks := expandADKeys (restrictKeys sStar st.pks)
      let (ch0, _) ← dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vkStar
      let (ch1, _) ← dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vkStar
      let rkSS1 ← $ᵗ K_SS
      let ckReal ← $ᵗ CK
      let rk0 ← $ᵗ CK
      let ct1 ← ske.cipher.encrypt rkSS1 ckReal
      return (⟨ckReal, rk0⟩, (μ, some ⟨vkStar, skStar, pp, stA, st, ch0, ch1, ct1, z, ckReal⟩))
    else
      let ckDum ← $ᵗ CK
      return (⟨ckDum, ckDum⟩, (μ, none))
  guess state ct0 := do
    match state.2 with
    | none => return false == state.1
    | some d =>
      let cmStar : ADCM L CH_SS CT_SKE := ⟨d.ch0, d.ch1, ct0, d.ct1, d.z⟩
      let sigStar ← ots.sign d.skStar cmStar
      let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, d.vkStar⟩
      let ckRand ← $ᵗ CK
      let ckChal := if state.1 then ckRand else d.ckReal
      let (guess, _) ← ((A.phase2 d.stA (chStar, ckChal)).runState
        (adPhase2OracleOpt dbeSS ske ots rejectVK d.vkStar d.pp chStar)).run d.st
      return guess == state.1

/-- Saved state for the SKE OMI reduction `adOmiAdversary34` (Lemma 5.5). -/
structure ADOMIData34 (L : ℕ) (PP USK_SS UPK_SS CH_SS CT_SKE CK VK SK_OTS σ : Type) where
  /-- Challenge OTS verification key `VK*`. -/
  vkStar : VK
  /-- Challenge OTS signing key `SK*`. -/
  skStar : SK_OTS
  /-- Public parameters `PP`. -/
  pp : PP
  /-- Saved adversary state after Phase 1. -/
  stA : σ
  /-- Challenger state after Phase 1. -/
  st : ADState L (ADUSK USK_SS) (ADUPK UPK_SS)
  /-- Semi-static header `CH_{SS, 0}`. -/
  ch0 : CH_SS
  /-- Semi-static header `CH_{SS, 1}`. -/
  ch1 : CH_SS
  /-- Precomputed first symmetric ciphertext `CT₀ = SKE.Encrypt(RK_{SS, 0}, RK₀)`. -/
  ct0 : CT_SKE
  /-- Masked challenge bit vector `z*`. -/
  z : Fin L → Bool
  /-- Real session key `CK*`. -/
  ckReal : CK

/-- Explicit SKE OMI adversary for Lemma 5.5 (`lem:dbe-adcca-g3-g4`), bridging `G₃` and `G₄`
(when `rejectVK = false`) or `G₃'` and `G₄'` (when `rejectVK = true`). -/
@[expose] noncomputable def adOmiAdversary34 [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (rejectVK : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    SKEScheme.OMIAdversary CK CT_SKE
      (Bool × Option (ADOMIData34 L PP USK_SS UPK_SS CH_SS CT_SKE CK VK SK_OTS σ)) where
  choose _ := do
    let (vkStar, skStar) ← ots.keyGen
    let pp ← dbeSS.setup
    let ((sStar, stA), st) ← ((A.phase1 pp).runState
      (adPhase1OracleOpt dbeSS ske ots rejectVK vkStar pp)).run
        (ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS))
    let μ ← $ᵗ Bool
    if sStar ⊆ st.kq \ st.cq then
      let zRaw ← $ᵗ (Fin L → Bool)
      let z := maskBits sStar zRaw
      let s0 := adSubset0 sStar z
      let s1 := adSubset1 sStar z
      let ssPks := expandADKeys (restrictKeys sStar st.pks)
      let (ch0, _) ← dbeSS.encaps s0 (restrictKeys s0 ssPks) pp vkStar
      let (ch1, _) ← dbeSS.encaps s1 (restrictKeys s1 ssPks) pp vkStar
      let rkSS0 ← $ᵗ K_SS
      let ckReal ← $ᵗ CK
      let rk0 ← $ᵗ CK
      let rk1 ← $ᵗ CK
      let ct0 ← ske.cipher.encrypt rkSS0 rk0
      return (⟨ckReal, rk1⟩, (μ, some ⟨vkStar, skStar, pp, stA, st, ch0, ch1, ct0, z, ckReal⟩))
    else
      let ckDum ← $ᵗ CK
      return (⟨ckDum, ckDum⟩, (μ, none))
  guess state ct1 := do
    match state.2 with
    | none => return false == state.1
    | some d =>
      let cmStar : ADCM L CH_SS CT_SKE := ⟨d.ch0, d.ch1, d.ct0, ct1, d.z⟩
      let sigStar ← ots.sign d.skStar cmStar
      let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, d.vkStar⟩
      let ckRand ← $ᵗ CK
      let ckChal := if state.1 then ckRand else d.ckReal
      let (guess, _) ← ((A.phase2 d.stA (chStar, ckChal)).runState
        (adPhase2OracleOpt dbeSS ske ots rejectVK d.vkStar d.pp chStar)).run d.st
      return guess == state.1

/-- Lemma 5.4 (`lem:dbe-adcca-g2-g3`): exact SKE OMI reduction between `G₂` and `G₃` (for
`rejectVK = false`) and between `G₂'` and `G₃'` (for `rejectVK = true`), assuming `ske.genKey`
samples uniformly from `K_SS` and all session keys in `CK` have equal length under `ske.validLen`.
-/
theorem adCca_g2_g3_eq [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hskeKey : ProbComp.eval ske.genKey = PMF.uniformOfFintype K_SS)
    (hskeLen : ∀ m₀ m₁ : CK, ske.validLen m₀ m₁ = true)
    (rejectVK : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    Experiment.advantage
      (adGameExpOpt dbeSS ske ots rejectVK .g2 A)
      (adGameExpOpt dbeSS ske ots rejectVK .g3 A) =
    2 * ske.omiAdvantage (adOmiAdversary23 dbeSS ske ots rejectVK A) := by
  rw [SKEScheme.two_mul_omiAdvantage_eq]
  have hworld (b : Bool) :
      ProbComp.eval (ske.omiWorld (adOmiAdversary23 dbeSS ske ots rejectVK A) b) =
        ProbComp.eval (adGameExpOpt dbeSS ske ots rejectVK (if b then .g3 else .g2) A) := by
    simp only [SKEScheme.eval_omiWorld, eval_lrExperiment,
      hskeKey, adOmiAdversary23, adGameExpOpt, Experiment.guessBit, adGameWorldOpt,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map, PMF.bind_bind, PMF.map_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (ProbComp.eval ots.keyGen)]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval ots.keyGen)]
    refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (ProbComp.eval dbeSS.setup)]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval dbeSS.setup)]
    refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS)]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, stA⟩, st⟩ ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (PMF.uniformOfFintype Bool)]
    refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
    dsimp only
    by_cases hs : sStar ⊆ st.kq \ st.cq
    · simp only [hs, ↓reduceIte, adGameChallengeBody, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, hskeLen]
      rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (PMF.uniformOfFintype (Fin L → Bool))]
      refine congrArg (PMF.bind _) (funext fun zRaw ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype K_SS)]
      refine congrArg (PMF.bind _) (funext fun ⟨ch0, ckSS0⟩ ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype K_SS)]
      refine congrArg (PMF.bind _) (funext fun ⟨ch1, ckSS1⟩ ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun rkSS0 ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun rkSS1 ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun ckReal ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun rk0 ↦ ?_)
      cases b
      · simp only [MessagePair.select_false, Bool.false_eq_true, ↓reduceIte]
        rw [PMF.bind_const]
        exact PMF.bind_comm _ _ _
      · simp only [MessagePair.select_true, ↓reduceIte]
        rw [PMF.bind_const]
        exact PMF.bind_comm _ _ _
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.pure_map, hskeLen]
      change (PMF.uniformOfFintype K_SS).bind (fun k ↦
        (PMF.uniformOfFintype CK).bind fun ckDum ↦
          (ProbComp.eval (ske.cipher.encrypt k (MessagePair.select ⟨ckDum, ckDum⟩ b))).bind
            fun _ ↦ PMF.pure (false == μ)) = PMF.pure (false == μ)
      simp_rw [PMF.bind_const]
  simp only [Experiment.advantage, hworld false, hworld true, Bool.false_eq_true, ↓reduceIte]

/-- Lemma 5.5 (`lem:dbe-adcca-g3-g4`): exact SKE OMI reduction between `G₃` and `G₄` (for
`rejectVK = false`) and between `G₃'` and `G₄'` (for `rejectVK = true`), assuming `ske.genKey`
samples uniformly from `K_SS` and all session keys in `CK` have equal length under `ske.validLen`.
-/
theorem adCca_g3_g4_eq [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hskeKey : ProbComp.eval ske.genKey = PMF.uniformOfFintype K_SS)
    (hskeLen : ∀ m₀ m₁ : CK, ske.validLen m₀ m₁ = true)
    (rejectVK : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    Experiment.advantage
      (adGameExpOpt dbeSS ske ots rejectVK .g3 A)
      (adGameExpOpt dbeSS ske ots rejectVK .g4 A) =
    2 * ske.omiAdvantage (adOmiAdversary34 dbeSS ske ots rejectVK A) := by
  rw [SKEScheme.two_mul_omiAdvantage_eq]
  have hworld (b : Bool) :
      ProbComp.eval (ske.omiWorld (adOmiAdversary34 dbeSS ske ots rejectVK A) b) =
        ProbComp.eval (adGameExpOpt dbeSS ske ots rejectVK (if b then .g4 else .g3) A) := by
    simp only [SKEScheme.eval_omiWorld, eval_lrExperiment,
      hskeKey, adOmiAdversary34, adGameExpOpt, Experiment.guessBit, adGameWorldOpt,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map, PMF.bind_bind, PMF.map_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (ProbComp.eval ots.keyGen)]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval ots.keyGen)]
    refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (ProbComp.eval dbeSS.setup)]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval dbeSS.setup)]
    refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS)]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, stA⟩, st⟩ ↦ ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (PMF.uniformOfFintype Bool)]
    refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
    dsimp only
    by_cases hs : sStar ⊆ st.kq \ st.cq
    · simp only [hs, ↓reduceIte, adGameChallengeBody, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, hskeLen]
      rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (PMF.uniformOfFintype (Fin L → Bool))]
      refine congrArg (PMF.bind _) (funext fun zRaw ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype K_SS)]
      refine congrArg (PMF.bind _) (funext fun ⟨ch0, ckSS0⟩ ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype K_SS)]
      refine congrArg (PMF.bind _) (funext fun ⟨ch1, ckSS1⟩ ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype K_SS) (PMF.uniformOfFintype K_SS)]
      refine congrArg (PMF.bind _) (funext fun rkSS0 ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun rkSS1 ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun ckReal ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun rk0 ↦ ?_)
      refine congrArg (PMF.bind _) (funext fun rk1 ↦ ?_)
      cases b <;> simp only [MessagePair.select_false, MessagePair.select_true, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.pure_map, hskeLen]
      change (PMF.uniformOfFintype K_SS).bind (fun k ↦
        (PMF.uniformOfFintype CK).bind fun ckDum ↦
          (ProbComp.eval (ske.cipher.encrypt k (MessagePair.select ⟨ckDum, ckDum⟩ b))).bind
            fun _ ↦ PMF.pure (false == μ)) = PMF.pure (false == μ)
      simp_rw [PMF.bind_const]
  simp only [Experiment.advantage, hworld false, hworld true, Bool.false_eq_true, ↓reduceIte]

end ADHybrids

end Papers.arxiv_2506_10338
