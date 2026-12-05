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

public import Papers.arxiv_2506_10338.ADSimEager
public import Papers.arxiv_2506_10338.SSSecurity
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# Adaptive CCA Security of `DBE_AD` (Lemmas 5.2–5.3 and Theorem 5.2)

This module completes the adaptive CCA security proof of Section 5.2 of Kwangsu Lee, *Adaptive
Chosen-Ciphertext Security of Distributed Broadcast Encryption* (`arXiv:2506.10338`), including
Lemmas 5.2 and 5.3, Theorem 5.2 (`dbeAD_adCcaAdvantage_le`), and the end-to-end AD-CCA and AA-CCA
security bounds for `DBE_AD` instantiated with `DBE_SS`.
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section ADSecurity

variable {L : ℕ} {PP USK_SS UPK_SS CH_SS K_SS CK CT_SKE VK SK_OTS Sig AU σ : Type}
  [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK]

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
private theorem runState_adPhase2_eq_eager [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (u : Fin L → Bool)
    (prog : ProbOracleComp (ADQuery2Spec L (ADCH L CH_SS CT_SKE Sig VK) CK AU) Bool)
    (ks : ADKeySets L) :
    (ProbComp.eval ((prog.runState
        (adPhase2OracleOpt dbeSS ske ots true vkStar pp chStar)).run
          (mkRealADState allKps u ks))).map Prod.fst =
      (ProbComp.eval ((prog.runState
        (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps u)).run ks)).map Prod.fst := by
  induction prog using OracleComp.induction generalizing ks with
  | pure g => simp [ProbOracleComp.runState]
  | query_bind q cont ih =>
    rcases q with n | q
    · rw [runState_step_inl', runState_step_inl']
      simp only [ProbComp.eval_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun x ↦ ih x ks)
    · rw [runState_step_inr', runState_step_inr']
      rw [adPhase2OracleOpt_run, adRealPhase2Eager_run]
      simp only [mkRealADState_kq, mkRealADState_cq, mkRealADState_dq, mkRealADState_sks,
        mkRealADState_pks, Bool.true_and]
      by_cases hadm : q.users ⊆ ks.kq \ ks.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar
      · have hkq : q.idx ∈ ks.kq := (Finset.mem_sdiff.mp (hadm.1 hadm.2.1)).1
        have hst_upd : ({
            kq := ks.kq, cq := ks.cq, dq := insert q.idx ks.dq,
            sks := fun j ↦ if j ∈ ks.kq then
              some ⟨(slotPair (allKps j) (u j)).1, u j⟩ else none,
            pks := pksOfAll allKps ks.kq } :
            ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) =
            mkRealADState allKps u { ks with
              dq := insert q.idx ks.dq
              uVis := updateFin ks.uVis q.idx (some (u q.idx)) } := by
          ext <;> simp
        rw [ite_eq_left hadm, ite_eq_left hadm]
        simp only [hkq, ↓reduceIte, hst_upd]
        by_cases hvk : q.header.vk = vkStar
        · simp only [hvk, decide_true, ↓reduceIte, pure_bind]
          exact ih none _
        · simp only [hvk, decide_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
            ProbComp.eval_bind, PMF.map_bind]
          exact congrArg (PMF.bind _) (funext fun res ↦ ih res _)
      · rw [ite_eq_right hadm, ite_eq_right hadm]
        simp only [pure_bind]
        exact ih none ks

/-- Lemma A: Pre-sampling all `2 * L` semi-static keys and all `u`-bits upfront in `G_j'` yields
the exact same distribution as `adGameExpOpt dbeSS ske ots true mode A`. -/
theorem eval_adGameExpNoVK_eq_eager [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (adGameExpOpt dbeSS ske ots true mode A) =
      (ProbComp.eval ots.keyGen).bind fun ⟨vkStar, skStar⟩ ↦
        (ProbComp.eval dbeSS.setup).bind fun pp ↦
          (ProbComp.eval (sampleAllADSlots dbeSS pp)).bind fun allKps ↦
            (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
              (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
                ProbComp.eval
                  (adRealEagerExp dbeSS ske ots mode vkStar skStar pp allKps u z A) := by
  let genPair (pp : PP) (i : Fin L) :
      ProbComp (((USK_SS × UPK_SS) × (USK_SS × UPK_SS)) × Bool) := do
    let kp0 ← dbeSS.genKey (slotIdx i false) pp
    let kp1 ← dbeSS.genKey (slotIdx i true) pp
    let ui ← $ᵗ Bool
    return ((kp0, kp1), ui)
  have hmain (vkStar : VK) (skStar : SK_OTS) (pp : PP) :
      let contReal (p : (Finset (Fin L) × σ) × ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) :
          PMF Bool :=
        if p.1.1 ⊆ p.2.kq \ p.2.cq then
          (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
            (ProbComp.eval (adGameChallengeBodyWithZ dbeSS ske mode p.1.1
              (restrictKeys p.1.1 p.2.pks) pp vkStar z)).bind fun ⟨cmStar, ckReal⟩ ↦
              (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
                let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
                (PMF.uniformOfFintype CK).bind fun ckRand ↦
                  (PMF.uniformOfFintype Bool).bind fun μ ↦
                    let ckChal := if μ then ckRand else ckReal
                    (ProbComp.eval (((A.phase2 p.1.2 (chStar, ckChal)).runState
                      (adPhase2OracleOpt dbeSS ske ots true vkStar pp chStar)).run p.2)).bind
                        fun g ↦ PMF.pure (g.1 == μ)
        else (PMF.uniformOfFintype Bool).bind fun μ ↦ PMF.pure (false == μ)
      ∀ (prog : ProbOracleComp
          (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU)
          (Finset (Fin L) × σ))
        (ks : ADKeySets L)
        (baseKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (baseU : Fin L → Bool),
        (ProbComp.eval ((prog.runState
          (adPhase1OracleOpt dbeSS ske ots true vkStar pp)).run
            (mkRealADState baseKps baseU ks))).bind contReal =
        (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (genPair pp))).bind fun rem ↦
          let allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS) :=
            fun j ↦ (rem j).elim (baseKps j) Prod.fst
          let u : Fin L → Bool := fun j ↦ (rem j).elim (baseU j) Prod.snd
          (ProbComp.eval ((prog.runState
            (adRealPhase1Eager dbeSS ske ots vkStar pp allKps u)).run ks)).bind fun out ↦
              (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
                ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps u z
                  false A out) := by
    intro contReal prog
    induction prog using OracleComp.induction with
    | pure res =>
      rcases res with ⟨sStar, stA⟩
      intro ks baseKps baseU
      have hconst (rem : Fin L → Option (((USK_SS × UPK_SS) × (USK_SS × UPK_SS)) × Bool))
          (hrem : rem ∈ (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (genPair pp))).support) :
          let allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS) :=
            fun j ↦ (rem j).elim (baseKps j) Prod.fst
          let u : Fin L → Bool := fun j ↦ (rem j).elim (baseU j) Prod.snd
          (PMF.uniformOfFintype (Fin L → Bool)).bind (fun z ↦
            ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps u z
              false A ((sStar, stA), ks))) =
            contReal ((sStar, stA), mkRealADState baseKps baseU ks) := by
        intro allKps u
        have hrem_none : ∀ j ∈ ks.kq, rem j = none := fun j hj ↦
          sampleFinset_support_none (Finset.univ \ ks.kq) (genPair pp) rem hrem j (by simp [hj])
        have hpks_eq : pksOfAll allKps ks.kq = pksOfAll baseKps ks.kq := by
          funext j
          by_cases hj : j ∈ ks.kq <;> simp [hj, allKps, hrem_none]
        have hst_eq : mkRealADState allKps u ks = mkRealADState baseKps baseU ks := by
          ext j
          · simp
          · simp
          · simp
          · by_cases hj : j ∈ ks.kq <;> simp [hj, allKps, u, hrem_none]
          · simp [hpks_eq]
        simp only [eval_adEagerChalPhase2, contReal, Bool.false_eq_true, ↓reduceIte,
          mkRealADState_kq, mkRealADState_cq, mkRealADState_pks]
        by_cases hs : sStar ⊆ ks.kq \ ks.cq
        · simp only [hs, ↓reduceIte, hpks_eq]
          refine congrArg (PMF.bind _) (funext fun z ↦ ?_)
          refine congrArg (PMF.bind _) (funext fun ⟨cmStar, ckReal⟩ ↦ ?_)
          refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
          refine congrArg (PMF.bind _) (funext fun ckRand ↦ ?_)
          refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
          set chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
          set ckChal := if μ then ckRand else ckReal
          have hp2 := runState_adPhase2_eq_eager dbeSS ske ots vkStar pp chStar allKps u
            (A.phase2 stA (chStar, ckChal)) ks
          rw [hst_eq] at hp2
          have hL :
              (ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
                (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps u)).run ks)).bind
                (fun x ↦ PMF.pure (x.1 == μ)) =
              ((ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
                (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps u)).run ks)).map
                Prod.fst).map (· == μ) := by
            simp [Function.comp_def, PMF.map]
          have hR :
              (ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
                (adPhase2OracleOpt dbeSS ske ots true vkStar pp chStar)).run
                  (mkRealADState baseKps baseU ks))).bind (fun x ↦ PMF.pure (x.1 == μ)) =
              ((ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
                (adPhase2OracleOpt dbeSS ske ots true vkStar pp chStar)).run
                  (mkRealADState baseKps baseU ks))).map Prod.fst).map (· == μ) := by
            simp [Function.comp_def, PMF.map]
          rw [hL, hR, ← hp2]
        · simp only [hs, ↓reduceIte, PMF.bind_const]
      simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      symm
      trans ((ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (genPair pp))).bind fun _ ↦
        contReal ((sStar, stA), mkRealADState baseKps baseU ks))
      · exact Probability.PMF.bind_congr_on_support _ _ _ hconst
      · exact PMF.bind_const _ _
    | query_bind q cont ih =>
      intro ks baseKps baseU
      rcases q with n | q
      · rw [runState_step_inl']
        conv_rhs => arg 2; ext rem; dsimp only; rw [runState_step_inl']
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        conv_rhs => rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun x ↦ ih x ks baseKps baseU)
      · rw [runState_step_inr']
        conv_rhs => arg 2; ext rem; dsimp only; rw [runState_step_inr']
        cases q with
        | genKey i =>
          rw [adPhase1OracleOpt_genKey]
          conv_rhs => arg 2; ext rem; rw [adRealPhase1Eager_genKey]
          simp only [mkRealADState_kq]
          by_cases hi : i ∉ ks.kq
          · have himem : i ∈ Finset.univ \ ks.kq := by simp [hi]
            have herase : (Finset.univ \ ks.kq).erase i = Finset.univ \ insert i ks.kq := by
              ext j; simp
            rw [eval_sampleFinset_erase (Finset.univ \ ks.kq) i himem (genPair pp), herase]
            simp only [mkRealADState_cq, mkRealADState_dq, mkRealADState_sks, mkRealADState_pks,
              hi, not_false_eq_true, ↓reduceIte, ProbComp.eval_bind, eval_dbeADGenKey, genPair,
              ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
            refine congrArg (PMF.bind _) (funext fun ⟨sk0, pk0⟩ ↦ ?_)
            refine congrArg (PMF.bind _) (funext fun ⟨sk1, pk1⟩ ↦ ?_)
            refine congrArg (PMF.bind _) (funext fun ui ↦ ?_)
            set kp := ((sk0, pk0), (sk1, pk1))
            set ks' : ADKeySets L := { ks with kq := insert i ks.kq }
            have hst' :
                ({ kq := insert i ks.kq, cq := ks.cq, dq := ks.dq,
                   sks := updateFin (fun j ↦ if j ∈ ks.kq then
                     some ⟨(slotPair (baseKps j) (baseU j)).1, baseU j⟩ else none) i
                     (some ⟨if ui then sk1 else sk0, ui⟩),
                   pks := updateFin (pksOfAll baseKps ks.kq) i (some ⟨pk0, pk1⟩) } :
                   ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) =
                mkRealADState (updateFin baseKps i kp) (updateFin baseU i ui) ks' := by
              ext j
              · simp [ks']
              · simp [ks']
              · simp [ks']
              · by_cases hj : j = i
                · subst j; simp [ks', kp]; cases ui <;> simp
                · by_cases hjk : j ∈ ks.kq <;> simp [ks', hj, hjk]
              · by_cases hj : j = i
                · subst j
                  have hpk : ({ pk0 := pk0, pk1 := pk1 } : ADUPK UPK_SS) = adPkOf kp := by
                    ext <;> simp [kp]
                  simp [ks', hpk]
                · by_cases hjk : j ∈ ks.kq <;> simp [ks', hj, hjk]
            rw [hst']
            refine (ih (some ⟨pk0, pk1⟩) ks' (updateFin baseKps i kp)
              (updateFin baseU i ui)).trans ?_
            refine Probability.PMF.bind_congr_on_support _ _ _ fun rem hrem ↦ ?_
            dsimp only [Function.comp_def]
            have hri : rem i = none :=
              sampleFinset_support_none (Finset.univ \ insert i ks.kq) (genPair pp) rem hrem i
                (by simp)
            have hkp_eq : (fun j ↦ (rem j).elim (updateFin baseKps i kp j) Prod.fst) =
                (fun j ↦ (updateFin rem i (some (kp, ui)) j).elim (baseKps j) Prod.fst) := by
              funext j
              by_cases hj : j = i
              · subst j; simp [hri]
              · simp [hj]
            have hu_eq : (fun j ↦ (rem j).elim (updateFin baseU i ui j) Prod.snd) =
                (fun j ↦ (updateFin rem i (some (kp, ui)) j).elim (baseU j) Prod.snd) := by
              funext j
              by_cases hj : j = i
              · subst j; simp [hri]
              · simp [hj]
            have hpk_val : adPkOf ((updateFin rem i (some (kp, ui)) i).elim (baseKps i) Prod.fst) =
                ⟨pk0, pk1⟩ := by
              ext <;> simp [kp]
            rw [hkp_eq, hu_eq]
            exact congrArg (fun pk : ADUPK UPK_SS ↦
              (ProbComp.eval ((ProbOracleComp.runState (cont (some pk))
                (adRealPhase1Eager dbeSS ske ots vkStar pp
                  (fun j ↦ (updateFin rem i (some (kp, ui)) j).elim (baseKps j) Prod.fst)
                  (fun j ↦ (updateFin rem i (some (kp, ui)) j).elim (baseU j) Prod.snd))).run
                ks')).bind fun out ↦
                (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
                  ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp
                    (fun j ↦ (updateFin rem i (some (kp, ui)) j).elim (baseKps j) Prod.fst)
                    (fun j ↦ (updateFin rem i (some (kp, ui)) j).elim (baseU j) Prod.snd) z false A
                    out)) hpk_val.symm
          · simp only [hi, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks baseKps baseU
        | corrupt i =>
          rw [adPhase1OracleOpt_corrupt]
          conv_rhs => arg 2; ext rem; rw [adRealPhase1Eager_corrupt]
          simp only [mkRealADState_kq, mkRealADState_cq, mkRealADState_dq, mkRealADState_sks,
            mkRealADState_pks]
          by_cases hc : i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq
          · simp only [hc, not_false_eq_true, true_and, ↓reduceIte, ProbComp.eval_bind,
              ProbComp.eval_pure, PMF.pure_bind]
            set ks' : ADKeySets L :=
              { ks with cq := insert i ks.cq, uVis := updateFin ks.uVis i (some (baseU i)) }
            have hst' : ({
                kq := ks.kq, cq := insert i ks.cq, dq := ks.dq,
                sks := fun j ↦ if j ∈ ks.kq then
                  some ⟨(slotPair (baseKps j) (baseU j)).1, baseU j⟩ else none,
                pks := pksOfAll baseKps ks.kq } :
                ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) =
                mkRealADState baseKps baseU ks' := by
              ext <;> simp [ks']
            rw [hst']
            refine (ih (some ⟨(slotPair (baseKps i) (baseU i)).1, baseU i⟩) ks' baseKps
              baseU).trans ?_
            refine Probability.PMF.bind_congr_on_support _ _ _ fun rem hrem ↦ ?_
            have hri : rem i = none :=
              sampleFinset_support_none (Finset.univ \ ks.kq) (genPair pp) rem hrem i
                (by simp [hc.1])
            simp only [ks', hri, Option.elim_none]
          · simp only [hc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks baseKps baseU
        | decaps S ch i au =>
          rw [adPhase1OracleOpt_decaps]
          conv_rhs => arg 2; ext rem; rw [adRealPhase1Eager_decaps]
          simp only [mkRealADState_kq, mkRealADState_cq, mkRealADState_dq, mkRealADState_sks,
            mkRealADState_pks, Bool.true_and]
          by_cases hd : S ⊆ ks.kq \ ks.cq ∧ i ∈ S
          · have hikq : i ∈ ks.kq := (Finset.mem_sdiff.mp (hd.1 hd.2)).1
            have hpks_eq : ∀ rem ∈ (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq)
                (genPair pp))).support,
                pksOfAll (fun j ↦ (rem j).elim (baseKps j) Prod.fst) ks.kq =
                  pksOfAll baseKps ks.kq := by
              intro rem hrem
              funext j
              by_cases hj : j ∈ ks.kq
              · have hrj := sampleFinset_support_none (Finset.univ \ ks.kq) (genPair pp) rem hrem
                  j (by simp [hj])
                simp [hj, hrj]
              · simp [hj]
            set ks' : ADKeySets L :=
              { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some (baseU i)) }
            have hst' : ({
                kq := ks.kq, cq := ks.cq, dq := insert i ks.dq,
                sks := fun j ↦ if j ∈ ks.kq then
                  some ⟨(slotPair (baseKps j) (baseU j)).1, baseU j⟩ else none,
                pks := pksOfAll baseKps ks.kq } :
                ADState L (ADUSK USK_SS) (ADUPK UPK_SS)) =
                mkRealADState baseKps baseU ks' := by
              ext <;> simp [ks']
            by_cases hvk : ch.vk = vkStar
            · simp only [hd, hikq, hvk, and_self, ↓reduceIte, decide_true, hst',
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
              refine (ih none ks' baseKps baseU).trans ?_
              refine Probability.PMF.bind_congr_on_support _ _ _ fun rem hrem ↦ ?_
              have hri := sampleFinset_support_none (Finset.univ \ ks.kq) (genPair pp) rem hrem i
                (by simp [hikq])
              simp only [ks', hri, Option.elim_none]
            · simp only [hd, hikq, hvk, and_self, ↓reduceIte, decide_false, Bool.false_eq_true,
                hst', ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
              trans ((ProbComp.eval (dbeADDecaps dbeSS ske ots S ch i
                  ⟨(slotPair (baseKps i) (baseU i)).1, baseU i⟩
                  (restrictKeys S (pksOfAll baseKps ks.kq)) pp au)).bind fun res ↦
                (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (genPair pp))).bind fun rem ↦
                  let allKps := fun j ↦ (rem j).elim (baseKps j) Prod.fst
                  let u := fun j ↦ (rem j).elim (baseU j) Prod.snd
                  (ProbComp.eval ((ProbOracleComp.runState (cont res)
                    (adRealPhase1Eager dbeSS ske ots vkStar pp allKps u)).run ks')).bind fun out ↦
                      (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
                        ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
                          u z false A out))
              · exact congrArg (PMF.bind _) (funext fun res ↦ ih res ks' baseKps baseU)
              rw [PMF.bind_comm]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun rem hrem ↦ ?_
              have hri := sampleFinset_support_none (Finset.univ \ ks.kq) (genPair pp) rem hrem i
                (by simp [hikq])
              simp only [ks', hri, Option.elim_none, hpks_eq rem hrem]
          · simp only [hd, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks baseKps baseU
  -- Assemble the outer binds and simplify `sampleFinset Finset.univ (genPair pp)`.
  rw [eval_adGameExpOpt]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval ots.keyGen)]
  refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
  dsimp only
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval dbeSS.setup)]
  refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  have hLHS :
      ((ProbComp.eval (((A.phase1 pp).runState
          (adPhase1OracleOpt dbeSS ske ots true vkStar pp)).run
            (ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS)))).bind fun a ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
          PMF.map (fun x ↦ x == μ)
            (ProbComp.eval (if a.1.1 ⊆ a.2.kq \ a.2.cq then do
              let (cmStar, ckReal) ←
                adGameChallengeBody dbeSS ske mode a.1.1 (restrictKeys a.1.1 a.2.pks) pp vkStar
              let sigStar ← ots.sign skStar cmStar
              let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
              let ckRand ← $ᵗ CK
              let ckChal := if μ then ckRand else ckReal
              let (guess, _) ← ((A.phase2 a.1.2 (chStar, ckChal)).runState
                (adPhase2OracleOpt dbeSS ske ots true vkStar pp chStar)).run a.2
              return guess
            else pure false))) =
      ((ProbComp.eval (((A.phase1 pp).runState
          (adPhase1OracleOpt dbeSS ske ots true vkStar pp)).run
            (ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS)))).bind fun p ↦
        if p.1.1 ⊆ p.2.kq \ p.2.cq then
          (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
            (ProbComp.eval (adGameChallengeBodyWithZ dbeSS ske mode p.1.1
              (restrictKeys p.1.1 p.2.pks) pp vkStar z)).bind fun ⟨cmStar, ckReal⟩ ↦
              (ProbComp.eval (ots.sign skStar cmStar)).bind fun sigStar ↦
                let chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
                (PMF.uniformOfFintype CK).bind fun ckRand ↦
                  (PMF.uniformOfFintype Bool).bind fun μ ↦
                    let ckChal := if μ then ckRand else ckReal
                    (ProbComp.eval (((A.phase2 p.1.2 (chStar, ckChal)).runState
                      (adPhase2OracleOpt dbeSS ske ots true vkStar pp chStar)).run p.2)).bind
                        fun g ↦ PMF.pure (g.1 == μ)
        else (PMF.uniformOfFintype Bool).bind fun μ ↦ PMF.pure (false == μ)) := by
    refine congrArg (PMF.bind _) (funext fun ⟨⟨sStar, stA⟩, st⟩ ↦ ?_)
    by_cases hs : sStar ⊆ st.kq \ st.cq
    · have hbody := eval_adGameChallengeBody_eq_bind_withZ dbeSS ske mode sStar
        (restrictKeys sStar st.pks) pp vkStar
      simp only [hs, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, hbody, PMF.bind_bind]
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype (Fin L → Bool))]
      refine congrArg (PMF.bind _) (funext fun z ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
      refine congrArg (PMF.bind _) (funext fun ⟨cmStar, ckReal⟩ ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
      refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
    · simp only [hs, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
  rw [hLHS]
  obtain ⟨dummyKps, _⟩ := (ProbComp.eval (sampleAllADSlots dbeSS pp)).support_nonempty
  have hempty : ADState.empty L (ADUSK USK_SS) (ADUPK UPK_SS) =
      mkRealADState dummyKps (fun _ ↦ false) (ADKeySets.empty L) := by
    ext <;> simp
  rw [hempty, hmain vkStar skStar pp (A.phase1 pp) (ADKeySets.empty L) dummyKps (fun _ ↦ false)]
  have huniv : Finset.univ \ (ADKeySets.empty L).kq = Finset.univ := by simp
  rw [huniv, eval_sampleFinset_univ, PMF.bind_map]
  have hprod :
      ProbComp.eval (sampleFin L (genPair pp)) =
      (ProbComp.eval (sampleAllADSlots dbeSS pp)).bind fun allKps ↦
        (PMF.uniformOfFintype (Fin L → Bool)).map fun u i ↦ (allKps i, u i) := by
    have h1 :
        ((ProbComp.eval (sampleAllADSlots dbeSS pp)).bind fun allKps ↦
          (PMF.uniformOfFintype (Fin L → Bool)).map fun u i ↦ (allKps i, u i)) =
        ((ProbComp.eval (sampleAllADSlots dbeSS pp)).bind fun allKps ↦
          (PMF.uniformOfFintype (Fin L → Bool)).map fun u ↦ (allKps, u)).map
            (fun p i ↦ (p.1 i, p.2 i)) := by
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [h1, ← eval_sampleFin_uniform_bool, sampleAllADSlots_eq, eval_sampleFin_prod, PMF.map_comp]
    have hfun : (fun i : Fin L ↦ do
          let x ← (do let kp0 ← dbeSS.genKey (slotIdx i false) pp
                      let kp1 ← dbeSS.genKey (slotIdx i true) pp
                      return (kp0, kp1))
          let y ← ($ᵗ Bool : ProbComp Bool)
          return (x, y)) = genPair pp := by
      funext i; simp [genPair, bind_assoc]
    rw [hfun]
    symm
    have hid : (fun p : (Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) × (Fin L → Bool) ↦
        fun i ↦ (p.1 i, p.2 i)) ∘
        (fun ab : Fin L → ((USK_SS × UPK_SS) × (USK_SS × UPK_SS)) × Bool ↦
          (fun i ↦ (ab i).1, fun i ↦ (ab i).2)) = id := rfl
    rw [hid, PMF.map_id]
  rw [hprod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun allKps ↦ ?_)
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun u ↦ ?_)
  dsimp only [Function.comp_def]
  simp only [Option.elim_some, eval_adRealEagerExp]
  exact PMF.bind_comm _ _ _

/-! ### Lemma C: Gentry–Waters `(u, z)` Lazy-Coupling Equivalence -/

/-- State invariant for `ADKeySets`: `cq` and `dq` are disjoint, and `uVis` is populated exactly on
`cq ∪ dq`. -/
private def ADKeySets.Valid (ks : ADKeySets L) : Prop :=
  Disjoint ks.cq ks.dq ∧ ∀ j, j ∈ ks.cq ∪ ks.dq ↔ (ks.uVis j).isSome = true

private theorem ADKeySets.valid_empty : (ADKeySets.empty L).Valid := by
  simp [ADKeySets.Valid]

/-- Merge revealed bits `uVis` with fresh uniform fallback bits `u`. -/
private def mergeU (uVis : Fin L → Option Bool) (u : Fin L → Bool) : Fin L → Bool :=
  fun j ↦ (uVis j).getD (u j)

private theorem mergeU_update_none {uVis : Fin L → Option Bool} {i : Fin L}
    (hnone : uVis i = none) (u : Fin L → Bool) (ui : Bool) :
    mergeU uVis (updateFin u i ui) = mergeU (updateFin uVis i (some ui)) u := by
  funext j
  by_cases hj : j = i
  · subst j; simp [mergeU, hnone]
  · simp [mergeU, hj]

private theorem mergeU_update_some {uVis : Fin L → Option Bool} {i : Fin L} {u0 : Bool}
    (hsome : uVis i = some u0) :
    updateFin uVis i (some u0) = uVis := by
  funext j
  by_cases hj : j = i
  · subst j; simp [hsome]
  · simp [hj]

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
private theorem eval_adSimPhase2Eager_eq_real [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (vkStar : VK) (pp : PP) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (prog : ProbOracleComp (ADQuery2Spec L (ADCH L CH_SS CT_SKE Sig VK) CK AU) Bool)
    (ks : ADKeySets L) :
    (ProbComp.eval ((prog.runState
        (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps)).run ks)).map Prod.fst =
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
        (ProbComp.eval ((prog.runState
          (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps
            (mergeU ks.uVis u))).run ks)).map Prod.fst := by
  induction prog using OracleComp.induction generalizing ks with
  | pure g =>
    simp [ProbOracleComp.runState]
  | query_bind q cont ih =>
    rcases q with n | q
    · rw [runState_step_inl']
      conv_rhs => arg 2; ext u; rw [runState_step_inl']
      simp only [ProbComp.eval_bind, PMF.map_bind]
      conv_rhs => rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun x ↦ ih x ks)
    · rw [runState_step_inr']
      conv_rhs => arg 2; ext u; rw [runState_step_inr']
      rw [adSimPhase2Eager_run]
      conv_rhs => arg 2; ext u; rw [adRealPhase2Eager_run]
      by_cases hadm : q.users ⊆ ks.kq \ ks.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar
      · simp only [hadm.1, hadm.2.1, hadm.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        cases hvu : ks.uVis q.idx with
        | some u0 =>
          have hupd : updateFin ks.uVis q.idx (some u0) = ks.uVis := mergeU_update_some hvu
          have hmu : ∀ u : Fin L → Bool, mergeU ks.uVis u q.idx = u0 := fun u ↦ by
            simp [mergeU, hvu]
          set ks' : ADKeySets L := { ks with dq := insert q.idx ks.dq }
          have hks' : ({ ks with
              dq := insert q.idx ks.dq
              uVis := updateFin ks.uVis q.idx (some u0) } : ADKeySets L) = ks' := by
            simp [ks', hupd]
          simp only [pure_bind, hmu, hks']
          by_cases hvk : q.header.vk = vkStar
          · simp only [hvk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks'
          · simp only [hvk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
              PMF.pure_bind, PMF.map_bind]
            conv_rhs => rw [PMF.bind_comm]
            exact congrArg (PMF.bind _) (funext fun res ↦ ih res ks')
        | none =>
          rw [uniformOfFintype_fun_split q.idx]
          simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_bind]
          refine congrArg (PMF.bind _) (funext fun ui ↦ ?_)
          set ks' : ADKeySets L :=
            { ks with dq := insert q.idx ks.dq, uVis := updateFin ks.uVis q.idx (some ui) }
          have hmu_i : ∀ u : Fin L → Bool, mergeU ks.uVis (updateFin u q.idx ui) q.idx = ui :=
            fun u ↦ by simp [mergeU, hvu]
          have hmu_all : ∀ u : Fin L → Bool,
              mergeU ks.uVis (updateFin u q.idx ui) = mergeU ks'.uVis u :=
            fun u ↦ mergeU_update_none hvu u ui
          simp only [hmu_i]
          conv_rhs => arg 2; ext u; rw [hmu_all u]
          by_cases hvk : q.header.vk = vkStar
          · simp only [hvk, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks'
          · simp only [hvk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
              PMF.pure_bind]
            conv_rhs => rw [PMF.bind_comm]
            exact congrArg (PMF.bind _) (funext fun res ↦ ih res ks')
      · simp only [hadm, ↓reduceIte, pure_bind]
        exact ih none ks

private theorem eval_adEagerChalPhase2_sim_eq_real [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (z : Fin L → Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ)
    (out : (Finset (Fin L) × σ) × ADKeySets L) :
    ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
        (fun _ ↦ false) z true A out) =
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
        ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
          (mergeU out.2.uVis u) z false A out) := by
  rcases out with ⟨⟨sStar, stA⟩, ks⟩
  rw [eval_adEagerChalPhase2]
  conv_rhs => arg 2; ext u; rw [eval_adEagerChalPhase2]
  simp only [↓reduceIte, Bool.false_eq_true]
  by_cases hs : sStar ⊆ ks.kq \ ks.cq
  · simp only [hs, ↓reduceIte]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ⟨cmStar, ckReal⟩ ↦ ?_)
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ckRand ↦ ?_)
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
    set chStar : ADCH L CH_SS CT_SKE Sig VK := ⟨cmStar, sigStar, vkStar⟩
    set ckChal := if μ then ckRand else ckReal
    have hp2 := eval_adSimPhase2Eager_eq_real dbeSS ske ots vkStar pp chStar allKps
      (A.phase2 stA (chStar, ckChal)) ks
    have hL :
        (ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
          (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps)).run ks)).bind
          (fun p ↦ PMF.pure (p.1 == μ)) =
        ((ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
          (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps)).run ks)).map Prod.fst).map
            (· == μ) := by
      simp [Function.comp_def, PMF.map]
    have hR (u : Fin L → Bool) :
        (ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
          (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps
            (mergeU ks.uVis u))).run ks)).bind (fun p ↦ PMF.pure (p.1 == μ)) =
        ((ProbComp.eval (((A.phase2 stA (chStar, ckChal)).runState
          (adRealPhase2Eager dbeSS ske ots vkStar pp chStar allKps
            (mergeU ks.uVis u))).run ks)).map Prod.fst).map (· == μ) := by
      simp [Function.comp_def, PMF.map]
    rw [hL, hp2, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun u ↦ (hR u).symm)
  · simp only [hs, ↓reduceIte, PMF.bind_const]

private theorem eval_adSimPhase1Eager_congr_z [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ)
    (prog : ProbOracleComp
      (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU)
      (Finset (Fin L) × σ))
    (ks : ADKeySets L) (z₁ z₂ : Fin L → Bool)
    (hz : ∀ j, j ∉ ks.cq → z₁ j = z₂ j) :
    (ProbComp.eval ((prog.runState
        (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z₁)).run ks)).bind (fun out ↦
          ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
            (fun _ ↦ false) z₁ true A out)) =
    (ProbComp.eval ((prog.runState
        (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z₂)).run ks)).bind fun out ↦
          ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
            (fun _ ↦ false) z₂ true A out) := by
  induction prog using OracleComp.induction generalizing ks with
  | pure res =>
    rcases res with ⟨sStar, stA⟩
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      eval_adEagerChalPhase2]
    by_cases hs : sStar ⊆ ks.kq \ ks.cq
    · have hmask : maskBits sStar z₁ = maskBits sStar z₂ := by
        funext j
        by_cases hj : j ∈ sStar
        · simp [hj, hz j (Finset.mem_sdiff.mp (hs hj)).2]
        · simp [hj]
      simp only [hs, ↓reduceIte, eval_adGameChallengeBodyWithZ, hmask]
    · simp only [hs, ↓reduceIte]
  | query_bind q cont ih =>
    rcases q with n | q
    · rw [runState_step_inl', runState_step_inl']
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun x ↦ ih x ks hz)
    · rw [runState_step_inr', runState_step_inr']
      cases q with
      | genKey i =>
        rw [adSimPhase1Eager_genKey, adSimPhase1Eager_genKey]
        by_cases hi : i ∉ ks.kq
        · simp only [hi, not_false_eq_true, ↓reduceIte, pure_bind]
          exact ih _ { ks with kq := insert i ks.kq } hz
        · simp only [hi, ↓reduceIte, pure_bind]
          exact ih none ks hz
      | corrupt i =>
        rw [adSimPhase1Eager_corrupt, adSimPhase1Eager_corrupt]
        by_cases hc : i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq
        · have hzi : z₁ i = z₂ i := hz i hc.2.1
          have htb : adTargetBit branch z₁ i = adTargetBit branch z₂ i := by
            cases branch <;> simp [hzi]
          simp only [hc, not_false_eq_true, true_and, ↓reduceIte, htb, pure_bind]
          refine ih _ { ks with
            cq := insert i ks.cq
            uVis := updateFin ks.uVis i (some (!(adTargetBit branch z₂ i))) } ?_
          intro j hj
          exact hz j (fun hmem ↦ hj (Finset.mem_insert_of_mem hmem))
        · simp only [hc, ↓reduceIte, pure_bind]
          exact ih none ks hz
      | decaps S ch i au =>
        rw [adSimPhase1Eager_decaps, adSimPhase1Eager_decaps]
        by_cases hd : S ⊆ ks.kq \ ks.cq ∧ i ∈ S
        · simp only [hd, ↓reduceIte, and_self]
          cases ks.uVis i with
          | some u0 =>
            simp only [pure_bind]
            by_cases hvk : ch.vk = vkStar
            · simp only [hvk, ↓reduceIte, pure_bind]
              exact ih none { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some u0) }
                hz
            · simp only [hvk, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_bind]
              exact congrArg (PMF.bind _) (funext fun res ↦
                ih res { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some u0) } hz)
          | none =>
            simp only [bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
            refine congrArg (PMF.bind _) (funext fun ui ↦ ?_)
            by_cases hvk : ch.vk = vkStar
            · simp only [hvk, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
              exact ih none { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some ui) }
                hz
            · simp only [hvk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
                PMF.pure_bind]
              exact congrArg (PMF.bind _) (funext fun res ↦
                ih res { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some ui) } hz)
        · simp only [hd, ↓reduceIte, pure_bind]
          exact ih none ks hz

private theorem eval_adSimPhase1Eager_eq_real [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ)
    (prog : ProbOracleComp
      (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU)
      (Finset (Fin L) × σ))
    (ks : ADKeySets L) (hks : ks.Valid) :
    (PMF.uniformOfFintype (Fin L → Bool)).bind (fun z ↦
      (ProbComp.eval ((prog.runState
        (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z)).run ks)).bind fun out ↦
          ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
            (fun _ ↦ false) z true A out)) =
    (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
        (ProbComp.eval ((prog.runState
          (adRealPhase1Eager dbeSS ske ots vkStar pp allKps (mergeU ks.uVis u))).run ks)).bind
            fun out ↦
              ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp allKps
                (mergeU ks.uVis u) z false A out) := by
  induction prog using OracleComp.induction generalizing ks with
  | pure res =>
    refine congrArg (PMF.bind _) (funext fun z ↦ ?_)
    simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
    exact eval_adEagerChalPhase2_sim_eq_real dbeSS ske ots mode vkStar skStar pp allKps z A
      (res, ks)
  | query_bind q cont ih =>
    rcases q with n | q
    · conv_lhs => arg 2; ext z; rw [runState_step_inl']
      conv_rhs => arg 2; ext z; arg 2; ext u; rw [runState_step_inl']
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (ProbComp.eval (ProbComp.unifFin n))]
      conv_rhs =>
        arg 2; ext z
        rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))
          (ProbComp.eval (ProbComp.unifFin n))]
      conv_rhs =>
        rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))
          (ProbComp.eval (ProbComp.unifFin n))]
      exact congrArg (PMF.bind _) (funext fun x ↦ ih x ks hks)
    · conv_lhs => arg 2; ext z; rw [runState_step_inr']
      conv_rhs => arg 2; ext z; arg 2; ext u; rw [runState_step_inr']
      cases q with
      | genKey i =>
        conv_lhs => arg 2; ext z; rw [adSimPhase1Eager_genKey]
        conv_rhs => arg 2; ext z; arg 2; ext u; rw [adRealPhase1Eager_genKey]
        by_cases hi : i ∉ ks.kq
        · simp only [hi, not_false_eq_true, ↓reduceIte, pure_bind]
          exact ih _ { ks with kq := insert i ks.kq } hks
        · simp only [hi, ↓reduceIte, pure_bind]
          exact ih none ks hks
      | corrupt i =>
        conv_lhs => arg 2; ext z; rw [adSimPhase1Eager_corrupt]
        conv_rhs => arg 2; ext z; arg 2; ext u; rw [adRealPhase1Eager_corrupt]
        by_cases hc : i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq
        · have hnone : ks.uVis i = none := by
            cases hvu : ks.uVis i with
            | none => rfl
            | some b =>
              have hmem : i ∈ ks.cq ∪ ks.dq := (hks.2 i).mpr (by simp [hvu])
              rcases Finset.mem_union.mp hmem with h1 | h2
              · exact absurd h1 hc.2.1
              · exact absurd h2 hc.2.2
          simp only [hc, not_false_eq_true, true_and, ↓reduceIte, pure_bind]
          -- Split `z` at `i` on LHS and re-index `zi` by `e` so `!(adTargetBit branch z i) = ui`.
          rw [uniformOfFintype_fun_split i]
          let e : Bool ≃ Bool :=
            if branch then Equiv.refl Bool
            else {
              toFun := Bool.not
              invFun := Bool.not
              left_inv := Bool.not_not
              right_inv := Bool.not_not
            }
          have he_targ : ∀ (zRest : Fin L → Bool) (ui : Bool),
              (!adTargetBit branch (updateFin zRest i (e ui)) i) = ui := by
            intro zRest ui
            cases branch <;> simp [e]
          rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
          -- Split `u` at `i` on RHS and commute `ui` outside `z`.
          conv_rhs =>
            arg 2; ext z
            rw [uniformOfFintype_fun_split i]
          conv_rhs => rw [PMF.bind_comm]
          refine congrArg (PMF.bind _) (funext fun ui ↦ ?_)
          dsimp only [Function.comp_def]
          set ks' : ADKeySets L :=
            { ks with cq := insert i ks.cq, uVis := updateFin ks.uVis i (some ui) }
          have hks' : ks'.Valid := by
            refine ⟨Finset.disjoint_insert_left.mpr ⟨hc.2.2, hks.1⟩, fun j ↦ ?_⟩
            by_cases hj : j = i
            · subst j; simp [ks']
            · simp [ks', hj, hks.2 j]
          -- Simplify LHS using `he_targ` and `eval_adSimPhase1Eager_congr_z`.
          have hLHS_congr : ∀ zRest : Fin L → Bool,
              (ProbComp.eval ((ProbOracleComp.runState
                  (cont (some ⟨(slotPair (allKps i)
                    (!adTargetBit branch (updateFin zRest i (e ui)) i)).1,
                    !adTargetBit branch (updateFin zRest i (e ui)) i⟩))
                  (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps
                    (updateFin zRest i (e ui)))).run
                    { ks with
                      cq := insert i ks.cq
                      uVis := updateFin ks.uVis i
                        (some (!adTargetBit branch (updateFin zRest i (e ui)) i)) })).bind
                  (fun out ↦ ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp
                    allKps (fun _ ↦ false) (updateFin zRest i (e ui)) true A out)) =
              (ProbComp.eval ((ProbOracleComp.runState
                  (cont (some ⟨(slotPair (allKps i) ui).1, ui⟩))
                  (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps zRest)).run ks')).bind
                  fun out ↦ ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp
                    allKps (fun _ ↦ false) zRest true A out) := by
            intro zRest
            simp only [he_targ]
            refine eval_adSimPhase1Eager_congr_z dbeSS ske ots branch mode vkStar skStar pp allKps
              A (cont (some ⟨(slotPair (allKps i) ui).1, ui⟩)) ks' (updateFin zRest i (e ui))
              zRest ?_
            intro j hj
            have hji : j ≠ i := fun h ↦ hj (by simp [ks', h])
            simp [hji]
          have hmu_i : ∀ uRest : Fin L → Bool,
              mergeU ks.uVis (updateFin uRest i ui) i = ui := fun uRest ↦ by
            simp [mergeU, hnone]
          have hmu_all : ∀ uRest : Fin L → Bool,
              mergeU ks.uVis (updateFin uRest i ui) = mergeU ks'.uVis uRest := fun uRest ↦
            mergeU_update_none hnone uRest ui
          trans ((PMF.uniformOfFintype (Fin L → Bool)).bind fun zRest ↦
            (ProbComp.eval ((ProbOracleComp.runState
              (cont (some ⟨(slotPair (allKps i) ui).1, ui⟩))
              (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps zRest)).run ks')).bind
              fun out ↦ ProbComp.eval (adEagerChalPhase2 dbeSS ske ots mode vkStar skStar pp
                allKps (fun _ ↦ false) zRest true A out))
          · exact congrArg (PMF.bind _) (funext hLHS_congr)
          · rw [ih (some ⟨(slotPair (allKps i) ui).1, ui⟩) ks' hks']
            refine congrArg (PMF.bind _) (funext fun zRest ↦ ?_)
            refine congrArg (PMF.bind _) (funext fun uRest ↦ ?_)
            simp only [hmu_i]
            rw [hmu_all uRest]
        · simp only [hc, ↓reduceIte, pure_bind]
          exact ih none ks hks
      | decaps S ch i au =>
        conv_lhs => arg 2; ext z; rw [adSimPhase1Eager_decaps]
        conv_rhs => arg 2; ext z; arg 2; ext u; rw [adRealPhase1Eager_decaps]
        by_cases hd : S ⊆ ks.kq \ ks.cq ∧ i ∈ S
        · have hnotcq : i ∉ ks.cq := (Finset.mem_sdiff.mp (hd.1 hd.2)).2
          simp only [hd, ↓reduceIte, and_self]
          cases hvu : ks.uVis i with
          | some u0 =>
            have hupd : updateFin ks.uVis i (some u0) = ks.uVis := mergeU_update_some hvu
            have hmu : ∀ u : Fin L → Bool, mergeU ks.uVis u i = u0 := fun u ↦ by
              simp [mergeU, hvu]
            set ks' : ADKeySets L := { ks with dq := insert i ks.dq }
            have hks'_eq : ({ ks with
                dq := insert i ks.dq
                uVis := updateFin ks.uVis i (some u0) } : ADKeySets L) = ks' := by
              simp [ks', hupd]
            have hks' : ks'.Valid := by
              refine ⟨Finset.disjoint_insert_right.mpr ⟨hnotcq, hks.1⟩, fun j ↦ ?_⟩
              by_cases hj : j = i
              · subst j; simp [ks', hvu]
              · simp [ks', hj, hks.2 j]
            simp only [pure_bind, hmu, hks'_eq]
            by_cases hvk : ch.vk = vkStar
            · simp only [hvk, ↓reduceIte, pure_bind]
              exact ih none ks' hks'
            · simp only [hvk, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, PMF.bind_bind]
              rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
              conv_rhs =>
                arg 2; ext z
                rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
              conv_rhs => rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
              exact congrArg (PMF.bind _) (funext fun res ↦ ih res ks' hks')
          | none =>
            conv_rhs =>
              arg 2; ext z
              rw [uniformOfFintype_fun_split i]
            conv_rhs => rw [PMF.bind_comm]
            simp only [bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
            rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (PMF.uniformOfFintype Bool)]
            refine congrArg (PMF.bind _) (funext fun ui ↦ ?_)
            set ks' : ADKeySets L :=
              { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some ui) }
            have hks' : ks'.Valid := by
              refine ⟨Finset.disjoint_insert_right.mpr ⟨hnotcq, hks.1⟩, fun j ↦ ?_⟩
              by_cases hj : j = i
              · subst j; simp [ks']
              · simp [ks', hj, hks.2 j]
            have hmu_i : ∀ uRest : Fin L → Bool, mergeU ks.uVis (updateFin uRest i ui) i = ui :=
              fun uRest ↦ by simp [mergeU, hvu]
            have hmu_all : ∀ uRest : Fin L → Bool,
                mergeU ks.uVis (updateFin uRest i ui) = mergeU ks'.uVis uRest :=
              fun uRest ↦ mergeU_update_none hvu uRest ui
            simp only [hmu_i]
            conv_rhs => arg 2; ext z; arg 2; ext uRest; rw [hmu_all uRest]
            by_cases hvk : ch.vk = vkStar
            · simp only [hvk, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
              exact ih none ks' hks'
            · simp only [hvk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
                PMF.pure_bind]
              rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
              conv_rhs =>
                arg 2; ext z
                rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
              conv_rhs => rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
              exact congrArg (PMF.bind _) (funext fun res ↦ ih res ks' hks')
        · simp only [hd, ↓reduceIte, pure_bind]
          exact ih none ks hks

/-- Lemma C: For fixed `(vkStar, skStar, pp, allKps)`, averaging `adSimEagerExp` over uniform `z`
equals averaging `adRealEagerExp` over independent uniform `(u, z)`. -/
theorem eval_adSimEagerExp_eq_real [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (branch : Bool) (mode : ADGameMode) (vkStar : VK) (skStar : SK_OTS) (pp : PP)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    (PMF.uniformOfFintype (Fin L → Bool)).bind (fun z ↦
      ProbComp.eval (adSimEagerExp dbeSS ske ots branch mode vkStar skStar pp allKps z A)) =
    (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
        ProbComp.eval (adRealEagerExp dbeSS ske ots mode vkStar skStar pp allKps u z A) := by
  have h := eval_adSimPhase1Eager_eq_real dbeSS ske ots branch mode vkStar skStar pp allKps A
    (A.phase1 pp) (ADKeySets.empty L) ADKeySets.valid_empty
  have hmerge : ∀ u : Fin L → Bool, mergeU (ADKeySets.empty L).uVis u = u := fun u ↦ by
    funext j; simp [mergeU]
  simp only [eval_adSimEagerExp, eval_adRealEagerExp]
  rw [h, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun u ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun z ↦ ?_)
  rw [hmerge u]

/-! ### Lemmas 5.2, 5.3, and Theorem 5.2 -/

/-- Exact world equivalence: running `adSSSimExp` inside `ssCcaWorld dbeSS ssAllowNeAux` on bit `b`
produces the exact same distribution as the OTS-filtered hybrid experiment `adGameExpOpt true` in
mode `adSimTargetMode branch b`. -/
theorem eval_ssCcaWorld_adSSSimExp_eq [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct) (branch b : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (ssCcaWorld dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots branch A) b) =
      ProbComp.eval (adGameExpOpt dbeSS ske ots true (adSimTargetMode branch b) A) := by
  rw [eval_ssCcaWorld_adSSSimExp_eq_eager dbeSS ske ots hSS branch b A,
    eval_adGameExpNoVK_eq_eager dbeSS ske ots (adSimTargetMode branch b) A]
  refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun pp ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun allKps ↦ ?_)
  exact eval_adSimEagerExp_eq_real dbeSS ske ots branch (adSimTargetMode branch b) vkStar skStar pp
    allKps A

/-- Lemma 5.2 (`lem:dbe-adcca-g0-g1`, OTS-filtered games `G₀'` and `G₁'`): exact reduction to the
SS-CCA security of `dbeSS`. -/
theorem adCca_g0'_g1'_eq [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g0 A)
      (adGameExpOpt dbeSS ske ots true .g1 A) =
    2 * ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots false A) := by
  rw [two_mul_ssCcaAdvantage_eq]
  simp only [Experiment.advantage,
    eval_ssCcaWorld_adSSSimExp_eq dbeSS ske ots hSS false false A,
    eval_ssCcaWorld_adSSSimExp_eq dbeSS ske ots hSS false true A,
    adSimTargetMode_false_false, adSimTargetMode_false_true]

/-- Lemma 5.2 (`lem:dbe-adcca-g0-g1`, unfiltered games `G₀` and `G₁`): combining the OTS forgery
hops on `G₀` and `G₁` with `adCca_g0'_g1'_eq`. -/
theorem adCca_g0_g1_le [Inhabited Sig] [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g0 A)
      (adGameExpOpt dbeSS ske ots false .g1 A) : ℝ) ≤
    (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g0 A) : ℝ) +
    (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g1 A) : ℝ) +
    2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots false A) : ℝ) := by
  have htri1 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g0 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g1 A))
  have htri2 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g1 A))
  have hsymm : Game.advantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
      (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g1 A)) =
      Experiment.advantage
        (adGameExpOpt dbeSS ske ots false .g1 A)
        (adGameExpOpt dbeSS ske ots true .g1 A) :=
    Game.advantage_comm _ _
  have h0 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g0 A)
      (adGameExpOpt dbeSS ske ots true .g0 A) : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g0 A) : ℝ) := by
    exact_mod_cast adGameExp_noVK_advantage_le dbeSS ske ots .g0 A
  have h1 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g1 A)
      (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g1 A) : ℝ) := by
    exact_mod_cast adGameExp_noVK_advantage_le dbeSS ske ots .g1 A
  have hmid : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g0 A)
      (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) =
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots false A) : ℝ) := by
    exact_mod_cast adCca_g0'_g1'_eq dbeSS ske ots hSS A
  have ht1 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g0 A)
      (adGameExpOpt dbeSS ske ots false .g1 A) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots false .g0 A)
        (adGameExpOpt dbeSS ske ots true .g0 A) : ℝ) +
      (Game.advantage
        (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A))
        (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g1 A)) : ℝ) := by
    exact_mod_cast htri1
  have ht2 : (Game.advantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A))
      (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g1 A)) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots true .g0 A)
        (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) +
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots false .g1 A)
        (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) := by
    rw [← hsymm]
    exact_mod_cast htri2
  linarith

/-- Lemma 5.3 (`lem:dbe-adcca-g1-g2`, OTS-filtered games `G₁'` and `G₂'`): exact reduction to the
SS-CCA security of `dbeSS`. -/
theorem adCca_g1'_g2'_eq [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g1 A)
      (adGameExpOpt dbeSS ske ots true .g2 A) =
    2 * ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots true A) := by
  rw [two_mul_ssCcaAdvantage_eq]
  simp only [Experiment.advantage,
    eval_ssCcaWorld_adSSSimExp_eq dbeSS ske ots hSS true false A,
    eval_ssCcaWorld_adSSSimExp_eq dbeSS ske ots hSS true true A,
    adSimTargetMode_true_false, adSimTargetMode_true_true]

/-- Lemma 5.3 (`lem:dbe-adcca-g1-g2`, unfiltered games `G₁` and `G₂`): combining the OTS forgery
hops on `G₁` and `G₂` with `adCca_g1'_g2'_eq`. -/
theorem adCca_g1_g2_le [Inhabited Sig] [DecidableEq CH_SS] [DecidableEq CT_SKE] [DecidableEq Sig]
    [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g1 A)
      (adGameExpOpt dbeSS ske ots false .g2 A) : ℝ) ≤
    (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g1 A) : ℝ) +
    (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g2 A) : ℝ) +
    2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots true A) : ℝ) := by
  have htri1 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g1 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g2 A))
  have htri2 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g2 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g2 A))
  have hsymm : Game.advantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g2 A))
      (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g2 A)) =
      Experiment.advantage
        (adGameExpOpt dbeSS ske ots false .g2 A)
        (adGameExpOpt dbeSS ske ots true .g2 A) :=
    Game.advantage_comm _ _
  have h1 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g1 A)
      (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g1 A) : ℝ) := by
    exact_mod_cast adGameExp_noVK_advantage_le dbeSS ske ots .g1 A
  have h2 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g2 A)
      (adGameExpOpt dbeSS ske ots true .g2 A) : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g2 A) : ℝ) := by
    exact_mod_cast adGameExp_noVK_advantage_le dbeSS ske ots .g2 A
  have hmid : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g1 A)
      (adGameExpOpt dbeSS ske ots true .g2 A) : ℝ) =
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots true A) : ℝ) := by
    exact_mod_cast adCca_g1'_g2'_eq dbeSS ske ots hSS A
  have ht1 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g1 A)
      (adGameExpOpt dbeSS ske ots false .g2 A) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots false .g1 A)
        (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) +
      (Game.advantage
        (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
        (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g2 A)) : ℝ) := by
    exact_mod_cast htri1
  have ht2 : (Game.advantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
      (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g2 A)) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots true .g1 A)
        (adGameExpOpt dbeSS ske ots true .g2 A) : ℝ) +
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots false .g2 A)
        (adGameExpOpt dbeSS ske ots true .g2 A) : ℝ) := by
    rw [← hsymm]
    exact_mod_cast htri2
  linarith

/-- Theorem 5.2 (`thm:dbe-adcca-sec`): concrete adaptive CCA security of `DBE_AD` constructed from
a correct semi-static CCA-secure `DBE_SS`, a one-message indistinguishable `SKE` (with uniform key
generation over `K_SS` and uniform message-length predicate over `CK`), and a strongly unforgeable
one-time signature `OTS`:
`Adv^{AD-CCA}(A) ≤ Adv^{SUF}_{OTS}(B_ots) + 2 Adv^{SS-CCA}(B_{ss,0}) + 2 Adv^{SS-CCA}(B_{ss,1})
  + 2 Adv^{OMI}_{SKE}(B_{omi,23}) + 2 Adv^{OMI}_{SKE}(B_{omi,34})`. -/
theorem dbeAD_adCcaAdvantage_le [Inhabited Sig] [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct)
    (hskeKey : ProbComp.eval ske.genKey = PMF.uniformOfFintype K_SS)
    (hskeLen : ∀ m₀ m₁ : CK, ske.validLen m₀ m₁ = true)
    (au₀ : AU)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    (adCcaAdvantage (dbeADScheme dbeSS ske ots) au₀ A : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g0 A) : ℝ) +
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots false A) : ℝ) +
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots true A) : ℝ) +
      2 * (ske.omiAdvantage (adOmiAdversary23 dbeSS ske ots true A) : ℝ) +
      2 * (ske.omiAdvantage (adOmiAdversary34 dbeSS ske ots true A) : ℝ) := by
  have hg0 : adCcaAdvantage (dbeADScheme dbeSS ske ots) au₀ A =
      Game.guessingAdvantage (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g0 A)) :=
    adCcaAdvantage_eq_guessingAdvantage_of_eval_eq _ au₀ A
      (eval_adGameExp_g0_eq_adCcaExperiment dbeSS ske ots au₀ A)
  have hg4 : Game.guessingAdvantage (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g4 A)) = 0 :=
    adGameExpOpt_g4_advantage_eq_zero dbeSS ske ots true A
  have htri01 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g0 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A))
    (PMF.uniformOfFintype Bool)
  have htri12 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
    (PMF.uniformOfFintype Bool)
  have htri23 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g2 A))
    (PMF.uniformOfFintype Bool)
  have htri34 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g2 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g3 A))
    (PMF.uniformOfFintype Bool)
  have htri45 := Game.advantage_triangle
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g3 A))
    (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g4 A))
    (PMF.uniformOfFintype Bool)
  have hstep0 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots false .g0 A)
      (adGameExpOpt dbeSS ske ots true .g0 A) : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g0 A) : ℝ) := by
    exact_mod_cast adGameExp_noVK_advantage_le dbeSS ske ots .g0 A
  have hstep1 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g0 A)
      (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) =
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots false A) : ℝ) := by
    exact_mod_cast adCca_g0'_g1'_eq dbeSS ske ots hSS A
  have hstep2 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g1 A)
      (adGameExpOpt dbeSS ske ots true .g2 A) : ℝ) =
      2 * (ssCcaAdvantage dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots true A) : ℝ) := by
    exact_mod_cast adCca_g1'_g2'_eq dbeSS ske ots hSS A
  have hstep3 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g2 A)
      (adGameExpOpt dbeSS ske ots true .g3 A) : ℝ) =
      2 * (ske.omiAdvantage (adOmiAdversary23 dbeSS ske ots true A) : ℝ) := by
    exact_mod_cast adCca_g2_g3_eq dbeSS ske ots hskeKey hskeLen true A
  have hstep4 : (Experiment.advantage
      (adGameExpOpt dbeSS ske ots true .g3 A)
      (adGameExpOpt dbeSS ske ots true .g4 A) : ℝ) =
      2 * (ske.omiAdvantage (adOmiAdversary34 dbeSS ske ots true A) : ℝ) := by
    exact_mod_cast adCca_g3_g4_eq dbeSS ske ots hskeKey hskeLen true A
  have ht01 : (Game.guessingAdvantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots false .g0 A)) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots false .g0 A)
        (adGameExpOpt dbeSS ske ots true .g0 A) : ℝ) +
      (Game.guessingAdvantage
        (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A)) : ℝ) := by
    exact_mod_cast htri01
  have ht12 : (Game.guessingAdvantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g0 A)) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots true .g0 A)
        (adGameExpOpt dbeSS ske ots true .g1 A) : ℝ) +
      (Game.guessingAdvantage
        (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A)) : ℝ) := by
    exact_mod_cast htri12
  have ht23 : (Game.guessingAdvantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g1 A)) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots true .g1 A)
        (adGameExpOpt dbeSS ske ots true .g2 A) : ℝ) +
      (Game.guessingAdvantage
        (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g2 A)) : ℝ) := by
    exact_mod_cast htri23
  have ht34 : (Game.guessingAdvantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g2 A)) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots true .g2 A)
        (adGameExpOpt dbeSS ske ots true .g3 A) : ℝ) +
      (Game.guessingAdvantage
        (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g3 A)) : ℝ) := by
    exact_mod_cast htri34
  have ht45 : (Game.guessingAdvantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g3 A)) : ℝ) ≤
      (Experiment.advantage
        (adGameExpOpt dbeSS ske ots true .g3 A)
        (adGameExpOpt dbeSS ske ots true .g4 A) : ℝ) +
      (Game.guessingAdvantage
        (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g4 A)) : ℝ) := by
    exact_mod_cast htri45
  rw [hg0]
  have hg4R : (Game.guessingAdvantage
      (ProbComp.eval (adGameExpOpt dbeSS ske ots true .g4 A)) : ℝ) = 0 := by
    exact_mod_cast hg4
  linarith

/-! ### End-to-End Instantiation: `DBE_AD` Built from `DBE_SS` -/

/-- End-to-end adaptive CCA security of `DBE_AD` instantiated with the bilinear-group scheme
`DBE_SS` (combining Theorems 4.1, 5.1, and 5.2). -/
theorem dbeAD_of_dbeSS_adCcaAdvantage_le {p : ℕ} [Fact p.Prime] {G₁ G₂ GT HK₁ HK₂ : Type}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
    [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
    [Fintype G₁] [Fintype G₂] [Fintype GT]
    [DecidableEq G₁] [DecidableEq G₂] [DecidableEq GT]
    [Inhabited Sig] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (bg : BilinearGroup p G₁ G₂ GT) (L : ℕ)
    (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × VK → ZMod p) (H₂ : HK₂ → GT → K_SS) {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L (SSCH G₁ G₂) CT_SKE) Sig)
    (hskeKey : ProbComp.eval ske.genKey = PMF.uniformOfFintype K_SS)
    (hskeLen : ∀ m₀ m₁ : CK, ske.validLen m₀ m₁ = true)
    (au₀ : AU)
    (A : ADCCAAdversary L (SSPP (2 * L) G₁ G₂ GT HK₁ HK₂) (ADUSK (SSUSK G₁))
      (ADUPK (SSUPK (2 * L) G₁ G₂)) (ADCH L (SSCH G₁ G₂) CT_SKE Sig VK) CK AU σ)
    {q₁ : ℕ} (hq₁ : ∀ pp, (A.phase1 pp).IsQueryBounded q₁) :
    let dbeSS := dbeSSScheme bg (2 * L) genHK₁ genHK₂ H₁ H₂ ℓb
    let B₀ := adSSSimExp dbeSS ske ots false A
    let B₁ := adSSSimExp dbeSS ske ots true A
    have : Nonempty GT := ⟨bg.gt⟩
    (adCcaAdvantage (dbeADScheme dbeSS ske ots) au₀ A : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g0 A) : ℝ) +
      2 * ((bdheAdvantage bg (2 * L + 1) (bdheSim bg (2 * L) genHK₁ genHK₂ H₁ H₂ ssAllowNeAux B₀) :
              ℝ) +
           (crhfAdvantage genHK₁ H₁ (crhfFinder bg (2 * L) genHK₂ H₁ H₂ ssAllowNeAux B₀) : ℝ) +
           (1 / 2 : ℝ) * (kdfAdvantage genHK₂ H₂
              (kdfDistinguisher bg (2 * L) genHK₁ H₁ H₂ ℓb ssAllowNeAux B₀) : ℝ) +
           (q₁ : ℝ) / (p : ℝ)) +
      2 * ((bdheAdvantage bg (2 * L + 1) (bdheSim bg (2 * L) genHK₁ genHK₂ H₁ H₂ ssAllowNeAux B₁) :
              ℝ) +
           (crhfAdvantage genHK₁ H₁ (crhfFinder bg (2 * L) genHK₂ H₁ H₂ ssAllowNeAux B₁) : ℝ) +
           (1 / 2 : ℝ) * (kdfAdvantage genHK₂ H₂
              (kdfDistinguisher bg (2 * L) genHK₁ H₁ H₂ ℓb ssAllowNeAux B₁) : ℝ) +
           (q₁ : ℝ) / (p : ℝ)) +
      2 * (ske.omiAdvantage (adOmiAdversary23 dbeSS ske ots true A) : ℝ) +
      2 * (ske.omiAdvantage (adOmiAdversary34 dbeSS ske ots true A) : ℝ) := by
  intro dbeSS B₀ B₁
  have : Nonempty GT := ⟨bg.gt⟩
  have hallow : ∀ chStar auStar
      (q : SSDecQuery (2 * L) (SSUPK (2 * L) G₁ G₂) (SSCH G₁ G₂) VK),
      ssAllowNeAux chStar auStar q = true → (q.header.c1, q.aux) ≠ (chStar.c1, auStar) := by
    intro chStar auStar q hq heq
    exact ((ssAllowNeAux_eq_true_iff chStar auStar q).mp hq) (congrArg Prod.snd heq)
  have hAD := dbeAD_adCcaAdvantage_le dbeSS ske ots
    (dbeSS_correct bg (2 * L) genHK₁ genHK₂ H₁ H₂ hℓ hle) hskeKey hskeLen au₀ A
  have hSS0 := dbeSS_ssCcaAdvantage_le bg (2 * L) genHK₁ genHK₂ H₁ H₂ hℓ hle ssAllowNeAux hallow B₀
    (adSSSimExp_phase1_isQueryBounded dbeSS ske ots false A hq₁)
  have hSS1 := dbeSS_ssCcaAdvantage_le bg (2 * L) genHK₁ genHK₂ H₁ H₂ hℓ hle ssAllowNeAux hallow B₁
    (adSSSimExp_phase1_isQueryBounded dbeSS ske ots true A hq₁)
  dsimp only at hSS0 hSS1
  linarith

/-- End-to-end AA-CCA security of `DBE_AD` instantiated with `DBE_SS`, obtained by composing
Lemma 3.1 (`aaCcaAdvantage_eq_adCcaAdvantage`) with `dbeAD_of_dbeSS_adCcaAdvantage_le`. -/
theorem dbeAD_of_dbeSS_aaCcaAdvantage_le {p : ℕ} [Fact p.Prime] {G₁ G₂ GT HK₁ HK₂ : Type}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
    [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
    [Fintype G₁] [Fintype G₂] [Fintype GT]
    [DecidableEq G₁] [DecidableEq G₂] [DecidableEq GT]
    [Inhabited Sig] [DecidableEq CT_SKE] [DecidableEq Sig] [DecidableEq VK]
    (bg : BilinearGroup p G₁ G₂ GT) (L : ℕ)
    (genHK₁ : ProbComp HK₁) (genHK₂ : ProbComp HK₂)
    (H₁ : HK₁ → G₂ × VK → ZMod p) (H₂ : HK₂ → GT → K_SS) {ℓb : ℕ}
    (hℓ : 1 ≤ ℓb) (hle : 2 ^ ℓb ≤ p)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L (SSCH G₁ G₂) CT_SKE) Sig)
    (hskeKey : ProbComp.eval ske.genKey = PMF.uniformOfFintype K_SS)
    (hskeLen : ∀ m₀ m₁ : CK, ske.validLen m₀ m₁ = true)
    (au₀ : AU)
    (A : AACCAAdversary L (SSPP (2 * L) G₁ G₂ GT HK₁ HK₂) (ADUSK (SSUSK G₁))
      (ADUPK (SSUPK (2 * L) G₁ G₂)) (ADCH L (SSCH G₁ G₂) CT_SKE Sig VK) CK AU σ)
    {q₁ : ℕ} (hq₁ : ∀ pp, ((aaToAdAdversary A).phase1 pp).IsQueryBounded q₁) :
    let dbeSS := dbeSSScheme bg (2 * L) genHK₁ genHK₂ H₁ H₂ ℓb
    let A' := aaToAdAdversary A
    let B₀ := adSSSimExp dbeSS ske ots false A'
    let B₁ := adSSSimExp dbeSS ske ots true A'
    have : Nonempty GT := ⟨bg.gt⟩
    (aaCcaAdvantage (dbeADScheme dbeSS ske ots) au₀ A : ℝ) ≤
      (otsSufAdvantage ots (adOtsForgerExp dbeSS ske ots .g0 A') : ℝ) +
      2 * ((bdheAdvantage bg (2 * L + 1) (bdheSim bg (2 * L) genHK₁ genHK₂ H₁ H₂ ssAllowNeAux B₀) :
              ℝ) +
           (crhfAdvantage genHK₁ H₁ (crhfFinder bg (2 * L) genHK₂ H₁ H₂ ssAllowNeAux B₀) : ℝ) +
           (1 / 2 : ℝ) * (kdfAdvantage genHK₂ H₂
              (kdfDistinguisher bg (2 * L) genHK₁ H₁ H₂ ℓb ssAllowNeAux B₀) : ℝ) +
           (q₁ : ℝ) / (p : ℝ)) +
      2 * ((bdheAdvantage bg (2 * L + 1) (bdheSim bg (2 * L) genHK₁ genHK₂ H₁ H₂ ssAllowNeAux B₁) :
              ℝ) +
           (crhfAdvantage genHK₁ H₁ (crhfFinder bg (2 * L) genHK₂ H₁ H₂ ssAllowNeAux B₁) : ℝ) +
           (1 / 2 : ℝ) * (kdfAdvantage genHK₂ H₂
              (kdfDistinguisher bg (2 * L) genHK₁ H₁ H₂ ℓb ssAllowNeAux B₁) : ℝ) +
           (q₁ : ℝ) / (p : ℝ)) +
      2 * (ske.omiAdvantage (adOmiAdversary23 dbeSS ske ots true A') : ℝ) +
      2 * (ske.omiAdvantage (adOmiAdversary34 dbeSS ske ots true A') : ℝ) := by
  intro dbeSS A' B₀ B₁
  rw [aaCcaAdvantage_eq_adCcaAdvantage]
  exact dbeAD_of_dbeSS_adCcaAdvantage_le bg L genHK₁ genHK₂ H₁ H₂ hℓ hle ske ots hskeKey hskeLen
    au₀ A' hq₁

end ADSecurity

end Papers.arxiv_2506_10338
