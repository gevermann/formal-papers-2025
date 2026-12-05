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

public import Papers.arxiv_2506_10338.ADReductions
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Key Pre-Sampling for the Adaptive-to-Semi-Static Simulator (Section 5.2)

This module proves Lemma B (`eval_ssCcaWorld_adSSSimExp_eq_eager`): under `dbeSS.Correct`,
pre-sampling all `2 * L` semi-static keys upfront in
`ssCcaWorld dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots branch A) b` yields the fixed-key
simulator `adSimEagerExp` with mode `adSimTargetMode branch b`.

## Main results

- `Papers.arxiv_2506_10338.eval_ssCcaWorld_adSSSimExp_eq_eager`: key pre-sampling equivalence
  for `adSSSimExp`.
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability

section ADSimEager

variable {L : ℕ} {PP USK_SS UPK_SS CH_SS K_SS CK CT_SKE VK SK_OTS Sig AU σ : Type}
  [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK]

/-! ### Key Pre-Sampling for `adSSSimExp` (Lemma B) -/

private theorem embedTargKeys_slotIdx (branch : Bool) (z : Fin L → Bool)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS)) (j : Fin L) (c : Bool) :
    embedTargKeys branch z allKps (slotIdx j c) =
      if c = adTargetBit branch z j then some (slotPair (allKps j) c) else none := by
  have h1 : (2 * j.val + 1) / 2 = j.val := by omega
  rw [embedTargKeys_apply]
  cases c <;> simp [h1]

private theorem mem_adTargSet_slotIdx (branch : Bool) (z : Fin L → Bool) (j : Fin L) (c : Bool) :
    slotIdx j c ∈ adTargSet branch z ↔ c = adTargetBit branch z j := by
  rw [slotIdx_mem_adTargSet_iff, eq_comm]

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
private theorem eval_sampleSSKeys_adTargSet_prod
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (branch : Bool) (z : Fin L → Bool) (pp : PP) :
    (ProbComp.eval (sampleSSKeys dbeSS (adTargSet branch z) pp)).bind (fun chalKeys ↦
      (ProbComp.eval (sampleFin L fun i ↦
        dbeSS.genKey (slotIdx i (!(adTargetBit branch z i))) pp)).map fun extKps ↦
          (chalKeys, extKps)) =
    (ProbComp.eval (sampleAllADSlots dbeSS pp)).map fun allKps ↦
      (embedTargKeys branch z allKps,
        fun i ↦ slotPair (allKps i) (!(adTargetBit branch z i))) := by
  let gSS : Fin (2 * L) → ProbComp (Option (USK_SS × UPK_SS)) :=
    fun k ↦ if k ∈ adTargSet branch z then some <$> dbeSS.genKey k pp else pure none
  change (ProbComp.eval (sampleFin (2 * L) gSS)).bind _ = _
  rw [eval_sampleFin_two_mul gSS, PMF.bind_map]
  let pairGen : Fin L → ProbComp (Option (USK_SS × UPK_SS) × Option (USK_SS × UPK_SS)) :=
    fun i ↦ do let a0 ← gSS (slotIdx i false); let a1 ← gSS (slotIdx i true); return (a0, a1)
  have h1 :
      (ProbComp.eval (sampleFin L pairGen)).bind (fun pair ↦
        (ProbComp.eval (sampleFin L fun i ↦
          dbeSS.genKey (slotIdx i (!(adTargetBit branch z i))) pp)).map fun extKps ↦
            ((fun k : Fin (2 * L) ↦
              if k.val % 2 = 0 then (pair ⟨k.val / 2, by omega⟩).2
              else (pair ⟨k.val / 2, by omega⟩).1), extKps)) =
      ((ProbComp.eval (sampleFin L pairGen)).bind fun pair ↦
        (ProbComp.eval (sampleFin L fun i ↦
          dbeSS.genKey (slotIdx i (!(adTargetBit branch z i))) pp)).map fun extKps ↦
            (pair, extKps)).map fun p ↦
              ((fun k : Fin (2 * L) ↦
                if k.val % 2 = 0 then (p.1 ⟨k.val / 2, by omega⟩).2
                else (p.1 ⟨k.val / 2, by omega⟩).1), p.2) := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (ProbComp.eval (sampleFin L pairGen)).bind _ = _
  simp only [Function.comp_def]
  rw [h1, eval_sampleFin_prod pairGen, PMF.map_comp]
  -- Compare coordinate-by-coordinate `sampleFin L` with `sampleAllADSlots`.
  have hcoord : ∀ i : Fin L,
      ProbComp.eval (do
        let x ← pairGen i
        let y ← dbeSS.genKey (slotIdx i (!(adTargetBit branch z i))) pp
        return (x, y)) =
      (ProbComp.eval (do
        let kp0 ← dbeSS.genKey (slotIdx i false) pp
        let kp1 ← dbeSS.genKey (slotIdx i true) pp
        return (kp0, kp1))).map fun kp ↦
          ((if false = adTargetBit branch z i then some kp.1 else none,
            if true = adTargetBit branch z i then some kp.2 else none),
           slotPair kp (!(adTargetBit branch z i))) := by
    intro i
    simp only [pairGen, gSS, mem_adTargSet_slotIdx]
    cases htb : adTargetBit branch z i
    · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_false, slotPair_true,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
        PMF.pure_bind, PMF.map_bind, PMF.pure_map, Function.comp_def]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, slotPair_false,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
        PMF.pure_bind, PMF.map_bind, PMF.pure_map, Function.comp_def]
      exact PMF.bind_comm _ _ _
  have hfin : ∀ {n : ℕ} {α β : Type} (f : Fin n → ProbComp α) (g : Fin n → ProbComp β)
      (h : Fin n → α → β) (heq : ∀ i, ProbComp.eval (g i) = (ProbComp.eval (f i)).map (h i)),
      ProbComp.eval (sampleFin n g) =
        (ProbComp.eval (sampleFin n f)).map (fun a i ↦ h i (a i)) := by
    intro n α β f g h heq
    induction n with
    | zero =>
      simp only [eval_sampleFin_zero, PMF.pure_map]
      congr 1; funext i; exact i.elim0
    | succ m ih =>
      simp only [eval_sampleFin_succ, PMF.map_bind, PMF.pure_map]
      rw [heq 0, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun x0 ↦ ?_)
      dsimp only [Function.comp_def]
      rw [ih (fun j ↦ f j.succ) (fun j ↦ g j.succ) (fun j ↦ h j.succ) (fun j ↦ heq j.succ),
        PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun xt ↦ ?_)
      dsimp only [Function.comp_def]
      congr 1; funext j; cases j using Fin.cases <;> rfl
  rw [hfin _ _ _ hcoord, PMF.map_comp]
  refine congrArg (fun f ↦ PMF.map f _) ?_
  funext allKps
  simp only [Function.comp_def, Prod.mk.injEq]
  refine ⟨?_, trivial⟩
  funext k
  have hkl := k.isLt
  rw [embedTargKeys_apply]
  by_cases hmod : k.val % 2 = 0
  · cases htb : adTargetBit branch z ⟨k.val / 2, by omega⟩ <;> simp [hmod, htb]
  · cases htb : adTargetBit branch z ⟨k.val / 2, by omega⟩ <;> simp [hmod, htb]

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
private theorem ssDecOracle_adSim_eq_dbeADDecaps [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct)
    (branch : Bool) (z : Fin L → Bool) (vkStar : VK)
    (pp : PP) (hpp : pp ∈ (ProbComp.eval dbeSS.setup).support)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (hall : allKps ∈ (ProbComp.eval (sampleAllADSlots dbeSS pp)).support)
    (allow : SSDecQuery (2 * L) UPK_SS CH_SS VK → Bool)
    (hallow : ∀ q, q.aux ≠ vkStar → allow q = true)
    (ks : ADKeySets L) (S : Finset (Fin L)) (hS : S ⊆ ks.kq \ ks.cq)
    (ch : ADCH L CH_SS CT_SKE Sig VK) (i : Fin L) (hi : i ∈ S) (ui : Bool)
    (au : AU) (hvk : ch.vk ≠ vkStar) :
    ProbComp.eval (
      if ch.vk = vkStar ∨ !ots.verify ch.vk ch.cm ch.sig then
        pure none
      else
        let use0 := decide (ch.cm.z i = ui)
        let sSub := if use0 then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z
        let chSub := if use0 then ch.cm.ch0 else ch.cm.ch1
        let ctSub := if use0 then ch.cm.ct0 else ch.cm.ct1
        let ssPks := expandADKeys (restrictKeys S (pksOfAll allKps ks.kq))
        if ui = adTargetBit branch z i then do
          let ckSSOpt ← ssDecOracle dbeSS (adTargSet branch z) pp
            (embedTargKeys branch z allKps) allow ⟨sSub, chSub, slotIdx i ui, ssPks, ch.vk⟩
          return ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub
        else do
          let ckSSOpt ← dbeSS.decaps sSub chSub (slotIdx i ui)
            (slotPair (allKps i) (!(adTargetBit branch z i))).1
            (restrictKeys sSub ssPks) pp ch.vk
          return ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub) =
    ProbComp.eval (dbeADDecaps dbeSS ske ots S ch i ⟨(slotPair (allKps i) ui).1, ui⟩
      (restrictKeys S (pksOfAll allKps ks.kq)) pp au) := by
  have hall_valid : ∀ j : Fin L, ∀ c : Bool,
      dbeSS.IsAlwaysValid (slotIdx j c) (slotPair (allKps j) c).2 pp := by
    intro j c
    have hj := sampleFin_support_apply _ allKps hall j
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hj
    obtain ⟨kp0, h0, kp1, h1, hpair⟩ := hj
    cases c
    · rw [hpair]; exact hSS.honest_valid pp hpp (slotIdx j false) kp0 h0
    · rw [hpair]; exact hSS.honest_valid pp hpp (slotIdx j true) kp1 h1
  by_cases hver : ots.verify ch.vk ch.cm ch.sig = true
  · rw [dbeADDecaps_of_mem_of_verify_true dbeSS ske ots S ch i _ _ pp au hi hver]
    simp only [hver, Bool.not_true, Bool.false_eq_true, hvk, or_self, ↓reduceIte]
    set use0 := decide (ch.cm.z i = ui)
    set sSub := if use0 then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z
    set chSub := if use0 then ch.cm.ch0 else ch.cm.ch1
    set ctSub := if use0 then ch.cm.ct0 else ch.cm.ct1
    set ssPks := expandADKeys (restrictKeys S (pksOfAll allKps ks.kq))
    have hmem_sSub : slotIdx i ui ∈ sSub := by
      by_cases hzu : ch.cm.z i = ui
      · simp only [sSub, use0, hzu, decide_true, ↓reduceIte]
        exact slotIdx_mem_adSubset0_iff.mpr ⟨hi, hzu⟩
      · have hzu' : (!(ch.cm.z i)) = ui := by
          cases h1 : ch.cm.z i <;> cases h2 : ui <;> simp_all
        simp only [sSub, use0, hzu, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact slotIdx_mem_adSubset1_iff.mpr ⟨hi, hzu'⟩
    have hsSub_elem : ∀ k ∈ sSub, ∃ j ∈ S, ∃ c : Bool, k = slotIdx j c := by
      intro k hk
      by_cases hzu : ch.cm.z i = ui
      · simp only [sSub, use0, hzu, decide_true, ↓reduceIte, mem_adSubset0_iff] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        exact ⟨j, hj, ch.cm.z j, rfl⟩
      · simp only [sSub, use0, hzu, decide_false, Bool.false_eq_true, ↓reduceIte,
          mem_adSubset1_iff] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        exact ⟨j, hj, !(ch.cm.z j), rfl⟩
    have hssPks_slot : ∀ j ∈ S, ∀ c : Bool,
        ssPks (slotIdx j c) = some (slotPair (allKps j) c).2 := by
      intro j hj c
      have hjkq : j ∈ ks.kq := (Finset.mem_sdiff.mp (hS hj)).1
      simp only [ssPks, expandADKeys_slotIdx, restrictKeys_of_mem _ hj, pksOfAll_of_mem _ hjkq,
        Option.map_some]
      cases c <;> simp
    have hsub_match :
        (if ch.cm.z i = ui then
          (do let ckOpt ← dbeSS.decaps (adSubset0 S ch.cm.z) ch.cm.ch0 (slotIdx i ui)
                (slotPair (allKps i) ui).1 (restrictKeys (adSubset0 S ch.cm.z) ssPks) pp ch.vk
              return ckOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ch.cm.ct0)
        else
          (do let ckOpt ← dbeSS.decaps (adSubset1 S ch.cm.z) ch.cm.ch1 (slotIdx i ui)
                (slotPair (allKps i) ui).1 (restrictKeys (adSubset1 S ch.cm.z) ssPks) pp ch.vk
              return ckOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ch.cm.ct1)) =
        (do let ckOpt ← dbeSS.decaps sSub chSub (slotIdx i ui) (slotPair (allKps i) ui).1
              (restrictKeys sSub ssPks) pp ch.vk
            return ckOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub) := by
      by_cases hzu : ch.cm.z i = ui
      · simp [hzu, sSub, chSub, ctSub, use0]
      · simp [hzu, sSub, chSub, ctSub, use0]
    rw [hsub_match]
    by_cases hut : ui = adTargetBit branch z i
    · simp only [hut, ↓reduceIte]
      have hadm :
          allow ⟨sSub, chSub, slotIdx i (adTargetBit branch z i), ssPks, ch.vk⟩ = true ∧
          slotIdx i (adTargetBit branch z i) ∈ sSub ∧
          slotIdx i (adTargetBit branch z i) ∈ adTargSet branch z ∧
          (∀ k ∈ sSub, k ∉ adTargSet branch z →
            ∃ upk, ssPks k = some upk ∧ dbeSS.IsAlwaysValid k upk pp) := by
        refine ⟨hallow _ hvk, hut ▸ hmem_sSub, (mem_adTargSet_slotIdx branch z i _).mpr rfl, ?_⟩
        intro k hk _
        obtain ⟨j, hj, c, rfl⟩ := hsSub_elem k hk
        exact ⟨(slotPair (allKps j) c).2, hssPks_slot j hj c, hall_valid j c⟩
      have hmerge :
          mergeSSKeys (adTargSet branch z) sSub
            (fun k ↦ (embedTargKeys branch z allKps k).map Prod.snd) ssPks =
          restrictKeys sSub ssPks := by
        funext k
        by_cases hk : k ∈ sSub
        · by_cases hkt : k ∈ adTargSet branch z
          · rw [mergeSSKeys_of_mem_left _ _ hk hkt, restrictKeys_of_mem _ hk]
            obtain ⟨j, hj, c, rfl⟩ := hsSub_elem k hk
            have hc : c = adTargetBit branch z j := (mem_adTargSet_slotIdx branch z j c).mp hkt
            rw [embedTargKeys_slotIdx, ite_eq_left hc, Option.map_some, hssPks_slot j hj c]
          · rw [mergeSSKeys_of_mem_right _ _ hk hkt, restrictKeys_of_mem _ hk]
        · rw [mergeSSKeys_of_not_mem _ _ hk, restrictKeys_of_not_mem _ hk]
      have hssDec :
          ssDecOracle dbeSS (adTargSet branch z) pp (embedTargKeys branch z allKps) allow
            ⟨sSub, chSub, slotIdx i (adTargetBit branch z i), ssPks, ch.vk⟩ =
          dbeSS.decaps sSub chSub (slotIdx i (adTargetBit branch z i))
            (slotPair (allKps i) (adTargetBit branch z i)).1
            (restrictKeys sSub ssPks) pp ch.vk := by
        rw [ssDecOracle_of_adm _ _ _ _ _ _ hadm]
        simp [embedTargKeys_slotIdx, hmerge]
      rw [hssDec]
    · have hut' : (!adTargetBit branch z i) = ui := by
        cases h1 : ui <;> cases h2 : adTargetBit branch z i <;> simp_all
      simp only [hut, ↓reduceIte]
      rw [hut']
  · have hvf : ots.verify ch.vk ch.cm ch.sig = false := Bool.eq_false_iff.mpr hver
    simp [hvf]

omit [Fintype K_SS] [Nonempty K_SS] [Fintype CK] [Nonempty CK] in
private theorem runState_adSimPhase2_eq_eager [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct) (branch : Bool) (z : Fin L → Bool) (vkStar : VK)
    (pp : PP) (hpp : pp ∈ (ProbComp.eval dbeSS.setup).support)
    (allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
    (hall : allKps ∈ (ProbComp.eval (sampleAllADSlots dbeSS pp)).support)
    (chSSChal : CH_SS) (chStar : ADCH L CH_SS CT_SKE Sig VK)
    (prog : ProbOracleComp (ADQuery2Spec L (ADCH L CH_SS CT_SKE Sig VK) CK AU) Bool)
    (ks : ADKeySets L) :
    (ProbComp.eval ((prog.runState (fun q st ↦
        ((adSimPhase2Handler dbeSS ske ots branch z vkStar pp chStar q).run st).run
          (ssDecOracle dbeSS (adTargSet branch z) pp (embedTargKeys branch z allKps)
            (ssAllowNeAux chSSChal vkStar)))).run (mkSimADState allKps branch z ks))).map Prod.fst =
      (ProbComp.eval ((prog.runState
        (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps)).run ks)).map Prod.fst := by
  induction prog using OracleComp.induction generalizing ks with
  | pure g => simp [ProbOracleComp.runState]
  | query_bind q cont ih =>
    rcases q with n | q
    · rw [runState_step_inl', runState_step_inl']
      simp only [ProbComp.eval_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun x ↦ ih x ks)
    · rw [runState_step_inr', runState_step_inr']
      rw [adSimPhase2Eager_run]
      have hH : StateT.run (fun st ↦
          ((adSimPhase2Handler dbeSS ske ots branch z vkStar pp chStar q).run st).run
            (ssDecOracle dbeSS (adTargSet branch z) pp (embedTargKeys branch z allKps)
              (ssAllowNeAux chSSChal vkStar))) (mkSimADState allKps branch z ks) =
          ((adSimPhase2Handler dbeSS ske ots branch z vkStar pp chStar q).run
            (mkSimADState allKps branch z ks)).run
            (ssDecOracle dbeSS (adTargSet branch z) pp (embedTargKeys branch z allKps)
              (ssAllowNeAux chSSChal vkStar)) := rfl
      rw [hH, adSimPhase2Handler_run]
      simp only [mkSimADState_kq, mkSimADState_cq, mkSimADState_dq, mkSimADState_pks,
        mkSimADState_uBits, mkSimADState_extSks]
      by_cases hadm : q.users ⊆ ks.kq \ ks.cq ∧ q.idx ∈ q.users ∧ q.header ≠ chStar
      · have hkq : q.idx ∈ ks.kq := (Finset.mem_sdiff.mp (hadm.1 hadm.2.1)).1
        have hst_upd (ui : Bool) :
            ({ kq := ks.kq, cq := ks.cq, dq := insert q.idx ks.dq,
               extSks := fun j ↦ if j ∈ ks.kq then
                 some (slotPair (allKps j) (!(adTargetBit branch z j))).1 else none,
               pks := pksOfAll allKps ks.kq,
               uBits := updateFin ks.uVis q.idx (some ui) } : ADSimState L USK_SS UPK_SS) =
            mkSimADState allKps branch z
              { ks with dq := insert q.idx ks.dq, uVis := updateFin ks.uVis q.idx (some ui) } := by
          ext <;> simp
        simp only [hadm.1, hadm.2.1, hadm.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hu_step : ∀ (ui : Bool),
            let ks' : ADKeySets L :=
              { ks with dq := insert q.idx ks.dq, uVis := updateFin ks.uVis q.idx (some ui) }
            (ProbComp.eval ((if q.header.vk = vkStar ∨
                  !ots.verify q.header.vk q.header.cm q.header.sig then
                pure (none, mkSimADState allKps branch z ks')
              else
                let use0 := decide (q.header.cm.z q.idx = ui)
                let sSub := if use0 then adSubset0 q.users q.header.cm.z
                  else adSubset1 q.users q.header.cm.z
                let chSub := if use0 then q.header.cm.ch0 else q.header.cm.ch1
                let ctSub := if use0 then q.header.cm.ct0 else q.header.cm.ct1
                let ssPks := expandADKeys (restrictKeys q.users (pksOfAll allKps ks.kq))
                if ui = adTargetBit branch z q.idx then do
                  let ckSSOpt ← ProbOracleComp.query
                    (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
                    ⟨sSub, chSub, slotIdx q.idx ui, ssPks, q.header.vk⟩
                  return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                    mkSimADState allKps branch z ks')
                else do
                  let ckSSOpt ← ProbOracleComp.sample
                    (dbeSS.decaps sSub chSub (slotIdx q.idx ui)
                      (slotPair (allKps q.idx) (!(adTargetBit branch z q.idx))).1
                      (restrictKeys sSub ssPks) pp q.header.vk)
                  return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                    mkSimADState allKps branch z ks')).run
              (ssDecOracle dbeSS (adTargSet branch z) pp (embedTargKeys branch z allKps)
                (ssAllowNeAux chSSChal vkStar)))).bind (fun p ↦
                  (ProbComp.eval ((ProbOracleComp.runState (cont p.1) (fun q' st' ↦
                    ((adSimPhase2Handler dbeSS ske ots branch z vkStar pp chStar q').run st').run
                      (ssDecOracle dbeSS (adTargSet branch z) pp (embedTargKeys branch z allKps)
                        (ssAllowNeAux chSSChal vkStar)))).run p.2)).map Prod.fst) =
            (ProbComp.eval (if q.header.vk = vkStar then pure (none, ks')
              else do
                let res ← dbeADDecaps dbeSS ske ots q.users q.header q.idx
                  ⟨(slotPair (allKps q.idx) ui).1, ui⟩
                  (restrictKeys q.users (pksOfAll allKps ks.kq)) pp q.aux
                return (res, ks'))).bind fun p ↦
              (ProbComp.eval ((ProbOracleComp.runState (cont p.1)
                (adSimPhase2Eager dbeSS ske ots vkStar pp chStar allKps)).run p.2)).map
                  Prod.fst := by
          intro ui ks'
          by_cases hvk : q.header.vk = vkStar
          · simp only [hvk, true_or, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
              PMF.pure_bind]
            exact ih none ks'
          · have hdec := ssDecOracle_adSim_eq_dbeADDecaps dbeSS ske ots hSS branch z vkStar pp hpp
              allKps hall (ssAllowNeAux chSSChal vkStar) (fun q' hne ↦ ssAllowNeAux_of_ne _ _ _ hne)
              ks q.users hadm.1 q.header q.idx hadm.2.1 ui q.aux hvk
            have hL :
                ProbComp.eval ((if q.header.vk = vkStar ∨
                    !ots.verify q.header.vk q.header.cm q.header.sig then
                  pure (none, mkSimADState allKps branch z ks')
                else
                  let use0 := decide (q.header.cm.z q.idx = ui)
                  let sSub := if use0 then adSubset0 q.users q.header.cm.z
                    else adSubset1 q.users q.header.cm.z
                  let chSub := if use0 then q.header.cm.ch0 else q.header.cm.ch1
                  let ctSub := if use0 then q.header.cm.ct0 else q.header.cm.ct1
                  let ssPks := expandADKeys (restrictKeys q.users (pksOfAll allKps ks.kq))
                  if ui = adTargetBit branch z q.idx then do
                    let ckSSOpt ← ProbOracleComp.query
                      (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
                      ⟨sSub, chSub, slotIdx q.idx ui, ssPks, q.header.vk⟩
                    return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                      mkSimADState allKps branch z ks')
                  else do
                    let ckSSOpt ← ProbOracleComp.sample
                      (dbeSS.decaps sSub chSub (slotIdx q.idx ui)
                        (slotPair (allKps q.idx) (!(adTargetBit branch z q.idx))).1
                        (restrictKeys sSub ssPks) pp q.header.vk)
                    return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                      mkSimADState allKps branch z ks')).run
                  (ssDecOracle dbeSS (adTargSet branch z) pp (embedTargKeys branch z allKps)
                    (ssAllowNeAux chSSChal vkStar))) =
                (ProbComp.eval (dbeADDecaps dbeSS ske ots q.users q.header q.idx
                  ⟨(slotPair (allKps q.idx) ui).1, ui⟩
                  (restrictKeys q.users (pksOfAll allKps ks.kq)) pp q.aux)).map fun res ↦
                    (res, mkSimADState allKps branch z ks') := by
              rw [← hdec]
              by_cases hv : ots.verify q.header.vk q.header.cm q.header.sig = true
              · simp only [hvk, hv, Bool.not_true, Bool.false_eq_true, or_self, ↓reduceIte]
                by_cases hut : ui = adTargetBit branch z q.idx
                · simp [hut, ProbOracleComp.run_query, Function.comp_def, PMF.map]
                · simp [hut, ProbOracleComp.run_sample, Function.comp_def, PMF.map]
              · have hvf : ots.verify q.header.vk q.header.cm q.header.sig = false :=
                  Bool.eq_false_iff.mpr hv
                simp [hvk, hvf]
            rw [hL]
            simp only [hvk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
              PMF.bind_bind, PMF.pure_bind]
            refine congrArg (PMF.bind _) (funext fun res ↦ ?_)
            exact ih res ks'
        cases hvu : ks.uVis q.idx with
        | some u0 =>
          simp only [hkq, ↓reduceIte, pure_bind, ProbComp.eval_bind, PMF.map_bind, hst_upd u0]
          exact hu_step u0
        | none =>
          simp only [hkq, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun ui ↦ ?_)
          simp only [hst_upd ui]
          exact hu_step ui
      · simp only [hadm, ↓reduceIte, ProbOracleComp.run_pure, pure_bind]
        exact ih none ks

/-- Lemma B: Given `hSS : dbeSS.Correct`, pre-sampling all `2 * L` semi-static keys upfront in
`ssCcaWorld dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots branch A) b` yields the fixed-key
simulator `adSimEagerExp` with mode `adSimTargetMode branch b`. -/
theorem eval_ssCcaWorld_adSSSimExp_eq_eager [DecidableEq CH_SS] [DecidableEq CT_SKE]
    [DecidableEq Sig] [DecidableEq VK]
    (dbeSS : DBEScheme (2 * L) PP USK_SS UPK_SS CH_SS K_SS VK)
    (ske : SKEScheme K_SS CK CT_SKE)
    (ots : OTSScheme VK SK_OTS (ADCM L CH_SS CT_SKE) Sig)
    (hSS : dbeSS.Correct) (branch b : Bool)
    (A : ADCCAAdversary L PP (ADUSK USK_SS) (ADUPK UPK_SS)
      (ADCH L CH_SS CT_SKE Sig VK) CK AU σ) :
    ProbComp.eval (ssCcaWorld dbeSS ssAllowNeAux (adSSSimExp dbeSS ske ots branch A) b) =
      (ProbComp.eval ots.keyGen).bind fun ⟨vkStar, skStar⟩ ↦
        (ProbComp.eval dbeSS.setup).bind fun pp ↦
          (ProbComp.eval (sampleAllADSlots dbeSS pp)).bind fun allKps ↦
            (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
              ProbComp.eval (adSimEagerExp dbeSS ske ots branch (adSimTargetMode branch b)
                vkStar skStar pp allKps z A) := by
  let extGen (z : Fin L → Bool) (pp : PP) (i : Fin L) : ProbComp (USK_SS × UPK_SS) :=
    dbeSS.genKey (slotIdx i (!(adTargetBit branch z i))) pp
  let combineKps (z : Fin L → Bool) (chalKeys : Fin (2 * L) → Option (USK_SS × UPK_SS))
      (extKps : Fin L → USK_SS × UPK_SS) (fallback : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS))
      (j : Fin L) : (USK_SS × UPK_SS) × (USK_SS × UPK_SS) :=
    let tb := adTargetBit branch z j
    let kpTarg := (chalKeys (slotIdx j tb)).getD (slotPair (fallback j) tb)
    if tb then (extKps j, kpTarg) else (kpTarg, extKps j)
  -- Phase-1 lazy-vs-eager induction on `A.phase1 pp` for fixed `(vkStar, skStar, pp, z, chalKeys)`.
  have hmain (vkStar : VK) (skStar : SK_OTS) (pp : PP)
      (hpp : pp ∈ (ProbComp.eval dbeSS.setup).support) (z : Fin L → Bool)
      (chalKeys : Fin (2 * L) → Option (USK_SS × UPK_SS))
      (hchal : chalKeys ∈ (ProbComp.eval (sampleSSKeys dbeSS (adTargSet branch z) pp)).support) :
      let chalPks : Fin (2 * L) → Option UPK_SS := fun k ↦ (chalKeys k).map Prod.snd
      let O1 := fun q st ↦
        ((adSimPhase1Handler dbeSS ske ots branch z vkStar pp chalPks q).run st).run
          (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys (fun _ ↦ true))
      let contSim (out : (Finset (Fin L) × σ) × ADSimState L USK_SS UPK_SS) : PMF Bool :=
        let sStar := out.1.1
        let stA := out.1.2
        let simSt := out.2
        let zm := maskBits sStar z
        let sChal := if branch then adSubset1 sStar zm else adSubset0 sStar zm
        if sChal ⊆ adTargSet branch z then
          (ProbComp.eval (dbeSS.encaps sChal (restrictKeys sChal chalPks) pp vkStar)).bind
            fun ⟨chSSChal, ckRealSS⟩ ↦
              (PMF.uniformOfFintype K_SS).bind fun ckRandSS ↦
                let ckChalSS := if b then ckRandSS else ckRealSS
                ProbComp.eval (((adSSSimExp dbeSS ske ots branch A).phase2
                  ⟨z, vkStar, skStar, pp, sStar, stA, simSt⟩ (chSSChal, ckChalSS)).run
                  (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys
                    (ssAllowNeAux chSSChal vkStar)))
        else PMF.pure false
      ∀ (prog : ProbOracleComp
          (ADQuery1Resp L (ADUSK USK_SS) (ADUPK UPK_SS) (ADCH L CH_SS CT_SKE Sig VK) CK AU)
          (Finset (Fin L) × σ))
        (ks : ADKeySets L)
        (baseExt : Fin L → USK_SS × UPK_SS)
        (hbase : ∀ j, baseExt j ∈ (ProbComp.eval (extGen z pp j)).support),
        let mkAll (ext : Fin L → USK_SS × UPK_SS) :
            Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS) :=
          fun j ↦
            let tb := adTargetBit branch z j
            let kpTarg := (chalKeys (slotIdx j tb)).getD (ext j)
            if tb then (ext j, kpTarg) else (kpTarg, ext j)
        (ProbComp.eval ((prog.runState O1).run
          (mkSimADState (mkAll baseExt) branch z ks))).bind contSim =
        (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (extGen z pp))).bind fun rem ↦
          let fullExt : Fin L → USK_SS × UPK_SS := fun j ↦ (rem j).getD (baseExt j)
          let allKps := mkAll fullExt
          (ProbComp.eval ((prog.runState
            (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z)).run ks)).bind fun out ↦
              ProbComp.eval (adEagerChalPhase2 dbeSS ske ots (adSimTargetMode branch b)
                vkStar skStar pp allKps (fun _ ↦ false) z true A out) := by
    intro chalPks O1 contSim prog
    have hchal_slot : ∀ j : Fin L,
        ∃ kp ∈ (ProbComp.eval (dbeSS.genKey (slotIdx j (adTargetBit branch z j)) pp)).support,
          chalKeys (slotIdx j (adTargetBit branch z j)) = some kp := by
      intro j
      exact sampleFinset_support_some (adTargSet branch z) (fun k ↦ dbeSS.genKey k pp) chalKeys
        hchal (slotIdx j (adTargetBit branch z j)) ((mem_adTargSet_slotIdx branch z j _).mpr rfl)
    have hchal_none : ∀ j : Fin L,
        chalKeys (slotIdx j (!(adTargetBit branch z j))) = none := by
      intro j
      refine sampleFinset_support_none (adTargSet branch z) (fun k ↦ dbeSS.genKey k pp) chalKeys
        hchal (slotIdx j (!(adTargetBit branch z j))) ?_
      rw [mem_adTargSet_slotIdx]
      cases adTargetBit branch z j <;> decide
    have hmkAll_embed : ∀ (ext : Fin L → USK_SS × UPK_SS),
        embedTargKeys branch z (fun j ↦
          let tb := adTargetBit branch z j
          let kpTarg := (chalKeys (slotIdx j tb)).getD (ext j)
          if tb then (ext j, kpTarg) else (kpTarg, ext j)) = chalKeys := by
      intro ext
      funext k
      have hkl := k.isLt
      have hk : k = slotIdx ⟨k.val / 2, by omega⟩ (decide (k.val % 2 = 0)) := by
        ext; rw [slotIdx_val]; by_cases h : k.val % 2 = 0 <;> simp [h] <;> omega
      rw [hk, embedTargKeys_slotIdx]
      set j : Fin L := ⟨k.val / 2, by omega⟩
      set c : Bool := decide (k.val % 2 = 0)
      by_cases hc : c = adTargetBit branch z j
      · rw [hc, ite_eq_left rfl]
        obtain ⟨kp, -, hkp⟩ := hchal_slot j
        dsimp only
        rw [hkp]
        cases htb : adTargetBit branch z j
        · rw [htb] at hkp; simp
        · rw [htb] at hkp; simp
      · have hc' : c = !(adTargetBit branch z j) := by
          revert hc; generalize adTargetBit branch z j = tb
          cases c <;> cases tb <;> decide
        rw [ite_eq_right hc, hc', hchal_none j]
    have hmkAll_supp : ∀ (ext : Fin L → USK_SS × UPK_SS),
        (∀ j, ext j ∈ (ProbComp.eval (extGen z pp j)).support) →
        (fun j ↦
          let tb := adTargetBit branch z j
          let kpTarg := (chalKeys (slotIdx j tb)).getD (ext j)
          if tb then (ext j, kpTarg) else (kpTarg, ext j)) ∈
        (ProbComp.eval (sampleAllADSlots dbeSS pp)).support := by
      intro ext hext
      have hgen_mem : ∀ {n : ℕ} {α : Type} (d : Fin n → ProbComp α) (f : Fin n → α),
          (∀ j, f j ∈ (ProbComp.eval (d j)).support) →
          f ∈ (ProbComp.eval (sampleFin n d)).support := by
        intro n α d f hf
        induction n with
        | zero =>
          simp only [eval_sampleFin_zero, PMF.mem_support_pure_iff]
          funext j; exact j.elim0
        | succ m ih' =>
          simp only [eval_sampleFin_succ, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
          refine ⟨f 0, hf 0, fun j ↦ f j.succ,
            ih' (fun j ↦ d j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ), ?_⟩
          funext j; cases j using Fin.cases <;> rfl
      refine hgen_mem _ _ fun j ↦ ?_
      obtain ⟨kpT, hkpT, hck⟩ := hchal_slot j
      have hke := hext j
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      cases htb : adTargetBit branch z j
      · simp only [extGen, htb, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hkpT hck hke ⊢
        exact ⟨kpT, hkpT, ext j, hke, by simp [hck]⟩
      · simp only [extGen, htb, ↓reduceIte, Bool.not_true] at hkpT hck hke ⊢
        exact ⟨ext j, hke, kpT, hkpT, by simp [hck]⟩
    induction prog using OracleComp.induction with
    | pure res =>
      intro ks baseExt hbase
      set mkAll := fun (ext : Fin L → USK_SS × UPK_SS) (j : Fin L) ↦
        let tb := adTargetBit branch z j
        let kpTarg := (chalKeys (slotIdx j tb)).getD (ext j)
        if tb then (ext j, kpTarg) else (kpTarg, ext j)
      have hconst (rem : Fin L → Option (USK_SS × UPK_SS))
          (hrem : rem ∈
            (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (extGen z pp))).support) :
          let fullExt : Fin L → USK_SS × UPK_SS := fun j ↦ (rem j).getD (baseExt j)
          ProbComp.eval (adEagerChalPhase2 dbeSS ske ots (adSimTargetMode branch b)
            vkStar skStar pp (mkAll fullExt) (fun _ ↦ false) z true A (res, ks)) =
            contSim (res, mkSimADState (mkAll baseExt) branch z ks) := by
        intro fullExt
        have hrem_none : ∀ j ∈ ks.kq, rem j = none := fun j hj ↦
          sampleFinset_support_none (Finset.univ \ ks.kq) (extGen z pp) rem hrem j (by simp [hj])
        have hfull_supp : ∀ j, fullExt j ∈ (ProbComp.eval (extGen z pp j)).support := by
          intro j
          by_cases hj : j ∈ ks.kq
          · simp [fullExt, hrem_none j hj, hbase j]
          · obtain ⟨x, hx, hrx⟩ := sampleFinset_support_some (Finset.univ \ ks.kq) (extGen z pp)
              rem hrem j (by simp [hj])
            simp [fullExt, hrx, hx]
        have hall_supp := hmkAll_supp fullExt hfull_supp
        have hst_eq : mkSimADState (mkAll fullExt) branch z ks =
            mkSimADState (mkAll baseExt) branch z ks := by
          ext j
          · rfl
          · rfl
          · rfl
          · simp only [mkSimADState_extSks]; split_ifs with hj
            · simp [mkAll, fullExt, hrem_none j hj]
            · rfl
          · simp only [mkSimADState_pks]
            by_cases hj : j ∈ ks.kq
            · simp [hj, mkAll, fullExt, hrem_none j hj]
            · simp [hj]
          · rfl
        have hpks_eq : pksOfAll (mkAll fullExt) ks.kq = pksOfAll (mkAll baseExt) ks.kq := by
          funext j; by_cases hj : j ∈ ks.kq
          · simp [hj, mkAll, fullExt, hrem_none j hj]
          · simp [hj]
        have hsChal_sub : (if branch then adSubset1 res.1 (maskBits res.1 z)
            else adSubset0 res.1 (maskBits res.1 z)) ⊆ adTargSet branch z := by
          intro k hk
          cases branch
          · simp only [Bool.false_eq_true, ↓reduceIte, mem_adSubset0_iff] at hk
            obtain ⟨j, hj, rfl⟩ := hk
            rw [mem_adTargSet_slotIdx]; simp [hj]
          · simp only [↓reduceIte, mem_adSubset1_iff] at hk
            obtain ⟨j, hj, rfl⟩ := hk
            rw [mem_adTargSet_slotIdx]; simp [hj]
        rw [eval_adEagerChalPhase2]
        simp only [contSim, hsChal_sub, ↓reduceIte, adSSSimExp_phase2, mkSimADState_kq,
          mkSimADState_cq, mkSimADState_pks]
        by_cases hs : res.1 ⊆ ks.kq \ ks.cq
        · simp only [hs, ↓reduceIte, hpks_eq]
          -- Keys on `sChal` match between `chalPks` and `expandADKeys (restrictKeys res.1 ...)`.
          have hchal_keys_eq :
              let sChal := if branch then adSubset1 res.1 (maskBits res.1 z)
                else adSubset0 res.1 (maskBits res.1 z)
              restrictKeys sChal chalPks =
                restrictKeys sChal (expandADKeys (restrictKeys res.1
                  (pksOfAll (mkAll baseExt) ks.kq))) := by
            intro sChal
            funext k
            by_cases hk : k ∈ sChal
            · rw [restrictKeys_of_mem _ hk, restrictKeys_of_mem _ hk]
              cases branch
              · simp only [sChal, Bool.false_eq_true, ↓reduceIte, mem_adSubset0_iff] at hk
                obtain ⟨j, hj, rfl⟩ := hk
                have hjkq : j ∈ ks.kq := (Finset.mem_sdiff.mp (hs hj)).1
                obtain ⟨kp, -, hck⟩ := hchal_slot j
                simp only [adTargetBit_false] at hck
                simp only [chalPks, expandADKeys_slotIdx, restrictKeys_of_mem _ hj,
                  pksOfAll_of_mem _ hjkq, Option.map_some, mkAll, adTargetBit_false,
                  maskBits_of_mem _ hj, hck, Option.getD_some]
                cases z j <;> simp
              · simp only [sChal, ↓reduceIte, mem_adSubset1_iff] at hk
                obtain ⟨j, hj, rfl⟩ := hk
                have hjkq : j ∈ ks.kq := (Finset.mem_sdiff.mp (hs hj)).1
                obtain ⟨kp, -, hck⟩ := hchal_slot j
                simp only [adTargetBit_true] at hck
                simp only [chalPks, expandADKeys_slotIdx, restrictKeys_of_mem _ hj,
                  pksOfAll_of_mem _ hjkq, Option.map_some, mkAll, adTargetBit_true,
                  maskBits_of_mem _ hj, hck, Option.getD_some]
                cases z j <;> simp
            · rw [restrictKeys_of_not_mem _ hk, restrictKeys_of_not_mem _ hk]
          have hp2_eq (chSSChal : CH_SS) (chStar : ADCH L CH_SS CT_SKE Sig VK) (ckChal : CK)
              (μ : Bool) :
              (ProbComp.eval (((A.phase2 res.2 (chStar, ckChal)).runState
                (adSimPhase2Eager dbeSS ske ots vkStar pp chStar (mkAll fullExt))).run ks)).bind
                (fun p ↦ PMF.pure (p.1 == μ)) =
              (ProbComp.eval (((A.phase2 res.2 (chStar, ckChal)).runState (fun q st ↦
                ((adSimPhase2Handler dbeSS ske ots branch z vkStar pp chStar q).run st).run
                  (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys
                    (ssAllowNeAux chSSChal vkStar)))).run
                (mkSimADState (mkAll baseExt) branch z ks))).bind
                (fun p ↦ PMF.pure (p.1 == μ)) := by
            have hp2 := runState_adSimPhase2_eq_eager dbeSS ske ots hSS branch z vkStar pp hpp
              (mkAll fullExt) hall_supp chSSChal chStar (A.phase2 res.2 (chStar, ckChal)) ks
            rw [hmkAll_embed fullExt, hst_eq] at hp2
            have hL :
                (ProbComp.eval (((A.phase2 res.2 (chStar, ckChal)).runState
                  (adSimPhase2Eager dbeSS ske ots vkStar pp chStar (mkAll fullExt))).run ks)).bind
                  (fun p ↦ PMF.pure (p.1 == μ)) =
                ((ProbComp.eval (((A.phase2 res.2 (chStar, ckChal)).runState
                  (adSimPhase2Eager dbeSS ske ots vkStar pp chStar (mkAll fullExt))).run ks)).map
                  Prod.fst).map (· == μ) := by
              simp [Function.comp_def, PMF.map]
            have hR :
                (ProbComp.eval (((A.phase2 res.2 (chStar, ckChal)).runState (fun q st ↦
                  ((adSimPhase2Handler dbeSS ske ots branch z vkStar pp chStar q).run st).run
                    (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys
                      (ssAllowNeAux chSSChal vkStar)))).run
                  (mkSimADState (mkAll baseExt) branch z ks))).bind
                  (fun p ↦ PMF.pure (p.1 == μ)) =
                ((ProbComp.eval (((A.phase2 res.2 (chStar, ckChal)).runState (fun q st ↦
                  ((adSimPhase2Handler dbeSS ske ots branch z vkStar pp chStar q).run st).run
                    (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys
                      (ssAllowNeAux chSSChal vkStar)))).run
                  (mkSimADState (mkAll baseExt) branch z ks))).map Prod.fst).map (· == μ) := by
              simp [Function.comp_def, PMF.map]
            rw [hL, hR, hp2]
          cases branch
          · -- `branch = false`: `sChal = s0`, mode is `g0` (`b = false`) or `g1` (`b = true`).
            simp only [Bool.false_eq_true, ↓reduceIte] at hchal_keys_eq ⊢
            rw [hchal_keys_eq, eval_adGameChallengeBodyWithZ]
            simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
              run_runADInSS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind]
            refine congrArg (PMF.bind _) (funext fun ⟨ch0, ckSS0⟩ ↦ ?_)
            conv_rhs => rw [PMF.bind_comm]
            refine congrArg (PMF.bind _) (funext fun ⟨ch1, ckSS1⟩ ↦ ?_)
            cases b
            · simp only [adSimTargetMode_false_false, Bool.false_eq_true, ↓reduceIte,
                PMF.bind_const]
              refine congrArg (PMF.bind _) (funext fun ckReal ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ct0 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ct1 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ckRand ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
              exact hp2_eq ch0 _ _ μ
            · simp only [adSimTargetMode_false_true, ↓reduceIte]
              refine congrArg (PMF.bind _) (funext fun rkSS0 ↦ ?_)
              rw [PMF.bind_const]
              refine congrArg (PMF.bind _) (funext fun ckReal ↦ ?_)
              rw [PMF.bind_const, PMF.bind_const]
              refine congrArg (PMF.bind _) (funext fun ct0 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ct1 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ckRand ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
              exact hp2_eq ch0 _ _ μ
          · -- `branch = true`: `sChal = s1`, mode is `g1` (`b = false`) or `g2` (`b = true`).
            simp only [↓reduceIte] at hchal_keys_eq ⊢
            rw [hchal_keys_eq, eval_adGameChallengeBodyWithZ]
            simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
              run_runADInSS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind]
            -- On RHS (`ssCcaWorld`), commute `ch0` past `ckRandSS`/`ch1`, then swap `rkSS0`.
            conv_rhs =>
              arg 2; ext x
              rw [PMF.bind_comm]
            conv_rhs => rw [PMF.bind_comm]
            refine congrArg (PMF.bind _) (funext fun ⟨ch0, _⟩ ↦ ?_)
            refine congrArg (PMF.bind _) (funext fun ⟨ch1, ckSS1⟩ ↦ ?_)
            conv_rhs => rw [PMF.bind_comm]
            refine congrArg (PMF.bind _) (funext fun rkSS0 ↦ ?_)
            cases b
            · simp only [adSimTargetMode_true_false, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
              refine congrArg (PMF.bind _) (funext fun ckReal ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ct0 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ct1 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ckRand ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
              exact hp2_eq ch1 _ _ μ
            · simp only [adSimTargetMode_true_true, ↓reduceIte]
              refine congrArg (PMF.bind _) (funext fun rkSS1 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ckReal ↦ ?_)
              rw [PMF.bind_const, PMF.bind_const]
              refine congrArg (PMF.bind _) (funext fun ct0 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ct1 ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun sigStar ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun ckRand ↦ ?_)
              refine congrArg (PMF.bind _) (funext fun μ ↦ ?_)
              exact hp2_eq ch1 _ _ μ
        · simp only [hs, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
            ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
            PMF.bind_const]
      simp only [ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
      symm
      trans ((ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (extGen z pp))).bind fun _ ↦
        contSim (res, mkSimADState (mkAll baseExt) branch z ks))
      · exact Probability.PMF.bind_congr_on_support _ _ _ hconst
      · exact PMF.bind_const _ _
    | query_bind q cont ih =>
      intro ks baseExt hbase
      dsimp only
      set mkAll := fun (ext : Fin L → USK_SS × UPK_SS) (j : Fin L) ↦
        let tb := adTargetBit branch z j
        let kpTarg := (chalKeys (slotIdx j tb)).getD (ext j)
        if tb then (ext j, kpTarg) else (kpTarg, ext j)
      rcases q with n | q
      · rw [runState_step_inl']
        conv_rhs => arg 2; ext rem; rw [runState_step_inl']
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        conv_rhs => rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun x ↦ ?_)
        exact ih x ks baseExt hbase
      · rw [runState_step_inr']
        conv_rhs => arg 2; ext rem; rw [runState_step_inr']
        cases q with
        | genKey i =>
          have hO1 : StateT.run (O1 (.genKey i)) (mkSimADState (mkAll baseExt) branch z ks) =
              ((adSimPhase1Handler dbeSS ske ots branch z vkStar pp chalPks (.genKey i)).run
                (mkSimADState (mkAll baseExt) branch z ks)).run
                (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys (fun _ ↦ true)) := rfl
          rw [hO1, adSimPhase1Handler_genKey]
          conv_rhs => arg 2; ext rem; rw [adSimPhase1Eager_genKey]
          by_cases hi : i ∉ ks.kq
          · have himem : i ∈ Finset.univ \ ks.kq := by simp [hi]
            have herase : (Finset.univ \ ks.kq).erase i = Finset.univ \ insert i ks.kq := by
              ext j; simp
            obtain ⟨kpT, hkpT, hck⟩ := hchal_slot i
            rw [eval_sampleFinset_erase (Finset.univ \ ks.kq) i himem (extGen z pp), herase]
            simp only [mkSimADState_kq, mkSimADState_cq, mkSimADState_dq, mkSimADState_extSks,
              mkSimADState_pks, mkSimADState_uBits, hi, not_false_eq_true, ↓reduceIte, chalPks,
              hck, Option.map_some, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
              PMF.pure_bind, PMF.bind_map]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun kpExt hkpExt ↦ ?_
            set ks' : ADKeySets L := { ks with kq := insert i ks.kq }
            have hbase' : ∀ j, updateFin baseExt i kpExt j ∈
                (ProbComp.eval (extGen z pp j)).support := by
              intro j; by_cases hj : j = i
              · subst j; simpa [extGen] using hkpExt
              · simpa [hj] using hbase j
            have hpk_val : (if adTargetBit branch z i then ADUPK.mk kpExt.2 kpT.2
                else ADUPK.mk kpT.2 kpExt.2) = adPkOf (mkAll (updateFin baseExt i kpExt) i) := by
              cases htb : adTargetBit branch z i <;>
                (rw [htb] at hck; ext <;> simp [mkAll, htb, hck])
            have hst' :
                ({ kq := insert i ks.kq, cq := ks.cq, dq := ks.dq,
                   extSks := updateFin (fun j ↦ if j ∈ ks.kq then
                     some (slotPair (mkAll baseExt j) (!(adTargetBit branch z j))).1 else none) i
                     (some kpExt.1),
                   pks := updateFin (pksOfAll (mkAll baseExt) ks.kq) i
                     (some (if adTargetBit branch z i then ⟨kpExt.2, kpT.2⟩ else ⟨kpT.2, kpExt.2⟩)),
                   uBits := ks.uVis } : ADSimState L USK_SS UPK_SS) =
                mkSimADState (mkAll (updateFin baseExt i kpExt)) branch z ks' := by
              ext j
              · simp [ks']
              · simp [ks']
              · simp [ks']
              · simp only [mkSimADState_extSks, ks', Finset.mem_insert]
                by_cases hj : j = i
                · subst j
                  cases htb : adTargetBit branch z i <;>
                    (rw [htb] at hck; simp [mkAll, htb, hck])
                · simp only [updateFin_of_ne _ hj, hj, false_or]
                  split_ifs with hjk <;> simp [mkAll, hj]
              · simp only [mkSimADState_pks, ks']
                by_cases hj : j = i
                · subst j; simp [hpk_val]
                · rw [updateFin_of_ne _ hj]
                  by_cases hjk : j ∈ ks.kq
                  · simp [hj, hjk, mkAll]
                  · simp [hj, hjk]
              · simp [ks']
            rw [hst', hpk_val]
            refine (ih _ ks' (updateFin baseExt i kpExt) hbase').trans ?_
            refine Probability.PMF.bind_congr_on_support _ _ _ fun rem hrem ↦ ?_
            dsimp only [Function.comp_def]
            have hri := sampleFinset_support_none (Finset.univ \ insert i ks.kq) (extGen z pp) rem
              hrem i (by simp)
            have hext_eq : (fun j ↦ (rem j).getD (updateFin baseExt i kpExt j)) =
                (fun j ↦ (updateFin rem i (some kpExt) j).getD (baseExt j)) := by
              funext j
              by_cases hj : j = i
              · subst j; simp [hri]
              · simp [hj]
            have hpk_eq2 : adPkOf (mkAll (updateFin baseExt i kpExt) i) =
                adPkOf (if adTargetBit branch z i then
                  ((updateFin rem i (some kpExt) i).getD (baseExt i),
                    (some kpT).getD ((updateFin rem i (some kpExt) i).getD (baseExt i)))
                else
                  ((some kpT).getD ((updateFin rem i (some kpExt) i).getD (baseExt i)),
                    (updateFin rem i (some kpExt) i).getD (baseExt i))) := by
              cases htb : adTargetBit branch z i <;>
                (rw [htb] at hck; simp [mkAll, htb, hck])
            rw [hext_eq]
            exact congrArg (fun pk : ADUPK UPK_SS ↦
              (ProbComp.eval ((ProbOracleComp.runState (cont (some pk))
                (adSimPhase1Eager dbeSS ske ots branch vkStar pp
                  (mkAll fun j ↦ (updateFin rem i (some kpExt) j).getD (baseExt j)) z)).run
                ks')).bind fun out ↦
                ProbComp.eval (adEagerChalPhase2 dbeSS ske ots (adSimTargetMode branch b)
                  vkStar skStar pp
                  (mkAll fun j ↦ (updateFin rem i (some kpExt) j).getD (baseExt j))
                  (fun _ ↦ false) z true A out)) hpk_eq2
          · simp only [mkSimADState_kq, hi, ↓reduceIte, ProbOracleComp.run_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks baseExt hbase
        | corrupt i =>
          have hO1 : StateT.run (O1 (.corrupt i)) (mkSimADState (mkAll baseExt) branch z ks) =
              ((adSimPhase1Handler dbeSS ske ots branch z vkStar pp chalPks (.corrupt i)).run
                (mkSimADState (mkAll baseExt) branch z ks)).run
                (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys (fun _ ↦ true)) := rfl
          rw [hO1, adSimPhase1Handler_corrupt]
          conv_rhs => arg 2; ext rem; rw [adSimPhase1Eager_corrupt]
          by_cases hc : i ∈ ks.kq ∧ i ∉ ks.cq ∧ i ∉ ks.dq
          · simp only [mkSimADState_kq, mkSimADState_cq, mkSimADState_dq, mkSimADState_extSks,
              mkSimADState_pks, mkSimADState_uBits, hc, not_false_eq_true, true_and, ↓reduceIte,
              ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            set ui := !(adTargetBit branch z i)
            set ks' : ADKeySets L :=
              { ks with cq := insert i ks.cq, uVis := updateFin ks.uVis i (some ui) }
            have hst' :
                ({ kq := ks.kq, cq := insert i ks.cq, dq := ks.dq,
                   extSks := fun j ↦ if j ∈ ks.kq then
                     some (slotPair (mkAll baseExt j) (!(adTargetBit branch z j))).1 else none,
                   pks := pksOfAll (mkAll baseExt) ks.kq,
                   uBits := updateFin ks.uVis i (some ui) } : ADSimState L USK_SS UPK_SS) =
                mkSimADState (mkAll baseExt) branch z ks' := by
              ext <;> simp [ks']
            rw [hst']
            refine (ih _ ks' baseExt hbase).trans ?_
            refine Probability.PMF.bind_congr_on_support _ _ _ fun rem hrem ↦ ?_
            have hri := sampleFinset_support_none (Finset.univ \ ks.kq) (extGen z pp) rem hrem i
              (by simp [hc.1])
            have hsk_eq : (slotPair (mkAll (fun j ↦ (rem j).getD (baseExt j)) i) ui).1 =
                (slotPair (mkAll baseExt i) ui).1 := by simp [mkAll, hri]
            rw [hsk_eq]
          · simp only [mkSimADState_kq, mkSimADState_cq, mkSimADState_dq, hc, ↓reduceIte,
              ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks baseExt hbase
        | decaps S ch i au =>
          have hO1 : StateT.run (O1 (.decaps S ch i au))
                (mkSimADState (mkAll baseExt) branch z ks) =
              ((adSimPhase1Handler dbeSS ske ots branch z vkStar pp chalPks (.decaps S ch i au)).run
                (mkSimADState (mkAll baseExt) branch z ks)).run
                (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys (fun _ ↦ true)) := rfl
          rw [hO1, adSimPhase1Handler_decaps]
          conv_rhs => arg 2; ext rem; rw [adSimPhase1Eager_decaps]
          by_cases hd : S ⊆ ks.kq \ ks.cq ∧ i ∈ S
          · have hikq : i ∈ ks.kq := (Finset.mem_sdiff.mp (hd.1 hd.2)).1
            have hst_upd (ui : Bool) :
                ({ kq := ks.kq, cq := ks.cq, dq := insert i ks.dq,
                   extSks := fun j ↦ if j ∈ ks.kq then
                     some (slotPair (mkAll baseExt j) (!(adTargetBit branch z j))).1 else none,
                   pks := pksOfAll (mkAll baseExt) ks.kq,
                   uBits := updateFin ks.uVis i (some ui) } : ADSimState L USK_SS UPK_SS) =
                mkSimADState (mkAll baseExt) branch z
                  { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some ui) } := by
              ext <;> simp
            have hu_step (ui : Bool) :
                let ks' : ADKeySets L :=
                  { ks with dq := insert i ks.dq, uVis := updateFin ks.uVis i (some ui) }
                (ProbComp.eval ((if ch.vk = vkStar ∨ !ots.verify ch.vk ch.cm ch.sig then
                    pure (none, mkSimADState (mkAll baseExt) branch z ks')
                  else
                    let use0 := decide (ch.cm.z i = ui)
                    let sSub := if use0 then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z
                    let chSub := if use0 then ch.cm.ch0 else ch.cm.ch1
                    let ctSub := if use0 then ch.cm.ct0 else ch.cm.ct1
                    let ssPks := expandADKeys (restrictKeys S (pksOfAll (mkAll baseExt) ks.kq))
                    if ui = adTargetBit branch z i then do
                      let ckSSOpt ← ProbOracleComp.query
                        (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
                        ⟨sSub, chSub, slotIdx i ui, ssPks, ch.vk⟩
                      return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                        mkSimADState (mkAll baseExt) branch z ks')
                    else do
                      let ckSSOpt ← ProbOracleComp.sample
                        (dbeSS.decaps sSub chSub (slotIdx i ui)
                          (slotPair (mkAll baseExt i) (!(adTargetBit branch z i))).1
                          (restrictKeys sSub ssPks) pp ch.vk)
                      return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                        mkSimADState (mkAll baseExt) branch z ks')).run
                  (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys (fun _ ↦ true)))).bind
                    (fun p ↦ (ProbComp.eval ((ProbOracleComp.runState (cont p.1) O1).run p.2)).bind
                      contSim) =
                (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (extGen z pp))).bind fun rem ↦
                  let fullExt : Fin L → USK_SS × UPK_SS := fun j ↦ (rem j).getD (baseExt j)
                  let allKps := mkAll fullExt
                  (ProbComp.eval (if ch.vk = vkStar then pure (none, ks')
                    else do
                      let res ← dbeADDecaps dbeSS ske ots S ch i ⟨(slotPair (allKps i) ui).1, ui⟩
                        (restrictKeys S (pksOfAll allKps ks.kq)) pp au
                      return (res, ks'))).bind fun p ↦
                    (ProbComp.eval ((ProbOracleComp.runState (cont p.1)
                      (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z)).run p.2)).bind
                        fun out ↦
                          ProbComp.eval (adEagerChalPhase2 dbeSS ske ots (adSimTargetMode branch b)
                            vkStar skStar pp allKps (fun _ ↦ false) z true A out) := by
              intro ks'
              by_cases hvk : ch.vk = vkStar
              · simp only [hvk, true_or, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
                  PMF.pure_bind]
                exact ih none ks' baseExt hbase
              · have hdec := ssDecOracle_adSim_eq_dbeADDecaps dbeSS ske ots hSS branch z vkStar pp
                  hpp (mkAll baseExt) (hmkAll_supp baseExt hbase) (fun _ ↦ true) (fun _ _ ↦ rfl)
                  ks S hd.1 ch i hd.2 ui au hvk
                rw [hmkAll_embed baseExt] at hdec
                have hL :
                    ProbComp.eval ((if ch.vk = vkStar ∨ !ots.verify ch.vk ch.cm ch.sig then
                        pure (none, mkSimADState (mkAll baseExt) branch z ks')
                      else
                        let use0 := decide (ch.cm.z i = ui)
                        let sSub := if use0 then adSubset0 S ch.cm.z else adSubset1 S ch.cm.z
                        let chSub := if use0 then ch.cm.ch0 else ch.cm.ch1
                        let ctSub := if use0 then ch.cm.ct0 else ch.cm.ct1
                        let ssPks := expandADKeys (restrictKeys S (pksOfAll (mkAll baseExt) ks.kq))
                        if ui = adTargetBit branch z i then do
                          let ckSSOpt ← ProbOracleComp.query
                            (spec := SSDecSpec (2 * L) UPK_SS CH_SS K_SS VK)
                            ⟨sSub, chSub, slotIdx i ui, ssPks, ch.vk⟩
                          return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                            mkSimADState (mkAll baseExt) branch z ks')
                        else do
                          let ckSSOpt ← ProbOracleComp.sample
                            (dbeSS.decaps sSub chSub (slotIdx i ui)
                              (slotPair (mkAll baseExt i) (!(adTargetBit branch z i))).1
                              (restrictKeys sSub ssPks) pp ch.vk)
                          return (ckSSOpt.bind fun ckSS ↦ ske.cipher.decrypt ckSS ctSub,
                            mkSimADState (mkAll baseExt) branch z ks')).run
                      (ssDecOracle dbeSS (adTargSet branch z) pp chalKeys (fun _ ↦ true))) =
                    (ProbComp.eval (dbeADDecaps dbeSS ske ots S ch i
                      ⟨(slotPair (mkAll baseExt i) ui).1, ui⟩
                      (restrictKeys S (pksOfAll (mkAll baseExt) ks.kq)) pp au)).map fun res ↦
                        (res, mkSimADState (mkAll baseExt) branch z ks') := by
                  rw [← hdec]
                  by_cases hv : ots.verify ch.vk ch.cm ch.sig = true
                  · simp only [hvk, hv, Bool.not_true, Bool.false_eq_true, or_self, ↓reduceIte]
                    by_cases hut : ui = adTargetBit branch z i
                    · simp [hut, ProbOracleComp.run_query, Function.comp_def, PMF.map]
                    · simp [hut, ProbOracleComp.run_sample, Function.comp_def, PMF.map]
                  · have hvf : ots.verify ch.vk ch.cm ch.sig = false := Bool.eq_false_iff.mpr hv
                    simp [hvk, hvf]
                rw [hL, PMF.bind_map]
                trans ((ProbComp.eval (dbeADDecaps dbeSS ske ots S ch i
                    ⟨(slotPair (mkAll baseExt i) ui).1, ui⟩
                    (restrictKeys S (pksOfAll (mkAll baseExt) ks.kq)) pp au)).bind fun res ↦
                  (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (extGen z pp))).bind
                    fun rem ↦
                      let fullExt : Fin L → USK_SS × UPK_SS := fun j ↦ (rem j).getD (baseExt j)
                      let allKps := mkAll fullExt
                      (ProbComp.eval ((ProbOracleComp.runState (cont res)
                        (adSimPhase1Eager dbeSS ske ots branch vkStar pp allKps z)).run ks')).bind
                          fun out ↦
                            ProbComp.eval (adEagerChalPhase2 dbeSS ske ots
                              (adSimTargetMode branch b) vkStar skStar pp allKps (fun _ ↦ false) z
                              true A out))
                · refine congrArg (PMF.bind _) (funext fun res ↦ ?_)
                  exact ih res ks' baseExt hbase
                rw [PMF.bind_comm]
                refine Probability.PMF.bind_congr_on_support _ _ _ fun rem hrem ↦ ?_
                have hri := sampleFinset_support_none (Finset.univ \ ks.kq) (extGen z pp) rem hrem i
                  (by simp [hikq])
                have hpks_eq :
                    pksOfAll (mkAll fun j ↦ (rem j).getD (baseExt j)) ks.kq =
                      pksOfAll (mkAll baseExt) ks.kq := by
                  funext j; by_cases hj : j ∈ ks.kq
                  · have hrj := sampleFinset_support_none (Finset.univ \ ks.kq) (extGen z pp) rem
                      hrem j (by simp [hj])
                    simp [hj, mkAll, hrj]
                  · simp [hj]
                have hsk_eq : (slotPair (mkAll (fun j ↦ (rem j).getD (baseExt j)) i) ui).1 =
                    (slotPair (mkAll baseExt i) ui).1 := by simp [mkAll, hri]
                simp only [hvk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
                  PMF.pure_bind, hpks_eq, hsk_eq]
            simp only [mkSimADState_kq, mkSimADState_cq, mkSimADState_dq, mkSimADState_pks,
              mkSimADState_uBits, mkSimADState_extSks, hd, hikq, ↓reduceIte, and_self]
            cases hvu : ks.uVis i with
            | some u0 =>
              simp only [pure_bind, ProbComp.eval_bind, PMF.bind_bind, hst_upd u0]
              exact hu_step u0
            | none =>
              simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, bind_assoc,
                ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind]
              rw [PMF.bind_comm (ProbComp.eval (sampleFinset (Finset.univ \ ks.kq) (extGen z pp)))]
              refine congrArg (PMF.bind _) (funext fun ui ↦ ?_)
              simp only [hst_upd ui]
              exact hu_step ui
          · simp only [mkSimADState_kq, mkSimADState_cq, hd, ↓reduceIte, ProbOracleComp.run_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
            exact ih none ks baseExt hbase
  -- Now assemble the outer binds of `ssCcaWorld` and apply `eval_sampleSSKeys_adTargSet_prod`.
  rw [eval_ssCcaWorld]
  simp only [adSSSimExp_init, adSSSimExp_phase1, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
    run_runADInSS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (ProbComp.eval ots.keyGen)]
  refine congrArg (PMF.bind _) (funext fun ⟨vkStar, skStar⟩ ↦ ?_)
  dsimp only
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (ProbComp.eval dbeSS.setup)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun pp hpp ↦ ?_
  rw [PMF.bind_comm (ProbComp.eval (sampleAllADSlots dbeSS pp))
    (PMF.uniformOfFintype (Fin L → Bool))]
  refine congrArg (PMF.bind _) (funext fun z ↦ ?_)
  have hbase_ex : ∃ baseExt : Fin L → USK_SS × UPK_SS,
      ∀ j, baseExt j ∈ (ProbComp.eval (extGen z pp j)).support := by
    obtain ⟨f, hf⟩ := (ProbComp.eval (sampleFin L (extGen z pp))).support_nonempty
    exact ⟨f, fun j ↦ sampleFin_support_apply (extGen z pp) f hf j⟩
  obtain ⟨baseExt, hbase⟩ := hbase_ex
  trans ((ProbComp.eval (sampleSSKeys dbeSS (adTargSet branch z) pp)).bind fun chalKeys ↦
    (ProbComp.eval (sampleFin L (extGen z pp))).bind fun extKps ↦
      let allKps : Fin L → (USK_SS × UPK_SS) × (USK_SS × UPK_SS) := fun j ↦
        let tb := adTargetBit branch z j
        let kpTarg := (chalKeys (slotIdx j tb)).getD (extKps j)
        if tb then (extKps j, kpTarg) else (kpTarg, extKps j)
      ProbComp.eval (adSimEagerExp dbeSS ske ots branch (adSimTargetMode branch b)
        vkStar skStar pp allKps z A))
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun chalKeys hchal ↦ ?_
    have hempty : ADSimState.empty L USK_SS UPK_SS =
        mkSimADState (fun j ↦
          let tb := adTargetBit branch z j
          let kpTarg := (chalKeys (slotIdx j tb)).getD (baseExt j)
          if tb then (baseExt j, kpTarg) else (kpTarg, baseExt j))
          branch z (ADKeySets.empty L) := by
      ext <;> simp
    rw [hempty]
    have hm := hmain vkStar skStar pp hpp z chalKeys hchal (A.phase1 pp) (ADKeySets.empty L)
      baseExt hbase
    dsimp only at hm ⊢
    rw [hm]
    have huniv : Finset.univ \ (ADKeySets.empty L).kq = Finset.univ := by simp
    rw [huniv, eval_sampleFinset_univ, PMF.bind_map]
    simp only [Function.comp_def, Option.getD_some, eval_adSimEagerExp]
  have hcomb := eval_sampleSSKeys_adTargSet_prod dbeSS branch z pp
  have hLHS' :
      ((ProbComp.eval (sampleSSKeys dbeSS (adTargSet branch z) pp)).bind fun chalKeys ↦
        (ProbComp.eval (sampleFin L (extGen z pp))).bind fun extKps ↦
          ProbComp.eval (adSimEagerExp dbeSS ske ots branch (adSimTargetMode branch b)
            vkStar skStar pp (fun j ↦
              let tb := adTargetBit branch z j
              let kpTarg := (chalKeys (slotIdx j tb)).getD (extKps j)
              if tb then (extKps j, kpTarg) else (kpTarg, extKps j)) z A)) =
      ((ProbComp.eval (sampleSSKeys dbeSS (adTargSet branch z) pp)).bind fun chalKeys ↦
        (ProbComp.eval (sampleFin L (extGen z pp))).map fun extKps ↦ (chalKeys, extKps)).bind
          fun p ↦ ProbComp.eval (adSimEagerExp dbeSS ske ots branch (adSimTargetMode branch b)
            vkStar skStar pp (fun j ↦
              let tb := adTargetBit branch z j
              let kpTarg := (p.1 (slotIdx j tb)).getD (p.2 j)
              if tb then (p.2 j, kpTarg) else (kpTarg, p.2 j)) z A) := by
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hLHS', hcomb, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun allKps ↦ ?_)
  dsimp only [Function.comp_def]
  have hall_eq : (fun j : Fin L ↦
      let tb := adTargetBit branch z j
      let kpTarg := (embedTargKeys branch z allKps (slotIdx j tb)).getD
        (slotPair (allKps j) (!tb))
      if tb then (slotPair (allKps j) (!tb), kpTarg) else (kpTarg, slotPair (allKps j) (!tb))) =
      allKps := by
    funext j
    dsimp only
    rw [embedTargKeys_slotIdx, ite_eq_left rfl, Option.getD_some]
    cases adTargetBit branch z j <;> simp
  rw [hall_eq]

end ADSimEager

end Papers.arxiv_2506_10338
