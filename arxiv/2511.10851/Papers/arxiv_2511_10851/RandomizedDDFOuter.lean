module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.RandomizedDDF

/-!
# Outer BFS Loop & Deterministic Bit-Cost Specification for `randomizedDDFProg` (Theorem 4.8)

This module proves the BFS node-fold, round-step, and full body semantic + dynamic bit-cost
specifications (`rddfBodyProg_deg_zero`, `rddfBodyProg_eval_and_cost`) for `randomizedDDFProg` of
Chris Umans and Siki Wang, `arXiv:2511.10851`, under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

section RandomizedDDFOuter

/-- `AlgExpr` implementation of one active-node fold step in a BFS round. -/
@[expose] def rddfNodeFoldStepExpr {V : Computability.ValTy → Type u}
    (B_small fourL0 k_block trialCoins T_trials nodeCoins z one eight : V .nat)
    (acc : V (.prod RddfWorkStateTy (.list .bool)))
    (nd : V SmallRNodeTy) :
    Computability.AlgExpr V (.prod RddfWorkStateTy (.list .bool)) :=
  .letBind (.fst acc) fun wst ↦
  .letBind (.snd acc) fun remRC ↦
  .letBind (.listTake nodeCoins remRC) fun nc ↦
  .letBind (.listDrop nodeCoins remRC) fun remRC' ↦
  .letBind (.fst nd) fun u ↦
  .letBind (.snd nd) fun S ↦
  .letBind (.listLength S) fun sLen ↦
  .letBind (.natDiv sLen fourL0) fun qS ↦
  .letBind (.natSub sLen qS) fun c'_S ↦
  .letBind (.boolLit false) fun fB ↦
  .letBind .polyOne fun oneP ↦
  .letBind .nil fun empN ↦
  .letBind (.pair oneP empN) fun defCand ↦
  .letBind (.pair fB defCand) fun fb0 ↦
  .letBind (.pair fb0 nc) fun tr0 ↦
  .letBind (.natIter T_trials tr0
      (rddfTrialStepExpr u S c'_S k_block trialCoins eight)) fun trFin ↦
  .letBind (.fst trFin) fun fbFin ↦
  .letBind (.fst fbFin) fun found ↦
  .letBind (.snd fbFin) fun best ↦
  .ite found
    (.letBind (.fst best) fun w' ↦
     .letBind (.snd best) fun S' ↦
     .letBind (.polyDivByMonic u w') fun q ↦
     .letBind (rddfPushExpr B_small z one w' S' wst) fun wst1 ↦
     .letBind (rddfPushExpr B_small z one q S wst1) fun wst2 ↦
     .pair wst2 remRC')
    (.pair wst remRC')

/-- `AlgExpr` implementation of one BFS round of `randomizedDDFProg`. -/
@[expose] def rddfRoundStepExpr {V : Computability.ValTy → Type u}
    (B_small fourL0 k_block trialCoins T_trials nodeCoins roundCoins z one eight : V .nat)
    (_t : V .nat)
    (st : V (.prod RddfWorkStateTy (.list .bool))) :
    Computability.AlgExpr V (.prod RddfWorkStateTy (.list .bool)) :=
  .letBind (.fst st) fun wst ↦
  .letBind (.snd st) fun remAllC ↦
  .letBind (.listTake roundCoins remAllC) fun rc ↦
  .letBind (.listDrop roundCoins remAllC) fun remAllC' ↦
  .letBind (.fst wst) fun act ↦
  .letBind (.snd wst) fun lvs ↦
  .letBind (.listLength act) fun actLen ↦
  .letBind (.natEq actLen z) fun isEmpty ↦
  .ite isEmpty
    (.pair wst remAllC')
    (.letBind .nil fun empAct ↦
     .letBind (.pair empAct lvs) fun wst0 ↦
     .letBind (.pair wst0 rc) fun fold0 ↦
     .letBind (.listFoldl act fold0
         (rddfNodeFoldStepExpr B_small fourL0 k_block trialCoins T_trials nodeCoins z one eight))
       fun foldFin ↦
     .letBind (.fst foldFin) fun wstFin ↦
     .pair wstFin remAllC')

/-- Deterministic body program of `randomizedDDFProg` consuming `(inp, coins)`. -/
@[expose] def rddfBodyProg :
    Computability.AlgProg.{u}
      (.prod (.prod .poly (.list .nat)) (.list .bool)) (.list .poly) where
  expr inpC :=
    .letBind (.fst inpC) fun inp ↦
    .letBind (.snd inpC) fun allCoins ↦
    .letBind (.fst inp) fun w ↦
    .letBind (.snd inp) fun R ↦
    .letBind (.polyDeg w) fun dw ↦
    .letBind (.natLit 0) fun z ↦
    .letBind (.natEq dw z) fun is0 ↦
    .ite is0 .nil
      (.letBind (rddfParamsProg.expr inp) fun params ↦
       .letBind (.fst params) fun p12 ↦
       .letBind (.fst p12) fun B_small ↦
       .letBind (.snd p12) fun fourL0 ↦
       .letBind (.snd params) fun pRest1 ↦
       .letBind (.fst pRest1) fun p34 ↦
       .letBind (.fst p34) fun k_block ↦
       .letBind (.snd p34) fun trialCoins ↦
       .letBind (.snd pRest1) fun pRest2 ↦
       .letBind (.fst pRest2) fun p56 ↦
       .letBind (.fst p56) fun T_trials ↦
       .letBind (.snd p56) fun nodeCoins ↦
       .letBind (.snd pRest2) fun p78 ↦
       .letBind (.fst p78) fun roundCoins ↦
       .letBind (.snd p78) fun D_max ↦
       .letBind (.natLit 1) fun one ↦
       .letBind (.natLit 8) fun eight ↦
       .letBind .nil fun empAct ↦
       .letBind .nil fun empLvs ↦
       .letBind (.pair empAct empLvs) fun wstEmpty ↦
       .letBind (rddfPushExpr B_small z one w R wstEmpty) fun wstInit ↦
       .letBind (.pair wstInit allCoins) fun stInit ↦
       .letBind (.natIter D_max stInit
           (rddfRoundStepExpr B_small fourL0 k_block trialCoins T_trials
             nodeCoins roundCoins z one eight)) fun stFin ↦
       .letBind (.fst stFin) fun wstFin ↦
       .letBind (.snd wstFin) fun finLvs ↦
       .letBind (.pair finLvs dw) fun bgInp ↦
       bucketGroupProg.expr bgInp)

/-- Randomized distinct-degree factorization program (Theorem 4.8). -/
@[expose] def randomizedDDFProg :
    Computability.RandAlgProg.{u} (.prod .poly (.list .nat)) (.list .poly) where
  numCoins := rddfNumCoinsProg
  body := rddfBodyProg

/-- Semantic single-node fold step in a BFS round of `randomizedDDFProg`. -/
def rddfNodeFoldStepSem {F : Type u} [Field F] [Fintype F]
    (B_small L0 k_block trialCoins T_trials nodeCoins : ℕ)
    (acc : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool)
    (nd : F[X] × List (ULift.{u} ℕ)) :
    (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool :=
  let wst := acc.1
  let remRC := acc.2
  let nc := remRC.take nodeCoins
  let remRC' := remRC.drop nodeCoins
  let u := nd.1
  let S := nd.2.map ULift.down
  let fb := rddfNodeTrialsSem u S L0 k_block trialCoins T_trials nc
  if fb.1 then
    let w' := fb.2.1
    let S' := fb.2.2
    let q := u /ₘ w'
    let wst1 := rddfPushSem B_small w' S' wst
    let wst2 := rddfPushSem B_small q S wst1
    (wst2, remRC')
  else
    (wst, remRC')

lemma rddfNodeFoldStepSem_of_true {F : Type u} [Field F] [Fintype F]
    (B_small L0 k_block trialCoins T_trials nodeCoins : ℕ)
    (acc : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool)
    (nd : F[X] × List (ULift.{u} ℕ))
    (hfb : (rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins T_trials
      (acc.2.take nodeCoins)).1 = true) :
    rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins acc nd =
      (let fb := rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins T_trials
          (acc.2.take nodeCoins)
       let wst1 := rddfPushSem B_small fb.2.1 fb.2.2 acc.1
       let wst2 := rddfPushSem B_small (nd.1 /ₘ fb.2.1) (nd.2.map ULift.down) wst1
       (wst2, acc.2.drop nodeCoins)) := by
  dsimp only [rddfNodeFoldStepSem]; simp [hfb]

lemma rddfNodeFoldStepSem_of_false {F : Type u} [Field F] [Fintype F]
    (B_small L0 k_block trialCoins T_trials nodeCoins : ℕ)
    (acc : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool)
    (nd : F[X] × List (ULift.{u} ℕ))
    (hfb : (rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins T_trials
      (acc.2.take nodeCoins)).1 = false) :
    rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins acc nd =
      (acc.1, acc.2.drop nodeCoins) := by
  dsimp only [rddfNodeFoldStepSem]; simp [hfb]

/-- Semantic one-round transition of `randomizedDDFProg`. -/
def rddfRoundStepSem {F : Type u} [Field F] [Fintype F]
    (B_small L0 k_block trialCoins T_trials nodeCoins roundCoins : ℕ)
    (st : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool) :
    (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool :=
  let wst := st.1
  let remAllC := st.2
  let rc := remAllC.take roundCoins
  let remAllC' := remAllC.drop roundCoins
  if wst.1.length = 0 then (wst, remAllC')
  else
    let foldFin := wst.1.foldl
      (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
      (([], wst.2), rc)
    (foldFin.1, remAllC')

lemma rddfRoundStepSem_of_length_zero {F : Type u} [Field F] [Fintype F]
    (B_small L0 k_block trialCoins T_trials nodeCoins roundCoins : ℕ)
    (st : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool)
    (hz : st.1.1.length = 0) :
    rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins st =
      (st.1, st.2.drop roundCoins) := by
  dsimp only [rddfRoundStepSem]; simp [hz]

lemma rddfRoundStepSem_of_length_ne_zero {F : Type u} [Field F] [Fintype F]
    (B_small L0 k_block trialCoins T_trials nodeCoins roundCoins : ℕ)
    (st : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool)
    (hz : st.1.1.length ≠ 0) :
    rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins st =
      ((st.1.1.foldl
          (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
          (([], st.1.2), st.2.take roundCoins)).1,
       st.2.drop roundCoins) := by
  dsimp only [rddfRoundStepSem]; simp [hz]

private lemma rddfNodeFoldStepExpr_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} (_hdw1 : 1 ≤ w.natDegree) {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    {P H_deg : ℕ} (hP : R.prod ≤ P) (hH1 : 1 ≤ H_deg)
    (hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
      ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg)
    (acc : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool)
    (nd : F[X] × List (ULift.{u} ℕ))
    (hnd : RddfDetNodeValid w R (rddfBSmall w.natDegree) nd)
    (hact : ∀ ns ∈ acc.1.1, RddfDetNodeValid w R (rddfBSmall w.natDegree) ns)
    (hlvs : ∀ fs ∈ acc.1.2, RddfDetLeafValid fs) :
    let dw := w.natDegree
    let bW := Computability.bitLen (2 * dw + 2)
    let rLen := R.length
    let bR := Computability.bitLen (rLen + 2)
    let bP := Computability.bitLen (P + 2)
    let bbP := Computability.bitLen bP
    let qB := Computability.bitLen (Fintype.card F)
    let B_small := rddfBSmall dw
    let L0 := rddfL0 dw
    let trialCoins := rddfTrialCoins rLen
    let k_block := rddfKBlock rLen
    let nodeCoins := rddfNodeCoins dw rLen
    let T_trials := rddfTTrials dw rLen
    let liftAcc : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List (ULift.{u} Bool) :=
      (acc.1, acc.2.map ULift.up)
    let outSem := rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins acc nd
    let Core := H_deg + bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2
    let U_trial := H_deg + 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 + 32 * bW ^ 2 * qB ^ 2
    Computability.evalExpr F
        (rddfNodeFoldStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
          (ULift.up 0) (ULift.up 1) (ULift.up 8) liftAcc nd) =
      (outSem.1, outSem.2.map ULift.up) ∧
    (∀ ns ∈ outSem.1.1, RddfDetNodeValid w R B_small ns) ∧
    (∀ fs ∈ outSem.1.2, RddfDetLeafValid fs) ∧
    ((outSem.1.1.map Prod.fst).map Polynomial.natDegree).sum +
      (outSem.1.2.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤
      nd.1.natDegree + ((acc.1.1.map Prod.fst).map Polynomial.natDegree).sum +
        (acc.1.2.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ∧
    outSem.1.2.length ≤ acc.1.2.length + nd.1.natDegree ∧
    Computability.bitCostExpr F mc
        (rddfNodeFoldStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
          (ULift.up 0) (ULift.up 1) (ULift.up 8) liftAcc nd) ≤
      nd.1.natDegree * (72 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) := by
  intro dw bW rLen bR bP bbP qB B_small L0 trialCoins k_block nodeCoins T_trials liftAcc outSem
    Core U_trial
  obtain ⟨hu_mon, hu_sq, hd2, hu_le_w, hS_B, hS_sub, hS_pr, hu_dvd⟩ := hnd
  rcases nd with ⟨u, S_u⟩
  dsimp only at hu_mon hu_sq hd2 hu_le_w hS_B hS_sub hS_pr hu_dvd ⊢
  set S := S_u.map ULift.down
  have hSu_eq : S_u = S.map ULift.up := by simp [S, Function.comp_def]
  have hS_le_R : S.length ≤ rLen := hS_sub.length_le
  have hL0_2 : 2 ≤ L0 := rddfL0_ge_two dw
  have hL0_bW : L0 ≤ bW := by
    dsimp only [L0, bW]; rw [rddfL0_eq, rddfN0_eq]
    exact Computability.bitLen_mono (by split_ifs <;> omega)
  have hB1 : 1 ≤ B_small := by change 1 ≤ 16 * L0 * L0; nlinarith only [hL0_2]
  have hB3_pos : 1 ≤ B_small ^ 3 := Nat.one_le_pow 3 B_small (by omega)
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  have hbW2 : 2 ≤ bW :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hbR2 : 2 ≤ bR :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hbP1 : 1 ≤ bP := Computability.bitLen_pos _
  have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
  have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
  have hCore_eq : Core = H_deg + bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 := rfl
  have hUt_eq : U_trial = H_deg + 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 + 32 * bW ^ 2 * qB ^ 2 :=
    rfl
  have hCore_ge : 17 ≤ Core := by
    have h1 : 8 ≤ bW ^ 3 * qB ^ 2 := by
      calc 8 = 8 * 1 := by ring
        _ ≤ bW ^ 3 * qB ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hbW2 3) (Nat.one_le_pow 2 qB (by omega))
    have h2 : 8 ≤ bR ^ 3 * bP * bbP ^ 2 := by
      calc 8 = 8 * 1 * 1 := by ring
        _ ≤ bR ^ 3 * bP * bbP ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hbR2 3) hbP1)
              (Nat.one_le_pow 2 bbP (by omega))
    rw [hCore_eq]; omega
  set nc := acc.2.take nodeCoins
  set c'_S := S.length - S.length / (4 * L0)
  let trSeq : ℕ → (Bool × (F[X] × List ℕ)) × List Bool := fun j ↦
    Computability.natIterVal j ((false, ((1 : F[X]), ([] : List ℕ))), nc)
      (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)
  let liftTr : ((Bool × (F[X] × List ℕ)) × List Bool) →
      (ULift.{u} Bool × (F[X] × List (ULift.{u} ℕ))) × List (ULift.{u} Bool) :=
    fun s ↦ ((ULift.up s.1.1, (s.1.2.1, s.1.2.2.map ULift.up)), s.2.map ULift.up)
  set tr0U : (ULift.{u} Bool × (F[X] × List (ULift.{u} ℕ))) × List (ULift.{u} Bool) :=
    ((ULift.up false, ((1 : F[X]), ([] : List (ULift.{u} ℕ)))), nc.map ULift.up)
  have htr_iter := Computability.natIter_invariant_and_bitCost_le
    (s := .prod (.prod .bool (.prod .poly (.list .nat))) (.list .bool)) F mc T_trials
    (u.natDegree * U_trial) tr0U
    (rddfTrialStepExpr u (S.map ULift.up) (ULift.up c'_S) (ULift.up k_block)
      (ULift.up trialCoins) (ULift.up 8))
    (fun j st ↦ st = liftTr (trSeq j)) rfl
    (fun j _ st hst ↦ by
      subst hst
      exact rddfTrialStepExpr_spec mc hR_prime hP hH1 hHQ hu_mon hu_sq hd2 hu_le_w hS_sub
        (trSeq j) j)
  set fb := rddfNodeTrialsSem u S L0 k_block trialCoins T_trials nc
  have hTt_ub : T_trials ≤ 42 * (bW + bR) := by
    change 6 * (3 * L0 + bR + 8) ≤ 42 * (bW + bR)
    omega
  have hnc_ub : 2 * nodeCoins ≤ u.natDegree * ((bW + bR) * U_trial) := by
    have htc_le : trialCoins ≤ 6 * rLen * bR := by
      change rLen * (2 * Computability.bitLen rLen + 4) ≤ 6 * rLen * bR
      have : Computability.bitLen rLen ≤ bR := Computability.bitLen_mono (by omega)
      have h6 : 2 * Computability.bitLen rLen + 4 ≤ 6 * bR := by omega
      calc rLen * (2 * Computability.bitLen rLen + 4) ≤ rLen * (6 * bR) := Nat.mul_le_mul_left _ h6
        _ = 6 * rLen * bR := by ring
    have hbR_bbP : bR ≤ bR ^ 3 * bbP ^ 2 :=
      (Nat.le_self_pow (by decide) bR).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    have h1 : 2 * nodeCoins ≤ (bW + bR) * (504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2)) := by
      change 2 * (T_trials * trialCoins) ≤ _
      calc 2 * (T_trials * trialCoins) ≤ 2 * ((42 * (bW + bR)) * (6 * rLen * bR)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hTt_ub htc_le)
        _ = (bW + bR) * (504 * (rLen * bR)) := by ring
        _ ≤ (bW + bR) * (504 * ((rLen + bP + 1) * (bR ^ 3 * bbP ^ 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 504 (Nat.mul_le_mul (by omega) hbR_bbP))
        _ = (bW + bR) * (504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2)) := by ring
    have h2 : (bW + bR) * (504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2)) ≤ (bW + bR) * U_trial := by
      refine Nat.mul_le_mul_left _ ?_
      rw [hUt_eq]
      have hp : 504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2) ≤
          800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by
        calc 504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2)
            ≤ 800 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by ring
      omega
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hbl_B_core : Computability.bitLen B_small + 30 ≤ 2 * B_small ^ 3 * Core := by
    have h1 : Computability.bitLen B_small ≤ B_small := bitLen_le_self hB1
    have h2 : B_small ≤ B_small ^ 3 := Nat.le_self_pow (by decide) B_small
    nlinarith only [h1, h2, hCore_ge, hB3_pos]
  have hfi_sdiv : Computability.fastIntOpCost S.length (4 * L0) +
      max (Computability.bitLen S.length) (Computability.bitLen (S.length / (4 * L0))) +
      qB + 30 ≤ u.natDegree * ((bW + bR) * U_trial) := by
    rw [Computability.fastIntOpCost_def]
    set mS := max (Computability.bitLen S.length) (Computability.bitLen (4 * L0))
    have hmS_pos : 1 ≤ mS :=
      le_max_of_le_left (Computability.bitLen_pos S.length)
    have hmS_le : mS ≤ 3 * (bW + bR) := by
      have h1 : Computability.bitLen S.length ≤ bR := Computability.bitLen_mono (by omega)
      have hL0_ub : L0 ≤ 2 * dw + 2 := by
        have hn0 : rddfN0 dw ≤ 2 * dw + 1 := by
          rw [rddfN0_eq]
          have : 2 ≤ dw := hu_le_w.trans' hd2
          split_ifs <;> omega
        have hn0_pos : 1 ≤ rddfN0 dw := by rw [rddfN0_eq]; split_ifs <;> omega
        exact (bitLen_le_self hn0_pos).trans (by omega)
      have hbl_L0 : Computability.bitLen L0 ≤ bW := Computability.bitLen_mono hL0_ub
      have h2 : Computability.bitLen (4 * L0) ≤ 3 + bW :=
        (bitLen_mul_le 4 L0).trans
          (by have := (by decide : Computability.bitLen 4 = 3); omega)
      exact max_le (h1.trans (by omega)) (h2.trans (by omega))
    have hfi1 : mS * (Computability.bitLen mS) ^ 2 ≤ 36 * (bW + bR) ^ 2 := by
      calc mS * (Computability.bitLen mS) ^ 2
          ≤ mS * (4 * mS) :=
            Nat.mul_le_mul_left mS (sq_bitLen_le_four_mul hmS_pos)
        _ = 4 * mS ^ 2 := by ring
        _ ≤ 4 * (3 * (bW + bR)) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hmS_le 2)
        _ = 36 * (bW + bR) ^ 2 := by ring
    have hU_ge : 800 * bR ^ 3 + 32 * bW ^ 2 * qB ^ 2 ≤ U_trial := by
      have h1 : 1 * bR ^ 3 * 1 ≤ (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.one_le_pow 2 bbP (by omega))
      rw [hUt_eq]; linarith only [h1]
    have hbw_br_U : 36 * (bW + bR) ^ 2 + bR + qB + 30 ≤ (bW + bR) * U_trial := by
      have hsq_exp : (bW + bR) ^ 2 ≤ 2 * bW ^ 2 + 2 * bR ^ 2 := by
        zify; nlinarith only [sq_nonneg ((bW : ℤ) - (bR : ℤ))]
      have hbr2 : bR ^ 2 ≤ bR ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hbw2 : bW ^ 2 ≤ bW ^ 2 * qB ^ 2 :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have hq2 : qB ≤ bW ^ 2 * qB ^ 2 :=
        (Nat.le_self_pow (by decide) qB).trans
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
      nlinarith only [hU_ge, hsq_exp, hbr2, hbw2, hq2, hbW2, hbR2]
    have hmax_div : max (Computability.bitLen S.length)
        (Computability.bitLen (S.length / (4 * L0))) = Computability.bitLen S.length :=
      max_eq_left (Computability.bitLen_mono (Nat.div_le_self _ _))
    rw [hmax_div]
    have hblS_bR : Computability.bitLen S.length ≤ bR := Computability.bitLen_mono (by omega)
    nlinarith only [hfi1, hbw_br_U, hblS_bR, hd2]
  have hit_ub : Computability.bitCostExpr F mc
      (.natIter (s := .prod (.prod .bool (.prod .poly (.list .nat))) (.list .bool))
        (ULift.up T_trials) tr0U
        (rddfTrialStepExpr u (S.map ULift.up) (ULift.up c'_S) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up 8))) ≤
      u.natDegree * (44 * (bW + bR) * U_trial) := by
    have hU22 : 22 ≤ U_trial := by
      have h8 : 8 ≤ bR ^ 3 := Nat.pow_le_pow_left hbR2 3
      have h1 : 1 ≤ (rLen + bP + 1) * bbP ^ 2 :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hp : 6400 ≤ 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by
        calc 6400 = 800 * (1 * 8) := by ring
          _ ≤ 800 * (((rLen + bP + 1) * bbP ^ 2) * bR ^ 3) :=
              Nat.mul_le_mul_left 800 (Nat.mul_le_mul h1 h8)
          _ = 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by ring
      rw [hUt_eq]; clear * - hp; omega
    have hc1 := htr_iter.2
    have hstep1 : T_trials * (1 + u.natDegree * U_trial) =
        T_trials * u.natDegree * U_trial + T_trials := by ring
    have hstep2 : T_trials * u.natDegree * U_trial ≤
        u.natDegree * (42 * (bW + bR) * U_trial) := by
      calc T_trials * u.natDegree * U_trial
          ≤ (42 * (bW + bR)) * u.natDegree * U_trial :=
            Nat.mul_le_mul_right U_trial (Nat.mul_le_mul_right _ hTt_ub)
        _ = u.natDegree * (42 * (bW + bR) * U_trial) := by ring
    have hstep3 : 1 + T_trials ≤ u.natDegree * (2 * (bW + bR) * U_trial) := by
      calc 1 + T_trials ≤ 1 + 42 * (bW + bR) := Nat.add_le_add_left hTt_ub 1
        _ ≤ 44 * (bW + bR) := by clear * - hbW2 hbR2; omega
        _ = 2 * (bW + bR) * 22 := by ring
        _ ≤ 2 * (bW + bR) * U_trial := Nat.mul_le_mul_left _ hU22
        _ ≤ u.natDegree * (2 * (bW + bR) * U_trial) :=
            Nat.le_mul_of_pos_left _ (by clear * - hd2; omega)
    linarith only [hc1, hstep1, hstep2, hstep3]
  have hS_down : (S.map (ULift.up : ℕ → ULift.{u} ℕ)).map ULift.down = S := by
    simp [Function.comp_def]
  have htr_fin_ev : Computability.evalExpr F
      (.natIter (s := .prod (.prod .bool (.prod .poly (.list .nat))) (.list .bool))
        (ULift.up T_trials) tr0U
        (rddfTrialStepExpr u (S.map ULift.up) (ULift.up c'_S) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up 8))) =
      ((ULift.up fb.1, (fb.2.1, fb.2.2.map ULift.up)), (trSeq T_trials).2.map ULift.up) := by
    rw [htr_iter.1, show fb = rddfNodeTrialsSem u S L0 k_block trialCoins T_trials nc from rfl,
      rddfNodeTrialsSem_eq]
  clear htr_iter
  by_cases hfb : fb.1 = true
  · obtain ⟨hw'_mon, hw'_sq, hw'_dvd, _, _, hS'_subR, _, hw'_irr⟩ :=
      rddfNodeTrialsSem_props hu_mon hu_sq hS_sub L0 k_block trialCoins T_trials nc hfb
    rw [show rddfNodeTrialsSem u S L0 k_block trialCoins T_trials nc = fb from rfl]
      at hw'_mon hw'_sq hw'_dvd hS'_subR hw'_irr
    obtain ⟨_, hq_mon, hq_sq, hq_dvd, hq_deg⟩ :=
      monic_divByMonic_of_dvd hu_mon hu_sq hw'_mon hw'_dvd
    have hw'_le_u : fb.2.1.natDegree ≤ u.natDegree :=
      Polynomial.natDegree_le_of_dvd hw'_dvd hu_mon.ne_zero
    have hq_le_u : (u /ₘ fb.2.1).natDegree ≤ u.natDegree := by clear * - hq_deg; omega
    set wst1 := rddfPushSem B_small fb.2.1 fb.2.2 acc.1
    obtain ⟨hp1_ev, hp1_act, hp1_lvs, hp1_deg, hp1_len, _, hp1_c⟩ :=
      rddfPushExpr_spec mc hR_prime hP hH1 hHQ hB1 hw'_mon hw'_sq
        (hw'_le_u.trans hu_le_w) hS'_subR hw'_irr hact hlvs
    rw [show rddfPushSem B_small fb.2.1 fb.2.2 acc.1 = wst1 from rfl]
      at hp1_ev hp1_act hp1_lvs hp1_deg hp1_len
    set wst2 := rddfPushSem B_small (u /ₘ fb.2.1) S wst1
    obtain ⟨hp2_ev, hp2_act, hp2_lvs, hp2_deg, hp2_len, _, hp2_c⟩ :=
      rddfPushExpr_spec mc hR_prime hP hH1 hHQ hB1 hq_mon hq_sq
        (hq_le_u.trans hu_le_w) hS_sub (fun p hp hpd ↦ hu_dvd p hp (hpd.trans hq_dvd))
        hp1_act hp1_lvs
    rw [show rddfPushSem B_small (u /ₘ fb.2.1) S wst1 = wst2 from rfl]
      at hp2_ev hp2_act hp2_lvs hp2_deg hp2_len
    have hout_eq : outSem = (wst2, acc.2.drop nodeCoins) := by
      dsimp only [outSem]
      rw [rddfNodeFoldStepSem_of_true B_small L0 k_block trialCoins T_trials nodeCoins acc
        (u, S_u) (by simpa only [hSu_eq, hS_down] using hfb)]
    rw [hout_eq]
    refine ⟨?_, hp2_act, hp2_lvs,
      by dsimp -zetaDelta only; clear * - hw'_le_u hq_deg hp1_deg hp2_deg; omega,
      by dsimp -zetaDelta only; clear * - hw'_le_u hq_deg hp1_len hp2_len; omega, ?_⟩
    · dsimp only [rddfNodeFoldStepExpr, liftAcc]
      rw [hSu_eq]
      simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_listTake,
        evalExpr_listDrop, ← List.map_take, ← List.map_drop, evalExpr_listLength,
        List.length_map, evalExpr_natDiv, evalExpr_natSub, evalExpr_boolLit, evalExpr_polyOne,
        evalExpr_nil, evalExpr_pair]
      rw [show acc.2.take nodeCoins = nc from rfl,
        show S.length - S.length / (4 * L0) = c'_S from rfl,
        show ((ULift.up false, ((1 : F[X]), ([] : List (ULift.{u} ℕ)))), nc.map ULift.up) =
          tr0U from rfl,
        htr_fin_ev]
      simp only [evalExpr_ite, hfb, ↓reduceIte, evalExpr_letBind, evalExpr_fst, evalExpr_snd,
        evalExpr_polyDivByMonic, hp1_ev, hp2_ev, evalExpr_pair]
    · dsimp only [rddfNodeFoldStepExpr, liftAcc]
      rw [hSu_eq]
      simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listTake,
        bitCostExpr_listDrop, bitCostExpr_listLength, bitCostExpr_natDiv, bitCostExpr_natSub,
        bitCostExpr_boolLit, bitCostExpr_polyOne, bitCostExpr_nil, bitCostExpr_pair,
        evalExpr_fst, evalExpr_snd, evalExpr_listTake, evalExpr_listDrop, ← List.map_take,
        ← List.map_drop, evalExpr_listLength, List.length_map, evalExpr_natDiv, evalExpr_natSub,
        evalExpr_boolLit, evalExpr_polyOne, evalExpr_nil, evalExpr_pair, hcard_q]
      rw [show acc.2.take nodeCoins = nc from rfl,
        show S.length - S.length / (4 * L0) = c'_S from rfl,
        show ((ULift.up false, ((1 : F[X]), ([] : List (ULift.{u} ℕ)))), nc.map ULift.up) =
          tr0U from rfl,
        htr_fin_ev]
      simp only [bitCostExpr_ite, evalExpr_fst, evalExpr_snd, hfb, ↓reduceIte,
        bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDivByMonic,
        evalExpr_polyDivByMonic, hp1_ev, bitCostExpr_pair, hcard_q]
      have hdiv_c : Computability.fastPolyOpCost
          (max (Computability.degSize u) (Computability.degSize fb.2.1)) qB ≤
          2 * u.natDegree * bW ^ 2 * qB ^ 2 := by
        have hm : max (Computability.degSize u) (Computability.degSize fb.2.1) ≤
          u.natDegree + 1 := by
          rw [Computability.degSize_def, Computability.degSize_def]
          clear * - hw'_le_u; omega
        refine (fastPolyOpCost_le_of_le hm le_rfl).trans ?_
        rw [Computability.fastPolyOpCost_def]
        have hb : Computability.bitLen (u.natDegree + 1) ≤ bW :=
          Computability.bitLen_mono (by clear * - hu_le_w; omega)
        calc (u.natDegree + 1) * (Computability.bitLen (u.natDegree + 1)) ^ 2 * qB ^ 2
            ≤ (2 * u.natDegree) * bW ^ 2 * qB ^ 2 :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul (by clear * - hd2; omega) (Nat.pow_le_pow_left hb 2))
          _ = 2 * u.natDegree * bW ^ 2 * qB ^ 2 := by ring
      have hdiv_U : 2 * u.natDegree * bW ^ 2 * qB ^ 2 ≤ u.natDegree * ((bW + bR) * U_trial) := by
        have h1 : 2 * bW ^ 2 * qB ^ 2 ≤ U_trial := by
          have hp : 2 * bW ^ 2 * qB ^ 2 ≤ 32 * bW ^ 2 * qB ^ 2 := by
            calc 2 * bW ^ 2 * qB ^ 2 = 2 * (bW ^ 2 * qB ^ 2) := by ring
              _ ≤ 32 * (bW ^ 2 * qB ^ 2) := Nat.mul_le_mul_right _ (by decide)
              _ = 32 * bW ^ 2 * qB ^ 2 := by ring
          rw [hUt_eq]; clear * - hp; omega
        have h2 : U_trial ≤ (bW + bR) * U_trial :=
          Nat.le_mul_of_pos_left _ (by clear * - hbW2; omega)
        nlinarith only [h1, h2]
      have hpush_sum : 2600 * (fb.2.1.natDegree + 1) * B_small ^ 3 * Core +
          (Computability.bitLen B_small + 30) +
          (2600 * ((u /ₘ fb.2.1).natDegree + 1) * B_small ^ 3 * Core +
            (Computability.bitLen B_small + 30)) ≤
          u.natDegree * (16000 * B_small ^ 3 * Core) := by
        have hsum_d : (fb.2.1.natDegree + 1) + ((u /ₘ fb.2.1).natDegree + 1) ≤ 2 * u.natDegree := by
          clear * - hw'_le_u hq_deg hd2; omega
        have h2600 : 2600 * (fb.2.1.natDegree + 1) * (B_small ^ 3 * Core) +
            2600 * ((u /ₘ fb.2.1).natDegree + 1) * (B_small ^ 3 * Core) ≤
            5200 * u.natDegree * (B_small ^ 3 * Core) := by
          rw [← Nat.add_mul, ← Nat.mul_add]
          calc 2600 * ((fb.2.1.natDegree + 1) + ((u /ₘ fb.2.1).natDegree + 1)) *
                (B_small ^ 3 * Core)
              ≤ 2600 * (2 * u.natDegree) * (B_small ^ 3 * Core) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2600 hsum_d)
            _ = 5200 * u.natDegree * (B_small ^ 3 * Core) := by ring
        nlinarith only [h2600, hbl_B_core, hd2]
      have hmin_nc : 2 * min nodeCoins acc.2.length ≤ 2 * nodeCoins := by
        have h := min_le_left nodeCoins acc.2.length; clear * - h; omega
      have hdist : u.natDegree * (72 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) =
          u.natDegree * (44 * (bW + bR) * U_trial) +
          28 * (u.natDegree * ((bW + bR) * U_trial)) +
          u.natDegree * (16000 * B_small ^ 3 * Core) := by ring
      rw [hdist]
      simp only [show w.natDegree = dw from rfl, show R.length = rLen from rfl,
        show Computability.bitLen (2 * dw + 2) = bW from rfl,
        show Computability.bitLen (rLen + 2) = bR from rfl,
        show Computability.bitLen (P + 2) = bP from rfl,
        show Computability.bitLen bP = bbP from rfl,
        show Computability.bitLen (Fintype.card F) = qB from rfl] at hp1_c hp2_c
      rw [← hCore_eq] at hp1_c hp2_c
      generalize Computability.bitCostExpr F mc
        (.natIter (s := .prod (.prod .bool (.prod .poly (.list .nat))) (.list .bool))
          (ULift.up T_trials) tr0U
          (rddfTrialStepExpr u (S.map ULift.up) (ULift.up c'_S) (ULift.up k_block)
            (ULift.up trialCoins) (ULift.up 8))) = c_it at hit_ub ⊢
      generalize Computability.bitCostExpr F mc
        (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) fb.2.1
          (fb.2.2.map ULift.up) acc.1) = c_p1 at hp1_c ⊢
      generalize Computability.bitCostExpr F mc
        (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) (u /ₘ fb.2.1)
          (S.map ULift.up) wst1) = c_p2 at hp2_c ⊢
      generalize Computability.fastIntOpCost S.length (4 * L0) = c_fi at hfi_sdiv ⊢
      generalize max (Computability.bitLen S.length)
        (Computability.bitLen (S.length / (4 * L0))) = c_mx at hfi_sdiv ⊢
      generalize Computability.fastPolyOpCost
        (max (Computability.degSize u) (Computability.degSize fb.2.1)) qB = c_div at hdiv_c ⊢
      generalize min nodeCoins acc.2.length = m_nc at hmin_nc ⊢
      simp only [← add_assoc] at hfi_sdiv hpush_sum hp1_c hp2_c ⊢
      clear * - hit_ub hfi_sdiv hnc_ub hmin_nc hdiv_c hdiv_U hpush_sum hp1_c hp2_c
      omega
  · have hfb_f : fb.1 = false := Bool.eq_false_iff.mpr hfb
    have hout_eq : outSem = (acc.1, acc.2.drop nodeCoins) := by
      dsimp only [outSem]
      exact rddfNodeFoldStepSem_of_false B_small L0 k_block trialCoins T_trials nodeCoins acc
        (u, S_u) (by simpa only [hSu_eq, hS_down] using hfb_f)
    rw [hout_eq]
    simp only [show rddfBSmall w.natDegree = B_small from rfl] at hact
    refine ⟨?_, hact, hlvs,
      by dsimp -zetaDelta only; clear * -; omega,
      by dsimp -zetaDelta only; clear * -; omega, ?_⟩
    · dsimp only [rddfNodeFoldStepExpr, liftAcc]
      rw [hSu_eq]
      simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_listTake,
        evalExpr_listDrop, ← List.map_take, ← List.map_drop, evalExpr_listLength,
        List.length_map, evalExpr_natDiv, evalExpr_natSub, evalExpr_boolLit, evalExpr_polyOne,
        evalExpr_nil, evalExpr_pair]
      rw [show acc.2.take nodeCoins = nc from rfl,
        show S.length - S.length / (4 * L0) = c'_S from rfl,
        show ((ULift.up false, ((1 : F[X]), ([] : List (ULift.{u} ℕ)))), nc.map ULift.up) =
          tr0U from rfl,
        htr_fin_ev]
      simp [hfb_f]
    · dsimp only [rddfNodeFoldStepExpr, liftAcc]
      rw [hSu_eq]
      simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listTake,
        bitCostExpr_listDrop, bitCostExpr_listLength, bitCostExpr_natDiv, bitCostExpr_natSub,
        bitCostExpr_boolLit, bitCostExpr_polyOne, bitCostExpr_nil, bitCostExpr_pair,
        evalExpr_fst, evalExpr_snd, evalExpr_listTake, evalExpr_listDrop, ← List.map_take,
        ← List.map_drop, evalExpr_listLength, List.length_map, evalExpr_natDiv, evalExpr_natSub,
        evalExpr_boolLit, evalExpr_polyOne, evalExpr_nil, evalExpr_pair, hcard_q]
      rw [show acc.2.take nodeCoins = nc from rfl,
        show S.length - S.length / (4 * L0) = c'_S from rfl,
        show ((ULift.up false, ((1 : F[X]), ([] : List (ULift.{u} ℕ)))), nc.map ULift.up) =
          tr0U from rfl,
        htr_fin_ev]
      simp only [bitCostExpr_ite, hfb_f, Bool.false_eq_true, ↓reduceIte, bitCostExpr_pair]
      have hmin_nc : 2 * min nodeCoins acc.2.length ≤ 2 * nodeCoins := by
        have h := min_le_left nodeCoins acc.2.length; clear * - h; omega
      have hdist : u.natDegree * (72 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) =
          u.natDegree * (44 * (bW + bR) * U_trial) +
          28 * (u.natDegree * ((bW + bR) * U_trial)) +
          u.natDegree * (16000 * B_small ^ 3 * Core) := by ring
      rw [hdist]
      generalize Computability.bitCostExpr F mc
        (.natIter (s := .prod (.prod .bool (.prod .poly (.list .nat))) (.list .bool))
          (ULift.up T_trials) tr0U
          (rddfTrialStepExpr u (S.map ULift.up) (ULift.up c'_S) (ULift.up k_block)
            (ULift.up trialCoins) (ULift.up 8))) = c_it at hit_ub ⊢
      generalize Computability.fastIntOpCost S.length (4 * L0) = c_fi at hfi_sdiv ⊢
      generalize max (Computability.bitLen S.length)
        (Computability.bitLen (S.length / (4 * L0))) = c_mx at hfi_sdiv ⊢
      generalize min nodeCoins acc.2.length = m_nc at hmin_nc ⊢
      simp only [← add_assoc] at hfi_sdiv ⊢
      clear * - hit_ub hfi_sdiv hnc_ub hmin_nc
      omega

private lemma rddfRoundStepExpr_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} (hdw1 : 1 ≤ w.natDegree) {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    {P H_deg : ℕ} (hP : R.prod ≤ P) (hH1 : 1 ≤ H_deg)
    (hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
      ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg)
    (st : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool)
    (hst : RddfDetStateValid w R (rddfBSmall w.natDegree) st.1) (t : ℕ) :
    let qB := Computability.bitLen (Fintype.card F)
    let dw := w.natDegree
    let B_small := rddfBSmall dw
    let L0 := rddfL0 dw
    let rLen := R.length
    let k_block := rddfKBlock rLen
    let trialCoins := rddfTrialCoins rLen
    let T_trials := rddfTTrials dw rLen
    let nodeCoins := rddfNodeCoins dw rLen
    let roundCoins := rddfRoundCoins dw rLen
    let st' := rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins st
    let bW := Computability.bitLen (2 * dw + 2)
    let bR := Computability.bitLen (rLen + 2)
    let bP := Computability.bitLen (P + 2)
    let bbP := Computability.bitLen bP
    let Core := H_deg + bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2
    let U_trial := H_deg + 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 + 32 * bW ^ 2 * qB ^ 2
    Computability.evalExpr F
        (rddfRoundStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
          (ULift.up roundCoins) (ULift.up 0) (ULift.up 1) (ULift.up 8) (ULift.up t)
          (st.1, st.2.map ULift.up)) =
      (st'.1, st'.2.map ULift.up) ∧
    RddfDetStateValid w R B_small st'.1 ∧
    Computability.bitCostExpr F mc
        (rddfRoundStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
          (ULift.up roundCoins) (ULift.up 0) (ULift.up 1) (ULift.up 8) (ULift.up t)
          (st.1, st.2.map ULift.up)) ≤
      dw * (80 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) := by
  intro qB dw B_small L0 rLen k_block trialCoins T_trials nodeCoins roundCoins st' bW bR bP bbP
    Core U_trial
  have hbW2 : 2 ≤ bW :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hbR2 : 2 ≤ bR :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
  have hUt_eq : U_trial = H_deg + 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 + 32 * bW ^ 2 * qB ^ 2 :=
    rfl
  have hrc_ub : 2 * roundCoins + bW + 25 ≤ dw * (7 * (bW + bR) * U_trial) := by
    have hTt_ub : T_trials ≤ 42 * (bW + bR) := by
      change 6 * (3 * L0 + bR + 8) ≤ 42 * (bW + bR)
      have hL0_bW : L0 ≤ bW := by
        dsimp only [L0, bW]; rw [rddfL0_eq, rddfN0_eq]
        exact Computability.bitLen_mono (by split_ifs <;> omega)
      omega
    have htc_le : trialCoins ≤ 6 * rLen * bR := by
      change rLen * (2 * Computability.bitLen rLen + 4) ≤ 6 * rLen * bR
      have : Computability.bitLen rLen ≤ bR := Computability.bitLen_mono (by omega)
      calc rLen * (2 * Computability.bitLen rLen + 4) ≤ rLen * (6 * bR) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 6 * rLen * bR := by ring
    have hbR_bbP : bR ≤ bR ^ 3 * bbP ^ 2 :=
      (Nat.le_self_pow (by decide) bR).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    have hnc : 2 * nodeCoins ≤ (bW + bR) * (504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2)) := by
      change 2 * (T_trials * trialCoins) ≤ _
      calc 2 * (T_trials * trialCoins) ≤ 2 * ((42 * (bW + bR)) * (6 * rLen * bR)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hTt_ub htc_le)
        _ = (bW + bR) * (504 * (rLen * bR)) := by ring
        _ ≤ (bW + bR) * (504 * ((rLen + bP + 1) * (bR ^ 3 * bbP ^ 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 504 (Nat.mul_le_mul (by omega) hbR_bbP))
        _ = (bW + bR) * (504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2)) := by ring
    have hnc_U : 2 * nodeCoins ≤ (bW + bR) * U_trial := by
      refine hnc.trans (Nat.mul_le_mul_left (bW + bR) ?_)
      rw [hUt_eq]
      have hp : 504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2) ≤
          800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by
        calc 504 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2)
            ≤ 800 * ((rLen + bP + 1) * bR ^ 3 * bbP ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by ring
      omega
    have h2 : bW + 25 ≤ dw * ((bW + bR) * U_trial) := by
      have hu25 : 25 ≤ U_trial := by
        have hbR8 : 8 ≤ bR ^ 3 := Nat.pow_le_pow_left hbR2 3
        have hm1 : 1 ≤ (rLen + bP + 1) * bbP ^ 2 :=
          Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
        have hp : 6400 ≤ 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by
          calc 6400 = 800 * (1 * 8) := by ring
            _ ≤ 800 * (((rLen + bP + 1) * bbP ^ 2) * bR ^ 3) :=
                Nat.mul_le_mul_left 800 (Nat.mul_le_mul hm1 hbR8)
            _ = 800 * (rLen + bP + 1) * bR ^ 3 * bbP ^ 2 := by ring
        rw [hUt_eq]; omega
      calc bW + 25 ≤ (bW + bR) * 25 := by nlinarith only [hbW2, hbR2]
        _ ≤ (bW + bR) * U_trial := Nat.mul_le_mul_left _ hu25
        _ ≤ dw * ((bW + bR) * U_trial) := Nat.le_mul_of_pos_left _ hdw1
    change 2 * (dw * nodeCoins) + bW + 25 ≤ _
    calc 2 * (dw * nodeCoins) + bW + 25
        = dw * (2 * nodeCoins) + (bW + 25) := by ring
      _ ≤ dw * ((bW + bR) * U_trial) + dw * ((bW + bR) * U_trial) :=
          Nat.add_le_add (Nat.mul_le_mul_left dw hnc_U) h2
      _ = 2 * (dw * ((bW + bR) * U_trial)) := by ring
      _ ≤ 7 * (dw * ((bW + bR) * U_trial)) := Nat.mul_le_mul_right _ (by decide)
      _ = dw * (7 * (bW + bR) * U_trial) := by ring
  have hact_len_le : st.1.1.length ≤ dw := by
    have hdeg_sum := hst.2.2.1
    have hge1 : ∀ ns ∈ st.1.1, 1 ≤ ns.1.natDegree := fun ns hns ↦ by
      have := (hst.1 ns hns).2.2.1; omega
    have hlen_le_sum : ∀ xs : List (F[X] × List (ULift.{u} ℕ)),
        (∀ ns ∈ xs, 1 ≤ ns.1.natDegree) →
        xs.length ≤ ((xs.map Prod.fst).map Polynomial.natDegree).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x tl ih =>
        intro hall; simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hall x List.mem_cons_self
        have := ih fun y hy ↦ hall y (List.mem_cons_of_mem x hy)
        omega
    have := hlen_le_sum st.1.1 hge1
    omega
  by_cases hlen0 : st.1.1.length = 0
  · have hst'_eq : st' = (st.1, st.2.drop roundCoins) :=
      rddfRoundStepSem_of_length_zero B_small L0 k_block trialCoins T_trials nodeCoins
        roundCoins st hlen0
    rw [hst'_eq]
    simp only [show rddfBSmall w.natDegree = B_small from rfl] at hst
    dsimp only [rddfRoundStepExpr]
    refine ⟨by simp [hlen0, List.map_drop], hst, ?_⟩
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listTake,
      bitCostExpr_listDrop, bitCostExpr_listLength, bitCostExpr_natEq, bitCostExpr_ite,
      evalExpr_fst, evalExpr_snd, evalExpr_listLength, evalExpr_natEq, hlen0, decide_true,
      ↓reduceIte, bitCostExpr_pair, List.length_map, Computability.bitLen_zero, max_self]
    have hmin_rc : 2 * min roundCoins st.2.length ≤ 2 * roundCoins := by
      have := min_le_left roundCoins st.2.length; omega
    have hrhs7 : dw * (7 * (bW + bR) * U_trial) ≤
        dw * (80 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) :=
      Nat.mul_le_mul_left dw
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 7 ≤ 80))).trans
          (Nat.le_add_right _ _))
    linarith only [hmin_rc, hrc_ub, hrhs7]
  · set rc := st.2.take roundCoins
    set U_node := 72 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core
    have hfold_all : ∀ (xs : List (F[X] × List (ULift.{u} ℕ)))
        (a0 : (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool),
        (∀ ns ∈ xs, RddfDetNodeValid w R B_small ns) →
        (∀ ns ∈ a0.1.1, RddfDetNodeValid w R B_small ns) →
        (∀ fs ∈ a0.1.2, RddfDetLeafValid fs) →
        let fSem := xs.foldl
          (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins) a0
        Computability.evalExpr F
          (.listFoldl (a := SmallRNodeTy) (s := .prod RddfWorkStateTy (.list .bool))
            xs (a0.1, a0.2.map ULift.up)
            (rddfNodeFoldStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
              (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
              (ULift.up 0) (ULift.up 1) (ULift.up 8))) =
          (fSem.1, fSem.2.map ULift.up) ∧
        (∀ ns ∈ fSem.1.1, RddfDetNodeValid w R B_small ns) ∧
        (∀ fs ∈ fSem.1.2, RddfDetLeafValid fs) ∧
        ((fSem.1.1.map Prod.fst).map Polynomial.natDegree).sum +
          (fSem.1.2.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤
          ((xs.map Prod.fst).map Polynomial.natDegree).sum +
            ((a0.1.1.map Prod.fst).map Polynomial.natDegree).sum +
            (a0.1.2.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ∧
        fSem.1.2.length ≤ a0.1.2.length + ((xs.map Prod.fst).map Polynomial.natDegree).sum ∧
        Computability.bitCostExpr F mc
          (.listFoldl (a := SmallRNodeTy) (s := .prod RddfWorkStateTy (.list .bool))
            xs (a0.1, a0.2.map ULift.up)
            (rddfNodeFoldStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
              (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
              (ULift.up 0) (ULift.up 1) (ULift.up 8))) ≤
          1 + ((xs.map Prod.fst).map Polynomial.natDegree).sum * (U_node + 1) := by
      intro xs; induction xs with
      | nil =>
        intro a0 _ ha0 hl0
        refine ⟨by simp, ha0, hl0, by simp, by simp, ?_⟩
        rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp
      | cons nd tl ih =>
        intro a0 hxs ha0 hl0
        dsimp -zetaDelta only
        have hnd := hxs nd List.mem_cons_self
        obtain ⟨hsp_ev, hsp_act, hsp_lvs, hsp_deg, hsp_len, hsp_c⟩ :=
          rddfNodeFoldStepExpr_spec mc hdw1 hR_prime hP hH1 hHQ a0 nd hnd ha0 hl0
        simp only [show w.natDegree = dw from rfl, show R.length = rLen from rfl]
          at hsp_ev hsp_act hsp_lvs hsp_deg hsp_len hsp_c
        simp only [show rddfL0 dw = L0 from rfl, show rddfBSmall dw = B_small from rfl,
          show rddfKBlock rLen = k_block from rfl, show rddfTrialCoins rLen = trialCoins from rfl,
          show rddfTTrials dw rLen = T_trials from rfl,
          show rddfNodeCoins dw rLen = nodeCoins from rfl,
          show Computability.bitLen (2 * dw + 2) = bW from rfl,
          show Computability.bitLen (rLen + 2) = bR from rfl,
          show Computability.bitLen (P + 2) = bP from rfl,
          show Computability.bitLen bP = bbP from rfl,
          show Computability.bitLen (Fintype.card F) = qB from rfl]
          at hsp_ev hsp_act hsp_lvs hsp_deg hsp_len hsp_c
        obtain ⟨ih_ev, ih_act, ih_lvs, ih_deg, ih_len, ih_c⟩ :=
          ih (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins a0 nd)
            (fun y hy ↦ hxs y (List.mem_cons_of_mem nd hy)) hsp_act hsp_lvs
        rw [evalExpr_listFoldl, List.foldl_cons, hsp_ev, ← evalExpr_listFoldl]
        refine ⟨ih_ev, ih_act, ih_lvs, ?_, ?_, ?_⟩
        · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          omega
        · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          omega
        · rw [bitCostExpr_listFoldl, listFoldlCost_cons, hsp_ev]
          rw [bitCostExpr_listFoldl] at ih_c
          simp only [List.map_cons, List.sum_cons]
          have hc1 : Computability.bitCostExpr F mc
              (rddfNodeFoldStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
                (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
                (ULift.up 0) (ULift.up 1) (ULift.up 8) (a0.1, a0.2.map ULift.up) nd) ≤
              nd.1.natDegree * U_node := hsp_c
          have hd_pos : 1 ≤ nd.1.natDegree := by have := hnd.2.2.1; omega
          have h1 : 1 + nd.1.natDegree * U_node ≤ nd.1.natDegree * (U_node + 1) := by
            calc 1 + nd.1.natDegree * U_node
                ≤ nd.1.natDegree + nd.1.natDegree * U_node := Nat.add_le_add_right hd_pos _
              _ = nd.1.natDegree * (U_node + 1) := by ring
          have hmul_add : (nd.1.natDegree + ((tl.map Prod.fst).map Polynomial.natDegree).sum) *
              (U_node + 1) =
              nd.1.natDegree * (U_node + 1) +
                ((tl.map Prod.fst).map Polynomial.natDegree).sum * (U_node + 1) := by ring
          clear * - hc1 h1 ih_c hmul_add
          omega
    have hst1_act : ∀ ns ∈ st.1.1, RddfDetNodeValid w R B_small ns := hst.1
    obtain ⟨hf_ev, hf_act, hf_lvs, hf_deg, _, hf_c⟩ :=
      hfold_all st.1.1 (([], st.1.2), rc) hst1_act (fun _ h ↦ nomatch h) hst.2.1
    dsimp -zetaDelta only at hf_ev hf_c
    have hst'_eq : st' =
        ((st.1.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
          (([], st.1.2), rc)).1, st.2.drop roundCoins) :=
      rddfRoundStepSem_of_length_ne_zero B_small L0 k_block trialCoins T_trials nodeCoins
        roundCoins st hlen0
    rw [hst'_eq]
    dsimp only [rddfRoundStepExpr]
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_listTake,
        evalExpr_listDrop, ← List.map_take, ← List.map_drop, evalExpr_listLength,
        evalExpr_natEq, show decide (st.1.1.length = 0) = false by simp [hlen0], evalExpr_ite,
        Bool.false_eq_true, ↓reduceIte, evalExpr_nil, evalExpr_pair]
      rw [show st.2.take roundCoins = rc from rfl, hf_ev]
    · refine ⟨hf_act, hf_lvs, ?_, ?_⟩
      · have hd_tot := hst.2.2.1
        simp only [show w.natDegree = dw from rfl] at hd_tot ⊢
        simp only [List.map_nil, List.sum_nil] at hf_deg
        omega
      · have hge1 : ∀ fs ∈ (st.1.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins
            T_trials nodeCoins) (([], st.1.2), rc)).1.2,
            1 ≤ (fs.map Polynomial.natDegree).sum := fun fs hfs ↦ by
          obtain ⟨h1, h2, _⟩ := rddfDetLeaf_props (hf_lvs fs hfs); omega
        have hlen_sum : ∀ xs : List (List F[X]),
            (∀ fs ∈ xs, 1 ≤ (fs.map Polynomial.natDegree).sum) →
            xs.length ≤ (xs.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons x tl ih =>
            intro hall; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := hall x List.mem_cons_self
            have := ih fun y hy ↦ hall y (List.mem_cons_of_mem x hy)
            omega
        have := hlen_sum _ hge1
        have hd_tot := hst.2.2.1
        simp only [show w.natDegree = dw from rfl] at hd_tot ⊢
        simp only [List.map_nil, List.sum_nil] at hf_deg
        omega
    · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listTake,
        bitCostExpr_listDrop, bitCostExpr_listLength, bitCostExpr_natEq, bitCostExpr_ite,
        evalExpr_fst, evalExpr_snd, evalExpr_listTake, evalExpr_listDrop, ← List.map_take,
        ← List.map_drop, evalExpr_listLength, evalExpr_natEq,
        show decide (st.1.1.length = 0) = false by simp [hlen0], Bool.false_eq_true, ↓reduceIte,
        bitCostExpr_nil, bitCostExpr_pair, evalExpr_nil, evalExpr_pair, List.length_map,
        Computability.bitLen_zero]
      rw [show st.2.take roundCoins = rc from rfl]
      have hbl_act : max (Computability.bitLen st.1.1.length) 1 ≤ bW :=
        max_le (Computability.bitLen_mono (by omega)) (by omega)
      have hmin_rc : 2 * min roundCoins st.2.length ≤ 2 * roundCoins := by
        have := min_le_left roundCoins st.2.length; omega
      have hdeg_le_dw : ((st.1.1.map Prod.fst).map Polynomial.natDegree).sum ≤ dw := by
        have := hst.2.2.1; omega
      have hfold_ub : 1 + ((st.1.1.map Prod.fst).map Polynomial.natDegree).sum * (U_node + 1) ≤
          1 + dw * (U_node + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hdeg_le_dw) 1
      have h1_dw : 1 + dw ≤ dw * ((bW + bR) * U_trial) := by
        have h2u : 2 ≤ (bW + bR) * U_trial := by
          have hu1 : 1 ≤ U_trial := by rw [hUt_eq]; omega
          calc 2 ≤ (bW + bR) * 1 := by omega
            _ ≤ (bW + bR) * U_trial := Nat.mul_le_mul_left _ hu1
        calc 1 + dw ≤ dw * 2 := by omega
          _ ≤ dw * ((bW + bR) * U_trial) := Nat.mul_le_mul_left dw h2u
      have hrhs_eq : dw * (80 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) =
          dw * (7 * (bW + bR) * U_trial) + dw * ((bW + bR) * U_trial) +
            dw * (72 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) := by ring
      have hexp_u : dw * (U_node + 1) =
          dw * (72 * (bW + bR) * U_trial + 16000 * B_small ^ 3 * Core) + dw := by
        dsimp only [U_node]; ring
      linarith only [hf_c, hfold_ub, hrc_ub, hmin_rc, hbl_act, h1_dw, hrhs_eq, hexp_u]

/-- Behavior of `randomizedDDFProg.body` when `w.natDegree = 0`. -/
lemma rddfBodyProg_deg_zero {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} (hd0 : w.natDegree = 0) (R : List ℕ) (allCoins : List Bool) :
    randomizedDDFProg.body.eval F ((w, R), allCoins) = [] ∧
      randomizedDDFProg.body.bitCost F mc ((w, R), allCoins) ≤
        10 + Computability.bitLen (Fintype.card F) := by
  have hto : Computability.AlgType.toSem (R := F)
      (t := .prod (.prod .poly (.list .nat)) (.list .bool)) ((w, R), allCoins) =
      ((w, R.map ULift.up), allCoins.map ULift.up) := rfl
  refine ⟨?_, ?_⟩
  · rw [show randomizedDDFProg.body = rddfBodyProg from rfl, algProg_eval_eq, hto,
      (toSem_list_poly _).2]
    dsimp only [rddfBodyProg]; simp [hd0]
  · rw [show randomizedDDFProg.body = rddfBodyProg from rfl, algProg_bitCost_eq, hto]
    dsimp only [rddfBodyProg]
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
      bitCostExpr_natLit, bitCostExpr_natEq, bitCostExpr_ite, bitCostExpr_nil,
      evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_natLit, evalExpr_natEq,
      hd0, decide_true, ↓reduceIte, Computability.degSize_def, Computability.bitLen_zero,
      Nat.card_eq_fintype_card, zero_add, one_mul, max_self]
    omega

/-- Full semantic and modular-composition-parametric bit-cost specification for
`randomizedDDFProg.body` when `1 ≤ w.natDegree`. -/
theorem rddfBodyProg_eval_and_cost {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w) (hdw1 : 1 ≤ w.natDegree)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod)
    {P H_deg : ℕ} (hP : R.prod ≤ P) (hH1 : 1 ≤ H_deg)
    (hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
      ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg)
    (allCoins : List Bool) :
    let dw := w.natDegree
    let rLen := R.length
    let L0 := rddfL0 dw
    let B_small := rddfBSmall dw
    let k_block := rddfKBlock rLen
    let trialCoins := rddfTrialCoins rLen
    let T_trials := rddfTTrials dw rLen
    let nodeCoins := rddfNodeCoins dw rLen
    let roundCoins := rddfRoundCoins dw rLen
    let D_max := rddfDMax dw rLen
    let wstInit := rddfPushSem B_small w R ([], [])
    let stFin := Computability.natIterVal D_max (wstInit, allCoins)
      (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins s)
    let bW := Computability.bitLen (2 * dw + rLen + 16)
    let bP := Computability.bitLen (P + 2)
    let bbP := Computability.bitLen bP
    let qB := Computability.bitLen (Fintype.card F)
    RddfDetStateValid w R B_small stFin.1 ∧
      randomizedDDFProg.body.eval F ((w, R), allCoins) =
        (scatterAll dw stFin.1.2).map List.prod ∧
      (∀ p ∈ randomizedDDFProg.body.eval F ((w, R), allCoins), p.natDegree ≤ dw) ∧
      (stFin.1.1 = [] → (stFin.1.2.map List.prod).prod = w →
        randomizedDDFProg.body.eval F ((w, R), allCoins) = distinctDegreeFactors w) ∧
      randomizedDDFProg.body.bitCost F mc ((w, R), allCoins) ≤
        800000000 * dw * bW ^ 8 *
          (H_deg + (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 + bW ^ 3 * qB ^ 2) := by
  intro dw rLen L0 B_small k_block trialCoins T_trials nodeCoins roundCoins D_max wstInit stFin
    bW bP bbP qB
  have hto : Computability.AlgType.toSem (R := F)
      (t := .prod (.prod .poly (.list .nat)) (.list .bool)) ((w, R), allCoins) =
      ((w, R.map ULift.up), allCoins.map ULift.up) := rfl
  have hL0_2 : 2 ≤ L0 := rddfL0_ge_two dw
  have hB1 : 1 ≤ B_small := by change 1 ≤ 16 * L0 * L0; nlinarith only [hL0_2]
  have hpar := rddfParamsProg_spec mc w R
  have hpar_ev : Computability.evalExpr F (rddfParamsProg.expr (w, R.map ULift.up)) =
      (Computability.AlgType.toSem (R := F) (t := RddfParamsTy)) (rddfParamsVal dw rLen) := by
    have h := evalExpr_prog rddfParamsProg (R := F)
      (β := (ℕ × ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))) (w, R)
    exact h.trans (congrArg (Computability.AlgType.toSem (R := F) (t := RddfParamsTy)) hpar.1)
  have hpar_c : Computability.bitCostExpr F mc (rddfParamsProg.expr (w, R.map ULift.up)) =
      rddfParamsProg.bitCost F mc (w, R) :=
    bitCostExpr_prog mc rddfParamsProg (R := F) (w, R)
  obtain ⟨hpush0_ev, hp0_act, hp0_lvs, hp0_deg, hp0_len, _, hp0_c⟩ :=
    rddfPushExpr_spec mc hR_prime hP hH1 hHQ hB1 hw_mon hw_sq le_rfl
      (List.Subperm.refl R) hw_dvd (wst := ([], [])) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  rw [show rddfPushSem B_small w R ([], []) = wstInit from rfl]
    at hpush0_ev hp0_act hp0_lvs hp0_deg hp0_len
  have hinit_valid : RddfDetStateValid w R B_small wstInit := by
    refine ⟨hp0_act, hp0_lvs, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil, add_zero] at hp0_deg; exact hp0_deg.le
    · simp only [List.length_nil, zero_add] at hp0_len; exact hp0_len
  set bW0 := Computability.bitLen (2 * dw + 2)
  set bR0 := Computability.bitLen (rLen + 2)
  set Core0 := H_deg + bW0 ^ 3 * qB ^ 2 + bR0 ^ 3 * bP * bbP ^ 2
  set U_trial0 := H_deg + 800 * (rLen + bP + 1) * bR0 ^ 3 * bbP ^ 2 + 32 * bW0 ^ 2 * qB ^ 2
  set stepR_c := dw * (80 * (bW0 + bR0) * U_trial0 + 16000 * B_small ^ 3 * Core0)
  let rSeq : ℕ → (List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) × List Bool := fun t ↦
    Computability.natIterVal t (wstInit, allCoins)
      (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins s)
  have hr_iter := Computability.natIter_invariant_and_bitCost_le
    (s := .prod RddfWorkStateTy (.list .bool)) F mc D_max stepR_c
    (wstInit, allCoins.map ULift.up)
    (rddfRoundStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
      (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
      (ULift.up roundCoins) (ULift.up 0) (ULift.up 1) (ULift.up 8))
    (fun t stU ↦ stU = ((rSeq t).1, (rSeq t).2.map ULift.up) ∧
      RddfDetStateValid w R B_small (rSeq t).1)
    ⟨rfl, hinit_valid⟩
    (fun t _ stU ⟨hst_eq, hv⟩ ↦ by
      subst hst_eq
      obtain ⟨hev_t, hv_t, hc_t⟩ :=
        rddfRoundStepExpr_spec mc hdw1 hR_prime hP hH1 hHQ (rSeq t) hv t
      exact ⟨⟨hev_t, hv_t⟩, hc_t⟩)
  have hfin_valid : RddfDetStateValid w R B_small stFin.1 := hr_iter.1.2
  have hcnt : stFin.1.2.length ≤ dw := hfin_valid.2.2.2
  have hdeg_sum : (stFin.1.2.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum ≤ dw :=
    (Nat.le_add_left _ _).trans hfin_valid.2.2.1
  have hlen_sum : (stFin.1.2.map List.length).sum ≤ dw := by
    have heq_map : stFin.1.2.map List.length =
        stFin.1.2.map fun fs ↦ (fs.map Polynomial.natDegree).sum := by
      refine List.map_congr_left fun fs hfs ↦ ?_
      exact (rddfDetLeaf_props (hfin_valid.2.1 fs hfs)).2.1.symm
    rwa [heq_map]
  have hbg := bucketGroupProg_spec mc stFin.1.2 hdw1 hcnt hlen_sum hdeg_sum
  have hto_bg_gen : ∀ xs : List (List F[X]),
      Computability.AlgType.toSem (R := F)
        (t := .prod (.list (.list .poly)) .nat) (xs, dw) =
      (xs, ULift.up dw) :=
    fun xs ↦ Prod.ext (toSem_list_list_poly xs).1 rfl
  have hto_bg := hto_bg_gen stFin.1.2
  have hbg_ev : Computability.evalExpr F (bucketGroupProg.expr (stFin.1.2, ULift.up dw)) =
      (scatterAll dw stFin.1.2).map List.prod := by
    have h := evalExpr_prog bucketGroupProg (R := F) (β := List F[X]) (stFin.1.2, dw)
    rw [hto_bg, (toSem_list_poly _).1] at h
    exact h.trans hbg.1
  have hbg_c : Computability.bitCostExpr F mc (bucketGroupProg.expr (stFin.1.2, ULift.up dw)) =
      bucketGroupProg.bitCost F mc (stFin.1.2, dw) := by
    have hc := bitCostExpr_prog mc bucketGroupProg (R := F) (stFin.1.2, dw)
    rwa [hto_bg] at hc
  have hto_par : (Computability.AlgType.toSem (R := F) (t := RddfParamsTy))
      (rddfParamsVal dw rLen) =
      ((ULift.up B_small, ULift.up (4 * L0)),
       ((ULift.up k_block, ULift.up trialCoins),
        ((ULift.up T_trials, ULift.up nodeCoins),
         (ULift.up roundCoins, ULift.up D_max)))) := rfl
  have hdw_ne : decide (w.natDegree = 0) = false := decide_eq_false (Nat.ne_of_gt hdw1)
  have hfin_ev : Computability.evalExpr F
      (.natIter (s := .prod RddfWorkStateTy (.list .bool))
        (ULift.up D_max) (wstInit, allCoins.map ULift.up)
        (rddfRoundStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
          (ULift.up roundCoins) (ULift.up 0) (ULift.up 1) (ULift.up 8))) =
      (stFin.1, stFin.2.map ULift.up) :=
    hr_iter.1.1
  have hpar_ev' : Computability.evalExpr F (rddfParamsProg.expr (w, R.map ULift.up)) =
      ((ULift.up B_small, ULift.up (4 * L0)),
       ((ULift.up k_block, ULift.up trialCoins),
        ((ULift.up T_trials, ULift.up nodeCoins),
         (ULift.up roundCoins, ULift.up D_max)))) :=
    hpar_ev.trans hto_par
  have hbody_ev : randomizedDDFProg.body.eval F ((w, R), allCoins) =
      (scatterAll dw stFin.1.2).map List.prod := by
    rw [show randomizedDDFProg.body = rddfBodyProg from rfl, algProg_eval_eq, hto,
      (toSem_list_poly _).2]
    dsimp only [rddfBodyProg]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_polyDeg, evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natEq]
    dsimp -zetaDelta only
    rw [evalExpr_ite]
    dsimp -zetaDelta only
    rw [hdw_ne]
    simp -zetaDelta only [Bool.false_eq_true, ↓reduceIte]
    rw [evalExpr_letBind, hpar_ev']
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_fst,
      evalExpr_letBind, evalExpr_snd, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_nil,
      evalExpr_letBind, evalExpr_pair]
    dsimp -zetaDelta only
    rw [evalExpr_letBind, hpush0_ev, evalExpr_letBind, evalExpr_pair, evalExpr_letBind, hfin_ev,
      evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_pair]
    dsimp -zetaDelta only
    rw [show (ULift.up w.natDegree : ULift.{u} ℕ) = ULift.up dw from rfl]
    exact hbg_ev
  refine ⟨hfin_valid, hbody_ev, ?_, ?_, ?_⟩
  · rw [hbody_ev]
    intro p hp
    rcases List.mem_map.mp hp with ⟨bk, hbk, rfl⟩
    have hfs_le : ∀ fs ∈ stFin.1.2, fs.length ≤ dw := fun fs hfs ↦
      (List.le_sum_of_mem (List.mem_map_of_mem hfs)).trans hlen_sum
    have hsc := (scatterAll_props dw stFin.1.2 hfs_le).2.2.2
    calc bk.prod.natDegree
        ≤ (bk.map Polynomial.natDegree).sum := Polynomial.natDegree_list_prod_le bk
      _ ≤ ((scatterAll dw stFin.1.2).map fun b ↦ (b.map Polynomial.natDegree).sum).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hbk)
      _ = (stFin.1.2.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum := hsc
      _ ≤ dw := hdeg_sum
  · intro _ hprod_w
    rw [hbody_ev]
    set leaves := stFin.1.2.map List.prod
    have hlvs_eq : stFin.1.2 = leaves.map distinctDegreeFactors := by
      dsimp only [leaves]
      rw [List.map_map]
      conv_lhs => rw [← List.map_id stFin.1.2]
      refine List.map_congr_left fun fs hfs ↦ ?_
      exact (rddfDetLeaf_props (hfin_valid.2.1 fs hfs)).2.2.2.2.symm
    have hlvs_mon : ∀ g ∈ leaves, g.Monic := by
      intro g hg; rcases List.mem_map.mp hg with ⟨fs, hfs, rfl⟩
      exact (rddfDetLeaf_props (hfin_valid.2.1 fs hfs)).2.2.1
    rw [hlvs_eq]
    exact bucketGroup_scatter_ddf hw_sq hlvs_mon hprod_w
  · rw [show randomizedDDFProg.body = rddfBodyProg from rfl, algProg_bitCost_eq, hto]
    dsimp only [rddfBodyProg]
    have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
    rw [bitCostExpr_letBind, evalExpr_fst, bitCostExpr_letBind, evalExpr_snd,
      bitCostExpr_letBind, evalExpr_fst, bitCostExpr_letBind, evalExpr_snd,
      bitCostExpr_letBind, evalExpr_polyDeg, bitCostExpr_letBind, evalExpr_natLit,
      bitCostExpr_letBind, evalExpr_natEq]
    dsimp -zetaDelta only
    rw [bitCostExpr_ite]
    dsimp -zetaDelta only
    rw [hdw_ne]
    simp -zetaDelta only [Bool.false_eq_true, ↓reduceIte]
    rw [bitCostExpr_letBind, hpar_c, hpar_ev']
    rw [bitCostExpr_letBind, evalExpr_fst, bitCostExpr_letBind, evalExpr_fst,
      bitCostExpr_letBind, evalExpr_snd, bitCostExpr_letBind, evalExpr_snd,
      bitCostExpr_letBind, evalExpr_fst, bitCostExpr_letBind, evalExpr_fst,
      bitCostExpr_letBind, evalExpr_snd, bitCostExpr_letBind, evalExpr_snd,
      bitCostExpr_letBind, evalExpr_fst, bitCostExpr_letBind, evalExpr_fst,
      bitCostExpr_letBind, evalExpr_snd, bitCostExpr_letBind, evalExpr_snd,
      bitCostExpr_letBind, evalExpr_fst, bitCostExpr_letBind, evalExpr_snd,
      bitCostExpr_letBind, evalExpr_natLit, bitCostExpr_letBind, evalExpr_natLit,
      bitCostExpr_letBind, evalExpr_nil, bitCostExpr_letBind, evalExpr_nil,
      bitCostExpr_letBind, evalExpr_pair]
    dsimp -zetaDelta only
    rw [bitCostExpr_letBind, hpush0_ev, bitCostExpr_letBind, evalExpr_pair,
      bitCostExpr_letBind, hfin_ev, bitCostExpr_letBind, evalExpr_fst,
      bitCostExpr_letBind, evalExpr_snd, bitCostExpr_letBind, evalExpr_pair]
    dsimp -zetaDelta only
    rw [show (ULift.up w.natDegree : ULift.{u} ℕ) = ULift.up dw from rfl, hbg_c]
    simp -zetaDelta only [bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
      bitCostExpr_natLit, bitCostExpr_natEq, bitCostExpr_nil, bitCostExpr_pair,
      hcard_q, Computability.degSize_def, Computability.bitLen_zero, Computability.bitLen_one]
    have hr_c : Computability.bitCostExpr F mc
        (.natIter (s := .prod RddfWorkStateTy (.list .bool))
          (ULift.up D_max) (wstInit, allCoins.map ULift.up)
          (rddfRoundStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
            (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
            (ULift.up roundCoins) (ULift.up 0) (ULift.up 1) (ULift.up 8))) ≤
        1 + D_max * (1 + stepR_c) := hr_iter.2
    have hp0_c' : Computability.bitCostExpr F mc
        (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) w (R.map ULift.up) ([], [])) ≤
        2600 * (dw + 1) * B_small ^ 3 * Core0 + Computability.bitLen B_small + 30 := hp0_c
    have hbg_c' : bucketGroupProg.bitCost F mc (stFin.1.2, dw) ≤
        2050 * dw * (Computability.bitLen (2 * dw + 1)) ^ 3 * qB ^ 2 := hbg.2
    have hpar_c' : rddfParamsProg.bitCost F mc (w, R) ≤
        700 * (dw + 4) * bW ^ 4 * qB := hpar.2
    generalize Computability.bitCostExpr F mc
      (.natIter (s := .prod RddfWorkStateTy (.list .bool))
        (ULift.up D_max) (wstInit, allCoins.map ULift.up)
        (rddfRoundStepExpr (ULift.up B_small) (ULift.up (4 * L0)) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up T_trials) (ULift.up nodeCoins)
          (ULift.up roundCoins) (ULift.up 0) (ULift.up 1) (ULift.up 8))) = c_iter at hr_c ⊢
    generalize Computability.bitCostExpr F mc
      (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) w (R.map ULift.up) ([], [])) =
      c_push at hp0_c' ⊢
    generalize bucketGroupProg.bitCost F mc (stFin.1.2, dw) = c_bg at hbg_c' ⊢
    generalize rddfParamsProg.bitCost F mc (w, R) = c_par at hpar_c' ⊢
    simp only [show w.natDegree = dw from rfl] at hdw1 ⊢
    have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
    clear * - hdw1 hP hH1 hL0_2 hB1 hqB1 hr_c hp0_c' hbg_c' hpar_c'
    -- Bound every component in terms of `V := H_deg + (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 + bW ^ 3 *
    -- qB ^ 2`
    set V := H_deg + (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 + bW ^ 3 * qB ^ 2
    have hV_eq : V = H_deg + (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 + bW ^ 3 * qB ^ 2 := rfl
    have hCore0_eq : Core0 = H_deg + bW0 ^ 3 * qB ^ 2 + bR0 ^ 3 * bP * bbP ^ 2 := rfl
    have hUt0_eq :
        U_trial0 = H_deg + 800 * (rLen + bP + 1) * bR0 ^ 3 * bbP ^ 2 + 32 * bW0 ^ 2 * qB ^ 2 :=
      rfl
    have hbW5 : 5 ≤ bW :=
      (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
    have hbP1 : 1 ≤ bP := Computability.bitLen_pos _
    have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
    have hbW0_le : bW0 ≤ bW := Computability.bitLen_mono (by omega)
    have hbR0_le : bR0 ≤ bW := Computability.bitLen_mono (by omega)
    have hL0_le : L0 ≤ bW := by
      dsimp only [L0, bW]; rw [rddfL0_eq, rddfN0_eq]
      exact Computability.bitLen_mono (by split_ifs <;> omega)
    have hBs_le : B_small ≤ 16 * bW ^ 2 := by
      change 16 * L0 * L0 ≤ 16 * bW ^ 2
      calc 16 * L0 * L0 ≤ 16 * bW * bW :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 hL0_le) hL0_le
        _ = 16 * bW ^ 2 := by ring
    have hBs3_le : B_small ^ 3 ≤ 4096 * bW ^ 6 := by
      calc B_small ^ 3 ≤ (16 * bW ^ 2) ^ 3 := Nat.pow_le_pow_left hBs_le 3
        _ = 4096 * bW ^ 6 := by ring
    have hDm_le : D_max ≤ 10 * bW ^ 2 := by
      change 8 * L0 * bR0 + 8 * L0 ≤ 10 * bW ^ 2
      have h1 : 8 * L0 * bR0 ≤ 8 * bW ^ 2 := by
        calc 8 * L0 * bR0 ≤ 8 * bW * bW := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hL0_le) hbR0_le
          _ = 8 * bW ^ 2 := by ring
      have h2 : 8 * L0 ≤ 2 * bW ^ 2 := by nlinarith only [hL0_le, hbW5]
      omega
    have hCore_le : Core0 ≤ V := by
      rw [hCore0_eq, hV_eq]
      have h1 : bW0 ^ 3 * qB ^ 2 ≤ bW ^ 3 * qB ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbW0_le 3)
      have h2 : bR0 ^ 3 * bP * bbP ^ 2 ≤ (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 := by
        calc bR0 ^ 3 * bP * bbP ^ 2 = bP * bR0 ^ 3 * bbP ^ 2 := by ring
          _ ≤ (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hbR0_le 3))
      omega
    have hUt_le : U_trial0 ≤ 800 * V := by
      rw [hUt0_eq, hV_eq]
      have h1 : 800 * (rLen + bP + 1) * bR0 ^ 3 * bbP ^ 2 ≤
          800 * ((rLen + bP + 1) * bW ^ 3 * bbP ^ 2) := by
        calc 800 * (rLen + bP + 1) * bR0 ^ 3 * bbP ^ 2
            = 800 * ((rLen + bP + 1) * bR0 ^ 3 * bbP ^ 2) := by ring
          _ ≤ 800 * ((rLen + bP + 1) * bW ^ 3 * bbP ^ 2) :=
              Nat.mul_le_mul_left 800
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbR0_le 3)))
      have h2 : 32 * bW0 ^ 2 * qB ^ 2 ≤ 800 * (bW ^ 3 * qB ^ 2) := by
        calc 32 * bW0 ^ 2 * qB ^ 2 ≤ 800 * (bW0 ^ 2 * qB ^ 2) := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ ≤ 800 * (bW ^ 3 * qB ^ 2) :=
              Nat.mul_le_mul_left 800 (Nat.mul_le_mul_right _
                ((Nat.pow_le_pow_left hbW0_le 2).trans
                  (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))))
      have hrw : 800 * (H_deg + (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 + bW ^ 3 * qB ^ 2) =
          800 * H_deg + 800 * ((rLen + bP + 1) * bW ^ 3 * bbP ^ 2) +
            800 * (bW ^ 3 * qB ^ 2) := by ring
      linarith only [h1, h2, hrw]
    have hstep_le : stepR_c ≤ dw * (65664000 * bW ^ 6 * V) := by
      dsimp only [stepR_c]
      refine Nat.mul_le_mul_left dw ?_
      have h1 : 80 * (bW0 + bR0) * U_trial0 ≤ 128000 * bW ^ 6 * V := by
        have hb5 : bW ≤ bW ^ 6 := Nat.le_self_pow (by decide) bW
        calc 80 * (bW0 + bR0) * U_trial0
            ≤ 80 * (2 * bW) * (800 * V) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 80 (by omega)) hUt_le
          _ = 128000 * bW * V := by ring
          _ ≤ 128000 * bW ^ 6 * V :=
              Nat.mul_le_mul_right V (Nat.mul_le_mul_left 128000 hb5)
      have h2 : 16000 * B_small ^ 3 * Core0 ≤ 65536000 * bW ^ 6 * V := by
        calc 16000 * B_small ^ 3 * Core0
            ≤ 16000 * (4096 * bW ^ 6) * V :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16000 hBs3_le) hCore_le
          _ = 65536000 * bW ^ 6 * V := by ring
      exact (Nat.add_le_add h1 h2).trans_eq (by ring)
    have hV1 : 1 ≤ V := by rw [hV_eq]; omega
    have hbW8_1 : 1 ≤ bW ^ 8 := Nat.one_le_pow 8 bW (by omega)
    have hiter_ub : c_iter ≤ 660000000 * dw * bW ^ 8 * V := by
      have h1 : 1 + stepR_c ≤ dw * (65664001 * bW ^ 6 * V) := by
        have hpos : 1 ≤ dw * (bW ^ 6 * V) :=
          Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
        have hrw : dw * (65664001 * bW ^ 6 * V) =
            dw * (65664000 * bW ^ 6 * V) + dw * (bW ^ 6 * V) := by ring
        linarith only [hstep_le, hpos, hrw]
      calc c_iter ≤ 1 + D_max * (1 + stepR_c) := hr_c
        _ ≤ 1 + (10 * bW ^ 2) * (dw * (65664001 * bW ^ 6 * V)) :=
            Nat.add_le_add_left (Nat.mul_le_mul hDm_le h1) 1
        _ = 1 + 656640010 * dw * bW ^ 8 * V := by ring
        _ ≤ 660000000 * dw * bW ^ 8 * V := by
            have hpos : 1 ≤ dw * bW ^ 8 * V :=
              Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
            have hrw : 660000000 * dw * bW ^ 8 * V =
                656640010 * (dw * bW ^ 8 * V) + 3359990 * (dw * bW ^ 8 * V) := by ring
            have hrw0 : 656640010 * dw * bW ^ 8 * V = 656640010 * (dw * bW ^ 8 * V) := by ring
            linarith only [hpos, hrw, hrw0]
    have hpush_ub : c_push ≤ 22000000 * dw * bW ^ 8 * V := by
      have hbl_B : Computability.bitLen B_small + 30 ≤ 17 * bW ^ 2 + 31 := by
        have := (bitLen_le_self hB1).trans hBs_le
        omega
      have hmain : 2600 * (dw + 1) * B_small ^ 3 * Core0 ≤ 21299200 * dw * bW ^ 6 * V := by
        calc 2600 * (dw + 1) * B_small ^ 3 * Core0
            ≤ 2600 * (2 * dw) * (4096 * bW ^ 6) * V :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2600 (by omega)) hBs3_le)
                hCore_le
          _ = 21299200 * dw * bW ^ 6 * V := by ring
      have hb6_8 : 21299200 * dw * bW ^ 6 * V ≤ 21299200 * (dw * bW ^ 8 * V) := by
        calc 21299200 * dw * bW ^ 6 * V = 21299200 * (dw * bW ^ 6 * V) := by ring
          _ ≤ 21299200 * (dw * bW ^ 8 * V) :=
              Nat.mul_le_mul_left 21299200 (Nat.mul_le_mul_right V
                (Nat.mul_le_mul_left dw (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 8))))
      have hb2_8 : 17 * bW ^ 2 + 31 ≤ 50 * (dw * bW ^ 8 * V) := by
        have hb2 : bW ^ 2 ≤ dw * bW ^ 8 * V := by
          calc bW ^ 2 = 1 * bW ^ 2 * 1 := by ring
            _ ≤ dw * bW ^ 8 * V :=
                Nat.mul_le_mul
                  (Nat.mul_le_mul hdw1 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8))) hV1
        have h1 : 1 ≤ dw * bW ^ 8 * V :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        linarith only [hb2, h1]
      have hrw22 : 22000000 * dw * bW ^ 8 * V = 22000000 * (dw * bW ^ 8 * V) := by ring
      linarith only [hp0_c', hbl_B, hmain, hb6_8, hb2_8, hrw22]
    have hbg_ub : c_bg ≤ 2050 * dw * bW ^ 8 * V := by
      have hb1 : (Computability.bitLen (2 * dw + 1)) ^ 3 ≤ bW ^ 8 :=
        (Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 3).trans
          (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 8))
      have hqV : qB ^ 2 ≤ V := by
        have : 1 * qB ^ 2 ≤ bW ^ 3 * qB ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.one_le_pow 3 bW (by omega))
        rw [hV_eq]; omega
      calc c_bg
          ≤ 2050 * dw * (Computability.bitLen (2 * dw + 1)) ^ 3 * qB ^ 2 := hbg_c'
        _ ≤ 2050 * dw * bW ^ 8 * V :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (2050 * dw) hb1) hqV
    have hqV : qB ≤ V := by
      have : qB ≤ bW ^ 3 * qB ^ 2 :=
        (Nat.le_self_pow (by decide) qB).trans
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
      rw [hV_eq]; omega
    have hpar_ub : c_par ≤ 3500 * dw * bW ^ 8 * V := by
      have hdw4 : dw + 4 ≤ 5 * dw := by omega
      calc c_par
          ≤ 700 * (5 * dw) * bW ^ 4 * V :=
            hpar_c'.trans (Nat.mul_le_mul
              (Nat.mul_le_mul_right (bW ^ 4) (Nat.mul_le_mul_left 700 hdw4)) hqV)
        _ = 3500 * (dw * bW ^ 4 * V) := by ring
        _ ≤ 3500 * (dw * bW ^ 8 * V) :=
            Nat.mul_le_mul_left 3500
              (Nat.mul_le_mul_right V
                (Nat.mul_le_mul_left dw (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 8))))
        _ = 3500 * dw * bW ^ 8 * V := by ring
    have hover_ub : (dw + 1) * qB + max (Computability.bitLen dw) 1 +
        Computability.bitLen 8 + 40 ≤ 100 * dw * bW ^ 8 * V := by
      have hbl8 : Computability.bitLen 8 = 4 := by decide
      have hm_dw : max (Computability.bitLen dw) 1 ≤ bW ^ 8 :=
        (max_le (Computability.bitLen_mono (by omega)) (by omega)).trans
          (Nat.le_self_pow (by decide) bW)
      have hdq : (dw + 1) * qB ≤ 2 * (dw * bW ^ 8 * V) := by
        calc (dw + 1) * qB ≤ (2 * dw) * V := Nat.mul_le_mul (by omega) hqV
          _ = 2 * (dw * 1 * V) := by ring
          _ ≤ 2 * (dw * bW ^ 8 * V) :=
              Nat.mul_le_mul_left 2
                (Nat.mul_le_mul_right V (Nat.mul_le_mul_left dw hbW8_1))
      have hb_dV : bW ^ 8 ≤ dw * bW ^ 8 * V := by
        calc bW ^ 8 = 1 * bW ^ 8 * 1 := by ring
          _ ≤ dw * bW ^ 8 * V := Nat.mul_le_mul (Nat.mul_le_mul_right _ hdw1) hV1
      have h1 : 1 ≤ dw * bW ^ 8 * V :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hrw100 : 100 * dw * bW ^ 8 * V = 100 * (dw * bW ^ 8 * V) := by ring
      linarith only [hbl8, hm_dw, hdq, hb_dV, h1, hrw100]
    change _ ≤ 800000000 * dw * bW ^ 8 * V
    have hbl8 : Computability.bitLen 8 = 4 := by decide
    rw [hbl8] at hover_ub ⊢
    generalize max (Computability.bitLen dw) 1 = m_dw at hover_ub ⊢
    generalize (dw + 1) * qB = c_dq at hover_ub ⊢
    simp only [mul_assoc] at hiter_ub hpush_ub hbg_ub hpar_ub hover_ub ⊢
    generalize dw * (bW ^ 8 * V) = M_tot at hiter_ub hpush_ub hbg_ub hpar_ub hover_ub ⊢
    simp only [← add_assoc] at hover_ub ⊢
    clear * - hiter_ub hpush_ub hbg_ub hpar_ub hover_ub
    omega

end RandomizedDDFOuter

end Papers.arxiv_2511_10851
