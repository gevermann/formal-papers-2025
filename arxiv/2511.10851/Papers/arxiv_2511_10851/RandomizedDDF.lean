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

public import Papers.arxiv_2511_10851.FisherYatesDDF

/-!
# Randomized Distinct-Degree Factorization Core Program & Trial Invariants (Theorem 4.8)

This module defines `randomizedDDFProg` for Theorem 4.8 (`\label{thm:randomized-DD}`,
`distinct_degree_factor.tex` lines 355–379) of Chris Umans and Siki Wang, `arXiv:2511.10851`,
together with parameter specifications, deterministic worklist invariants, base-case push
specifications (`rddfPushExpr_spec`), and single-trial / node-trial invariants
(`rddfTrialStepExpr_spec`, `rddfNodeTrialsSem_props`), proved under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

section RandomizedDDF

/-- Effective degree parameter `max 2 dw` for `randomizedDDFProg`. -/
@[expose] def rddfN0 (dw : ℕ) : ℕ := if dw < 2 then 2 else dw

/-- Binary bit-length `bitLen (max 2 dw)` (`≥ 2`). -/
@[expose] def rddfL0 (dw : ℕ) : ℕ := Computability.bitLen (rddfN0 dw)

/-- Base-case prime-list threshold `16 * L₀ ^ 2` below which `ddfSmallRProg` is invoked. -/
@[expose] def rddfBSmall (dw : ℕ) : ℕ := 16 * rddfL0 dw * rddfL0 dw

/-- Fair-coin index-draw block size `2 * bitLen |R| + 4`. -/
@[expose] def rddfKBlock (rLen : ℕ) : ℕ := 2 * Computability.bitLen rLen + 4

/-- Coin budget per trial `|R| * (2 * bitLen |R| + 4)`. -/
@[expose] def rddfTrialCoins (rLen : ℕ) : ℕ := rLen * rddfKBlock rLen

/-- Trials per active node `6 * (3 * L₀ + bitLen (|R| + 2) + 8)`. -/
@[expose] def rddfTTrials (dw rLen : ℕ) : ℕ :=
  6 * (3 * rddfL0 dw + Computability.bitLen (rLen + 2) + 8)

/-- Coin budget per active node `T_trials * trialCoins`. -/
@[expose] def rddfNodeCoins (dw rLen : ℕ) : ℕ := rddfTTrials dw rLen * rddfTrialCoins rLen

/-- Coin budget per BFS round `dw * nodeCoins`. -/
@[expose] def rddfRoundCoins (dw rLen : ℕ) : ℕ := dw * rddfNodeCoins dw rLen

/-- Maximum number of BFS rounds `8 * L₀ * bitLen (|R| + 2) + 8 * L₀`. -/
@[expose] def rddfDMax (dw rLen : ℕ) : ℕ :=
  8 * rddfL0 dw * Computability.bitLen (rLen + 2) + 8 * rddfL0 dw

/-- Total pre-allocated fair coins for `randomizedDDFProg` on `(w, R)`. -/
@[expose] def rddfTotalCoins (dw rLen : ℕ) : ℕ :=
  if dw = 0 then 0 else rddfDMax dw rLen * rddfRoundCoins dw rLen

lemma rddfN0_eq (dw : ℕ) : rddfN0 dw = if dw < 2 then 2 else dw := rfl
lemma rddfL0_eq (dw : ℕ) : rddfL0 dw = Computability.bitLen (rddfN0 dw) := rfl
lemma rddfBSmall_eq (dw : ℕ) : rddfBSmall dw = 16 * rddfL0 dw * rddfL0 dw := rfl
lemma rddfKBlock_eq (rLen : ℕ) : rddfKBlock rLen = 2 * Computability.bitLen rLen + 4 := rfl
lemma rddfTrialCoins_eq (rLen : ℕ) : rddfTrialCoins rLen = rLen * rddfKBlock rLen := rfl
lemma rddfTTrials_eq (dw rLen : ℕ) :
    rddfTTrials dw rLen = 6 * (3 * rddfL0 dw + Computability.bitLen (rLen + 2) + 8) := rfl
lemma rddfNodeCoins_eq (dw rLen : ℕ) :
    rddfNodeCoins dw rLen = rddfTTrials dw rLen * rddfTrialCoins rLen := rfl
lemma rddfRoundCoins_eq (dw rLen : ℕ) :
    rddfRoundCoins dw rLen = dw * rddfNodeCoins dw rLen := rfl
lemma rddfDMax_eq (dw rLen : ℕ) :
    rddfDMax dw rLen = 8 * rddfL0 dw * Computability.bitLen (rLen + 2) + 8 * rddfL0 dw := rfl
lemma rddfTotalCoins_eq (dw rLen : ℕ) :
    rddfTotalCoins dw rLen = if dw = 0 then 0 else rddfDMax dw rLen * rddfRoundCoins dw rLen :=
  rfl

/-- Value type of `(activeNodes, resolvedLeafDdfs)` in `randomizedDDFProg`. -/
abbrev RddfWorkStateTy : Computability.ValTy :=
  .prod (.list SmallRNodeTy) (.list (.list .poly))

/-- Value type of the 8 integer parameters computed once by `rddfParamsProg`. -/
abbrev RddfParamsTy : Computability.ValTy :=
  .prod (.prod .nat .nat)
    (.prod (.prod .nat .nat) (.prod (.prod .nat .nat) (.prod .nat .nat)))

/-- Tuple of the 8 integer parameters for `randomizedDDFProg` on `(dw, rLen)`. -/
@[expose] def rddfParamsVal (dw rLen : ℕ) : (ℕ × ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  ((rddfBSmall dw, 4 * rddfL0 dw),
    ((rddfKBlock rLen, rddfTrialCoins rLen),
      ((rddfTTrials dw rLen, rddfNodeCoins dw rLen),
        (rddfRoundCoins dw rLen, rddfDMax dw rLen))))

/-- Semantic helper pushing or base-case-resolving `(u, S)` in `randomizedDDFProg`. -/
def rddfPushSem {F : Type u} [Field F] (B_small : ℕ)
    (u : F[X]) (S : List ℕ)
    (st : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) :
    List (F[X] × List (ULift.{u} ℕ)) × List (List F[X]) :=
  if u.natDegree = 0 then st
  else if u.natDegree = 1 then (st.1, [u] :: st.2)
  else if S.length < B_small then (st.1, ddfSmallRProg.eval F (u, S) :: st.2)
  else ((u, S.map ULift.up) :: st.1, st.2)

lemma rddfPushSem_eq {F : Type u} [Field F] (B_small : ℕ)
    (u : F[X]) (S : List ℕ)
    (st : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) :
    rddfPushSem B_small u S st =
      if u.natDegree = 0 then st
      else if u.natDegree = 1 then (st.1, [u] :: st.2)
      else if S.length < B_small then (st.1, ddfSmallRProg.eval F (u, S) :: st.2)
      else ((u, S.map ULift.up) :: st.1, st.2) := by rfl

/-- `AlgExpr` implementation of `rddfPushSem`. -/
def rddfPushExpr {V : Computability.ValTy → Type u}
    (B_small z one : V .nat) (u : V .poly) (S : V (.list .nat))
    (st : V RddfWorkStateTy) : Computability.AlgExpr V RddfWorkStateTy :=
  .letBind (.fst st) fun act ↦
  .letBind (.snd st) fun lvs ↦
  .letBind (.polyDeg u) fun du ↦
  .letBind (.natEq du z) fun is0 ↦
  .ite is0 (.var st)
    (.letBind (.natEq du one) fun is1 ↦
     .ite is1
       (.letBind .nil fun empP ↦
        .letBind (.cons u empP) fun singU ↦
        .letBind (.cons singU lvs) fun lvs' ↦
        .pair act lvs')
       (.letBind (.listLength S) fun sLen ↦
        .letBind (.natLt sLen B_small) fun isSmall ↦
        .ite isSmall
          (.letBind (.pair u S) fun us ↦
           .letBind (ddfSmallRProg.expr us) fun ddf ↦
           .letBind (.cons ddf lvs) fun lvs' ↦
           .pair act lvs')
          (.letBind (.pair u S) fun nd ↦
           .letBind (.cons nd act) fun act' ↦
           .pair act' lvs)))

/-- Candidate pair `(w', S')` sampled in one Fisher–Yates trial on `(u, S)`. -/
def rddfTrialCand {F : Type u} [Field F] [Fintype F]
    (u : F[X]) (S : List ℕ) (L0 k_block : ℕ) (tc : List Bool) : F[X] × List ℕ :=
  let c'_S := S.length - S.length / (4 * L0)
  let S' := fisherYatesSample S c'_S k_block tc
  let P' := S'.prod
  let h := X ^ (Fintype.card F ^ P') %ₘ u
  let w' := Computability.monicGcd (h - X) u
  (w', S')

/-- Semantic one-trial transition for an active node `(u, S)` in `randomizedDDFProg`. -/
def rddfTrialStepSem {F : Type u} [Field F] [Fintype F]
    (u : F[X]) (S : List ℕ) (L0 k_block trialCoins : ℕ)
    (st : (Bool × (F[X] × List ℕ)) × List Bool) :
    (Bool × (F[X] × List ℕ)) × List Bool :=
  let found := st.1.1
  let best := st.1.2
  let remC := st.2
  let tc := remC.take trialCoins
  let remC' := remC.drop trialCoins
  if found then ((true, best), remC')
  else
    let cand := rddfTrialCand u S L0 k_block tc
    if u.natDegree ≤ 8 * cand.1.natDegree then ((true, cand), remC')
    else ((false, best), remC')

lemma rddfTrialStepSem_of_true {F : Type u} [Field F] [Fintype F]
    (u : F[X]) (S : List ℕ) (L0 k_block trialCoins : ℕ)
    (st : (Bool × (F[X] × List ℕ)) × List Bool) (h : st.1.1 = true) :
    rddfTrialStepSem u S L0 k_block trialCoins st =
      ((true, st.1.2), st.2.drop trialCoins) := by
  dsimp only [rddfTrialStepSem]; simp [h]

lemma rddfTrialStepSem_of_false {F : Type u} [Field F] [Fintype F]
    (u : F[X]) (S : List ℕ) (L0 k_block trialCoins : ℕ)
    (st : (Bool × (F[X] × List ℕ)) × List Bool) (h : st.1.1 = false) :
    rddfTrialStepSem u S L0 k_block trialCoins st =
      (let cand := rddfTrialCand u S L0 k_block (st.2.take trialCoins)
       if u.natDegree ≤ 8 * cand.1.natDegree then ((true, cand), st.2.drop trialCoins)
       else ((false, st.1.2), st.2.drop trialCoins)) := by
  dsimp only [rddfTrialStepSem]; simp [h]

/-- `AlgExpr` implementation of `rddfTrialStepSem`. -/
def rddfTrialStepExpr {V : Computability.ValTy → Type u}
    (u : V .poly) (S : V (.list .nat)) (c'_S k_block trialCoins eight : V .nat)
    (_j : V .nat)
    (st : V (.prod (.prod .bool SmallRNodeTy) (.list .bool))) :
    Computability.AlgExpr V (.prod (.prod .bool SmallRNodeTy) (.list .bool)) :=
  .letBind (.fst st) fun fb ↦
  .letBind (.fst fb) fun found ↦
  .letBind (.snd st) fun remC ↦
  .letBind (.listTake trialCoins remC) fun tc ↦
  .letBind (.listDrop trialCoins remC) fun remC' ↦
  .ite found
    (.pair fb remC')
    (.letBind (.pair c'_S k_block) fun ck ↦
     .letBind (.pair ck tc) fun cktc ↦
     .letBind (.pair S cktc) fun fyIn ↦
     .letBind (fisherYatesSampleProg.expr fyIn) fun S' ↦
     .letBind (balancedNatProdProg.expr S') fun P' ↦
     .letBind (.pair u P') fun uP ↦
     .letBind (highQPowerProg.expr uP) fun h ↦
     .letBind .polyX fun xP ↦
     .letBind (.polySub h xP) fun hx ↦
     .letBind (.polyMonicGcd hx u) fun w' ↦
     .letBind (.polyDeg u) fun du ↦
     .letBind (.polyDeg w') fun dw' ↦
     .letBind (.natMul eight dw') fun dw8 ↦
     .letBind (.natLe du dw8) fun ok ↦
     .ite ok
       (.letBind (.boolLit true) fun tB ↦
        .letBind (.pair w' S') fun cand ↦
        .letBind (.pair tB cand) fun fb' ↦
        .pair fb' remC')
       (.pair fb remC'))

/-- Parameter setup program computing `rddfParamsVal w.natDegree R.length`. -/
def rddfParamsProg :
    Computability.AlgProg.{u} (.prod .poly (.list .nat)) RddfParamsTy where
  expr inp :=
    .letBind (.fst inp) fun w ↦
    .letBind (.snd inp) fun R ↦
    .letBind (.polyDeg w) fun dw ↦
    .letBind (.natLit 1) fun one ↦
    .letBind (.natLit 2) fun two ↦
    .letBind (.natLit 3) fun three ↦
    .letBind (.natLit 4) fun four ↦
    .letBind (.natLit 6) fun six ↦
    .letBind (.natLit 8) fun eight ↦
    .letBind (.natLit 16) fun sixteen ↦
    .letBind (.natLt dw two) fun lt2 ↦
    .letBind (.ite lt2 (.var two) (.var dw)) fun n0 ↦
    .letBind (.natLog2 n0) fun logN0 ↦
    .letBind (.natAdd logN0 one) fun L0 ↦
    .letBind (.natMul sixteen L0) fun s16L ↦
    .letBind (.natMul s16L L0) fun B_small ↦
    .letBind (.natMul four L0) fun fourL0 ↦
    .letBind (.listLength R) fun rLen ↦
    .letBind (.natLog2 rLen) fun logRLen ↦
    .letBind (.natAdd logRLen one) fun br0 ↦
    .letBind (.natMul two br0) fun twoBr0 ↦
    .letBind (.natAdd twoBr0 four) fun k_block ↦
    .letBind (.natMul rLen k_block) fun trialCoins ↦
    .letBind (.natAdd rLen two) fun rLen2 ↦
    .letBind (.natLog2 rLen2) fun logRLen2 ↦
    .letBind (.natAdd logRLen2 one) fun bR ↦
    .letBind (.natMul three L0) fun threeL0 ↦
    .letBind (.natAdd threeL0 bR) fun s1 ↦
    .letBind (.natAdd s1 eight) fun mExp ↦
    .letBind (.natMul six mExp) fun T_trials ↦
    .letBind (.natMul T_trials trialCoins) fun nodeCoins ↦
    .letBind (.natMul dw nodeCoins) fun roundCoins ↦
    .letBind (.natMul eight L0) fun eightL0 ↦
    .letBind (.natMul eightL0 bR) fun kLeft ↦
    .letBind (.natAdd kLeft eightL0) fun D_max ↦
    .letBind (.pair B_small fourL0) fun p12 ↦
    .letBind (.pair k_block trialCoins) fun p34 ↦
    .letBind (.pair T_trials nodeCoins) fun p56 ↦
    .letBind (.pair roundCoins D_max) fun p78 ↦
    .letBind (.pair p56 p78) fun p58 ↦
    .letBind (.pair p34 p58) fun p38 ↦
    .pair p12 p38

/-- Coin-count program for `randomizedDDFProg`. -/
def rddfNumCoinsProg :
    Computability.AlgProg.{u} (.prod .poly (.list .nat)) .nat where
  expr inp :=
    .letBind (.fst inp) fun w ↦
    .letBind (.polyDeg w) fun dw ↦
    .letBind (.natLit 0) fun z ↦
    .letBind (.natEq dw z) fun is0 ↦
    .ite is0 (.var z)
      (.letBind (rddfParamsProg.expr inp) fun params ↦
       .letBind (.snd params) fun pRest1 ↦
       .letBind (.snd pRest1) fun pRest2 ↦
       .letBind (.snd pRest2) fun p78 ↦
       .letBind (.fst p78) fun roundCoins ↦
       .letBind (.snd p78) fun D_max ↦
       .natMul D_max roundCoins)

-- Basic parameter bounds

lemma rddfL0_ge_two (dw : ℕ) : 2 ≤ rddfL0 dw := by
  dsimp only [rddfL0, rddfN0]
  have h2 : 2 ≤ if dw < 2 then 2 else dw := by split_ifs <;> omega
  exact (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono h2

private lemma rddfParams_fi_le (dw rLen a b : ℕ)
    (ha : a ≤ (2 * dw + rLen + 16) ^ 8) (hb : b ≤ (2 * dw + rLen + 16) ^ 8) :
    Computability.fastIntOpCost a b ≤ 324 * (Computability.bitLen (2 * dw + rLen + 16)) ^ 2 := by
  set X0 := 2 * dw + rLen + 16
  set U := Computability.bitLen X0
  have hbl_M : Computability.bitLen (X0 ^ 8) ≤ 9 * U := by
    have hp := bitLen_pow_le X0 8
    have hU_pos : 1 ≤ U := Computability.bitLen_pos X0
    linarith
  refine (fastIntOpCost_le_of_le ha hb).trans ?_
  rw [Computability.fastIntOpCost_def, max_self]
  have hsq := sq_bitLen_le_four_mul (Computability.bitLen_pos (X0 ^ 8))
  calc Computability.bitLen (X0 ^ 8) * (Computability.bitLen (Computability.bitLen (X0 ^ 8))) ^ 2
      ≤ (9 * U) * (4 * (9 * U)) :=
        Nat.mul_le_mul hbl_M (hsq.trans (Nat.mul_le_mul_left 4 hbl_M))
    _ = 324 * U ^ 2 := by ring

private lemma rddfParams_pow_le (dw rLen k c : ℕ) (hk : k ≤ 6) (hc : c ≤ 64) :
    c * (2 * dw + rLen + 16) ^ k ≤ (2 * dw + rLen + 16) ^ 8 := by
  set X0 := 2 * dw + rLen + 16
  have hX0_ge : 16 ≤ X0 := Nat.le_add_left 16 (2 * dw + rLen)
  have hX2 : 64 ≤ X0 ^ 2 := by nlinarith
  calc c * X0 ^ k ≤ X0 ^ 2 * X0 ^ 6 :=
        Nat.mul_le_mul (hc.trans hX2) (Nat.pow_le_pow_right (by omega) hk)
    _ = X0 ^ 8 := by ring

private lemma rddfParams_x0_bounds (dw rLen : ℕ) :
    let X0 := 2 * dw + rLen + 16
    let U := Computability.bitLen X0
    rddfN0 dw ≤ X0 ∧ rddfL0 dw ≤ X0 ∧ Computability.bitLen rLen ≤ X0 ∧
      Computability.bitLen (rLen + 2) ≤ X0 ∧ rddfKBlock rLen ≤ 2 * X0 ∧
      rddfTrialCoins rLen ≤ 2 * X0 ^ 2 ∧
      3 * rddfL0 dw + Computability.bitLen (rLen + 2) + 8 ≤ 5 * X0 ∧
      rddfTTrials dw rLen ≤ 30 * X0 ∧ rddfNodeCoins dw rLen ≤ 60 * X0 ^ 3 ∧
      max (Computability.bitLen dw) (Computability.bitLen 2) ≤ U ∧
      max (Computability.bitLen (2 * Computability.bitLen rLen)) (Computability.bitLen 4) ≤ 2 * U ∧
      max (Computability.bitLen rLen) (Computability.bitLen 2) ≤ U ∧
      max (Computability.bitLen (3 * rddfL0 dw))
        (Computability.bitLen (Computability.bitLen (rLen + 2))) ≤ 2 * U ∧
      max (Computability.bitLen (3 * rddfL0 dw + Computability.bitLen (rLen + 2)))
        (Computability.bitLen 8) ≤ 2 * U ∧
      max (Computability.bitLen (8 * rddfL0 dw * Computability.bitLen (rLen + 2)))
        (Computability.bitLen (8 * rddfL0 dw)) ≤ 4 * U ∧
      max (Computability.bitLen (Nat.log 2 (rddfN0 dw))) 1 ≤ U ∧
      max (Computability.bitLen (Nat.log 2 rLen)) 1 ≤ U ∧
      max (Computability.bitLen (Nat.log 2 (rLen + 2))) 1 ≤ U := by
  intro X0 U
  have hX0 : X0 = 2 * dw + rLen + 16 := rfl
  have hU5 : 5 ≤ U :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
  have hb2 : Computability.bitLen 2 = 2 := by decide
  have hb3 : Computability.bitLen 3 = 2 := by decide
  have hb4 : Computability.bitLen 4 = 3 := by decide
  have hb8 : Computability.bitLen 8 = 4 := by decide
  have hn0_pos : 1 ≤ rddfN0 dw := by dsimp [rddfN0]; split_ifs <;> omega
  have hn0_ub : rddfN0 dw ≤ 2 * dw + 2 := by dsimp [rddfN0]; split_ifs <;> omega
  have hn0_le : rddfN0 dw ≤ X0 := by omega
  have hL0_le : rddfL0 dw ≤ X0 := (bitLen_le_self hn0_pos).trans hn0_le
  have hbR_r : Computability.bitLen (rLen + 2) ≤ rLen + 2 := bitLen_le_self (by omega)
  have hbR_le : Computability.bitLen (rLen + 2) ≤ X0 := hbR_r.trans (by omega)
  have hbr0_r : Computability.bitLen rLen ≤ rLen + 2 :=
    (Computability.bitLen_mono (Nat.le_add_right rLen 2)).trans hbR_r
  have hbr0_le : Computability.bitLen rLen ≤ X0 := hbr0_r.trans (by omega)
  have hk_le : rddfKBlock rLen ≤ 2 * X0 := by dsimp [rddfKBlock]; omega
  have htc_le : rddfTrialCoins rLen ≤ 2 * X0 ^ 2 := by
    dsimp [rddfTrialCoins]
    calc rLen * rddfKBlock rLen ≤ X0 * (2 * X0) := Nat.mul_le_mul (by omega) hk_le
      _ = 2 * X0 ^ 2 := by ring
  have hmE_le : 3 * rddfL0 dw + Computability.bitLen (rLen + 2) + 8 ≤ 5 * X0 := by omega
  have hTt_le : rddfTTrials dw rLen ≤ 30 * X0 := by dsimp [rddfTTrials]; omega
  have hnc_le : rddfNodeCoins dw rLen ≤ 60 * X0 ^ 3 := by
    dsimp [rddfNodeCoins]
    calc rddfTTrials dw rLen * rddfTrialCoins rLen ≤ (30 * X0) * (2 * X0 ^ 2) :=
          Nat.mul_le_mul hTt_le htc_le
      _ = 60 * X0 ^ 3 := by ring
  have hm_r : Computability.bitLen rLen ≤ U := Computability.bitLen_mono (by omega)
  have hbl_br0 : Computability.bitLen (Computability.bitLen rLen) ≤ U :=
    Computability.bitLen_mono hbr0_le
  have hbl_bR : Computability.bitLen (Computability.bitLen (rLen + 2)) ≤ U :=
    Computability.bitLen_mono hbR_le
  have hbl_L0 : Computability.bitLen (rddfL0 dw) ≤ U := Computability.bitLen_mono hL0_le
  refine ⟨hn0_le, hL0_le, hbr0_le, hbR_le, hk_le, htc_le, hmE_le, hTt_le, hnc_le,
    max_le (Computability.bitLen_mono (by omega)) (by omega),
    max_le ((bitLen_mul_le 2 _).trans (by omega)) (by omega),
    max_le hm_r (by omega),
    max_le ((bitLen_mul_le 3 _).trans (by omega)) (by omega),
    max_le ((Computability.bitLen_mono (by omega : _ ≤ 4 * X0)).trans
      ((bitLen_mul_le 4 X0).trans (by change Computability.bitLen 4 + U ≤ 2 * U; omega)))
      (by omega),
    ?_,
    max_le (Computability.bitLen_mono ((Nat.log_le_self 2 _).trans hn0_le)) (by omega),
    max_le (Computability.bitLen_mono ((Nat.log_le_self 2 _).trans (by omega))) (by omega),
    max_le (Computability.bitLen_mono ((Nat.log_le_self 2 _).trans (by omega))) (by omega)⟩
  have hprod_x2 : 8 * rddfL0 dw * Computability.bitLen (rLen + 2) ≤ 8 * X0 ^ 2 := by
    calc 8 * rddfL0 dw * Computability.bitLen (rLen + 2)
        ≤ 8 * X0 * X0 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hL0_le) hbR_le
      _ = 8 * X0 ^ 2 := by ring
  have h1 : Computability.bitLen (8 * rddfL0 dw * Computability.bitLen (rLen + 2)) ≤ 4 * U := by
    have hp2 : Computability.bitLen (X0 ^ 2) ≤ 2 * U + 1 := bitLen_pow_le X0 2
    calc Computability.bitLen (8 * rddfL0 dw * Computability.bitLen (rLen + 2))
        ≤ Computability.bitLen (8 * X0 ^ 2) := Computability.bitLen_mono hprod_x2
      _ ≤ Computability.bitLen 8 + Computability.bitLen (X0 ^ 2) := bitLen_mul_le 8 (X0 ^ 2)
      _ ≤ 4 * U := by omega
  have h2 : Computability.bitLen (8 * rddfL0 dw) ≤ 4 * U :=
    (bitLen_mul_le 8 _).trans (by omega)
  exact max_le h1 h2

lemma rddfParamsProg_spec {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) (w : F[X]) (R : List ℕ) :
    rddfParamsProg.eval F (w, R) = rddfParamsVal w.natDegree R.length ∧
      rddfParamsProg.bitCost F mc (w, R) ≤
        700 * (w.natDegree + 4) *
          (Computability.bitLen (2 * w.natDegree + R.length + 16)) ^ 4 *
          Computability.bitLen (Fintype.card F) := by
  have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly (.list .nat)) (w, R) =
      (w, R.map ULift.up) := rfl
  set dw := w.natDegree
  set rLen := R.length
  set qB := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  set X0 := 2 * dw + rLen + 16
  set U := Computability.bitLen X0
  have hX0_ge : 16 ≤ X0 := Nat.le_add_left 16 (2 * dw + rLen)
  have hU5 : 5 ≤ U :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono hX0_ge
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, hto]; dsimp only [rddfParamsProg]
    simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_natLit,
      evalExpr_natLt, evalExpr_ite, evalExpr_var, evalExpr_natLog2, evalExpr_natMul,
      evalExpr_listLength, List.length_map, evalExpr_natAdd, evalExpr_pair, decide_eq_true_eq,
      apply_ite ULift.down, ← Computability.bitLen_def]
    rfl
  · obtain ⟨hn0_le, hL0_le, hbr0_le, hbR_le, hk_le, htc_le, hmE_le, hTt_le, hnc_le,
      hmax_lt, hmax_a1, hmax_a2, hmax_a3, hmax_a4, hmax_a5,
      hmax_ln0, hmax_lr, hmax_lr2⟩ := rddfParams_x0_bounds dw rLen
    have h1_le : ∀ {x : ℕ}, x ≤ X0 → x ≤ X0 ^ 8 := fun hx ↦
      hx.trans (by simpa using rddfParams_pow_le dw rLen 1 1 (by decide) (by decide))
    have hf_ln0 := rddfParams_fi_le dw rLen _ _ (h1_le hn0_le) (h1_le hn0_le)
    have hf_lr := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : rLen ≤ X0))
      (h1_le (by omega : rLen ≤ X0))
    have hf_lr2 := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : rLen + 2 ≤ X0))
      (h1_le (by omega : rLen + 2 ≤ X0))
    have hf_16L := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : 16 ≤ X0)) (h1_le hL0_le)
    have hf_Bs := rddfParams_fi_le dw rLen _ _
      ((Nat.mul_le_mul_left 16 hL0_le).trans
        (by simpa using rddfParams_pow_le dw rLen 1 16 (by decide) (by decide)))
      (h1_le hL0_le)
    have hf_4L := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : 4 ≤ X0)) (h1_le hL0_le)
    have hf2 := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : 2 ≤ X0)) (h1_le hbr0_le)
    have hf4 := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : rLen ≤ X0))
      (hk_le.trans (by simpa using rddfParams_pow_le dw rLen 1 2 (by decide) (by decide)))
    have hf6 := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : 3 ≤ X0)) (h1_le hL0_le)
    have hf9 := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : 6 ≤ X0))
      (hmE_le.trans (by simpa using rddfParams_pow_le dw rLen 1 5 (by decide) (by decide)))
    have hf10 := rddfParams_fi_le dw rLen _ _
      (hTt_le.trans (by simpa using rddfParams_pow_le dw rLen 1 30 (by decide) (by decide)))
      (htc_le.trans (rddfParams_pow_le dw rLen 2 2 (by decide) (by decide)))
    have hf11 := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : dw ≤ X0))
      (hnc_le.trans (rddfParams_pow_le dw rLen 3 60 (by decide) (by decide)))
    have hf12 := rddfParams_fi_le dw rLen _ _ (h1_le (by omega : 8 ≤ X0)) (h1_le hL0_le)
    have hf13 := rddfParams_fi_le dw rLen _ _
      ((Nat.mul_le_mul_left 8 hL0_le).trans
        (by simpa using rddfParams_pow_le dw rLen 1 8 (by decide) (by decide)))
      (h1_le hbR_le)
    have hbl_lits : Computability.bitLen 2 ≤ 5 ∧ Computability.bitLen 3 ≤ 5 ∧
        Computability.bitLen 4 ≤ 5 ∧ Computability.bitLen 6 ≤ 5 ∧
        Computability.bitLen 8 ≤ 5 ∧ Computability.bitLen 16 ≤ 5 := by decide
    have hU2_4 : 6000 * U ^ 2 ≤ 240 * U ^ 4 := by
      have h25 : 25 ≤ U ^ 2 := Nat.pow_le_pow_left hU5 2
      calc 6000 * U ^ 2 = 240 * 25 * U ^ 2 := by ring
        _ ≤ 240 * U ^ 2 * U ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 240 h25)
        _ = 240 * U ^ 4 := by ring
    have hlin_q : (dw + 1) * qB + 260 * U ^ 4 + 30 * U + 120 ≤
        700 * (dw + 4) * U ^ 4 * qB := by
      have hU4_ge : 625 ≤ U ^ 4 := Nat.pow_le_pow_left hU5 4
      have hU_le4 : U ≤ U ^ 4 := Nat.le_self_pow (by decide) U
      have h1 : 260 * U ^ 4 + 30 * U + 120 ≤ 300 * (U ^ 4 * qB) := by
        have hq1 : U ^ 4 ≤ U ^ 4 * qB := Nat.le_mul_of_pos_right _ (by omega)
        linarith only [hU4_ge, hU_le4, hq1]
      have h2 : (dw + 1) * qB ≤ (dw + 4) * (U ^ 4 * qB) := by
        calc (dw + 1) * qB ≤ (dw + 4) * (1 * qB) := by
              rw [one_mul]; exact Nat.mul_le_mul_right qB (by omega)
          _ ≤ (dw + 4) * (U ^ 4 * qB) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right qB (by omega))
      have h3 : 300 * (U ^ 4 * qB) ≤ 699 * ((dw + 4) * (U ^ 4 * qB)) := by
        calc 300 * (U ^ 4 * qB) ≤ (699 * 4) * (U ^ 4 * qB) :=
              Nat.mul_le_mul_right _ (by decide : 300 ≤ 699 * 4)
          _ = 699 * (4 * (U ^ 4 * qB)) := by ring
          _ ≤ 699 * ((dw + 4) * (U ^ 4 * qB)) :=
              Nat.mul_le_mul_left 699 (Nat.mul_le_mul_right _ (by omega))
      calc (dw + 1) * qB + 260 * U ^ 4 + 30 * U + 120
          = (dw + 1) * qB + (260 * U ^ 4 + 30 * U + 120) := by ring
        _ ≤ (dw + 4) * (U ^ 4 * qB) + 699 * ((dw + 4) * (U ^ 4 * qB)) :=
            Nat.add_le_add h2 (h1.trans h3)
        _ = 700 * (dw + 4) * U ^ 4 * qB := by ring
    rw [algProg_bitCost_eq, hto]; dsimp only [rddfParamsProg]
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
      bitCostExpr_natLit, bitCostExpr_natLt, bitCostExpr_ite, bitCostExpr_var,
      bitCostExpr_natLog2, bitCostExpr_natMul, bitCostExpr_listLength, bitCostExpr_natAdd,
      bitCostExpr_pair, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_natLit,
      evalExpr_natLt, evalExpr_ite, evalExpr_var, evalExpr_natLog2, evalExpr_natMul,
      evalExpr_listLength, List.length_map, evalExpr_natAdd, evalExpr_pair, decide_eq_true_eq,
      apply_ite ULift.down, ite_self, Computability.bitLen_one, ← Computability.bitLen_def,
      hcard_q, Computability.degSize_def]
    dsimp only [rddfNodeCoins] at hf11
    dsimp only [rddfKBlock, rddfTrialCoins, rddfTTrials] at hf4 hf10 hf11
    dsimp only [rddfL0, rddfN0] at hf_ln0 hf_16L hf_Bs hf_4L hf6 hf9 hf10
    dsimp only [rddfL0, rddfN0] at hf11 hf12 hf13 hmax_a3 hmax_a4 hmax_a5 hmax_ln0
    simp only [show w.natDegree = dw from rfl, show R.length = rLen from rfl]
    change _ ≤ 700 * (dw + 4) * U ^ 4 * qB
    dsimp -failIfUnchanged only [U, X0] at hU2_4 hlin_q ⊢
    linarith only [hf_ln0, hf_lr, hf_lr2, hf_16L, hf_Bs, hf_4L, hf2, hf4, hf6, hf9, hf10, hf11,
      hf12, hf13, hU2_4, hlin_q, hbl_lits.1, hbl_lits.2.1, hbl_lits.2.2.1, hbl_lits.2.2.2.1,
      hbl_lits.2.2.2.2.1, hbl_lits.2.2.2.2.2, hmax_lt, hmax_a1, hmax_a2, hmax_a3, hmax_a4,
      hmax_a5, hmax_ln0, hmax_lr, hmax_lr2]

lemma rddfNumCoinsProg_spec {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) (w : F[X]) (R : List ℕ) :
    rddfNumCoinsProg.eval F (w, R) = rddfTotalCoins w.natDegree R.length ∧
      rddfNumCoinsProg.bitCost F mc (w, R) ≤
        800 * (w.natDegree + 4) *
          (Computability.bitLen (2 * w.natDegree + R.length + 16)) ^ 4 *
          Computability.bitLen (Fintype.card F) := by
  have hto : Computability.AlgType.toSem (R := F) (t := .prod .poly (.list .nat)) (w, R) =
      (w, R.map ULift.up) := rfl
  set dw := w.natDegree
  set rLen := R.length
  set qB := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  set X0 := 2 * dw + rLen + 16
  set U := Computability.bitLen X0
  have hU5 : 5 ≤ U :=
    (by decide : Computability.bitLen 16 = 5) ▸ Computability.bitLen_mono (by omega)
  have hpar := rddfParamsProg_spec mc w R
  have hpar_ev : Computability.evalExpr F (rddfParamsProg.expr (w, R.map ULift.up)) =
      (Computability.AlgType.toSem (R := F) (t := RddfParamsTy)) (rddfParamsVal dw rLen) := by
    have h := evalExpr_prog rddfParamsProg (R := F)
      (β := (ℕ × ℕ) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))) (w, R)
    exact h.trans (congrArg (Computability.AlgType.toSem (R := F) (t := RddfParamsTy)) hpar.1)
  have hpar_c : Computability.bitCostExpr F mc (rddfParamsProg.expr (w, R.map ULift.up)) =
      rddfParamsProg.bitCost F mc (w, R) :=
    bitCostExpr_prog mc rddfParamsProg (R := F) (w, R)
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, hto]; dsimp only [rddfNumCoinsProg]
    by_cases h0 : dw = 0
    · simp [h0, dw, rddfTotalCoins]
    · simp only [evalExpr_letBind, evalExpr_fst, evalExpr_polyDeg, evalExpr_natLit,
        evalExpr_natEq, evalExpr_ite, show decide (w.natDegree = 0) = false by simp [dw, h0],
        Bool.false_eq_true, ↓reduceIte]
      rw [hpar_ev]
      dsimp only [rddfParamsVal, Computability.AlgType.toSem, Equiv.prodCongr_apply, Prod.map]
      simp [rddfTotalCoins, dw, h0]
  · rw [algProg_bitCost_eq, hto]; dsimp only [rddfNumCoinsProg]
    by_cases h0 : dw = 0
    · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_polyDeg, bitCostExpr_natLit,
        bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_polyDeg, evalExpr_natLit,
        evalExpr_natEq, show w.natDegree = 0 from h0, decide_true, ↓reduceIte, bitCostExpr_var,
        hcard_q, Computability.degSize_def, Computability.bitLen_zero, max_self]
      have : U ^ 4 ≥ 625 := Nat.pow_le_pow_left hU5 4
      change _ ≤ 800 * (dw + 4) * U ^ 4 * qB
      rw [h0]
      nlinarith
    · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_polyDeg, bitCostExpr_natLit,
        bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_polyDeg, evalExpr_natLit,
        evalExpr_natEq, show decide (w.natDegree = 0) = false by simp [dw, h0],
        Bool.false_eq_true, ↓reduceIte, hcard_q, Computability.degSize_def,
        Computability.bitLen_zero]
      have hto_par : (Computability.AlgType.toSem (R := F) (t := RddfParamsTy))
          (rddfParamsVal dw rLen) =
          ((ULift.up (rddfBSmall dw), ULift.up (4 * rddfL0 dw)),
           ((ULift.up (rddfKBlock rLen), ULift.up (rddfTrialCoins rLen)),
            ((ULift.up (rddfTTrials dw rLen), ULift.up (rddfNodeCoins dw rLen)),
             (ULift.up (rddfRoundCoins dw rLen), ULift.up (rddfDMax dw rLen))))) := rfl
      rw [hpar_c, hpar_ev, hto_par]
      simp only [bitCostExpr_snd, evalExpr_snd, bitCostExpr_natMul,
        show w.natDegree = dw from rfl]
      obtain ⟨hn0_le, hL0_le, hbr0_le, hbR_le, hk_le, htc_le, _, hTt_le, hnc_le, _⟩ :=
        rddfParams_x0_bounds dw rLen
      have hDm_le : rddfDMax dw rLen ≤ X0 ^ 4 := by
        dsimp only [rddfDMax]
        have hX2 : 16 ≤ X0 ^ 2 := Nat.pow_le_pow_left (by omega : 4 ≤ X0) 2
        have h1 : 8 * rddfL0 dw * Computability.bitLen (rLen + 2) ≤ 8 * X0 ^ 2 := by
          calc 8 * rddfL0 dw * Computability.bitLen (rLen + 2)
              ≤ 8 * X0 * X0 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hL0_le) hbR_le
            _ = 8 * X0 ^ 2 := by ring
        have h2 : 8 * rddfL0 dw ≤ 8 * X0 ^ 2 :=
          (Nat.mul_le_mul_left 8 (hL0_le.trans (Nat.le_self_pow (by decide) X0)))
        calc 8 * rddfL0 dw * Computability.bitLen (rLen + 2) + 8 * rddfL0 dw
            ≤ 8 * X0 ^ 2 + 8 * X0 ^ 2 := Nat.add_le_add h1 h2
          _ = 16 * X0 ^ 2 := by ring
          _ ≤ X0 ^ 2 * X0 ^ 2 := Nat.mul_le_mul_right _ hX2
          _ = X0 ^ 4 := by ring
      have hrc_le : rddfRoundCoins dw rLen ≤ 60 * X0 ^ 4 := by
        dsimp only [rddfRoundCoins]
        calc dw * rddfNodeCoins dw rLen ≤ X0 * (60 * X0 ^ 3) :=
              Nat.mul_le_mul (by omega) hnc_le
          _ = 60 * X0 ^ 4 := by ring
      have hfi_mul : Computability.fastIntOpCost (rddfDMax dw rLen) (rddfRoundCoins dw rLen) ≤
          15 * U ^ 4 := by
        have h1 : rddfDMax dw rLen ≤ X0 ^ 8 := by
          calc rddfDMax dw rLen ≤ 1 * X0 ^ 4 := by simpa using hDm_le
            _ ≤ X0 ^ 8 := rddfParams_pow_le dw rLen 4 1 (by decide) (by decide)
        have h2 : rddfRoundCoins dw rLen ≤ X0 ^ 8 :=
          hrc_le.trans (rddfParams_pow_le dw rLen 4 60 (by decide) (by decide))
        have hfi := rddfParams_fi_le dw rLen _ _ h1 h2
        have h25 : 25 ≤ U ^ 2 := Nat.pow_le_pow_left hU5 2
        calc Computability.fastIntOpCost (rddfDMax dw rLen) (rddfRoundCoins dw rLen)
            ≤ 324 * U ^ 2 := hfi
          _ ≤ 15 * 25 * U ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 15 * U ^ 2 * U ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 h25)
          _ = 15 * U ^ 4 := by ring
      have hm_dw : max (Computability.bitLen dw) 1 ≤ U :=
        max_le (Computability.bitLen_mono (by omega)) (by omega)
      have hp_c := hpar.2
      change rddfParamsProg.bitCost F mc (w, R) ≤ 700 * (dw + 4) * U ^ 4 * qB at hp_c
      have hextra : (dw + 1) * qB + U + 15 * U ^ 4 + 20 ≤ 100 * (dw + 4) * U ^ 4 * qB := by
        have hU4_ge : 625 ≤ U ^ 4 := Nat.pow_le_pow_left hU5 4
        have hU_le4 : U ≤ U ^ 4 := Nat.le_self_pow (by decide) U
        have h1 : U + 15 * U ^ 4 + 20 ≤ 20 * (U ^ 4 * qB) := by
          have hq1 : U ^ 4 ≤ U ^ 4 * qB := Nat.le_mul_of_pos_right _ (by omega)
          linarith only [hU4_ge, hU_le4, hq1]
        have h2 : (dw + 1) * qB ≤ (dw + 4) * (U ^ 4 * qB) := by
          calc (dw + 1) * qB ≤ (dw + 4) * (1 * qB) := by
                rw [one_mul]; exact Nat.mul_le_mul_right qB (by omega)
            _ ≤ (dw + 4) * (U ^ 4 * qB) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right qB (by omega))
        have h3 : 20 * (U ^ 4 * qB) ≤ 99 * ((dw + 4) * (U ^ 4 * qB)) := by
          calc 20 * (U ^ 4 * qB) ≤ (99 * 4) * (U ^ 4 * qB) :=
                Nat.mul_le_mul_right _ (by decide : 20 ≤ 99 * 4)
            _ = 99 * (4 * (U ^ 4 * qB)) := by ring
            _ ≤ 99 * ((dw + 4) * (U ^ 4 * qB)) :=
                Nat.mul_le_mul_left 99 (Nat.mul_le_mul_right _ (by omega))
        calc (dw + 1) * qB + U + 15 * U ^ 4 + 20
            = (dw + 1) * qB + (U + 15 * U ^ 4 + 20) := by ring
          _ ≤ (dw + 4) * (U ^ 4 * qB) + 99 * ((dw + 4) * (U ^ 4 * qB)) :=
              Nat.add_le_add h2 (h1.trans h3)
          _ = 100 * (dw + 4) * U ^ 4 * qB := by ring
      change _ ≤ 800 * (dw + 4) * U ^ 4 * qB
      have hrw78 : 700 * (dw + 4) * U ^ 4 * qB + 100 * (dw + 4) * U ^ 4 * qB =
          800 * (dw + 4) * U ^ 4 * qB := by ring
      linarith only [hp_c, hfi_mul, hm_dw, hextra, hrw78]

-- Deterministic invariants on `RddfWorkStateTy` (hold for EVERY coin vector `coins`)

/-- Deterministic invariant on an active node `(u, S)` in `randomizedDDFProg`. -/
@[expose] def RddfDetNodeValid {F : Type u} [Field F] (w : F[X]) (R : List ℕ) (B_small : ℕ)
    (ns : F[X] × List (ULift.{u} ℕ)) : Prop :=
  ns.1.Monic ∧ Squarefree ns.1 ∧ 2 ≤ ns.1.natDegree ∧ ns.1.natDegree ≤ w.natDegree ∧
    B_small ≤ ns.2.length ∧ (ns.2.map ULift.down).Subperm R ∧
    (∀ r ∈ ns.2.map ULift.down, r.Prime) ∧
    (∀ p : F[X], Irreducible p → p ∣ ns.1 → p.natDegree ∣ (ns.2.map ULift.down).prod)

/-- Deterministic invariant on a resolved leaf DDF entry in `randomizedDDFProg`. -/
@[expose] def RddfDetLeafValid {F : Type u} [Field F] (fs : List F[X]) : Prop :=
  ∃ g : F[X], g.Monic ∧ Squarefree g ∧ 1 ≤ g.natDegree ∧ fs = distinctDegreeFactors g

/-- Deterministic global worklist invariant for `randomizedDDFProg` (valid for all coins). -/
@[expose] def RddfDetStateValid {F : Type u} [Field F] (w : F[X]) (R : List ℕ) (B_small : ℕ)
    (wst : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) : Prop :=
  (∀ ns ∈ wst.1, RddfDetNodeValid w R B_small ns) ∧
    (∀ fs ∈ wst.2, RddfDetLeafValid fs) ∧
    ((wst.1.map Prod.fst).map Polynomial.natDegree).sum +
      (wst.2.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤ w.natDegree ∧
    wst.2.length ≤ w.natDegree

lemma distinctDegreeFactors_isDistinctDegreeFactorization {F : Type u} [Field F] {g : F[X]}
    (hg_mon : g.Monic) (hg_sq : Squarefree g) :
    IsDistinctDegreeFactorization g (distinctDegreeFactors g) :=
  isDistinctDegreeFactorization_distinctDegreeFactors hg_mon hg_sq

lemma rddfSanitized_distinctDegreeFactors {F : Type u} [Field F] {g : F[X]}
    (hg_mon : g.Monic) (hg_sq : Squarefree g) :
    (∀ p ∈ distinctDegreeFactors g, p.Monic) ∧
      ((distinctDegreeFactors g).map Polynomial.natDegree).sum = g.natDegree := by
  obtain ⟨_, hddf_i, hddf_prod⟩ := isDistinctDegreeFactorization_iff.mp
    (isDistinctDegreeFactorization_distinctDegreeFactors hg_mon hg_sq)
  have hmon : ∀ p ∈ distinctDegreeFactors g, p.Monic := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact (hddf_i i hi).1
  have hsum := (natDegree_list_prod_of_monic hmon).2
  rw [hddf_prod] at hsum
  exact ⟨hmon, hsum.symm⟩

lemma rddfDetLeaf_props {F : Type u} [Field F] {fs : List F[X]}
    (hfs : RddfDetLeafValid fs) :
    1 ≤ fs.length ∧
      (fs.map Polynomial.natDegree).sum = fs.length ∧
      fs.prod.Monic ∧ fs.prod.natDegree = fs.length ∧
      distinctDegreeFactors fs.prod = fs := by
  obtain ⟨g, hg_mon, hg_sq, hg_deg1, rfl⟩ := hfs
  have hlen := length_distinctDegreeFactors g
  have hsan := rddfSanitized_distinctDegreeFactors hg_mon hg_sq
  have hddf := distinctDegreeFactors_isDistinctDegreeFactorization hg_mon hg_sq
  have hprod : (distinctDegreeFactors g).prod = g :=
    (isDistinctDegreeFactorization_iff.mp hddf).2.2
  refine ⟨hlen ▸ hg_deg1, hsan.2.trans hlen.symm, hprod.symm ▸ hg_mon,
    (congrArg Polynomial.natDegree hprod).trans hlen.symm, ?_⟩
  rw [hprod]

private lemma subperm_prod_dvd_rddf {xs ys : List ℕ} (h : xs.Subperm ys) : xs.prod ∣ ys.prod := by
  rcases h with ⟨zs, hp, hsub⟩
  rw [← hp.prod_eq]
  clear hp
  induction hsub with
  | slnil => simp
  | cons a _ ih => rw [List.prod_cons]; exact ih.trans (dvd_mul_left _ _)
  | cons_cons a _ ih => rw [List.prod_cons, List.prod_cons]; exact mul_dvd_mul_left a ih

private lemma ddf_of_monic_deg_one {F : Type u} [Field F] {u : F[X]}
    (hu_mon : u.Monic) (hu_sq : Squarefree u) (hd1 : u.natDegree = 1) :
    distinctDegreeFactors u = [u] := by
  refine (eq_distinctDegreeFactors_of_isDistinctDegreeFactorization hu_mon hu_sq ?_).symm
  rw [isDistinctDegreeFactorization_iff]
  refine ⟨by simp [hd1], fun i hi ↦ ?_, by simp⟩
  simp only [List.length_singleton] at hi
  obtain rfl : i = 0 := by omega
  refine ⟨hu_mon, fun p hp hpu ↦ ?_⟩
  simp only [List.getElem_cons_zero] at hpu
  have h1 := hp.natDegree_pos
  have h2 := Polynomial.natDegree_le_of_dvd hpu hu_mon.ne_zero
  omega

lemma rddfPushExpr_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    {P H_deg : ℕ} (hP : R.prod ≤ P) (hH1 : 1 ≤ H_deg)
    (hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
      ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg)
    {B_small : ℕ} (hB1 : 1 ≤ B_small)
    {u : F[X]} (hu_mon : u.Monic) (hu_sq : Squarefree u) (hu_le_w : u.natDegree ≤ w.natDegree)
    {S : List ℕ} (hS_sub : S.Subperm R)
    (hu_dvd : ∀ p : F[X], Irreducible p → p ∣ u → p.natDegree ∣ S.prod)
    {wst : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])}
    (hact : ∀ ns ∈ wst.1, RddfDetNodeValid w R B_small ns)
    (hlvs : ∀ fs ∈ wst.2, RddfDetLeafValid fs) :
    let wst' := rddfPushSem B_small u S wst
    let Core := H_deg +
      (Computability.bitLen (2 * w.natDegree + 2)) ^ 3 *
        (Computability.bitLen (Fintype.card F)) ^ 2 +
      (Computability.bitLen (R.length + 2)) ^ 3 *
        Computability.bitLen (P + 2) *
        (Computability.bitLen (Computability.bitLen (P + 2))) ^ 2
    Computability.evalExpr F
        (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) u (S.map ULift.up) wst) =
        wst' ∧
      (∀ ns ∈ wst'.1, RddfDetNodeValid w R B_small ns) ∧
      (∀ fs ∈ wst'.2, RddfDetLeafValid fs) ∧
      ((wst'.1.map Prod.fst).map Polynomial.natDegree).sum +
        (wst'.2.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum =
        u.natDegree + ((wst.1.map Prod.fst).map Polynomial.natDegree).sum +
          (wst.2.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ∧
      wst'.2.length ≤ wst.2.length + u.natDegree ∧
      (wst'.1.map Prod.fst).prod * (wst'.2.map List.prod).prod =
        u * ((wst.1.map Prod.fst).prod * (wst.2.map List.prod).prod) ∧
      Computability.bitCostExpr F mc
        (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) u (S.map ULift.up) wst) ≤
        2600 * (u.natDegree + 1) * B_small ^ 3 * Core +
          Computability.bitLen B_small + 30 := by
  intro wst' Core
  set qB := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  set bW := Computability.bitLen (2 * w.natDegree + 2)
  have hbW2 : 2 ≤ bW :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  set bR := Computability.bitLen (R.length + 2)
  have hbR2 : 2 ≤ bR :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  set bP := Computability.bitLen (P + 2)
  have hbP1 : 1 ≤ bP := Computability.bitLen_pos _
  set bbP := Computability.bitLen bP
  have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
  have hCore_eq : Core = H_deg + bW ^ 3 * qB ^ 2 + bR ^ 3 * bP * bbP ^ 2 := rfl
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
  have hqC : qB ≤ Core := by
    have : qB ≤ bW ^ 3 * qB ^ 2 :=
      (Nat.le_self_pow (by decide) qB).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) 3))
    rw [hCore_eq]; omega
  have hS_le_R : S.length ≤ R.length := hS_sub.length_le
  have hS_pr : ∀ r ∈ S, r.Prime := fun r hr ↦ hR_prime r (hS_sub.subset hr)
  have hR_pos : ∀ r ∈ R, 1 ≤ r := fun r hr ↦ (hR_prime r hr).one_le
  have hPS_le_P : S.prod ≤ P :=
    (Nat.le_of_dvd (List.one_le_prod_of_one_le hR_pos) (subperm_prod_dvd_rddf hS_sub)).trans hP
  have hB3_pos : 1 ≤ B_small ^ 3 := Nat.one_le_pow 3 B_small (by omega)
  have hbl_du : max (Computability.bitLen u.natDegree) 1 ≤ Core := by
    have h1 : max (Computability.bitLen u.natDegree) 1 ≤ bW :=
      max_le (Computability.bitLen_mono (by omega)) (by omega)
    have h2 : bW ≤ bW ^ 3 * qB ^ 2 :=
      (Nat.le_self_pow (by decide) bW).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2))
    rw [hCore_eq]; omega
  have hbl_S : Computability.bitLen S.length ≤ Core := by
    have h1 : Computability.bitLen S.length ≤ bR := Computability.bitLen_mono (by omega)
    have h2 : bR ≤ bR ^ 3 * bP * bbP ^ 2 :=
      (Nat.le_self_pow (by decide) bR).trans
        ((Nat.le_mul_of_pos_right _ (by omega : 0 < bP)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)))
    rw [hCore_eq]; omega
  by_cases hd0 : u.natDegree = 0
  · have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_mon hd0
    have hev : Computability.evalExpr F
        (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) u (S.map ULift.up) wst) =
        wst := by
      dsimp only [rddfPushExpr]; simp [hd0]
    have hwst' : wst' = wst := by dsimp only [wst', rddfPushSem]; simp [hd0]
    rw [hwst']
    refine ⟨hev, hact, hlvs, by simp [hd0], by simp [hd0], by simp [hu1], ?_⟩
    dsimp only [rddfPushExpr]
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
      bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg,
      evalExpr_natEq, hd0, decide_true, ↓reduceIte, bitCostExpr_var, hcard_q,
      Computability.degSize_def, Computability.bitLen_zero, max_self]
    have h1 : Core ≤ (0 + 1) * B_small ^ 3 * Core :=
      Nat.le_mul_of_pos_left Core (by simpa using pow_pos (by omega : 0 < B_small) 3)
    linarith only [hCore_ge, h1, hqC]
  · by_cases hd1 : u.natDegree = 1
    · have hlf : RddfDetLeafValid [u] :=
        ⟨u, hu_mon, hu_sq, by omega, (ddf_of_monic_deg_one hu_mon hu_sq hd1).symm⟩
      have hev : Computability.evalExpr F
          (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) u (S.map ULift.up) wst) =
          (wst.1, [u] :: wst.2) := by
        dsimp only [rddfPushExpr]; simp [hd1]
      have hwst' : wst' = (wst.1, [u] :: wst.2) := by
        dsimp only [wst', rddfPushSem]; simp [hd1]
      rw [hwst']
      refine ⟨hev, hact,
        fun fs hfs ↦ (List.mem_cons.mp hfs).elim (fun h ↦ h ▸ hlf) (hlvs fs),
        by simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
          hd1]; ring,
        by simp [hd1], by simp [mul_left_comm], ?_⟩
      dsimp only [rddfPushExpr]
      simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
        bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg,
        evalExpr_natEq, hd1, show decide ((1 : ℕ) = 0) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, decide_true, bitCostExpr_nil, bitCostExpr_cons, bitCostExpr_pair,
        hcard_q, Computability.degSize_def, Computability.bitLen_zero, Computability.bitLen_one,
        max_self]
      have h1 : Core ≤ (1 + 1) * B_small ^ 3 * Core :=
        Nat.le_mul_of_pos_left Core (Nat.mul_pos (by decide) (pow_pos (by omega : 0 < B_small) 3))
      linarith only [hCore_ge, h1, hqC]
    · have hd2 : 2 ≤ u.natDegree := by omega
      by_cases hsm : S.length < B_small
      · have hddf_ev : Computability.evalExpr F (ddfSmallRProg.expr (u, S.map ULift.up)) =
            distinctDegreeFactors u := by
          have h := evalExpr_prog ddfSmallRProg (R := F) (β := List F[X]) (u, S)
          rw [(toSem_list_poly _).1] at h
          change Computability.evalExpr F (ddfSmallRProg.expr (u, S.map ULift.up)) =
            ddfSmallRProg.eval F (u, S) at h
          exact h.trans (ddfSmallRProg_eval hu_mon hu_sq hS_pr hu_dvd)
        have hddf_c : Computability.bitCostExpr F mc (ddfSmallRProg.expr (u, S.map ULift.up)) ≤
            2500 * (u.natDegree + 1) * B_small ^ 3 * Core := by
          have hc := bitCostExpr_prog mc ddfSmallRProg (R := F) (u, S)
          change Computability.bitCostExpr F mc (ddfSmallRProg.expr (u, S.map ULift.up)) =
            ddfSmallRProg.bitCost F mc (u, S) at hc
          rw [hc]
          have hbase := ddfSmallRProg_bitCost_of_highQPower_le mc hu_mon hu_sq hS_pr hu_dvd
            hPS_le_P hH1 (fun v hv hv1 hvu e he ↦ hHQ v hv hv1 (hvu.trans hu_le_w) e he)
          have hB_le : (S.length + 1) ^ 3 ≤ B_small ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have hCore_u : H_deg +
              (Computability.bitLen (2 * u.natDegree + 2)) ^ 3 * qB ^ 2 +
              (Computability.bitLen (S.length + 2)) ^ 3 * bP * bbP ^ 2 ≤ Core := by
            have h1 : (Computability.bitLen (2 * u.natDegree + 2)) ^ 3 ≤ bW ^ 3 :=
              Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 3
            have h2 : (Computability.bitLen (S.length + 2)) ^ 3 ≤ bR ^ 3 :=
              Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 3
            rw [hCore_eq]
            exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ h1))
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right bP h2))
          exact hbase.trans (Nat.mul_le_mul
            (Nat.mul_le_mul_left (2500 * (u.natDegree + 1)) hB_le) hCore_u)
        have hev : Computability.evalExpr F
            (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) u (S.map ULift.up) wst) =
            (wst.1, distinctDegreeFactors u :: wst.2) := by
          dsimp only [rddfPushExpr]
          simp [hd0, hd1, hsm, hddf_ev]
        have hlf : RddfDetLeafValid (distinctDegreeFactors u) := ⟨u, hu_mon, hu_sq, by omega, rfl⟩
        have hsan := rddfSanitized_distinctDegreeFactors hu_mon hu_sq
        have hprod_u : (distinctDegreeFactors u).prod = u :=
          (isDistinctDegreeFactorization_iff.mp
            (distinctDegreeFactors_isDistinctDegreeFactorization hu_mon hu_sq)).2.2
        have hwst' : wst' = (wst.1, distinctDegreeFactors u :: wst.2) := by
          dsimp only [wst', rddfPushSem]
          simp [hd0, hd1, hsm, ddfSmallRProg_eval hu_mon hu_sq hS_pr hu_dvd]
        rw [hwst']
        refine ⟨hev, hact,
          fun fs hfs ↦ (List.mem_cons.mp hfs).elim (fun h ↦ h ▸ hlf) (hlvs fs),
          by simp only [List.map_cons, List.sum_cons, hsan.2]; ring, by simp; omega,
          by simp [hprod_u, mul_left_comm], ?_⟩
        dsimp only [rddfPushExpr]
        simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
          bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg,
          evalExpr_natEq, show decide (u.natDegree = 0) = false by simp [hd0],
          show decide (u.natDegree = 1) = false by simp [hd1], Bool.false_eq_true, ↓reduceIte,
          bitCostExpr_listLength, bitCostExpr_natLt, evalExpr_listLength, List.length_map,
          evalExpr_natLt, show decide (S.length < B_small) = true by simp [hsm],
          bitCostExpr_pair, bitCostExpr_cons, evalExpr_pair, evalExpr_cons, hcard_q,
          Computability.degSize_def, Computability.bitLen_zero, Computability.bitLen_one]
        have hmax_lt : max (Computability.bitLen S.length) (Computability.bitLen B_small) ≤
            Core + Computability.bitLen B_small :=
          max_le (hbl_S.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
        have h1_mul : (u.natDegree + 1) * Core ≤ (u.natDegree + 1) * B_small ^ 3 * Core := by
          calc (u.natDegree + 1) * Core = (u.natDegree + 1) * 1 * Core := by ring
            _ ≤ (u.natDegree + 1) * B_small ^ 3 * Core :=
                Nat.mul_le_mul_right Core (Nat.mul_le_mul_left _ hB3_pos)
        have hCore_le_d : Core ≤ (u.natDegree + 1) * B_small ^ 3 * Core :=
          (Nat.le_mul_of_pos_left Core (by omega : 0 < u.natDegree + 1)).trans h1_mul
        have hdq : (u.natDegree + 1) * qB ≤ (u.natDegree + 1) * Core :=
          Nat.mul_le_mul_left _ hqC
        have hdu_c : max (Computability.bitLen u.natDegree) 1 ≤ (u.natDegree + 1) * Core :=
          hbl_du.trans (Nat.le_mul_of_pos_left _ (by omega))
        linarith only [hddf_c, hmax_lt, h1_mul, hCore_le_d, hdq, hdu_c, hCore_ge]
      · have hev : Computability.evalExpr F
            (rddfPushExpr (ULift.up B_small) (ULift.up 0) (ULift.up 1) u (S.map ULift.up) wst) =
            ((u, S.map ULift.up) :: wst.1, wst.2) := by
          dsimp only [rddfPushExpr]
          simp [hd0, hd1, hsm]
        have hnd : RddfDetNodeValid w R B_small (u, S.map ULift.up) := by
          refine ⟨hu_mon, hu_sq, hd2, hu_le_w, by simp; omega,
            by simpa [Function.comp_def] using hS_sub,
            by simpa [Function.comp_def] using hS_pr,
            by simpa [Function.comp_def] using hu_dvd⟩
        have hwst' : wst' = ((u, S.map ULift.up) :: wst.1, wst.2) := by
          dsimp only [wst', rddfPushSem]; simp [hd0, hd1, hsm]
        rw [hwst']
        refine ⟨hev,
          fun ns hns ↦ (List.mem_cons.mp hns).elim (fun h ↦ h ▸ hnd) (hact ns),
          hlvs, by simp [Nat.add_assoc], le_trans le_rfl (Nat.le_add_right _ _),
          by simp [mul_assoc], ?_⟩
        dsimp only [rddfPushExpr]
        simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
          bitCostExpr_natEq, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg,
          evalExpr_natEq, show decide (u.natDegree = 0) = false by simp [hd0],
          show decide (u.natDegree = 1) = false by simp [hd1], Bool.false_eq_true, ↓reduceIte,
          bitCostExpr_listLength, bitCostExpr_natLt, evalExpr_listLength, List.length_map,
          evalExpr_natLt, show decide (S.length < B_small) = false by simp [hsm],
          bitCostExpr_pair, bitCostExpr_cons, hcard_q, Computability.degSize_def,
          Computability.bitLen_zero, Computability.bitLen_one]
        have hmax_lt : max (Computability.bitLen S.length) (Computability.bitLen B_small) ≤
            Core + Computability.bitLen B_small :=
          max_le (hbl_S.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
        have h1_mul : (u.natDegree + 1) * Core ≤ (u.natDegree + 1) * B_small ^ 3 * Core := by
          calc (u.natDegree + 1) * Core = (u.natDegree + 1) * 1 * Core := by ring
            _ ≤ (u.natDegree + 1) * B_small ^ 3 * Core :=
                Nat.mul_le_mul_right Core (Nat.mul_le_mul_left _ hB3_pos)
        have hCore_le_d : Core ≤ (u.natDegree + 1) * B_small ^ 3 * Core :=
          (Nat.le_mul_of_pos_left Core (by omega : 0 < u.natDegree + 1)).trans h1_mul
        have hdq : (u.natDegree + 1) * qB ≤ (u.natDegree + 1) * Core :=
          Nat.mul_le_mul_left _ hqC
        have hdu_c : max (Computability.bitLen u.natDegree) 1 ≤ (u.natDegree + 1) * Core :=
          hbl_du.trans (Nat.le_mul_of_pos_left _ (by omega))
        linarith only [hmax_lt, h1_mul, hCore_le_d, hdq, hdu_c, hCore_ge]

-- Single-trial and `T_trials` loop specification

private lemma rddfTrialStep_poly_cost_ub {F : Type u} [Field F] [Fintype F]
    {w u : F[X]} (hu_mon : u.Monic) (hd2 : 2 ≤ u.natDegree) (hu_le_w : u.natDegree ≤ w.natDegree)
    (e : ℕ) :
    let h := X ^ (Fintype.card F ^ e) %ₘ u
    let w' := Computability.monicGcd (h - X) u
    let bW := Computability.bitLen (2 * w.natDegree + 2)
    let qB := Computability.bitLen (Fintype.card F)
    qB + max (Computability.degSize h) (Computability.degSize (X : F[X])) * qB +
      Computability.fastPolyOpCost
        (max (Computability.degSize (h - X)) (Computability.degSize u)) qB +
      Computability.degSize u * qB + Computability.degSize w' * qB +
      Computability.fastIntOpCost 8 w'.natDegree +
      max (Computability.bitLen u.natDegree) (Computability.bitLen (8 * w'.natDegree)) + 25 ≤
      u.natDegree * (32 * bW ^ 2 * qB ^ 2) := by
  intro h w' bW qB
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  have hbW2 : 2 ≤ bW :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hdh : Computability.degSize h ≤ u.natDegree + 1 := by
    rw [Computability.degSize_def]
    by_cases hh0 : h = 0
    · simp [hh0]
    · have := Polynomial.natDegree_lt_natDegree hh0
        (Polynomial.degree_modByMonic_lt (X ^ (Fintype.card F ^ e)) hu_mon)
      omega
  have hdX : Computability.degSize (X : F[X]) ≤ u.natDegree + 1 := by
    rw [Computability.degSize_def, Polynomial.natDegree_X]; omega
  have hdhx : Computability.degSize (h - X) ≤ u.natDegree + 1 := by
    rw [Computability.degSize_def]
    exact Nat.succ_le_succ ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (by rw [Computability.degSize_def] at hdh; omega)
        (by rw [Polynomial.natDegree_X]; omega)))
  have hdw' : w'.natDegree ≤ u.natDegree :=
    Polynomial.natDegree_le_of_dvd (Computability.monicGcd_dvd_right _ _) hu_mon.ne_zero
  have hfp : Computability.fastPolyOpCost
      (max (Computability.degSize (h - X)) (Computability.degSize u)) qB ≤
      2 * u.natDegree * bW ^ 2 * qB ^ 2 := by
    have hm : max (Computability.degSize (h - X)) (Computability.degSize u) ≤
        u.natDegree + 1 := max_le hdhx (by rw [Computability.degSize_def])
    refine (fastPolyOpCost_le_of_le hm le_rfl).trans ?_
    rw [Computability.fastPolyOpCost_def]
    have hb : Computability.bitLen (u.natDegree + 1) ≤ bW :=
      Computability.bitLen_mono (by omega)
    calc (u.natDegree + 1) * (Computability.bitLen (u.natDegree + 1)) ^ 2 * qB ^ 2
        ≤ (2 * u.natDegree) * bW ^ 2 * qB ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hb 2))
      _ = 2 * u.natDegree * bW ^ 2 * qB ^ 2 := by ring
  have hq_bw : qB ≤ bW ^ 2 * qB ^ 2 :=
    (Nat.le_self_pow (by decide) qB).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2))
  have hsub_c : max (Computability.degSize h) (Computability.degSize (X : F[X])) * qB ≤
      2 * u.natDegree * (bW ^ 2 * qB ^ 2) :=
    Nat.mul_le_mul ((max_le hdh hdX).trans (by omega)) hq_bw
  have hdu_c : Computability.degSize u * qB ≤ 2 * u.natDegree * (bW ^ 2 * qB ^ 2) := by
    rw [Computability.degSize_def]; exact Nat.mul_le_mul (by omega) hq_bw
  have hdw'_c : Computability.degSize w' * qB ≤ 2 * u.natDegree * (bW ^ 2 * qB ^ 2) := by
    rw [Computability.degSize_def]; exact Nat.mul_le_mul (by omega) hq_bw
  have hfi_8 : Computability.fastIntOpCost 8 w'.natDegree ≤
      8 * u.natDegree * (bW ^ 2 * qB ^ 2) := by
    rw [Computability.fastIntOpCost_def]
    set m8 := max (Computability.bitLen 8) (Computability.bitLen w'.natDegree)
    have hm8_le : m8 ≤ 2 * bW := by
      have h1 : Computability.bitLen 8 = 4 := by decide
      have h2 : Computability.bitLen w'.natDegree ≤ bW :=
        Computability.bitLen_mono (by omega)
      exact max_le (by omega) (by omega)
    have hm8_pos : 1 ≤ m8 := le_max_of_le_left (by decide)
    calc m8 * (Computability.bitLen m8) ^ 2
        ≤ m8 * (4 * m8) :=
          Nat.mul_le_mul_left m8 (sq_bitLen_le_four_mul hm8_pos)
      _ = 4 * m8 ^ 2 := by ring
      _ ≤ 4 * (2 * bW) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm8_le 2)
      _ = 8 * 2 * (bW ^ 2 * 1) := by ring
      _ ≤ 8 * u.natDegree * (bW ^ 2 * qB ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 hd2)
            (Nat.mul_le_mul_left _ (Nat.one_le_pow 2 qB (by omega)))
  have hmax_8 : max (Computability.bitLen u.natDegree)
      (Computability.bitLen (8 * w'.natDegree)) ≤ 4 * bW := by
    have h1 : Computability.bitLen u.natDegree ≤ bW := Computability.bitLen_mono (by omega)
    have h2 : Computability.bitLen (8 * w'.natDegree) ≤ 4 + bW :=
      (bitLen_mul_le 8 w'.natDegree).trans
        (by have := (by decide : Computability.bitLen 8 = 4);
            have := Computability.bitLen_mono (by omega : w'.natDegree ≤ 2 * w.natDegree + 2);
            omega)
    exact max_le (h1.trans (by omega)) (h2.trans (by omega))
  have h4bw : 4 * bW + 25 + qB ≤ 8 * u.natDegree * (bW ^ 2 * qB ^ 2) := by
    have hb4 : 4 ≤ bW ^ 2 * qB ^ 2 := by
      nlinarith [Nat.pow_le_pow_left hbW2 2, Nat.one_le_pow 2 qB (by omega)]
    have hbw_q : bW ≤ bW ^ 2 * qB ^ 2 :=
      (Nat.le_self_pow (by decide) bW).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2))
    nlinarith
  nlinarith

private lemma rddf_comb_arith (d H K W : ℕ) :
    d * H + d * (600 * K) + d * (96 * K) + 2 * (d * (16 * K)) + d * (32 * W) ≤
      d * (H + 800 * K + 32 * W) := by
  calc d * H + d * (600 * K) + d * (96 * K) + 2 * (d * (16 * K)) + d * (32 * W)
      = d * (H + 728 * K + 32 * W) := by ring
    _ ≤ d * (H + 800 * K + 32 * W) := Nat.mul_le_mul_left d (by omega)

lemma rddfTrialStepExpr_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {w : F[X]} {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    {P H_deg : ℕ} (hP : R.prod ≤ P) (_hH1 : 1 ≤ H_deg)
    (hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
      ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg)
    {u : F[X]} (hu_mon : u.Monic) (_hu_sq : Squarefree u) (hd2 : 2 ≤ u.natDegree)
    (hu_le_w : u.natDegree ≤ w.natDegree)
    {S : List ℕ} (hS_sub : S.Subperm R)
    (s : (Bool × (F[X] × List ℕ)) × List Bool) (j : ℕ) :
    let L0 := rddfL0 w.natDegree
    let c'_S := S.length - S.length / (4 * L0)
    let k_block := rddfKBlock R.length
    let trialCoins := rddfTrialCoins R.length
    let liftS : (ULift.{u} Bool × (F[X] × List (ULift.{u} ℕ))) × List (ULift.{u} Bool) :=
      ((ULift.up s.1.1, (s.1.2.1, s.1.2.2.map ULift.up)), s.2.map ULift.up)
    let s' := rddfTrialStepSem u S L0 k_block trialCoins s
    let bW := Computability.bitLen (2 * w.natDegree + 2)
    let bR := Computability.bitLen (R.length + 2)
    let bP := Computability.bitLen (P + 2)
    let bbP := Computability.bitLen bP
    let qB := Computability.bitLen (Fintype.card F)
    Computability.evalExpr F
        (rddfTrialStepExpr u (S.map ULift.up) (ULift.up c'_S) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up 8) (ULift.up j) liftS) =
      ((ULift.up s'.1.1, (s'.1.2.1, s'.1.2.2.map ULift.up)), s'.2.map ULift.up) ∧
    Computability.bitCostExpr F mc
        (rddfTrialStepExpr u (S.map ULift.up) (ULift.up c'_S) (ULift.up k_block)
          (ULift.up trialCoins) (ULift.up 8) (ULift.up j) liftS) ≤
      u.natDegree *
        (H_deg + 800 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 + 32 * bW ^ 2 * qB ^ 2) := by
  intro L0 c'_S k_block trialCoins liftS s' bW bR bP bbP qB
  have hcard_q : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
  have hbR2 : 2 ≤ bR :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
  have hbbP2_pos : 1 ≤ bbP ^ 2 := Nat.one_le_pow 2 bbP (by omega)
  have hb8 : 8 ≤ bR ^ 3 * bbP ^ 2 := by
    nlinarith [Nat.pow_le_pow_left hbR2 3, hbbP2_pos]
  have hS_le_R : S.length ≤ R.length := hS_sub.length_le
  have hR_pos : ∀ r ∈ R, 1 ≤ r := fun r hr ↦ (hR_prime r hr).one_le
  have htc_le : trialCoins ≤ 6 * R.length * bR := by
    dsimp only [trialCoins, rddfTrialCoins, rddfKBlock]
    have hbr_le : Computability.bitLen R.length ≤ bR := Computability.bitLen_mono (by omega)
    have h6 : 2 * Computability.bitLen R.length + 4 ≤ 6 * bR := by omega
    calc R.length * (2 * Computability.bitLen R.length + 4) ≤ R.length * (6 * bR) :=
          Nat.mul_le_mul_left _ h6
      _ = 6 * R.length * bR := by ring
  have hmin_tc10 : 2 * min trialCoins s.2.length + 10 ≤
      u.natDegree * (16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) := by
    have hm1 : min trialCoins s.2.length ≤ 6 * R.length * bR :=
      (min_le_left _ _).trans htc_le
    have hbR3 : bR ≤ bR ^ 3 * bbP ^ 2 :=
      (Nat.le_self_pow (by decide) bR).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2))
    have h1 : 12 * (R.length * bR) + 10 ≤ 16 * (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2) := by
      have : R.length * bR ≤ (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2) :=
        Nat.mul_le_mul (by omega) hbR3
      nlinarith
    calc 2 * min trialCoins s.2.length + 10
        ≤ 2 * (6 * R.length * bR) + 10 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm1) 10
      _ = 12 * (R.length * bR) + 10 := by ring
      _ ≤ 16 * (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2) := h1
      _ = 1 * (16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) := by ring
      _ ≤ u.natDegree * (16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) :=
          Nat.mul_le_mul_right _ (by omega)
  dsimp only [rddfTrialStepExpr, rddfTrialStepSem, liftS, s']
  by_cases hfound : s.1.1 = true
  · refine ⟨by simp [hfound, List.map_drop], ?_⟩
    simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listTake,
      bitCostExpr_listDrop, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, hfound, ↓reduceIte,
      bitCostExpr_pair, List.length_map]
    have h16_800 : 16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 ≤
        H_deg + 800 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 + 32 * bW ^ 2 * qB ^ 2 := by
      set K := (R.length + bP + 1) * bR ^ 3 * bbP ^ 2
      have hk1 : 16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 = 16 * K := by ring
      have hk2 : 800 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 = 800 * K := by ring
      rw [hk1, hk2]; omega
    have hub : u.natDegree * (16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) ≤
        u.natDegree * (H_deg + 800 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 +
          32 * bW ^ 2 * qB ^ 2) :=
      Nat.mul_le_mul_left _ h16_800
    linarith only [hmin_tc10, hub]
  · have hfound_f : s.1.1 = false := Bool.eq_false_iff.mpr hfound
    set tc := s.2.take trialCoins
    set S' := fisherYatesSample S c'_S k_block tc
    have hS'_sub : S'.Subperm R := (fisherYatesSample_subperm S c'_S k_block tc).trans hS_sub
    have hS'_pos : ∀ r ∈ S', 1 ≤ r := fun r hr ↦ hR_pos r (hS'_sub.subset hr)
    have hP'_le_P : S'.prod ≤ P :=
      (Nat.le_of_dvd (List.one_le_prod_of_one_le hR_pos) (subperm_prod_dvd_rddf hS'_sub)).trans hP
    have hfy := fisherYatesSampleProg_spec F mc S c'_S k_block tc
    have hfy_ev : Computability.evalExpr F
        (fisherYatesSampleProg.expr
          (S.map ULift.up, ((ULift.up c'_S, ULift.up k_block), tc.map ULift.up))) =
        S'.map ULift.up := by
      have h := evalExpr_prog fisherYatesSampleProg (R := F) (β := List ℕ)
        (S, ((c'_S, k_block), tc))
      change Computability.evalExpr F (fisherYatesSampleProg.expr _) =
        (fisherYatesSampleProg.eval F _).map ULift.up at h
      exact h.trans (congrArg (List.map ULift.up) hfy.1)
    have hfy_c : Computability.bitCostExpr F mc
        (fisherYatesSampleProg.expr
          (S.map ULift.up, ((ULift.up c'_S, ULift.up k_block), tc.map ULift.up))) =
        fisherYatesSampleProg.bitCost F mc (S, ((c'_S, k_block), tc)) :=
      bitCostExpr_prog mc fisherYatesSampleProg (R := F) (S, ((c'_S, k_block), tc))
    have hbp := balancedNatProdProg_spec (F := F) mc S' hS'_pos
    have hbp_ev : Computability.evalExpr F (balancedNatProdProg.expr (S'.map ULift.up)) =
        ULift.up S'.prod := by
      have h := evalExpr_prog balancedNatProdProg (R := F) (β := ℕ) S'
      change Computability.evalExpr F (balancedNatProdProg.expr _) =
        ULift.up (balancedNatProdProg.eval F S') at h
      exact h.trans (congrArg ULift.up hbp.1)
    have hbp_c : Computability.bitCostExpr F mc (balancedNatProdProg.expr (S'.map ULift.up)) =
        balancedNatProdProg.bitCost F mc S' :=
      bitCostExpr_prog mc balancedNatProdProg (R := F) S'
    have hhq_ev : Computability.evalExpr F (highQPowerProg.expr (u, ULift.up S'.prod)) =
        X ^ (Fintype.card F ^ S'.prod) %ₘ u := by
      have h := evalExpr_prog highQPowerProg (R := F) (β := F[X]) (u, S'.prod)
      change Computability.evalExpr F (highQPowerProg.expr _) =
        highQPowerProg.eval F (u, S'.prod) at h
      exact h.trans (highQPowerProg_eval hu_mon _)
    have hhq_c : Computability.bitCostExpr F mc (highQPowerProg.expr (u, ULift.up S'.prod)) =
        highQPowerProg.bitCost F mc (u, S'.prod) :=
      bitCostExpr_prog mc highQPowerProg (R := F) (u, S'.prod)
    have hfy_ub : fisherYatesSampleProg.bitCost F mc (S, ((c'_S, k_block), tc)) ≤
        u.natDegree * (600 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) := by
      have hk_bR : k_block + Computability.bitLen (S.length + 2) + 2 ≤ 6 * bR := by
        dsimp only [k_block, rddfKBlock]
        have h1 : Computability.bitLen R.length ≤ bR := Computability.bitLen_mono (by omega)
        have h2 : Computability.bitLen (S.length + 2) ≤ bR :=
          Computability.bitLen_mono (by omega)
        omega
      have hc'_le : c'_S + 1 ≤ R.length + 1 :=
        Nat.add_le_add_right ((Nat.sub_le _ _).trans hS_le_R) 1
      have hsq : (k_block + Computability.bitLen (S.length + 2) + 2) ^ 2 ≤ 18 * bR ^ 3 := by
        calc (k_block + Computability.bitLen (S.length + 2) + 2) ^ 2
            ≤ (6 * bR) ^ 2 := Nat.pow_le_pow_left hk_bR 2
          _ = 18 * (2 * bR ^ 2) := by ring
          _ ≤ 18 * bR ^ 3 := Nat.mul_le_mul_left 18 (by
              calc 2 * bR ^ 2 ≤ bR * bR ^ 2 := Nat.mul_le_mul_right _ hbR2
                _ = bR ^ 3 := by ring)
      have h1 : S.length + 25 + 32 * (c'_S + 1) *
          (k_block + Computability.bitLen (S.length + 2) + 2) ^ 2 ≤
          600 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 := by
        have hmul : 32 * (c'_S + 1) *
            (k_block + Computability.bitLen (S.length + 2) + 2) ^ 2 ≤
            576 * (R.length + 1) * bR ^ 3 := by
          calc _ ≤ 32 * (R.length + 1) * (18 * bR ^ 3) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 32 hc'_le) hsq
            _ = 576 * (R.length + 1) * bR ^ 3 := by ring
        have hm2 : 576 * (R.length + 1) * bR ^ 3 ≤
            576 * (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2) := by
          calc 576 * (R.length + 1) * bR ^ 3
              = 576 * (R.length + 1) * (bR ^ 3 * 1) := by ring
            _ ≤ 576 * (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 576 (by omega))
                  (Nat.mul_le_mul_left _ hbbP2_pos)
        have hm3 : S.length + 25 ≤ 24 * (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2) := by
          calc S.length + 25 ≤ 25 * (R.length + bP + 1) := by omega
            _ ≤ 3 * (R.length + bP + 1) * 8 + (R.length + bP + 1) * 8 := by omega
            _ = 4 * (R.length + bP + 1) * 8 := by ring
            _ ≤ 24 * (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hb8
        linarith only [hmul, hm2, hm3]
      exact (hfy.2.trans h1).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hbp_ub : balancedNatProdProg.bitCost F mc S' ≤
        u.natDegree * (96 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) := by
      have hlen_S' : S'.length ≤ R.length := hS'_sub.length_le
      have hbP' : Computability.bitLen (S'.prod + 2) ≤ bP :=
        Computability.bitLen_mono (Nat.add_le_add_right hP'_le_P 2)
      have hbR' : (Computability.bitLen (S'.length + 2)) ^ 3 ≤ bR ^ 3 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono (Nat.add_le_add_right hlen_S' 2)) 3
      have hbbP' : (Computability.bitLen (Computability.bitLen (S'.prod + 2))) ^ 2 ≤ bbP ^ 2 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono hbP') 2
      have hsum_le : S'.length + Computability.bitLen (S'.prod + 2) + 1 ≤ R.length + bP + 1 :=
        Nat.add_le_add_right (Nat.add_le_add hlen_S' hbP') 1
      have h1 : 48 * (S'.length + Computability.bitLen (S'.prod + 2) + 1) *
          (Computability.bitLen (S'.length + 2)) ^ 3 *
          (Computability.bitLen (Computability.bitLen (S'.prod + 2))) ^ 2 ≤
          48 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 48 hsum_le) hbR') hbbP'
      calc balancedNatProdProg.bitCost F mc S'
          ≤ 48 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2 := hbp.2.trans h1
        _ = 1 * (48 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) := by ring
        _ ≤ u.natDegree * (96 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) :=
            Nat.mul_le_mul (by omega)
              (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
    have hhq_ub : highQPowerProg.bitCost F mc (u, S'.prod) ≤ u.natDegree * H_deg :=
      hHQ u hu_mon (by omega) hu_le_w S'.prod hP'_le_P
    have hpoly_ub := rddfTrialStep_poly_cost_ub hu_mon hd2 hu_le_w S'.prod
    refine ⟨?_, ?_⟩
    · simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_listTake,
        evalExpr_listDrop, ← List.map_take, ← List.map_drop, hfound_f, evalExpr_ite,
        Bool.false_eq_true, ↓reduceIte, evalExpr_pair]
      rw [hfy_ev, hbp_ev, hhq_ev]
      simp only [evalExpr_polyX, evalExpr_polySub, evalExpr_polyMonicGcd,
        evalExpr_polyDeg, evalExpr_natMul, evalExpr_natLe, decide_eq_true_eq,
        evalExpr_boolLit]
      dsimp only [rddfTrialCand, S', tc, c'_S]
      by_cases hdeg : u.natDegree ≤
          8 * (Computability.monicGcd
            (X ^ (Fintype.card F ^
              (fisherYatesSample S (S.length - S.length / (4 * L0)) k_block
                (s.2.take trialCoins)).prod) %ₘ u - X) u).natDegree <;>
        simp [hdeg]
    · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_listTake,
        bitCostExpr_listDrop, bitCostExpr_ite, evalExpr_fst, evalExpr_snd, evalExpr_listTake,
        evalExpr_listDrop, ← List.map_take, ← List.map_drop, hfound_f, Bool.false_eq_true,
        ↓reduceIte, bitCostExpr_pair, evalExpr_pair, List.length_map]
      rw [hfy_c, hfy_ev, hbp_c, hbp_ev, hhq_c, hhq_ev]
      simp only [bitCostExpr_polyX, bitCostExpr_polySub,
        bitCostExpr_polyMonicGcd, bitCostExpr_polyDeg, bitCostExpr_natMul, bitCostExpr_natLe,
        evalExpr_polyX, evalExpr_polySub, evalExpr_polyMonicGcd, evalExpr_polyDeg,
        evalExpr_natMul, evalExpr_natLe, bitCostExpr_boolLit, hcard_q]
      set h := X ^ (Fintype.card F ^ S'.prod) %ₘ u
      set w' := Computability.monicGcd (h - X) u
      have hite_b : (if decide (u.natDegree ≤ 8 * w'.natDegree) = true
          then 1 + (1 + (1 + 1)) else 1) ≤ 6 := by split_ifs <;> omega
      have hbl8 : Computability.bitLen 8 = 4 := by decide
      have h8_u : 30 ≤ u.natDegree * (16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) := by
        calc 30 ≤ 2 * (16 * 1 * 8) := by decide
          _ ≤ u.natDegree * (16 * (R.length + bP + 1) * (bR ^ 3 * bbP ^ 2)) :=
              Nat.mul_le_mul hd2 (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) hb8)
          _ = u.natDegree * (16 * (R.length + bP + 1) * bR ^ 3 * bbP ^ 2) := by ring
      change qB + max (Computability.degSize h) (Computability.degSize (X : F[X])) * qB +
          Computability.fastPolyOpCost
            (max (Computability.degSize (h - X)) (Computability.degSize u)) qB +
          Computability.degSize u * qB + Computability.degSize w' * qB +
          Computability.fastIntOpCost 8 w'.natDegree +
          max (Computability.bitLen u.natDegree) (Computability.bitLen (8 * w'.natDegree)) + 25 ≤
          u.natDegree * (32 * bW ^ 2 * qB ^ 2) at hpoly_ub
      have hcomb := rddf_comb_arith u.natDegree H_deg
        ((R.length + bP + 1) * bR ^ 3 * bbP ^ 2) (bW ^ 2 * qB ^ 2)
      simp only [← mul_assoc] at hcomb hfy_ub hbp_ub h8_u hmin_tc10 hpoly_ub ⊢
      linarith only [hfy_ub, hbp_ub, hhq_ub, hpoly_ub, hmin_tc10, hite_b, hbl8, h8_u, hcomb]

/-- Semantic multi-trial outcome on `(u, S)` consuming `nc`. -/
def rddfNodeTrialsSem {F : Type u} [Field F] [Fintype F]
    (u : F[X]) (S : List ℕ) (L0 k_block trialCoins T_trials : ℕ) (nc : List Bool) :
    Bool × (F[X] × List ℕ) :=
  (Computability.natIterVal T_trials ((false, ((1 : F[X]), ([] : List ℕ))), nc)
    (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)).1

lemma rddfNodeTrialsSem_eq {F : Type u} [Field F] [Fintype F]
    (u : F[X]) (S : List ℕ) (L0 k_block trialCoins T_trials : ℕ) (nc : List Bool) :
    rddfNodeTrialsSem u S L0 k_block trialCoins T_trials nc =
      (Computability.natIterVal T_trials ((false, ((1 : F[X]), ([] : List ℕ))), nc)
        (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)).1 := by rfl

lemma rddfTrialCand_fst {F : Type u} [Field F] [Fintype F]
    {u : F[X]} (hu_mon : u.Monic) (S : List ℕ) (L0 k_block : ℕ) (tc : List Bool) :
    (rddfTrialCand u S L0 k_block tc).1 =
      Computability.monicGcd
        (X ^ (Fintype.card F ^
          (fisherYatesSample S (S.length - S.length / (4 * L0)) k_block tc).prod) - X) u :=
  monicGcd_modByMonic_sub_X hu_mon

lemma rddfTrialCand_props {F : Type u} [Field F] [Fintype F]
    {u : F[X]} (hu_mon : u.Monic) (hu_sq : Squarefree u)
    {S R : List ℕ} (hS_sub : S.Subperm R) (L0 k_block : ℕ) (tc : List Bool) :
    let cand := rddfTrialCand u S L0 k_block tc
    cand.1.Monic ∧ Squarefree cand.1 ∧ cand.1 ∣ u ∧
      cand.2.Subperm S ∧ cand.2.Subperm R ∧
      cand.2.length = min (S.length - S.length / (4 * L0)) S.length ∧
      (∀ p : F[X], Irreducible p → p ∣ cand.1 → p.natDegree ∣ cand.2.prod) := by
  dsimp only [rddfTrialCand]
  set c'_S := S.length - S.length / (4 * L0)
  set S' := fisherYatesSample S c'_S k_block tc
  set h := X ^ (Fintype.card F ^ S'.prod) %ₘ u
  set w' := Computability.monicGcd (h - X) u
  have hw'_eq : w' = Computability.monicGcd (X ^ (Fintype.card F ^ S'.prod) - X) u :=
    monicGcd_modByMonic_sub_X hu_mon
  have hw'_mon : w'.Monic := Computability.monic_monicGcd (Or.inr hu_mon.ne_zero)
  have hw'_dvd : w' ∣ u := Computability.monicGcd_dvd_right _ _
  have hw'_sq : Squarefree w' := hu_sq.squarefree_of_dvd hw'_dvd
  have hS'_subS : S'.Subperm S := fisherYatesSample_subperm S c'_S k_block tc
  refine ⟨hw'_mon, hw'_sq, hw'_dvd, hS'_subS, hS'_subS.trans hS_sub,
    length_fisherYatesSample S c'_S k_block tc, fun p hp hpw' ↦ ?_⟩
  rw [hw'_eq, monicGcd_X_pow_card_pow_sub_X hu_mon hu_sq,
    irreducible_dvd_dvdDegFactor_iff hu_mon.ne_zero hp] at hpw'
  exact hpw'.2

lemma rddfNodeTrialsSem_props {F : Type u} [Field F] [Fintype F]
    {u : F[X]} (hu_mon : u.Monic) (hu_sq : Squarefree u)
    {S R : List ℕ} (hS_sub : S.Subperm R) (L0 k_block trialCoins T_trials : ℕ) (nc : List Bool) :
    let fb := rddfNodeTrialsSem u S L0 k_block trialCoins T_trials nc
    fb.1 = true →
      fb.2.1.Monic ∧ Squarefree fb.2.1 ∧ fb.2.1 ∣ u ∧
        u.natDegree ≤ 8 * fb.2.1.natDegree ∧
        fb.2.2.Subperm S ∧ fb.2.2.Subperm R ∧
        fb.2.2.length = S.length - S.length / (4 * L0) ∧
        (∀ p : F[X], Irreducible p → p ∣ fb.2.1 → p.natDegree ∣ fb.2.2.prod) := by
  dsimp only [rddfNodeTrialsSem]
  suffices hinv : ∀ t : ℕ,
      let st := Computability.natIterVal t ((false, ((1 : F[X]), ([] : List ℕ))), nc)
        (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)
      st.1.1 = true →
        st.1.2.1.Monic ∧ Squarefree st.1.2.1 ∧ st.1.2.1 ∣ u ∧
          u.natDegree ≤ 8 * st.1.2.1.natDegree ∧
          st.1.2.2.Subperm S ∧ st.1.2.2.Subperm R ∧
          st.1.2.2.length = S.length - S.length / (4 * L0) ∧
          (∀ p : F[X], Irreducible p → p ∣ st.1.2.1 → p.natDegree ∣ st.1.2.2.prod) from
    hinv T_trials
  intro t; induction t with
  | zero => dsimp only; intro h; cases h
  | succ t ih =>
    dsimp only
    rw [natIterVal_succ]
    set prev := Computability.natIterVal t ((false, ((1 : F[X]), ([] : List ℕ))), nc)
      (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)
    dsimp only [rddfTrialStepSem]
    by_cases hp : prev.1.1 = true
    · simp only [hp, ↓reduceIte]; exact fun _ ↦ ih hp
    · have hpf : prev.1.1 = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hdeg
      · intro _
        obtain ⟨hm, hsq, hdvd, hsubS, hsubR, hlen, hirr⟩ :=
          rddfTrialCand_props hu_mon hu_sq hS_sub L0 k_block (prev.2.take trialCoins)
        exact ⟨hm, hsq, hdvd, hdeg, hsubS, hsubR,
          hlen.trans (min_eq_left (Nat.sub_le _ _)), hirr⟩
      · intro h; cases h

end RandomizedDDF

end Papers.arxiv_2511_10851
