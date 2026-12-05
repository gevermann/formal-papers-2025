module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.MPCPhaseAnnotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPC Phase Stage AB: Active Degrees, Freezing, and Frozen Early-Return

Implements Stage AB (`mpcPhaseStageAB`) of one parallel Algorithm 2 phase over `K_z` simultaneous
`z`-guesses: active-mask edge annotation, active-degree aggregation (`vecAddMonoid K_z`), freezing
threshold computation, global `(|S|, |T|, |F₁|, |F₂|)` reduction with `mpcFrozenEarlyCond`
evaluation, and frozen-mask edge annotation, with unconditional `ValidOn` and exact faithfulness
(`mpcPhaseStageAB_spec`).
-/

public section

namespace Papers.arxiv_2509_21729

section StageAB

/-- Round count of `mpcPhaseStageAB`. -/
abbrev stageABRounds (H D_key : ℕ) : ℕ :=
  ((D_key * (H + H + 1) + (H + H) + 1) + (D_key * (H + H + 1) + (H + H) + 1)) +
  (D_key * (H + H + 1) + (H + H + 1)) + (H + H) +
  ((D_key * (H + H + 1) + (H + H) + 1) + (D_key * (H + H + 1) + (H + H) + 1))

/-- Stage AB of one Algorithm 2 MPC phase: annotates active edge masks, computes exact active
degrees and frozen vertex bitmasks across all `K_z` guesses, evaluates global `(|S|, |T|, |F₁|,
|F₂|)` and `mpcFrozenEarlyCond`, and annotates frozen edge masks. -/
noncomputable def mpcPhaseStageAB {N S : ℕ} (hN_pos : 0 < N)
    (H B D_key n_V E_cap K_z b : ℕ) (α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) :
    MPCProtocol N S (stageABRounds H D_key) (Fin N → List ℕ) :=
  let W_mask := K_z / b + 1
  let prepA : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let st := phaseStateCodec.decode raw
      encPair raw (encPair (encNatPairs (st.edges.take E_cap)) (st.activeBits.take W_mask))
  let annAct := mpcAnnotateMaskPair (N := N) (S := S) H B D_key n_V E_cap W_mask
  let prepB1 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let st := phaseStateCodec.decode p1.1
      let es := st.edges.take E_cap
      let actP := decPair p1.2
      let actL := decWordLists actP.1
      let actR := decWordLists actP.2
      let sent : List (ℕ × List ℕ) := if p.val < 2 * n_V then [(2 * p.val + 1, [])] else []
      let edgeRecs : List (ℕ × List ℕ) :=
        (List.finRange es.length).flatMap fun i ↦
          let e := es[i.val]'(i.isLt)
          let mL := actL.getD i.val []
          let mR := actR.getD i.val []
          let both := packBits K_z b fun g ↦
            testPackedBit b mL g.val && testPackedBit b mR g.val
          [(2 * e.1, both), (2 * (n_V + e.2), both)]
      carryRecsCodec.encode (raw, sent ++ edgeRecs)
  let mkDeg : List ℕ → (Fin K_z → ℕ) := fun pay g ↦
    if testPackedBit b pay g.val then 1 else 0
  let dst : ℕ → Fin N := fun k ↦ if h : k < N then ⟨k, h⟩ else ⟨0, hN_pos⟩
  let degP := mpcKeySortAggDeliver (N := N) (S := S) (vecAddMonoid K_z)
    H B (2 * E_cap + 1) D_key mkDeg dst
  let finB1 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let deg := (vecAddMonoid K_z).codec.decode p1.2
      let st := phaseStateCodec.decode (decPair p1.1).1
      let D := DOf (st.bsCarry.getD 0 0)
      let frz : List ℕ :=
        if p.val < n_V then
          packBits K_z b fun g ↦
            let _ := Classical.propDecidable (D / (2 * zOf g) * α < (deg g : ℝ))
            testPackedBit b st.activeBits g.val && decide (D / (2 * zOf g) * α < (deg g : ℝ))
        else if p.val < 2 * n_V then
          packBits K_z b fun g ↦
            let _ := Classical.propDecidable (D * zOf g / 2 * α < (deg g : ℝ))
            testPackedBit b st.activeBits g.val && decide (D * zOf g / 2 * α < (deg g : ℝ))
        else List.replicate W_mask 0
      encPair p1.1 frz
  let prepB2 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let st := phaseStateCodec.decode (decPair p1.1).1
      let frz := p1.2
      let vec : Fin (4 * K_z) → ℕ := fun idx ↦
        let kind := idx.val / K_z
        let g := idx.val % K_z
        if kind = 0 then
          if p.val < n_V && testPackedBit b st.activeBits g then 1 else 0
        else if kind = 1 then
          if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && testPackedBit b st.activeBits g then 1
          else 0
        else if kind = 2 then
          if p.val < n_V && testPackedBit b frz g then 1 else 0
        else
          if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && testPackedBit b frz g then 1 else 0
      encPair raw ((vecAddMonoid (4 * K_z)).codec.encode vec)
  let redB2 := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid (4 * K_z)) H B
  let finB2 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let prev := xs.getD 0 []
      let tot := (vecAddMonoid (4 * K_z)).codec.decode (xs.getD 1 [])
      let f1Cards := (List.finRange K_z).map fun g ↦ tot ⟨2 * K_z + g.val, by omega⟩
      let f2Cards := (List.finRange K_z).map fun g ↦ tot ⟨3 * K_z + g.val, by omega⟩
      let frzEarly := packBits K_z b fun g ↦
        let sC : ℝ := (tot ⟨g.val, by omega⟩ : ℝ)
        let tC : ℝ := (tot ⟨K_z + g.val, by omega⟩ : ℝ)
        let f1C : ℝ := (tot ⟨2 * K_z + g.val, by omega⟩ : ℝ)
        let f2C : ℝ := (tot ⟨3 * K_z + g.val, by omega⟩ : ℝ)
        let prop := zOf g * Real.sqrt (sC * tC) / α ≤ f1C ∨
          Real.sqrt (sC * tC) / (zOf g * α) ≤ f2C
        let _ := Classical.propDecidable prop
        decide prop
      let pPrev := decPair prev
      let st := phaseStateCodec.decode (decPair pPrev.1).1
      let carryB := encWordLists [prev, frzEarly, f1Cards, f2Cards]
      encPair carryB (encPair (encNatPairs (st.edges.take E_cap)) (pPrev.2.take W_mask))
  let annFrz := mpcAnnotateMaskPair (N := N) (S := S) H B D_key n_V E_cap W_mask
  let finAB : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p1 := decPair raw
      let cb := decWordLists p1.1
      let prev := decPair (cb.getD 0 [])
      let stepA := decPair prev.1
      let actP := decPair stepA.2
      let frzP := decPair p1.2
      stageABCodec.encode
        ⟨stepA.1, decWordLists actP.1, decWordLists actP.2, prev.2,
          cb.getD 1 [], cb.getD 2 [], cb.getD 3 [], decWordLists frzP.1, decWordLists frzP.2⟩
  (((((((((prepA.seq annAct).seq prepB1).seq degP).seq finB1).seq prepB2).seq redB2).seq
    finB2).seq annFrz).seq finAB).castRounds (by dsimp only [stageABRounds]; omega)

/-- Full specification of `mpcPhaseStageAB`: strict `ValidOn` unconditionally, exact freezing sets
`frozenLeft`/`frozenRight`, exact `f1Cards`/`f2Cards`, exact `mpcFrozenEarlyCond` flags, and exact
active/frozen edge mask annotations. -/
theorem mpcPhaseStageAB_spec {V : Type*} {N S H B D_key n_V E_cap K_z b W_ext : ℕ}
    (hN_pos : 0 < N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hKz : 1 ≤ K_z) (hb : 1 ≤ b) (hkey_bound : 4 * n_V ≤ B ^ D_key)
    (eV : V ≃ Fin n_V) (G : Digraph V) (α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (curIdx : ℕ) (st : Fin N → PhaseMachineState)
    (hidx : ∀ p, (st p).bsCarry.getD 0 0 = curIdx)
    (hrep : EdgePartitionRep eV G fun p ↦ (st p).edges)
    (hbs : ∀ p, (st p).bsCarry.length ≤ W_ext)
    (he_len : ∀ p, (st p).edges.length ≤ E_cap)
    (ha_len : ∀ p, (st p).activeBits.length ≤ K_z / b + 1)
    (hp_len : ∀ p, (st p).potActiveBits.length ≤ K_z / b + 1)
    (hf_len : ∀ p, (st p).potFoundBits.length ≤ K_z / b + 1)
    (hS1 :
      let W_mask := K_z / b + 1
      let W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
      let W_big := W_phase + 4 * (E_cap * (W_mask + 1)) + 8 * W_mask + 2 * K_z + 30
      let R_max := 2 * E_cap + 1
      let W_pay := max 3 (W_mask + 1)
      W_big + 4 * E_cap + R_max * (W_pay + W_mask + 6) +
        (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) ≤ S)
    (hS2 :
      let W_mask := K_z / b + 1
      B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2) ≤ S)
    (hS3 :
      let W_mask := K_z / b + 1
      K_z + 2 + (2 * E_cap + 1) * (max 3 (W_mask + 1) + 3) ≤ S)
    (hS4 :
      let W_mask := K_z / b + 1
      max (K_z + 2) (K_z * (W_mask + 1) + 2) ≤ S) :
    let W_mask := K_z / b + 1
    let input := fun p ↦ phaseStateCodec.encode (st p)
    let P := mpcPhaseStageAB (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b α DOf zOf
    P.ValidOn input ∧
    ∃ out : Fin N → StageABOut,
      (∀ p, P.finalState input p = stageABCodec.encode (out p)) ∧
      (∀ p, (out p).phaseRaw = input p) ∧
      (∀ p, (out p).frzBits.length = W_mask ∧ (out p).frzEarlyBits.length = W_mask ∧
        (out p).f1Cards.length = K_z ∧ (out p).f2Cards.length = K_z) ∧
      (∀ p, (out p).edgeActL = ((st p).edges.map fun e ↦
        if h : e.1 < N then (st ⟨e.1, h⟩).activeBits else [])) ∧
      (∀ p, (out p).edgeActR = ((st p).edges.map fun e ↦
        if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).activeBits else [])) ∧
      (∀ p, (out p).edgeFrzL = ((st p).edges.map fun e ↦
        if h : e.1 < N then (out ⟨e.1, h⟩).frzBits else [])) ∧
      (∀ p, (out p).edgeFrzR = ((st p).edges.map fun e ↦
        if h : n_V + e.2 < N then (out ⟨n_V + e.2, h⟩).frzBits else [])) ∧
      ∀ g : Fin K_z,
        let D := DOf curIdx
        let S_g := leftSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val
        let T_g := rightSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val
        let F₁ := frozenLeft G S_g T_g (D / (2 * zOf g)) α
        let F₂ := frozenRight G S_g T_g (D * zOf g / 2) α
        leftSetOf eV hn_V b (fun p ↦ (out p).frzBits) g.val = F₁ ∧
        rightSetOf eV hn_V b (fun p ↦ (out p).frzBits) g.val = F₂ ∧
        (∀ p, (out p).f1Cards.getD g.val 0 = F₁.card) ∧
        (∀ p, (out p).f2Cards.getD g.val 0 = F₂.card) ∧
        (∀ p, testPackedBit b (out p).frzEarlyBits g.val = true ↔
          mpcFrozenEarlyCond S_g T_g F₁ F₂ (zOf g) α) := by
  classical
  intro W_mask input P
  set D := DOf curIdx
  set W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
  set W_big := W_phase + 4 * (E_cap * (W_mask + 1)) + 8 * W_mask + 2 * K_z + 30
  set R_max := 2 * E_cap + 1
  set W_pay := max 3 (W_mask + 1)
  change W_big + 4 * E_cap + R_max * (W_pay + W_mask + 6) +
    (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) ≤ S at hS1
  change B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2) ≤ S at hS2
  change K_z + 2 + R_max * (W_pay + 3) ≤ S at hS3
  change max (K_z + 2) (K_z * (W_mask + 1) + 2) ≤ S at hS4
  have hWm_le : W_mask ≤ K_z + 1 := by
    have : K_z / b ≤ K_z := Nat.div_le_self K_z b
    dsimp only [W_mask]; omega
  have hin_le : ∀ p, (input p).length ≤ W_phase := fun p ↦
    phaseStateCodec_length_le W_ext E_cap W_mask (st p) (hbs p) (he_len p) (ha_len p)
      (hp_len p) (hf_len p)
  -- Step 1: `prepA` + `annAct`
  let prepA : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let s := phaseStateCodec.decode raw
      encPair raw (encPair (encNatPairs (s.edges.take E_cap)) (s.activeBits.take W_mask))
  set stA0 : Fin N → List ℕ := fun p ↦
    encPair (input p) (encPair (encNatPairs (st p).edges) (st p).activeBits)
  have hprepA_st : prepA.finalState input = stA0 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [prepA, stA0, input]
    rw [phaseStateCodec.left_inv, List.take_of_length_le (he_len p),
      List.take_of_length_le (ha_len p)]
  have hprepA_valid : prepA.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin_le p).trans (by omega))
    intro p
    have hst := congrFun hprepA_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; dsimp only [stA0]
    rw [encPair_length, encPair_length, encNatPairs_length]
    have := hin_le p; have := he_len p; have := ha_len p; omega
  let annAct := mpcAnnotateMaskPair (N := N) (S := S) H B D_key n_V E_cap W_mask
  have hW_mask_le_max : W_mask + 4 ≤ max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) := by omega
  have hannAct_S1 :
      (W_phase + 4 + 4 * E_cap + 2 * W_mask + E_cap * (W_mask + 1)) + 2 +
      (E_cap + 1) * (W_pay + W_mask + 6) + (3 + H * B) * max (B + 1) (W_mask + 4) ≤ S := by
    have h1 : (E_cap + 1) * (W_pay + W_mask + 6) ≤ R_max * (W_pay + W_mask + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 + H * B) * max (B + 1) (W_mask + 4) ≤
        (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) :=
      Nat.mul_le_mul_left _ (max_le (le_max_left _ _) hW_mask_le_max)
    omega
  have hann_S2 : B * (2 * max B (W_mask + 3) + 2) ≤ S := by
    have : 2 * max B (W_mask + 3) + 2 ≤
        2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  have hann_S3 : (E_cap + 1) * (W_pay + 3) ≤ S := by
    have : (E_cap + 1) * (W_pay + 3) ≤ R_max * (W_pay + 3) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨hannAct_valid, hannAct_fin⟩ :=
    mpcAnnotateMaskPair_spec (N := N) (S := S) hH hB hN hn_V hkey_bound input
      (fun p ↦ (st p).edges) (fun p ↦ (st p).activeBits) hin_le he_len hrep.edges_lt ha_len
      hannAct_S1 hann_S2 hann_S3
  set edgeActL : Fin N → List (List ℕ) := fun p ↦
    (st p).edges.map fun e ↦ if h : e.1 < N then (st ⟨e.1, h⟩).activeBits else []
  set edgeActR : Fin N → List (List ℕ) := fun p ↦
    (st p).edges.map fun e ↦ if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).activeBits else []
  set stA : Fin N → List ℕ := fun p ↦
    encPair (input p) (encPair (encWordLists (edgeActL p)) (encWordLists (edgeActR p)))
  have hannAct_eq : annAct.finalState stA0 = stA := funext hannAct_fin
  have hedgeActL_ok : ∀ p, (edgeActL p).length ≤ E_cap ∧
      ∀ w ∈ edgeActL p, w.length ≤ W_mask :=
    fun p ↦ ⟨by simp [edgeActL, he_len p], fun w hw ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : e.1 < N
      · rw [dite_eq_left h]; exact ha_len _
      · rw [dite_eq_right h]; simp⟩
  have hedgeActR_ok : ∀ p, (edgeActR p).length ≤ E_cap ∧
      ∀ w ∈ edgeActR p, w.length ≤ W_mask :=
    fun p ↦ ⟨by simp [edgeActR, he_len p], fun w hw ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : n_V + e.2 < N
      · rw [dite_eq_left h]; exact ha_len _
      · rw [dite_eq_right h]; simp⟩
  have hstA_le : ∀ p, (stA p).length ≤ W_phase + 2 * (E_cap * (W_mask + 1)) + 2 := fun p ↦ by
    dsimp only [stA]; rw [encPair_length, encPair_length]
    have := hin_le p
    have := encWordLists_length_le_mul E_cap W_mask (edgeActL p)
      (hedgeActL_ok p).1 (hedgeActL_ok p).2
    have := encWordLists_length_le_mul E_cap W_mask (edgeActR p)
      (hedgeActR_ok p).1 (hedgeActR_ok p).2
    omega
  -- Step 2: `prepB1` + `degP` (`mpcKeySortAggDeliver (vecAddMonoid K_z)`)
  set bothOf : ℕ × ℕ → List ℕ := fun e ↦
    packBits K_z b fun g ↦
      testPackedBit b (if h : e.1 < N then (st ⟨e.1, h⟩).activeBits else []) g.val &&
      testPackedBit b (if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).activeBits else []) g.val
  set recsB1 : Fin N → List (ℕ × List ℕ) := fun p ↦
    (if p.val < 2 * n_V then [(2 * p.val + 1, [])] else []) ++
    ((st p).edges.flatMap fun e ↦ [(2 * e.1, bothOf e), (2 * (n_V + e.2), bothOf e)])
  let prepB1 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let s := phaseStateCodec.decode p1.1
      let es := s.edges.take E_cap
      let actP := decPair p1.2
      let actL := decWordLists actP.1
      let actR := decWordLists actP.2
      let sent : List (ℕ × List ℕ) := if p.val < 2 * n_V then [(2 * p.val + 1, [])] else []
      let edgeRecs : List (ℕ × List ℕ) :=
        (List.finRange es.length).flatMap fun i ↦
          let e := es[i.val]'(i.isLt)
          let mL := actL.getD i.val []
          let mR := actR.getD i.val []
          let both := packBits K_z b fun g ↦
            testPackedBit b mL g.val && testPackedBit b mR g.val
          [(2 * e.1, both), (2 * (n_V + e.2), both)]
      carryRecsCodec.encode (raw, sent ++ edgeRecs)
  have hprepB1_st :
      prepB1.finalState stA = fun p ↦ carryRecsCodec.encode (stA p, recsB1 p) := by
    funext p
    rw [MPCProtocol.localStep_finalState]
    dsimp only [prepB1, stA, recsB1]
    rw [decPair_encPair, decPair_encPair, decWordLists_encWordLists, decWordLists_encWordLists,
      phaseStateCodec.left_inv, List.take_of_length_le (he_len p)]
    congr 2
    rw [← flatMap_finRange_getElem
      (fun e ↦ [(2 * e.1, bothOf e), (2 * (n_V + e.2), bothOf e)]) (st p).edges]
    congr 1
    apply List.flatMap_congr
    intro i _
    have hgetL : (edgeActL p).getD i.val [] =
        if h : ((st p).edges[i.val]'i.isLt).1 < N then
          (st ⟨((st p).edges[i.val]'i.isLt).1, h⟩).activeBits
        else [] := by
      dsimp only [edgeActL]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem i.isLt]
      simp
    have hgetR : (edgeActR p).getD i.val [] =
        if h : n_V + ((st p).edges[i.val]'i.isLt).2 < N then
          (st ⟨n_V + ((st p).edges[i.val]'i.isLt).2, h⟩).activeBits
        else [] := by
      dsimp only [edgeActR]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem i.isLt]
      simp
    rw [hgetL, hgetR]
  have hrecsB1_len : ∀ p, (recsB1 p).length ≤ R_max := fun p ↦ by
    dsimp only [recsB1]
    rw [List.length_append]
    have hfm : ∀ l : List (ℕ × ℕ),
        (l.flatMap fun e ↦ [(2 * e.1, bothOf e), (2 * (n_V + e.2), bothOf e)]).length =
          2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih]; omega
    rw [hfm]
    have := he_len p
    split_ifs <;> simp <;> omega
  have hrecsB1_pay : ∀ p, ∀ r ∈ recsB1 p, r.2.length ≤ W_mask := fun p r hr ↦ by
    dsimp only [recsB1] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · split_ifs at h1
      · rw [List.mem_singleton.mp h1]; simp
      · simp at h1
    · rw [List.mem_flatMap] at h2
      obtain ⟨e, _, he⟩ := h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact (packBits_length K_z b _).le
  have hrecsB1_keys : ∀ p, ∀ r ∈ recsB1 p, r.1 < B ^ D_key := fun p r hr ↦ by
    dsimp only [recsB1] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · split_ifs at h1 with hpn
      · rw [List.mem_singleton.mp h1]; omega
      · simp at h1
    · rw [List.mem_flatMap] at h2
      obtain ⟨e, he_m, hr_m⟩ := h2
      have hlt := hrep.edges_lt p e he_m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_m
      rcases hr_m with rfl | rfl <;> omega
  have hprepB1_valid : prepB1.ValidOn stA := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hstA_le p).trans (by omega))
    intro p
    have hst := congrFun hprepB1_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := carryRecsCodec_length_le (stA p) (recsB1 p)
      (W_phase + 2 * (E_cap * (W_mask + 1)) + 2) R_max W_mask (hstA_le p) (hrecsB1_len p)
      (hrecsB1_pay p)
    have h2 : R_max * (W_mask + 2) ≤ R_max * (W_pay + W_mask + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  let mkDeg : List ℕ → (Fin K_z → ℕ) := fun pay g ↦
    if testPackedBit b pay g.val then 1 else 0
  let dst : ℕ → Fin N := fun k ↦ if h : k < N then ⟨k, h⟩ else ⟨0, hN_pos⟩
  have huniq_B1 :
      ((((List.finRange N).flatMap recsB1).filter fun r ↦ decide (r.1 % 2 = 1)).map
        fun r ↦ dst (r.1 / 2)).Nodup := by
    have hfilt_p : ∀ p : Fin N,
        (recsB1 p).filter (fun r ↦ decide (r.1 % 2 = 1)) =
          if p.val < 2 * n_V then [(2 * p.val + 1, [])] else [] := by
      intro p
      dsimp only [recsB1]
      rw [List.filter_append]
      have hnil : (((st p).edges.flatMap fun e ↦
          [(2 * e.1, bothOf e), (2 * (n_V + e.2), bothOf e)]).filter
            fun r ↦ decide (r.1 % 2 = 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        rw [List.mem_flatMap] at hr
        obtain ⟨e, _, he⟩ := hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp
      rw [hnil, List.append_nil]
      split_ifs <;> simp
    rw [List.filter_flatMap]
    have hmap_eq : (((List.finRange N).flatMap fun p ↦
        (recsB1 p).filter fun r ↦ decide (r.1 % 2 = 1)).map fun r ↦ dst (r.1 / 2)) =
        (List.finRange N).filterMap fun p ↦ if p.val < 2 * n_V then some p else none := by
      rw [List.map_flatMap]
      have hgen : ∀ l : List (Fin N),
          l.flatMap (fun p ↦ ((recsB1 p).filter fun r ↦ decide (r.1 % 2 = 1)).map
            fun r ↦ dst (r.1 / 2)) =
          l.filterMap fun p ↦ if p.val < 2 * n_V then some p else none := by
        intro l
        induction l with
        | nil => simp
        | cons p ps ih =>
          rw [List.flatMap_cons, List.filterMap_cons, hfilt_p p, ih]
          by_cases hp : p.val < 2 * n_V
          · rw [ite_eq_left hp, ite_eq_left hp]
            simp only [List.map_singleton, List.singleton_append]
            have hdst : dst ((2 * p.val + 1) / 2) = p := by
              have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
              dsimp only [dst]; rw [hdiv, dite_eq_left p.isLt]
            rw [hdst]
          · rw [ite_eq_right hp, ite_eq_right hp]; simp
      exact hgen (List.finRange N)
    rw [hmap_eq]
    have hsub : ((List.finRange N).filterMap fun p ↦ if p.val < 2 * n_V then some p else none) =
        (List.finRange N).filter fun p ↦ decide (p.val < 2 * n_V) := by
      have hgen : ∀ l : List (Fin N),
          l.filterMap (fun p ↦ if p.val < 2 * n_V then some p else none) =
          l.filter fun p ↦ decide (p.val < 2 * n_V) := by
        intro l; induction l with
        | nil => simp
        | cons p ps ih =>
          rw [List.filterMap_cons, List.filter_cons, ih]
          by_cases hp : p.val < 2 * n_V
          · rw [ite_eq_left hp, decide_eq_true hp]; simp
          · rw [ite_eq_right hp, decide_eq_false hp]; simp
      exact hgen (List.finRange N)
    rw [hsub]
    exact (List.nodup_finRange N).filter _
  let degP := mpcKeySortAggDeliver (N := N) (S := S) (vecAddMonoid K_z)
    H B R_max D_key mkDeg dst
  have hdeg_S1 : (W_phase + 2 * (E_cap * (W_mask + 1)) + 2) + 2 + R_max * (W_mask + 2) +
      (3 + H * B) * max (B + 1) (2 * K_z + 5) ≤ S := by
    have h1 : R_max * (W_mask + 2) ≤ R_max * (W_pay + W_mask + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (3 + H * B) * max (B + 1) (2 * K_z + 5) ≤
        (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) :=
      Nat.mul_le_mul_left _
        (max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    omega
  have hdeg_S2 : B * (2 * max B (2 * K_z + 4) + 2) ≤ S := by
    have : 2 * max B (2 * K_z + 4) + 2 ≤
        2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  have hdeg_S3 : K_z + 2 + R_max * (W_mask + 3) ≤ S := by
    have : R_max * (W_mask + 3) ≤ R_max * (W_pay + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨hdeg_valid, flatSortedB1, hpermB1, hdeg_spec⟩ :=
    mpcKeySortAggDeliver_spec (N := N) (S := S) (vecAddMonoid K_z) hKz hH hB hN
      (Nat.succ_le_succ (Nat.zero_le _)) mkDeg dst stA recsB1 hstA_le hrecsB1_len
      hrecsB1_pay hrecsB1_keys huniq_B1 hdeg_S1 hdeg_S2 hdeg_S3 hS4
  -- Evaluate the delivered degree vector on every vertex machine `q < 2 * n_V`!
  set degVec : Fin N → Fin K_z → ℕ := fun q ↦
    if q.val < 2 * n_V then
      ((flatSortedB1.filter fun r ↦ r.1 == 2 * q.val).map fun r ↦ mkDeg r.2).foldl
        (vecAddMonoid K_z).op (vecAddMonoid K_z).one
    else (vecAddMonoid K_z).one
  have hdeg_fin : ∀ q, degP.finalState (fun p ↦ carryRecsCodec.encode (stA p, recsB1 p)) q =
      encPair (stA q) ((vecAddMonoid K_z).codec.encode (degVec q)) := by
    intro q
    dsimp only [degVec]
    by_cases hq : q.val < 2 * n_V
    · rw [ite_eq_left hq]
      have hsent : (2 * q.val + 1, []) ∈ (List.finRange N).flatMap recsB1 := by
        rw [List.mem_flatMap]
        refine ⟨q, List.mem_finRange q, ?_⟩
        dsimp only [recsB1]; rw [ite_eq_left hq]; simp
      have hdst : dst q.val = q := by dsimp only [dst]; rw [dite_eq_left q.isLt]
      exact (hdeg_spec q).1 q.val [] hsent hdst
    · rw [ite_eq_right hq]
      apply (hdeg_spec q).2
      intro k pay hmem hdst
      rw [List.mem_flatMap] at hmem
      obtain ⟨p, _, hp⟩ := hmem
      dsimp only [recsB1] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · split_ifs at h1 with hpn
        · rw [List.mem_singleton, Prod.mk.injEq] at h1
          have hkp : k = p.val := by omega
          subst hkp
          have hdp : dst p.val = p := by dsimp only [dst]; rw [dite_eq_left p.isLt]
          rw [hdp] at hdst; subst hdst; exact hq hpn
        · simp at h1
      · rw [List.mem_flatMap] at h2
        obtain ⟨e, _, he⟩ := h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h3 | h3 <;> (have := congrArg Prod.fst h3; omega)
  -- Show exact degree equality on active vertices!
  have hdeg_left_eq : ∀ (u : Fin n_V) (g : Fin K_z),
      testPackedBit b (st ⟨u.val, by omega⟩).activeBits g.val = true →
      degVec ⟨u.val, by omega⟩ g =
        degLeft G (rightSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val) (eV.symm u) := by
    intro u g hu_act
    have hq_lt : (⟨u.val, by omega⟩ : Fin N).val < 2 * n_V := by dsimp only; omega
    dsimp only [degVec]
    rw [ite_eq_left hq_lt, vecAddMonoid_foldl, List.map_map]
    have hperm_f : ((flatSortedB1.filter fun r ↦ r.1 == 2 * u.val).map fun r ↦ mkDeg r.2 g).Perm
        ((((List.finRange N).flatMap recsB1).filter fun r ↦ r.1 == 2 * u.val).map
          fun r ↦ mkDeg r.2 g) :=
      ((hpermB1.filter _).map _)
    rw [show (List.map ((fun v : Fin K_z → ℕ ↦ v g) ∘ fun r : ℕ × List ℕ ↦ mkDeg r.2)
        (flatSortedB1.filter fun r ↦ r.1 == 2 * u.val)) =
      (flatSortedB1.filter fun r ↦ r.1 == 2 * u.val).map (fun r ↦ mkDeg r.2 g) from rfl]
    rw [hperm_f.sum_eq]
    have hfilt_eq : (((List.finRange N).flatMap recsB1).filter fun r ↦ r.1 == 2 * u.val) =
        (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.1 == u.val).map
          fun e ↦ (2 * e.1, bothOf e) := by
      rw [List.filter_flatMap, List.filter_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro p _
      dsimp only [recsB1]
      rw [List.filter_append]
      have hsent_nil :
          ((if p.val < 2 * n_V then [(2 * p.val + 1, ([] : List ℕ))] else []).filter
            fun r ↦ r.1 == 2 * u.val) = [] := by
        split_ifs
        · rw [List.filter_cons, List.filter_nil]
          have : (2 * p.val + 1 == 2 * u.val) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [this]
        · rfl
      rw [hsent_nil, List.nil_append]
      have hgen : ∀ l : List (ℕ × ℕ),
          (l.flatMap fun e ↦ [(2 * e.1, bothOf e), (2 * (n_V + e.2), bothOf e)]).filter
            (fun r ↦ r.1 == 2 * u.val) =
          (l.filter fun e ↦ e.1 == u.val).map fun e ↦ (2 * e.1, bothOf e) := by
        intro l
        induction l with
        | nil => simp
        | cons e es ih =>
          rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
          have h2 : (2 * (n_V + e.2) == 2 * u.val) = false :=
            beq_eq_false_iff_ne.mpr (by omega)
          by_cases h1 : e.1 = u.val
          · simp [h1, h2]
          · have h1b : (2 * e.1 == 2 * u.val) = false := beq_eq_false_iff_ne.mpr (by omega)
            have h1e : (e.1 == u.val) = false := beq_eq_false_iff_ne.mpr h1
            simp [h1b, h2, h1e]
      exact hgen (st p).edges
    rw [hfilt_eq, List.map_map]
    have hcongr :
        (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.1 == u.val).map
          ((fun r : ℕ × List ℕ ↦ mkDeg r.2 g) ∘ fun e ↦ (2 * e.1, bothOf e)) =
        (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.1 == u.val).map
          fun e ↦ if h : e.2 < n_V then
            if testPackedBit b (st ⟨n_V + e.2, by omega⟩).activeBits g.val then 1 else 0
          else 0 := by
      apply List.map_congr_left
      intro e he
      rw [List.mem_filter] at he
      have hlt : e.1 < n_V ∧ e.2 < n_V :=
        (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
      have he1 : e.1 = u.val := beq_iff_eq.mp he.2
      dsimp only [Function.comp_apply, mkDeg, bothOf]
      rw [testPackedBit_packBits hb, dite_eq_left hlt.2, dite_eq_left (by omega : e.1 < N),
        dite_eq_left (by omega : n_V + e.2 < N)]
      have hfin : (⟨e.1, by omega⟩ : Fin N) = ⟨u.val, by omega⟩ := Fin.ext he1
      rw [hfin, hu_act, Bool.true_and]
    rw [hcongr]
    rw [hrep.sum_left u
      (fun v ↦ testPackedBit b (st ⟨n_V + v.val, by omega⟩).activeBits g.val)]
    exact card_filter_left_eq_degLeft eV hn_V G b (fun p ↦ (st p).activeBits) g.val u
  have hdeg_right_eq : ∀ (v : Fin n_V) (g : Fin K_z),
      testPackedBit b (st ⟨n_V + v.val, by omega⟩).activeBits g.val = true →
      degVec ⟨n_V + v.val, by omega⟩ g =
        degRight G (leftSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val) (eV.symm v) := by
    intro v g hv_act
    have hq_lt : (⟨n_V + v.val, by omega⟩ : Fin N).val < 2 * n_V := by dsimp only; omega
    dsimp only [degVec]
    rw [ite_eq_left hq_lt, vecAddMonoid_foldl, List.map_map]
    have hperm_f : ((flatSortedB1.filter fun r ↦ r.1 == 2 * (n_V + v.val)).map
          fun r ↦ mkDeg r.2 g).Perm
        ((((List.finRange N).flatMap recsB1).filter fun r ↦ r.1 == 2 * (n_V + v.val)).map
          fun r ↦ mkDeg r.2 g) :=
      ((hpermB1.filter _).map _)
    rw [show (List.map ((fun w : Fin K_z → ℕ ↦ w g) ∘ fun r : ℕ × List ℕ ↦ mkDeg r.2)
        (flatSortedB1.filter fun r ↦ r.1 == 2 * (n_V + v.val))) =
      (flatSortedB1.filter fun r ↦ r.1 == 2 * (n_V + v.val)).map (fun r ↦ mkDeg r.2 g) from rfl]
    rw [hperm_f.sum_eq]
    have hfilt_eq : (((List.finRange N).flatMap recsB1).filter fun r ↦ r.1 == 2 * (n_V + v.val)) =
        (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.2 == v.val).map
          fun e ↦ (2 * (n_V + e.2), bothOf e) := by
      rw [List.filter_flatMap, List.filter_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro p _
      dsimp only [recsB1]
      rw [List.filter_append]
      have hsent_nil :
          ((if p.val < 2 * n_V then [(2 * p.val + 1, ([] : List ℕ))] else []).filter
            fun r ↦ r.1 == 2 * (n_V + v.val)) = [] := by
        split_ifs
        · rw [List.filter_cons, List.filter_nil]
          have : (2 * p.val + 1 == 2 * (n_V + v.val)) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [this]
        · rfl
      rw [hsent_nil, List.nil_append]
      have hgen : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < n_V) →
          (l.flatMap fun e ↦ [(2 * e.1, bothOf e), (2 * (n_V + e.2), bothOf e)]).filter
            (fun r ↦ r.1 == 2 * (n_V + v.val)) =
          (l.filter fun e ↦ e.2 == v.val).map fun e ↦ (2 * (n_V + e.2), bothOf e) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e es ih =>
          intro hl
          have he1 : e.1 < n_V := hl e (List.mem_cons_self ..)
          rw [List.flatMap_cons, List.filter_append,
            ih fun x hx ↦ hl x (List.mem_cons_of_mem e hx), List.filter_cons]
          have h1 : (2 * e.1 == 2 * (n_V + v.val)) = false := beq_eq_false_iff_ne.mpr (by omega)
          by_cases h2 : e.2 = v.val
          · simp [h1, h2]
          · have h2b : (2 * (n_V + e.2) == 2 * (n_V + v.val)) = false :=
              beq_eq_false_iff_ne.mpr (by omega)
            have h2e : (e.2 == v.val) = false := beq_eq_false_iff_ne.mpr h2
            simp [h1, h2b, h2e]
      exact hgen (st p).edges fun e he ↦ (hrep.edges_lt p e he).1
    rw [hfilt_eq, List.map_map]
    have hcongr :
        (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.2 == v.val).map
          ((fun r : ℕ × List ℕ ↦ mkDeg r.2 g) ∘ fun e ↦ (2 * (n_V + e.2), bothOf e)) =
        (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.2 == v.val).map
          fun e ↦ if h : e.1 < n_V then
            if testPackedBit b (st ⟨e.1, by omega⟩).activeBits g.val then 1 else 0 else 0 := by
      apply List.map_congr_left
      intro e he
      rw [List.mem_filter] at he
      have hlt : e.1 < n_V ∧ e.2 < n_V :=
        (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
      have he2 : e.2 = v.val := beq_iff_eq.mp he.2
      dsimp only [Function.comp_apply, mkDeg, bothOf]
      rw [testPackedBit_packBits hb, dite_eq_left hlt.1, dite_eq_left (by omega : e.1 < N),
        dite_eq_left (by omega : n_V + e.2 < N)]
      have hfin : (⟨n_V + e.2, by omega⟩ : Fin N) = ⟨n_V + v.val, by omega⟩ :=
        Fin.ext (show n_V + e.2 = n_V + v.val by omega)
      rw [hfin, hv_act, Bool.and_true]
    rw [hcongr]
    rw [hrep.sum_right v (fun u ↦ testPackedBit b (st ⟨u.val, by omega⟩).activeBits g.val)]
    exact card_filter_right_eq_degRight eV hn_V G b (fun p ↦ (st p).activeBits) g.val v
  -- Step 3: `finB1`
  set frzBits : Fin N → List ℕ := fun p ↦
    if p.val < n_V then
      packBits K_z b fun g ↦
        let _ := Classical.propDecidable (D / (2 * zOf g) * α < (degVec p g : ℝ))
        testPackedBit b (st p).activeBits g.val &&
          decide (D / (2 * zOf g) * α < (degVec p g : ℝ))
    else if p.val < 2 * n_V then
      packBits K_z b fun g ↦
        let _ := Classical.propDecidable (D * zOf g / 2 * α < (degVec p g : ℝ))
        testPackedBit b (st p).activeBits g.val && decide (D * zOf g / 2 * α < (degVec p g : ℝ))
    else List.replicate W_mask 0
  have hfrzBits_len : ∀ p, (frzBits p).length = W_mask := fun p ↦ by
    dsimp only [frzBits]; split_ifs <;> simp [packBits_length, W_mask]
  have hfrzL_eq : ∀ g : Fin K_z,
      leftSetOf eV hn_V b frzBits g.val =
        frozenLeft G (leftSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val)
          (rightSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val) (D / (2 * zOf g)) α := by
    intro g
    ext u
    rw [mem_leftSetOf_iff, mem_frozenLeft, mem_leftSetOf_iff]
    set ui := eV u
    have hui_lt : ui.val < n_V := ui.isLt
    dsimp only [frzBits]
    rw [ite_eq_left hui_lt, testPackedBit_packBits hb, Bool.and_eq_true,
      @decide_eq_true_eq _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨hact, hdeg⟩
      have hde := hdeg_left_eq ui g hact
      rw [hde, eV.symm_apply_apply] at hdeg
      exact ⟨hact, hdeg⟩
    · rintro ⟨hact, hdeg⟩
      have hde := hdeg_left_eq ui g hact
      rw [eV.symm_apply_apply] at hde
      exact ⟨hact, hde.symm ▸ hdeg⟩
  have hfrzR_eq : ∀ g : Fin K_z,
      rightSetOf eV hn_V b frzBits g.val =
        frozenRight G (leftSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val)
          (rightSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val) (D * zOf g / 2) α := by
    intro g
    ext v
    rw [mem_rightSetOf_iff, mem_frozenRight, mem_rightSetOf_iff]
    set vi := eV v
    have hnot : ¬ (n_V + vi.val < n_V) := by omega
    have hlt2 : n_V + vi.val < 2 * n_V := by omega
    dsimp only [frzBits]
    rw [ite_eq_right hnot, ite_eq_left hlt2, testPackedBit_packBits hb, Bool.and_eq_true,
      @decide_eq_true_eq _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨hact, hdeg⟩
      have hde := hdeg_right_eq vi g hact
      rw [hde, eV.symm_apply_apply] at hdeg
      exact ⟨hact, hdeg⟩
    · rintro ⟨hact, hdeg⟩
      have hde := hdeg_right_eq vi g hact
      rw [eV.symm_apply_apply] at hde
      exact ⟨hact, hde.symm ▸ hdeg⟩
  let finB1 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let deg := (vecAddMonoid K_z).codec.decode p1.2
      let s := phaseStateCodec.decode (decPair p1.1).1
      let Dp := DOf (s.bsCarry.getD 0 0)
      let frz : List ℕ :=
        if p.val < n_V then
          packBits K_z b fun g ↦
            let _ := Classical.propDecidable (Dp / (2 * zOf g) * α < (deg g : ℝ))
            testPackedBit b s.activeBits g.val && decide (Dp / (2 * zOf g) * α < (deg g : ℝ))
        else if p.val < 2 * n_V then
          packBits K_z b fun g ↦
            let _ := Classical.propDecidable (Dp * zOf g / 2 * α < (deg g : ℝ))
            testPackedBit b s.activeBits g.val && decide (Dp * zOf g / 2 * α < (deg g : ℝ))
        else List.replicate W_mask 0
      encPair p1.1 frz
  set stB1 : Fin N → List ℕ := fun p ↦ encPair (stA p) (frzBits p)
  set degOut : Fin N → List ℕ :=
    fun q ↦ encPair (stA q) ((vecAddMonoid K_z).codec.encode (degVec q))
  have hdeg_eq : degP.finalState (fun p ↦ carryRecsCodec.encode (stA p, recsB1 p)) = degOut :=
    funext hdeg_fin
  have hfinB1_st : finB1.finalState degOut = stB1 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [finB1, degOut, stB1, stA, input, frzBits]
    rw [decPair_encPair, decPair_encPair, (vecAddMonoid K_z).codec.left_inv,
      phaseStateCodec.left_inv, hidx p]
  have hstB1_le : ∀ p, (stB1 p).length ≤ W_phase + 2 * (E_cap * (W_mask + 1)) + W_mask + 3 :=
    fun p ↦ by
      dsimp only [stB1]; rw [encPair_length, hfrzBits_len p]; have := hstA_le p; omega
  have hfinB1_valid : finB1.ValidOn degOut := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ by
      rw [← hdeg_eq]; exact hdeg_valid.finalState_le p)
    intro p
    have hst := congrFun hfinB1_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; exact (hstB1_le p).trans (by omega)
  -- Step 4: `prepB2` + `redB2` (`mpcTreeAllReduce (vecAddMonoid (4 * K_z))`)
  set vecB2 : Fin N → Fin (4 * K_z) → ℕ := fun p idx ↦
    let kind := idx.val / K_z
    let g := idx.val % K_z
    if kind = 0 then
      if p.val < n_V && testPackedBit b (st p).activeBits g then 1 else 0
    else if kind = 1 then
      if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && testPackedBit b (st p).activeBits g then 1
      else 0
    else if kind = 2 then
      if p.val < n_V && testPackedBit b (frzBits p) g then 1 else 0
    else
      if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && testPackedBit b (frzBits p) g then 1 else 0
  let prepB2 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let s := phaseStateCodec.decode (decPair p1.1).1
      let frz := p1.2
      let vec : Fin (4 * K_z) → ℕ := fun idx ↦
        let kind := idx.val / K_z
        let g := idx.val % K_z
        if kind = 0 then
          if p.val < n_V && testPackedBit b s.activeBits g then 1 else 0
        else if kind = 1 then
          if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && testPackedBit b s.activeBits g then 1
          else 0
        else if kind = 2 then
          if p.val < n_V && testPackedBit b frz g then 1 else 0
        else
          if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && testPackedBit b frz g then 1 else 0
      encPair raw ((vecAddMonoid (4 * K_z)).codec.encode vec)
  have hprepB2_st : prepB2.finalState stB1 =
      fun p ↦ encPair (stB1 p) ((vecAddMonoid (4 * K_z)).codec.encode (vecB2 p)) := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [prepB2, stB1, stA, input, vecB2]
    rw [decPair_encPair, decPair_encPair, phaseStateCodec.left_inv]
  have hprepB2_valid : prepB2.ValidOn stB1 := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hstB1_le p).trans (by omega))
    intro p
    have hst := congrFun hprepB2_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst, encPair_length]
    have h1 := hstB1_le p; have h2 := (vecAddMonoid (4 * K_z)).width_le (vecB2 p)
    have h3 : 4 * K_z + 1 ≤ (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) := by
      have : 1 * (4 * K_z + 1) ≤ (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) :=
        Nat.mul_le_mul (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
      omega
    omega
  let redB2 := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid (4 * K_z)) H B
  have hredB2_S1 : (W_phase + 2 * (E_cap * (W_mask + 1)) + W_mask + 3) + 1 +
      (3 + H * B) * (4 * K_z + 1) ≤ S := by
    have : (3 + H * B) * (4 * K_z + 1) ≤
        (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) :=
      Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (le_max_right _ _))
    omega
  have hredB2_S2 : B * (2 * (4 * K_z) + 2) ≤ S := by
    have : 2 * (4 * K_z) + 2 ≤
        2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  have hredB2 := mpcTreeAllReduce_correct_and_valid (N := N) (S := S) (vecAddMonoid (4 * K_z))
    hH hB hN stB1 vecB2 hstB1_le hredB2_S1 hredB2_S2
  set totB2 : Fin (4 * K_z) → ℕ := blockFold (vecAddMonoid (4 * K_z)) vecB2 0 N
  have htotB2_eq : ∀ idx : Fin (4 * K_z),
      totB2 idx = ((List.finRange N).map fun p ↦ vecB2 p idx).sum := by
    intro idx
    dsimp only [totB2]
    rw [blockFold_vecAddMonoid]
    have hfilt : (List.finRange N).filter (fun p ↦ decide (0 ≤ p.val ∧ p.val < N)) =
        List.finRange N := by
      rw [List.filter_eq_self]; intro p _; simp [p.isLt]
    rw [hfilt]
    have hgen : ∀ (l : List (Fin N)) (acc : ℕ),
        l.foldl (fun s p ↦ s + vecB2 p idx) acc = acc + (l.map fun p ↦ vecB2 p idx).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons p ps ih =>
        intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
    simpa using hgen (List.finRange N) 0
  have htot_cards : ∀ g : Fin K_z,
      totB2 ⟨g.val, by omega⟩ =
        (leftSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val).card ∧
      totB2 ⟨K_z + g.val, by omega⟩ =
        (rightSetOf eV hn_V b (fun p ↦ (st p).activeBits) g.val).card ∧
      totB2 ⟨2 * K_z + g.val, by omega⟩ =
        (leftSetOf eV hn_V b frzBits g.val).card ∧
      totB2 ⟨3 * K_z + g.val, by omega⟩ =
        (rightSetOf eV hn_V b frzBits g.val).card := by
    intro g
    have h0div : g.val / K_z = 0 := Nat.div_eq_of_lt g.isLt
    have h0mod : g.val % K_z = g.val := Nat.mod_eq_of_lt g.isLt
    have h1div : (K_z + g.val) / K_z = 1 := by
      rw [show K_z + g.val = g.val + 1 * K_z by omega, Nat.add_mul_div_right _ _ hKz, h0div]
    have h1mod : (K_z + g.val) % K_z = g.val := by
      rw [Nat.add_mod_left, h0mod]
    have h2div : (2 * K_z + g.val) / K_z = 2 := by
      rw [show 2 * K_z + g.val = g.val + 2 * K_z by omega, Nat.add_mul_div_right _ _ hKz, h0div]
    have h2mod : (2 * K_z + g.val) % K_z = g.val := by
      rw [Nat.mul_add_mod_self_right, h0mod]
    have h3div : (3 * K_z + g.val) / K_z = 3 := by
      rw [show 3 * K_z + g.val = g.val + 3 * K_z by omega, Nat.add_mul_div_right _ _ hKz, h0div]
    have h3mod : (3 * K_z + g.val) % K_z = g.val := by
      rw [Nat.mul_add_mod_self_right, h0mod]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htotB2_eq, leftSetOf_card_eq_sum]; congr 1; apply List.map_congr_left
      intro p _; dsimp only [vecB2]; simp [h0div, h0mod]
    · rw [htotB2_eq, rightSetOf_card_eq_sum]; congr 1; apply List.map_congr_left
      intro p _; dsimp only [vecB2]; simp [h1div, h1mod]
    · rw [htotB2_eq, leftSetOf_card_eq_sum]; congr 1; apply List.map_congr_left
      intro p _; dsimp only [vecB2]; simp [h2div, h2mod]
    · rw [htotB2_eq, rightSetOf_card_eq_sum]; congr 1; apply List.map_congr_left
      intro p _; dsimp only [vecB2]; simp [h3div, h3mod]
  -- Step 5: `finB2` + `annFrz` + `finAB`
  set f1Cards : List ℕ := (List.finRange K_z).map fun g ↦ totB2 ⟨2 * K_z + g.val, by omega⟩
  set f2Cards : List ℕ := (List.finRange K_z).map fun g ↦ totB2 ⟨3 * K_z + g.val, by omega⟩
  set frzEarly : List ℕ := packBits K_z b fun g ↦
    let sC : ℝ := (totB2 ⟨g.val, by omega⟩ : ℝ)
    let tC : ℝ := (totB2 ⟨K_z + g.val, by omega⟩ : ℝ)
    let f1C : ℝ := (totB2 ⟨2 * K_z + g.val, by omega⟩ : ℝ)
    let f2C : ℝ := (totB2 ⟨3 * K_z + g.val, by omega⟩ : ℝ)
    let prop := zOf g * Real.sqrt (sC * tC) / α ≤ f1C ∨
      Real.sqrt (sC * tC) / (zOf g * α) ≤ f2C
    let _ := Classical.propDecidable prop
    decide prop
  set carryB : Fin N → List ℕ := fun p ↦ encWordLists [stB1 p, frzEarly, f1Cards, f2Cards]
  have hcarryB_le : ∀ p,
      (carryB p).length ≤ W_phase + 2 * (E_cap * (W_mask + 1)) + 2 * W_mask + 2 * K_z + 7 :=
    fun p ↦ by
      dsimp only [carryB]
      rw [encWordLists_length]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have h1 := hstB1_le p
      have h2 : frzEarly.length = W_mask := packBits_length K_z b _
      have h3 : f1Cards.length = K_z := by simp [f1Cards]
      have h4 : f2Cards.length = K_z := by simp [f2Cards]
      omega
  let finB2 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let prev := xs.getD 0 []
      let tot := (vecAddMonoid (4 * K_z)).codec.decode (xs.getD 1 [])
      let f1C := (List.finRange K_z).map fun g ↦ tot ⟨2 * K_z + g.val, by omega⟩
      let f2C := (List.finRange K_z).map fun g ↦ tot ⟨3 * K_z + g.val, by omega⟩
      let frzE := packBits K_z b fun g ↦
        let sC : ℝ := (tot ⟨g.val, by omega⟩ : ℝ)
        let tC : ℝ := (tot ⟨K_z + g.val, by omega⟩ : ℝ)
        let f1R : ℝ := (tot ⟨2 * K_z + g.val, by omega⟩ : ℝ)
        let f2R : ℝ := (tot ⟨3 * K_z + g.val, by omega⟩ : ℝ)
        let prop := zOf g * Real.sqrt (sC * tC) / α ≤ f1R ∨
          Real.sqrt (sC * tC) / (zOf g * α) ≤ f2R
        let _ := Classical.propDecidable prop
        decide prop
      let pPrev := decPair prev
      let s := phaseStateCodec.decode (decPair pPrev.1).1
      let cb := encWordLists [prev, frzE, f1C, f2C]
      encPair cb (encPair (encNatPairs (s.edges.take E_cap)) (pPrev.2.take W_mask))
  set redOut : Fin N → List ℕ := fun p ↦
    encWordLists [stB1 p, (vecAddMonoid (4 * K_z)).codec.encode totB2,
      (vecAddMonoid (4 * K_z)).codec.encode (blockFold (vecAddMonoid (4 * K_z)) vecB2 0 p.val)]
  have hredB2_eq : redB2.finalState (prepB2.finalState stB1) = redOut := by
    funext p; rw [hprepB2_st]; exact hredB2.2 p
  set stB2 : Fin N → List ℕ := fun p ↦
    encPair (carryB p) (encPair (encNatPairs (st p).edges) (frzBits p))
  have hfinB2_st : finB2.finalState redOut = stB2 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [finB2, redOut, stB2, carryB, stB1, stA, input, f1Cards, f2Cards, frzEarly]
    rw [decWordLists_encWordLists]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, (vecAddMonoid (4 * K_z)).codec.left_inv, decPair_encPair,
      phaseStateCodec.left_inv]
    rw [List.take_of_length_le (he_len p), List.take_of_length_le (hfrzBits_len p).le]
    congr 4
    apply congrArg (packBits K_z b)
    funext g
    exact congrArg (fun d ↦ @decide _ d) (Subsingleton.elim _ _)
  have hfinB2_valid : finB2.ValidOn redOut := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ by
      rw [← hredB2_eq, hprepB2_st]; exact hredB2.1.finalState_le p)
    intro p
    have hst := congrFun hfinB2_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; dsimp only [stB2]
    rw [encPair_length, encPair_length, encNatPairs_length, hfrzBits_len p]
    have := hcarryB_le p; have := he_len p; omega
  let annFrz := mpcAnnotateMaskPair (N := N) (S := S) H B D_key n_V E_cap W_mask
  set W_cB := W_phase + 2 * (E_cap * (W_mask + 1)) + 2 * W_mask + 2 * K_z + 7
  have hannFrz_S1 :
      (W_cB + 4 + 4 * E_cap + 2 * W_mask + E_cap * (W_mask + 1)) + 2 +
      (E_cap + 1) * (W_pay + W_mask + 6) + (3 + H * B) * max (B + 1) (W_mask + 4) ≤ S := by
    have h1 : (E_cap + 1) * (W_pay + W_mask + 6) ≤ R_max * (W_pay + W_mask + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 + H * B) * max (B + 1) (W_mask + 4) ≤
        (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) :=
      Nat.mul_le_mul_left _ (max_le (le_max_left _ _) hW_mask_le_max)
    omega
  obtain ⟨hannFrz_valid, hannFrz_fin⟩ :=
    mpcAnnotateMaskPair_spec (N := N) (S := S) hH hB hN hn_V hkey_bound carryB
      (fun p ↦ (st p).edges) frzBits hcarryB_le he_len hrep.edges_lt
      (fun p ↦ (hfrzBits_len p).le) hannFrz_S1 hann_S2 hann_S3
  set edgeFrzL : Fin N → List (List ℕ) := fun p ↦
    (st p).edges.map fun e ↦ if h : e.1 < N then frzBits ⟨e.1, h⟩ else []
  set edgeFrzR : Fin N → List (List ℕ) := fun p ↦
    (st p).edges.map fun e ↦ if h : n_V + e.2 < N then frzBits ⟨n_V + e.2, h⟩ else []
  set stB3 : Fin N → List ℕ := fun p ↦
    encPair (carryB p) (encPair (encWordLists (edgeFrzL p)) (encWordLists (edgeFrzR p)))
  have hannFrz_eq : annFrz.finalState stB2 = stB3 := funext hannFrz_fin
  have hedgeFrzL_ok : ∀ p, (edgeFrzL p).length ≤ E_cap ∧
      ∀ w ∈ edgeFrzL p, w.length ≤ W_mask :=
    fun p ↦ ⟨by simp [edgeFrzL, he_len p], fun w hw ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : e.1 < N
      · rw [dite_eq_left h]; exact (hfrzBits_len _).le
      · rw [dite_eq_right h]; simp⟩
  have hedgeFrzR_ok : ∀ p, (edgeFrzR p).length ≤ E_cap ∧
      ∀ w ∈ edgeFrzR p, w.length ≤ W_mask :=
    fun p ↦ ⟨by simp [edgeFrzR, he_len p], fun w hw ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : n_V + e.2 < N
      · rw [dite_eq_left h]; exact (hfrzBits_len _).le
      · rw [dite_eq_right h]; simp⟩
  let finAB : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p1 := decPair raw
      let cb := decWordLists p1.1
      let prev := decPair (cb.getD 0 [])
      let stepA := decPair prev.1
      let actP := decPair stepA.2
      let frzP := decPair p1.2
      stageABCodec.encode
        ⟨stepA.1, decWordLists actP.1, decWordLists actP.2, prev.2,
          cb.getD 1 [], cb.getD 2 [], cb.getD 3 [], decWordLists frzP.1, decWordLists frzP.2⟩
  set out : Fin N → StageABOut := fun p ↦
    ⟨input p, edgeActL p, edgeActR p, frzBits p, frzEarly, f1Cards, f2Cards,
      edgeFrzL p, edgeFrzR p⟩
  have hfinAB_st : ∀ p, finAB.finalState stB3 p = stageABCodec.encode (out p) := by
    intro p; rw [MPCProtocol.localStep_finalState]
    dsimp only [finAB, stB3, carryB, stB1, stA, out]
    rw [decPair_encPair, decWordLists_encWordLists]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, decPair_encPair, decWordLists_encWordLists]
  have hfinAB_valid : finAB.ValidOn stB3 := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ by
      rw [← hannFrz_eq]; exact hannFrz_valid.finalState_le p)
    intro p
    have hst := hfinAB_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have hlen := stageABCodec_length_le W_phase E_cap W_mask K_z (out p) (hin_le p)
      (hedgeActL_ok p) (hedgeActR_ok p) (hfrzBits_len p).le (packBits_length K_z b _).le
      (by simp [out, f1Cards]) (by simp [out, f2Cards]) (hedgeFrzL_ok p) (hedgeFrzR_ok p)
    omega
  -- Assemble the full composition!
  have hP_eq : P = (((((((((prepA.seq annAct).seq prepB1).seq degP).seq finB1).seq prepB2).seq
      redB2).seq finB2).seq annFrz).seq finAB).castRounds (by dsimp only [stageABRounds]; omega) :=
    rfl
  refine ⟨?_, out, ?_, fun _ ↦ rfl, fun p ↦ ⟨hfrzBits_len p, packBits_length K_z b _,
      by simp [out, f1Cards], by simp [out, f2Cards]⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn
        · apply MPCProtocol.seq_validOn
          · apply MPCProtocol.seq_validOn
            · apply MPCProtocol.seq_validOn
              · apply MPCProtocol.seq_validOn
                · apply MPCProtocol.seq_validOn
                  · apply MPCProtocol.seq_validOn hprepA_valid
                    rw [hprepA_st]; exact hannAct_valid
                  · rw [MPCProtocol.seq_finalState, hprepA_st, hannAct_eq]; exact hprepB1_valid
                · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepA_st,
                    hannAct_eq, hprepB1_st]
                  exact hdeg_valid
              · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
                  MPCProtocol.seq_finalState, hprepA_st, hannAct_eq, hprepB1_st, hdeg_eq]
                exact hfinB1_valid
            · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
                MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepA_st, hannAct_eq,
                hprepB1_st, hdeg_eq, hfinB1_st]
              exact hprepB2_valid
          · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
              MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
              hprepA_st, hannAct_eq, hprepB1_st, hdeg_eq, hfinB1_st, hprepB2_st]
            exact hredB2.1
        · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
            MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
            hprepA_st, hannAct_eq, hprepB1_st, hdeg_eq, hfinB1_st, hredB2_eq]
          exact hfinB2_valid
      · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
          MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
          MPCProtocol.seq_finalState, hprepA_st, hannAct_eq, hprepB1_st, hdeg_eq, hfinB1_st,
          hredB2_eq, hfinB2_st]
        exact hannFrz_valid
    · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
        MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
        MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepA_st, hannAct_eq, hprepB1_st,
        hdeg_eq, hfinB1_st, hredB2_eq, hfinB2_st, hannFrz_eq]
      exact hfinAB_valid
  · intro p
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepA_st, hannAct_eq, hprepB1_st,
      hdeg_eq, hfinB1_st, hredB2_eq, hfinB2_st, hannFrz_eq]
    exact hfinAB_st p
  · intro g
    obtain ⟨hS_c, hT_c, hF1_c, hF2_c⟩ := htot_cards g
    refine ⟨hfrzL_eq g, hfrzR_eq g, ?_, ?_, ?_⟩
    · intro p
      dsimp only [out, f1Cards]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [g.isLt])]
      simp [hF1_c, hfrzL_eq g]
    · intro p
      dsimp only [out, f2Cards]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [g.isLt])]
      simp [hF2_c, hfrzR_eq g]
    · intro p
      dsimp only [out, frzEarly]
      rw [testPackedBit_packBits hb, @decide_eq_true_eq _ (Classical.propDecidable _),
        hS_c, hT_c, hF1_c, hF2_c, hfrzL_eq g, hfrzR_eq g, mpcFrozenEarlyCond_iff]

end StageAB

end Papers.arxiv_2509_21729

end
