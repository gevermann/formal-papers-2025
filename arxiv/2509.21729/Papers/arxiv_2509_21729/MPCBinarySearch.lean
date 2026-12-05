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

public import Papers.arxiv_2509_21729.MPCPhaseProtocol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MPC Deterministic Density Evaluation and Binary Search over Density Guesses

Combines `mpcIterPhases` (`MPCPhaseProtocol.lean`) with exact deterministic density evaluation
(`mpcEvalPotDensities`) and `K_bs = Nat.clog 2 L_D + 1` rounds of binary search over the geometric
`D`-grid `mpcDGrid ε j = (1 + ε)^j / (1 + ε)^3`:

* `mpcDGrid` / `mpcDGrid_mono` / `mpcDGrid_pos`: monotone geometric grid of density guesses.
* `mpcEvalPotDensities` / `mpcEvalPotDensities_spec`: exact deterministic computation of
  `(|E_G(potS_g, potT_g)|, |potS_g|, |potT_g|)` for all `g : Fin K_z` in `O(1 / δ)` MPC rounds.
* `mpcBSStep` / `mpcBSStep_spec`: one binary-search iteration maintaining `bsCarry` (`5` words),
  unconditional lower-bound density soundness, interval halving `2 * (hi' - lo') ≤ hi - lo`, and
  upper-bound completeness whenever the good guess succeeds on `mid ≤ jStar`.
* `mpcBinarySearch` / `mpcBinarySearch_spec`: full end-to-end deterministic MPC protocol on an
  arbitrary `MPCEdgePartition` given pre-sampled coin tables `coinsAll`, proving unconditional
  `ValidOn` and `2 (1 + ε)^6`-approximation whenever the adaptive binary-search path succeeds at
  each `mid_s ≤ jStar`.
-/

public section

namespace Papers.arxiv_2509_21729

section DensityGridAndEval

/-- Geometric grid of density guesses `D_j = (1 + ε)^j / (1 + ε)^3`. -/
@[expose] noncomputable def mpcDGrid (ε : ℝ) (j : ℕ) : ℝ :=
  (1 + ε) ^ j / (1 + ε) ^ (3 : ℕ)

/-- Explicit value of `mpcDGrid ε j`. -/
theorem mpcDGrid_eq (ε : ℝ) (j : ℕ) :
    mpcDGrid ε j = (1 + ε) ^ j / (1 + ε) ^ (3 : ℕ) :=
  rfl

/-- `mpcDGrid ε` is positive when `0 < ε`. -/
theorem mpcDGrid_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < mpcDGrid ε j := by
  dsimp only [mpcDGrid]; positivity

/-- `mpcDGrid ε` is monotone when `0 < ε`. -/
theorem mpcDGrid_mono {ε : ℝ} (hε : 0 < ε) {a b : ℕ} (hab : a ≤ b) :
    mpcDGrid ε a ≤ mpcDGrid ε b := by
  dsimp only [mpcDGrid]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) hab) (by positivity)

private theorem sum_map_flatMap {α β : Type*} (f : α → List β) (g : β → ℕ) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum
  | [] => rfl
  | a :: as => by
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        sum_map_flatMap f g as]

private theorem map_finRange_getElem {α β : Type*} (f : α → β) :
    ∀ l : List α, (List.finRange l.length).map (fun i ↦ f (l[i.val]'i.isLt)) = l.map f
  | [] => rfl
  | a :: as => by
      dsimp only [List.length_cons]
      rw [List.finRange_succ, List.map_cons, List.map_cons, List.map_map]
      exact congrArg (f a :: ·) (map_finRange_getElem f as)

/-- Exact round count of `mpcEvalPotDensities`. -/
@[expose] def evalPotRounds (H D_key : ℕ) : ℕ :=
  (D_key * (H + H + 1) + (H + H) + 1 + (D_key * (H + H + 1) + (H + H) + 1)) + (H + H)

/-- Exact deterministic evaluation of `(|E_G(potS_g, potT_g)|, |potS_g|, |potT_g|)` for all
`g : Fin K_z` in parallel: runs `mpcAnnotateMaskPair` on `potActiveBits` followed by
`mpcTreeAllReduce (vecAddMonoid (3 * K_z))`. -/
def mpcEvalPotDensities {N S : ℕ} (H B D_key n_V E_cap K_z b : ℕ) :
    MPCProtocol N S (evalPotRounds H D_key) (Fin N → List ℕ) :=
  let W_mask := K_z / b + 1
  let prepEv : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let st := phaseStateCodec.decode raw
      encPair raw (encPair (encNatPairs (st.edges.take E_cap)) (st.potActiveBits.take W_mask))
  let annPot := mpcAnnotateMaskPair (N := N) (S := S) H B D_key n_V E_cap W_mask
  let prepCnt : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let st := phaseStateCodec.decode p1.1
      let es := st.edges.take E_cap
      let p2 := decPair p1.2
      let eL := decWordLists p2.1
      let eR := decWordLists p2.2
      let vec : Fin (3 * K_z) → ℕ := fun idx ↦
        if idx.val < K_z then
          ((List.finRange es.length).map fun i ↦
            if testPackedBit b (eL.getD i.val []) idx.val &&
                testPackedBit b (eR.getD i.val []) idx.val
            then 1 else 0).sum
        else if idx.val < 2 * K_z then
          if p.val < n_V && testPackedBit b st.potActiveBits (idx.val - K_z) then 1 else 0
        else
          if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) &&
              testPackedBit b st.potActiveBits (idx.val - 2 * K_z)
          then 1 else 0
      encPair p1.1 ((vecAddMonoid (3 * K_z)).codec.encode vec)
  let redCnt := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid (3 * K_z)) H B
  (((prepEv.seq annPot).seq prepCnt).seq redCnt).castRounds (by dsimp only [evalPotRounds]; omega)

/-- Full specification of `mpcEvalPotDensities`: unconditional `ValidOn` under `PhaseMemoryOK` and
exact global edge/left/right cardinalities for every `g : Fin K_z`. -/
theorem mpcEvalPotDensities_spec {V : Type*}
    {N S H B D_key n_V E_cap K_z b t d_cap M_cap W_ext : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hKz : 1 ≤ K_z) (hkey_4 : 4 * n_V ≤ B ^ D_key)
    (eV : V ≃ Fin n_V) (G : Digraph V) (st : Fin N → PhaseMachineState)
    (hrep : EdgePartitionRep eV G fun p ↦ (st p).edges)
    (hbs : ∀ p, (st p).bsCarry.length ≤ W_ext)
    (he_len : ∀ p, (st p).edges.length ≤ E_cap)
    (ha_len : ∀ p, (st p).activeBits.length ≤ K_z / b + 1)
    (hp_len : ∀ p, (st p).potActiveBits.length ≤ K_z / b + 1)
    (hf_len : ∀ p, (st p).potFoundBits.length ≤ K_z / b + 1)
    (hmem : PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap W_ext) :
    let input := fun p ↦ phaseStateCodec.encode (st p)
    let P := mpcEvalPotDensities (N := N) (S := S) H B D_key n_V E_cap K_z b
    P.ValidOn input ∧
    ∃ (totCnt : Fin (3 * K_z) → ℕ) (prefCnt : Fin N → Fin (3 * K_z) → ℕ),
      (∀ p, P.finalState input p = encWordLists [input p,
        (vecAddMonoid (3 * K_z)).codec.encode totCnt,
        (vecAddMonoid (3 * K_z)).codec.encode (prefCnt p)]) ∧
      ∀ g : Fin K_z,
        let potS := leftSetOf eV hn_V b (fun p ↦ (st p).potActiveBits) g.val
        let potT := rightSetOf eV hn_V b (fun p ↦ (st p).potActiveBits) g.val
        totCnt ⟨g.val, by omega⟩ = (edgesBetween G potS potT).card ∧
        totCnt ⟨K_z + g.val, by omega⟩ = potS.card ∧
        totCnt ⟨2 * K_z + g.val, by omega⟩ = potT.card := by
  classical
  intro input P
  set W_mask := K_z / b + 1
  set W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
  set W_big := W_phase + 4 * (E_cap * (W_mask + 1)) + 8 * W_mask + 2 * K_z + 30
  set R_max := 2 * E_cap + 1
  set W_pay := max 3 (W_mask + 1)
  obtain ⟨hAB1, hAB2, hAB3, _, _, _, _, _, _, _, _, _, _⟩ := hmem
  have hin_le : ∀ p, (input p).length ≤ W_phase := fun p ↦
    phaseStateCodec_length_le W_ext E_cap W_mask (st p) (hbs p) (he_len p) (ha_len p)
      (hp_len p) (hf_len p)
  have hWm_le : W_mask ≤ K_z + 1 := by
    have : K_z / b ≤ K_z := Nat.div_le_self K_z b; dsimp only [W_mask]; omega
  -- Step 1: `prepEv`
  let prepEv : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let s := phaseStateCodec.decode raw
      encPair raw (encPair (encNatPairs (s.edges.take E_cap)) (s.potActiveBits.take W_mask))
  set st0 : Fin N → List ℕ := fun p ↦
    encPair (input p) (encPair (encNatPairs (st p).edges) (st p).potActiveBits)
  have hprepEv_st : prepEv.finalState input = st0 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [prepEv, st0, input]
    rw [phaseStateCodec.left_inv, List.take_of_length_le (he_len p),
      List.take_of_length_le (hp_len p)]
  have hprepEv_valid : prepEv.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ fun p ↦ (hin_le p).trans (by omega)
    intro p
    have hst := congrFun hprepEv_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; dsimp only [st0]
    rw [encPair_length, encPair_length, encNatPairs_length]
    have := hin_le p; have := he_len p; have := hp_len p; omega
  -- Step 2: `annPot`
  let annPot := mpcAnnotateMaskPair (N := N) (S := S) H B D_key n_V E_cap W_mask
  have hann_S1 : (W_phase + 4 + 4 * E_cap + 2 * W_mask + E_cap * (W_mask + 1)) + 2 +
      (E_cap + 1) * (W_pay + W_mask + 6) + (3 + H * B) * max (B + 1) (W_mask + 4) ≤ S := by
    have h1 : (E_cap + 1) * (W_pay + W_mask + 6) ≤ R_max * (W_pay + W_mask + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 + H * B) * max (B + 1) (W_mask + 4) ≤
        (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) :=
      Nat.mul_le_mul_left _ (max_le (le_max_left _ _) (le_trans (by omega) (le_max_right _ _)))
    dsimp only [W_mask, W_phase, R_max, W_pay] at h1 h2 ⊢
    omega
  have hann_S2 : B * (2 * max B (W_mask + 3) + 2) ≤ S := by
    have h1 : max B (W_mask + 3) ≤ max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) :=
      max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _)))
    have h2 : B * (2 * max B (W_mask + 3) + 2) ≤
        B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2) :=
      Nat.mul_le_mul_left B (by omega)
    exact h2.trans hAB2
  have hann_S3 : (E_cap + 1) * (W_pay + 3) ≤ S := by
    have h1 : (E_cap + 1) * (W_pay + 3) ≤ R_max * (W_pay + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [W_mask, R_max, W_pay] at h1 ⊢
    omega
  obtain ⟨hann_val, hann_fin⟩ :=
    mpcAnnotateMaskPair_spec (N := N) (S := S) hH hB hN hn_V hkey_4 input
      (fun p ↦ (st p).edges) (fun p ↦ (st p).potActiveBits) hin_le he_len hrep.edges_lt hp_len
      hann_S1 hann_S2 hann_S3
  set edgePotL : Fin N → List (List ℕ) := fun p ↦
    (st p).edges.map fun e ↦ if h : e.1 < N then (st ⟨e.1, h⟩).potActiveBits else []
  set edgePotR : Fin N → List (List ℕ) := fun p ↦
    (st p).edges.map fun e ↦ if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).potActiveBits else []
  set st1 : Fin N → List ℕ := fun p ↦
    encPair (input p) (encPair (encWordLists (edgePotL p)) (encWordLists (edgePotR p)))
  have hann_eq : annPot.finalState st0 = st1 := funext hann_fin
  -- Step 3: `prepCnt`
  set vecCnt : Fin N → Fin (3 * K_z) → ℕ := fun p idx ↦
    if idx.val < K_z then
      ((st p).edges.map fun e ↦
        if testPackedBit b (if h : e.1 < N then (st ⟨e.1, h⟩).potActiveBits else []) idx.val &&
            testPackedBit b (if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).potActiveBits else [])
              idx.val
        then 1 else 0).sum
    else if idx.val < 2 * K_z then
      if p.val < n_V && testPackedBit b (st p).potActiveBits (idx.val - K_z) then 1 else 0
    else
      if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) &&
          testPackedBit b (st p).potActiveBits (idx.val - 2 * K_z)
      then 1 else 0
  let prepCnt : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let s := phaseStateCodec.decode p1.1
      let es := s.edges.take E_cap
      let p2 := decPair p1.2
      let eL := decWordLists p2.1
      let eR := decWordLists p2.2
      let vec : Fin (3 * K_z) → ℕ := fun idx ↦
        if idx.val < K_z then
          ((List.finRange es.length).map fun i ↦
            if testPackedBit b (eL.getD i.val []) idx.val &&
                testPackedBit b (eR.getD i.val []) idx.val
            then 1 else 0).sum
        else if idx.val < 2 * K_z then
          if p.val < n_V && testPackedBit b s.potActiveBits (idx.val - K_z) then 1 else 0
        else
          if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) &&
              testPackedBit b s.potActiveBits (idx.val - 2 * K_z)
          then 1 else 0
      encPair p1.1 ((vecAddMonoid (3 * K_z)).codec.encode vec)
  set st2 : Fin N → List ℕ := fun p ↦
    encPair (input p) ((vecAddMonoid (3 * K_z)).codec.encode (vecCnt p))
  have hprepCnt_st : prepCnt.finalState st1 = st2 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [prepCnt, st1, st2, input]
    rw [decPair_encPair, decPair_encPair, decWordLists_encWordLists, decWordLists_encWordLists,
      phaseStateCodec.left_inv, List.take_of_length_le (he_len p)]
    congr 2; funext idx; dsimp only [vecCnt]
    by_cases h1 : idx.val < K_z
    · rw [ite_eq_left h1, ite_eq_left h1]
      congr 1
      rw [← map_finRange_getElem
        (fun e ↦ if testPackedBit b (if h : e.1 < N then (st ⟨e.1, h⟩).potActiveBits else [])
            idx.val &&
            testPackedBit b (if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).potActiveBits else [])
              idx.val
          then 1 else 0) (st p).edges]
      apply List.map_congr_left
      intro i _
      have hget : ∀ (f : ℕ × ℕ → List ℕ),
          ((st p).edges.map f).getD i.val [] = f ((st p).edges[i.val]'i.isLt) := fun f ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]; simp
      dsimp only [edgePotL, edgePotR]
      rw [hget, hget]
    · rw [ite_eq_right h1, ite_eq_right h1]
  have hred_S1 : W_phase + 2 + (3 + H * B) * (3 * K_z + 1) ≤ S := by
    have h1 : (3 + H * B) * (3 * K_z + 1) ≤
        (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) :=
      Nat.mul_le_mul_left _ (le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    omega
  have hred_S2 : B * (2 * max B (3 * K_z) + 2) ≤ S := by
    have h1 : max B (3 * K_z) ≤ max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) :=
      max_le (le_max_left _ _) (le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have h2 : B * (2 * max B (3 * K_z) + 2) ≤
        B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2) :=
      Nat.mul_le_mul_left B (by omega)
    exact h2.trans hAB2
  have hprepCnt_valid : prepCnt.ValidOn st1 := by
    apply MPCProtocol.localStep_validOn _ _ fun p ↦ by
      rw [← hann_eq]; exact hann_val.finalState_le p
    intro p
    have hst := congrFun hprepCnt_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; dsimp only [st2]
    rw [encPair_length]
    have h1 := hin_le p
    have h2 := (vecAddMonoid (3 * K_z)).width_le (vecCnt p)
    have h3 : 3 * K_z + 1 ≤ (3 + H * B) * (3 * K_z + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Step 4: `redCnt`
  let redCnt := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid (3 * K_z)) H B
  have hredCnt_spec := mpcTreeAllReduce_correct_and_valid (N := N) (S := S) (vecAddMonoid (3 * K_z))
    hH hB hN input vecCnt hin_le (by omega) ((Nat.mul_le_mul_left B (by omega)).trans hred_S2)
  set totCnt : Fin (3 * K_z) → ℕ := blockFold (vecAddMonoid (3 * K_z)) vecCnt 0 N
  set prefCnt : Fin N → Fin (3 * K_z) → ℕ := fun p ↦
    blockFold (vecAddMonoid (3 * K_z)) vecCnt 0 p.val
  have hP_eq : P = (((prepEv.seq annPot).seq prepCnt).seq redCnt).castRounds
      (by dsimp only [evalPotRounds]; omega) := rfl
  refine ⟨?_, totCnt, prefCnt, ?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn hprepEv_valid
        rw [hprepEv_st]; exact hann_val
      · rw [MPCProtocol.seq_finalState, hprepEv_st, hann_eq]; exact hprepCnt_valid
    · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepEv_st, hann_eq, hprepCnt_st]
      exact hredCnt_spec.1
  · intro p
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepEv_st, hann_eq, hprepCnt_st]
    exact hredCnt_spec.2 p
  · intro g potS potT
    have htot_sum : ∀ idx : Fin (3 * K_z),
        totCnt idx = ((List.finRange N).map fun p ↦ vecCnt p idx).sum := fun idx ↦ by
      dsimp only [totCnt]; rw [blockFold_eq_foldl_filter]
      have hfilt : (List.finRange N).filter (fun p ↦ decide (0 ≤ p.val ∧ p.val < N)) =
          List.finRange N :=
        List.filter_eq_self.mpr fun p _ ↦ decide_eq_true ⟨Nat.zero_le _, p.isLt⟩
      rw [hfilt, ← List.foldl_map, vecAddMonoid_foldl, List.map_map]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [htot_sum]
      have hm1 : ((List.finRange N).map fun p ↦ vecCnt p ⟨g.val, by omega⟩) =
          (List.finRange N).map fun p ↦ ((st p).edges.map fun e ↦
            if h : e.1 < n_V ∧ e.2 < n_V then
              if testPackedBit b (st ⟨e.1, by omega⟩).potActiveBits g.val &&
                  testPackedBit b (st ⟨n_V + e.2, by omega⟩).potActiveBits g.val
              then 1 else 0
            else 0).sum := by
        apply List.map_congr_left; intro p _
        dsimp only [vecCnt]; rw [ite_eq_left g.isLt]
        congr 1; apply List.map_congr_left; intro e he
        have hlt := hrep.edges_lt p e he
        rw [dite_eq_left hlt, dite_eq_left (by omega : e.1 < N),
          dite_eq_left (by omega : n_V + e.2 < N)]
      rw [hm1, ← sum_map_flatMap]
      let P_e : Fin n_V → Fin n_V → Bool := fun u v ↦
        testPackedBit b (st ⟨u.val, by omega⟩).potActiveBits g.val &&
          testPackedBit b (st ⟨n_V + v.val, by omega⟩).potActiveBits g.val
      have hsum := hrep.sum_all P_e
      dsimp only [P_e] at hsum
      rw [hsum]
      exact card_filter_all_eq_edgesBetween eV hn_V G b (fun p ↦ (st p).potActiveBits) g.val
    · rw [htot_sum, leftSetOf_card_eq_sum]
      congr 1; apply List.map_congr_left; intro p _
      dsimp only [vecCnt]
      rw [ite_eq_right (by omega : ¬(K_z + g.val < K_z)),
        ite_eq_left (by omega : K_z + g.val < 2 * K_z),
        show K_z + g.val - K_z = g.val by omega]
    · rw [htot_sum, rightSetOf_card_eq_sum]
      congr 1; apply List.map_congr_left; intro p _
      dsimp only [vecCnt]
      rw [ite_eq_right (by omega : ¬(2 * K_z + g.val < K_z)),
        ite_eq_right (by omega : ¬(2 * K_z + g.val < 2 * K_z)),
        show 2 * K_z + g.val - 2 * K_z = g.val by omega]

end DensityGridAndEval

section BinarySearchStep

/-- Exact round count of one binary-search step (`mpcBSStep`). -/
@[expose] def bsStepRounds (H D_key k R_ph : ℕ) : ℕ :=
  R_ph * singlePhaseRounds H D_key k + evalPotRounds H D_key

/-- Formula for `bsStepRounds`. -/
theorem bsStepRounds_eq (H D_key k R_ph : ℕ) :
    bsStepRounds H D_key k R_ph = R_ph * singlePhaseRounds H D_key k + evalPotRounds H D_key :=
  rfl

/-- One binary-search iteration over density guesses `DOf : ℕ → ℝ`: resets active sets to
`(univ, univ)`, runs `mpcIterPhases` (`R_ph` phases), evaluates all `K_z` potential pairs via
`mpcEvalPotDensities`, and narrows `[lo, hi)` while recording the best found vertex mask. -/
noncomputable def mpcBSStep {N S : ℕ} (hN_pos : 0 < N)
    (H B D_key n_V E_cap K_z b t d_cap M_cap k n_param R_ph : ℕ) (hd_cap : 1 ≤ d_cap)
    (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (coinsSeq : Fin R_ph → ℕ → PhaseCoins n_V K_z t) :
    MPCProtocol N S (bsStepRounds H D_key k R_ph) (Fin N → List ℕ) :=
  let W_mask := K_z / b + 1
  let prepBS : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let st := phaseStateCodec.decode raw
      let lo := st.bsCarry.getD 1 0
      let hi := st.bsCarry.getD 2 0
      let bf := st.bsCarry.getD 3 0
      let bb := st.bsCarry.getD 4 0
      let mid := (lo + hi) / 2
      let act := if p.val < 2 * n_V then packBits K_z b (fun _ ↦ true)
        else packBits K_z b (fun _ ↦ false)
      phaseStateCodec.encode
        ⟨[mid, lo, hi, bf, bb], st.edges, act, packBits K_z b (fun _ ↦ false),
          packBits K_z b (fun _ ↦ false)⟩
  let iterP := mpcIterPhases (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap
    k n_param R_ph hd_cap ε α DOf zOf coinsSeq
  let evalP := mpcEvalPotDensities (N := N) (S := S) H B D_key n_V E_cap K_z b
  let finBS : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let st := phaseStateCodec.decode (xs.getD 0 [])
      let totCnt := (vecAddMonoid (3 * K_z)).codec.decode (xs.getD 1 [])
      let mid := st.bsCarry.getD 0 0
      let lo := st.bsCarry.getD 1 0
      let hi := st.bsCarry.getD 2 0
      let bf := st.bsCarry.getD 3 0
      let bb := st.bsCarry.getD 4 0
      let newCarry : List ℕ :=
        if lo < hi then
          let goodG : Fin K_z → Bool := fun g ↦
            let eC := totCnt ⟨g.val, by omega⟩
            let sC := totCnt ⟨K_z + g.val, by omega⟩
            let tC := totCnt ⟨2 * K_z + g.val, by omega⟩
            let prop := 1 ≤ sC ∧ 1 ≤ tC ∧
              DOf mid / (2 * (1 + ε) ^ 2) ≤ (eC : ℝ) / Real.sqrt ((sC : ℝ) * (tC : ℝ))
            let _ := Classical.propDecidable prop
            decide prop
          match (List.finRange K_z).find? goodG with
          | some gStar =>
            [mid, mid + 1, hi, 1, if testPackedBit b st.potActiveBits gStar.val then 1 else 0]
          | none => [mid, lo, mid, bf, bb]
        else [mid, lo, hi, bf, bb]
      phaseStateCodec.encode ⟨newCarry, st.edges, st.activeBits, st.potActiveBits, st.potFoundBits⟩
  (((prepBS.seq iterP).seq evalP).seq finBS).castRounds (by dsimp only [bsStepRounds]; omega)

/-- Left vertex subset decoded from `bsCarry[4]` on machines `0 .. n_V - 1`. -/
def bestLeftSet {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (st : Fin N → PhaseMachineState) : Finset V :=
  (Finset.univ.filter fun u : Fin n_V ↦ (st ⟨u.val, by omega⟩).bsCarry.getD 4 0 = 1).map
    eV.symm.toEmbedding

/-- Right vertex subset decoded from `bsCarry[4]` on machines `n_V .. 2 * n_V - 1`. -/
def bestRightSet {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (st : Fin N → PhaseMachineState) : Finset V :=
  (Finset.univ.filter fun v : Fin n_V ↦ (st ⟨n_V + v.val, by omega⟩).bsCarry.getD 4 0 = 1).map
    eV.symm.toEmbedding

/-- Well-formed binary-search state invariant on `st : Fin N → PhaseMachineState`. -/
structure BSStateInv {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (G : Digraph V) (ε : ℝ) (DOf : ℕ → ℝ) (L_D : ℕ)
    (st : Fin N → PhaseMachineState) (curIdx lo hi bf : ℕ) : Prop where
  /-- Every machine stores `[curIdx, lo, hi, bf, bestBit]`. -/
  carry_eq : ∀ p, (st p).bsCarry = [curIdx, lo, hi, bf, (st p).bsCarry.getD 4 0]
  /-- Interval bounds `lo ≤ hi ≤ L_D`. -/
  lo_le_hi : lo ≤ hi
  /-- Upper bound `hi ≤ L_D`. -/
  hi_le : hi ≤ L_D
  /-- Unconditional lower-bound density soundness whenever `0 < lo`. -/
  sound : 0 < lo →
    bf = 1 ∧ (bestLeftSet eV hn st).Nonempty ∧ (bestRightSet eV hn st).Nonempty ∧
    DOf (lo - 1) / (2 * (1 + ε) ^ 2) ≤
      density G (bestLeftSet eV hn st) (bestRightSet eV hn st)

/-- Per-step good event at density index `mid` and ratio guess `gStar`. -/
@[expose] def BSStepGood {V : Type*} [Fintype V] [DecidableEq V] {n_V K_z t R_ph : ℕ}
    (eV : V ≃ Fin n_V)
    (G : Digraph V) (n_param : ℕ) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (gStar : Fin K_z) (d_cap : ℕ) (coinsSeq : Fin R_ph → ℕ → PhaseCoins n_V K_z t)
    (mid : ℕ) : Prop :=
  PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf gStar d_cap R_ph
    (fun ph ↦ coinsSeq ph mid) ⟨Finset.univ, Finset.univ, none⟩ ∧
  ∃ S' T',
    (algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf gStar R_ph
      (fun ph ↦ coinsSeq ph mid) ⟨Finset.univ, Finset.univ, none⟩).potential = some (S', T') ∧
    S'.Nonempty ∧ T'.Nonempty ∧ DOf mid / (2 * (1 + ε) ^ 2) ≤ density G S' T'

/-- Constructor for `BSStepGood` from its bounded-degree and potential-pair conditions. -/
theorem bsStepGood_intro {V : Type*} [Fintype V] [DecidableEq V] {n_V K_z t R_ph : ℕ}
    {eV : V ≃ Fin n_V} {G : Digraph V} {n_param : ℕ} {ε α : ℝ} {DOf : ℕ → ℝ} {zOf : Fin K_z → ℝ}
    {gStar : Fin K_z} {d_cap : ℕ} {coinsSeq : Fin R_ph → ℕ → PhaseCoins n_V K_z t} {mid : ℕ}
    (h1 : PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf gStar d_cap R_ph
      (fun ph ↦ coinsSeq ph mid) ⟨Finset.univ, Finset.univ, none⟩)
    (h2 : ∃ S' T',
      (algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf gStar R_ph
        (fun ph ↦ coinsSeq ph mid) ⟨Finset.univ, Finset.univ, none⟩).potential = some (S', T') ∧
      S'.Nonempty ∧ T'.Nonempty ∧ DOf mid / (2 * (1 + ε) ^ 2) ≤ density G S' T') :
    BSStepGood eV G n_param ε α DOf zOf gStar d_cap coinsSeq mid :=
  ⟨h1, h2⟩

/-- Full specification of one binary-search step `mpcBSStep`: unconditional `ValidOn`, exact edge
preservation, `BSStateInv` maintenance with halved interval width `2 * (hi' - lo') ≤ hi - lo`, and
upper-bound preservation `jStar < hi'` whenever `mid ≤ jStar` implies `BSStepGood`. -/
theorem mpcBSStep_spec {V : Type*} [Fintype V] [DecidableEq V]
    {N S H B D_key n_V E_cap K_z b t d_cap M_cap k n_param R_ph L_D : ℕ}
    (hN_pos : 0 < N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hKz : 1 ≤ K_z) (hb : 1 ≤ b) (hd_cap : 1 ≤ d_cap) (hM : 1 ≤ M_cap)
    (hkey_D : 2 * K_z * (2 * n_V) ≤ B ^ D_key)
    (ht_rad : t ≤ 2 ^ k - 1) (hball_cap : (d_cap + 1) ^ (2 ^ k - 1) ≤ M_cap)
    (eV : V ≃ Fin n_V) (G : Digraph V) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (st : Fin N → PhaseMachineState) (curIdx lo hi bf : ℕ)
    (coinsSeq : Fin R_ph → ℕ → PhaseCoins n_V K_z t)
    (hinv : BSStateInv eV hn_V G ε DOf L_D st curIdx lo hi bf)
    (hrep : EdgePartitionRep eV G fun p ↦ (st p).edges)
    (he_len : ∀ p, (st p).edges.length ≤ E_cap)
    (ha_len : ∀ p, (st p).activeBits.length ≤ K_z / b + 1)
    (hp_len : ∀ p, (st p).potActiveBits.length ≤ K_z / b + 1)
    (hf_len : ∀ p, (st p).potFoundBits.length ≤ K_z / b + 1)
    (hmem : PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap 5) :
    let W_mask := K_z / b + 1
    let input := fun p ↦ phaseStateCodec.encode (st p)
    let P := mpcBSStep (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap
      k n_param R_ph hd_cap ε α DOf zOf coinsSeq
    P.ValidOn input ∧
    ∃ (stNext : Fin N → PhaseMachineState) (curIdx' lo' hi' bf' : ℕ),
      (∀ p, P.finalState input p = phaseStateCodec.encode (stNext p)) ∧
      (∀ p, (stNext p).edges = (st p).edges) ∧
      (∀ p, (stNext p).activeBits.length ≤ W_mask ∧ (stNext p).potActiveBits.length ≤ W_mask ∧
        (stNext p).potFoundBits.length ≤ W_mask) ∧
      BSStateInv eV hn_V G ε DOf L_D stNext curIdx' lo' hi' bf' ∧
      2 * (hi' - lo') ≤ hi - lo ∧
      ∀ (jStar : ℕ) (gStar : Fin K_z), jStar < hi →
        (lo < hi → (lo + hi) / 2 ≤ jStar →
          BSStepGood eV G n_param ε α DOf zOf gStar d_cap coinsSeq ((lo + hi) / 2)) →
        jStar < hi' := by
  classical
  intro W_mask input P
  have hkey_4 : 4 * n_V ≤ B ^ D_key := by
    have h1 : 4 * n_V ≤ 2 * K_z * (2 * n_V) := by
      have : 2 * 1 * (2 * n_V) ≤ 2 * K_z * (2 * n_V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hKz)
      omega
    exact h1.trans hkey_D
  have hbs_len : ∀ p, (st p).bsCarry.length ≤ 5 := fun p ↦ by rw [hinv.carry_eq p]; simp
  set mid := (lo + hi) / 2
  set stPrep : Fin N → PhaseMachineState := fun p ↦
    ⟨[mid, lo, hi, bf, (st p).bsCarry.getD 4 0], (st p).edges,
      if p.val < 2 * n_V then packBits K_z b (fun _ ↦ true) else packBits K_z b (fun _ ↦ false),
      packBits K_z b (fun _ ↦ false), packBits K_z b (fun _ ↦ false)⟩
  let prepBS : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let s := phaseStateCodec.decode raw
      let lo0 := s.bsCarry.getD 1 0
      let hi0 := s.bsCarry.getD 2 0
      let bf0 := s.bsCarry.getD 3 0
      let bb0 := s.bsCarry.getD 4 0
      let m0 := (lo0 + hi0) / 2
      let act := if p.val < 2 * n_V then packBits K_z b (fun _ ↦ true)
        else packBits K_z b (fun _ ↦ false)
      phaseStateCodec.encode
        ⟨[m0, lo0, hi0, bf0, bb0], s.edges, act, packBits K_z b (fun _ ↦ false),
          packBits K_z b (fun _ ↦ false)⟩
  have hprepBS_st : prepBS.finalState input = fun p ↦ phaseStateCodec.encode (stPrep p) := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [prepBS, input, stPrep]
    rw [phaseStateCodec.left_inv]
    have hc := hinv.carry_eq p
    have h1 : (st p).bsCarry.getD 1 0 = lo := by rw [hc]; rfl
    have h2 : (st p).bsCarry.getD 2 0 = hi := by rw [hc]; rfl
    have h3 : (st p).bsCarry.getD 3 0 = bf := by rw [hc]; rfl
    rw [h1, h2, h3]
  have hprep_bs : ∀ p, (stPrep p).bsCarry.length ≤ 5 := fun _ ↦ by simp [stPrep]
  have hprep_a : ∀ p, (stPrep p).activeBits.length ≤ W_mask := fun p ↦ by
    dsimp only [stPrep]; split_ifs <;> simp [packBits_length, W_mask]
  have hprep_p : ∀ p, (stPrep p).potActiveBits.length ≤ W_mask := fun _ ↦
    (packBits_length K_z b _).le
  have hprep_f : ∀ p, (stPrep p).potFoundBits.length ≤ W_mask := fun _ ↦
    (packBits_length K_z b _).le
  have hprepBS_valid : prepBS.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ fun p ↦ by
      have h1 := phaseStateCodec_length_le 5 E_cap W_mask (st p) (hbs_len p) (he_len p)
        (ha_len p) (hp_len p) (hf_len p)
      have hAB1 := hmem.1; dsimp only [input]; dsimp only [W_mask] at h1; omega
    intro p
    have hst := congrFun hprepBS_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := phaseStateCodec_length_le 5 E_cap W_mask (stPrep p) (hprep_bs p) (he_len p)
      (hprep_a p) (hprep_p p) (hprep_f p)
    have hAB1 := hmem.1; dsimp only [W_mask] at h1; omega
  -- Step 2: `mpcIterPhases`
  let iterP := mpcIterPhases (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap
    k n_param R_ph hd_cap ε α DOf zOf coinsSeq
  have hidx_prep : ∀ p, (stPrep p).bsCarry.getD 0 0 = mid := fun _ ↦ rfl
  obtain ⟨hiter_val, stEnd, hiter_fin, hiter_pres, hiter_len, hiter_faith⟩ :=
    mpcIterPhases_spec (N := N) (S := S) (n_param := n_param) hN_pos hH hB hN hn_V hKz hb hd_cap hM
      hkey_D ht_rad hball_cap eV G ε α DOf zOf mid stPrep coinsSeq hidx_prep hrep hprep_bs he_len
      hprep_a hprep_p hprep_f hmem
  have hrep_end : EdgePartitionRep eV G fun p ↦ (stEnd p).edges := by
    have heq : (fun p ↦ (stEnd p).edges) = fun p ↦ (st p).edges := funext fun p ↦ (hiter_pres p).2
    rwa [heq]
  have hbs_end : ∀ p, (stEnd p).bsCarry.length ≤ 5 := fun p ↦ by
    rw [(hiter_pres p).1]; exact hprep_bs p
  have he_end : ∀ p, (stEnd p).edges.length ≤ E_cap := fun p ↦ by
    rw [(hiter_pres p).2]; exact he_len p
  -- Step 3: `mpcEvalPotDensities`
  let evalP := mpcEvalPotDensities (N := N) (S := S) H B D_key n_V E_cap K_z b
  obtain ⟨heval_val, totCnt, prefCnt, heval_fin, heval_cnt⟩ :=
    mpcEvalPotDensities_spec (N := N) (S := S) hH hB hN hn_V hKz hkey_4 eV G stEnd hrep_end
      hbs_end he_end (fun p ↦ (hiter_len p).1) (fun p ↦ (hiter_len p).2.1)
      (fun p ↦ (hiter_len p).2.2) hmem
  set evalOut : Fin N → List ℕ := fun p ↦ encWordLists [phaseStateCodec.encode (stEnd p),
    (vecAddMonoid (3 * K_z)).codec.encode totCnt, (vecAddMonoid (3 * K_z)).codec.encode (prefCnt p)]
  -- Step 4: `finBS`
  set goodG : Fin K_z → Bool := fun g ↦
    let eC := totCnt ⟨g.val, by omega⟩
    let sC := totCnt ⟨K_z + g.val, by omega⟩
    let tC := totCnt ⟨2 * K_z + g.val, by omega⟩
    let prop := 1 ≤ sC ∧ 1 ≤ tC ∧
      DOf mid / (2 * (1 + ε) ^ 2) ≤ (eC : ℝ) / Real.sqrt ((sC : ℝ) * (tC : ℝ))
    let _ := Classical.propDecidable prop
    decide prop
  set foundOpt := (List.finRange K_z).find? goodG
  set lo' : ℕ := if lo < hi then match foundOpt with | some _ => mid + 1 | none => lo else lo
  set hi' : ℕ := if lo < hi then match foundOpt with | some _ => hi | none => mid else hi
  set bf' : ℕ := if lo < hi then match foundOpt with | some _ => 1 | none => bf else bf
  set bb' : Fin N → ℕ := fun p ↦
    if lo < hi then
      match foundOpt with
      | some gStar => if testPackedBit b (stEnd p).potActiveBits gStar.val then 1 else 0
      | none => (st p).bsCarry.getD 4 0
    else (st p).bsCarry.getD 4 0
  set stNext : Fin N → PhaseMachineState := fun p ↦
    ⟨[mid, lo', hi', bf', bb' p], (stEnd p).edges, (stEnd p).activeBits,
      (stEnd p).potActiveBits, (stEnd p).potFoundBits⟩
  let finBS : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let s := phaseStateCodec.decode (xs.getD 0 [])
      let tc := (vecAddMonoid (3 * K_z)).codec.decode (xs.getD 1 [])
      let m0 := s.bsCarry.getD 0 0
      let lo0 := s.bsCarry.getD 1 0
      let hi0 := s.bsCarry.getD 2 0
      let bf0 := s.bsCarry.getD 3 0
      let bb0 := s.bsCarry.getD 4 0
      let nc : List ℕ :=
        if lo0 < hi0 then
          let gg : Fin K_z → Bool := fun g ↦
            let eC := tc ⟨g.val, by omega⟩
            let sC := tc ⟨K_z + g.val, by omega⟩
            let tC := tc ⟨2 * K_z + g.val, by omega⟩
            let prop := 1 ≤ sC ∧ 1 ≤ tC ∧
              DOf m0 / (2 * (1 + ε) ^ 2) ≤ (eC : ℝ) / Real.sqrt ((sC : ℝ) * (tC : ℝ))
            let _ := Classical.propDecidable prop
            decide prop
          match (List.finRange K_z).find? gg with
          | some gStar =>
            [m0, m0 + 1, hi0, 1, if testPackedBit b s.potActiveBits gStar.val then 1 else 0]
          | none => [m0, lo0, m0, bf0, bb0]
        else [m0, lo0, hi0, bf0, bb0]
      phaseStateCodec.encode ⟨nc, s.edges, s.activeBits, s.potActiveBits, s.potFoundBits⟩
  have hfinBS_st : ∀ p, finBS.finalState evalOut p = phaseStateCodec.encode (stNext p) := by
    intro p; rw [MPCProtocol.localStep_finalState]
    dsimp only [finBS, evalOut, stNext]
    rw [decWordLists_encWordLists]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, phaseStateCodec.left_inv, (vecAddMonoid (3 * K_z)).codec.left_inv]
    have hce : (stEnd p).bsCarry = [mid, lo, hi, bf, (st p).bsCarry.getD 4 0] := (hiter_pres p).1
    rw [hce]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    dsimp only [lo', hi', bf', bb', foundOpt]
    by_cases hlt : lo < hi
    · simp only [hlt, ite_true]
      congr 1; congr 1
      refine Eq.trans (b := match List.find? goodG (List.finRange K_z) with
          | some gStar =>
            [mid, mid + 1, hi, 1,
              if testPackedBit b (stEnd p).potActiveBits gStar.val = true then 1 else 0]
          | none => [mid, lo, mid, bf, (st p).bsCarry.getD 4 0]) ?_ ?_
      · congr 1; congr 1; funext g; dsimp only [goodG]; exact decide_eq_decide.mpr Iff.rfl
      · cases List.find? goodG (List.finRange K_z) <;> rfl
    · simp only [hlt, ite_false]
  have hfinBS_valid : finBS.ValidOn evalOut := by
    apply MPCProtocol.localStep_validOn _ _ fun p ↦ by
      dsimp only [evalOut]; rw [← heval_fin p]; exact heval_val.finalState_le p
    intro p
    have hst := hfinBS_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := phaseStateCodec_length_le 5 E_cap W_mask (stNext p) (by simp [stNext])
      (he_end p) (hiter_len p).1 (hiter_len p).2.1 (hiter_len p).2.2
    have hAB1 := hmem.1; dsimp only [W_mask] at h1; omega
  have hP_eq : P = (((prepBS.seq iterP).seq evalP).seq finBS).castRounds
      (by dsimp only [bsStepRounds]; omega) := rfl
  refine ⟨?_, stNext, mid, lo', hi', bf', ?_, fun p ↦ (hiter_pres p).2,
    fun p ↦ hiter_len p, ?_, ?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn hprepBS_valid
        rw [hprepBS_st]; exact hiter_val
      · rw [MPCProtocol.seq_finalState, hprepBS_st, funext hiter_fin]; exact heval_val
    · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepBS_st, funext hiter_fin,
        funext heval_fin]
      exact hfinBS_valid
  · intro p
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprepBS_st, funext hiter_fin,
      funext heval_fin]
    exact hfinBS_st p
  -- `BSStateInv` on `stNext`
  · refine ⟨fun p ↦ by simp [stNext], ?_, ?_, ?_⟩
    · dsimp only [lo', hi']
      by_cases hlt : lo < hi
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        cases foundOpt <;> dsimp only [mid] <;> omega
      · rw [ite_eq_right hlt, ite_eq_right hlt]; exact hinv.lo_le_hi
    · dsimp only [hi']
      by_cases hlt : lo < hi
      · rw [ite_eq_left hlt]; cases foundOpt <;> dsimp only [mid] <;> have := hinv.hi_le <;> omega
      · rw [ite_eq_right hlt]; exact hinv.hi_le
    · intro hlo'_pos
      have hsame_best : (∀ p, bb' p = (st p).bsCarry.getD 4 0) →
          bestLeftSet eV hn_V stNext = bestLeftSet eV hn_V st ∧
          bestRightSet eV hn_V stNext = bestRightSet eV hn_V st := fun hbb ↦ by
        constructor
        · ext u; dsimp only [bestLeftSet, stNext]
          simp [hbb]
        · ext v; dsimp only [bestRightSet, stNext]
          simp [hbb]
      by_cases hlt : lo < hi
      · cases hopt : foundOpt with
        | some gStar =>
          have hgg : goodG gStar = true := List.find?_some hopt
          dsimp only [goodG] at hgg
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hgg
          obtain ⟨hcntE, hcntS, hcntT⟩ := heval_cnt gStar
          rw [hcntE, hcntS, hcntT] at hgg
          have hlo'_eq : lo' = mid + 1 := by simp [lo', hlt, hopt]
          have hbf'_eq : bf' = 1 := by simp [bf', hlt, hopt]
          have hL_eq : bestLeftSet eV hn_V stNext =
              leftSetOf eV hn_V b (fun p ↦ (stEnd p).potActiveBits) gStar.val := by
            ext u; rw [mem_leftSetOf_iff]; dsimp only [bestLeftSet, stNext, bb']
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk,
              List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, hlt, ite_true, hopt]
            constructor
            · rintro ⟨i, hi_eq, rfl⟩
              simp only [Equiv.apply_symm_apply]
              by_contra hf
              rw [Bool.eq_false_iff.mpr hf] at hi_eq; simp at hi_eq
            · intro ht
              refine ⟨eV u, ?_, Equiv.symm_apply_apply eV u⟩
              rw [ht]; rfl
          have hR_eq : bestRightSet eV hn_V stNext =
              rightSetOf eV hn_V b (fun p ↦ (stEnd p).potActiveBits) gStar.val := by
            ext v; rw [mem_rightSetOf_iff]; dsimp only [bestRightSet, stNext, bb']
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk,
              List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, hlt, ite_true, hopt]
            constructor
            · rintro ⟨i, hi_eq, rfl⟩
              simp only [Equiv.apply_symm_apply]
              by_contra hf
              rw [Bool.eq_false_iff.mpr hf] at hi_eq; simp at hi_eq
            · intro ht
              refine ⟨eV v, ?_, Equiv.symm_apply_apply eV v⟩
              rw [ht]; rfl
          rw [hbf'_eq, hlo'_eq, Nat.add_sub_cancel, hL_eq, hR_eq]
          refine ⟨rfl, Finset.card_pos.mp hgg.1, Finset.card_pos.mp hgg.2.1, ?_⟩
          rw [density_eq]
          exact hgg.2.2
        | none =>
          have hlo'_eq : lo' = lo := by simp [lo', hlt, hopt]
          have hbf'_eq : bf' = bf := by simp [bf', hlt, hopt]
          have hbb : ∀ p, bb' p = (st p).bsCarry.getD 4 0 := fun p ↦ by simp [bb', hlt, hopt]
          obtain ⟨hL, hR⟩ := hsame_best hbb
          rw [hlo'_eq, hbf'_eq, hL, hR]
          exact hinv.sound (hlo'_eq ▸ hlo'_pos)
      · have hlo'_eq : lo' = lo := by simp [lo', hlt]
        have hbf'_eq : bf' = bf := by simp [bf', hlt]
        have hbb : ∀ p, bb' p = (st p).bsCarry.getD 4 0 := fun p ↦ by simp [bb', hlt]
        obtain ⟨hL, hR⟩ := hsame_best hbb
        rw [hlo'_eq, hbf'_eq, hL, hR]
        exact hinv.sound (hlo'_eq ▸ hlo'_pos)
  -- Interval halving: `2 * (hi' - lo') ≤ hi - lo`
  · dsimp only [lo', hi']
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      cases foundOpt <;> dsimp only [mid] <;> omega
    · rw [ite_eq_right hlt, ite_eq_right hlt]; have := hinv.lo_le_hi; omega
  -- Upper-bound preservation `jStar < hi'`!
  · intro jStar gStar hjStar_hi hgood_mid
    dsimp only [hi']
    by_cases hlt : lo < hi
    · rw [ite_eq_left hlt]
      cases hopt : foundOpt with
      | some _ => exact hjStar_hi
      | none =>
        by_contra hle
        have hmid_le : mid ≤ jStar := Nat.le_of_not_lt hle
        obtain ⟨hgood_ph, S', T', hpot, hS'ne, hT'ne, hden⟩ := hgood_mid hlt hmid_le
        have hmatch0 : PhaseStateMatches eV hn_V b stPrep gStar.val
            ⟨Finset.univ, Finset.univ, none⟩ := by
          refine ⟨?_, ?_, fun _ ↦ ?_, fun _ _ h ↦ by simp at h⟩
          · ext u; rw [mem_leftSetOf_iff]
            dsimp only [stPrep]; rw [ite_eq_left (by omega : (eV u).val < 2 * n_V),
              testPackedBit_packBits hb _ gStar]; simp
          · ext v; rw [mem_rightSetOf_iff]
            dsimp only [stPrep]; rw [ite_eq_left (by omega : n_V + (eV v).val < 2 * n_V),
              testPackedBit_packBits hb _ gStar]; simp
          · dsimp only [stPrep]
            rw [testPackedBit_packBits hb _ gStar]; rfl
        have hmatch_end := hiter_faith gStar ⟨Finset.univ, Finset.univ, none⟩ hmatch0 hgood_ph
        obtain ⟨hpotL, hpotR⟩ := hmatch_end.2.2.2 S' T' hpot
        obtain ⟨hcntE, hcntS, hcntT⟩ := heval_cnt gStar
        rw [hpotL, hpotR] at hcntE
        rw [hpotL] at hcntS
        rw [hpotR] at hcntT
        have hgg_true : goodG gStar = true := by
          dsimp only [goodG]
          rw [@decide_eq_true_eq _ (Classical.propDecidable _), hcntE, hcntS, hcntT]
          refine ⟨hS'ne.card_pos, hT'ne.card_pos, ?_⟩
          rw [← density_eq]; exact hden
        have hnone := List.find?_eq_none.mp hopt gStar (List.mem_finRange gStar)
        exact hnone hgg_true
    · rw [ite_eq_right hlt]; exact hjStar_hi

end BinarySearchStep

section FullBinarySearch

/-- Exact round count of `mpcBinarySearch`. -/
@[expose] def binarySearchRounds (H D_key k R_ph K_bs : ℕ) : ℕ :=
  K_bs * bsStepRounds H D_key k R_ph

/-- Formula for `binarySearchRounds`. -/
theorem binarySearchRounds_eq (H D_key k R_ph K_bs : ℕ) :
    binarySearchRounds H D_key k R_ph K_bs = K_bs * bsStepRounds H D_key k R_ph :=
  rfl

/-- Full deterministic binary-search MPC protocol on an arbitrary `MPCEdgePartition` given
pre-sampled coin tables `coinsAll : Fin K_bs → Fin R_ph → ℕ → PhaseCoins n_V K_z t`, outputting
the best found `(S_out, T_out) : Finset V × Finset V`. -/
noncomputable def mpcBinarySearch {V : Type*} {N S n_V : ℕ} (eV : V ≃ Fin n_V) (hN_pos : 0 < N)
    (hn_V : 2 * n_V ≤ N) (H B D_key E_cap K_z b t d_cap M_cap k n_param R_ph L_D K_bs : ℕ)
    (hd_cap : 1 ≤ d_cap) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (coinsAll : Fin K_bs → Fin R_ph → ℕ → PhaseCoins n_V K_z t) :
    MPCProtocol N S (binarySearchRounds H D_key k R_ph K_bs) (Finset V × Finset V) :=
  let W_mask := K_z / b + 1
  let initP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let es := (decodeEdgeList eV raw).map fun e ↦ ((eV e.1).val, (eV e.2).val)
      phaseStateCodec.encode
        ⟨[0, 0, L_D, 0, 0], es, List.replicate W_mask 0,
          List.replicate W_mask 0, List.replicate W_mask 0⟩
  let loopP : MPCProtocol N S (K_bs * bsStepRounds H D_key k R_ph) (Fin N → List ℕ) :=
    MPCProtocol.iter K_bs fun s ↦
      mpcBSStep (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap k n_param
        R_ph hd_cap ε α DOf zOf (coinsAll s)
  let extractP : MPCProtocol N S 0 (Finset V × Finset V) :=
    { init := fun _ raw ↦ raw
      send := fun r ↦ Fin.elim0 r
      recv := fun r ↦ Fin.elim0 r
      output := fun finalRaw ↦
        let st : Fin N → PhaseMachineState := fun p ↦ phaseStateCodec.decode (finalRaw p)
        (bestLeftSet eV hn_V st, bestRightSet eV hn_V st) }
  ((initP.seq loopP).seq extractP).castRounds (by dsimp only [binarySearchRounds]; omega)

/-- Deterministic trace of binary-search machine states after `s ≤ K_bs` steps (depending ONLY on
the first `s` coin tables `coinsAll 0 .. coinsAll (s - 1)`). -/
noncomputable def bsTraceState {V : Type*} {N S n_V : ℕ} (eV : V ≃ Fin n_V) (hN_pos : 0 < N)
    (H B D_key E_cap K_z b t d_cap M_cap k n_param R_ph L_D : ℕ) (hd_cap : 1 ≤ d_cap)
    (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (initRaw : Fin N → List ℕ) :
    ∀ s : ℕ, (Fin s → Fin R_ph → ℕ → PhaseCoins n_V K_z t) → Fin N → List ℕ
  | 0, _ =>
    let W_mask := K_z / b + 1
    fun p ↦
      let es := (decodeEdgeList eV (initRaw p)).map fun e ↦ ((eV e.1).val, (eV e.2).val)
      phaseStateCodec.encode
        ⟨[0, 0, L_D, 0, 0], es, List.replicate W_mask 0,
          List.replicate W_mask 0, List.replicate W_mask 0⟩
  | s + 1, coinsPref =>
    let prevRaw := bsTraceState (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap
      k n_param R_ph L_D hd_cap ε α DOf zOf initRaw s
      (fun j ↦ coinsPref ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    (mpcBSStep (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap k n_param
      R_ph hd_cap ε α DOf zOf (coinsPref ⟨s, Nat.lt_succ_self s⟩)).finalState prevRaw

/-- Current binary-search interval `(lo, hi)` read from machine `0` of `bsTraceState`. -/
noncomputable def bsTraceInterval {V : Type*} {N S n_V : ℕ} (eV : V ≃ Fin n_V) (hN_pos : 0 < N)
    (H B D_key E_cap K_z b t d_cap M_cap k n_param R_ph L_D : ℕ) (hd_cap : 1 ≤ d_cap)
    (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (initRaw : Fin N → List ℕ) (s : ℕ)
    (coinsPref : Fin s → Fin R_ph → ℕ → PhaseCoins n_V K_z t) : ℕ × ℕ :=
  let st0 := phaseStateCodec.decode
    (bsTraceState (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap k n_param
      R_ph L_D hd_cap ε α DOf zOf initRaw s coinsPref ⟨0, hN_pos⟩)
  (st0.bsCarry.getD 1 0, st0.bsCarry.getD 2 0)

/-- Adaptive all-steps good event for binary search: at every step `s < K_bs`, if the interval
`(lo_s, hi_s)` determined by steps `0 .. s - 1` satisfies `lo_s < hi_s` and
`mid_s = (lo_s + hi_s) / 2 ≤ jStar`, then `BSStepGood` holds at `mid_s` with `coinsAll s`. -/
@[expose] def BSAllStepsGood {V : Type*} [Fintype V] [DecidableEq V] {N S n_V K_z t R_ph : ℕ}
    (eV : V ≃ Fin n_V) (hN_pos : 0 < N)
    (H B D_key E_cap b d_cap M_cap k n_param L_D : ℕ) (hd_cap : 1 ≤ d_cap)
    (G : Digraph V) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (jStar : ℕ) (gStar : Fin K_z) (initRaw : Fin N → List ℕ) :
    ∀ s : ℕ, (Fin s → Fin R_ph → ℕ → PhaseCoins n_V K_z t) → Prop
  | 0, _ => True
  | s + 1, coinsPref =>
    let pref : Fin s → Fin R_ph → ℕ → PhaseCoins n_V K_z t :=
      fun j ↦ coinsPref ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let iv := bsTraceInterval (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap
      k n_param R_ph L_D hd_cap ε α DOf zOf initRaw s pref
    BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k n_param L_D
      hd_cap G ε α DOf zOf jStar gStar initRaw s pref ∧
    (iv.1 < iv.2 → (iv.1 + iv.2) / 2 ≤ jStar →
      BSStepGood eV G n_param ε α DOf zOf gStar d_cap (coinsPref ⟨s, Nat.lt_succ_self s⟩)
        ((iv.1 + iv.2) / 2))

/-- Base case of `BSAllStepsGood`: vacuously true for `0` binary-search steps. -/
theorem bsAllStepsGood_zero {V : Type*} [Fintype V] [DecidableEq V] {N S n_V K_z t R_ph : ℕ}
    (eV : V ≃ Fin n_V) (hN_pos : 0 < N)
    (H B D_key E_cap b d_cap M_cap k n_param L_D : ℕ) (hd_cap : 1 ≤ d_cap)
    (G : Digraph V) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (jStar : ℕ) (gStar : Fin K_z) (initRaw : Fin N → List ℕ)
    (coinsPref : Fin 0 → Fin R_ph → ℕ → PhaseCoins n_V K_z t) :
    BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k n_param L_D
      hd_cap G ε α DOf zOf jStar gStar initRaw 0 coinsPref :=
  trivial

/-- Inductive step of `BSAllStepsGood`. -/
theorem bsAllStepsGood_succ {V : Type*} [Fintype V] [DecidableEq V] {N S n_V K_z t R_ph : ℕ}
    (eV : V ≃ Fin n_V) (hN_pos : 0 < N)
    (H B D_key E_cap b d_cap M_cap k n_param L_D : ℕ) (hd_cap : 1 ≤ d_cap)
    (G : Digraph V) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (jStar : ℕ) (gStar : Fin K_z) (initRaw : Fin N → List ℕ)
    (s : ℕ) (coinsPref : Fin (s + 1) → Fin R_ph → ℕ → PhaseCoins n_V K_z t) :
    BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k n_param L_D
      hd_cap G ε α DOf zOf jStar gStar initRaw (s + 1) coinsPref ↔
      let pref : Fin s → Fin R_ph → ℕ → PhaseCoins n_V K_z t :=
        fun j ↦ coinsPref ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let iv := bsTraceInterval (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap
        k n_param R_ph L_D hd_cap ε α DOf zOf initRaw s pref
      BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k n_param L_D
        hd_cap G ε α DOf zOf jStar gStar initRaw s pref ∧
      (iv.1 < iv.2 → (iv.1 + iv.2) / 2 ≤ jStar →
        BSStepGood eV G n_param ε α DOf zOf gStar d_cap (coinsPref ⟨s, Nat.lt_succ_self s⟩)
          ((iv.1 + iv.2) / 2)) :=
  Iff.rfl

/-- Convert an `MPCEdgePartition N_in S_in G` (padded to `N` machines) into an `EdgePartitionRep`.
-/
theorem edgePartitionRep_of_mpcEdgePartition {V : Type*} {N_in N S_in n_V : ℕ} {G : Digraph V}
    (eV : V ≃ Fin n_V) (hN_in : N_in ≤ N) (part : MPCEdgePartition N_in S_in G) :
    EdgePartitionRep eV G fun p : Fin N ↦
      (decodeEdgeList eV (encodeEdgePartition eV hN_in part p)).map
        fun e ↦ ((eV e.1).val, (eV e.2).val) := by
  have henc_nil : encodeEdgeList eV [] = [] :=
    List.eq_nil_of_length_eq_zero (by rw [encodeEdgeList_length]; rfl)
  have hdec_nil : decodeEdgeList eV [] = [] := by
    rw [← henc_nil, decodeEdgeList_encodeEdgeList]
  have hdec_eq : ∀ p : Fin N,
      decodeEdgeList eV (encodeEdgePartition eV hN_in part p) =
        if h : p.val < N_in then part.edges ⟨p.val, h⟩ else [] := fun p ↦ by
    rw [encodeEdgePartition_apply]
    by_cases h : p.val < N_in
    · rw [dite_eq_left h, dite_eq_left h, decodeEdgeList_encodeEdgeList]
    · rw [dite_eq_right h, dite_eq_right h, hdec_nil]
  refine ⟨?_, ?_, ?_⟩
  · intro p e he
    obtain ⟨uv, _, rfl⟩ := List.mem_map.mp he
    exact ⟨(eV uv.1).isLt, (eV uv.2).isLt⟩
  · have hnodup_map : ∀ (l : List (V × V)), l.Nodup →
        (l.map fun e ↦ ((eV e.1).val, (eV e.2).val)).Nodup := fun l hl ↦
      hl.map fun e₁ e₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (eV.injective (Fin.ext h.1)) (eV.injective (Fin.ext h.2))
    rw [List.nodup_flatMap]
    refine ⟨fun p _ ↦ ?_, ?_⟩
    · rw [hdec_eq p]
      by_cases h : p.val < N_in
      · rw [dite_eq_left h]; exact hnodup_map _ (part.nodup ⟨p.val, h⟩)
      · rw [dite_eq_right h]; simp
    · exact (List.nodup_finRange N).imp_of_mem fun {p₁ p₂} _ _ hne e he₁ he₂ ↦ by
        dsimp only at he₁ he₂
        rw [hdec_eq p₁] at he₁; rw [hdec_eq p₂] at he₂
        by_cases h1 : p₁.val < N_in
        · rw [dite_eq_left h1] at he₁
          by_cases h2 : p₂.val < N_in
          · rw [dite_eq_left h2] at he₂
            obtain ⟨uv₁, huv₁, rfl⟩ := List.mem_map.mp he₁
            obtain ⟨uv₂, huv₂, heq⟩ := List.mem_map.mp he₂
            simp only [Prod.mk.injEq] at heq
            have huv : uv₁ = uv₂ :=
              Prod.ext (eV.injective (Fin.ext heq.1.symm)) (eV.injective (Fin.ext heq.2.symm))
            have hp := part.disjoint ⟨p₁.val, h1⟩ ⟨p₂.val, h2⟩ uv₁ huv₁ (huv ▸ huv₂)
            exact hne (Fin.ext (congrArg (Fin.val (n := N_in)) hp))
          · rw [dite_eq_right h2] at he₂; simp at he₂
        · rw [dite_eq_right h1] at he₁; simp at he₁
  · intro u v
    rw [List.mem_flatMap, ← part.mem_iff (eV.symm u, eV.symm v)]
    constructor
    · rintro ⟨p, _, hp⟩
      rw [hdec_eq p] at hp
      by_cases h : p.val < N_in
      · rw [dite_eq_left h] at hp
        obtain ⟨uv, huv, heq⟩ := List.mem_map.mp hp
        simp only [Prod.mk.injEq] at heq
        have huv_eq : uv = (eV.symm u, eV.symm v) := Prod.ext
          (by apply eV.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext heq.1)
          (by apply eV.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext heq.2)
        exact ⟨⟨p.val, h⟩, huv_eq ▸ huv⟩
      · rw [dite_eq_right h] at hp; simp at hp
    · rintro ⟨q, hq⟩
      refine ⟨⟨q.val, lt_of_lt_of_le q.isLt hN_in⟩, List.mem_finRange _, ?_⟩
      rw [hdec_eq, dite_eq_left q.isLt, List.mem_map]
      exact ⟨(eV.symm u, eV.symm v), hq, by simp⟩

/-- End-to-end specification of `mpcBinarySearch`: unconditional `ValidOn` on any
`MPCEdgePartition N_in S_in G` with `S_in / 2 ≤ E_cap` and `S_in ≤ S`, AND whenever
`BSAllStepsGood` holds on `jStar < L_D` (with `L_D < 2 ^ K_bs`, `DOf` monotone), the output
`(S_out, T_out)` is nonempty with `DOf jStar / (2 * (1 + ε)^2) ≤ density G S_out T_out`. -/
theorem mpcBinarySearch_spec {V : Type*} [Fintype V] [DecidableEq V]
    {N_in N S_in S H B D_key n_V E_cap K_z b t d_cap M_cap k n_param R_ph L_D K_bs : ℕ}
    (hN_pos : 0 < N) (hN_in : N_in ≤ N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H)
    (hn_V : 2 * n_V ≤ N) (hKz : 1 ≤ K_z) (hb : 1 ≤ b) (hd_cap : 1 ≤ d_cap) (hM : 1 ≤ M_cap)
    (hkey_D : 2 * K_z * (2 * n_V) ≤ B ^ D_key)
    (ht_rad : t ≤ 2 ^ k - 1) (hball_cap : (d_cap + 1) ^ (2 ^ k - 1) ≤ M_cap)
    (hK_bs : L_D < 2 ^ K_bs) (hSin_E : S_in / 2 ≤ E_cap) (hSin_S : S_in ≤ S)
    (eV : V ≃ Fin n_V) (G : Digraph V) (part : MPCEdgePartition N_in S_in G)
    (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (hD_mono : ∀ x y, x ≤ y → DOf x ≤ DOf y)
    (coinsAll : Fin K_bs → Fin R_ph → ℕ → PhaseCoins n_V K_z t)
    (hmem : PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap 5) :
    let input := encodeEdgePartition eV hN_in part
    let P := mpcBinarySearch (N := N) (S := S) eV hN_pos hn_V H B D_key E_cap K_z b t d_cap
      M_cap k n_param R_ph L_D K_bs hd_cap ε α DOf zOf coinsAll
    P.ValidOn input ∧
    ∀ (jStar : ℕ) (gStar : Fin K_z), jStar < L_D →
      BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k n_param L_D
        hd_cap G ε α DOf zOf jStar gStar input K_bs coinsAll →
      let out := P.run input
      out.1.Nonempty ∧ out.2.Nonempty ∧
        DOf jStar / (2 * (1 + ε) ^ 2) ≤ density G out.1 out.2 := by
  intro input P
  set W_mask := K_z / b + 1
  have hrep0 := edgePartitionRep_of_mpcEdgePartition eV hN_in part
  have henc_nil : encodeEdgeList eV [] = [] :=
    List.eq_nil_of_length_eq_zero (by rw [encodeEdgeList_length]; rfl)
  have hdec_nil : decodeEdgeList eV [] = [] := by
    rw [← henc_nil, decodeEdgeList_encodeEdgeList]
  have he0_len : ∀ p : Fin N,
      ((decodeEdgeList eV (input p)).map fun e ↦ ((eV e.1).val, (eV e.2).val)).length ≤ E_cap := by
    intro p; rw [List.length_map]; dsimp only [input]; rw [encodeEdgePartition_apply]
    by_cases h : p.val < N_in
    · rw [dite_eq_left h, decodeEdgeList_encodeEdgeList]
      have hm := part.mem_le ⟨p.val, h⟩; omega
    · rw [dite_eq_right h, hdec_nil]; simp
  set st0 : Fin N → PhaseMachineState := fun p ↦
    ⟨[0, 0, L_D, 0, 0],
      (decodeEdgeList eV (input p)).map fun e ↦ ((eV e.1).val, (eV e.2).val),
      List.replicate W_mask 0, List.replicate W_mask 0, List.replicate W_mask 0⟩
  let initP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let es := (decodeEdgeList eV raw).map fun e ↦ ((eV e.1).val, (eV e.2).val)
      phaseStateCodec.encode
        ⟨[0, 0, L_D, 0, 0], es, List.replicate W_mask 0,
          List.replicate W_mask 0, List.replicate W_mask 0⟩
  have hinit_st : initP.finalState input = fun p ↦ phaseStateCodec.encode (st0 p) := by
    funext p; rw [MPCProtocol.localStep_finalState]
  have hinit_valid : initP.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ fun p ↦
      (encodeEdgePartition_length_le eV hN_in part p).trans hSin_S
    intro p
    have hst := congrFun hinit_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := phaseStateCodec_length_le 5 E_cap W_mask (st0 p) (by simp [st0]) (he0_len p)
      (by simp [st0]) (by simp [st0]) (by simp [st0])
    have hAB1 := hmem.1; dsimp only [W_mask] at h1; omega
  set stepP : Fin K_bs → MPCProtocol N S (bsStepRounds H D_key k R_ph) (Fin N → List ℕ) :=
    fun s ↦ mpcBSStep (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap
      k n_param R_ph hd_cap ε α DOf zOf (coinsAll s)
  -- Connect `iter` fold with `bsTraceState` and maintain `BSStateInv` + width halving!
  have htrace_eq : ∀ (s : ℕ) (hs : s ≤ K_bs),
      (List.finRange s).foldl
        (fun raw i ↦ (stepP ⟨i.val, lt_of_lt_of_le i.isLt hs⟩).finalState raw)
        (fun p ↦ phaseStateCodec.encode (st0 p)) =
      bsTraceState (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap
        k n_param R_ph L_D hd_cap ε α DOf zOf input s
        (fun j ↦ coinsAll ⟨j.val, lt_of_lt_of_le j.isLt hs⟩) := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]
      exact congrArg (stepP ⟨s, hs⟩).finalState (ih (Nat.le_of_succ_le hs))
  have hinv_s : ∀ (s : ℕ) (hs : s ≤ K_bs),
      ∃ (cur : Fin N → PhaseMachineState) (curIdx lo hi bf : ℕ),
        (∀ p, bsTraceState (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap
          k n_param R_ph L_D hd_cap ε α DOf zOf input s
          (fun j ↦ coinsAll ⟨j.val, lt_of_lt_of_le j.isLt hs⟩) p =
          phaseStateCodec.encode (cur p)) ∧
        (∀ p, (cur p).edges = (st0 p).edges) ∧
        (∀ p, (cur p).activeBits.length ≤ W_mask ∧ (cur p).potActiveBits.length ≤ W_mask ∧
          (cur p).potFoundBits.length ≤ W_mask) ∧
        BSStateInv eV hn_V G ε DOf L_D cur curIdx lo hi bf ∧
        2 ^ s * (hi - lo) ≤ L_D ∧
        (∀ (jStar : ℕ) (gStar : Fin K_z), jStar < L_D →
          BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k n_param L_D
            hd_cap G ε α DOf zOf jStar gStar input s
            (fun j ↦ coinsAll ⟨j.val, lt_of_lt_of_le j.isLt hs⟩) →
          jStar < hi) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨st0, 0, 0, L_D, 0, fun _ ↦ rfl, fun _ ↦ rfl,
        fun _ ↦ ⟨by simp [st0], by simp [st0], by simp [st0]⟩,
        ⟨fun _ ↦ rfl, Nat.zero_le L_D, le_rfl, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩,
        by simp, fun jStar _ hj _ ↦ hj⟩
    | succ s ih =>
      intro hs
      obtain ⟨cur, curIdx, lo, hi, bf, hraw, hedges, hlen, hbi, hwid, hup⟩ :=
        ih (Nat.le_of_succ_le hs)
      have hrep_cur : EdgePartitionRep eV G fun p ↦ (cur p).edges := by
        have heq : (fun p ↦ (cur p).edges) = fun p ↦ (st0 p).edges := funext hedges
        rwa [heq]
      have he_cur : ∀ p, (cur p).edges.length ≤ E_cap := fun p ↦ by
        rw [hedges p]; exact he0_len p
      obtain ⟨_, next, curIdx', lo', hi', bf', hnext_fin, hnext_e, hnext_l, hbi', hhalf, hup'⟩ :=
        mpcBSStep_spec (N := N) (S := S) (n_param := n_param) (L_D := L_D) hN_pos hH hB hN hn_V hKz
          hb hd_cap hM hkey_D ht_rad hball_cap eV G ε α DOf zOf cur curIdx lo hi bf
          (coinsAll ⟨s, hs⟩) hbi hrep_cur he_cur (fun p ↦ (hlen p).1) (fun p ↦ (hlen p).2.1)
          (fun p ↦ (hlen p).2.2) hmem
      refine ⟨next, curIdx', lo', hi', bf', ?_, fun p ↦ (hnext_e p).trans (hedges p),
        hnext_l, hbi', ?_, ?_⟩
      · intro p
        dsimp only [bsTraceState]
        rw [funext hraw]
        exact hnext_fin p
      · calc 2 ^ (s + 1) * (hi' - lo')
            = 2 ^ s * (2 * (hi' - lo')) := by rw [pow_succ]; ring
          _ ≤ 2 ^ s * (hi - lo) := Nat.mul_le_mul_left _ hhalf
          _ ≤ L_D := hwid
      · intro jStar gStar hjL hgood
        obtain ⟨hgood_pref, hgood_last⟩ := hgood
        have hiv : bsTraceInterval (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap
            k n_param R_ph L_D hd_cap ε α DOf zOf input s
            (fun j ↦ coinsAll ⟨j.val, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt j.isLt) hs⟩) =
            (lo, hi) := by
          dsimp only [bsTraceInterval]
          rw [hraw ⟨0, hN_pos⟩, phaseStateCodec.left_inv, hbi.carry_eq ⟨0, hN_pos⟩]; rfl
        rw [hiv] at hgood_last
        exact hup' jStar gStar (hup jStar gStar hjL hgood_pref) hgood_last
  -- Unconditional `ValidOn`
  let loopP := MPCProtocol.iter K_bs stepP
  have hloop_valid : loopP.ValidOn (fun p ↦ phaseStateCodec.encode (st0 p)) := by
    apply MPCProtocol.iter_validOn K_bs stepP _ fun p ↦ by
      have h1 := phaseStateCodec_length_le 5 E_cap W_mask (st0 p) (by simp [st0]) (he0_len p)
        (by simp [st0]) (by simp [st0]) (by simp [st0])
      have hAB1 := hmem.1; dsimp only [W_mask] at h1; omega
    intro s
    obtain ⟨cur, curIdx, lo, hi, bf, hraw, hedges, hlen, hbi, _, _⟩ := hinv_s s.val s.isLt.le
    have hfold := htrace_eq s.val s.isLt.le
    have hfold' : (List.finRange s.val).foldl
        (fun raw i ↦ (stepP ⟨i.val, Nat.lt_trans i.isLt s.isLt⟩).finalState raw)
        (fun p ↦ phaseStateCodec.encode (st0 p)) = fun p ↦ phaseStateCodec.encode (cur p) :=
      hfold.trans (funext hraw)
    rw [hfold']
    have hrep_cur : EdgePartitionRep eV G fun p ↦ (cur p).edges := by
      have heq : (fun p ↦ (cur p).edges) = fun p ↦ (st0 p).edges := funext hedges
      rwa [heq]
    exact (mpcBSStep_spec (N := N) (S := S) (n_param := n_param) (L_D := L_D) hN_pos hH hB hN hn_V
      hKz hb hd_cap hM hkey_D ht_rad hball_cap eV G ε α DOf zOf cur curIdx lo hi bf (coinsAll s)
      hbi hrep_cur (fun p ↦ by rw [hedges p]; exact he0_len p)
      (fun p ↦ (hlen p).1) (fun p ↦ (hlen p).2.1) (fun p ↦ (hlen p).2.2) hmem).1
  let extractP : MPCProtocol N S 0 (Finset V × Finset V) :=
    { init := fun _ raw ↦ raw
      send := fun r ↦ Fin.elim0 r
      recv := fun r ↦ Fin.elim0 r
      output := fun finalRaw ↦
        let st : Fin N → PhaseMachineState := fun p ↦ phaseStateCodec.decode (finalRaw p)
        (bestLeftSet eV hn_V st, bestRightSet eV hn_V st) }
  have hR_eq : 0 + K_bs * bsStepRounds H D_key k R_ph + 0 =
      binarySearchRounds H D_key k R_ph K_bs := by
    dsimp only [binarySearchRounds]; omega
  have hP_eq : P = ((initP.seq loopP).seq extractP).castRounds hR_eq := rfl
  refine ⟨?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    have h12 : (initP.seq loopP).ValidOn input := by
      apply MPCProtocol.seq_validOn hinit_valid
      rw [hinit_st]; exact hloop_valid
    apply MPCProtocol.seq_validOn h12
    exact ⟨fun p ↦ h12.finalState_le p,
      fun k' hk p ↦ (by cases Nat.eq_zero_of_le_zero hk; exact h12.finalState_le p),
      fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  · intro jStar gStar hjL hgood
    obtain ⟨cur, curIdx, lo, hi, bf, hraw, _, _, hbi, hwid, hup⟩ := hinv_s K_bs le_rfl
    have hfin : (initP.seq loopP).finalState input = fun p ↦ phaseStateCodec.encode (cur p) := by
      rw [MPCProtocol.seq_finalState, hinit_st]
      dsimp only [loopP]
      rw [MPCProtocol.iter_finalState]
      exact (htrace_eq K_bs le_rfl).trans (funext hraw)
    have hrun : P.run input = (bestLeftSet eV hn_V cur, bestRightSet eV hn_V cur) := by
      rw [hP_eq, MPCProtocol.castRounds_run, MPCProtocol.seq_run, hfin,
        MPCProtocol.run_eq, MPCProtocol.finalState_eq, MPCProtocol.execAt_zero]
      dsimp only [extractP]
      have hdec : (fun p ↦ phaseStateCodec.decode (phaseStateCodec.encode (cur p))) = cur :=
        funext fun p ↦ phaseStateCodec.left_inv (cur p)
      rw [hdec]
    rw [hrun]
    have hj_hi : jStar < hi := hup jStar gStar hjL hgood
    have hlo_eq_hi : lo = hi := by
      have hdiff0 : hi - lo = 0 := by
        by_contra hne
        have hpos : 1 ≤ hi - lo := Nat.pos_of_ne_zero hne
        have hge : 2 ^ K_bs ≤ 2 ^ K_bs * (hi - lo) := Nat.le_mul_of_pos_right _ hpos
        omega
      have := hbi.lo_le_hi; omega
    have hlo_pos : 0 < lo := by omega
    obtain ⟨_, hLne, hRne, hden⟩ := hbi.sound hlo_pos
    refine ⟨hLne, hRne, ?_⟩
    have hmono : DOf jStar / (2 * (1 + ε) ^ 2) ≤ DOf (lo - 1) / (2 * (1 + ε) ^ 2) :=
      div_le_div_of_nonneg_right (hD_mono jStar (lo - 1) (by omega)) (by positivity)
    exact hmono.trans hden

end FullBinarySearch

end Papers.arxiv_2509_21729

end
