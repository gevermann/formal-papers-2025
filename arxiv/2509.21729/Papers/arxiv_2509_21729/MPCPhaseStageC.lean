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

public import Papers.arxiv_2509_21729.MPCPhaseStageAB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPC Phase Stage C: Sampled Initial-Ball Construction

Implements Stage C (`mpcPhaseStageC`) of one Algorithm 2 MPC phase: given `StageABOut` and
baked-in sampling coins `coins : PhaseCoins n_V K_z t`, runs a single `mpcKeySortAggDeliver`
pass with `initBallMonoid K_z t d_cap` to assemble each vertex's initial `BallEntry` across all
`K_z` guesses in parallel, proving unconditional `ValidOn` and exact faithfulness on any guess
satisfying `PhaseGoodMaxDeg` (`mpcPhaseStageC_spec`).
-/

public section

namespace Papers.arxiv_2509_21729

section StageCHelpers

/-- Coin outcome for one parallel phase across `K_z` guesses and `t` peeling steps: pairs of
left-sampling (`G₁`) and right-sampling (`G₂`) coin indicators on `Fin n_V × Fin n_V`. -/
abbrev PhaseCoins (n_V K_z t : ℕ) : Type :=
  Fin K_z → Fin t → (Fin n_V × Fin n_V → Bool) × (Fin n_V × Fin n_V → Bool)

/-- Subgraph of `G` retained by a coin indicator `c : Fin n_V × Fin n_V → Bool`. -/
def sampledByCoins {V : Type*} {n_V : ℕ} (eV : V ≃ Fin n_V) (G : Digraph V)
    (c : Fin n_V × Fin n_V → Bool) : Digraph V where
  Adj u v := G.Adj u v ∧ c (eV u, eV v) = true

/-- Unfolding characterization of adjacency in `sampledByCoins`. -/
theorem sampledByCoins_adj_iff {V : Type*} {n_V : ℕ} (eV : V ≃ Fin n_V) (G : Digraph V)
    (c : Fin n_V × Fin n_V → Bool) (u v : V) :
    (sampledByCoins eV G c).Adj u v ↔ G.Adj u v ∧ c (eV u, eV v) = true := by rfl

/-- Pack `t` step-sampling bits `f : Fin t → Bool` into a single natural-number bitmask. -/
def packStepMask (t : ℕ) (f : Fin t → Bool) : ℕ :=
  (List.finRange t).foldl (fun acc r ↦ if f r then acc ||| (1 <<< r.val) else acc) 0

private theorem testBit_one_shl (j k : ℕ) : (1 <<< j).testBit k = decide (j = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hjk : j ≤ k
  · simp only [decide_eq_true hjk, Bool.true_and]
    by_cases heq : j = k
    · subst heq; simp
    · have hne : k - j ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      rw [hm, decide_eq_false heq]
      simp [Nat.testBit_succ]
  · simp only [decide_eq_false hjk, Bool.false_and]
    have hne : j ≠ k := by omega
    simp [hne]

/-- Exact bit recovery from `packStepMask`. -/
theorem testBit_packStepMask (t : ℕ) (f : Fin t → Bool) (r : Fin t) :
    (packStepMask t f).testBit r.val = f r := by
  dsimp only [packStepMask]
  have hstep : ∀ (l : List (Fin t)) (acc : ℕ),
      (l.foldl (fun acc j ↦ if f j then acc ||| (1 <<< j.val) else acc) acc).testBit r.val =
        (acc.testBit r.val || l.any fun j ↦ decide (j.val = r.val) && f j) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      rw [List.foldl_cons, ih, List.any_cons]
      cases hfj : f j with
      | false => simp
      | true =>
        simp only [ite_true, Nat.testBit_or, testBit_one_shl, Bool.and_true, Bool.or_assoc]
  rw [hstep, Nat.zero_testBit, Bool.false_or]
  cases hfr : f r with
  | true =>
    rw [List.any_eq_true]
    exact ⟨r, List.mem_finRange r, by simp [hfr]⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro ht
    rw [List.any_eq_true] at ht
    obtain ⟨j, _, hj⟩ := ht
    rw [Bool.and_eq_true, decide_eq_true_eq] at hj
    have hjr : j = r := Fin.ext hj.1
    rw [hjr, hfr] at hj
    exact Bool.false_ne_true hj.2

/-- `packStepMask t f` is nonzero iff `f r = true` for some `r : Fin t`. -/
theorem packStepMask_ne_zero_iff (t : ℕ) (f : Fin t → Bool) :
    packStepMask t f ≠ 0 ↔ ∃ r : Fin t, f r = true := by
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    have hall : ∀ r : Fin t, f r = false := fun r ↦ Bool.eq_false_iff.mpr (hnone r)
    have hzero : ∀ (l : List (Fin t)),
        l.foldl (fun acc j ↦ if f j then acc ||| (1 <<< j.val) else acc) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons j js ih => rw [List.foldl_cons, hall j]; simpa using ih
    exact hne (hzero (List.finRange t))
  · rintro ⟨r, hr⟩ hzero
    have hbit := testBit_packStepMask t f r
    rw [hzero, Nat.zero_testBit, hr] at hbit
    exact Bool.false_ne_true hbit

/-- Per-phase non-frozen union degree bound: every non-frozen active vertex has at most `d_cap`
distinct non-frozen opposite-side neighbors sampled across all `t` peeling steps. -/
@[expose] def PhaseGoodMaxDeg {V : Type*} [DecidableEq V] {n_V t : ℕ} (eV : V ≃ Fin n_V)
    (S T F₁ F₂ : Finset V) (G₁ G₂ : Fin t → Digraph V) (d_cap : ℕ) : Prop :=
  (∀ u : Fin n_V, eV.symm u ∈ S \ F₁ →
    (@Finset.filter (Fin n_V)
      (fun v ↦ eV.symm v ∈ T \ F₂ ∧ ∃ r : Fin t, (G₁ r).Adj (eV.symm u) (eV.symm v))
      (Classical.decPred _) Finset.univ).card ≤ d_cap) ∧
  (∀ v : Fin n_V, eV.symm v ∈ T \ F₂ →
    (@Finset.filter (Fin n_V)
      (fun u ↦ eV.symm u ∈ S \ F₁ ∧ ∃ r : Fin t, (G₂ r).Adj (eV.symm u) (eV.symm v))
      (Classical.decPred _) Finset.univ).card ≤ d_cap)

/-- Monoid contribution of a single annotated edge record `cIdx :: side :: u :: v :: encWordLists
[actL, actR, frzL, frzR]` to `initBallMonoid K_z t d_cap`. -/
def mkInitBallVal {n_V K_z t : ℕ} (b d_cap : ℕ) (hd_cap : 1 ≤ d_cap)
    (coins : ℕ → PhaseCoins n_V K_z t) (pay : List ℕ) : InitBallData K_z t d_cap :=
  match pay with
  | cIdx :: side :: u :: v :: rest =>
    if hu : u < n_V then
      if hv : v < n_V then
        let xs := decWordLists rest
        let aL := xs.getD 0 []
        let aR := xs.getD 1 []
        let fL := xs.getD 2 []
        let fR := xs.getD 3 []
        if side = 0 then
          fun g ↦
            if testPackedBit b aL g.val && !testPackedBit b fL g.val &&
                testPackedBit b aR g.val then
              if testPackedBit b fR g.val then
                (fun r ↦ if (coins cIdx g r).1 (⟨u, hu⟩, ⟨v, hv⟩) then 1 else 0,
                  ⟨[], Nat.zero_le _⟩)
              else
                let msk := packStepMask t fun r ↦ (coins cIdx g r).1 (⟨u, hu⟩, ⟨v, hv⟩)
                if msk ≠ 0 then (fun _ ↦ 0, ⟨[(n_V + v, msk)], hd_cap⟩)
                else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩)
            else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩)
        else
          fun g ↦
            if testPackedBit b aR g.val && !testPackedBit b fR g.val &&
                testPackedBit b aL g.val then
              if testPackedBit b fL g.val then
                (fun r ↦ if (coins cIdx g r).2 (⟨u, hu⟩, ⟨v, hv⟩) then 1 else 0,
                  ⟨[], Nat.zero_le _⟩)
              else
                let msk := packStepMask t fun r ↦ (coins cIdx g r).2 (⟨u, hu⟩, ⟨v, hv⟩)
                if msk ≠ 0 then (fun _ ↦ 0, ⟨[(u, msk)], hd_cap⟩)
                else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩)
            else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩)
      else (initBallMonoid K_z t d_cap).one
    else (initBallMonoid K_z t d_cap).one
  | _ => (initBallMonoid K_z t d_cap).one

/-- Stage C of one Algorithm 2 MPC phase (`D_key * (2 H + 1) + 2 H + 1` rounds): constructs exact
per-vertex initial `BallEntry` items across all `K_z` guesses and packs `graphExpStateCodec`. -/
def mpcPhaseStageC {N S : ℕ} (hN_pos : 0 < N)
    (H B D_key n_V E_cap K_z b t d_cap : ℕ) (hd_cap : 1 ≤ d_cap)
    (coins : ℕ → PhaseCoins n_V K_z t) :
    MPCProtocol N S (D_key * (H + H + 1) + (H + H + 1)) (Fin N → List ℕ) :=
  let prepC : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let o := stageABCodec.decode raw
      let st := phaseStateCodec.decode o.phaseRaw
      let cIdx := st.bsCarry.getD 0 0
      let es := st.edges.take E_cap
      let carryC := encWordLists [o.phaseRaw, o.frzBits, o.frzEarlyBits, o.f1Cards, o.f2Cards]
      let sent : List (ℕ × List ℕ) := if p.val < 2 * n_V then [(2 * p.val + 1, [])] else []
      let edgeRecs : List (ℕ × List ℕ) :=
        (List.finRange es.length).flatMap fun i ↦
          let e := es[i.val]'(i.isLt)
          let rest := encWordLists
            [o.edgeActL.getD i.val [], o.edgeActR.getD i.val [],
              o.edgeFrzL.getD i.val [], o.edgeFrzR.getD i.val []]
          [(2 * e.1, cIdx :: 0 :: e.1 :: e.2 :: rest),
           (2 * (n_V + e.2), cIdx :: 1 :: e.1 :: e.2 :: rest)]
      carryRecsCodec.encode (carryC, sent ++ edgeRecs)
  let dst : ℕ → Fin N := fun k ↦ if h : k < N then ⟨k, h⟩ else ⟨0, hN_pos⟩
  let aggP := mpcKeySortAggDeliver (N := N) (S := S) (initBallMonoid K_z t d_cap)
    H B (2 * E_cap + 1) D_key (mkInitBallVal b d_cap hd_cap coins) dst
  let finC : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let data := (initBallMonoid K_z t d_cap).codec.decode p1.2
      let initBalls : List (List BallEntry) :=
        if p.val < 2 * n_V then
          (List.finRange K_z).map fun g ↦
            [⟨p.val, (List.finRange t).map (data g).1, (data g).2.1⟩]
        else []
      graphExpStateCodec.encode (p1.1, initBalls)
  ((prepC.seq aggP).seq finC).castRounds (by omega)

end StageCHelpers

section StageCSpec

/-- Full specification of `mpcPhaseStageC`: unconditional `ValidOn`, exact carry preservation, and
on any guess `g₀` satisfying `PhaseGoodMaxDeg`, the delivered initial balls satisfy every
hypothesis of `mpcGraphExp_spec` and `localPeelSim_eq_global`! -/
theorem mpcPhaseStageC_spec {V : Type*} [DecidableEq V]
    {N S H B D_key n_V E_cap K_z b t d_cap M_cap W_ext : ℕ}
    (hN_pos : 0 < N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hKz : 1 ≤ K_z) (hd_cap : 1 ≤ d_cap) (hM : 1 ≤ M_cap)
    (hkey_bound : 4 * n_V ≤ B ^ D_key)
    (eV : V ≃ Fin n_V) (G : Digraph V) (st : Fin N → PhaseMachineState)
    (out : Fin N → StageABOut)
    (coins : ℕ → PhaseCoins n_V K_z t) (curIdx : ℕ)
    (hidx : ∀ p, (st p).bsCarry.getD 0 0 = curIdx)
    (hrep : EdgePartitionRep eV G fun p ↦ (st p).edges)
    (hbs : ∀ p, (st p).bsCarry.length ≤ W_ext)
    (he_len : ∀ p, (st p).edges.length ≤ E_cap)
    (ha_len : ∀ p, (st p).activeBits.length ≤ K_z / b + 1)
    (hp_len : ∀ p, (st p).potActiveBits.length ≤ K_z / b + 1)
    (hf_len : ∀ p, (st p).potFoundBits.length ≤ K_z / b + 1)
    (hout_raw : ∀ p, (out p).phaseRaw = phaseStateCodec.encode (st p))
    (hout_len : ∀ p, (out p).frzBits.length = K_z / b + 1 ∧
      (out p).frzEarlyBits.length = K_z / b + 1 ∧
      (out p).f1Cards.length = K_z ∧ (out p).f2Cards.length = K_z)
    (hout_aL : ∀ p, (out p).edgeActL = ((st p).edges.map fun e ↦
      if h : e.1 < N then (st ⟨e.1, h⟩).activeBits else []))
    (hout_aR : ∀ p, (out p).edgeActR = ((st p).edges.map fun e ↦
      if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).activeBits else []))
    (hout_fL : ∀ p, (out p).edgeFrzL = ((st p).edges.map fun e ↦
      if h : e.1 < N then (out ⟨e.1, h⟩).frzBits else []))
    (hout_fR : ∀ p, (out p).edgeFrzR = ((st p).edges.map fun e ↦
      if h : n_V + e.2 < N then (out ⟨n_V + e.2, h⟩).frzBits else []))
    (hS1 :
      let W_mask := K_z / b + 1
      let W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
      let W_carryC := W_phase + 2 * W_mask + 2 * K_z + 5
      let W_ab := W_phase + 4 * (E_cap * (W_mask + 1)) + 2 * W_mask + 2 * K_z + 9
      let W_init := K_z * (t + 2 * d_cap + 3)
      let R_max := 2 * E_cap + 1
      let W_payC := 4 * W_mask + 8
      W_ab + W_carryC + 2 + R_max * (W_payC + 2) +
        (3 + H * B) * max (B + 1) (2 * W_init + 5) +
        K_z * (M_cap * (t + 2 * d_cap + 3) + 1) ≤ S)
    (hS2 :
      let W_init := K_z * (t + 2 * d_cap + 3)
      B * (2 * max B (2 * W_init + 4) + 2) ≤ S)
    (hS3 :
      let W_mask := K_z / b + 1
      let W_init := K_z * (t + 2 * d_cap + 3)
      W_init + 2 + (2 * E_cap + 1) * (4 * W_mask + 11) ≤ S)
    (hS4 :
      let W_mask := K_z / b + 1
      let W_init := K_z * (t + 2 * d_cap + 3)
      max (W_init + 2) (W_init * (4 * W_mask + 9) + 2) ≤ S) :
    let W_mask := K_z / b + 1
    let W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
    let W_carryC := W_phase + 2 * W_mask + 2 * K_z + 5
    let input := fun p ↦ stageABCodec.encode (out p)
    let carryC := fun p ↦ encWordLists
      [(out p).phaseRaw, (out p).frzBits, (out p).frzEarlyBits, (out p).f1Cards, (out p).f2Cards]
    let P := mpcPhaseStageC (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap hd_cap coins
    P.ValidOn input ∧
    (∀ p, (carryC p).length ≤ W_carryC) ∧
    ∃ initBalls : Fin N → List (List BallEntry),
      (∀ p, P.finalState input p = graphExpStateCodec.encode (carryC p, initBalls p)) ∧
      (∀ p, (initBalls p).length ≤ K_z) ∧
      (∀ p, ∀ bl ∈ initBalls p, bl.length ≤ M_cap ∧
        ∀ e ∈ bl, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) ∧
      ∀ (g₀ : Fin K_z),
        let S₀ := leftSetOf eV hn_V b (fun p ↦ (st p).activeBits) g₀.val
        let T₀ := rightSetOf eV hn_V b (fun p ↦ (st p).activeBits) g₀.val
        let F₁ := leftSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val
        let F₂ := rightSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val
        let G₁ : ℕ → Digraph V := fun r ↦
          if hr : r < t then sampledByCoins eV G (coins curIdx g₀ ⟨r, hr⟩).1 else G
        let G₂ : ℕ → Digraph V := fun r ↦
          if hr : r < t then sampledByCoins eV G (coins curIdx g₀ ⟨r, hr⟩).2 else G
        F₁ ⊆ S₀ → F₂ ⊆ T₀ →
        PhaseGoodMaxDeg eV S₀ T₀ F₁ F₂
          (fun r ↦ sampledByCoins eV G (coins curIdx g₀ r).1)
          (fun r ↦ sampledByCoins eV G (coins curIdx g₀ r).2) d_cap →
        ∃ trueEntry : Fin (2 * n_V) → BallEntry,
          (∀ x, (trueEntry x).vid = x.val ∧ (trueEntry x).frozenCounts.length ≤ t ∧
            (trueEntry x).adj.length ≤ d_cap ∧ ∀ y ∈ (trueEntry x).adj, y.1 < 2 * n_V) ∧
          (∀ x, ((trueEntry x).adj.map Prod.fst).Nodup) ∧
          (∀ x : Fin (2 * n_V),
            (initBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩).getD g₀.val [] = [trueEntry x]) ∧
          (∀ u : Fin n_V,
            let uV := eV.symm u
            let y : Fin (2 * n_V) := ⟨u.val, by omega⟩
            uV ∈ S₀ \ F₁ →
              (∀ r < t, (trueEntry y).frozenCounts.getD r 0 = degLeft (G₁ r) F₂ uV) ∧
              (∀ w msk, (w, msk) ∈ (trueEntry y).adj →
                ∃ v : Fin n_V, w = n_V + v.val ∧ eV.symm v ∈ T₀ \ F₂ ∧
                  ∀ r < t, msk.testBit r = true ↔ (G₁ r).Adj uV (eV.symm v)) ∧
              (∀ v : Fin n_V, eV.symm v ∈ T₀ \ F₂ → (∃ r < t, (G₁ r).Adj uV (eV.symm v)) →
                ∃ msk, (n_V + v.val, msk) ∈ (trueEntry y).adj)) ∧
          (∀ v : Fin n_V,
            let vV := eV.symm v
            let y : Fin (2 * n_V) := ⟨n_V + v.val, by omega⟩
            vV ∈ T₀ \ F₂ →
              (∀ r < t, (trueEntry y).frozenCounts.getD r 0 = degRight (G₂ r) F₁ vV) ∧
              (∀ w msk, (w, msk) ∈ (trueEntry y).adj →
                ∃ u : Fin n_V, w = u.val ∧ eV.symm u ∈ S₀ \ F₁ ∧
                  ∀ r < t, msk.testBit r = true ↔ (G₂ r).Adj (eV.symm u) vV) ∧
              (∀ u : Fin n_V, eV.symm u ∈ S₀ \ F₁ → (∃ r < t, (G₂ r).Adj (eV.symm u) vV) →
                ∃ msk, (u.val, msk) ∈ (trueEntry y).adj)) := by
  classical
  intro W_mask W_phase W_carryC input carryC P
  set W_ab := W_phase + 4 * (E_cap * (W_mask + 1)) + 2 * W_mask + 2 * K_z + 9
  set W_init := K_z * (t + 2 * d_cap + 3)
  set R_max := 2 * E_cap + 1
  set W_payC := 4 * W_mask + 8
  change W_ab + W_carryC + 2 + R_max * (W_payC + 2) +
    (3 + H * B) * max (B + 1) (2 * W_init + 5) +
    K_z * (M_cap * (t + 2 * d_cap + 3) + 1) ≤ S at hS1
  change B * (2 * max B (2 * W_init + 4) + 2) ≤ S at hS2
  change W_init + 2 + R_max * (W_payC + 3) ≤ S at hS3
  change max (W_init + 2) (W_init * (W_payC + 1) + 2) ≤ S at hS4
  have hW_init_pos : 1 ≤ W_init := Nat.mul_pos hKz (by omega)
  have hraw_le : ∀ p, (out p).phaseRaw.length ≤ W_phase := fun p ↦ by
    rw [hout_raw p]
    exact phaseStateCodec_length_le W_ext E_cap W_mask (st p) (hbs p) (he_len p) (ha_len p)
      (hp_len p) (hf_len p)
  have hcarryC_le : ∀ p, (carryC p).length ≤ W_carryC := fun p ↦ by
    dsimp only [carryC]
    rw [encWordLists_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hraw_le p; have := hout_len p; omega
  have hin_le : ∀ p, (input p).length ≤ W_ab := fun p ↦ by
    dsimp only [input]
    have haL_ok : (out p).edgeActL.length ≤ E_cap ∧ ∀ w ∈ (out p).edgeActL, w.length ≤ W_mask := by
      rw [hout_aL p]; refine ⟨by simp [he_len p], fun w hw ↦ ?_⟩
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : e.1 < N
      · rw [dite_eq_left h]; exact ha_len _
      · rw [dite_eq_right h]; simp
    have haR_ok : (out p).edgeActR.length ≤ E_cap ∧ ∀ w ∈ (out p).edgeActR, w.length ≤ W_mask := by
      rw [hout_aR p]; refine ⟨by simp [he_len p], fun w hw ↦ ?_⟩
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : n_V + e.2 < N
      · rw [dite_eq_left h]; exact ha_len _
      · rw [dite_eq_right h]; simp
    have hfL_ok : (out p).edgeFrzL.length ≤ E_cap ∧ ∀ w ∈ (out p).edgeFrzL, w.length ≤ W_mask := by
      rw [hout_fL p]; refine ⟨by simp [he_len p], fun w hw ↦ ?_⟩
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : e.1 < N
      · rw [dite_eq_left h]; exact (hout_len _).1.le
      · rw [dite_eq_right h]; simp
    have hfR_ok : (out p).edgeFrzR.length ≤ E_cap ∧ ∀ w ∈ (out p).edgeFrzR, w.length ≤ W_mask := by
      rw [hout_fR p]; refine ⟨by simp [he_len p], fun w hw ↦ ?_⟩
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
      by_cases h : n_V + e.2 < N
      · rw [dite_eq_left h]; exact (hout_len _).1.le
      · rw [dite_eq_right h]; simp
    exact stageABCodec_length_le W_phase E_cap W_mask K_z (out p) (hraw_le p) haL_ok haR_ok
      (hout_len p).1.le (hout_len p).2.1.le (hout_len p).2.2.1.le (hout_len p).2.2.2.le
      hfL_ok hfR_ok
  -- Define exact records emitted by `prepC`
  set edgeRest : ℕ × ℕ → List ℕ := fun e ↦
    encWordLists
      [if h : e.1 < N then (st ⟨e.1, h⟩).activeBits else [],
       if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).activeBits else [],
       if h : e.1 < N then (out ⟨e.1, h⟩).frzBits else [],
       if h : n_V + e.2 < N then (out ⟨n_V + e.2, h⟩).frzBits else []]
  set recsC : Fin N → List (ℕ × List ℕ) := fun p ↦
    (if p.val < 2 * n_V then [(2 * p.val + 1, [])] else []) ++
    ((st p).edges.flatMap fun e ↦
      [(2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e),
       (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e)])
  let prepC : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let o := stageABCodec.decode raw
      let s := phaseStateCodec.decode o.phaseRaw
      let cIdx := s.bsCarry.getD 0 0
      let es := s.edges.take E_cap
      let cc := encWordLists [o.phaseRaw, o.frzBits, o.frzEarlyBits, o.f1Cards, o.f2Cards]
      let sent : List (ℕ × List ℕ) := if p.val < 2 * n_V then [(2 * p.val + 1, [])] else []
      let edgeRecs : List (ℕ × List ℕ) :=
        (List.finRange es.length).flatMap fun i ↦
          let e := es[i.val]'(i.isLt)
          let rest := encWordLists
            [o.edgeActL.getD i.val [], o.edgeActR.getD i.val [],
              o.edgeFrzL.getD i.val [], o.edgeFrzR.getD i.val []]
          [(2 * e.1, cIdx :: 0 :: e.1 :: e.2 :: rest),
           (2 * (n_V + e.2), cIdx :: 1 :: e.1 :: e.2 :: rest)]
      carryRecsCodec.encode (cc, sent ++ edgeRecs)
  have hprepC_st :
      prepC.finalState input = fun p ↦ carryRecsCodec.encode (carryC p, recsC p) := by
    funext p
    rw [MPCProtocol.localStep_finalState]
    dsimp only [prepC, input, carryC, recsC]
    rw [stageABCodec.left_inv, hout_raw p, phaseStateCodec.left_inv, hidx p,
      List.take_of_length_le (he_len p)]
    congr 2
    rw [← flatMap_finRange_getElem
      (fun e ↦ [(2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e),
        (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e)]) (st p).edges]
    congr 1
    apply List.flatMap_congr
    intro i _
    have hget : ∀ (f : ℕ × ℕ → List ℕ),
        ((st p).edges.map f).getD i.val [] = f ((st p).edges[i.val]'i.isLt) := fun f ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]; simp
    rw [hout_aL p, hout_aR p, hout_fL p, hout_fR p, hget, hget, hget, hget]
  have hrecsC_len : ∀ p, (recsC p).length ≤ R_max := fun p ↦ by
    dsimp only [recsC]; rw [List.length_append]
    have hfm : ∀ l : List (ℕ × ℕ),
        (l.flatMap fun e ↦ [(2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e),
          (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e)]).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih]; omega
    rw [hfm]; have := he_len p; split_ifs <;> simp <;> omega
  have hrest_le : ∀ e, (edgeRest e).length ≤ 4 * W_mask + 4 := fun e ↦ by
    dsimp only [edgeRest]
    rw [encWordLists_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h1 : (if h : e.1 < N then (st ⟨e.1, h⟩).activeBits else []).length ≤ W_mask := by
      by_cases h : e.1 < N
      · rw [dite_eq_left h]; exact ha_len _
      · rw [dite_eq_right h]; simp
    have h2 : (if h : n_V + e.2 < N then (st ⟨n_V + e.2, h⟩).activeBits else []).length ≤
        W_mask := by
      by_cases h : n_V + e.2 < N
      · rw [dite_eq_left h]; exact ha_len _
      · rw [dite_eq_right h]; simp
    have h3 : (if h : e.1 < N then (out ⟨e.1, h⟩).frzBits else []).length ≤ W_mask := by
      by_cases h : e.1 < N
      · rw [dite_eq_left h]; exact (hout_len _).1.le
      · rw [dite_eq_right h]; simp
    have h4 : (if h : n_V + e.2 < N then (out ⟨n_V + e.2, h⟩).frzBits else []).length ≤
        W_mask := by
      by_cases h : n_V + e.2 < N
      · rw [dite_eq_left h]; exact (hout_len _).1.le
      · rw [dite_eq_right h]; simp
    omega
  have hrecsC_pay : ∀ p, ∀ r ∈ recsC p, r.2.length ≤ W_payC := fun p r hr ↦ by
    dsimp only [recsC] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · split_ifs at h1
      · rw [List.mem_singleton.mp h1]; simp
      · simp at h1
    · rw [List.mem_flatMap] at h2
      obtain ⟨e, _, he⟩ := h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (simp only [List.length_cons]; have := hrest_le e; omega)
  have hrecsC_keys : ∀ p, ∀ r ∈ recsC p, r.1 < B ^ D_key := fun p r hr ↦ by
    dsimp only [recsC] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · split_ifs at h1 with hpn
      · rw [List.mem_singleton.mp h1]; omega
      · simp at h1
    · rw [List.mem_flatMap] at h2
      obtain ⟨e, he_m, hr_m⟩ := h2
      have hlt := hrep.edges_lt p e he_m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_m
      rcases hr_m with rfl | rfl <;> omega
  have hprepC_valid : prepC.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin_le p).trans (by omega))
    intro p
    have hst := congrFun hprepC_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := carryRecsCodec_length_le (carryC p) (recsC p) W_carryC R_max W_payC
      (hcarryC_le p) (hrecsC_len p) (hrecsC_pay p)
    omega
  -- Unique sentinels for `mpcKeySortAggDeliver`
  let dst : ℕ → Fin N := fun k ↦ if h : k < N then ⟨k, h⟩ else ⟨0, hN_pos⟩
  have huniq_C :
      ((((List.finRange N).flatMap recsC).filter fun r ↦ decide (r.1 % 2 = 1)).map
        fun r ↦ dst (r.1 / 2)).Nodup := by
    have hfilt_p : ∀ p : Fin N,
        (recsC p).filter (fun r ↦ decide (r.1 % 2 = 1)) =
          if p.val < 2 * n_V then [(2 * p.val + 1, [])] else [] := by
      intro p; dsimp only [recsC]; rw [List.filter_append]
      have hnil : (((st p).edges.flatMap fun e ↦
          [(2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e),
           (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e)]).filter
            fun r ↦ decide (r.1 % 2 = 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr; rw [List.mem_flatMap] at hr
        obtain ⟨e, _, he⟩ := hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp
      rw [hnil, List.append_nil]; split_ifs <;> simp
    rw [List.filter_flatMap, List.map_flatMap]
    have hgen : ∀ l : List (Fin N),
        l.flatMap (fun p ↦ ((recsC p).filter fun r ↦ decide (r.1 % 2 = 1)).map
          fun r ↦ dst (r.1 / 2)) =
        l.filter fun p ↦ decide (p.val < 2 * n_V) := by
      intro l; induction l with
      | nil => simp
      | cons p ps ih =>
        rw [List.flatMap_cons, List.filter_cons, hfilt_p p, ih]
        by_cases hp : p.val < 2 * n_V
        · rw [ite_eq_left hp, decide_eq_true hp]
          simp only [List.map_singleton, List.singleton_append, ite_true]
          have hdst : dst ((2 * p.val + 1) / 2) = p := by
            have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
            dsimp only [dst]; rw [hdiv, dite_eq_left p.isLt]
          rw [hdst]
        · rw [ite_eq_right hp, decide_eq_false hp]; simp
    rw [hgen (List.finRange N)]
    exact (List.nodup_finRange N).filter _
  -- Stage C2: `aggP`
  let aggP := mpcKeySortAggDeliver (N := N) (S := S) (initBallMonoid K_z t d_cap)
    H B R_max D_key (mkInitBallVal b d_cap hd_cap coins) dst
  have hagg_S1 : W_carryC + 2 + R_max * (W_payC + 2) +
      (3 + H * B) * max (B + 1) (2 * W_init + 5) ≤ S := by omega
  obtain ⟨hagg_valid, flatSortedC, hpermC, hagg_spec⟩ :=
    mpcKeySortAggDeliver_spec (N := N) (S := S) (initBallMonoid K_z t d_cap)
      hW_init_pos hH hB hN (Nat.succ_le_succ (Nat.zero_le _))
      (mkInitBallVal b d_cap hd_cap coins) dst carryC recsC hcarryC_le hrecsC_len
      hrecsC_pay hrecsC_keys huniq_C hagg_S1 hS2 hS3 hS4
  set initData : Fin N → InitBallData K_z t d_cap := fun q ↦
    if q.val < 2 * n_V then
      ((flatSortedC.filter fun r ↦ r.1 == 2 * q.val).map
        fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).foldl
        (initBallMonoid K_z t d_cap).op (initBallMonoid K_z t d_cap).one
    else (initBallMonoid K_z t d_cap).one
  have hagg_fin : ∀ q, aggP.finalState (fun p ↦ carryRecsCodec.encode (carryC p, recsC p)) q =
      encPair (carryC q) ((initBallMonoid K_z t d_cap).codec.encode (initData q)) := by
    intro q; dsimp only [initData]
    by_cases hq : q.val < 2 * n_V
    · rw [ite_eq_left hq]
      have hsent : (2 * q.val + 1, []) ∈ (List.finRange N).flatMap recsC := by
        rw [List.mem_flatMap]; refine ⟨q, List.mem_finRange q, ?_⟩
        dsimp only [recsC]; rw [ite_eq_left hq]; simp
      have hdst : dst q.val = q := by dsimp only [dst]; rw [dite_eq_left q.isLt]
      exact (hagg_spec q).1 q.val [] hsent hdst
    · rw [ite_eq_right hq]
      apply (hagg_spec q).2
      intro k pay hmem hdst
      rw [List.mem_flatMap] at hmem; obtain ⟨p, _, hp⟩ := hmem
      dsimp only [recsC] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · split_ifs at h1 with hpn
        · rw [List.mem_singleton, Prod.mk.injEq] at h1
          have hkp : k = p.val := by omega
          subst hkp
          have hdp : dst p.val = p := by dsimp only [dst]; rw [dite_eq_left p.isLt]
          rw [hdp] at hdst; subst hdst; exact hq hpn
        · simp at h1
      · rw [List.mem_flatMap] at h2; obtain ⟨e, _, he⟩ := h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h3 | h3 <;> (have := congrArg Prod.fst h3; omega)
  set aggOut : Fin N → List ℕ := fun q ↦
    encPair (carryC q) ((initBallMonoid K_z t d_cap).codec.encode (initData q))
  have hagg_eq : aggP.finalState (fun p ↦ carryRecsCodec.encode (carryC p, recsC p)) = aggOut :=
    funext hagg_fin
  -- Stage C3: `finC`
  set initBalls : Fin N → List (List BallEntry) := fun p ↦
    if p.val < 2 * n_V then
      (List.finRange K_z).map fun g ↦
        [⟨p.val, (List.finRange t).map (initData p g).1, (initData p g).2.1⟩]
    else []
  let finC : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let p1 := decPair raw
      let data := (initBallMonoid K_z t d_cap).codec.decode p1.2
      let bs : List (List BallEntry) :=
        if p.val < 2 * n_V then
          (List.finRange K_z).map fun g ↦
            [⟨p.val, (List.finRange t).map (data g).1, (data g).2.1⟩]
        else []
      graphExpStateCodec.encode (p1.1, bs)
  have hfinC_st : ∀ p, finC.finalState aggOut p =
      graphExpStateCodec.encode (carryC p, initBalls p) := by
    intro p; rw [MPCProtocol.localStep_finalState]
    dsimp only [finC, aggOut, initBalls]
    rw [decPair_encPair, (initBallMonoid K_z t d_cap).codec.left_inv]
  have hballs_len : ∀ p, (initBalls p).length ≤ K_z := fun p ↦ by
    dsimp only [initBalls]; split_ifs <;> simp
  have hballs_ok : ∀ p, ∀ bl ∈ initBalls p, bl.length ≤ M_cap ∧
      ∀ e ∈ bl, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap := fun p bl hbl ↦ by
    dsimp only [initBalls] at hbl
    split_ifs at hbl
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hbl
      refine ⟨by simpa using hM, fun e he ↦ ?_⟩
      rw [List.mem_singleton.mp he]
      exact ⟨by simp, (initData p g).2.2⟩
    · simp at hbl
  have hfinC_valid : finC.ValidOn aggOut := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ by
      rw [← hagg_eq]; exact hagg_valid.finalState_le p)
    intro p
    have hst := hfinC_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := graphExpStateCodec_length_le W_carryC K_z M_cap t d_cap (carryC p) (initBalls p)
      (hcarryC_le p) (hballs_len p) (hballs_ok p)
    omega
  -- Assemble validity & state!
  have hP_eq : P = ((prepC.seq aggP).seq finC).castRounds (by omega) := rfl
  refine ⟨?_, hcarryC_le, initBalls, ?_, hballs_len, hballs_ok, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn hprepC_valid
      rw [hprepC_st]; exact hagg_valid
    · rw [MPCProtocol.seq_finalState, hprepC_st, hagg_eq]; exact hfinC_valid
  · intro p
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, hprepC_st, hagg_eq]
    exact hfinC_st p
  -- Exact faithfulness of `initBalls` for any guess `g₀` satisfying `PhaseGoodMaxDeg`!
  · intro g₀ S₀ T₀ F₁ F₂ G₁ G₂ hF₁ hF₂ hgood
    let trueEntry : Fin (2 * n_V) → BallEntry := fun x ↦
      let px : Fin N := ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩
      ⟨x.val, (List.finRange t).map (initData px g₀).1, (initData px g₀).2.1⟩
    -- Helper characterizing filtered records of `recsC` at key `2 * u.val` and `2 * (n_V + v.val)`
    have hfilt_L : ∀ u : Fin n_V,
        (((List.finRange N).flatMap recsC).filter fun r ↦ r.1 == 2 * u.val) =
          (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.1 == u.val).map
            fun e ↦ (2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) := by
      intro u
      rw [List.filter_flatMap, List.filter_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro p _
      dsimp only [recsC]; rw [List.filter_append]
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
          (l.flatMap fun e ↦ [(2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e),
            (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e)]).filter
              (fun r ↦ r.1 == 2 * u.val) =
          (l.filter fun e ↦ e.1 == u.val).map
            fun e ↦ (2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) := by
        intro l; induction l with
        | nil => simp
        | cons e es ih =>
          rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
          have h2 : (2 * (n_V + e.2) == 2 * u.val) = false := beq_eq_false_iff_ne.mpr (by omega)
          by_cases h1 : e.1 = u.val
          · simp [h1, h2]
          · have h1b : (2 * e.1 == 2 * u.val) = false := beq_eq_false_iff_ne.mpr (by omega)
            have h1e : (e.1 == u.val) = false := beq_eq_false_iff_ne.mpr h1
            simp [h1b, h2, h1e]
      exact hgen (st p).edges
    have hfilt_R : ∀ v : Fin n_V,
        (((List.finRange N).flatMap recsC).filter fun r ↦ r.1 == 2 * (n_V + v.val)) =
          (((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.2 == v.val).map
            fun e ↦ (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) := by
      intro v
      rw [List.filter_flatMap, List.filter_flatMap, List.map_flatMap]
      apply List.flatMap_congr
      intro p _
      dsimp only [recsC]; rw [List.filter_append]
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
          (l.flatMap fun e ↦ [(2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e),
            (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e)]).filter
            (fun r ↦ r.1 == 2 * (n_V + v.val)) =
          (l.filter fun e ↦ e.2 == v.val).map
            fun e ↦ (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) := by
        intro l; induction l with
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
    -- Helper evaluating `mkInitBallVal` on left/right edge records
    have hmk_L : ∀ (e : ℕ × ℕ) (he1 : e.1 < n_V) (he2 : e.2 < n_V),
        let uF : Fin n_V := ⟨e.1, he1⟩
        let vF : Fin n_V := ⟨e.2, he2⟩
        let aL := testPackedBit b (st ⟨e.1, by omega⟩).activeBits g₀.val
        let aR := testPackedBit b (st ⟨n_V + e.2, by omega⟩).activeBits g₀.val
        let fL := testPackedBit b (out ⟨e.1, by omega⟩).frzBits g₀.val
        let fR := testPackedBit b (out ⟨n_V + e.2, by omega⟩).frzBits g₀.val
        mkInitBallVal b d_cap hd_cap coins (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀ =
          if aL && !fL && aR then
            if fR then
              (fun r ↦ if (coins curIdx g₀ r).1 (uF, vF) then 1 else 0, ⟨[], Nat.zero_le _⟩)
            else
              let msk := packStepMask t fun r ↦ (coins curIdx g₀ r).1 (uF, vF)
              if msk ≠ 0 then (fun _ ↦ 0, ⟨[(n_V + e.2, msk)], hd_cap⟩)
              else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩)
          else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩) := by
      intro e he1 he2
      dsimp only [mkInitBallVal, edgeRest]
      rw [dite_eq_left he1, dite_eq_left he2, decWordLists_encWordLists]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ite_true, dite_eq_left (by omega : e.1 < N),
        dite_eq_left (by omega : n_V + e.2 < N)]
    have hmk_R : ∀ (e : ℕ × ℕ) (he1 : e.1 < n_V) (he2 : e.2 < n_V),
        let uF : Fin n_V := ⟨e.1, he1⟩
        let vF : Fin n_V := ⟨e.2, he2⟩
        let aL := testPackedBit b (st ⟨e.1, by omega⟩).activeBits g₀.val
        let aR := testPackedBit b (st ⟨n_V + e.2, by omega⟩).activeBits g₀.val
        let fL := testPackedBit b (out ⟨e.1, by omega⟩).frzBits g₀.val
        let fR := testPackedBit b (out ⟨n_V + e.2, by omega⟩).frzBits g₀.val
        mkInitBallVal b d_cap hd_cap coins (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀ =
          if aR && !fR && aL then
            if fL then
              (fun r ↦ if (coins curIdx g₀ r).2 (uF, vF) then 1 else 0, ⟨[], Nat.zero_le _⟩)
            else
              let msk := packStepMask t fun r ↦ (coins curIdx g₀ r).2 (uF, vF)
              if msk ≠ 0 then (fun _ ↦ 0, ⟨[(e.1, msk)], hd_cap⟩)
              else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩)
          else (fun _ ↦ 0, ⟨[], Nat.zero_le _⟩) := by
      intro e he1 he2
      dsimp only [mkInitBallVal, edgeRest]
      rw [dite_eq_left he1, dite_eq_left he2, decWordLists_encWordLists]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Nat.one_ne_zero, ite_false, dite_eq_left (by omega : e.1 < N),
        dite_eq_left (by omega : n_V + e.2 < N)]
    -- Unfolded adjacency permutation characterization for any `x : Fin (2 * n_V)`
    have hraw_adj_perm : ∀ x : Fin (2 * n_V),
        let px : Fin N := ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩
        let flatSortedX := flatSortedC.filter fun r ↦ r.1 == 2 * x.val
        let flatInitX := ((List.finRange N).flatMap recsC).filter fun r ↦ r.1 == 2 * x.val
        ((flatSortedX.map fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap
          fun v ↦ (v g₀).2.1).Perm
        ((flatInitX.map fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap
          fun v ↦ (v g₀).2.1) := fun x ↦
      ((hpermC.filter _).map _).flatMap (fun _ _ ↦ List.Perm.refl _)
    -- Prove every `trueEntry x` has `adj` elements `< 2 * n_V` and `Nodup` `Prod.fst`!
    have hadj_props : ∀ x : Fin (2 * n_V),
        (∀ y ∈ (trueEntry x).adj, y.1 < 2 * n_V) ∧ ((trueEntry x).adj.map Prod.fst).Nodup := by
      intro x
      set px : Fin N := ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩
      have hpx_lt : px.val < 2 * n_V := x.isLt
      have hadj_eq : (trueEntry x).adj =
          (((flatSortedC.filter fun r ↦ r.1 == 2 * x.val).map
            fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap
              fun v ↦ (v g₀).2.1).take d_cap := by
        dsimp only [trueEntry, initData]
        rw [ite_eq_left hpx_lt, initBallMonoid_foldl_adj]
      rw [hadj_eq]
      have hsub_take := List.take_sublist d_cap
        (((flatSortedC.filter fun r ↦ r.1 == 2 * x.val).map
          fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap fun v ↦ (v g₀).2.1)
      have hperm := hraw_adj_perm x
      by_cases hx : x.val < n_V
      · let u : Fin n_V := ⟨x.val, hx⟩
        have hinit_nd : ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.1 == u.val)).Nodup := hrep.nodup.filter _
        -- All elements of `flatInitX` map to `(n_V + e.2, _)` with distinct `e.2`!
        have hflat_init :
            (((((List.finRange N).flatMap recsC).filter fun r ↦ r.1 == 2 * x.val).map
              fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap fun v ↦ (v g₀).2.1) =
            ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
              fun e ↦ e.1 == u.val).flatMap fun e ↦
                (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1) := by
          rw [show 2 * x.val = 2 * u.val from rfl, hfilt_L u, List.map_map, List.flatMap_map]
          rfl
        have hbd_init : ∀ y ∈ ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.1 == u.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1),
            y.1 < 2 * n_V := by
          intro y hy
          rw [List.mem_flatMap] at hy
          obtain ⟨e, he, hy'⟩ := hy
          rw [List.mem_filter] at he
          have hlt : e.1 < n_V ∧ e.2 < n_V :=
            (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          rw [hmk_L e hlt.1 hlt.2] at hy'
          dsimp only at hy'
          split_ifs at hy' <;>
            simp only [List.not_mem_nil, List.mem_singleton] at hy'
          rcases hy' with rfl; omega
        have hnd_init : (((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.1 == u.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1).map
              Prod.fst).Nodup := by
          have hgen : ∀ l : List (ℕ × ℕ), l.Nodup → (∀ e ∈ l, e.1 = u.val ∧ e.2 < n_V) →
              ((l.flatMap fun e ↦
                (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1).map
                Prod.fst).Nodup := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons e es ih =>
              intro hnd hl
              rw [List.nodup_cons] at hnd
              have he_ok := hl e (List.mem_cons_self ..)
              have hes_ok := fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
              rw [List.flatMap_cons, List.map_append, hmk_L e (he_ok.1 ▸ u.isLt) he_ok.2]
              dsimp only
              split_ifs
              · simp [ih hnd.2 hes_ok]
              · simp only [List.map_singleton, List.singleton_append, List.nodup_cons]
                refine ⟨fun hmem ↦ ?_, ih hnd.2 hes_ok⟩
                rw [List.mem_map] at hmem
                obtain ⟨y, hy, hy1⟩ := hmem
                rw [List.mem_flatMap] at hy
                obtain ⟨e', he', hy'⟩ := hy
                have he'_ok := hes_ok e' he'
                rw [hmk_L e' (he'_ok.1 ▸ u.isLt) he'_ok.2] at hy'
                dsimp only at hy'
                split_ifs at hy' <;>
                  simp only [List.not_mem_nil, List.mem_singleton] at hy'
                rw [hy'] at hy1; dsimp only at hy1
                have heq : e = e' := Prod.ext (he_ok.1.trans he'_ok.1.symm) (by omega)
                exact hnd.1 (heq ▸ he')
              · simp [ih hnd.2 hes_ok]
              · simp [ih hnd.2 hes_ok]
          apply hgen _ hinit_nd
          intro e he
          rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          exact ⟨beq_iff_eq.mp he.2, hlt.2⟩
        refine ⟨fun y hy ↦ hbd_init y (hflat_init ▸ hperm.mem_iff.mp (hsub_take.subset hy)), ?_⟩
        exact ((hperm.map Prod.fst).nodup_iff.mpr (hflat_init ▸ hnd_init)).sublist
          (hsub_take.map Prod.fst)
      · let v : Fin n_V := ⟨x.val - n_V, by omega⟩
        have hxv : n_V + v.val = x.val := by dsimp only [v]; omega
        have hinit_nd : ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.2 == v.val)).Nodup := hrep.nodup.filter _
        have hflat_init :
            (((((List.finRange N).flatMap recsC).filter fun r ↦ r.1 == 2 * x.val).map
              fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap fun v' ↦ (v' g₀).2.1) =
            ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
              fun e ↦ e.2 == v.val).flatMap fun e ↦
                (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1) := by
          rw [show 2 * x.val = 2 * (n_V + v.val) by omega, hfilt_R v, List.map_map,
            List.flatMap_map]
          rfl
        have hbd_init : ∀ y ∈ ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.2 == v.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1),
            y.1 < 2 * n_V := by
          intro y hy
          rw [List.mem_flatMap] at hy
          obtain ⟨e, he, hy'⟩ := hy
          rw [List.mem_filter] at he
          have hlt : e.1 < n_V ∧ e.2 < n_V :=
            (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          rw [hmk_R e hlt.1 hlt.2] at hy'
          dsimp only at hy'
          split_ifs at hy' <;>
            simp only [List.not_mem_nil, List.mem_singleton] at hy'
          rcases hy' with rfl; omega
        have hnd_init : (((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.2 == v.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1).map
              Prod.fst).Nodup := by
          have hgen : ∀ l : List (ℕ × ℕ), l.Nodup → (∀ e ∈ l, e.1 < n_V ∧ e.2 = v.val) →
              ((l.flatMap fun e ↦
                (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1).map
                Prod.fst).Nodup := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons e es ih =>
              intro hnd hl
              rw [List.nodup_cons] at hnd
              have he_ok := hl e (List.mem_cons_self ..)
              have hes_ok := fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
              rw [List.flatMap_cons, List.map_append, hmk_R e he_ok.1 (by omega)]
              dsimp only
              split_ifs
              · simp [ih hnd.2 hes_ok]
              · simp only [List.map_singleton, List.singleton_append, List.nodup_cons]
                refine ⟨fun hmem ↦ ?_, ih hnd.2 hes_ok⟩
                rw [List.mem_map] at hmem
                obtain ⟨y, hy, hy1⟩ := hmem
                rw [List.mem_flatMap] at hy
                obtain ⟨e', he', hy'⟩ := hy
                have he'_ok := hes_ok e' he'
                rw [hmk_R e' he'_ok.1 (by omega)] at hy'
                dsimp only at hy'
                split_ifs at hy' <;>
                  simp only [List.not_mem_nil, List.mem_singleton] at hy'
                rw [hy'] at hy1; dsimp only at hy1
                have heq : e = e' := Prod.ext (by omega) (he_ok.2.trans he'_ok.2.symm)
                exact hnd.1 (heq ▸ he')
              · simp [ih hnd.2 hes_ok]
              · simp [ih hnd.2 hes_ok]
          apply hgen _ hinit_nd
          intro e he
          rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          exact ⟨hlt.1, beq_iff_eq.mp he.2⟩
        refine ⟨fun y hy ↦ hbd_init y (hflat_init ▸ hperm.mem_iff.mp (hsub_take.subset hy)), ?_⟩
        exact ((hperm.map Prod.fst).nodup_iff.mpr (hflat_init ▸ hnd_init)).sublist
          (hsub_take.map Prod.fst)
    refine ⟨trueEntry, fun x ↦ ⟨rfl, by simp [trueEntry], (initData _ g₀).2.2, (hadj_props x).1⟩,
      fun x ↦ (hadj_props x).2, ?_, ?_, ?_⟩
    · intro x
      dsimp only [initBalls, trueEntry]
      rw [ite_eq_left x.isLt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [g₀.isLt])]
      simp
    -- Left vertex `u ∈ S₀ \ F₁` specification!
    · intro u uV y hu_nf
      have hu_act : testPackedBit b (st ⟨u.val, by omega⟩).activeBits g₀.val = true := by
        have := (Finset.mem_sdiff.mp hu_nf).1
        rw [mem_leftSetOf_iff] at this
        simpa [uV, Equiv.apply_symm_apply] using this
      have hu_nfrz : testPackedBit b (out ⟨u.val, by omega⟩).frzBits g₀.val = false := by
        rw [Bool.eq_false_iff]
        intro ht
        apply (Finset.mem_sdiff.mp hu_nf).2
        rw [mem_leftSetOf_iff]
        simpa [uV, Equiv.apply_symm_apply] using ht
      have hflat_init_L :
          (((((List.finRange N).flatMap recsC).filter fun r ↦ r.1 == 2 * u.val).map
            fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap fun v' ↦ (v' g₀).2.1) =
          ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.1 == u.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1) := by
        rw [hfilt_L u, List.map_map, List.flatMap_map]; rfl
      -- Under `PhaseGoodMaxDeg`, the untruncated adjacency list has length `≤ d_cap`!
      have hlen_le_dcap :
          (((flatSortedC.filter fun r ↦ r.1 == 2 * u.val).map
            fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap
              fun v' ↦ (v' g₀).2.1).length ≤ d_cap := by
        rw [(hraw_adj_perm y).length_eq, show 2 * y.val = 2 * u.val from rfl, hflat_init_L]
        set rawL := ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
          fun e ↦ e.1 == u.val).flatMap fun e ↦
            (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1)
        have hnd_rawL : (rawL.map Prod.fst).Nodup := by
          have h1 := ((hraw_adj_perm y).map Prod.fst).nodup_iff
          -- Directly use the same nodup fact via `List.Nodup.sublist`? Better: prove `card_bij`
          -- from `rawL.toFinset`! Wait: `rawL` itself is `Nodup` if `rawL.map Prod.fst` is `Nodup`!
          have hsub_nd : ∀ l : List (ℕ × ℕ), l.Nodup → (∀ e ∈ l, e.1 = u.val ∧ e.2 < n_V) →
              ((l.flatMap fun e ↦
                (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1).map
                Prod.fst).Nodup := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons e es ih =>
              intro hnd hl; rw [List.nodup_cons] at hnd
              have he_ok := hl e (List.mem_cons_self ..)
              have hes_ok := fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
              rw [List.flatMap_cons, List.map_append, hmk_L e (by omega) he_ok.2]; dsimp only
              split_ifs
              · simp [ih hnd.2 hes_ok]
              · simp only [List.map_singleton, List.singleton_append, List.nodup_cons]
                refine ⟨fun hmem ↦ ?_, ih hnd.2 hes_ok⟩
                obtain ⟨z, hz, hz1⟩ := List.mem_map.mp hmem
                obtain ⟨e', he', hz'⟩ := List.mem_flatMap.mp hz
                have he'_ok := hes_ok e' he'
                rw [hmk_L e' (by omega) he'_ok.2] at hz'; dsimp only at hz'
                split_ifs at hz' <;>
                  simp only [List.not_mem_nil, List.mem_singleton] at hz'
                rw [hz'] at hz1; dsimp only at hz1
                exact hnd.1 ((Prod.ext (he_ok.1.trans he'_ok.1.symm) (by omega) : e = e') ▸ he')
              · simp [ih hnd.2 hes_ok]
              · simp [ih hnd.2 hes_ok]
          apply hsub_nd _ (hrep.nodup.filter _)
          intro e he; rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          exact ⟨beq_iff_eq.mp he.2, hlt.2⟩
        rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_rawL]
        refine (Finset.card_le_card_of_injOn
          (fun w ↦ if h : w - n_V < n_V then (⟨w - n_V, h⟩ : Fin n_V) else u) ?_ ?_).trans
          (hgood.1 u hu_nf)
        · intro w hw
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hw
          obtain ⟨q, hq, rfl⟩ := hw
          rw [List.mem_flatMap] at hq
          obtain ⟨e, he, hq'⟩ := hq
          rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          have he1 : e.1 = u.val := beq_iff_eq.mp he.2
          rw [hmk_L e hlt.1 hlt.2] at hq'; dsimp only at hq'
          split_ifs at hq' with h1 h2 h3
          · simp at hq'
          · rw [List.mem_singleton] at hq'; subst hq'; dsimp only
            have hsub : n_V + e.2 - n_V = e.2 := by omega
            have hlt' : n_V + e.2 - n_V < n_V := by omega
            rw [dite_eq_left hlt']
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            have haR : testPackedBit b (st ⟨n_V + e.2, by omega⟩).activeBits g₀.val = true :=
              (Bool.and_eq_true_iff.mp h1).2
            have hfR : testPackedBit b (out ⟨n_V + e.2, by omega⟩).frzBits g₀.val = false :=
              Bool.eq_false_iff.mpr h2
            set vF : Fin n_V := ⟨n_V + e.2 - n_V, hlt'⟩
            have hvF_val : vF.val = e.2 := hsub
            have hv_mem : eV.symm vF ∈ T₀ \ F₂ := by
              rw [Finset.mem_sdiff, mem_rightSetOf_iff, mem_rightSetOf_iff]
              refine ⟨?_, ?_⟩
              · simpa [Equiv.apply_symm_apply, hvF_val] using haR
              · intro hf; exact Bool.false_ne_true (hfR.symm.trans (by
                  simpa [Equiv.apply_symm_apply, hvF_val] using hf))
            obtain ⟨r₀, hr₀⟩ := (packStepMask_ne_zero_iff t _).mp h3
            have hadjG : G.Adj (eV.symm u) (eV.symm vF) := by
              rw [← hrep.mem_iff]
              have heq : (u.val, vF.val) = e := Prod.ext he1.symm hvF_val
              rw [heq]; exact he.1
            have hr₀' : (coins curIdx g₀ r₀).1 (u, vF) = true := by
              have huf : (⟨e.1, hlt.1⟩ : Fin n_V) = u := Fin.ext he1
              have hvf : (⟨e.2, hlt.2⟩ : Fin n_V) = vF := Fin.ext hvF_val.symm
              simpa [huf, hvf] using hr₀
            refine ⟨hv_mem, r₀, ?_⟩
            rw [sampledByCoins_adj_iff]
            exact ⟨hadjG, by simpa [Equiv.apply_symm_apply] using hr₀'⟩
          · simp at hq'
          · simp at hq'
        · intro w₁ hw₁ w₂ hw₂ heq
          have hge : ∀ w ∈ (rawL.map Prod.fst).toFinset, n_V ≤ w ∧ w < 2 * n_V := by
            intro w hw
            rw [List.mem_toFinset, List.mem_map] at hw
            obtain ⟨q, hq, rfl⟩ := hw
            obtain ⟨e, he, hq'⟩ := List.mem_flatMap.mp hq
            rw [List.mem_filter] at he
            have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
            rw [hmk_L e hlt.1 hlt.2] at hq'; dsimp only at hq'
            split_ifs at hq' <;>
              simp only [List.not_mem_nil, List.mem_singleton] at hq'
            rcases hq' with rfl; dsimp only; omega
          have h1 := hge w₁ hw₁; have h2 := hge w₂ hw₂
          dsimp only at heq
          rw [dite_eq_left (by omega : w₁ - n_V < n_V),
            dite_eq_left (by omega : w₂ - n_V < n_V)] at heq
          have hv : w₁ - n_V = w₂ - n_V := congrArg Fin.val heq
          omega
      have hadj_mem_iff : ∀ w msk, (w, msk) ∈ (trueEntry y).adj ↔
          (w, msk) ∈ ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.1 == u.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 0 :: e.1 :: e.2 :: edgeRest e) g₀).2.1) := by
        intro w msk
        have hadj_eq : (trueEntry y).adj =
            ((flatSortedC.filter fun r ↦ r.1 == 2 * u.val).map
              fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap fun v' ↦ (v' g₀).2.1 := by
          dsimp only [trueEntry, initData, y]
          rw [ite_eq_left (by omega : u.val < 2 * n_V), initBallMonoid_foldl_adj,
            List.take_of_length_le hlen_le_dcap]
        rw [hadj_eq, ← hflat_init_L]
        exact (hraw_adj_perm y).mem_iff
      refine ⟨?_, ?_, ?_⟩
      -- (1) Exact `frozenCounts`
      · intro r hr
        have hfc_eq : (trueEntry y).frozenCounts.getD r 0 =
            (initData ⟨u.val, by omega⟩ g₀).1 ⟨r, hr⟩ := by
          dsimp only [trueEntry, y]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [hr])]
          simp
        rw [hfc_eq]
        dsimp only [initData]
        rw [ite_eq_left (by omega : u.val < 2 * n_V), initBallMonoid_foldl_fc]
        have hsum_perm :
            (((flatSortedC.filter fun r' ↦ r'.1 == 2 * u.val).map
              fun r' ↦ mkInitBallVal b d_cap hd_cap coins r'.2).map
                fun v' ↦ (v' g₀).1 ⟨r, hr⟩).sum =
            (((((List.finRange N).flatMap recsC).filter fun r' ↦ r'.1 == 2 * u.val).map
              fun r' ↦ mkInitBallVal b d_cap hd_cap coins r'.2).map
                fun v' ↦ (v' g₀).1 ⟨r, hr⟩).sum :=
          (((hpermC.filter _).map _).map _).sum_eq
        rw [hsum_perm, hfilt_L u, List.map_map, List.map_map]
        let P : Fin n_V → Bool := fun v ↦
          testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzBits g₀.val &&
            (coins curIdx g₀ ⟨r, hr⟩).1 (u, v)
        have hmap_eq :
            ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.1 == u.val).map
              (((fun v' : InitBallData K_z t d_cap ↦ (v' g₀).1 ⟨r, hr⟩) ∘
                fun r' : ℕ × List ℕ ↦ mkInitBallVal b d_cap hd_cap coins r'.2) ∘
                fun e ↦ (2 * e.1, curIdx :: 0 :: e.1 :: e.2 :: edgeRest e))) =
            ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.1 == u.val).map
              fun e ↦ if h : e.2 < n_V then if P ⟨e.2, h⟩ then 1 else 0 else 0) := by
          apply List.map_congr_left
          intro e he
          rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          have he1 : e.1 = u.val := beq_iff_eq.mp he.2
          dsimp only [Function.comp_apply]
          rw [dite_eq_left hlt.2, hmk_L e hlt.1 hlt.2]
          dsimp only [P]
          have huf : (⟨e.1, hlt.1⟩ : Fin n_V) = u := Fin.ext he1
          have haL' : testPackedBit b (st ⟨e.1, by omega⟩).activeBits g₀.val = true := by
            simpa [he1] using hu_act
          have hfL' : testPackedBit b (out ⟨e.1, by omega⟩).frzBits g₀.val = false := by
            simpa [he1] using hu_nfrz
          rw [haL', hfL']; simp only [Bool.not_false, Bool.true_and]
          by_cases hfR : testPackedBit b (out ⟨n_V + e.2, by omega⟩).frzBits g₀.val = true
          · have haR : testPackedBit b (st ⟨n_V + e.2, by omega⟩).activeBits g₀.val = true := by
              have hmemF : eV.symm ⟨e.2, hlt.2⟩ ∈ F₂ := by
                rw [mem_rightSetOf_iff]; simpa [Equiv.apply_symm_apply] using hfR
              have hmemT := hF₂ hmemF
              rw [mem_rightSetOf_iff] at hmemT
              simpa [Equiv.apply_symm_apply] using hmemT
            simp [haR, hfR, huf]
          · have hfR' : testPackedBit b (out ⟨n_V + e.2, by omega⟩).frzBits g₀.val = false :=
              Bool.eq_false_iff.mpr hfR
            simp only [hfR', Bool.false_and, Bool.false_eq_true, ite_false]
            split_ifs <;> rfl
        rw [hmap_eq, hrep.sum_left u P, degLeft_eq_card_filter]
        refine Finset.card_bij (fun (v : Fin n_V) _ ↦ eV.symm v) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have hp := Bool.and_eq_true_iff.mp hv.2
          refine ⟨(mem_rightSetOf_iff eV hn_V b (fun p ↦ (out p).frzBits) g₀.val _).mpr ?_, ?_⟩
          · simpa [Equiv.apply_symm_apply] using hp.1
          · dsimp only [G₁]; rw [dite_eq_left hr, sampledByCoins_adj_iff]
            exact ⟨hv.1, by simpa [uV, Equiv.apply_symm_apply] using hp.2⟩
        · intro v₁ _ v₂ _ h; exact eV.symm.injective h
        · intro vV hvV
          simp only [Finset.mem_filter] at hvV
          refine ⟨eV vV, ?_, eV.symm_apply_apply vV⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hG1 := hvV.2
          dsimp only [G₁] at hG1
          rw [dite_eq_left hr, sampledByCoins_adj_iff] at hG1
          have hfR : testPackedBit b (out ⟨n_V + (eV vV).val, by omega⟩).frzBits g₀.val = true :=
            (mem_rightSetOf_iff eV hn_V b (fun p ↦ (out p).frzBits) g₀.val vV).mp hvV.1
          refine ⟨by simpa [uV, eV.symm_apply_apply] using hG1.1, ?_⟩
          dsimp only [P]
          rw [Bool.and_eq_true]
          exact ⟨hfR, by simpa [uV, Equiv.apply_symm_apply] using hG1.2⟩
      -- (2) Soundness of `(trueEntry y).adj`
      · intro w msk hmem
        rw [hadj_mem_iff, List.mem_flatMap] at hmem
        obtain ⟨e, he, hq⟩ := hmem
        rw [List.mem_filter] at he
        have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
        have he1 : e.1 = u.val := beq_iff_eq.mp he.2
        rw [hmk_L e hlt.1 hlt.2] at hq; dsimp only at hq
        split_ifs at hq with h1 h2 h3
        · simp at hq
        · rw [List.mem_singleton, Prod.mk.injEq] at hq
          set v : Fin n_V := ⟨e.2, hlt.2⟩
          have haR : testPackedBit b (st ⟨n_V + v.val, by omega⟩).activeBits g₀.val = true :=
            (Bool.and_eq_true_iff.mp h1).2
          have hfR : testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzBits g₀.val = false :=
            Bool.eq_false_iff.mpr h2
          have hv_mem : eV.symm v ∈ T₀ \ F₂ := by
            rw [Finset.mem_sdiff, mem_rightSetOf_iff, mem_rightSetOf_iff]
            refine ⟨by simpa [Equiv.apply_symm_apply] using haR, fun hf ↦
              Bool.false_ne_true (hfR.symm.trans (by simpa [Equiv.apply_symm_apply] using hf))⟩
          have hadjG : G.Adj uV (eV.symm v) := by
            rw [← hrep.mem_iff]
            have heq : (u.val, v.val) = e := Prod.ext he1.symm rfl
            rw [heq]; exact he.1
          refine ⟨v, hq.1, hv_mem, fun r hr ↦ ?_⟩
          rw [hq.2, testBit_packStepMask t _ ⟨r, hr⟩]
          dsimp only [G₁]; rw [dite_eq_left hr, sampledByCoins_adj_iff]
          have huf : (⟨e.1, hlt.1⟩ : Fin n_V) = u := Fin.ext he1
          simp [uV, Equiv.apply_symm_apply, huf, hadjG]
        · simp at hq
        · simp at hq
      -- (3) Completeness of `(trueEntry y).adj`
      · intro v hv_mem ⟨r₀, hr₀, hadj₀⟩
        dsimp only [G₁] at hadj₀
        rw [dite_eq_left hr₀, sampledByCoins_adj_iff] at hadj₀
        have hcoin : (coins curIdx g₀ ⟨r₀, hr₀⟩).1 (u, v) = true := by
          simpa [uV, Equiv.apply_symm_apply] using hadj₀.2
        have hmsk_ne : packStepMask t (fun r ↦ (coins curIdx g₀ r).1 (u, v)) ≠ 0 :=
          (packStepMask_ne_zero_iff t _).mpr ⟨⟨r₀, hr₀⟩, hcoin⟩
        refine ⟨packStepMask t (fun r ↦ (coins curIdx g₀ r).1 (u, v)), ?_⟩
        rw [hadj_mem_iff, List.mem_flatMap]
        refine ⟨(u.val, v.val), List.mem_filter.mpr
          ⟨(hrep.mem_iff u v).mpr hadj₀.1, beq_iff_eq.mpr rfl⟩, ?_⟩
        rw [hmk_L (u.val, v.val) u.isLt v.isLt]; dsimp only
        have hv_act : testPackedBit b (st ⟨n_V + v.val, by omega⟩).activeBits g₀.val = true := by
          have := (Finset.mem_sdiff.mp hv_mem).1
          rw [mem_rightSetOf_iff] at this
          simpa [Equiv.apply_symm_apply] using this
        have hv_nfrz : testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzBits g₀.val = false := by
          rw [Bool.eq_false_iff]; intro hf
          apply (Finset.mem_sdiff.mp hv_mem).2
          rw [mem_rightSetOf_iff]; simpa [Equiv.apply_symm_apply] using hf
        simp [hu_act, hu_nfrz, hv_act, hv_nfrz, hmsk_ne]
    -- Right vertex `v ∈ T₀ \ F₂` specification!
    · intro v vV y hv_nf
      have hv_act : testPackedBit b (st ⟨n_V + v.val, by omega⟩).activeBits g₀.val = true := by
        have := (Finset.mem_sdiff.mp hv_nf).1
        rw [mem_rightSetOf_iff] at this
        simpa [vV, Equiv.apply_symm_apply] using this
      have hv_nfrz : testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzBits g₀.val = false := by
        rw [Bool.eq_false_iff]; intro ht
        apply (Finset.mem_sdiff.mp hv_nf).2
        rw [mem_rightSetOf_iff]; simpa [vV, Equiv.apply_symm_apply] using ht
      have hflat_init_R :
          (((((List.finRange N).flatMap recsC).filter fun r ↦ r.1 == 2 * (n_V + v.val)).map
            fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap fun v' ↦ (v' g₀).2.1) =
          ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.2 == v.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1) := by
        rw [hfilt_R v, List.map_map, List.flatMap_map]; rfl
      have hlen_le_dcap :
          (((flatSortedC.filter fun r ↦ r.1 == 2 * (n_V + v.val)).map
            fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap
              fun v' ↦ (v' g₀).2.1).length ≤ d_cap := by
        rw [(hraw_adj_perm y).length_eq, show 2 * y.val = 2 * (n_V + v.val) from rfl, hflat_init_R]
        set rawR := ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
          fun e ↦ e.2 == v.val).flatMap fun e ↦
            (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1)
        have hnd_rawR : (rawR.map Prod.fst).Nodup := by
          have hsub_nd : ∀ l : List (ℕ × ℕ), l.Nodup → (∀ e ∈ l, e.1 < n_V ∧ e.2 = v.val) →
              ((l.flatMap fun e ↦
                (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1).map
                Prod.fst).Nodup := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons e es ih =>
              intro hnd hl; rw [List.nodup_cons] at hnd
              have he_ok := hl e (List.mem_cons_self ..)
              have hes_ok := fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
              rw [List.flatMap_cons, List.map_append, hmk_R e he_ok.1 (by omega)]; dsimp only
              split_ifs
              · simp [ih hnd.2 hes_ok]
              · simp only [List.map_singleton, List.singleton_append, List.nodup_cons]
                refine ⟨fun hmem ↦ ?_, ih hnd.2 hes_ok⟩
                obtain ⟨z, hz, hz1⟩ := List.mem_map.mp hmem
                obtain ⟨e', he', hz'⟩ := List.mem_flatMap.mp hz
                have he'_ok := hes_ok e' he'
                rw [hmk_R e' he'_ok.1 (by omega)] at hz'; dsimp only at hz'
                split_ifs at hz' <;>
                  simp only [List.not_mem_nil, List.mem_singleton] at hz'
                rw [hz'] at hz1; dsimp only at hz1
                exact hnd.1 ((Prod.ext (by omega) (he_ok.2.trans he'_ok.2.symm) : e = e') ▸ he')
              · simp [ih hnd.2 hes_ok]
              · simp [ih hnd.2 hes_ok]
          apply hsub_nd _ (hrep.nodup.filter _)
          intro e he; rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          exact ⟨hlt.1, beq_iff_eq.mp he.2⟩
        rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_rawR]
        refine (Finset.card_le_card_of_injOn
          (fun w ↦ if h : w < n_V then (⟨w, h⟩ : Fin n_V) else v) ?_ ?_).trans
          (hgood.2 v hv_nf)
        · intro w hw
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hw
          obtain ⟨q, hq, rfl⟩ := hw
          obtain ⟨e, he, hq'⟩ := List.mem_flatMap.mp hq
          rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          have he2 : e.2 = v.val := beq_iff_eq.mp he.2
          rw [hmk_R e hlt.1 hlt.2] at hq'; dsimp only at hq'
          split_ifs at hq' with h1 h2 h3
          · simp at hq'
          · rw [List.mem_singleton] at hq'; subst hq'; dsimp only
            rw [dite_eq_left hlt.1]
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            have haL : testPackedBit b (st ⟨e.1, by omega⟩).activeBits g₀.val = true :=
              (Bool.and_eq_true_iff.mp h1).2
            have hfL : testPackedBit b (out ⟨e.1, by omega⟩).frzBits g₀.val = false :=
              Bool.eq_false_iff.mpr h2
            set uF : Fin n_V := ⟨e.1, hlt.1⟩
            have hu_mem : eV.symm uF ∈ S₀ \ F₁ := by
              rw [Finset.mem_sdiff, mem_leftSetOf_iff, mem_leftSetOf_iff]
              refine ⟨by simpa [Equiv.apply_symm_apply] using haL, fun hf ↦
                Bool.false_ne_true (hfL.symm.trans (by simpa [Equiv.apply_symm_apply] using hf))⟩
            obtain ⟨r₀, hr₀⟩ := (packStepMask_ne_zero_iff t _).mp h3
            have hadjG : G.Adj (eV.symm uF) (eV.symm v) := by
              rw [← hrep.mem_iff]
              have heq : (uF.val, v.val) = e := Prod.ext rfl he2.symm
              rw [heq]; exact he.1
            have hr₀' : (coins curIdx g₀ r₀).2 (uF, v) = true := by
              have hvf : (⟨e.2, hlt.2⟩ : Fin n_V) = v := Fin.ext he2
              simpa [hvf] using hr₀
            refine ⟨hu_mem, r₀, ?_⟩
            rw [sampledByCoins_adj_iff]
            exact ⟨hadjG, by simpa [Equiv.apply_symm_apply] using hr₀'⟩
          · simp at hq'
          · simp at hq'
        · intro w₁ hw₁ w₂ hw₂ heq
          have hlt : ∀ w ∈ (rawR.map Prod.fst).toFinset, w < n_V := by
            intro w hw
            rw [List.mem_toFinset, List.mem_map] at hw
            obtain ⟨q, hq, rfl⟩ := hw
            obtain ⟨e, he, hq'⟩ := List.mem_flatMap.mp hq
            rw [List.mem_filter] at he
            have hlt' := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
            rw [hmk_R e hlt'.1 hlt'.2] at hq'; dsimp only at hq'
            split_ifs at hq' <;>
              simp only [List.not_mem_nil, List.mem_singleton] at hq'
            rcases hq' with rfl; exact hlt'.1
          dsimp only at heq
          rw [dite_eq_left (hlt w₁ hw₁), dite_eq_left (hlt w₂ hw₂)] at heq
          exact congrArg Fin.val heq
      have hadj_mem_iff : ∀ w msk, (w, msk) ∈ (trueEntry y).adj ↔
          (w, msk) ∈ ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter
            fun e ↦ e.2 == v.val).flatMap fun e ↦
              (mkInitBallVal b d_cap hd_cap coins
                  (curIdx :: 1 :: e.1 :: e.2 :: edgeRest e) g₀).2.1) := by
        intro w msk
        have hadj_eq : (trueEntry y).adj =
            ((flatSortedC.filter fun r ↦ r.1 == 2 * (n_V + v.val)).map
              fun r ↦ mkInitBallVal b d_cap hd_cap coins r.2).flatMap fun v' ↦ (v' g₀).2.1 := by
          dsimp only [trueEntry, initData, y]
          rw [ite_eq_left (by omega : n_V + v.val < 2 * n_V), initBallMonoid_foldl_adj,
            List.take_of_length_le hlen_le_dcap]
        rw [hadj_eq, ← hflat_init_R]
        exact (hraw_adj_perm y).mem_iff
      refine ⟨?_, ?_, ?_⟩
      -- (1) Exact `frozenCounts`
      · intro r hr
        have hfc_eq : (trueEntry y).frozenCounts.getD r 0 =
            (initData ⟨n_V + v.val, by omega⟩ g₀).1 ⟨r, hr⟩ := by
          dsimp only [trueEntry, y]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [hr])]
          simp
        rw [hfc_eq]
        dsimp only [initData]
        rw [ite_eq_left (by omega : n_V + v.val < 2 * n_V), initBallMonoid_foldl_fc]
        have hsum_perm :
            (((flatSortedC.filter fun r' ↦ r'.1 == 2 * (n_V + v.val)).map
              fun r' ↦ mkInitBallVal b d_cap hd_cap coins r'.2).map
                fun v' ↦ (v' g₀).1 ⟨r, hr⟩).sum =
            (((((List.finRange N).flatMap recsC).filter fun r' ↦ r'.1 == 2 * (n_V + v.val)).map
              fun r' ↦ mkInitBallVal b d_cap hd_cap coins r'.2).map
                fun v' ↦ (v' g₀).1 ⟨r, hr⟩).sum :=
          (((hpermC.filter _).map _).map _).sum_eq
        rw [hsum_perm, hfilt_R v, List.map_map, List.map_map]
        let P : Fin n_V → Bool := fun u ↦
          testPackedBit b (out ⟨u.val, by omega⟩).frzBits g₀.val &&
            (coins curIdx g₀ ⟨r, hr⟩).2 (u, v)
        have hmap_eq :
            ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.2 == v.val).map
              (((fun v' : InitBallData K_z t d_cap ↦ (v' g₀).1 ⟨r, hr⟩) ∘
                fun r' : ℕ × List ℕ ↦ mkInitBallVal b d_cap hd_cap coins r'.2) ∘
                fun e ↦ (2 * (n_V + e.2), curIdx :: 1 :: e.1 :: e.2 :: edgeRest e))) =
            ((((List.finRange N).flatMap fun p ↦ (st p).edges).filter fun e ↦ e.2 == v.val).map
              fun e ↦ if h : e.1 < n_V then if P ⟨e.1, h⟩ then 1 else 0 else 0) := by
          apply List.map_congr_left
          intro e he
          rw [List.mem_filter] at he
          have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
          have he2 : e.2 = v.val := beq_iff_eq.mp he.2
          dsimp only [Function.comp_apply]
          rw [dite_eq_left hlt.1, hmk_R e hlt.1 hlt.2]
          dsimp only [P]
          have hvf : (⟨e.2, hlt.2⟩ : Fin n_V) = v := Fin.ext he2
          have haR' : testPackedBit b (st ⟨n_V + e.2, by omega⟩).activeBits g₀.val = true := by
            simpa [he2] using hv_act
          have hfR' : testPackedBit b (out ⟨n_V + e.2, by omega⟩).frzBits g₀.val = false := by
            simpa [he2] using hv_nfrz
          rw [haR', hfR']; simp only [Bool.not_false, Bool.true_and]
          by_cases hfL : testPackedBit b (out ⟨e.1, by omega⟩).frzBits g₀.val = true
          · have haL : testPackedBit b (st ⟨e.1, by omega⟩).activeBits g₀.val = true := by
              have hmemF : eV.symm ⟨e.1, hlt.1⟩ ∈ F₁ := by
                rw [mem_leftSetOf_iff]; simpa [Equiv.apply_symm_apply] using hfL
              have hmemS := hF₁ hmemF
              rw [mem_leftSetOf_iff] at hmemS
              simpa [Equiv.apply_symm_apply] using hmemS
            simp [haL, hfL, hvf]
          · have hfL' : testPackedBit b (out ⟨e.1, by omega⟩).frzBits g₀.val = false :=
              Bool.eq_false_iff.mpr hfL
            simp only [hfL', Bool.false_and, Bool.false_eq_true, ite_false]
            split_ifs <;> rfl
        rw [hmap_eq, hrep.sum_right v P, degRight_eq_card_filter]
        refine Finset.card_bij (fun (u : Fin n_V) _ ↦ eV.symm u) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have hp := Bool.and_eq_true_iff.mp hu.2
          refine ⟨(mem_leftSetOf_iff eV hn_V b (fun p ↦ (out p).frzBits) g₀.val _).mpr ?_, ?_⟩
          · simpa [Equiv.apply_symm_apply] using hp.1
          · dsimp only [G₂]; rw [dite_eq_left hr, sampledByCoins_adj_iff]
            exact ⟨hu.1, by simpa [vV, Equiv.apply_symm_apply] using hp.2⟩
        · intro u₁ _ u₂ _ h; exact eV.symm.injective h
        · intro uV huV
          simp only [Finset.mem_filter] at huV
          refine ⟨eV uV, ?_, eV.symm_apply_apply uV⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hG2 := huV.2
          dsimp only [G₂] at hG2
          rw [dite_eq_left hr, sampledByCoins_adj_iff] at hG2
          have hfL : testPackedBit b (out ⟨(eV uV).val, by omega⟩).frzBits g₀.val = true :=
            (mem_leftSetOf_iff eV hn_V b (fun p ↦ (out p).frzBits) g₀.val uV).mp huV.1
          refine ⟨by simpa [vV, eV.symm_apply_apply] using hG2.1, ?_⟩
          dsimp only [P]
          rw [Bool.and_eq_true]
          exact ⟨hfL, by simpa [vV, Equiv.apply_symm_apply] using hG2.2⟩
      -- (2) Soundness of `(trueEntry y).adj`
      · intro w msk hmem
        rw [hadj_mem_iff, List.mem_flatMap] at hmem
        obtain ⟨e, he, hq⟩ := hmem
        rw [List.mem_filter] at he
        have hlt := (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
        have he2 : e.2 = v.val := beq_iff_eq.mp he.2
        rw [hmk_R e hlt.1 hlt.2] at hq; dsimp only at hq
        split_ifs at hq with h1 h2 h3
        · simp at hq
        · rw [List.mem_singleton, Prod.mk.injEq] at hq
          set u : Fin n_V := ⟨e.1, hlt.1⟩
          have haL : testPackedBit b (st ⟨u.val, by omega⟩).activeBits g₀.val = true :=
            (Bool.and_eq_true_iff.mp h1).2
          have hfL : testPackedBit b (out ⟨u.val, by omega⟩).frzBits g₀.val = false :=
            Bool.eq_false_iff.mpr h2
          have hu_mem : eV.symm u ∈ S₀ \ F₁ := by
            rw [Finset.mem_sdiff, mem_leftSetOf_iff, mem_leftSetOf_iff]
            refine ⟨by simpa [Equiv.apply_symm_apply] using haL, fun hf ↦
              Bool.false_ne_true (hfL.symm.trans (by simpa [Equiv.apply_symm_apply] using hf))⟩
          have hadjG : G.Adj (eV.symm u) vV := by
            rw [← hrep.mem_iff]
            have heq : (u.val, v.val) = e := Prod.ext rfl he2.symm
            rw [heq]; exact he.1
          refine ⟨u, hq.1, hu_mem, fun r hr ↦ ?_⟩
          rw [hq.2, testBit_packStepMask t _ ⟨r, hr⟩]
          dsimp only [G₂]; rw [dite_eq_left hr, sampledByCoins_adj_iff]
          have hvf : (⟨e.2, hlt.2⟩ : Fin n_V) = v := Fin.ext he2
          simp [vV, Equiv.apply_symm_apply, hvf, hadjG]
        · simp at hq
        · simp at hq
      -- (3) Completeness of `(trueEntry y).adj`
      · intro u hu_mem ⟨r₀, hr₀, hadj₀⟩
        dsimp only [G₂] at hadj₀
        rw [dite_eq_left hr₀, sampledByCoins_adj_iff] at hadj₀
        have hcoin : (coins curIdx g₀ ⟨r₀, hr₀⟩).2 (u, v) = true := by
          simpa [vV, Equiv.apply_symm_apply] using hadj₀.2
        have hmsk_ne : packStepMask t (fun r ↦ (coins curIdx g₀ r).2 (u, v)) ≠ 0 :=
          (packStepMask_ne_zero_iff t _).mpr ⟨⟨r₀, hr₀⟩, hcoin⟩
        refine ⟨packStepMask t (fun r ↦ (coins curIdx g₀ r).2 (u, v)), ?_⟩
        rw [hadj_mem_iff, List.mem_flatMap]
        refine ⟨(u.val, v.val), List.mem_filter.mpr
          ⟨(hrep.mem_iff u v).mpr hadj₀.1, beq_iff_eq.mpr rfl⟩, ?_⟩
        rw [hmk_R (u.val, v.val) u.isLt v.isLt]; dsimp only
        have hu_act : testPackedBit b (st ⟨u.val, by omega⟩).activeBits g₀.val = true := by
          have := (Finset.mem_sdiff.mp hu_mem).1
          rw [mem_leftSetOf_iff] at this
          simpa [Equiv.apply_symm_apply] using this
        have hu_nfrz : testPackedBit b (out ⟨u.val, by omega⟩).frzBits g₀.val = false := by
          rw [Bool.eq_false_iff]; intro hf
          apply (Finset.mem_sdiff.mp hu_mem).2
          rw [mem_leftSetOf_iff]; simpa [Equiv.apply_symm_apply] using hf
        simp [hv_act, hv_nfrz, hu_act, hu_nfrz, hmsk_ne]

end StageCSpec

end Papers.arxiv_2509_21729

end
