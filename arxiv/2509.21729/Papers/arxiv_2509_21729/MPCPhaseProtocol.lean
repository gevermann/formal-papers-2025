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

public import Papers.arxiv_2509_21729.MPCPhaseStageC
public import Papers.arxiv_2509_21729.MPCPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full MPC Phase Protocol (Stages D–E, Single Phase, and Iterated Phases)

Completes the sublinear MPC simulation of Algorithm 2 (`alg:mpc`) for density index
`curIdx = bsCarry.getD 0 0` (`D = DOf curIdx`) across all `K_z` ratio guesses `zOf : Fin K_z → ℝ`
in parallel:

* `algMPCPhaseDet`, `algMPCPhaseStateStep`, `algMPCIterPhasesDet`: deterministic coin-driven
  semantics matching `algMPCWithAlpha` and `algMPCIterPhases`.
* `mpcPhaseStageDE` / `mpcPhaseStageDE_spec`: Stage D (`mpcGraphExp`) + Stage E (local peeling
  simulation via `localAliveAt`, global cardinality reduction via `mpcTreeAllReduce`, and
  early-stop state update via `firstEarlyStep`).
* `mpcSinglePhase` / `mpcSinglePhase_spec`: full composition of Stages AB + C + DE.
* `mpcIterPhases` / `mpcIterPhases_spec`: `R_ph` sequential phases via `MPCProtocol.iter`, with
  unconditional `ValidOn` and exact coordinate-`g₀` faithfulness under `PhaseGoodAllPhases`.
-/

public section

namespace Papers.arxiv_2509_21729

section DeterministicSemantics

/-- Deterministic execution of one Algorithm 2 phase on sampled step digraphs
`G₁ G₂ : ℕ → Digraph V`. -/
@[expose] noncomputable def algMPCPhaseDet {V : Type*} (G : Digraph V) (S₀ T₀ : Finset V)
    (n t : ℕ) (ε D z α : ℝ) (G₁ G₂ : ℕ → Digraph V) : MPCAlgResult V :=
  let kS := D / (2 * z)
  let kT := D * z / 2
  let F₁ := frozenLeft G S₀ T₀ kS α
  let F₂ := frozenRight G S₀ T₀ kT α
  let _ := Classical.propDecidable (mpcFrozenEarlyCond S₀ T₀ F₁ F₂ z α)
  if mpcFrozenEarlyCond S₀ T₀ F₁ F₂ z α then
    ⟨S₀, T₀, true⟩
  else
    algMPCIterDet F₁ F₂ G₁ G₂ ε D z (sampleProb n ε kS) (sampleProb n ε kT) t ⟨S₀, T₀, false⟩

/-- `algMPCPhaseDet` returns `⟨S₀, T₀, true⟩` when `mpcFrozenEarlyCond` holds. -/
theorem algMPCPhaseDet_of_early {V : Type*} (G : Digraph V) (S₀ T₀ : Finset V)
    (n t : ℕ) (ε D z α : ℝ) (G₁ G₂ : ℕ → Digraph V)
    (h : mpcFrozenEarlyCond S₀ T₀ (frozenLeft G S₀ T₀ (D / (2 * z)) α)
      (frozenRight G S₀ T₀ (D * z / 2) α) z α) :
    algMPCPhaseDet G S₀ T₀ n t ε D z α G₁ G₂ = ⟨S₀, T₀, true⟩ := by
  unfold algMPCPhaseDet
  dsimp only
  exact ite_eq_left h

/-- `algMPCPhaseDet` runs `t` steps of `algMPCIterDet` when `mpcFrozenEarlyCond` fails. -/
theorem algMPCPhaseDet_of_not_early {V : Type*} (G : Digraph V) (S₀ T₀ : Finset V)
    (n t : ℕ) (ε D z α : ℝ) (G₁ G₂ : ℕ → Digraph V)
    (h : ¬mpcFrozenEarlyCond S₀ T₀ (frozenLeft G S₀ T₀ (D / (2 * z)) α)
      (frozenRight G S₀ T₀ (D * z / 2) α) z α) :
    algMPCPhaseDet G S₀ T₀ n t ε D z α G₁ G₂ =
      algMPCIterDet (frozenLeft G S₀ T₀ (D / (2 * z)) α) (frozenRight G S₀ T₀ (D * z / 2) α)
        G₁ G₂ ε D z (sampleProb n ε (D / (2 * z))) (sampleProb n ε (D * z / 2)) t
        ⟨S₀, T₀, false⟩ := by
  unfold algMPCPhaseDet
  dsimp only
  exact ite_eq_right h

/-- Deterministic update of `MPCPhaseState V` across one Algorithm 2 phase. -/
@[expose] noncomputable def algMPCPhaseStateStep {V : Type*} (G : Digraph V) (n t : ℕ)
    (ε D z α : ℝ) (G₁ G₂ : ℕ → Digraph V) (st : MPCPhaseState V) : MPCPhaseState V :=
  let res := algMPCPhaseDet G st.curS st.curT n t ε D z α G₁ G₂
  let pot := match st.potential with
    | some p => some p
    | none => if res.returnedEarly then some (res.left, res.right) else none
  ⟨res.left, res.right, pot⟩

/-- Iterated deterministic `R_ph`-phase execution on a coin sequence at guess `g₀`. -/
@[expose] noncomputable def algMPCIterPhasesDet {V : Type*} {n_V K_z t : ℕ} (eV : V ≃ Fin n_V)
    (G : Digraph V) (n : ℕ) (ε D α : ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z) :
    ∀ R_ph : ℕ, (Fin R_ph → PhaseCoins n_V K_z t) → MPCPhaseState V → MPCPhaseState V
  | 0, _, st => st
  | r + 1, coinsSeq, st =>
    let st' := algMPCIterPhasesDet eV G n ε D α zOf g₀ r
      (fun j ↦ coinsSeq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) st
    let cLast := coinsSeq ⟨r, Nat.lt_succ_self r⟩
    let G₁ : ℕ → Digraph V := fun s ↦
      if hs : s < t then sampledByCoins eV G (cLast g₀ ⟨s, hs⟩).1 else G
    let G₂ : ℕ → Digraph V := fun s ↦
      if hs : s < t then sampledByCoins eV G (cLast g₀ ⟨s, hs⟩).2 else G
    algMPCPhaseStateStep G n t ε D (zOf g₀) α G₁ G₂ st'

/-- Good bounded-max-degree event across `R_ph` sequential phases for guess `g₀`. -/
@[expose] def PhaseGoodAllPhases {V : Type*} [DecidableEq V] {n_V K_z t : ℕ} (eV : V ≃ Fin n_V)
    (G : Digraph V) (n : ℕ) (ε D α : ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z) (d_cap : ℕ) :
    ∀ R_ph : ℕ, (Fin R_ph → PhaseCoins n_V K_z t) → MPCPhaseState V → Prop
  | 0, _, _ => True
  | r + 1, coinsSeq, st₀ =>
    let pref : Fin r → PhaseCoins n_V K_z t :=
      fun j ↦ coinsSeq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let st' := algMPCIterPhasesDet eV G n ε D α zOf g₀ r pref st₀
    let cLast := coinsSeq ⟨r, Nat.lt_succ_self r⟩
    let F₁ := frozenLeft G st'.curS st'.curT (D / (2 * zOf g₀)) α
    let F₂ := frozenRight G st'.curS st'.curT (D * zOf g₀ / 2) α
    PhaseGoodAllPhases eV G n ε D α zOf g₀ d_cap r pref st₀ ∧
    PhaseGoodMaxDeg eV st'.curS st'.curT F₁ F₂
      (fun s ↦ sampledByCoins eV G (cLast g₀ s).1)
      (fun s ↦ sampledByCoins eV G (cLast g₀ s).2) d_cap

/-- Base case of `algMPCIterPhasesDet`. -/
theorem algMPCIterPhasesDet_zero {V : Type*} {n_V K_z t : ℕ} (eV : V ≃ Fin n_V)
    (G : Digraph V) (n : ℕ) (ε D α : ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z)
    (coinsSeq : Fin 0 → PhaseCoins n_V K_z t) (st : MPCPhaseState V) :
    algMPCIterPhasesDet eV G n ε D α zOf g₀ 0 coinsSeq st = st :=
  rfl

/-- Inductive step of `algMPCIterPhasesDet`. -/
theorem algMPCIterPhasesDet_succ {V : Type*} {n_V K_z t : ℕ} (eV : V ≃ Fin n_V)
    (G : Digraph V) (n : ℕ) (ε D α : ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z)
    (r : ℕ) (coinsSeq : Fin (r + 1) → PhaseCoins n_V K_z t) (st : MPCPhaseState V) :
    algMPCIterPhasesDet eV G n ε D α zOf g₀ (r + 1) coinsSeq st =
      let st' := algMPCIterPhasesDet eV G n ε D α zOf g₀ r
        (fun j ↦ coinsSeq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) st
      let cLast := coinsSeq ⟨r, Nat.lt_succ_self r⟩
      let G₁ : ℕ → Digraph V := fun s ↦
        if hs : s < t then sampledByCoins eV G (cLast g₀ ⟨s, hs⟩).1 else G
      let G₂ : ℕ → Digraph V := fun s ↦
        if hs : s < t then sampledByCoins eV G (cLast g₀ ⟨s, hs⟩).2 else G
      algMPCPhaseStateStep G n t ε D (zOf g₀) α G₁ G₂ st' :=
  rfl

/-- Base case of `PhaseGoodAllPhases`: vacuously true for `0` phases. -/
theorem phaseGoodAllPhases_zero {V : Type*} [DecidableEq V] {n_V K_z t : ℕ} (eV : V ≃ Fin n_V)
    (G : Digraph V) (n : ℕ) (ε D α : ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z) (d_cap : ℕ)
    (coinsSeq : Fin 0 → PhaseCoins n_V K_z t) (st₀ : MPCPhaseState V) :
    PhaseGoodAllPhases eV G n ε D α zOf g₀ d_cap 0 coinsSeq st₀ :=
  trivial

/-- Inductive step of `PhaseGoodAllPhases`. -/
theorem phaseGoodAllPhases_succ {V : Type*} [DecidableEq V] {n_V K_z t : ℕ} (eV : V ≃ Fin n_V)
    (G : Digraph V) (n : ℕ) (ε D α : ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z) (d_cap : ℕ)
    (r : ℕ) (coinsSeq : Fin (r + 1) → PhaseCoins n_V K_z t) (st₀ : MPCPhaseState V) :
    PhaseGoodAllPhases eV G n ε D α zOf g₀ d_cap (r + 1) coinsSeq st₀ ↔
      let pref : Fin r → PhaseCoins n_V K_z t :=
        fun j ↦ coinsSeq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let st' := algMPCIterPhasesDet eV G n ε D α zOf g₀ r pref st₀
      let cLast := coinsSeq ⟨r, Nat.lt_succ_self r⟩
      let F₁ := frozenLeft G st'.curS st'.curT (D / (2 * zOf g₀)) α
      let F₂ := frozenRight G st'.curS st'.curT (D * zOf g₀ / 2) α
      PhaseGoodAllPhases eV G n ε D α zOf g₀ d_cap r pref st₀ ∧
      PhaseGoodMaxDeg eV st'.curS st'.curT F₁ F₂
        (fun s ↦ sampledByCoins eV G (cLast g₀ s).1)
        (fun s ↦ sampledByCoins eV G (cLast g₀ s).2) d_cap :=
  Iff.rfl

/-- Machine state `st` faithfully represents `ms : MPCPhaseState V` at guess coordinate `g₀`. -/
@[expose] def PhaseStateMatches {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn_V : 2 * n_V ≤ N)
    (b : ℕ) (st : Fin N → PhaseMachineState) (g₀ : ℕ) (ms : MPCPhaseState V) : Prop :=
  leftSetOf eV hn_V b (fun p ↦ (st p).activeBits) g₀ = ms.curS ∧
  rightSetOf eV hn_V b (fun p ↦ (st p).activeBits) g₀ = ms.curT ∧
  (∀ p, testPackedBit b (st p).potFoundBits g₀ = ms.potential.isSome) ∧
  ∀ pS pT, ms.potential = some (pS, pT) →
    leftSetOf eV hn_V b (fun p ↦ (st p).potActiveBits) g₀ = pS ∧
    rightSetOf eV hn_V b (fun p ↦ (st p).potActiveBits) g₀ = pT

end DeterministicSemantics

section PrivateHelpers

private theorem phaseIdx_lt {K_z t slot g r : ℕ} (hs : slot < 4) (hg : g < K_z) (hr : r < t + 1) :
    slot * (K_z * (t + 1)) + g * (t + 1) + r < 4 * K_z * (t + 1) := by
  have h1 : (g + 1) * (t + 1) ≤ K_z * (t + 1) := Nat.mul_le_mul_right _ hg
  have h2 : (slot + 1) * (K_z * (t + 1)) ≤ 4 * (K_z * (t + 1)) := Nat.mul_le_mul_right _ hs
  have h3 : (g + 1) * (t + 1) = g * (t + 1) + (t + 1) := by ring
  have h4 : (slot + 1) * (K_z * (t + 1)) = slot * (K_z * (t + 1)) + K_z * (t + 1) := by ring
  have h5 : 4 * (K_z * (t + 1)) = 4 * K_z * (t + 1) := by ring
  omega

private theorem phaseIdx_div_mod {K_z t slot g r : ℕ} (hg : g < K_z) (hr : r < t + 1) :
    let K := K_z * (t + 1)
    let idx := slot * K + g * (t + 1) + r
    idx / K = slot ∧ idx % K / (t + 1) = g ∧ idx % K % (t + 1) = r := by
  intro K idx
  have hrem_lt : g * (t + 1) + r < K := by
    have h1 : (g + 1) * (t + 1) ≤ K_z * (t + 1) := Nat.mul_le_mul_right _ hg
    have h2 : (g + 1) * (t + 1) = g * (t + 1) + (t + 1) := by ring
    dsimp only [K]; omega
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (by omega)
  have hidx_eq : idx = (g * (t + 1) + r) + K * slot := by dsimp only [idx]; ring
  have hdiv1 : idx / K = slot := by
    rw [hidx_eq, Nat.add_mul_div_left _ _ hK_pos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hmod1 : idx % K = g * (t + 1) + r := by
    rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hgr_eq : g * (t + 1) + r = r + (t + 1) * g := by ring
  have hdiv2 : (g * (t + 1) + r) / (t + 1) = g := by
    rw [hgr_eq, Nat.add_mul_div_left _ _ (Nat.succ_pos t), Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod2 : (g * (t + 1) + r) % (t + 1) = r := by
    rw [hgr_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact ⟨hdiv1, by rw [hmod1, hdiv2], by rw [hmod1, hmod2]⟩

private theorem sum_left_indicator_eq_card {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V)
    (hn : 2 * n_V ≤ N) (Q : Fin N → Bool) (A : Finset V)
    (hA : ∀ u : Fin n_V, eV.symm u ∈ A ↔ Q ⟨u.val, by omega⟩ = true) :
    ((List.finRange N).map fun p ↦ if p.val < n_V && Q p then 1 else 0).sum = A.card := by
  let bits : Fin N → List ℕ := fun p ↦ packBits 1 1 fun _ ↦ Q p
  have htb : ∀ p, testPackedBit 1 (bits p) 0 = Q p := fun p ↦
    testPackedBit_packBits (by decide) (fun _ ↦ Q p) ⟨0, by decide⟩
  have hset : leftSetOf eV hn 1 bits 0 = A := by
    ext v
    rw [mem_leftSetOf_iff, htb]
    simpa [Equiv.symm_apply_apply] using (hA (eV v)).symm
  rw [← hset, leftSetOf_card_eq_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [htb p]

private theorem sum_right_indicator_eq_card {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V)
    (hn : 2 * n_V ≤ N) (Q : Fin N → Bool) (B : Finset V)
    (hB : ∀ v : Fin n_V, eV.symm v ∈ B ↔ Q ⟨n_V + v.val, by omega⟩ = true) :
    ((List.finRange N).map fun p ↦
      if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && Q p then 1 else 0).sum = B.card := by
  let bits : Fin N → List ℕ := fun p ↦ packBits 1 1 fun _ ↦ Q p
  have htb : ∀ p, testPackedBit 1 (bits p) 0 = Q p := fun p ↦
    testPackedBit_packBits (by decide) (fun _ ↦ Q p) ⟨0, by decide⟩
  have hset : rightSetOf eV hn 1 bits 0 = B := by
    ext v
    rw [mem_rightSetOf_iff, htb]
    simpa [Equiv.symm_apply_apply] using (hB (eV v)).symm
  rw [← hset, rightSetOf_card_eq_sum]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [htb p]

end PrivateHelpers

section StageDE

/-- Exact round count of Stage DE (`mpcPhaseStageDE`). -/
@[expose] def stageDERounds (H D_key k : ℕ) : ℕ :=
  k * (D_key * (H + H + 1) + (H + H) + 1) + (H + H)

/-- Formula for `stageDERounds`. -/
theorem stageDERounds_eq (H D_key k : ℕ) :
    stageDERounds H D_key k = k * (D_key * (H + H + 1) + (H + H) + 1) + (H + H) :=
  rfl

/-- Stages D & E of one Algorithm 2 MPC phase: `k`-step bounded graph exponentiation
(`mpcGraphExp`) followed by local `t`-step peeling simulation (`localAliveAt`), global cardinality
reduction (`mpcTreeAllReduce`), and early-stop `PhaseMachineState` update (`firstEarlyStep`). -/
noncomputable def mpcPhaseStageDE {N S : ℕ}
    (H B D_key n_V K_z b t d_cap M_cap k n_param : ℕ)
    (ε : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) :
    MPCProtocol N S (stageDERounds H D_key k) (Fin N → List ℕ) :=
  let stageD := mpcGraphExp (N := N) (S := S) H B D_key (2 * n_V) K_z M_cap t d_cap k
  let prepE : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let dec := graphExpStateCodec.decode raw
      let carryC := dec.1
      let balls := dec.2
      let cs := decWordLists carryC
      let st := phaseStateCodec.decode (cs.getD 0 [])
      let D := DOf (st.bsCarry.getD 0 0)
      let frzBits := cs.getD 1 []
      let aliveAt : Fin K_z → ℕ → Bool := fun g r ↦
        let act := testPackedBit b st.activeBits g.val
        let frz := testPackedBit b frzBits g.val
        let kS := D / (2 * zOf g)
        let kT := D * zOf g / 2
        let thrL := ⌈sampleProb n_param ε kS * kS⌉₊
        let thrR := ⌈sampleProb n_param ε kT * kT⌉₊
        frz || (act && localAliveAt n_V thrL thrR (balls.getD g.val []) r p.val)
      let aliveMasks : List (List ℕ) :=
        (List.finRange (t + 1)).map fun r ↦ packBits K_z b fun g ↦ aliveAt g r.val
      let carryE := encWordLists [carryC, encWordLists aliveMasks]
      let vecE : Fin (4 * K_z * (t + 1)) → ℕ := fun j ↦
        let K := K_z * (t + 1)
        let slot := j.val / K
        let rem := j.val % K
        let gVal := rem / (t + 1)
        let rVal := rem % (t + 1)
        if hg : gVal < K_z then
          let g : Fin K_z := ⟨gVal, hg⟩
          if slot = 0 then
            if p.val < n_V && aliveAt g rVal then 1 else 0
          else if slot = 1 then
            if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && aliveAt g rVal then 1 else 0
          else if slot = 2 then
            if p.val < n_V && decide (rVal < t) && aliveAt g rVal && !aliveAt g (rVal + 1)
            then 1 else 0
          else
            if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && decide (rVal < t) &&
                aliveAt g rVal && !aliveAt g (rVal + 1)
            then 1 else 0
        else 0
      encPair carryE ((vecAddMonoid (4 * K_z * (t + 1))).codec.encode vecE)
  let redE := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid (4 * K_z * (t + 1))) H B
  let finE : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let carryE := xs.getD 0 []
      let tot := (vecAddMonoid (4 * K_z * (t + 1))).codec.decode (xs.getD 1 [])
      let csE := decWordLists carryE
      let carryC := csE.getD 0 []
      let aliveMasks := decWordLists (csE.getD 1 [])
      let csC := decWordLists carryC
      let st := phaseStateCodec.decode (csC.getD 0 [])
      let frzEarlyBits := csC.getD 2 []
      let f1Cards := csC.getD 3 []
      let f2Cards := csC.getD 4 []
      let earlyCond : Fin K_z → ℕ → Bool := fun g r ↦
        if hr : r < t then
          let K := K_z * (t + 1)
          let sC : ℝ := (tot ⟨0 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let tC : ℝ := (tot ⟨1 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let aC : ℝ := (tot ⟨2 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let bC : ℝ := (tot ⟨3 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let f1R : ℝ := (f1Cards.getD g.val 0 : ℝ)
          let f2R : ℝ := (f2Cards.getD g.val 0 : ℝ)
          let prop :=
            (sC ≥ (zOf g) ^ 2 * tC ∧ aC ≤ ε / (1 + ε) * sC - f1R) ∨
            (sC ≤ (zOf g) ^ 2 * tC ∧ bC ≤ ε / (1 + ε) * tC - f2R)
          let _ := Classical.propDecidable prop
          decide prop
        else false
      let newActiveBit : Fin K_z → Bool := fun g ↦
        if testPackedBit b frzEarlyBits g.val then
          testPackedBit b st.activeBits g.val
        else
          match (List.range t).find? (earlyCond g) with
          | some r => testPackedBit b (aliveMasks.getD r []) g.val
          | none => testPackedBit b (aliveMasks.getD t []) g.val
      let retEarly : Fin K_z → Bool := fun g ↦
        testPackedBit b frzEarlyBits g.val || ((List.range t).find? (earlyCond g)).isSome
      let newPotFoundBit : Fin K_z → Bool := fun g ↦
        testPackedBit b st.potFoundBits g.val || retEarly g
      let newPotActiveBit : Fin K_z → Bool := fun g ↦
        if testPackedBit b st.potFoundBits g.val then
          testPackedBit b st.potActiveBits g.val
        else if retEarly g then newActiveBit g else false
      phaseStateCodec.encode
        ⟨st.bsCarry, st.edges, packBits K_z b newActiveBit,
          packBits K_z b newPotActiveBit, packBits K_z b newPotFoundBit⟩
  (((stageD.seq prepE).seq redE).seq finE).castRounds (by dsimp only [stageDERounds]; omega)

/-- Full specification of `mpcPhaseStageDE`: unconditional `ValidOn`, exact preservation of
`bsCarry` and `edges`, uniform bitmask width `K_z / b + 1`, and exact `PhaseStateMatches`
simulation of `algMPCPhaseStateStep` on any guess `g₀` with faithful initial balls. -/
theorem mpcPhaseStageDE_spec {V : Type*} [DecidableEq V]
    {N S H B D_key n_V E_cap K_z b t d_cap M_cap k n_param W_ext : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hKz : 1 ≤ K_z) (hb : 1 ≤ b) (hM : 1 ≤ M_cap)
    (hkey_D : 2 * K_z * (2 * n_V) ≤ B ^ D_key)
    (ht_rad : t ≤ 2 ^ k - 1) (hball_cap : (d_cap + 1) ^ (2 ^ k - 1) ≤ M_cap)
    (eV : V ≃ Fin n_V) (G : Digraph V) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (curIdx : ℕ) (st : Fin N → PhaseMachineState) (out : Fin N → StageABOut)
    (initBalls : Fin N → List (List BallEntry))
    (hidx : ∀ p, (st p).bsCarry.getD 0 0 = curIdx)
    (hbs : ∀ p, (st p).bsCarry.length ≤ W_ext)
    (he_len : ∀ p, (st p).edges.length ≤ E_cap)
    (ha_len : ∀ p, (st p).activeBits.length ≤ K_z / b + 1)
    (hp_len : ∀ p, (st p).potActiveBits.length ≤ K_z / b + 1)
    (hf_len : ∀ p, (st p).potFoundBits.length ≤ K_z / b + 1)
    (hout_raw : ∀ p, (out p).phaseRaw = phaseStateCodec.encode (st p))
    (hout_len : ∀ p, (out p).frzBits.length = K_z / b + 1 ∧
      (out p).frzEarlyBits.length = K_z / b + 1 ∧
      (out p).f1Cards.length = K_z ∧ (out p).f2Cards.length = K_z)
    (hballs_len : ∀ p, (initBalls p).length ≤ K_z)
    (hballs_ok : ∀ p, ∀ bl ∈ initBalls p, bl.length ≤ M_cap ∧
      ∀ e ∈ bl, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap)
    (hout_frz : ∀ g : Fin K_z,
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
        mpcFrozenEarlyCond S_g T_g F₁ F₂ (zOf g) α))
    (hS_D1 :
      let W_mask := K_z / b + 1
      let W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
      let W_carryC := W_phase + 2 * W_mask + 2 * K_z + 5
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      let W_st := W_carryC + 1 + K_z * (W_ball + 1)
      let R_cap := K_z * (M_cap + 1)
      let W_payD := max 3 (W_ball + 1)
      W_st + 2 + R_cap * (W_payD + W_ball + 6) +
        (3 + H * B) * max (B + 1) (W_ball + 4) ≤ S)
    (hS_D2 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      B * (2 * max B (W_ball + 3) + 2) ≤ S)
    (hS_D3 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      K_z * (M_cap + 1) * (max 3 (W_ball + 1) + 3) ≤ S)
    (hS_E1 :
      let W_mask := K_z / b + 1
      let W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
      let W_carryC := W_phase + 2 * W_mask + 2 * K_z + 5
      let W_carryE := W_carryC + (t + 1) * (W_mask + 1) + 2
      W_carryE + 2 + (3 + H * B) * (4 * K_z * (t + 1) + 1) ≤ S)
    (hS_E2 : B * (2 * max B (4 * K_z * (t + 1)) + 2) ≤ S) :
    let W_mask := K_z / b + 1
    let carryC := fun p ↦ encWordLists
      [(out p).phaseRaw, (out p).frzBits, (out p).frzEarlyBits, (out p).f1Cards, (out p).f2Cards]
    let input := fun p ↦ graphExpStateCodec.encode (carryC p, initBalls p)
    let P := mpcPhaseStageDE (N := N) (S := S) H B D_key n_V K_z b t d_cap M_cap k n_param
      ε DOf zOf
    P.ValidOn input ∧
    ∃ stNext : Fin N → PhaseMachineState,
      (∀ p, P.finalState input p = phaseStateCodec.encode (stNext p)) ∧
      (∀ p, (stNext p).bsCarry = (st p).bsCarry ∧ (stNext p).edges = (st p).edges) ∧
      (∀ p, (stNext p).activeBits.length = W_mask ∧ (stNext p).potActiveBits.length = W_mask ∧
        (stNext p).potFoundBits.length = W_mask) ∧
      ∀ (g₀ : Fin K_z) (ms : MPCPhaseState V) (G₁ G₂ : ℕ → Digraph V),
        PhaseStateMatches eV hn_V b st g₀.val ms →
        (let F₁ := frozenLeft G ms.curS ms.curT (DOf curIdx / (2 * zOf g₀)) α
         let F₂ := frozenRight G ms.curS ms.curT (DOf curIdx * zOf g₀ / 2) α
         ∃ trueEntry : Fin (2 * n_V) → BallEntry,
           (∀ x, (trueEntry x).vid = x.val ∧ (trueEntry x).frozenCounts.length ≤ t ∧
             (trueEntry x).adj.length ≤ d_cap ∧ ∀ y ∈ (trueEntry x).adj, y.1 < 2 * n_V) ∧
           (∀ x, ((trueEntry x).adj.map Prod.fst).Nodup) ∧
           (∀ x : Fin (2 * n_V),
             (initBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩).getD g₀.val [] = [trueEntry x]) ∧
           (∀ u : Fin n_V,
             let uV := eV.symm u
             let y : Fin (2 * n_V) := ⟨u.val, by omega⟩
             uV ∈ ms.curS \ F₁ →
               (∀ r < t, (trueEntry y).frozenCounts.getD r 0 = degLeft (G₁ r) F₂ uV) ∧
               (∀ w msk, (w, msk) ∈ (trueEntry y).adj →
                 ∃ v : Fin n_V, w = n_V + v.val ∧ eV.symm v ∈ ms.curT \ F₂ ∧
                   ∀ r < t, msk.testBit r = true ↔ (G₁ r).Adj uV (eV.symm v)) ∧
               (∀ v : Fin n_V, eV.symm v ∈ ms.curT \ F₂ → (∃ r < t, (G₁ r).Adj uV (eV.symm v)) →
                 ∃ msk, (n_V + v.val, msk) ∈ (trueEntry y).adj)) ∧
           (∀ v : Fin n_V,
             let vV := eV.symm v
             let y : Fin (2 * n_V) := ⟨n_V + v.val, by omega⟩
             vV ∈ ms.curT \ F₂ →
               (∀ r < t, (trueEntry y).frozenCounts.getD r 0 = degRight (G₂ r) F₁ vV) ∧
               (∀ w msk, (w, msk) ∈ (trueEntry y).adj →
                 ∃ u : Fin n_V, w = u.val ∧ eV.symm u ∈ ms.curS \ F₁ ∧
                   ∀ r < t, msk.testBit r = true ↔ (G₂ r).Adj (eV.symm u) vV) ∧
               (∀ u : Fin n_V, eV.symm u ∈ ms.curS \ F₁ → (∃ r < t, (G₂ r).Adj (eV.symm u) vV) →
                 ∃ msk, (u.val, msk) ∈ (trueEntry y).adj))) →
        PhaseStateMatches eV hn_V b stNext g₀.val
          (algMPCPhaseStateStep G n_param t ε (DOf curIdx) (zOf g₀) α G₁ G₂ ms) := by
  classical
  intro W_mask carryC input P
  set D := DOf curIdx
  set W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
  set W_carryC := W_phase + 2 * W_mask + 2 * K_z + 5
  set W_carryE := W_carryC + (t + 1) * (W_mask + 1) + 2
  set W_vecE := 4 * K_z * (t + 1)
  have hraw_le : ∀ p, (out p).phaseRaw.length ≤ W_phase := fun p ↦ by
    rw [hout_raw p]
    exact phaseStateCodec_length_le W_ext E_cap W_mask (st p) (hbs p) (he_len p) (ha_len p)
      (hp_len p) (hf_len p)
  have hcarryC_le : ∀ p, (carryC p).length ≤ W_carryC := fun p ↦ by
    dsimp only [carryC]
    rw [encWordLists_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hraw_le p; have := hout_len p; omega
  -- Stage D: `mpcGraphExp`
  let stageD := mpcGraphExp (N := N) (S := S) H B D_key (2 * n_V) K_z M_cap t d_cap k
  obtain ⟨hD_valid, finalBalls, hD_fin, _, _, hD_reach⟩ :=
    mpcGraphExp_spec (N := N) (S := S) hH hB hN hn_V hKz hM hkey_D
      carryC initBalls hcarryC_le hballs_len hballs_ok hS_D1 hS_D2 hS_D3
  set stD : Fin N → List ℕ := fun p ↦ graphExpStateCodec.encode (carryC p, finalBalls p)
  have hD_eq : stageD.finalState input = stD := funext hD_fin
  -- Stage E1: `prepE`
  set aliveAt : Fin N → Fin K_z → ℕ → Bool := fun p g r ↦
    let act := testPackedBit b (st p).activeBits g.val
    let frz := testPackedBit b (out p).frzBits g.val
    let kS := D / (2 * zOf g)
    let kT := D * zOf g / 2
    let thrL := ⌈sampleProb n_param ε kS * kS⌉₊
    let thrR := ⌈sampleProb n_param ε kT * kT⌉₊
    frz || (act && localAliveAt n_V thrL thrR ((finalBalls p).getD g.val []) r p.val)
  set aliveMasks : Fin N → List (List ℕ) := fun p ↦
    (List.finRange (t + 1)).map fun r ↦ packBits K_z b fun g ↦ aliveAt p g r.val
  set carryE : Fin N → List ℕ := fun p ↦ encWordLists [carryC p, encWordLists (aliveMasks p)]
  set vecE : Fin N → Fin W_vecE → ℕ := fun p j ↦
    let K := K_z * (t + 1)
    let slot := j.val / K
    let rem := j.val % K
    let gVal := rem / (t + 1)
    let rVal := rem % (t + 1)
    if hg : gVal < K_z then
      let g : Fin K_z := ⟨gVal, hg⟩
      if slot = 0 then
        if p.val < n_V && aliveAt p g rVal then 1 else 0
      else if slot = 1 then
        if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && aliveAt p g rVal then 1 else 0
      else if slot = 2 then
        if p.val < n_V && decide (rVal < t) && aliveAt p g rVal && !aliveAt p g (rVal + 1)
        then 1 else 0
      else
        if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && decide (rVal < t) &&
            aliveAt p g rVal && !aliveAt p g (rVal + 1)
        then 1 else 0
    else 0
  let prepE : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let dec := graphExpStateCodec.decode raw
      let cC := dec.1
      let balls := dec.2
      let cs := decWordLists cC
      let s := phaseStateCodec.decode (cs.getD 0 [])
      let Dp := DOf (s.bsCarry.getD 0 0)
      let fB := cs.getD 1 []
      let al : Fin K_z → ℕ → Bool := fun g r ↦
        let act := testPackedBit b s.activeBits g.val
        let frz := testPackedBit b fB g.val
        let kS := Dp / (2 * zOf g)
        let kT := Dp * zOf g / 2
        let thrL := ⌈sampleProb n_param ε kS * kS⌉₊
        let thrR := ⌈sampleProb n_param ε kT * kT⌉₊
        frz || (act && localAliveAt n_V thrL thrR (balls.getD g.val []) r p.val)
      let am : List (List ℕ) :=
        (List.finRange (t + 1)).map fun r ↦ packBits K_z b fun g ↦ al g r.val
      let cE := encWordLists [cC, encWordLists am]
      let vE : Fin W_vecE → ℕ := fun j ↦
        let K := K_z * (t + 1)
        let slot := j.val / K
        let rem := j.val % K
        let gVal := rem / (t + 1)
        let rVal := rem % (t + 1)
        if hg : gVal < K_z then
          let g : Fin K_z := ⟨gVal, hg⟩
          if slot = 0 then
            if p.val < n_V && al g rVal then 1 else 0
          else if slot = 1 then
            if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && al g rVal then 1 else 0
          else if slot = 2 then
            if p.val < n_V && decide (rVal < t) && al g rVal && !al g (rVal + 1) then 1 else 0
          else
            if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && decide (rVal < t) &&
                al g rVal && !al g (rVal + 1)
            then 1 else 0
        else 0
      encPair cE ((vecAddMonoid W_vecE).codec.encode vE)
  have hcarryE_le : ∀ p, (carryE p).length ≤ W_carryE := fun p ↦ by
    dsimp only [carryE]
    rw [encWordLists_length]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ham : (encWordLists (aliveMasks p)).length ≤ (t + 1) * (W_mask + 1) := by
      have hlen : (aliveMasks p).length ≤ t + 1 := by simp [aliveMasks]
      have hmem : ∀ w ∈ aliveMasks p, w.length ≤ W_mask := by
        intro w hw; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
        exact (packBits_length K_z b _).le
      exact encWordLists_length_le_mul (t + 1) W_mask (aliveMasks p) hlen hmem
    have := hcarryC_le p; omega
  set stE0 : Fin N → List ℕ := fun p ↦
    encPair (carryE p) ((vecAddMonoid W_vecE).codec.encode (vecE p))
  have hprepE_st : prepE.finalState stD = stE0 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [prepE, stD, stE0, carryE, aliveMasks, carryC, vecE, aliveAt, D]
    rw [graphExpStateCodec.left_inv, decWordLists_encWordLists]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, hout_raw p, phaseStateCodec.left_inv]
    have hidx_p : (st p).bsCarry[0]?.getD 0 = curIdx := by
      rw [← List.getD_eq_getElem?_getD]; exact hidx p
    rw [hidx_p]
  have hS_E1' : W_carryE + 2 + (3 + H * B) * (W_vecE + 1) ≤ S := hS_E1
  have hprepE_valid : prepE.ValidOn stD := by
    apply MPCProtocol.localStep_validOn _ _ fun p ↦ by
      rw [← hD_eq]; exact hD_valid.finalState_le p
    intro p
    have hst := congrFun hprepE_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; dsimp only [stE0]
    rw [encPair_length]
    have h1 := hcarryE_le p
    have h2 := (vecAddMonoid W_vecE).width_le (vecE p)
    have h3 : W_vecE + 1 ≤ (3 + H * B) * (W_vecE + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Stage E2: `redE` (`mpcTreeAllReduce`)
  let redE := mpcTreeAllReduce (N := N) (S := S) (vecAddMonoid W_vecE) H B
  have hredE_spec := mpcTreeAllReduce_correct_and_valid (N := N) (S := S) (vecAddMonoid W_vecE)
    hH hB hN carryE vecE hcarryE_le (by omega)
    ((Nat.mul_le_mul_left B (by omega)).trans hS_E2)
  set totE : Fin W_vecE → ℕ := blockFold (vecAddMonoid W_vecE) vecE 0 N
  set stE1 : Fin N → List ℕ := fun p ↦
    encWordLists [carryE p, (vecAddMonoid W_vecE).codec.encode totE,
      (vecAddMonoid W_vecE).codec.encode (blockFold (vecAddMonoid W_vecE) vecE 0 p.val)]
  have hredE_eq : redE.finalState stE0 = stE1 := funext hredE_spec.2
  -- Stage E3: `finE`
  set earlyCondOf : Fin N → Fin K_z → ℕ → Bool := fun p g r ↦
    if hr : r < t then
      let K := K_z * (t + 1)
      let sC : ℝ := (totE ⟨0 * K + g.val * (t + 1) + r,
        phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
      let tC : ℝ := (totE ⟨1 * K + g.val * (t + 1) + r,
        phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
      let aC : ℝ := (totE ⟨2 * K + g.val * (t + 1) + r,
        phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
      let bC : ℝ := (totE ⟨3 * K + g.val * (t + 1) + r,
        phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
      let f1R : ℝ := ((out p).f1Cards.getD g.val 0 : ℝ)
      let f2R : ℝ := ((out p).f2Cards.getD g.val 0 : ℝ)
      let prop :=
        (sC ≥ (zOf g) ^ 2 * tC ∧ aC ≤ ε / (1 + ε) * sC - f1R) ∨
        (sC ≤ (zOf g) ^ 2 * tC ∧ bC ≤ ε / (1 + ε) * tC - f2R)
      let _ := Classical.propDecidable prop
      decide prop
    else false
  set newActiveOf : Fin N → Fin K_z → Bool := fun p g ↦
    if testPackedBit b (out p).frzEarlyBits g.val then
      testPackedBit b (st p).activeBits g.val
    else
      match (List.range t).find? (earlyCondOf p g) with
      | some r => testPackedBit b ((aliveMasks p).getD r []) g.val
      | none => testPackedBit b ((aliveMasks p).getD t []) g.val
  set retEarlyOf : Fin N → Fin K_z → Bool := fun p g ↦
    testPackedBit b (out p).frzEarlyBits g.val || ((List.range t).find? (earlyCondOf p g)).isSome
  set newPotFoundOf : Fin N → Fin K_z → Bool := fun p g ↦
    testPackedBit b (st p).potFoundBits g.val || retEarlyOf p g
  set newPotActiveOf : Fin N → Fin K_z → Bool := fun p g ↦
    if testPackedBit b (st p).potFoundBits g.val then
      testPackedBit b (st p).potActiveBits g.val
    else if retEarlyOf p g then newActiveOf p g else false
  set stNext : Fin N → PhaseMachineState := fun p ↦
    ⟨(st p).bsCarry, (st p).edges, packBits K_z b (newActiveOf p),
      packBits K_z b (newPotActiveOf p), packBits K_z b (newPotFoundOf p)⟩
  let finE : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let xs := decWordLists raw
      let cE := xs.getD 0 []
      let tot := (vecAddMonoid W_vecE).codec.decode (xs.getD 1 [])
      let csE := decWordLists cE
      let cC := csE.getD 0 []
      let am := decWordLists (csE.getD 1 [])
      let csC := decWordLists cC
      let s := phaseStateCodec.decode (csC.getD 0 [])
      let frzE := csC.getD 2 []
      let f1C := csC.getD 3 []
      let f2C := csC.getD 4 []
      let ec : Fin K_z → ℕ → Bool := fun g r ↦
        if hr : r < t then
          let K := K_z * (t + 1)
          let sC : ℝ := (tot ⟨0 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let tC : ℝ := (tot ⟨1 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let aC : ℝ := (tot ⟨2 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let bC : ℝ := (tot ⟨3 * K + g.val * (t + 1) + r,
            phaseIdx_lt (by decide) g.isLt (by omega)⟩ : ℝ)
          let f1R : ℝ := (f1C.getD g.val 0 : ℝ)
          let f2R : ℝ := (f2C.getD g.val 0 : ℝ)
          let prop :=
            (sC ≥ (zOf g) ^ 2 * tC ∧ aC ≤ ε / (1 + ε) * sC - f1R) ∨
            (sC ≤ (zOf g) ^ 2 * tC ∧ bC ≤ ε / (1 + ε) * tC - f2R)
          let _ := Classical.propDecidable prop
          decide prop
        else false
      let nAct : Fin K_z → Bool := fun g ↦
        if testPackedBit b frzE g.val then testPackedBit b s.activeBits g.val
        else
          match (List.range t).find? (ec g) with
          | some r => testPackedBit b (am.getD r []) g.val
          | none => testPackedBit b (am.getD t []) g.val
      let rE : Fin K_z → Bool := fun g ↦
        testPackedBit b frzE g.val || ((List.range t).find? (ec g)).isSome
      let nPF : Fin K_z → Bool := fun g ↦ testPackedBit b s.potFoundBits g.val || rE g
      let nPA : Fin K_z → Bool := fun g ↦
        if testPackedBit b s.potFoundBits g.val then testPackedBit b s.potActiveBits g.val
        else if rE g then nAct g else false
      phaseStateCodec.encode ⟨s.bsCarry, s.edges, packBits K_z b nAct,
        packBits K_z b nPA, packBits K_z b nPF⟩
  have hfinE_st : ∀ p, finE.finalState stE1 p = phaseStateCodec.encode (stNext p) := by
    intro p; rw [MPCProtocol.localStep_finalState]
    dsimp only [finE, stE1, carryE, carryC, stNext, newActiveOf, newPotActiveOf, newPotFoundOf,
      retEarlyOf, earlyCondOf]
    rw [decWordLists_encWordLists]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, (vecAddMonoid W_vecE).codec.left_inv, decWordLists_encWordLists,
      hout_raw p, phaseStateCodec.left_inv]
  have hstNext_len : ∀ p, (stNext p).activeBits.length = W_mask ∧
      (stNext p).potActiveBits.length = W_mask ∧ (stNext p).potFoundBits.length = W_mask :=
    fun _ ↦ ⟨packBits_length K_z b _, packBits_length K_z b _, packBits_length K_z b _⟩
  have hfinE_valid : finE.ValidOn stE1 := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ by
      rw [← hredE_eq]; exact hredE_spec.1.finalState_le p)
    intro p
    have hst := hfinE_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]
    have h1 := phaseStateCodec_length_le W_ext E_cap W_mask (stNext p)
      (hbs p) (he_len p) (hstNext_len p).1.le (hstNext_len p).2.1.le (hstNext_len p).2.2.le
    dsimp only [W_carryE, W_carryC, W_phase] at hS_E1 h1 ⊢
    omega
  -- Assemble validity and state!
  have hP_eq : P = (((stageD.seq prepE).seq redE).seq finE).castRounds
      (by dsimp only [stageDERounds]; omega) := rfl
  refine ⟨?_, stNext, ?_, fun _ ↦ ⟨rfl, rfl⟩, hstNext_len, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn hD_valid
        rw [hD_eq]; exact hprepE_valid
      · rw [MPCProtocol.seq_finalState, hD_eq, hprepE_st]; exact hredE_spec.1
    · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hD_eq, hprepE_st, hredE_eq]
      exact hfinE_valid
  · intro p
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hD_eq, hprepE_st, hredE_eq]
    exact hfinE_st p
  -- Exact `PhaseStateMatches` for any guess `g₀` with faithful initial balls!
  · intro g₀ ms G₁ G₂ hmatch hballs_faith
    obtain ⟨hS_eq, hT_eq, hPF_eq, hPA_eq⟩ := hmatch
    set kS := D / (2 * zOf g₀)
    set kT := D * zOf g₀ / 2
    set p₁ := sampleProb n_param ε kS
    set p₂ := sampleProb n_param ε kT
    set F₁ := frozenLeft G ms.curS ms.curT kS α
    set F₂ := frozenRight G ms.curS ms.curT kT α
    have hF₁_sub : F₁ ⊆ ms.curS := fun u hu ↦ (mem_frozenLeft.mp hu).1
    have hF₂_sub : F₂ ⊆ ms.curT := fun v hv ↦ (mem_frozenRight.mp hv).1
    have hfrz_g₀ := hout_frz g₀
    rw [hS_eq, hT_eq] at hfrz_g₀
    obtain ⟨hfrzL_eq, hfrzR_eq, hf1_eq, hf2_eq, hfrzEarly_iff⟩ := hfrz_g₀
    obtain ⟨trueEntry, hte, hnd, hinit_g₀, hleft_spec, hright_spec⟩ := hballs_faith
    -- Factor local peeling & global reduction characterization ONCE!
    have hfb_g₀ : ∀ x : Fin (2 * n_V), ∀ e,
        e ∈ (finalBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩).getD g₀.val [] ↔
          ∃ y : Fin (2 * n_V), DepReach trueEntry (2 ^ k - 1) x y ∧ e = trueEntry y :=
      hD_reach g₀ trueEntry hte hinit_g₀ fun x ↦
        (card_depReach_le trueEntry (fun z ↦ (hte z).2.2.1) (2 ^ k - 1) x).trans hball_cap
    set unstop := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT ms.curS ms.curT
    have halive_L : ∀ (u : Fin n_V) (r : ℕ), r ≤ t →
        (aliveAt ⟨u.val, by omega⟩ g₀ r = true ↔ eV.symm u ∈ (unstop r).1) := by
      intro u r hr
      obtain ⟨hSr_sub, _, hF1_sub', _⟩ :=
        globalUnstopped_invariants hF₁_sub hF₂_sub G₁ G₂ p₁ p₂ kS kT r
      dsimp only [aliveAt]
      by_cases huF : eV.symm u ∈ F₁
      · have hfrz_t : testPackedBit b (out ⟨u.val, by omega⟩).frzBits g₀.val = true := by
          have huF' : eV.symm u ∈ leftSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val := by
            rwa [hfrzL_eq]
          rw [mem_leftSetOf_iff] at huF'
          simpa [Equiv.apply_symm_apply] using huF'
        simp only [hfrz_t, Bool.true_or, true_iff]; exact hF1_sub' huF
      · have hfrz_f : testPackedBit b (out ⟨u.val, by omega⟩).frzBits g₀.val = false := by
          rw [Bool.eq_false_iff]; intro ht; apply huF
          rw [show F₁ = leftSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val from hfrzL_eq.symm,
            mem_leftSetOf_iff]
          simpa [Equiv.apply_symm_apply] using ht
        rw [hfrz_f, Bool.false_or]
        by_cases huS : eV.symm u ∈ ms.curS
        · have hact_t : testPackedBit b (st ⟨u.val, by omega⟩).activeBits g₀.val = true := by
            rw [← hS_eq, mem_leftSetOf_iff] at huS
            simpa [Equiv.apply_symm_apply] using huS
          rw [hact_t, Bool.true_and]
          let x : Fin (2 * n_V) := ⟨u.val, by omega⟩
          have hsim := localPeelSim_eq_global (t := t) eV hF₁_sub hF₂_sub
            G₁ G₂ p₁ p₂ kS kT trueEntry (fun z ↦ (hte z).1) hnd hleft_spec hright_spec x
            (Or.inl ⟨u.isLt, Finset.mem_sdiff.mpr ⟨huS, huF⟩⟩)
            ((finalBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩).getD g₀.val [])
            (fun e he ↦ let ⟨y, _, hy⟩ := (hfb_g₀ x e).mp he; ⟨y, hy⟩)
            (fun y hy ↦ (hfb_g₀ x _).mpr ⟨y, depReach_mono ht_rad hy, rfl⟩)
            r hr x (depReach_mono (Nat.zero_le _) (depReach_zero_iff.mpr rfl))
          simpa [x, kS, kT, p₁, p₂, unstop] using hsim.1 u.isLt
        · have hact_f : testPackedBit b (st ⟨u.val, by omega⟩).activeBits g₀.val = false := by
            rw [Bool.eq_false_iff]; intro ht; apply huS
            rw [← hS_eq, mem_leftSetOf_iff]; simpa [Equiv.apply_symm_apply] using ht
          rw [hact_f, Bool.false_and]
          exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd (hSr_sub h) huS⟩
    have halive_R : ∀ (v : Fin n_V) (r : ℕ), r ≤ t →
        (aliveAt ⟨n_V + v.val, by omega⟩ g₀ r = true ↔ eV.symm v ∈ (unstop r).2) := by
      intro v r hr
      obtain ⟨_, hTr_sub, _, hF2_sub'⟩ :=
        globalUnstopped_invariants hF₁_sub hF₂_sub G₁ G₂ p₁ p₂ kS kT r
      dsimp only [aliveAt]
      by_cases hvF : eV.symm v ∈ F₂
      · have hfrz_t : testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzBits g₀.val = true := by
          have hvF' : eV.symm v ∈ rightSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val := by
            rwa [hfrzR_eq]
          rw [mem_rightSetOf_iff] at hvF'
          simpa [Equiv.apply_symm_apply] using hvF'
        simp only [hfrz_t, Bool.true_or, true_iff]; exact hF2_sub' hvF
      · have hfrz_f : testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzBits g₀.val = false := by
          rw [Bool.eq_false_iff]; intro ht; apply hvF
          rw [show F₂ = rightSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val from hfrzR_eq.symm,
            mem_rightSetOf_iff]
          simpa [Equiv.apply_symm_apply] using ht
        rw [hfrz_f, Bool.false_or]
        by_cases hvT : eV.symm v ∈ ms.curT
        · have hact_t : testPackedBit b (st ⟨n_V + v.val, by omega⟩).activeBits g₀.val = true := by
            rw [← hT_eq, mem_rightSetOf_iff] at hvT
            simpa [Equiv.apply_symm_apply] using hvT
          rw [hact_t, Bool.true_and]
          let x : Fin (2 * n_V) := ⟨n_V + v.val, by omega⟩
          have hsim := localPeelSim_eq_global (t := t) eV hF₁_sub hF₂_sub
            G₁ G₂ p₁ p₂ kS kT trueEntry (fun z ↦ (hte z).1) hnd hleft_spec hright_spec x
            (Or.inr ⟨Nat.le_add_right n_V v.val, by
              simpa [x, show n_V + v.val - n_V = v.val by omega] using
                Finset.mem_sdiff.mpr ⟨hvT, hvF⟩⟩)
            ((finalBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_V⟩).getD g₀.val [])
            (fun e he ↦ let ⟨y, _, hy⟩ := (hfb_g₀ x e).mp he; ⟨y, hy⟩)
            (fun y hy ↦ (hfb_g₀ x _).mpr ⟨y, depReach_mono ht_rad hy, rfl⟩)
            r hr x (depReach_mono (Nat.zero_le _) (depReach_zero_iff.mpr rfl))
          have hR := hsim.2 (Nat.le_add_right n_V v.val)
          simpa [x, show n_V + v.val - n_V = v.val by omega, kS, kT, p₁, p₂, unstop] using hR
        · have hact_f : testPackedBit b (st ⟨n_V + v.val, by omega⟩).activeBits g₀.val = false := by
            rw [Bool.eq_false_iff]; intro ht; apply hvT
            rw [← hT_eq, mem_rightSetOf_iff]; simpa [Equiv.apply_symm_apply] using ht
          rw [hact_f, Bool.false_and]
          exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd (hTr_sub h) hvT⟩
    have htot_eq : ∀ (r : ℕ) (hr : r < t),
        let K := K_z * (t + 1)
        totE ⟨0 * K + g₀.val * (t + 1) + r, phaseIdx_lt (by decide) g₀.isLt (by omega)⟩ =
          (unstop r).1.card ∧
        totE ⟨1 * K + g₀.val * (t + 1) + r, phaseIdx_lt (by decide) g₀.isLt (by omega)⟩ =
          (unstop r).2.card ∧
        totE ⟨2 * K + g₀.val * (t + 1) + r, phaseIdx_lt (by decide) g₀.isLt (by omega)⟩ =
          (mpcPeelLeft (G₁ r) (unstop r).1 (unstop r).2 F₁ p₁ kS).card ∧
        totE ⟨3 * K + g₀.val * (t + 1) + r, phaseIdx_lt (by decide) g₀.isLt (by omega)⟩ =
          (mpcPeelRight (G₂ r) (unstop r).1 (unstop r).2 F₂ p₂ kT).card := by
      intro r hr K
      have htot_sum : ∀ idx : Fin W_vecE,
          totE idx = ((List.finRange N).map fun p ↦ vecE p idx).sum := fun idx ↦ by
        dsimp only [totE]; rw [blockFold_eq_foldl_filter]
        have hfilt : (List.finRange N).filter (fun p ↦ decide (0 ≤ p.val ∧ p.val < N)) =
            List.finRange N :=
          List.filter_eq_self.mpr fun p _ ↦ decide_eq_true ⟨Nat.zero_le _, p.isLt⟩
        rw [hfilt, ← List.foldl_map, vecAddMonoid_foldl, List.map_map]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htot_sum]
        obtain ⟨hd0, hd1, hd2⟩ :=
          phaseIdx_div_mod (K_z := K_z) (t := t) (slot := 0) g₀.isLt (Nat.lt_succ_of_lt hr)
        have hm : ((List.finRange N).map fun p ↦
            vecE p ⟨0 * K + g₀.val * (t + 1) + r,
              phaseIdx_lt (by decide) g₀.isLt (by omega)⟩) =
            (List.finRange N).map fun p ↦ if p.val < n_V && aliveAt p g₀ r then 1 else 0 := by
          apply List.map_congr_left; intro p _; dsimp only [vecE]
          rw [hd0, hd1, hd2, dite_eq_left g₀.isLt]; rfl
        rw [hm]
        exact sum_left_indicator_eq_card eV hn_V (fun p ↦ aliveAt p g₀ r) (unstop r).1
          fun u ↦ (halive_L u r hr.le).symm
      · rw [htot_sum]
        obtain ⟨hd0, hd1, hd2⟩ :=
          phaseIdx_div_mod (K_z := K_z) (t := t) (slot := 1) g₀.isLt (Nat.lt_succ_of_lt hr)
        have hm : ((List.finRange N).map fun p ↦
            vecE p ⟨1 * K + g₀.val * (t + 1) + r,
              phaseIdx_lt (by decide) g₀.isLt (by omega)⟩) =
            (List.finRange N).map fun p ↦
              if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && aliveAt p g₀ r then 1 else 0 := by
          apply List.map_congr_left; intro p _; dsimp only [vecE]
          rw [hd0, hd1, hd2, dite_eq_left g₀.isLt]; rfl
        rw [hm]
        exact sum_right_indicator_eq_card eV hn_V (fun p ↦ aliveAt p g₀ r) (unstop r).2
          fun v ↦ (halive_R v r hr.le).symm
      · rw [htot_sum]
        obtain ⟨hd0, hd1, hd2⟩ :=
          phaseIdx_div_mod (K_z := K_z) (t := t) (slot := 2) g₀.isLt (Nat.lt_succ_of_lt hr)
        have hm : ((List.finRange N).map fun p ↦
            vecE p ⟨2 * K + g₀.val * (t + 1) + r,
              phaseIdx_lt (by decide) g₀.isLt (by omega)⟩) =
            (List.finRange N).map fun p ↦
              if p.val < n_V && (aliveAt p g₀ r && !aliveAt p g₀ (r + 1)) then 1 else 0 := by
          apply List.map_congr_left; intro p _; dsimp only [vecE]
          rw [hd0, hd1, hd2, dite_eq_left g₀.isLt]
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true,
            decide_eq_true hr, Bool.and_true, Bool.and_assoc]
        rw [hm]
        apply sum_left_indicator_eq_card eV hn_V
          (fun p ↦ aliveAt p g₀ r && !aliveAt p g₀ (r + 1))
          (mpcPeelLeft (G₁ r) (unstop r).1 (unstop r).2 F₁ p₁ kS)
        intro u; rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          halive_L u r hr.le, halive_L u (r + 1) hr]
        have hstep_S : (unstop (r + 1)).1 =
            (unstop r).1 \ mpcPeelLeft (G₁ r) (unstop r).1 (unstop r).2 F₁ p₁ kS :=
          congrArg Prod.fst (globalUnstopped_succ F₁ F₂ G₁ G₂ p₁ p₂ kS kT ms.curS ms.curT r)
        rw [hstep_S, Finset.mem_sdiff]
        exact ⟨fun hA ↦ ⟨(mem_mpcPeelLeft.mp hA).1, fun h ↦ h.2 hA⟩,
          fun ⟨huS, hnot⟩ ↦ by by_contra hnotA; exact hnot ⟨huS, hnotA⟩⟩
      · rw [htot_sum]
        obtain ⟨hd0, hd1, hd2⟩ :=
          phaseIdx_div_mod (K_z := K_z) (t := t) (slot := 3) g₀.isLt (Nat.lt_succ_of_lt hr)
        have hm : ((List.finRange N).map fun p ↦
            vecE p ⟨3 * K + g₀.val * (t + 1) + r,
              phaseIdx_lt (by decide) g₀.isLt (by omega)⟩) =
            (List.finRange N).map fun p ↦
              if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) &&
                (aliveAt p g₀ r && !aliveAt p g₀ (r + 1)) then 1 else 0 := by
          apply List.map_congr_left; intro p _; dsimp only [vecE]
          rw [hd0, hd1, hd2, dite_eq_left g₀.isLt]
          simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, ite_false, decide_eq_true hr, Bool.and_true,
            Bool.and_assoc]
        rw [hm]
        apply sum_right_indicator_eq_card eV hn_V
          (fun p ↦ aliveAt p g₀ r && !aliveAt p g₀ (r + 1))
          (mpcPeelRight (G₂ r) (unstop r).1 (unstop r).2 F₂ p₂ kT)
        intro v; rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          halive_R v r hr.le, halive_R v (r + 1) hr]
        have hstep_T : (unstop (r + 1)).2 =
            (unstop r).2 \ mpcPeelRight (G₂ r) (unstop r).1 (unstop r).2 F₂ p₂ kT :=
          congrArg Prod.snd (globalUnstopped_succ F₁ F₂ G₁ G₂ p₁ p₂ kS kT ms.curS ms.curT r)
        rw [hstep_T, Finset.mem_sdiff]
        exact ⟨fun hB ↦ ⟨(mem_mpcPeelRight.mp hB).1, fun h ↦ h.2 hB⟩,
          fun ⟨hvT, hnot⟩ ↦ by by_contra hnotB; exact hnot ⟨hvT, hnotB⟩⟩
    have hiter_eq : ∀ p : Fin N,
        algMPCIterDet F₁ F₂ G₁ G₂ ε D (zOf g₀) p₁ p₂ t ⟨ms.curS, ms.curT, false⟩ =
          match (List.range t).find? (earlyCondOf p g₀) with
          | some r => ⟨(unstop r).1, (unstop r).2, true⟩
          | none => ⟨(unstop t).1, (unstop t).2, false⟩ := fun p ↦
      range_find?_eq_algMPCIterDet ms.curS ms.curT F₁ F₂ G₁ G₂ ε D (zOf g₀) p₁ p₂
        (earlyCondOf p g₀) t fun r hr ↦ by
          dsimp only [earlyCondOf]; rw [dite_eq_left hr]
          obtain ⟨h1, h2, h3, h4⟩ := htot_eq r hr
          rw [h1, h2, h3, h4, hf1_eq p, hf2_eq p, @decide_eq_true_eq _ (Classical.propDecidable _),
            mpcStepEarlyCond_iff]
    have ham_get : ∀ (p : Fin N) (r : ℕ), r ≤ t →
        testPackedBit b ((aliveMasks p).getD r []) g₀.val = aliveAt p g₀ r := by
      intro p r hr
      dsimp only [aliveMasks]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp; omega)]
      simp [testPackedBit_packBits hb _ g₀]
    set res := algMPCPhaseDet G ms.curS ms.curT n_param t ε D (zOf g₀) α G₁ G₂
    have hret : ∀ p, retEarlyOf p g₀ = res.returnedEarly := by
      intro p
      by_cases hfe : mpcFrozenEarlyCond ms.curS ms.curT F₁ F₂ (zOf g₀) α
      · have ht : testPackedBit b (out p).frzEarlyBits g₀.val = true := (hfrzEarly_iff p).mpr hfe
        dsimp only [retEarlyOf, res, algMPCPhaseDet]
        rw [ht, ite_eq_left hfe]; simp
      · have hf : testPackedBit b (out p).frzEarlyBits g₀.val = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hfe ((hfrzEarly_iff p).mp ht)
        have hdet : res = match (List.range t).find? (earlyCondOf p g₀) with
            | some r => ⟨(unstop r).1, (unstop r).2, true⟩
            | none => ⟨(unstop t).1, (unstop t).2, false⟩ := by
          dsimp only [res, algMPCPhaseDet]; rw [ite_eq_right hfe]; exact hiter_eq p
        dsimp only [retEarlyOf]
        rw [hf, Bool.false_or, hdet]
        cases (List.range t).find? (earlyCondOf p g₀) <;> rfl
    have hactL : ∀ u : Fin n_V,
        newActiveOf ⟨u.val, by omega⟩ g₀ = true ↔ eV.symm u ∈ res.left := by
      intro u
      by_cases hfe : mpcFrozenEarlyCond ms.curS ms.curT F₁ F₂ (zOf g₀) α
      · have ht : testPackedBit b (out ⟨u.val, by omega⟩).frzEarlyBits g₀.val = true :=
          (hfrzEarly_iff _).mpr hfe
        dsimp only [newActiveOf, res, algMPCPhaseDet]
        rw [ht, ite_eq_left rfl, ite_eq_left hfe, ← hS_eq, mem_leftSetOf_iff]
        simp [Equiv.apply_symm_apply]
      · have hf : testPackedBit b (out ⟨u.val, by omega⟩).frzEarlyBits g₀.val = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hfe ((hfrzEarly_iff _).mp ht)
        have hdet : res = match (List.range t).find? (earlyCondOf ⟨u.val, by omega⟩ g₀) with
            | some r => ⟨(unstop r).1, (unstop r).2, true⟩
            | none => ⟨(unstop t).1, (unstop t).2, false⟩ := by
          dsimp only [res, algMPCPhaseDet]; rw [ite_eq_right hfe]
          exact hiter_eq ⟨u.val, by omega⟩
        dsimp only [newActiveOf]; rw [hf, ite_eq_right Bool.false_ne_true, hdet]
        cases hopt : (List.range t).find? (earlyCondOf ⟨u.val, by omega⟩ g₀) with
        | some r =>
          dsimp only
          have hr_lt : r < t := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
          rw [ham_get _ r hr_lt.le]; exact halive_L u r hr_lt.le
        | none =>
          dsimp only
          rw [ham_get _ t le_rfl]; exact halive_L u t le_rfl
    have hactR : ∀ v : Fin n_V,
        newActiveOf ⟨n_V + v.val, by omega⟩ g₀ = true ↔ eV.symm v ∈ res.right := by
      intro v
      by_cases hfe : mpcFrozenEarlyCond ms.curS ms.curT F₁ F₂ (zOf g₀) α
      · have ht : testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzEarlyBits g₀.val = true :=
          (hfrzEarly_iff _).mpr hfe
        dsimp only [newActiveOf, res, algMPCPhaseDet]
        rw [ht, ite_eq_left rfl, ite_eq_left hfe, ← hT_eq, mem_rightSetOf_iff]
        simp [Equiv.apply_symm_apply]
      · have hf : testPackedBit b (out ⟨n_V + v.val, by omega⟩).frzEarlyBits g₀.val = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hfe ((hfrzEarly_iff _).mp ht)
        have hdet : res = match (List.range t).find? (earlyCondOf ⟨n_V + v.val, by omega⟩ g₀) with
            | some r => ⟨(unstop r).1, (unstop r).2, true⟩
            | none => ⟨(unstop t).1, (unstop t).2, false⟩ := by
          dsimp only [res, algMPCPhaseDet]; rw [ite_eq_right hfe]
          exact hiter_eq ⟨n_V + v.val, by omega⟩
        dsimp only [newActiveOf]; rw [hf, ite_eq_right Bool.false_ne_true, hdet]
        cases hopt : (List.range t).find? (earlyCondOf ⟨n_V + v.val, by omega⟩ g₀) with
        | some r =>
          dsimp only
          have hr_lt : r < t := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
          rw [ham_get _ r hr_lt.le]; exact halive_R v r hr_lt.le
        | none =>
          dsimp only
          rw [ham_get _ t le_rfl]; exact halive_R v t le_rfl
    have hnewL : leftSetOf eV hn_V b (fun p ↦ (stNext p).activeBits) g₀.val = res.left := by
      ext u; rw [mem_leftSetOf_iff]
      dsimp only [stNext]; rw [testPackedBit_packBits hb _ g₀]
      simpa [Equiv.symm_apply_apply] using hactL (eV u)
    have hnewR : rightSetOf eV hn_V b (fun p ↦ (stNext p).activeBits) g₀.val = res.right := by
      ext v; rw [mem_rightSetOf_iff]
      dsimp only [stNext]; rw [testPackedBit_packBits hb _ g₀]
      simpa [Equiv.symm_apply_apply] using hactR (eV v)
    refine ⟨hnewL, hnewR, ?_, ?_⟩
    · intro p
      dsimp only [stNext, algMPCPhaseStateStep, newPotFoundOf]
      rw [testPackedBit_packBits hb _ g₀, hPF_eq p, hret p]
      cases hpot : ms.potential with
      | some q => simp
      | none => cases res.returnedEarly <;> simp
    · intro pS pT hpot_next
      dsimp only [algMPCPhaseStateStep] at hpot_next
      cases hpot : ms.potential with
      | some q =>
        rw [hpot] at hpot_next
        simp only [Option.some.injEq] at hpot_next
        subst hpot_next
        have hPA_old := hPA_eq pS pT hpot
        constructor
        · rw [← hPA_old.1]; ext u; rw [mem_leftSetOf_iff, mem_leftSetOf_iff]
          dsimp only [stNext, newPotActiveOf]
          rw [testPackedBit_packBits hb _ g₀, hPF_eq, hpot]; simp
        · rw [← hPA_old.2]; ext v; rw [mem_rightSetOf_iff, mem_rightSetOf_iff]
          dsimp only [stNext, newPotActiveOf]
          rw [testPackedBit_packBits hb _ g₀, hPF_eq, hpot]; simp
      | none =>
        rw [hpot] at hpot_next
        by_cases hre : res.returnedEarly = true
        · rw [hre] at hpot_next
          simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hpot_next
          rw [← hpot_next.1, ← hpot_next.2]
          constructor
          · rw [← hnewL]; ext u; rw [mem_leftSetOf_iff, mem_leftSetOf_iff]
            dsimp only [stNext, newPotActiveOf]
            rw [testPackedBit_packBits hb _ g₀, testPackedBit_packBits hb _ g₀,
              hPF_eq, hpot, hret, hre]; simp
          · rw [← hnewR]; ext v; rw [mem_rightSetOf_iff, mem_rightSetOf_iff]
            dsimp only [stNext, newPotActiveOf]
            rw [testPackedBit_packBits hb _ g₀, testPackedBit_packBits hb _ g₀,
              hPF_eq, hpot, hret, hre]; simp
        · have hre' : res.returnedEarly = false := Bool.eq_false_iff.mpr hre
          rw [hre'] at hpot_next; simp at hpot_next

end StageDE

section FullAndIteratedPhases

/-- Exact round count of one full Algorithm 2 MPC phase (`mpcSinglePhase`). -/
@[expose] def singlePhaseRounds (H D_key k : ℕ) : ℕ :=
  stageABRounds H D_key + (D_key * (H + H + 1) + (H + H + 1)) + stageDERounds H D_key k

/-- Formula for `singlePhaseRounds`. -/
theorem singlePhaseRounds_eq (H D_key k : ℕ) :
    singlePhaseRounds H D_key k =
      stageABRounds H D_key + (D_key * (H + H + 1) + (H + H + 1)) + stageDERounds H D_key k :=
  rfl

/-- Full single Algorithm 2 MPC phase (`Stages AB + C + DE`) for density index
`curIdx = bsCarry.getD 0 0` and `K_z` ratio guesses `zOf : Fin K_z → ℝ` in parallel. -/
noncomputable def mpcSinglePhase {N S : ℕ} (hN_pos : 0 < N)
    (H B D_key n_V E_cap K_z b t d_cap M_cap k n_param : ℕ) (hd_cap : 1 ≤ d_cap)
    (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) (coins : ℕ → PhaseCoins n_V K_z t) :
    MPCProtocol N S (singlePhaseRounds H D_key k) (Fin N → List ℕ) :=
  let sAB := mpcPhaseStageAB (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b α DOf zOf
  let sC := mpcPhaseStageC (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap hd_cap coins
  let sDE := mpcPhaseStageDE (N := N) (S := S) H B D_key n_V K_z b t d_cap M_cap k n_param
    ε DOf zOf
  (sAB.seq sC).seq sDE

/-- Combined memory-capacity predicate for `mpcSinglePhase` and `mpcIterPhases`. -/
@[expose] def PhaseMemoryOK (S H B E_cap K_z b t d_cap M_cap W_ext : ℕ) : Prop :=
  let W_mask := K_z / b + 1
  let W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
  let W_carryC := W_phase + 2 * W_mask + 2 * K_z + 5
  let W_ab := W_phase + 4 * (E_cap * (W_mask + 1)) + 2 * W_mask + 2 * K_z + 9
  let W_big := W_phase + 4 * (E_cap * (W_mask + 1)) + 8 * W_mask + 2 * K_z + 30
  let R_max := 2 * E_cap + 1
  let W_payAB := max 3 (W_mask + 1)
  let W_init := K_z * (t + 2 * d_cap + 3)
  let W_payC := 4 * W_mask + 8
  let W_ball := M_cap * (t + 2 * d_cap + 3)
  let W_st := W_carryC + 1 + K_z * (W_ball + 1)
  let R_cap := K_z * (M_cap + 1)
  let W_payD := max 3 (W_ball + 1)
  let W_carryE := W_carryC + (t + 1) * (W_mask + 1) + 2
  -- Stage AB
  (W_big + 4 * E_cap + R_max * (W_payAB + W_mask + 6) +
    (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) ≤ S) ∧
  (B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2) ≤ S) ∧
  (K_z + 2 + R_max * (W_payAB + 3) ≤ S) ∧
  (max (K_z + 2) (K_z * (W_mask + 1) + 2) ≤ S) ∧
  -- Stage C
  (W_ab + W_carryC + 2 + R_max * (W_payC + 2) +
    (3 + H * B) * max (B + 1) (2 * W_init + 5) +
    K_z * (M_cap * (t + 2 * d_cap + 3) + 1) ≤ S) ∧
  (B * (2 * max B (2 * W_init + 4) + 2) ≤ S) ∧
  (W_init + 2 + R_max * (W_payC + 3) ≤ S) ∧
  (max (W_init + 2) (W_init * (W_payC + 1) + 2) ≤ S) ∧
  -- Stage D
  (W_st + 2 + R_cap * (W_payD + W_ball + 6) +
    (3 + H * B) * max (B + 1) (W_ball + 4) ≤ S) ∧
  (B * (2 * max B (W_ball + 3) + 2) ≤ S) ∧
  (R_cap * (W_payD + 3) ≤ S) ∧
  -- Stage E
  (W_carryE + 2 + (3 + H * B) * (4 * K_z * (t + 1) + 1) ≤ S) ∧
  (B * (2 * max B (4 * K_z * (t + 1)) + 2) ≤ S)

/-- Constructor for `PhaseMemoryOK` from the 13 stage-level capacity inequalities. -/
theorem phaseMemoryOK_intro {S H B E_cap K_z b t d_cap M_cap W_ext : ℕ} :
    let W_mask := K_z / b + 1
    let W_phase := W_ext + 2 * E_cap + 3 * W_mask + 5
    let W_carryC := W_phase + 2 * W_mask + 2 * K_z + 5
    let W_ab := W_phase + 4 * (E_cap * (W_mask + 1)) + 2 * W_mask + 2 * K_z + 9
    let W_big := W_phase + 4 * (E_cap * (W_mask + 1)) + 8 * W_mask + 2 * K_z + 30
    let R_max := 2 * E_cap + 1
    let W_payAB := max 3 (W_mask + 1)
    let W_init := K_z * (t + 2 * d_cap + 3)
    let W_payC := 4 * W_mask + 8
    let W_ball := M_cap * (t + 2 * d_cap + 3)
    let W_st := W_carryC + 1 + K_z * (W_ball + 1)
    let R_cap := K_z * (M_cap + 1)
    let W_payD := max 3 (W_ball + 1)
    let W_carryE := W_carryC + (t + 1) * (W_mask + 1) + 2
    (W_big + 4 * E_cap + R_max * (W_payAB + W_mask + 6) +
      (3 + H * B) * max (B + 1) (max (4 * K_z + 1) (2 * K_z + 5)) ≤ S) →
    (B * (2 * max B (max (4 * K_z) (max (2 * K_z + 4) (W_mask + 3))) + 2) ≤ S) →
    (K_z + 2 + R_max * (W_payAB + 3) ≤ S) →
    (max (K_z + 2) (K_z * (W_mask + 1) + 2) ≤ S) →
    (W_ab + W_carryC + 2 + R_max * (W_payC + 2) +
      (3 + H * B) * max (B + 1) (2 * W_init + 5) +
      K_z * (M_cap * (t + 2 * d_cap + 3) + 1) ≤ S) →
    (B * (2 * max B (2 * W_init + 4) + 2) ≤ S) →
    (W_init + 2 + R_max * (W_payC + 3) ≤ S) →
    (max (W_init + 2) (W_init * (W_payC + 1) + 2) ≤ S) →
    (W_st + 2 + R_cap * (W_payD + W_ball + 6) +
      (3 + H * B) * max (B + 1) (W_ball + 4) ≤ S) →
    (B * (2 * max B (W_ball + 3) + 2) ≤ S) →
    (R_cap * (W_payD + 3) ≤ S) →
    (W_carryE + 2 + (3 + H * B) * (4 * K_z * (t + 1) + 1) ≤ S) →
    (B * (2 * max B (4 * K_z * (t + 1)) + 2) ≤ S) →
    PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap W_ext :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ↦
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- Full specification of `mpcSinglePhase`: unconditional `ValidOn`, exact preservation of
`bsCarry` and `edges`, and exact `PhaseStateMatches` simulation of `algMPCPhaseStateStep` on any
guess `g₀` satisfying `PhaseGoodMaxDeg`. -/
theorem mpcSinglePhase_spec {V : Type*} [DecidableEq V]
    {N S H B D_key n_V E_cap K_z b t d_cap M_cap k n_param W_ext : ℕ}
    (hN_pos : 0 < N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hKz : 1 ≤ K_z) (hb : 1 ≤ b) (hd_cap : 1 ≤ d_cap) (hM : 1 ≤ M_cap)
    (hkey_D : 2 * K_z * (2 * n_V) ≤ B ^ D_key)
    (ht_rad : t ≤ 2 ^ k - 1) (hball_cap : (d_cap + 1) ^ (2 ^ k - 1) ≤ M_cap)
    (eV : V ≃ Fin n_V) (G : Digraph V) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (curIdx : ℕ) (st : Fin N → PhaseMachineState) (coins : ℕ → PhaseCoins n_V K_z t)
    (hidx : ∀ p, (st p).bsCarry.getD 0 0 = curIdx)
    (hrep : EdgePartitionRep eV G fun p ↦ (st p).edges)
    (hbs : ∀ p, (st p).bsCarry.length ≤ W_ext)
    (he_len : ∀ p, (st p).edges.length ≤ E_cap)
    (ha_len : ∀ p, (st p).activeBits.length ≤ K_z / b + 1)
    (hp_len : ∀ p, (st p).potActiveBits.length ≤ K_z / b + 1)
    (hf_len : ∀ p, (st p).potFoundBits.length ≤ K_z / b + 1)
    (hmem : PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap W_ext) :
    let W_mask := K_z / b + 1
    let input := fun p ↦ phaseStateCodec.encode (st p)
    let P := mpcSinglePhase (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap
      k n_param hd_cap ε α DOf zOf coins
    P.ValidOn input ∧
    ∃ stNext : Fin N → PhaseMachineState,
      (∀ p, P.finalState input p = phaseStateCodec.encode (stNext p)) ∧
      (∀ p, (stNext p).bsCarry = (st p).bsCarry ∧ (stNext p).edges = (st p).edges) ∧
      (∀ p, (stNext p).activeBits.length = W_mask ∧ (stNext p).potActiveBits.length = W_mask ∧
        (stNext p).potFoundBits.length = W_mask) ∧
      ∀ (g₀ : Fin K_z) (ms : MPCPhaseState V),
        PhaseStateMatches eV hn_V b st g₀.val ms →
        (let F₁ := frozenLeft G ms.curS ms.curT (DOf curIdx / (2 * zOf g₀)) α
         let F₂ := frozenRight G ms.curS ms.curT (DOf curIdx * zOf g₀ / 2) α
         PhaseGoodMaxDeg eV ms.curS ms.curT F₁ F₂
           (fun s ↦ sampledByCoins eV G (coins curIdx g₀ s).1)
           (fun s ↦ sampledByCoins eV G (coins curIdx g₀ s).2) d_cap) →
        let G₁ : ℕ → Digraph V := fun s ↦
          if hs : s < t then sampledByCoins eV G (coins curIdx g₀ ⟨s, hs⟩).1 else G
        let G₂ : ℕ → Digraph V := fun s ↦
          if hs : s < t then sampledByCoins eV G (coins curIdx g₀ ⟨s, hs⟩).2 else G
        PhaseStateMatches eV hn_V b stNext g₀.val
          (algMPCPhaseStateStep G n_param t ε (DOf curIdx) (zOf g₀) α G₁ G₂ ms) := by
  intro W_mask input P
  have hkey_4 : 4 * n_V ≤ B ^ D_key := by
    have h1 : 4 * n_V ≤ 2 * K_z * (2 * n_V) := by
      have : 2 * 1 * (2 * n_V) ≤ 2 * K_z * (2 * n_V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hKz)
      omega
    exact h1.trans hkey_D
  obtain ⟨hAB1, hAB2, hAB3, hAB4, hC1, hC2, hC3, hC4, hD1, hD2, hD3, hE1, hE2⟩ := hmem
  let sAB := mpcPhaseStageAB (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b α DOf zOf
  let sC := mpcPhaseStageC (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap hd_cap coins
  let sDE := mpcPhaseStageDE (N := N) (S := S) H B D_key n_V K_z b t d_cap M_cap k n_param
    ε DOf zOf
  obtain ⟨hAB_val, out, hAB_fin, hout_raw, hout_len,
      hout_aL, hout_aR, hout_fL, hout_fR, hout_frz⟩ :=
    mpcPhaseStageAB_spec (N := N) (S := S) hN_pos hH hB hN hn_V hKz hb hkey_4
      eV G α DOf zOf curIdx st hidx hrep hbs he_len ha_len hp_len hf_len hAB1 hAB2 hAB3 hAB4
  obtain ⟨hC_val, _, initBalls, hC_fin, hballs_len, hballs_ok, hC_faith⟩ :=
    mpcPhaseStageC_spec (N := N) (S := S) hN_pos hH hB hN hn_V hKz hd_cap hM hkey_4
      eV G st out coins curIdx hidx hrep hbs he_len ha_len hp_len hf_len
      hout_raw hout_len hout_aL hout_aR hout_fL hout_fR hC1 hC2 hC3 hC4
  obtain ⟨hDE_val, stNext, hDE_fin, hnext_pres, hnext_len, hDE_faith⟩ :=
    mpcPhaseStageDE_spec (N := N) (S := S) (n_param := n_param) hH hB hN hn_V hKz hb hM hkey_D
      ht_rad hball_cap eV G ε α DOf zOf curIdx st out initBalls hidx hbs he_len ha_len hp_len
      hf_len hout_raw hout_len hballs_len hballs_ok hout_frz hD1 hD2 hD3 hE1 hE2
  have hP_eq : P = (sAB.seq sC).seq sDE := rfl
  refine ⟨?_, stNext, ?_, hnext_pres, hnext_len, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn hAB_val
      rw [funext hAB_fin]; exact hC_val
    · rw [MPCProtocol.seq_finalState, funext hAB_fin, funext hC_fin]; exact hDE_val
  · intro p
    have hfin : P.finalState input = ((sAB.seq sC).seq sDE).finalState input := rfl
    rw [hfin, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, funext hAB_fin,
      funext hC_fin]
    exact hDE_fin p
  · intro g₀ ms hmatch hgood G₁ G₂
    apply hDE_faith g₀ ms G₁ G₂ hmatch
    have hF₁_eq : leftSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val =
        frozenLeft G ms.curS ms.curT (DOf curIdx / (2 * zOf g₀)) α := by
      have := (hout_frz g₀).1; rwa [hmatch.1, hmatch.2.1] at this
    have hF₂_eq : rightSetOf eV hn_V b (fun p ↦ (out p).frzBits) g₀.val =
        frozenRight G ms.curS ms.curT (DOf curIdx * zOf g₀ / 2) α := by
      have := (hout_frz g₀).2.1; rwa [hmatch.1, hmatch.2.1] at this
    have hcf := hC_faith g₀
    rw [hmatch.1, hmatch.2.1, hF₁_eq, hF₂_eq] at hcf
    exact hcf (fun u hu ↦ (mem_frozenLeft.mp hu).1) (fun v hv ↦ (mem_frozenRight.mp hv).1) hgood

/-- `R_ph` sequential Algorithm 2 MPC phases via `MPCProtocol.iter`. -/
noncomputable def mpcIterPhases {N S : ℕ} (hN_pos : 0 < N)
    (H B D_key n_V E_cap K_z b t d_cap M_cap k n_param R_ph : ℕ) (hd_cap : 1 ≤ d_cap)
    (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (coinsSeq : Fin R_ph → ℕ → PhaseCoins n_V K_z t) :
    MPCProtocol N S (R_ph * singlePhaseRounds H D_key k) (Fin N → List ℕ) :=
  MPCProtocol.iter R_ph fun ph ↦
    mpcSinglePhase (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap k n_param
      hd_cap ε α DOf zOf (coinsSeq ph)

/-- Full specification of `mpcIterPhases`: unconditional `ValidOn`, exact preservation of
`bsCarry` and `edges`, and exact `PhaseStateMatches` simulation of `algMPCIterPhasesDet` on any
guess `g₀` satisfying `PhaseGoodAllPhases`. -/
theorem mpcIterPhases_spec {V : Type*} [DecidableEq V]
    {N S H B D_key n_V E_cap K_z b t d_cap M_cap k n_param R_ph W_ext : ℕ}
    (hN_pos : 0 < N) (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hKz : 1 ≤ K_z) (hb : 1 ≤ b) (hd_cap : 1 ≤ d_cap) (hM : 1 ≤ M_cap)
    (hkey_D : 2 * K_z * (2 * n_V) ≤ B ^ D_key)
    (ht_rad : t ≤ 2 ^ k - 1) (hball_cap : (d_cap + 1) ^ (2 ^ k - 1) ≤ M_cap)
    (eV : V ≃ Fin n_V) (G : Digraph V) (ε α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (curIdx : ℕ) (st₀ : Fin N → PhaseMachineState)
    (coinsSeq : Fin R_ph → ℕ → PhaseCoins n_V K_z t)
    (hidx : ∀ p, (st₀ p).bsCarry.getD 0 0 = curIdx)
    (hrep : EdgePartitionRep eV G fun p ↦ (st₀ p).edges)
    (hbs : ∀ p, (st₀ p).bsCarry.length ≤ W_ext)
    (he_len : ∀ p, (st₀ p).edges.length ≤ E_cap)
    (ha_len : ∀ p, (st₀ p).activeBits.length ≤ K_z / b + 1)
    (hp_len : ∀ p, (st₀ p).potActiveBits.length ≤ K_z / b + 1)
    (hf_len : ∀ p, (st₀ p).potFoundBits.length ≤ K_z / b + 1)
    (hmem : PhaseMemoryOK S H B E_cap K_z b t d_cap M_cap W_ext) :
    let W_mask := K_z / b + 1
    let input := fun p ↦ phaseStateCodec.encode (st₀ p)
    let P := mpcIterPhases (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap
      k n_param R_ph hd_cap ε α DOf zOf coinsSeq
    P.ValidOn input ∧
    ∃ stEnd : Fin N → PhaseMachineState,
      (∀ p, P.finalState input p = phaseStateCodec.encode (stEnd p)) ∧
      (∀ p, (stEnd p).bsCarry = (st₀ p).bsCarry ∧ (stEnd p).edges = (st₀ p).edges) ∧
      (∀ p, (stEnd p).activeBits.length ≤ W_mask ∧ (stEnd p).potActiveBits.length ≤ W_mask ∧
        (stEnd p).potFoundBits.length ≤ W_mask) ∧
      ∀ (g₀ : Fin K_z) (ms₀ : MPCPhaseState V),
        PhaseStateMatches eV hn_V b st₀ g₀.val ms₀ →
        PhaseGoodAllPhases eV G n_param ε (DOf curIdx) α zOf g₀ d_cap R_ph
          (fun ph ↦ coinsSeq ph curIdx) ms₀ →
        PhaseStateMatches eV hn_V b stEnd g₀.val
          (algMPCIterPhasesDet eV G n_param ε (DOf curIdx) α zOf g₀ R_ph
            (fun ph ↦ coinsSeq ph curIdx) ms₀) := by
  intro W_mask input P
  set phaseP : Fin R_ph → MPCProtocol N S (singlePhaseRounds H D_key k) (Fin N → List ℕ) :=
    fun ph ↦ mpcSinglePhase (N := N) (S := S) hN_pos H B D_key n_V E_cap K_z b t d_cap M_cap
      k n_param hd_cap ε α DOf zOf (coinsSeq ph)
  have hinv : ∀ (r : ℕ) (hr : r ≤ R_ph),
      ∃ cur : Fin N → PhaseMachineState,
        (∀ p, (List.finRange r).foldl
          (fun raw i ↦ (phaseP ⟨i.val, lt_of_lt_of_le i.isLt hr⟩).finalState raw) input p =
          phaseStateCodec.encode (cur p)) ∧
        (∀ p, (cur p).bsCarry = (st₀ p).bsCarry ∧ (cur p).edges = (st₀ p).edges) ∧
        (∀ p, (cur p).activeBits.length ≤ W_mask ∧ (cur p).potActiveBits.length ≤ W_mask ∧
          (cur p).potFoundBits.length ≤ W_mask) ∧
        ∀ (g₀ : Fin K_z) (ms₀ : MPCPhaseState V),
          PhaseStateMatches eV hn_V b st₀ g₀.val ms₀ →
          PhaseGoodAllPhases eV G n_param ε (DOf curIdx) α zOf g₀ d_cap r
            (fun j ↦ coinsSeq ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ curIdx) ms₀ →
          PhaseStateMatches eV hn_V b cur g₀.val
            (algMPCIterPhasesDet eV G n_param ε (DOf curIdx) α zOf g₀ r
              (fun j ↦ coinsSeq ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ curIdx) ms₀) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨st₀, fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩,
        fun p ↦ ⟨ha_len p, hp_len p, hf_len p⟩, fun _ _ hm _ ↦ hm⟩
    | succ r ih =>
      intro hr
      obtain ⟨cur, hfold, hpres, hlen, hmatch⟩ := ih (Nat.le_of_succ_le hr)
      have hidx_cur : ∀ p, (cur p).bsCarry.getD 0 0 = curIdx := fun p ↦ by
        rw [(hpres p).1]; exact hidx p
      have hrep_cur : EdgePartitionRep eV G fun p ↦ (cur p).edges := by
        have heq : (fun p ↦ (cur p).edges) = fun p ↦ (st₀ p).edges := funext fun p ↦ (hpres p).2
        rwa [heq]
      have hbs_cur : ∀ p, (cur p).bsCarry.length ≤ W_ext := fun p ↦ by
        rw [(hpres p).1]; exact hbs p
      have he_cur : ∀ p, (cur p).edges.length ≤ E_cap := fun p ↦ by
        rw [(hpres p).2]; exact he_len p
      obtain ⟨_, next, hnext_fin, hnext_pres, hnext_len, hnext_faith⟩ :=
        mpcSinglePhase_spec (N := N) (S := S) (n_param := n_param) hN_pos hH hB hN hn_V hKz hb
          hd_cap hM hkey_D ht_rad hball_cap eV G ε α DOf zOf curIdx cur (coinsSeq ⟨r, hr⟩)
          hidx_cur hrep_cur hbs_cur he_cur (fun p ↦ (hlen p).1) (fun p ↦ (hlen p).2.1)
          (fun p ↦ (hlen p).2.2) hmem
      refine ⟨next, ?_, fun p ↦ ⟨(hnext_pres p).1.trans (hpres p).1,
          (hnext_pres p).2.trans (hpres p).2⟩,
        fun p ↦ ⟨(hnext_len p).1.le, (hnext_len p).2.1.le, (hnext_len p).2.2.le⟩, ?_⟩
      · intro p
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        have hprev : (List.finRange r).foldl
            (fun raw i ↦ (phaseP ⟨i.castSucc.val,
              lt_of_lt_of_le i.castSucc.isLt hr⟩).finalState raw) input =
            fun q ↦ phaseStateCodec.encode (cur q) := funext hfold
        rw [hprev]
        exact hnext_fin p
      · intro g₀ ms₀ hm₀ hgood
        obtain ⟨hgood_pref, hgood_last⟩ := hgood
        exact hnext_faith g₀ _ (hmatch g₀ ms₀ hm₀ hgood_pref) hgood_last
  have hvalid : P.ValidOn input := by
    apply MPCProtocol.iter_validOn R_ph phaseP input fun p ↦ by
      have h1 := phaseStateCodec_length_le W_ext E_cap W_mask (st₀ p) (hbs p) (he_len p)
        (ha_len p) (hp_len p) (hf_len p)
      have hAB1 := hmem.1
      dsimp only [input]
      dsimp only [W_mask] at h1
      omega
    intro ph
    obtain ⟨cur, hfold, hpres, hlen, _⟩ := hinv ph.val ph.isLt.le
    have hprev : (List.finRange ph.val).foldl
        (fun raw i ↦ (phaseP ⟨i.val, lt_of_lt_of_le i.isLt ph.isLt.le⟩).finalState raw) input =
        fun q ↦ phaseStateCodec.encode (cur q) := funext hfold
    have hfold_cast : (List.finRange ph.val).foldl
        (fun raw i ↦ (phaseP ⟨i.val, Nat.lt_trans i.isLt ph.isLt⟩).finalState raw) input =
        fun q ↦ phaseStateCodec.encode (cur q) := hprev
    rw [hfold_cast]
    have hrep_cur : EdgePartitionRep eV G fun p ↦ (cur p).edges := by
      have heq : (fun p ↦ (cur p).edges) = fun p ↦ (st₀ p).edges := funext fun p ↦ (hpres p).2
      rwa [heq]
    exact (mpcSinglePhase_spec (N := N) (S := S) (n_param := n_param) hN_pos hH hB hN hn_V hKz hb
      hd_cap hM hkey_D ht_rad hball_cap eV G ε α DOf zOf curIdx cur (coinsSeq ph)
      (fun p ↦ by rw [(hpres p).1]; exact hidx p) hrep_cur
      (fun p ↦ by rw [(hpres p).1]; exact hbs p) (fun p ↦ by rw [(hpres p).2]; exact he_len p)
      (fun p ↦ (hlen p).1) (fun p ↦ (hlen p).2.1) (fun p ↦ (hlen p).2.2) hmem).1
  obtain ⟨stEnd, hfoldR, hpresR, hlenR, hmatchR⟩ := hinv R_ph le_rfl
  refine ⟨hvalid, stEnd, ?_, hpresR, hlenR, hmatchR⟩
  intro p
  dsimp only [P, mpcIterPhases]
  rw [MPCProtocol.iter_finalState]
  exact hfoldR p

end FullAndIteratedPhases

end Papers.arxiv_2509_21729

end
