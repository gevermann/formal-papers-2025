module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Eren Arpaci, Raouf Boutaba, Florian
   Kerschbaum, "Over-Threshold Multiparty Private Set Intersection for Collaborative Network
   Intrusion Detection", arXiv:2510.12045, https://arxiv.org/abs/2510.12045. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import Papers.arxiv_2510_12045.Defs
import CslibFrontier.Probability.PMF.Uniform

/-!
# MPC Protocol Instantiation for `N = 3, t = 3, M = 2` (`arXiv:2510.12045`)

This module constructs the concrete `N = 3, t = 3, M = 2` counterexample profiles (`aggInputOverlap`
and `aggInputDisjoint`), proves that they yield identical ideal outputs under
$\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$ (`func:otmpsi`, `main.tex:203-239`), instantiates
both the single-insertion (`main.tex:304-321`) and double-insertion (Appendix A.2,
`main.tex:736-740`) protocols as genuine `Cslib.Crypto.Protocols.MPC.Protocol` objects for any
number `k : ℕ` of key holders (`k = 0` non-interactive, `k ≥ 1` collusion-safe), and proves exact
marginalization of the `L`-table real execution onto sub-table `0`.
-/

public section

namespace Papers.arxiv_2510_12045

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.MPC
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete `N = 3, t = 3, M = 2` Input Profiles & Ideal Output Equality -/

/-- Aggregator party index `3` inside `Fin (k + 1 + 3)`. -/
@[expose] def aggParty (k : ℕ) : Fin (k + 1 + 3) := ⟨3, by omega⟩

/-- Embedding of the `3` participants `{0, 1, 2}` into `Fin (k + 1 + 3)` (excluding Aggregator
`3` and any `k` key holders). -/
@[expose] def participantEmb3 (k : ℕ) : Fin 3 ↪ Fin (k + 1 + 3) where
  toFun i := ⟨i.val, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Participant sets for the overlapping under-threshold profile (`aggInputOverlap`):
`S_0 = {0, 1}`, `S_1 = {0, 1}`, `S_2 = {0, 2}`. Element `1` is shared by `2 < 3` parties. -/
@[expose] def aggSetsOverlap : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 1}
  | ⟨2, _⟩ => {0, 2}

/-- Participant sets for the disjoint under-threshold profile (`aggInputDisjoint`):
`S_0 = {0, 1}`, `S_1 = {0, 3}`, `S_2 = {0, 2}`. All non-`0` elements are distinct. -/
@[expose] def aggSetsDisjoint : Fin 3 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 3}
  | ⟨2, _⟩ => {0, 2}

/-- Full MPC input tuple for `aggSetsOverlap` (`k = 0` non-interactive, `k ≥ 1` collusion-safe). -/
def aggInputOverlap (k : ℕ) : (p : Fin (k + 1 + 3)) → OTMPPSIIn (Fin 4) 3 k p :=
  fun p =>
    if h : p.val < 3 then
      cast (OTMPPSIIn_of_lt h).symm (aggSetsOverlap ⟨p.val, h⟩)
    else
      cast (OTMPPSIIn_of_ge h).symm ()

/-- Full MPC input tuple for `aggSetsDisjoint` (`k = 0` non-interactive, `k ≥ 1` collusion-safe). -/
def aggInputDisjoint (k : ℕ) : (p : Fin (k + 1 + 3)) → OTMPPSIIn (Fin 4) 3 k p :=
  fun p =>
    if h : p.val < 3 then
      cast (OTMPPSIIn_of_lt h).symm (aggSetsDisjoint ⟨p.val, h⟩)
    else
      cast (OTMPPSIIn_of_ge h).symm ()

/-- Explicit per-participant values of `aggSetsDisjoint`. -/
theorem aggSetsDisjoint_eq :
    aggSetsDisjoint 0 = {0, 1} ∧ aggSetsDisjoint 1 = {0, 3} ∧ aggSetsDisjoint 2 = {0, 2} :=
  ⟨rfl, rfl, rfl⟩

@[simp] theorem extractParticipantSets_aggInputOverlap (k : ℕ) :
    extractParticipantSets (aggInputOverlap k) = aggSetsOverlap := by
  funext i
  rw [extractParticipantSets_apply]
  simp [aggInputOverlap, i.isLt]

@[simp] theorem extractParticipantSets_aggInputDisjoint (k : ℕ) :
    extractParticipantSets (aggInputDisjoint k) = aggSetsDisjoint := by
  funext i
  rw [extractParticipantSets_apply]
  simp [aggInputDisjoint, i.isLt]

/-- Both counterexample profiles satisfy the equal-set-size condition `|S_i| = M = 2`. -/
theorem aggSets_card_eq_two :
    (∀ i : Fin 3, (aggSetsOverlap i).card = 2) ∧ (∀ i : Fin 3, (aggSetsDisjoint i).card = 2) := by
  constructor <;> intro i <;> fin_cases i <;> decide

/-- Both profiles have the exact same over-threshold intersection `I = {0}` at `t = 3`. -/
theorem overThresholdSet_aggSets :
    overThresholdSet 3 aggSetsOverlap = {0} ∧ overThresholdSet 3 aggSetsDisjoint = {0} := by
  constructor
  · ext s
    rw [mem_overThresholdSet_iff (by omega), elementMultiplicity_eq, Finset.mem_singleton]
    fin_cases s <;> decide
  · ext s
    rw [mem_overThresholdSet_iff (by omega), elementMultiplicity_eq, Finset.mem_singleton]
    fin_cases s <;> decide

/-- Both profiles have identical ideal outputs for every participant and for the Aggregator
(both as a set `B` and as a multiset `B`). -/
theorem otmppsiFunctionality_agg_eq (k : ℕ) :
    otmppsiFunctionality (Fin 4) 3 k 3 (aggInputOverlap k) =
      otmppsiFunctionality (Fin 4) 3 k 3 (aggInputDisjoint k) := by
  refine otmppsiFunctionality_eq_of_outputs ?_ ?_
  · intro i
    rw [extractParticipantSets_aggInputOverlap, extractParticipantSets_aggInputDisjoint,
      participantOutput_eq, participantOutput_eq,
      overThresholdSet_aggSets.1, overThresholdSet_aggSets.2]
    fin_cases i <;> decide
  · rw [extractParticipantSets_aggInputOverlap, extractParticipantSets_aggInputDisjoint,
      aggregatorOutputMultiset_of_singleton overThresholdSet_aggSets.1,
      aggregatorOutputMultiset_of_singleton overThresholdSet_aggSets.2]
    congr 1
    funext i
    rw [participationVector_apply, participationVector_apply]
    fin_cases i <;> decide

/-- Because the Aggregator's input `()` and ALL parties' ideal outputs are identical on
`aggInputOverlap k` and `aggInputDisjoint k`, **every** `CoalitionSimulator` `S` for `{aggParty k}`
induces the exact same ideal joint distribution on both profiles. -/
theorem idealJoint_agg_eq {k : ℕ} {spec : MultiOracleSpec} {sc : Schedule (k + 1 + 3) spec}
    {Coins : Fin (k + 1 + 3) → Type}
    (S : CoalitionSimulator sc (OTMPPSIIn (Fin 4) 3 k) Coins (OTMPPSIOut (Fin 4) 3 k)
      {aggParty k}) :
    idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputOverlap k) =
      idealJoint (otmppsiFunctionality (Fin 4) 3 k 3) {aggParty k} S (aggInputDisjoint k) := by
  have hin : ({aggParty k} : Finset (Fin (k + 1 + 3))).restrict (aggInputOverlap k) =
      ({aggParty k} : Finset (Fin (k + 1 + 3))).restrict (aggInputDisjoint k) := by
    funext ⟨p, hp⟩
    obtain rfl := Finset.mem_singleton.mp hp
    have hnot : ¬ (aggParty k).val < 3 := by simp [aggParty]
    simp [Finset.restrict, aggInputOverlap, aggInputDisjoint, hnot]
  simp only [idealJoint, hin, otmppsiFunctionality_agg_eq]

/-! ### 2. Genuine `Cslib.Crypto.Protocols.MPC.Protocol` for Non-Interactive & Collusion-Safe -/

/-- Per-party private coins: each participant `i < 3` samples independent uniform dummy shares
`Fin L → Fin 6 → ZMod q`; Aggregator `3` and key holders `≥ 4` need no private coins. -/
@[expose] def AggOTMPPSICoins (q L k : ℕ) : Fin (k + 1 + 3) → Type :=
  fun p => if p.val < 3 then Fin L → Fin 6 → ZMod q else Unit

/-- Oracle answer delivered to each participant in the single-insertion setup / OPR-SS+OPRF round:
`(h, H, shareOf_i)` across all `L` sub-tables (Aggregator is not in the oracle's party set). -/
abbrev SingleParticipantOracleAns (q R L : ℕ) : Type :=
  (Fin L → Fin 4 → Fin 6) × (Fin L → Fin 4 → Fin R) × (Fin L → Fin 4 → ZMod q)

/-- Oracle answer delivered to each participant in the double-insertion setup / OPR-SS+OPRF round:
`(h, h', H, shareOf_i)` across all `L` sub-tables. -/
abbrev DoubleParticipantOracleAns (q R L : ℕ) : Type :=
  (Fin L → Fin 4 → Fin 6) × (Fin L → Fin 4 → Fin 6) ×
    (Fin L → Fin 4 → Fin R) × (Fin L → Fin 4 → ZMod q)

/-- `MultiOracleSpec` for the single-insertion hash/share generation phase (`main.tex:304-321`). -/
@[expose, reducible] def aggSingleOracleSpec (q R L : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := 3
  Query _ _ := Unit
  Answer _ _ := SingleParticipantOracleAns q R L

/-- `MultiOracleSpec` for the double-insertion hash/share generation phase (Appendix A.2). -/
@[expose, reducible] def aggDoubleOracleSpec (q R L : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := 3
  Query _ _ := Unit
  Answer _ _ := DoubleParticipantOracleAns q R L

/-- Synchronous MPC schedule for the `N = 3, t = 3, M = 2` protocol (`main.tex:306-318`):
1. Setup / OPR-SS+OPRF oracle round among participants `{0, 1, 2}` (excluding Aggregator `3`),
2. Each participant `0, 1, 2` sends its `Shares` table (`Fin L → Fin 6 → ZMod q`) to Aggregator `3`,
3. Aggregator `3` sends valid reconstruction indexes back to participants `0, 1, 2`. -/
@[expose, reducible] def aggSchedule (spec : MultiOracleSpec) (q L k : ℕ)
    (op : spec.Op) (harity : spec.arity op = 3) : Schedule (k + 1 + 3) spec :=
  let emb : Fin (spec.arity op) ↪ Fin (k + 1 + 3) :=
    (Fin.castOrderIso harity).toEquiv.toEmbedding.trans (participantEmb3 k)
  let p0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let p1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let p2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  let agg : Fin (k + 1 + 3) := aggParty k
  [ .oracle op emb,
    .message p0 agg (Fin L → Fin 6 → ZMod q),
    .message p1 agg (Fin L → Fin 6 → ZMod q),
    .message p2 agg (Fin L → Fin 6 → ZMod q),
    .message agg p0 (Finset (Fin L × Fin 6)),
    .message agg p1 (Finset (Fin L × Fin 6)),
    .message agg p2 (Finset (Fin L × Fin 6)) ]

/-- Ideal random-hash / ideal-OPR-SS oracle world for single insertion: samples independent uniform
`h, H` and Shamir degree-2 zero-secret tail coefficients for each sub-table `y : Fin L` and
element `s : Fin 4`, returning each participant's own evaluations (`func:opr-ss`). -/
noncomputable def aggSingleIdealWorld (q R L : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q) :
    MultiOracleWorld (aggSingleOracleSpec q R L) :=
  fun () _ => do
    let h ← ProbComp.uniform (Fin L → Fin 4 → Fin 6)
    let H ← ProbComp.uniform (Fin L → Fin 4 → Fin R)
    let coeffs ← ProbComp.uniform (Fin L → Fin 4 → Fin 2 → ZMod q)
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    return fun i : Fin 3 =>
      (h, H, fun y s => Shamir.share params (coeffs y s) 0 i)

/-- Ideal random-hash / ideal-OPR-SS oracle world for double insertion (Appendix A.2). -/
noncomputable def aggDoubleIdealWorld (q R L : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q) :
    MultiOracleWorld (aggDoubleOracleSpec q R L) :=
  fun () _ => do
    let h ← ProbComp.uniform (Fin L → Fin 4 → Fin 6)
    let h' ← ProbComp.uniform (Fin L → Fin 4 → Fin 6)
    let H ← ProbComp.uniform (Fin L → Fin 4 → Fin R)
    let coeffs ← ProbComp.uniform (Fin L → Fin 4 → Fin 2 → ZMod q)
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    return fun i : Fin 3 =>
      (h, h', H, fun y s => Shamir.share params (coeffs y s) 0 i)

private def getPartSet {k : ℕ} (i : Fin 3)
    (x : OTMPPSIIn (Fin 4) 3 k ⟨i.val, by omega⟩) : Finset (Fin 4) :=
  cast (OTMPPSIIn_of_lt i.isLt) x

private def getPartDummy {q L k : ℕ} (i : Fin 3)
    (c : AggOTMPPSICoins q L k ⟨i.val, by omega⟩) : Fin L → Fin 6 → ZMod q :=
  cast (by simp [AggOTMPPSICoins, i.isLt]) c

/-- Step-5 output matching for participant `i` on single insertion (`main.tex:317`): matches the
received valid `(y, b)` indexes back to elements in `S`. -/
private def matchValidIndexesSingle {R L : ℕ} (h : Fin L → Fin 4 → Fin 6)
    (H : Fin L → Fin 4 → Fin R) (S : Finset (Fin 4))
    (validIdx : Finset (Fin L × Fin 6)) : Finset (Fin 4) :=
  S.filter fun s => ∃ p ∈ validIdx, pickBinElement (h p.1) (H p.1) S p.2 = some s

/-- Step-5 output matching for participant `i` on double insertion (`main.tex:317, 736-740`). -/
private def matchValidIndexesDouble {R L : ℕ} (h h' : Fin L → Fin 4 → Fin 6)
    (H : Fin L → Fin 4 → Fin R) (S : Finset (Fin 4))
    (validIdx : Finset (Fin L × Fin 6)) : Finset (Fin 4) :=
  S.filter fun s => ∃ p ∈ validIdx, pickBinElementDouble (h p.1) (h' p.1) (H p.1) S p.2 = some s

/-- Step-3 Aggregator output multiset for `N = t = 3`: collects the `(true, true, true)`
participation vector for each bin `(y, b)` that reconstructs `0`. -/
private noncomputable def aggRealOutput3 {q L : ℕ} [Fact q.Prime] (hq : 3 < q)
    (T : Fin 3 → Fin L → Fin 6 → ZMod q) : Multiset (Fin 3 → Bool) :=
  let params := shamirParams q 3 3 (by omega) le_rfl hq
  let U : Finset (Fin 3) := Finset.univ
  (@Finset.filter (Fin L × Fin 6)
    (fun idx => Shamir.reconstruct params U (fun i : U => T i.1 idx.1 idx.2) = 0)
    (Classical.decPred _) (Finset.univ : Finset (Fin L × Fin 6))).val.map fun _ =>
    fun _ : Fin 3 => true

/-- Tail schedule of `aggSchedule`: Aggregator sends valid indexes back to `P_0, P_1, P_2`. -/
@[reducible] private def aggTailSchedule (spec : MultiOracleSpec) (L k : ℕ) :
    Schedule (k + 1 + 3) spec :=
  let p0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let p1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let p2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  let agg : Fin (k + 1 + 3) := aggParty k
  [ .message agg p0 (Finset (Fin L × Fin 6)),
    .message agg p1 (Finset (Fin L × Fin 6)),
    .message agg p2 (Finset (Fin L × Fin 6)) ]

/-- Local state after the oracle round and the three `P_i → A` table-upload rounds. -/
@[reducible] private def AggMidState (spec : MultiOracleSpec) (q L k : ℕ)
    (op : spec.Op) (harity : spec.arity op = 3) (i : Fin (k + 1 + 3)) : Type :=
  let emb : Fin (spec.arity op) ↪ Fin (k + 1 + 3) :=
    (Fin.castOrderIso harity).toEquiv.toEmbedding.trans (participantEmb3 k)
  let p0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let p1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let p2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  let agg : Fin (k + 1 + 3) := aggParty k
  ((((OTMPPSIIn (Fin 4) 3 k i × AggOTMPPSICoins q L k i) ×
      (Round.oracle op emb).Received i) ×
      (Round.message (spec := spec) p0 agg (Fin L → Fin 6 → ZMod q)).Received i) ×
      (Round.message (spec := spec) p1 agg (Fin L → Fin 6 → ZMod q)).Received i) ×
      (Round.message (spec := spec) p2 agg (Fin L → Fin 6 → ZMod q)).Received i

/-- Steps 3–5 for single insertion (`main.tex:315-317`): Aggregator sends valid indexes to each
participant and all parties compute their final outputs. Kept factored so marginalization proofs
do not duplicate Step 4–5 terms. -/
private noncomputable def aggSingleTailSteps (q R L k : ℕ) [Fact q.Prime] (hq : 3 < q) :
    Steps (AggMidState (aggSingleOracleSpec q R L) q L k () rfl)
      (OTMPPSIOut (Fin 4) 3 k) (aggTailSchedule (aggSingleOracleSpec q R L) L k) :=
  .message (fun st =>
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
      match i with | ⟨0, _⟩ => st.1.1.2 rfl | ⟨1, _⟩ => st.1.2 rfl | ⟨2, _⟩ => st.2 rfl
    aggregatorValidIndexes params T ⟨0, by decide⟩) <|
  .message (fun st =>
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
      match i with | ⟨0, _⟩ => st.1.1.1.2 rfl | ⟨1, _⟩ => st.1.1.2 rfl | ⟨2, _⟩ => st.1.2 rfl
    aggregatorValidIndexes params T ⟨1, by decide⟩) <|
  .message (fun st =>
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
      match i with | ⟨0, _⟩ => st.1.1.1.1.2 rfl | ⟨1, _⟩ => st.1.1.1.2 rfl | ⟨2, _⟩ => st.1.1.2 rfl
    aggregatorValidIndexes params T ⟨2, by decide⟩) <|
  .done fun p st =>
    if h1 : p.val < 3 then
      let S : Finset (Fin 4) := cast (OTMPPSIIn_of_lt h1) st.1.1.1.1.1.1.1.1
      let ans := st.1.1.1.1.1.1.2 ⟨p.val, by simpa [aggSingleOracleSpec] using h1⟩ (Fin.ext rfl)
      let validIdx : Finset (Fin L × Fin 6) :=
        if hp0 : p.val = 0 then st.1.1.2 (Fin.ext hp0)
        else if hp1 : p.val = 1 then st.1.2 (Fin.ext hp1)
        else st.2 (Fin.ext (show p.val = 2 by omega))
      cast (OTMPPSIOut_of_lt h1).symm (matchValidIndexesSingle ans.1 ans.2.1 S validIdx)
    else if h2 : p.val = 3 then
      let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
        match i with
        | ⟨0, _⟩ => st.1.1.1.1.1.2 (Fin.ext h2)
        | ⟨1, _⟩ => st.1.1.1.1.2 (Fin.ext h2)
        | ⟨2, _⟩ => st.1.1.1.2 (Fin.ext h2)
      cast (OTMPPSIOut_of_eq h2).symm (aggRealOutput3 hq T)
    else
      cast (OTMPPSIOut_of_gt h1 h2).symm ()

/-- Steps 3–5 for double insertion (Appendix A.2, `main.tex:315-317, 736-740`). -/
private noncomputable def aggDoubleTailSteps (q R L k : ℕ) [Fact q.Prime] (hq : 3 < q) :
    Steps (AggMidState (aggDoubleOracleSpec q R L) q L k () rfl)
      (OTMPPSIOut (Fin 4) 3 k) (aggTailSchedule (aggDoubleOracleSpec q R L) L k) :=
  .message (fun st =>
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
      match i with | ⟨0, _⟩ => st.1.1.2 rfl | ⟨1, _⟩ => st.1.2 rfl | ⟨2, _⟩ => st.2 rfl
    aggregatorValidIndexes params T ⟨0, by decide⟩) <|
  .message (fun st =>
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
      match i with | ⟨0, _⟩ => st.1.1.1.2 rfl | ⟨1, _⟩ => st.1.1.2 rfl | ⟨2, _⟩ => st.1.2 rfl
    aggregatorValidIndexes params T ⟨1, by decide⟩) <|
  .message (fun st =>
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
      match i with | ⟨0, _⟩ => st.1.1.1.1.2 rfl | ⟨1, _⟩ => st.1.1.1.2 rfl | ⟨2, _⟩ => st.1.1.2 rfl
    aggregatorValidIndexes params T ⟨2, by decide⟩) <|
  .done fun p st =>
    if h1 : p.val < 3 then
      let S : Finset (Fin 4) := cast (OTMPPSIIn_of_lt h1) st.1.1.1.1.1.1.1.1
      let ans := st.1.1.1.1.1.1.2 ⟨p.val, by simpa [aggDoubleOracleSpec] using h1⟩ (Fin.ext rfl)
      let validIdx : Finset (Fin L × Fin 6) :=
        if hp0 : p.val = 0 then st.1.1.2 (Fin.ext hp0)
        else if hp1 : p.val = 1 then st.1.2 (Fin.ext hp1)
        else st.2 (Fin.ext (show p.val = 2 by omega))
      cast (OTMPPSIOut_of_lt h1).symm
        (matchValidIndexesDouble ans.1 ans.2.1 ans.2.2.1 S validIdx)
    else if h2 : p.val = 3 then
      let T : Fin 3 → Fin L → Fin 6 → ZMod q := fun i =>
        match i with
        | ⟨0, _⟩ => st.1.1.1.1.1.2 (Fin.ext h2)
        | ⟨1, _⟩ => st.1.1.1.1.2 (Fin.ext h2)
        | ⟨2, _⟩ => st.1.1.1.2 (Fin.ext h2)
      cast (OTMPPSIOut_of_eq h2).symm (aggRealOutput3 hq T)
    else
      cast (OTMPPSIOut_of_gt h1 h2).symm ()

/-- Build the `3`-participant + Aggregator + `k`-key-holder single-insertion OT-MP-PSI protocol
(`main.tex:304-321`) as a genuine `Cslib.Crypto.Protocols.MPC.Protocol`. Setting `k = 0` gives
the non-interactive deployment (Theorem 1); `k ≥ 1` gives the collusion-safe deployment
(Theorem 2) in the ideal OPR-SS/OPRF-hybrid model. -/
noncomputable def aggProtocolSingle (q R L k : ℕ) [Fact q.Prime] (hq : 3 < q) :
    Protocol (k + 1 + 3) (aggSingleOracleSpec q R L)
      (aggSchedule (aggSingleOracleSpec q R L) q L k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins q L k) (OTMPPSIOut (Fin 4) 3 k) where
  sampleCoins p :=
    if h : p.val < 3 then
      cast (by simp [AggOTMPPSICoins, h]) <$> ProbComp.uniform (Fin L → Fin 6 → ZMod q)
    else
      pure (cast (by simp [AggOTMPPSICoins, h]) ())
  steps :=
    .oracle (fun _ _ => ()) <|
    .message (fun st =>
      let S := getPartSet ⟨0, by decide⟩ st.1.1
      let dummy := getPartDummy ⟨0, by decide⟩ st.1.2
      let ans := st.2 ⟨0, by simp⟩ (Fin.ext rfl)
      fun y b => buildSubtableSingle (ans.1 y) (ans.2.1 y) (ans.2.2 y) (dummy y) S b) <|
    .message (fun st =>
      let S := getPartSet ⟨1, by decide⟩ st.1.1.1
      let dummy := getPartDummy ⟨1, by decide⟩ st.1.1.2
      let ans := st.1.2 ⟨1, by simp⟩ (Fin.ext rfl)
      fun y b => buildSubtableSingle (ans.1 y) (ans.2.1 y) (ans.2.2 y) (dummy y) S b) <|
    .message (fun st =>
      let S := getPartSet ⟨2, by decide⟩ st.1.1.1.1
      let dummy := getPartDummy ⟨2, by decide⟩ st.1.1.1.2
      let ans := st.1.1.2 ⟨2, by simp⟩ (Fin.ext rfl)
      fun y b => buildSubtableSingle (ans.1 y) (ans.2.1 y) (ans.2.2 y) (dummy y) S b) <|
    aggSingleTailSteps q R L k hq

/-- Double-insertion OT-MP-PSI protocol (Appendix A.2, `main.tex:736-740`) as a
`Cslib.Crypto.Protocols.MPC.Protocol`. -/
noncomputable def aggProtocolDouble (q R L k : ℕ) [Fact q.Prime] (hq : 3 < q) :
    Protocol (k + 1 + 3) (aggDoubleOracleSpec q R L)
      (aggSchedule (aggDoubleOracleSpec q R L) q L k () rfl)
      (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins q L k) (OTMPPSIOut (Fin 4) 3 k) where
  sampleCoins p :=
    if h : p.val < 3 then
      cast (by simp [AggOTMPPSICoins, h]) <$> ProbComp.uniform (Fin L → Fin 6 → ZMod q)
    else
      pure (cast (by simp [AggOTMPPSICoins, h]) ())
  steps :=
    .oracle (fun _ _ => ()) <|
    .message (fun st =>
      let S := getPartSet ⟨0, by decide⟩ st.1.1
      let dummy := getPartDummy ⟨0, by decide⟩ st.1.2
      let ans := st.2 ⟨0, by simp⟩ (Fin.ext rfl)
      fun y b =>
        buildSubtableDouble (ans.1 y) (ans.2.1 y) (ans.2.2.1 y) (ans.2.2.2 y) (dummy y) S b) <|
    .message (fun st =>
      let S := getPartSet ⟨1, by decide⟩ st.1.1.1
      let dummy := getPartDummy ⟨1, by decide⟩ st.1.1.2
      let ans := st.1.2 ⟨1, by simp⟩ (Fin.ext rfl)
      fun y b =>
        buildSubtableDouble (ans.1 y) (ans.2.1 y) (ans.2.2.1 y) (ans.2.2.2 y) (dummy y) S b) <|
    .message (fun st =>
      let S := getPartSet ⟨2, by decide⟩ st.1.1.1.1
      let dummy := getPartDummy ⟨2, by decide⟩ st.1.1.1.2
      let ans := st.1.1.2 ⟨2, by simp⟩ (Fin.ext rfl)
      fun y b =>
        buildSubtableDouble (ans.1 y) (ans.2.1 y) (ans.2.2.1 y) (ans.2.2.2 y) (dummy y) S b) <|
    aggDoubleTailSteps q R L k hq

/-- Concrete deterministic `O(1)` Aggregator distinguisher `D_A`: reads the three `Shares` tables
sent to Aggregator `3` in rounds 1–3 and returns `true` iff sub-table `0` contains at least one
bin `b : Fin 6` whose 3 shares interpolate to `0` under Lagrange reconstruction. -/
noncomputable def aggSubtable0Distinguisher {spec : MultiOracleSpec}
    (q L k : ℕ) [Fact q.Prime] (hq : 3 < q) (hL : 1 ≤ L)
    (op : spec.Op) (harity : spec.arity op = 3) :
    (((i : ({aggParty k} : Finset (Fin (k + 1 + 3)))) →
        PartyView (OTMPPSIIn (Fin 4) 3 k) (AggOTMPPSICoins q L k)
          (aggSchedule spec q L k op harity) i) ×
      ((i : Fin (k + 1 + 3)) → OTMPPSIOut (Fin 4) 3 k i)) → ProbComp Bool :=
  fun ⟨views, _⟩ =>
    let v := views ⟨aggParty k, Finset.mem_singleton_self _⟩
    let T0 := v.received.2.1 rfl
    let T1 := v.received.2.2.1 rfl
    let T2 := v.received.2.2.2.1 rfl
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let U : Finset (Fin 3) := Finset.univ
    let tab : Fin 3 → Fin 6 → ZMod q := fun i b =>
      match i with
      | ⟨0, _⟩ => T0 ⟨0, hL⟩ b
      | ⟨1, _⟩ => T1 ⟨0, hL⟩ b
      | ⟨2, _⟩ => T2 ⟨0, hL⟩ b
    pure (decide (∃ b : Fin 6, Shamir.reconstruct params U (fun i : U => tab i.1 b) = 0))

/-! ### 3. Sub-Table 0 Experiments & Exact Marginalization of the `L`-Table Protocol -/

/-- Test predicate on sub-table `0` for `3` participants' sets `S`: checks if some bin `b : Fin 6`
reconstructs `0` under Lagrange interpolation. -/
noncomputable def subtable0HasRecon {q : ℕ} [Fact q.Prime] (hq : 3 < q)
    (T : Fin 3 → Fin 6 → ZMod q) : Bool :=
  let params := shamirParams q 3 3 (by omega) le_rfl hq
  let U : Finset (Fin 3) := Finset.univ
  decide (∃ b : Fin 6, Shamir.reconstruct params U (fun i : U => T i.1 b) = 0)

/-- Characterization of `subtable0HasRecon`. -/
theorem subtable0HasRecon_eq {q : ℕ} [Fact q.Prime] (hq : 3 < q)
    (T : Fin 3 → Fin 6 → ZMod q) :
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let U : Finset (Fin 3) := Finset.univ
    subtable0HasRecon hq T =
      decide (∃ b : Fin 6, Shamir.reconstruct params U (fun i : U => T i.1 b) = 0) := by
  rfl

/-- Direct sub-table 0 experiment for the Aggregator distinguisher on single insertion. -/
noncomputable def aggSubtable0ExperimentSingle (q R : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q)
    (S : Fin 3 → Finset (Fin 4)) : Game :=
  let params := shamirParams q 3 3 (by omega) le_rfl hq
  (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
    (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H =>
      (PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
        subtable0HasRecon hq fun i b =>
          buildSubtableSingle h H (fun s => Shamir.share params (p.1 s) 0 i) (p.2 i) (S i) b

/-- Characterization of `aggSubtable0ExperimentSingle`. -/
theorem aggSubtable0ExperimentSingle_eq (q R : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q)
    (S : Fin 3 → Finset (Fin 4)) :
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    aggSubtable0ExperimentSingle q R hq S =
      (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H =>
          (PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
            subtable0HasRecon hq fun i b =>
              buildSubtableSingle h H
                (fun s => Shamir.share params (p.1 s) 0 i) (p.2 i) (S i) b := by
  rfl

/-- Direct sub-table 0 experiment for the Aggregator distinguisher on double insertion. -/
noncomputable def aggSubtable0ExperimentDouble (q R : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q)
    (S : Fin 3 → Finset (Fin 4)) : Game :=
  let params := shamirParams q 3 3 (by omega) le_rfl hq
  (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
    (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h' =>
      (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H =>
        (PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map fun p =>
          subtable0HasRecon hq fun i b =>
            buildSubtableDouble h h' H (fun s => Shamir.share params (p.1 s) 0 i) (p.2 i) (S i) b

/-- Characterization of `aggSubtable0ExperimentDouble`. -/
theorem aggSubtable0ExperimentDouble_eq (q R : ℕ) [Fact q.Prime] [NeZero R] (hq : 3 < q)
    (S : Fin 3 → Finset (Fin 4)) :
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    aggSubtable0ExperimentDouble q R hq S =
      (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h' =>
          (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H =>
            (PMF.uniformOfFintype ((Fin 4 → Fin 2 → ZMod q) × (Fin 3 → Fin 6 → ZMod q))).map
              fun p =>
                subtable0HasRecon hq fun i b =>
                  buildSubtableDouble h h' H
                    (fun s => Shamir.share params (p.1 s) 0 i) (p.2 i) (S i) b := by
  rfl

/-- Projecting a uniform table `Fin L → α` onto sub-table `⟨0, hL⟩` preserves uniformity. -/
theorem uniformOfFintype_proj0 {L : ℕ} (hL : 1 ≤ L) {α : Type*} [Fintype α] [Nonempty α] :
    (PMF.uniformOfFintype (Fin L → α)).map (fun f => f ⟨0, hL⟩) = PMF.uniformOfFintype α := by
  let emb0 : Fin 1 ↪ Fin L := ⟨fun _ => ⟨0, hL⟩, fun a b _ => Subsingleton.elim a b⟩
  have hcomp := PMF.uniformOfFintype_pi_map_comp_embedding (α := α) emb0
  have heq : (fun f : Fin L → α => f ⟨0, hL⟩) =
      (Equiv.funUnique (Fin 1) α) ∘ (fun f j => f (emb0 j)) := by
    funext f; rfl
  rw [heq, ← PMF.map_comp, hcomp, PMF.uniformOfFintype_map_equiv]

private def putPartDummy {q L k : ℕ} (p : Fin (k + 1 + 3)) (hp : p.val < 3)
    (d : Fin L → Fin 6 → ZMod q) : AggOTMPPSICoins q L k p :=
  cast (by unfold AggOTMPPSICoins; rw [ite_eq_left hp]) d

private theorem getPartDummy_putPartDummy {q L k : ℕ} (i : Fin 3)
    (p : Fin (k + 1 + 3)) (hp : p.val < 3)
    (hip : p = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left 3 (k + 1))⟩)
    (d : Fin L → Fin 6 → ZMod q) :
    getPartDummy i (hip ▸ putPartDummy p hp d) = d := by
  subst hip
  simp [getPartDummy, putPartDummy]

/-- Projecting `OracleComp.pi` of `k + 1 + 3` party coin samplers onto the first `3` participants'
sub-table `0` dummy shares yields the exact uniform distribution on `Fin 3 → Fin 6 → ZMod q`. -/
private theorem eval_pi_aggCoins_proj0 (q L k : ℕ) [Fact q.Prime] (hL : 1 ≤ L) :
    (ProbComp.eval (OracleComp.pi (fun p : Fin (k + 1 + 3) =>
      if h : p.val < 3 then
        cast (by simp [AggOTMPPSICoins, h]) <$> ProbComp.uniform (Fin L → Fin 6 → ZMod q)
      else
        pure (cast (by simp [AggOTMPPSICoins, h]) ())))).map
      (fun c (i : Fin 3) (b : Fin 6) =>
        getPartDummy i (c ⟨i.val, by omega⟩) ⟨0, hL⟩ b) =
    PMF.uniformOfFintype (Fin 3 → Fin 6 → ZMod q) := by
  let coinStep (p : Fin (k + 1 + 3)) : ProbComp (AggOTMPPSICoins q L k p) :=
    if h : p.val < 3 then
      cast (by simp [AggOTMPPSICoins, h]) <$> ProbComp.uniform (Fin L → Fin 6 → ZMod q)
    else
      pure (cast (by simp [AggOTMPPSICoins, h]) ())
  have hstep_lt : ∀ (p : Fin (k + 1 + 3)) (hp : p.val < 3),
      ProbComp.eval (coinStep p) =
        (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)).map (putPartDummy p hp) := by
    intro p hp
    simp only [coinStep, dite_eq_left hp, ProbComp.eval_map, ProbComp.eval_uniform]
    rfl
  have hprojL :
      (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)).map (fun f => f ⟨0, hL⟩) =
        PMF.uniformOfFintype (Fin 6 → ZMod q) :=
    uniformOfFintype_proj0 hL
  have h0lt : (0 : Fin (k + 1 + 3)).val < 3 := by simp
  have h1lt : ((0 : Fin (k + 1 + 2)).succ : Fin (k + 1 + 3)).val < 3 := by simp
  have h2lt : ((0 : Fin (k + 1 + 1)).succ.succ : Fin (k + 1 + 3)).val < 3 := by
    simp only [Fin.val_succ, Fin.val_zero]; omega
  change (ProbComp.eval (OracleComp.pi coinStep)).map _ = _
  rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind, hstep_lt 0 h0lt, PMF.bind_map]
  simp only [Function.comp_def, ProbComp.eval_map, PMF.map_comp]
  have hinner : ∀ d0 : Fin L → Fin 6 → ZMod q,
      (ProbComp.eval (OracleComp.pi fun i : Fin (k + 1 + 2) => coinStep i.succ)).map
        (fun rest (i : Fin 3) (b : Fin 6) =>
          getPartDummy i (Fin.cons (putPartDummy 0 h0lt d0) rest ⟨i.val, by omega⟩)
            ⟨0, hL⟩ b) =
      (PMF.uniformOfFintype (Fin 6 → ZMod q)).bind fun u1 =>
        (PMF.uniformOfFintype (Fin 6 → ZMod q)).map fun u2 =>
          fun i : Fin 3 =>
            match i with
            | ⟨0, _⟩ => d0 ⟨0, hL⟩
            | ⟨1, _⟩ => u1
            | ⟨2, _⟩ => u2 := by
    intro d0
    rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind, hstep_lt _ h1lt, PMF.bind_map]
    simp only [Function.comp_def, ProbComp.eval_map, PMF.map_comp]
    have hinner2 : ∀ d1 : Fin L → Fin 6 → ZMod q,
        (ProbComp.eval (OracleComp.pi fun i : Fin (k + 1 + 1) => coinStep i.succ.succ)).map
          (fun rest (i : Fin 3) (b : Fin 6) =>
            getPartDummy i
              (Fin.cons (putPartDummy 0 h0lt d0)
                (Fin.cons (putPartDummy _ h1lt d1) rest) ⟨i.val, by omega⟩)
              ⟨0, hL⟩ b) =
        (PMF.uniformOfFintype (Fin 6 → ZMod q)).map fun u2 =>
          fun i : Fin 3 =>
            match i with
            | ⟨0, _⟩ => d0 ⟨0, hL⟩
            | ⟨1, _⟩ => d1 ⟨0, hL⟩
            | ⟨2, _⟩ => u2 := by
      intro d1
      rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map_bind, hstep_lt _ h2lt, PMF.bind_map]
      simp only [Function.comp_def, ProbComp.eval_map, PMF.map_comp]
      have hconst_tail : ∀ d2 : Fin L → Fin 6 → ZMod q,
          (ProbComp.eval (OracleComp.pi fun i : Fin (k + 1) => coinStep i.succ.succ.succ)).map
            (fun rest (i : Fin 3) (b : Fin 6) =>
              getPartDummy i
                (Fin.cons (putPartDummy 0 h0lt d0)
                  (Fin.cons (putPartDummy _ h1lt d1)
                    (Fin.cons (putPartDummy _ h2lt d2) rest)) ⟨i.val, by omega⟩)
                ⟨0, hL⟩ b) =
          PMF.pure fun i : Fin 3 =>
            match i with
            | ⟨0, _⟩ => d0 ⟨0, hL⟩
            | ⟨1, _⟩ => d1 ⟨0, hL⟩
            | ⟨2, _⟩ => d2 ⟨0, hL⟩ := by
        intro d2
        have hfun :
            (fun (rest : (j : Fin (k + 1)) → AggOTMPPSICoins q L k j.succ.succ.succ)
              (i : Fin 3) (b : Fin 6) =>
              getPartDummy i
                (Fin.cons (putPartDummy 0 h0lt d0)
                  (Fin.cons (putPartDummy _ h1lt d1)
                    (Fin.cons (putPartDummy _ h2lt d2) rest)) ⟨i.val, by omega⟩)
                ⟨0, hL⟩ b) =
            fun _ => fun i : Fin 3 =>
              match i with
              | ⟨0, _⟩ => d0 ⟨0, hL⟩
              | ⟨1, _⟩ => d1 ⟨0, hL⟩
              | ⟨2, _⟩ => d2 ⟨0, hL⟩ := by
          funext rest i b
          fin_cases i
          · exact congrFun (congrFun (getPartDummy_putPartDummy ⟨0, by decide⟩ 0 h0lt rfl d0)
              ⟨0, hL⟩) b
          · have h1eq : ((0 : Fin (k + 1 + 2)).succ : Fin (k + 1 + 3)) =
                ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_left 3 (k + 1))⟩ :=
              Fin.ext (by simp)
            exact congrFun (congrFun
              (getPartDummy_putPartDummy ⟨1, by decide⟩ _ h1lt h1eq d1) ⟨0, hL⟩) b
          · have h2eq : ((0 : Fin (k + 1 + 1)).succ.succ : Fin (k + 1 + 3)) =
                ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 (k + 1))⟩ :=
              Fin.ext (by simp)
            exact congrFun (congrFun
              (getPartDummy_putPartDummy ⟨2, by decide⟩ _ h2lt h2eq d2) ⟨0, hL⟩) b
        rw [hfun]
        exact PMF.map_const _ _
      refine (congrArg (PMF.bind (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)))
        (funext hconst_tail)).trans ?_
      change (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)).map
        ((fun u2 (i : Fin 3) =>
            match i with | ⟨0, _⟩ => d0 ⟨0, hL⟩ | ⟨1, _⟩ => d1 ⟨0, hL⟩ | ⟨2, _⟩ => u2) ∘
          fun f => f ⟨0, hL⟩) = _
      rw [← PMF.map_comp, hprojL]
    refine (congrArg (PMF.bind (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)))
      (funext hinner2)).trans ?_
    change (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)).bind
      ((fun u1 => (PMF.uniformOfFintype (Fin 6 → ZMod q)).map fun u2 (i : Fin 3) =>
        match i with | ⟨0, _⟩ => d0 ⟨0, hL⟩ | ⟨1, _⟩ => u1 | ⟨2, _⟩ => u2) ∘
        fun f => f ⟨0, hL⟩) = _
    rw [← PMF.bind_map, hprojL]
  refine (congrArg (PMF.bind (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)))
    (funext hinner)).trans ?_
  change (PMF.uniformOfFintype (Fin L → Fin 6 → ZMod q)).bind
    ((fun u0 => (PMF.uniformOfFintype (Fin 6 → ZMod q)).bind fun u1 =>
      (PMF.uniformOfFintype (Fin 6 → ZMod q)).map fun u2 (i : Fin 3) =>
        match i with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1 | ⟨2, _⟩ => u2) ∘
      fun f => f ⟨0, hL⟩) = _
  rw [← PMF.bind_map, hprojL]
  let e3 : (Fin 6 → ZMod q) × ((Fin 6 → ZMod q) × (Fin 6 → ZMod q)) ≃
      (Fin 3 → Fin 6 → ZMod q) :=
    { toFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
      invFun := fun f => (f 0, (f 1, f 2))
      left_inv := fun _ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  calc
    ((PMF.uniformOfFintype (Fin 6 → ZMod q)).bind fun u0 =>
      (PMF.uniformOfFintype (Fin 6 → ZMod q)).bind fun u1 =>
        (PMF.uniformOfFintype (Fin 6 → ZMod q)).map fun u2 => e3 (u0, (u1, u2)))
        = (PMF.uniformOfFintype (Fin 6 → ZMod q)).bind fun u0 =>
            (PMF.uniformOfFintype ((Fin 6 → ZMod q) × (Fin 6 → ZMod q))).map fun p =>
              e3 (u0, p) := by
          congr 1; funext u0
          exact PMF.uniformOfFintype_bind_map (fun u1 u2 => e3 (u0, (u1, u2)))
    _ = (PMF.uniformOfFintype
          ((Fin 6 → ZMod q) × ((Fin 6 → ZMod q) × (Fin 6 → ZMod q)))).map e3 :=
          PMF.uniformOfFintype_bind_map (fun u0 p => e3 (u0, p))
    _ = PMF.uniformOfFintype (Fin 3 → Fin 6 → ZMod q) := PMF.uniformOfFintype_map_equiv e3

private theorem pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.bind fun _ => q) = q := by
  simp

private theorem pmf_bind_proj0 {L : ℕ} (hL : 1 ≤ L) {α β : Type*} [Fintype α] [Nonempty α]
    (g : α → PMF β) :
    (PMF.uniformOfFintype (Fin L → α)).bind (fun f => g (f ⟨0, hL⟩)) =
      (PMF.uniformOfFintype α).bind g := by
  symm
  rw [← uniformOfFintype_proj0 hL (α := α), PMF.bind_map]
  rfl

/-- Running `aggProtocolSingle` in `aggSingleIdealWorld` and feeding Aggregator `3`'s view to
`aggSubtable0Distinguisher` has the exact same `Game` distribution as
`aggSubtable0ExperimentSingle`. -/
theorem realJoint_aggSingle_bind_distinguisher_eq (q R L k : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hL : 1 ≤ L) (x : (p : Fin (k + 1 + 3)) → OTMPPSIIn (Fin 4) 3 k p) :
    ((aggProtocolSingle q R L k hq).realJoint (aggSingleIdealWorld q R L hq) {aggParty k} x).bind
        (fun r => ProbComp.eval
          (aggSubtable0Distinguisher (spec := aggSingleOracleSpec q R L) q L k hq hL () rfl r)) =
      aggSubtable0ExperimentSingle q R hq (extractParticipantSets x) := by
  rw [aggSubtable0ExperimentSingle_eq]
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.bind_map, PMF.bind_bind]
  dsimp only [aggProtocolSingle, Function.comp_def, Prod.map]
  simp only [Steps.evalWith_oracle, Steps.evalWith_message, aggSingleIdealWorld,
    PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, aggSubtable0Distinguisher,
    Function.comp_def, Finset.restrict, Round.deliverMessage_apply, Round.deliverOracle_apply]
  let F : (Fin 3 → Fin 6 → ZMod q) → (Fin 4 → Fin 6) → (Fin 4 → Fin R) →
      (Fin 4 → Fin 2 → ZMod q) → Bool := fun d0 h0 H0 c0 =>
    subtable0HasRecon hq fun i b =>
      buildSubtableSingle h0 H0
        (fun s => Shamir.share (shamirParams q 3 3 (by omega) le_rfl hq) (c0 s) 0 i)
        (d0 i) (extractParticipantSets x i) b
  have hstep : ∀ (d : (p : Fin (k + 1 + 3)) → AggOTMPPSICoins q L k p)
      (h : Fin L → Fin 4 → Fin 6) (H : Fin L → Fin 4 → Fin R)
      (coeffs : Fin L → Fin 4 → Fin 2 → ZMod q),
      let params := shamirParams q 3 3 (by omega) le_rfl hq
      let U : Finset (Fin 3) := Finset.univ
      let d0 : Fin 3 → Fin 6 → ZMod q :=
        fun i b => getPartDummy i (d ⟨i.val, by omega⟩) ⟨0, hL⟩ b
      (decide (∃ b : Fin 6, Shamir.reconstruct params U (fun i : U =>
        (match i.1 with
          | ⟨0, _⟩ => buildSubtableSingle (h ⟨0, hL⟩) (H ⟨0, hL⟩)
              (fun s => Shamir.share params (coeffs ⟨0, hL⟩ s) 0 ⟨0, by decide⟩)
              (getPartDummy ⟨0, by decide⟩ (d ⟨0, by omega⟩) ⟨0, hL⟩)
              (getPartSet ⟨0, by decide⟩ (x ⟨0, by omega⟩)) b
          | ⟨1, _⟩ => buildSubtableSingle (h ⟨0, hL⟩) (H ⟨0, hL⟩)
              (fun s => Shamir.share params (coeffs ⟨0, hL⟩ s) 0 ⟨1, by decide⟩)
              (getPartDummy ⟨1, by decide⟩ (d ⟨1, by omega⟩) ⟨0, hL⟩)
              (getPartSet ⟨1, by decide⟩ (x ⟨1, by omega⟩)) b
          | ⟨2, _⟩ => buildSubtableSingle (h ⟨0, hL⟩) (H ⟨0, hL⟩)
              (fun s => Shamir.share params (coeffs ⟨0, hL⟩ s) 0 ⟨2, by decide⟩)
              (getPartDummy ⟨2, by decide⟩ (d ⟨2, by omega⟩) ⟨0, hL⟩)
              (getPartSet ⟨2, by decide⟩ (x ⟨2, by omega⟩)) b)) = 0)) =
      F d0 (h ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩) := by
    intro d h H coeffs
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let U : Finset (Fin 3) := Finset.univ
    unfold F subtable0HasRecon
    refine decide_eq_decide.mpr (exists_congr fun b =>
      Iff.of_eq (congrArg (· = 0)
        (congrArg (Shamir.reconstruct params U) (funext fun ⟨i, _⟩ => ?_))))
    fin_cases i <;> rfl
  refine (congrArg _ (funext fun d => congrArg _ (funext fun h =>
    congrArg _ (funext fun H => congrArg _ (funext fun coeffs =>
      (pmf_bind_const _ _).trans (congrArg PMF.pure (hstep d h H coeffs))))))).trans ?_
  have hcoins :
      ((ProbComp.eval (OracleComp.pi fun p : Fin (k + 1 + 3) =>
        if h : p.val < 3 then
          cast (by simp [AggOTMPPSICoins, h]) <$> ProbComp.uniform (Fin L → Fin 6 → ZMod q)
        else
          pure (cast (by simp [AggOTMPPSICoins, h]) ()))).bind fun d =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h =>
          (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
            (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
              PMF.pure (F (fun i b => getPartDummy i (d ⟨i.val, by omega⟩) ⟨0, hL⟩ b)
                (h ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩))) =
      (PMF.uniformOfFintype (Fin 3 → Fin 6 → ZMod q)).bind fun d0 =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h =>
          (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
            (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
              PMF.pure (F d0 (h ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩)) := by
    rw [← eval_pi_aggCoins_proj0 q L k hL, PMF.bind_map]
    rfl
  have hmarg : ∀ d0 : Fin 3 → Fin 6 → ZMod q,
      ((PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
          (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
            PMF.pure (F d0 (h ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩))) =
      (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h0 =>
        (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H0 =>
          (PMF.uniformOfFintype (Fin 4 → Fin 2 → ZMod q)).bind fun c0 =>
            PMF.pure (F d0 h0 H0 c0) := by
    intro d0
    refine (pmf_bind_proj0 hL (fun h0 =>
      (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
          PMF.pure (F d0 h0 (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩)))).trans ?_
    refine congrArg _ (funext fun h0 => ?_)
    refine (pmf_bind_proj0 hL (fun H0 =>
      (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
        PMF.pure (F d0 h0 H0 (coeffs ⟨0, hL⟩)))).trans ?_
    refine congrArg _ (funext fun H0 => ?_)
    exact pmf_bind_proj0 hL (fun c0 => PMF.pure (F d0 h0 H0 c0))
  refine hcoins.trans ((congrArg _ (funext hmarg)).trans ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun h0 => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun H0 => ?_)
  rw [PMF.bind_comm]
  exact PMF.uniformOfFintype_bind_map (fun c0 d0 => F d0 h0 H0 c0)

/-- Running `aggProtocolDouble` in `aggDoubleIdealWorld` and feeding Aggregator `3`'s view to
`aggSubtable0Distinguisher` has the exact same `Game` distribution as
`aggSubtable0ExperimentDouble`. -/
theorem realJoint_aggDouble_bind_distinguisher_eq (q R L k : ℕ) [Fact q.Prime] [NeZero R]
    (hq : 3 < q) (hL : 1 ≤ L) (x : (p : Fin (k + 1 + 3)) → OTMPPSIIn (Fin 4) 3 k p) :
    ((aggProtocolDouble q R L k hq).realJoint (aggDoubleIdealWorld q R L hq) {aggParty k} x).bind
        (fun r => ProbComp.eval
          (aggSubtable0Distinguisher (spec := aggDoubleOracleSpec q R L) q L k hq hL () rfl r)) =
      aggSubtable0ExperimentDouble q R hq (extractParticipantSets x) := by
  rw [aggSubtable0ExperimentDouble_eq]
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.bind_map, PMF.bind_bind]
  dsimp only [aggProtocolDouble, Function.comp_def, Prod.map]
  simp only [Steps.evalWith_oracle, Steps.evalWith_message, aggDoubleIdealWorld,
    PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, aggSubtable0Distinguisher,
    Function.comp_def, Finset.restrict, Round.deliverMessage_apply, Round.deliverOracle_apply]
  let F : (Fin 3 → Fin 6 → ZMod q) → (Fin 4 → Fin 6) → (Fin 4 → Fin 6) → (Fin 4 → Fin R) →
      (Fin 4 → Fin 2 → ZMod q) → Bool := fun d0 h0 h'0 H0 c0 =>
    subtable0HasRecon hq fun i b =>
      buildSubtableDouble h0 h'0 H0
        (fun s => Shamir.share (shamirParams q 3 3 (by omega) le_rfl hq) (c0 s) 0 i)
        (d0 i) (extractParticipantSets x i) b
  have hstep : ∀ (d : (p : Fin (k + 1 + 3)) → AggOTMPPSICoins q L k p)
      (h h' : Fin L → Fin 4 → Fin 6) (H : Fin L → Fin 4 → Fin R)
      (coeffs : Fin L → Fin 4 → Fin 2 → ZMod q),
      let params := shamirParams q 3 3 (by omega) le_rfl hq
      let U : Finset (Fin 3) := Finset.univ
      let d0 : Fin 3 → Fin 6 → ZMod q :=
        fun i b => getPartDummy i (d ⟨i.val, by omega⟩) ⟨0, hL⟩ b
      (decide (∃ b : Fin 6, Shamir.reconstruct params U (fun i : U =>
        (match i.1 with
          | ⟨0, _⟩ => buildSubtableDouble (h ⟨0, hL⟩) (h' ⟨0, hL⟩) (H ⟨0, hL⟩)
              (fun s => Shamir.share params (coeffs ⟨0, hL⟩ s) 0 ⟨0, by decide⟩)
              (getPartDummy ⟨0, by decide⟩ (d ⟨0, by omega⟩) ⟨0, hL⟩)
              (getPartSet ⟨0, by decide⟩ (x ⟨0, by omega⟩)) b
          | ⟨1, _⟩ => buildSubtableDouble (h ⟨0, hL⟩) (h' ⟨0, hL⟩) (H ⟨0, hL⟩)
              (fun s => Shamir.share params (coeffs ⟨0, hL⟩ s) 0 ⟨1, by decide⟩)
              (getPartDummy ⟨1, by decide⟩ (d ⟨1, by omega⟩) ⟨0, hL⟩)
              (getPartSet ⟨1, by decide⟩ (x ⟨1, by omega⟩)) b
          | ⟨2, _⟩ => buildSubtableDouble (h ⟨0, hL⟩) (h' ⟨0, hL⟩) (H ⟨0, hL⟩)
              (fun s => Shamir.share params (coeffs ⟨0, hL⟩ s) 0 ⟨2, by decide⟩)
              (getPartDummy ⟨2, by decide⟩ (d ⟨2, by omega⟩) ⟨0, hL⟩)
              (getPartSet ⟨2, by decide⟩ (x ⟨2, by omega⟩)) b)) = 0)) =
      F d0 (h ⟨0, hL⟩) (h' ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩) := by
    intro d h h' H coeffs
    let params := shamirParams q 3 3 (by omega) le_rfl hq
    let U : Finset (Fin 3) := Finset.univ
    unfold F subtable0HasRecon
    refine decide_eq_decide.mpr (exists_congr fun b =>
      Iff.of_eq (congrArg (· = 0)
        (congrArg (Shamir.reconstruct params U) (funext fun ⟨i, _⟩ => ?_))))
    fin_cases i <;> rfl
  refine (congrArg _ (funext fun d => congrArg _ (funext fun h =>
    congrArg _ (funext fun h' => congrArg _ (funext fun H =>
      congrArg _ (funext fun coeffs =>
        (pmf_bind_const _ _).trans (congrArg PMF.pure (hstep d h h' H coeffs)))))))).trans ?_
  have hcoins :
      ((ProbComp.eval (OracleComp.pi fun p : Fin (k + 1 + 3) =>
        if h : p.val < 3 then
          cast (by simp [AggOTMPPSICoins, h]) <$> ProbComp.uniform (Fin L → Fin 6 → ZMod q)
        else
          pure (cast (by simp [AggOTMPPSICoins, h]) ()))).bind fun d =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h =>
          (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h' =>
            (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
              (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
                PMF.pure (F (fun i b => getPartDummy i (d ⟨i.val, by omega⟩) ⟨0, hL⟩ b)
                  (h ⟨0, hL⟩) (h' ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩))) =
      (PMF.uniformOfFintype (Fin 3 → Fin 6 → ZMod q)).bind fun d0 =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h =>
          (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h' =>
            (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
              (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
                PMF.pure (F d0 (h ⟨0, hL⟩) (h' ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩)) := by
    rw [← eval_pi_aggCoins_proj0 q L k hL, PMF.bind_map]
    rfl
  have hmarg : ∀ d0 : Fin 3 → Fin 6 → ZMod q,
      ((PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h' =>
          (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
            (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
              PMF.pure (F d0 (h ⟨0, hL⟩) (h' ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩))) =
      (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h0 =>
        (PMF.uniformOfFintype (Fin 4 → Fin 6)).bind fun h'0 =>
          (PMF.uniformOfFintype (Fin 4 → Fin R)).bind fun H0 =>
            (PMF.uniformOfFintype (Fin 4 → Fin 2 → ZMod q)).bind fun c0 =>
              PMF.pure (F d0 h0 h'0 H0 c0) := by
    intro d0
    refine (pmf_bind_proj0 hL (fun h0 =>
      (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 6)).bind fun h' =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
          (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
            PMF.pure (F d0 h0 (h' ⟨0, hL⟩) (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩)))).trans ?_
    refine congrArg _ (funext fun h0 => ?_)
    refine (pmf_bind_proj0 hL (fun h'0 =>
      (PMF.uniformOfFintype (Fin L → Fin 4 → Fin R)).bind fun H =>
        (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
          PMF.pure (F d0 h0 h'0 (H ⟨0, hL⟩) (coeffs ⟨0, hL⟩)))).trans ?_
    refine congrArg _ (funext fun h'0 => ?_)
    refine (pmf_bind_proj0 hL (fun H0 =>
      (PMF.uniformOfFintype (Fin L → Fin 4 → Fin 2 → ZMod q)).bind fun coeffs =>
        PMF.pure (F d0 h0 h'0 H0 (coeffs ⟨0, hL⟩)))).trans ?_
    refine congrArg _ (funext fun H0 => ?_)
    exact pmf_bind_proj0 hL (fun c0 => PMF.pure (F d0 h0 h'0 H0 c0))
  refine hcoins.trans ((congrArg _ (funext hmarg)).trans ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun h0 => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun h'0 => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun H0 => ?_)
  rw [PMF.bind_comm]
  exact PMF.uniformOfFintype_bind_map (fun c0 d0 => F d0 h0 h'0 H0 c0)

end Papers.arxiv_2510_12045
