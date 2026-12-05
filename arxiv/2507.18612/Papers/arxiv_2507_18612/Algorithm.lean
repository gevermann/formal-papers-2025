module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Shaw, Kuldeep S. Meel, "Approximate
   SMT Counting Beyond Discrete Domains", arXiv:2507.18612, https://arxiv.org/abs/2507.18612,
   DOI: https://doi.org/10.1109/DAC63849.2025.11133351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2507_18612.Defs
public import Papers.arxiv_2507_18612.HashFamilies
public import Papers.arxiv_2507_18612.Probability
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `pact` Algorithm, Subroutines, and Literal `FixLastHash` Audit

This module formalizes the full `pact` algorithm (Algorithm 1, `main.tex:398-425`) and its
subroutines:

* `SMTOracle` and `saturatingCounter` (`SaturatingCounter`, `main.tex:509`), enumerating projected
  solutions via iterative blocking clauses.
* `gallopingSearch` (`NextIndex`, `main.tex:512`), finding the unique monotone transition index
  in `O(log mMax)` calls to `SaturatingCounter`.
* `fixLastHash` (repaired Algorithm 2 matching `main.tex:436` prose) and `fixLastHashLiteralShift`
  (literal pseudocode of Algorithm 2 for `ℋ_shift`, `main.tex:442-461`, with a formal
  characterization of when it returns `⊥`).
* `pactSingleIter`, `pactRun`, and `pactDist` (Algorithm 1, `main.tex:398-425`), together with
  deterministic SMT solver query-count bounds.

## Main definitions

* `Papers.arxiv_2507_18612.SMTOracle`: sound and complete SMT solver oracle.
* `Papers.arxiv_2507_18612.saturatingCounter`: blocking-clause `SaturatingCounter`.
* `Papers.arxiv_2507_18612.gallopingSearch`: galloping + binary search (`NextIndex`).
* `Papers.arxiv_2507_18612.IterSeed`: random hash-constraint seed for one iteration.
* `Papers.arxiv_2507_18612.fixLastHash`: repaired `FixLastHash` subroutine.
* `Papers.arxiv_2507_18612.fixLastHashLiteralShift`: literal pseudocode of Algorithm 2
  (`ℋ_shift`).
* `Papers.arxiv_2507_18612.pactSingleIter`, `Papers.arxiv_2507_18612.pactRun`,
  `Papers.arxiv_2507_18612.pactDist`: full `pact` algorithm and output distribution.

## Main results

* `Papers.arxiv_2507_18612.saturatingCounter_result`,
  `Papers.arxiv_2507_18612.saturatingCounter_calls_le`: exact specification and query bound.
* `Papers.arxiv_2507_18612.gallopingSearch_spec`,
  `Papers.arxiv_2507_18612.gallopingSearch_calls_le`: correctness and `2 log₂(mMax) + 3` bound.
* `Papers.arxiv_2507_18612.fixLastHash_spec`,
  `Papers.arxiv_2507_18612.fixLastHash_calls_le`: exact level specification and query bound.
* `Papers.arxiv_2507_18612.fixLastHashLiteralShift_eq_none_of_small`: literal Algorithm 2
  returns `⊥` whenever the `ℓ = 2` and `ℓ = 1` cells are both below `thresh`.
* `Papers.arxiv_2507_18612.pactRun_calls_le`: deterministic worst-case SMT call bound.
-/

public section

namespace Papers.arxiv_2507_18612

open Finset
open scoped BigOperators

/-! ### SMT Solver Oracle and `SaturatingCounter` (`main.tex:509`) -/

section SaturatingCounter

/-- A sound and complete SMT solver oracle for a hybrid SMT formula `F`: given a decidable
constraint `P` on the discrete projection variables `S` (combining hash constraints and blocking
clauses), `solve P` returns `some (σ, c)` satisfying `F.holds σ c ∧ P σ` if satisfiable, and
`none` (`UNSAT`) otherwise. -/
public structure SMTOracle {S : Type*} {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) where
  /-- Single SMT solver call `SMTSolve(F ∧ P)`. -/
  solve : (P : ProjAssign w → Prop) → [DecidablePred P] → Option (ProjAssign w × Cont)
  /-- Soundness: any returned model satisfies both `F` and `P`. -/
  sound : ∀ (P : ProjAssign w → Prop) [DecidablePred P] (a : ProjAssign w × Cont),
    solve P = some a → F.holds a.1 a.2 ∧ P a.1
  /-- Completeness: `none` (`UNSAT`) is returned only when no satisfying assignment exists. -/
  complete : ∀ (P : ProjAssign w → Prop) [DecidablePred P],
    solve P = none → ∀ σ c, ¬ (F.holds σ c ∧ P σ)

/-- Every hybrid SMT formula admits a sound and complete SMT oracle (classical existence). -/
public theorem smtOracle_nonempty {S : Type*} {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) : Nonempty (SMTOracle F) := by
  classical
  refine ⟨⟨fun P _ =>
    if h : ∃ a : ProjAssign w × Cont, F.holds a.1 a.2 ∧ P a.1 then some (Classical.choose h)
    else none, ?_, ?_⟩⟩
  · intro P _ a ha
    by_cases h : ∃ a : ProjAssign w × Cont, F.holds a.1 a.2 ∧ P a.1
    · simp only [h, ↓reduceDIte] at ha
      cases ha
      exact Classical.choose_spec h
    · simp only [h, ↓reduceDIte] at ha
      cases ha
  · intro P _ hnone σ c hsc
    by_cases h : ∃ a : ProjAssign w × Cont, F.holds a.1 a.2 ∧ P a.1
    · simp only [h, ↓reduceDIte] at hnone
      cases hnone
    · exact h ⟨(σ, c), hsc⟩

/-- Iterative blocking loop of `SaturatingCounter` (`main.tex:509`): queries the SMT oracle on
`F ∧ P ∧ (∉ blocked)`, adding each found projected solution to `blocked`, for up to `fuel`
steps, returning `(some count, totalCalls)` if fewer than `blocked.card + fuel` solutions exist
and `(none, totalCalls)` (`⊤`) otherwise. -/
public def saturatingCounterLoop {S : Type*} [Fintype S] [DecidableEq S]
    {w : S → ℕ} {Cont : Type*} {F : HybridFormula S w Cont}
    (oracle : SMTOracle F) (P : ProjAssign w → Prop) [DecidablePred P] :
    ℕ → Finset (ProjAssign w) → ℕ → Option ℕ × ℕ
  | 0, _, calls => (none, calls)
  | fuel + 1, blocked, calls =>
    match oracle.solve (fun σ => P σ ∧ σ ∉ blocked) with
    | none => (some blocked.card, calls + 1)
    | some a => saturatingCounterLoop oracle P fuel (insert a.1 blocked) (calls + 1)

/-- `SaturatingCounter(F ∧ P, S, thresh)` (`main.tex:509`): counts projected solutions of
`F ∧ P` up to threshold `thresh`, returning `(some k, calls)` when `k < thresh` and
`(none, calls)` (`⊤`) when `k ≥ thresh`. -/
public def saturatingCounter {S : Type*} [Fintype S] [DecidableEq S]
    {w : S → ℕ} {Cont : Type*} {F : HybridFormula S w Cont}
    (oracle : SMTOracle F) (P : ProjAssign w → Prop) [DecidablePred P] (thresh : ℕ) :
    Option ℕ × ℕ :=
  saturatingCounterLoop oracle P thresh ∅ 0

private theorem saturatingCounterLoop_spec {S : Type*} [Fintype S] [DecidableEq S]
    {w : S → ℕ} {Cont : Type*} {F : HybridFormula S w Cont}
    (oracle : SMTOracle F) (P : ProjAssign w → Prop) [DecidablePred P] :
    ∀ (fuel : ℕ) (blocked : Finset (ProjAssign w)) (calls : ℕ),
      blocked ⊆ F.projectedSol.filter P →
      (saturatingCounterLoop oracle P fuel blocked calls).1 =
        (if (F.projectedSol.filter P).card < blocked.card + fuel then
          some (F.projectedSol.filter P).card
        else none) ∧
      (saturatingCounterLoop oracle P fuel blocked calls).2 ≤ calls + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro blocked calls hsub
    have hle : blocked.card ≤ (F.projectedSol.filter P).card := Finset.card_le_card hsub
    simp [saturatingCounterLoop, not_lt.mpr hle]
  | succ fuel ih =>
    intro blocked calls hsub
    unfold saturatingCounterLoop
    cases hsolve : oracle.solve (fun σ => P σ ∧ σ ∉ blocked) with
    | none =>
      have heq : F.projectedSol.filter P = blocked := by
        refine Finset.Subset.antisymm ?_ hsub
        intro σ hσ
        rw [Finset.mem_filter, HybridFormula.mem_projectedSol_iff] at hσ
        obtain ⟨⟨c, hF⟩, hP⟩ := hσ
        by_contra hnot
        exact oracle.complete (fun σ => P σ ∧ σ ∉ blocked) hsolve σ c ⟨hF, hP, hnot⟩
      simp [heq]
    | some a =>
      have ha := oracle.sound (fun σ => P σ ∧ σ ∉ blocked) a hsolve
      have ha_mem : a.1 ∈ F.projectedSol.filter P := by
        rw [Finset.mem_filter, HybridFormula.mem_projectedSol_iff]
        exact ⟨⟨a.2, ha.1⟩, ha.2.1⟩
      have hsub' : insert a.1 blocked ⊆ F.projectedSol.filter P :=
        Finset.insert_subset_iff.mpr ⟨ha_mem, hsub⟩
      have hcard : (insert a.1 blocked).card = blocked.card + 1 :=
        Finset.card_insert_of_notMem ha.2.2
      obtain ⟨hres, hcalls⟩ := ih (insert a.1 blocked) (calls + 1) hsub'
      dsimp only
      refine ⟨?_, by omega⟩
      rw [hres, hcard, show blocked.card + 1 + fuel = blocked.card + (fuel + 1) by omega]

/-- Exact specification of `saturatingCounter`: returns `some k` with `k = |(F ∧ P)_{↓ S}|` iff
`|(F ∧ P)_{↓ S}| < thresh`, and `none` (`⊤`) otherwise. -/
public theorem saturatingCounter_result {S : Type*} [Fintype S] [DecidableEq S]
    {w : S → ℕ} {Cont : Type*} {F : HybridFormula S w Cont}
    (oracle : SMTOracle F) (P : ProjAssign w → Prop) [DecidablePred P] (thresh : ℕ) :
    (saturatingCounter oracle P thresh).1 =
      if (F.projectedSol.filter P).card < thresh then some (F.projectedSol.filter P).card
      else none := by
  have h := (saturatingCounterLoop_spec oracle P thresh ∅ 0 (Finset.empty_subset _)).1
  simpa [saturatingCounter] using h

/-- `saturatingCounter` makes at most `thresh` calls to the SMT oracle. -/
public theorem saturatingCounter_calls_le {S : Type*} [Fintype S] [DecidableEq S]
    {w : S → ℕ} {Cont : Type*} {F : HybridFormula S w Cont}
    (oracle : SMTOracle F) (P : ProjAssign w → Prop) [DecidablePred P] (thresh : ℕ) :
    (saturatingCounter oracle P thresh).2 ≤ thresh := by
  have h := (saturatingCounterLoop_spec oracle P thresh ∅ 0 (Finset.empty_subset _)).2
  simpa [saturatingCounter] using h

end SaturatingCounter

/-! ### Galloping + Binary Search (`NextIndex`, `main.tex:512`) -/

section GallopingSearch

/-- Binary search on `[lo, hi]` for the unique transition from `false` to `true`, counting
total oracle calls accumulated across queries `q : ℕ → Bool × ℕ`. -/
public def binSearchLoop (q : ℕ → Bool × ℕ) (lo hi calls : ℕ) : ℕ × ℕ :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    let r := q mid
    if r.1 then
      binSearchLoop q lo mid (calls + r.2)
    else
      binSearchLoop q mid hi (calls + r.2)
  else
    (hi, calls)
termination_by hi - lo
decreasing_by
  all_goals omega

private theorem binSearchLoop_spec (q : ℕ → Bool × ℕ) (mMax C : ℕ)
    (hC : ∀ i ≤ mMax, (q i).2 ≤ C) :
    ∀ (d lo hi calls : ℕ), hi - lo = d → lo < hi → hi ≤ mMax →
      (q lo).1 = false → (q hi).1 = true →
      let res := binSearchLoop q lo hi calls
      lo < res.1 ∧ res.1 ≤ hi ∧ (q res.1).1 = true ∧ (q (res.1 - 1)).1 = false ∧
        res.2 ≤ calls + Nat.clog 2 d * C := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi calls hd hlt hhi_le hlo hhi
    by_cases hstep : lo + 1 < hi
    · set mid := (lo + hi) / 2 with hmid
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmid_le : mid ≤ mMax := by omega
      have hd2 : 2 ≤ d := by omega
      have hclog : Nat.clog 2 d = Nat.clog 2 ((d + 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by norm_num) (by omega)
      by_cases hqm : (q mid).1 = true
      · have hbe : binSearchLoop q lo hi calls = binSearchLoop q lo mid (calls + (q mid).2) := by
          rw [binSearchLoop]; simp [hstep, hqm, mid]
        rw [hbe]
        have hsub1 : mid - lo < d := by omega
        have hsub1_le : mid - lo ≤ (d + 1) / 2 := by omega
        have hrec := ih (mid - lo) hsub1 lo mid (calls + (q mid).2) rfl hmid_lo hmid_le hlo hqm
        have hcl : Nat.clog 2 (mid - lo) ≤ Nat.clog 2 ((d + 1) / 2) :=
          Nat.clog_mono_right 2 hsub1_le
        refine ⟨hrec.1, hrec.2.1.trans hmid_hi.le, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        calc (binSearchLoop q lo mid (calls + (q mid).2)).2
            ≤ calls + (q mid).2 + Nat.clog 2 (mid - lo) * C := hrec.2.2.2.2
          _ ≤ calls + C + Nat.clog 2 ((d + 1) / 2) * C := by
              nlinarith [hC mid hmid_le]
          _ = calls + Nat.clog 2 d * C := by rw [hclog]; ring
      · have hqf : (q mid).1 = false := Bool.eq_false_iff.mpr hqm
        have hbe : binSearchLoop q lo hi calls = binSearchLoop q mid hi (calls + (q mid).2) := by
          rw [binSearchLoop]; simp [hstep, hqf, mid]
        rw [hbe]
        have hsub2 : hi - mid < d := by omega
        have hsub2_le : hi - mid ≤ (d + 1) / 2 := by omega
        have hrec := ih (hi - mid) hsub2 mid hi (calls + (q mid).2) rfl hmid_hi hhi_le hqf hhi
        have hcl : Nat.clog 2 (hi - mid) ≤ Nat.clog 2 ((d + 1) / 2) :=
          Nat.clog_mono_right 2 hsub2_le
        refine ⟨lt_trans hmid_lo hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        calc (binSearchLoop q mid hi (calls + (q mid).2)).2
            ≤ calls + (q mid).2 + Nat.clog 2 (hi - mid) * C := hrec.2.2.2.2
          _ ≤ calls + C + Nat.clog 2 ((d + 1) / 2) * C := by
              nlinarith [hC mid hmid_le]
          _ = calls + Nat.clog 2 d * C := by rw [hclog]; ring
    · have hbe : binSearchLoop q lo hi calls = (hi, calls) := by
        rw [binSearchLoop]; simp [hstep]
      rw [hbe]
      have hhi_eq : hi = lo + 1 := by omega
      refine ⟨hlt, le_rfl, hhi, ?_, by simp⟩
      simpa [hhi_eq] using hlo

/-- Galloping phase of `NextIndex` (`main.tex:512`): probes exponentially growing indices
`cur = 1, 2, 4, ...` (clamped at `mMax`) until finding `q cur = true`, then invokes
`binSearchLoop` on `[prev, cur]`. -/
public def gallopLoop (q : ℕ → Bool × ℕ) (mMax prev cur calls : ℕ) : Option ℕ × ℕ :=
  let r := q cur
  let calls' := calls + r.2
  if r.1 then
    let b := binSearchLoop q prev cur calls'
    (some b.1, b.2)
  else if h : cur < mMax ∧ 0 < cur then
    gallopLoop q mMax cur (min (2 * cur) mMax) calls'
  else
    (none, calls')
termination_by mMax - cur
decreasing_by
  omega

/-- Full galloping + binary search (`NextIndex`, `main.tex:512`) over `[1, mMax]`. -/
public def gallopingSearch (q : ℕ → Bool × ℕ) (mMax : ℕ) : Option ℕ × ℕ :=
  if mMax = 0 then (none, 0)
  else gallopLoop q mMax 0 1 0

private theorem clog_le_log_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le

private theorem gallopLoop_spec (q : ℕ → Bool × ℕ) (mMax C : ℕ)
    (hC : ∀ i ≤ mMax, (q i).2 ≤ C) :
    ∀ (rem prev cur calls : ℕ), mMax - cur = rem →
      prev < cur → cur ≤ mMax → (q prev).1 = false →
      let res := gallopLoop q mMax prev cur calls
      (match res.1 with
        | none => (q mMax).1 = false
        | some i => prev < i ∧ i ≤ mMax ∧ (q i).1 = true ∧ (q (i - 1)).1 = false) ∧
      res.2 ≤ calls + ((Nat.log 2 mMax - Nat.log 2 cur + 2) + (Nat.log 2 mMax + 1)) * C := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro prev cur calls hrem hpc hcm hprev
    unfold gallopLoop
    dsimp only
    split_ifs with hqc hlt
    · have hb := binSearchLoop_spec q mMax C hC (cur - prev) prev cur (calls + (q cur).2)
        rfl hpc hcm hprev hqc
      have hclog_le : Nat.clog 2 (cur - prev) ≤ Nat.log 2 mMax + 1 :=
        (clog_le_log_add_one _).trans (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
      refine ⟨⟨hb.1, hb.2.1.trans hcm, hb.2.2.1, hb.2.2.2.1⟩, ?_⟩
      calc (binSearchLoop q prev cur (calls + (q cur).2)).2
          ≤ calls + (q cur).2 + Nat.clog 2 (cur - prev) * C := hb.2.2.2.2
        _ ≤ calls + C + (Nat.log 2 mMax + 1) * C := by nlinarith [hC cur hcm]
        _ ≤ calls + ((Nat.log 2 mMax - Nat.log 2 cur + 2) + (Nat.log 2 mMax + 1)) * C := by
            nlinarith
    · have hqf : (q cur).1 = false := Bool.eq_false_iff.mpr hqc
      set nxt := min (2 * cur) mMax
      have hcn : cur < nxt := by omega
      have hnm : nxt ≤ mMax := Nat.min_le_right _ _
      have hrem' : mMax - nxt < rem := by omega
      have hrec := ih (mMax - nxt) hrem' cur nxt (calls + (q cur).2) rfl hcn hnm hqf
      refine ⟨?_, ?_⟩
      · cases hres : (gallopLoop q mMax cur nxt (calls + (q cur).2)).1 with
        | none => simpa [hres] using hrec.1
        | some i =>
          have hi := hrec.1
          rw [hres] at hi
          exact ⟨lt_trans hpc hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩
      · by_cases h2 : 2 * cur ≤ mMax
        · have hnxt_eq : nxt = 2 * cur := Nat.min_eq_left h2
          have hlog_nxt : Nat.log 2 nxt = Nat.log 2 cur + 1 := by
            rw [hnxt_eq, mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
          have hlog_le : Nat.log 2 cur + 1 ≤ Nat.log 2 mMax := by
            rw [← hlog_nxt]; exact Nat.log_mono_right hnm
          have hstep : 1 + (Nat.log 2 mMax - Nat.log 2 nxt + 2) =
              Nat.log 2 mMax - Nat.log 2 cur + 2 := by omega
          calc (gallopLoop q mMax cur nxt (calls + (q cur).2)).2
              ≤ calls + (q cur).2 +
                  ((Nat.log 2 mMax - Nat.log 2 nxt + 2) + (Nat.log 2 mMax + 1)) * C := hrec.2
            _ ≤ calls + C +
                  ((Nat.log 2 mMax - Nat.log 2 nxt + 2) + (Nat.log 2 mMax + 1)) * C := by
                nlinarith [hC cur hcm]
            _ = calls +
                  ((1 + (Nat.log 2 mMax - Nat.log 2 nxt + 2)) + (Nat.log 2 mMax + 1)) * C := by
                ring
            _ = calls + ((Nat.log 2 mMax - Nat.log 2 cur + 2) + (Nat.log 2 mMax + 1)) * C := by
                rw [hstep]
        · have hnxt_eq : nxt = mMax := Nat.min_eq_right (by omega)
          have hlog_cm : Nat.log 2 cur ≤ Nat.log 2 mMax := Nat.log_mono_right hcm
          have hterm : (gallopLoop q mMax cur mMax (calls + (q cur).2)).2 ≤
              calls + (q cur).2 + (q mMax).2 + (Nat.log 2 mMax + 1) * C := by
            unfold gallopLoop
            dsimp only
            split_ifs with hqm hlt2
            · have hb := binSearchLoop_spec q mMax C hC (mMax - cur) cur mMax
                (calls + (q cur).2 + (q mMax).2) rfl (by omega) le_rfl hqf hqm
              have hclog_le : Nat.clog 2 (mMax - cur) ≤ Nat.log 2 mMax + 1 :=
                (clog_le_log_add_one _).trans
                  (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
              calc (binSearchLoop q cur mMax (calls + (q cur).2 + (q mMax).2)).2
                  ≤ calls + (q cur).2 + (q mMax).2 + Nat.clog 2 (mMax - cur) * C := hb.2.2.2.2
                _ ≤ calls + (q cur).2 + (q mMax).2 + (Nat.log 2 mMax + 1) * C := by
                    nlinarith
            · omega
            · nlinarith
          rw [hnxt_eq]
          calc (gallopLoop q mMax cur mMax (calls + (q cur).2)).2
              ≤ calls + (q cur).2 + (q mMax).2 + (Nat.log 2 mMax + 1) * C := hterm
            _ ≤ calls + C + C + (Nat.log 2 mMax + 1) * C := by
                nlinarith [hC cur hcm, hC mMax le_rfl]
            _ ≤ calls + ((Nat.log 2 mMax - Nat.log 2 cur + 2) + (Nat.log 2 mMax + 1)) * C := by
                nlinarith
    · have hqf : (q cur).1 = false := Bool.eq_false_iff.mpr hqc
      have hcur_eq : cur = mMax := by omega
      refine ⟨by simpa [hcur_eq] using hqf, ?_⟩
      calc calls + (q cur).2 ≤ calls + C := by linarith [hC cur hcm]
        _ ≤ calls + ((Nat.log 2 mMax - Nat.log 2 cur + 2) + (Nat.log 2 mMax + 1)) * C := by
            nlinarith

/-- Correctness of `gallopingSearch`: for any Boolean query `q` on `[0, mMax]` with
`q 0 = false`, it returns `none` iff `q mMax = false`, and returns `some i` with `1 ≤ i ≤ mMax`,
`q i = true`, and `q (i - 1) = false` otherwise. -/
public theorem gallopingSearch_spec (q : ℕ → Bool × ℕ) (mMax : ℕ)
    (h0 : (q 0).1 = false) :
    match (gallopingSearch q mMax).1 with
    | none => (q mMax).1 = false
    | some i => 1 ≤ i ∧ i ≤ mMax ∧ (q i).1 = true ∧ (q (i - 1)).1 = false := by
  unfold gallopingSearch
  split_ifs with hm
  · subst hm; exact h0
  · have hm_pos : 1 ≤ mMax := Nat.one_le_iff_ne_zero.mpr hm
    set C := (Finset.range (mMax + 1)).sup fun i => (q i).2
    have hC : ∀ i ≤ mMax, (q i).2 ≤ C := fun i hi =>
      Finset.le_sup (f := fun i => (q i).2) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have h := (gallopLoop_spec q mMax C hC (mMax - 1) 0 1 0 rfl (by omega) hm_pos h0).1
    cases hres : (gallopLoop q mMax 0 1 0).1 with
    | none => simpa [hres] using h
    | some i =>
      rw [hres] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Query-count bound for `gallopingSearch`: if each probe costs at most `C` SMT calls, then
`gallopingSearch` uses at most `(2 * Nat.log 2 mMax + 3) * C` SMT calls. -/
public theorem gallopingSearch_calls_le (q : ℕ → Bool × ℕ) (mMax C : ℕ)
    (hC : ∀ i, (q i).2 ≤ C)
    (h0 : (q 0).1 = false) :
    (gallopingSearch q mMax).2 ≤ (2 * Nat.log 2 mMax + 3) * C := by
  unfold gallopingSearch
  split_ifs with hm
  · simp
  · have hm_pos : 1 ≤ mMax := Nat.one_le_iff_ne_zero.mpr hm
    have h := (gallopLoop_spec q mMax C (fun i _ => hC i)
      (mMax - 1) 0 1 0 rfl (by omega) hm_pos h0).2
    simpa [Nat.log_one_right, show Nat.log 2 mMax + 2 + (Nat.log 2 mMax + 1) =
      2 * Nat.log 2 mMax + 3 by omega] using h

end GallopingSearch

/-! ### Single-Iteration Seed Space and Ladder Structure -/

section IterSeed

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Number of sub-levels per outer hash step for each hash family:
`1` for `ℋ_xor` (`[2]`), `4` for `ℋ_shift` (`[2, 4, 8, 16]`), and `5` for `ℋ_prime`
(`[2, 3, 5, 11, 17]`). -/
@[expose]
public def numSubLevels (fam : HashFamilyKind) : ℕ :=
  match fam with
  | .xor => 1
  | .shift => 4
  | .prime => 5

/-- Sub-level parameter `ℓ` for index `j : Fin (numSubLevels fam)`:
`1` for `ℋ_xor`; `1, 2, 3, 4` for `ℋ_shift`; `0, 1, 2, 3, 4` for `ℋ_prime`. -/
@[expose]
public def subEll (fam : HashFamilyKind) (j : Fin (numSubLevels fam)) : ℕ :=
  match fam with
  | .xor => 1
  | .shift => j.val + 1
  | .prime => j.val

/-- The last sub-level index `numSubLevels fam - 1` corresponds to the outer hash parameter
`pactInitEll fam`. -/
public theorem subEll_last (fam : HashFamilyKind) :
    subEll fam ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ = pactInitEll fam := by
  cases fam <;> rfl

/-- Every hash family has at most `4` extra fix-up sub-levels (`numSubLevels fam - 1 ≤ 4`). -/
public theorem numSubLevels_sub_one_le (fam : HashFamilyKind) : numSubLevels fam - 1 ≤ 4 := by
  cases fam <;> decide

/-- For `ℋ_xor`, the single sub-level range cardinality is `2`. -/
public theorem hashRangeCard_subEll_xor (j : Fin (numSubLevels .xor)) :
    hashRangeCard .xor (subEll .xor j) = 2 :=
  hashRangeCard_xor _

/-- For `ℋ_shift`, the sub-level range cardinality at index `j` is `2 ^ (j.val + 1)`. -/
public theorem hashRangeCard_subEll_shift (j : Fin (numSubLevels .shift)) :
    hashRangeCard .shift (subEll .shift j) = 2 ^ (j.val + 1) := by
  rw [hashRangeCard_shift]; rfl

/-- For `ℋ_prime`, the sub-level range cardinality at index `j` is `smallestPrimeGtPow j.val`. -/
public theorem hashRangeCard_subEll_prime (j : Fin (numSubLevels .prime)) :
    hashRangeCard .prime (subEll .prime j) = smallestPrimeGtPow j.val := by
  rw [hashRangeCard_prime]; rfl

/-- For `ℋ_shift`, every sub-level parameter `subEll .shift j` is strictly positive. -/
public theorem subEll_pos_of_shift (j : Fin (numSubLevels .shift)) :
    0 < subEll .shift j := by
  simp [subEll]

/-- Random hash-constraint seed sampled in one iteration of `pact`: an array of `mMax`
independent outer hash constraints `H_0, ..., H_{mMax - 1}` and independent fix-up hash
constraints `h^{(ℓ)}` for `FixLastHash`. -/
@[ext]
public structure IterSeed (w : S → ℕ) (fam : HashFamilyKind) (mMax : ℕ) where
  /-- Outer hash constraints `H_0, ..., H_{mMax - 1}` (each with parameter `pactInitEll fam`). -/
  outer : Fin mMax → SingleConstraint w fam (pactInitEll fam)
  /-- Independent fix-up hash constraints for `FixLastHash` (`j < numSubLevels fam - 1`). -/
  fix : ∀ j : Fin (numSubLevels fam - 1),
    SingleConstraint w fam (subEll fam ⟨j.val, by cases fam <;> omega⟩)

/-- Canonical equivalence between `IterSeed` and a product of finite function spaces. -/
@[expose]
public def iterSeedEquiv (w : S → ℕ) (fam : HashFamilyKind) (mMax : ℕ) :
    IterSeed w fam mMax ≃
      (Fin mMax → SingleConstraint w fam (pactInitEll fam)) ×
      (∀ j : Fin (numSubLevels fam - 1),
        SingleConstraint w fam (subEll fam ⟨j.val, by cases fam <;> omega⟩)) where
  toFun s := (s.outer, s.fix)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype S] [DecidableEq S] in
/-- Projection of `iterSeedEquiv` onto `(s.outer, s.fix)`. -/
public theorem iterSeedEquiv_apply (w : S → ℕ) (fam : HashFamilyKind) (mMax : ℕ)
    (s : IterSeed w fam mMax) :
    iterSeedEquiv w fam mMax s = (s.outer, s.fix) := by
  rfl

omit [Fintype S] [DecidableEq S] in
/-- Inverse of `iterSeedEquiv` reconstructs `IterSeed.mk`. -/
public theorem iterSeedEquiv_symm_apply (w : S → ℕ) (fam : HashFamilyKind) (mMax : ℕ)
    (p : (Fin mMax → SingleConstraint w fam (pactInitEll fam)) ×
      (∀ j : Fin (numSubLevels fam - 1),
        SingleConstraint w fam (subEll fam ⟨j.val, by cases fam <;> omega⟩))) :
    (iterSeedEquiv w fam mMax).symm p = ⟨p.1, p.2⟩ := by
  rfl

public instance instFintypeIterSeed (w : S → ℕ) (fam : HashFamilyKind) (mMax : ℕ) :
    Fintype (IterSeed w fam mMax) :=
  Fintype.ofEquiv _ (iterSeedEquiv w fam mMax).symm

public instance instNonemptyIterSeed (w : S → ℕ) (fam : HashFamilyKind) (mMax : ℕ) :
    Nonempty (IterSeed w fam mMax) :=
  ⟨(iterSeedEquiv w fam mMax).symm
    (fun _ => (Classical.choice inferInstance, Classical.choice inferInstance),
     fun _ => (Classical.choice inferInstance, Classical.choice inferInstance))⟩

/-- Prefix constraint `H_{[i]}`: conjunction of the first `i` outer hash constraints
`H_0 ∧ ... ∧ H_{i - 1}`. -/
@[expose]
public def outerPrefixHolds {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (i : ℕ) (σ : ProjAssign w) : Prop :=
  ∀ k : Fin mMax, k.val < i → (seed.outer k).holds σ

public instance instDecidableOuterPrefixHolds {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (i : ℕ) (σ : ProjAssign w) :
    Decidable (outerPrefixHolds seed i σ) :=
  inferInstanceAs (Decidable (∀ k : Fin mMax, k.val < i → (seed.outer k).holds σ))

omit [DecidableEq S] in
/-- Semantic characterization of `outerPrefixHolds`: all outer hash constraints `k < i` hold. -/
public theorem outerPrefixHolds_iff {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (i : ℕ) (σ : ProjAssign w) :
    outerPrefixHolds seed i σ ↔ ∀ k : Fin mMax, k.val < i → (seed.outer k).holds σ :=
  Iff.rfl

omit [DecidableEq S] in
/-- At depth `0`, `outerPrefixHolds` holds vacuously for every assignment. -/
public theorem outerPrefixHolds_zero {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (σ : ProjAssign w) :
    outerPrefixHolds seed 0 σ := by
  intro k hk; omega

omit [DecidableEq S] in
/-- Prefix constraints are monotone: adding more outer hashes shrinks the cell. -/
public theorem outerPrefixHolds_anti {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) {i j : ℕ} (hij : i ≤ j) {σ : ProjAssign w}
    (h : outerPrefixHolds seed j σ) : outerPrefixHolds seed i σ :=
  fun k hk => h k (lt_of_lt_of_le hk hij)

/-- Combined hash constraint at ladder level `(i, j)` (for `1 ≤ i ≤ mMax`):
if `j` is the top sub-level (`numSubLevels fam - 1`), this is `H_{[i]}`;
otherwise it is `H_{[i - 1]} ∧ h^{(subEll j)}`. -/
@[expose]
public def levelHolds {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (i : ℕ) (j : Fin (numSubLevels fam)) (σ : ProjAssign w) : Prop :=
  if h : j.val < numSubLevels fam - 1 then
    outerPrefixHolds seed (i - 1) σ ∧ (seed.fix ⟨j.val, h⟩).holds σ
  else
    outerPrefixHolds seed i σ

omit [DecidableEq S] in
/-- At a strict fix-up sub-level `j < numSubLevels fam - 1`, `levelHolds` conjoins `H_{[i-1]}`
with the fix-up constraint `seed.fix j`. -/
public theorem levelHolds_of_lt {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (i : ℕ) {j : Fin (numSubLevels fam)}
    (hj : j.val < numSubLevels fam - 1) (σ : ProjAssign w) :
    levelHolds seed i j σ ↔ outerPrefixHolds seed (i - 1) σ ∧ (seed.fix ⟨j.val, hj⟩).holds σ := by
  simp only [levelHolds, hj, ↓reduceDIte]

omit [DecidableEq S] in
/-- At the top sub-level `j = numSubLevels fam - 1`, `levelHolds` coincides with
`outerPrefixHolds seed i`. -/
public theorem levelHolds_last {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (i : ℕ) (σ : ProjAssign w) :
    levelHolds seed i ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ σ ↔
      outerPrefixHolds seed i σ := by
  have hnot : ¬ (numSubLevels fam - 1) < numSubLevels fam - 1 := lt_irrefl _
  simp only [levelHolds, hnot, ↓reduceDIte]

public instance instDecidableLevelHolds {w : S → ℕ} {fam : HashFamilyKind} {mMax : ℕ}
    (seed : IterSeed w fam mMax) (i : ℕ) (j : Fin (numSubLevels fam)) (σ : ProjAssign w) :
    Decidable (levelHolds seed i j σ) :=
  inferInstanceAs (Decidable (if h : j.val < numSubLevels fam - 1 then
    outerPrefixHolds seed (i - 1) σ ∧ (seed.fix ⟨j.val, h⟩).holds σ
  else
    outerPrefixHolds seed i σ))

/-- Exact cell cardinality `|Sol(F ∧ H_{(i, j)})_{↓ S}|` at ladder level `(i, j)`. -/
@[expose]
public noncomputable def levelCellCard {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) (seed : IterSeed w fam mMax)
    (i : ℕ) (j : Fin (numSubLevels fam)) : ℕ :=
  (F.projectedSol.filter (levelHolds seed i j)).card

/-- Cell cardinality characterization as a filtered cardinality over `F.projectedSol`. -/
public theorem levelCellCard_eq_card_filter {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) (seed : IterSeed w fam mMax)
    (i : ℕ) (j : Fin (numSubLevels fam)) :
    levelCellCard F seed i j = (F.projectedSol.filter (levelHolds seed i j)).card := by
  rfl

/-- At the top sub-level, `levelCellCard` is monotone decreasing in outer depth `i`. -/
public theorem levelCellCard_last_anti {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) (seed : IterSeed w fam mMax) {i₁ i₂ : ℕ}
    (h : i₁ ≤ i₂) :
    levelCellCard F seed i₂ ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ ≤
      levelCellCard F seed i₁ ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ := by
  refine Finset.card_le_card fun σ hσ => ?_
  rw [Finset.mem_filter] at hσ ⊢
  refine ⟨hσ.1, ?_⟩
  rw [levelHolds_last] at hσ ⊢
  exact outerPrefixHolds_anti seed h hσ.2

/-- Number of partitions `∏ p_r = P^{i - 1} * p_j` generated by the hashes at ladder level
`(i, j)` (`GetCount` multiplier, `main.tex:440`). -/
@[expose]
public def levelPartitions (fam : HashFamilyKind) (i : ℕ) (j : Fin (numSubLevels fam)) : ℕ :=
  outerRangeCard fam ^ (i - 1) * hashRangeCard fam (subEll fam j)

/-- Product formula for `levelPartitions`. -/
public theorem levelPartitions_eq_mul (fam : HashFamilyKind) (i : ℕ) (j : Fin (numSubLevels fam)) :
    levelPartitions fam i j = outerRangeCard fam ^ (i - 1) * hashRangeCard fam (subEll fam j) := by
  rfl

/-- At outer depth `i = 1`, `levelPartitions` equals the sub-level range cardinality. -/
public theorem levelPartitions_one (fam : HashFamilyKind) (j : Fin (numSubLevels fam)) :
    levelPartitions fam 1 j = hashRangeCard fam (subEll fam j) := by
  simp [levelPartitions]

/-- At the top sub-level `j_last` and `1 ≤ i`, `levelPartitions` equals `outerRangeCard fam ^ i`. -/
public theorem levelPartitions_last (fam : HashFamilyKind) {i : ℕ} (hi : 1 ≤ i) :
    levelPartitions fam i ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ =
      outerRangeCard fam ^ i := by
  unfold levelPartitions
  rw [subEll_last, ← outerRangeCard_eq_hashRangeCard, ← pow_succ, Nat.sub_add_cancel hi]

/-- Every ladder level has strictly positive partition count. -/
public theorem levelPartitions_pos (fam : HashFamilyKind) (i : ℕ) (j : Fin (numSubLevels fam)) :
    0 < levelPartitions fam i j :=
  Nat.mul_pos (pow_pos (lt_of_lt_of_le (by decide) (two_le_outerRangeCard fam)) _)
    (hashRangeCard_pos fam _)

/-- Maximum outer hash depth `mMax = totalBitWidth w + 2` for `pact`: ensures
`P ^ mMax ≥ 4 * 2 ^ totalBitWidth w ≥ 4 * |Sol(F)_{↓ S}|`. -/
@[expose]
public def pactMaxDepth (w : S → ℕ) : ℕ :=
  totalBitWidth w + 2

omit [DecidableEq S] in
/-- Explicit value of `pactMaxDepth w`. -/
public theorem pactMaxDepth_eq_add_two (w : S → ℕ) : pactMaxDepth w = totalBitWidth w + 2 := by
  rfl

omit [DecidableEq S] in
/-- `pactMaxDepth w` is always at least `1`. -/
public theorem one_le_pactMaxDepth (w : S → ℕ) : 1 ≤ pactMaxDepth w := by
  unfold pactMaxDepth; omega

omit [DecidableEq S] in
/-- `totalBitWidth w` is at most `pactMaxDepth w`. -/
public theorem totalBitWidth_le_pactMaxDepth (w : S → ℕ) : totalBitWidth w ≤ pactMaxDepth w := by
  unfold pactMaxDepth; omega

end IterSeed

/-! ### Algorithm 2 (`FixLastHash`): Repaired Implementation and Literal Pseudocode -/

section FixLastHash

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Descending loop of repaired `FixLastHash` (`main.tex:436`, `main.tex:442-461`):
tests fix-up sub-levels `rem - 1, rem - 2, ..., 0` in descending order, updating `(curJ, curC)`
whenever `SaturatingCounter` returns `some c` (`< thresh`) and returning `(curJ, curC, calls)`
as soon as a sub-level saturates (`none` / `⊤`) or the loop completes. -/
public def fixLastHashLoop {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    {F : HybridFormula S w Cont} (oracle : SMTOracle F) (seed : IterSeed w fam mMax)
    (i thresh : ℕ) :
    (rem : ℕ) → rem ≤ numSubLevels fam - 1 → Fin (numSubLevels fam) → ℕ → ℕ →
      Fin (numSubLevels fam) × ℕ × ℕ
  | 0, _, curJ, curC, calls => (curJ, curC, calls)
  | rem + 1, hrem, curJ, curC, calls =>
    let jNext : Fin (numSubLevels fam) := ⟨rem, by omega⟩
    let r := saturatingCounter oracle (levelHolds seed i jNext) thresh
    match r.1 with
    | some c => fixLastHashLoop oracle seed i thresh rem (by omega) jNext c (calls + r.2)
    | none => (curJ, curC, calls + r.2)

/-- Repaired `FixLastHash(F, S, C, H, i, ℓ)` (`main.tex:436`, Algorithm 2): returns the final
sub-level `jOut`, exact cell count `cOut < thresh`, and accumulated SMT solver calls.
For `ℋ_xor`, `numSubLevels .xor - 1 = 0`, so it returns immediately with `0` extra calls. -/
public def fixLastHash {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    {F : HybridFormula S w Cont} (oracle : SMTOracle F) (seed : IterSeed w fam mMax)
    (i cInit thresh : ℕ) : Fin (numSubLevels fam) × ℕ × ℕ :=
  fixLastHashLoop oracle seed i thresh (numSubLevels fam - 1) le_rfl
    ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ cInit 0

private theorem fixLastHashLoop_spec {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    {F : HybridFormula S w Cont} (oracle : SMTOracle F) (seed : IterSeed w fam mMax)
    (i thresh : ℕ) :
    ∀ (rem : ℕ) (hrem : rem ≤ numSubLevels fam - 1) (curJ : Fin (numSubLevels fam))
      (curC calls : ℕ),
      curJ.val = rem →
      curC = levelCellCard F seed i curJ →
      curC < thresh →
      (∀ m : Fin (numSubLevels fam), curJ.val ≤ m.val → levelCellCard F seed i m < thresh) →
      let res := fixLastHashLoop oracle seed i thresh rem hrem curJ curC calls
      res.2.1 = levelCellCard F seed i res.1 ∧
      res.2.1 < thresh ∧
      (∀ m : Fin (numSubLevels fam), res.1.val ≤ m.val → levelCellCard F seed i m < thresh) ∧
      (∀ hpos : 0 < res.1.val,
        thresh ≤ levelCellCard F seed i ⟨res.1.val - 1, by omega⟩) ∧
      res.2.2 ≤ calls + rem * thresh := by
  intro rem
  induction rem with
  | zero =>
    intro hrem curJ curC calls hcurJ hcurC hlt hall
    dsimp only [fixLastHashLoop]
    refine ⟨hcurC, hlt, hall, fun hpos => by omega, by omega⟩
  | succ rem ih =>
    intro hrem curJ curC calls hcurJ hcurC hlt hall
    let jNext : Fin (numSubLevels fam) := ⟨rem, by omega⟩
    have hsat := saturatingCounter_result oracle (levelHolds seed i jNext) thresh
    have hcalls := saturatingCounter_calls_le oracle (levelHolds seed i jNext) thresh
    cases hres : (saturatingCounter oracle (levelHolds seed i jNext) thresh).1 with
    | none =>
      have hstep : fixLastHashLoop oracle seed i thresh (rem + 1) hrem curJ curC calls =
          (curJ, curC, calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2) := by
        simp only [fixLastHashLoop]
        change (match (saturatingCounter oracle (levelHolds seed i jNext) thresh).1 with
          | some c => fixLastHashLoop oracle seed i thresh rem (by omega) jNext c
              (calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2)
          | none => (curJ, curC, calls +
              (saturatingCounter oracle (levelHolds seed i jNext) thresh).2)) = _
        rw [hres]
      simp only [hstep]
      rw [hres] at hsat
      have hge : thresh ≤ levelCellCard F seed i jNext := by
        unfold levelCellCard
        by_contra hlt'
        push Not at hlt'
        simp only [hlt', ↓reduceIte] at hsat
        cases hsat
      refine ⟨hcurC, hlt, hall, fun _ => ?_, ?_⟩
      · have hj : (⟨curJ.val - 1, by omega⟩ : Fin (numSubLevels fam)) = jNext := by
          ext; simp [jNext, hcurJ]
        rwa [hj]
      · nlinarith
    | some c =>
      have hstep : fixLastHashLoop oracle seed i thresh (rem + 1) hrem curJ curC calls =
          fixLastHashLoop oracle seed i thresh rem (by omega) jNext c
            (calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2) := by
        simp only [fixLastHashLoop]
        change (match (saturatingCounter oracle (levelHolds seed i jNext) thresh).1 with
          | some c => fixLastHashLoop oracle seed i thresh rem (by omega) jNext c
              (calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2)
          | none => (curJ, curC, calls +
              (saturatingCounter oracle (levelHolds seed i jNext) thresh).2)) = _
        rw [hres]
      simp only [hstep]
      rw [hres] at hsat
      have hc_lt : levelCellCard F seed i jNext < thresh := by
        unfold levelCellCard
        by_contra hge
        simp only [hge, ↓reduceIte] at hsat
        cases hsat
      have hc_eq : c = levelCellCard F seed i jNext := by
        unfold levelCellCard at hc_lt ⊢
        simp only [hc_lt, ↓reduceIte] at hsat
        exact Option.some.inj hsat
      have hall' : ∀ m : Fin (numSubLevels fam),
          jNext.val ≤ m.val → levelCellCard F seed i m < thresh := by
        intro m hm
        rcases eq_or_lt_of_le hm with heq | hltm
        · have hmeq : m = jNext := Fin.ext heq.symm
          rwa [hmeq]
        · exact hall m (by simp [jNext] at hltm; omega)
      have hrec := ih (by omega) jNext c (calls + (saturatingCounter oracle
        (levelHolds seed i jNext) thresh).2) rfl hc_eq (hc_eq ▸ hc_lt) hall'
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      calc (fixLastHashLoop oracle seed i thresh rem _ jNext c
            (calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2)).2.2
          ≤ calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2 +
              rem * thresh := hrec.2.2.2.2
        _ ≤ calls + thresh + rem * thresh := by linarith
        _ = calls + (rem + 1) * thresh := by ring

/-- Complete specification of repaired `fixLastHash`: given
`cInit = levelCellCard F seed i jLast < thresh`, `fixLastHash` returns `(jOut, cOut, calls)` such
that `cOut = levelCellCard F seed i jOut < thresh`, every `m ≥ jOut` has cell size `< thresh`, and
if `jOut > 0` then `jOut - 1` has cell size `≥ thresh`. -/
public theorem fixLastHash_spec {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    {F : HybridFormula S w Cont} (oracle : SMTOracle F) (seed : IterSeed w fam mMax)
    (i cInit thresh : ℕ)
    (hcInit : cInit = levelCellCard F seed i ⟨numSubLevels fam - 1, by cases fam <;> decide⟩)
    (hlt : cInit < thresh) :
    let res := fixLastHash oracle seed i cInit thresh
    res.2.1 = levelCellCard F seed i res.1 ∧
    res.2.1 < thresh ∧
    (∀ m : Fin (numSubLevels fam), res.1.val ≤ m.val → levelCellCard F seed i m < thresh) ∧
    (∀ hpos : 0 < res.1.val,
      thresh ≤ levelCellCard F seed i ⟨res.1.val - 1, by omega⟩) ∧
    res.2.2 ≤ (numSubLevels fam - 1) * thresh := by
  have hall : ∀ m : Fin (numSubLevels fam),
      numSubLevels fam - 1 ≤ m.val → levelCellCard F seed i m < thresh := by
    intro m hm
    have hmeq : m = ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ := Fin.ext (by
      have := m.isLt; dsimp only; omega)
    rw [hmeq, ← hcInit]
    exact hlt
  have h := fixLastHashLoop_spec oracle seed i thresh (numSubLevels fam - 1) le_rfl
    ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ cInit 0 rfl hcInit hlt hall
  simpa [fixLastHash] using h

/-- Exact SMT call upper bound of `fixLastHash` (independent of input invariants): at most
`(numSubLevels fam - 1) * thresh` SMT calls. -/
public theorem fixLastHash_calls_le {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    {F : HybridFormula S w Cont} (oracle : SMTOracle F) (seed : IterSeed w fam mMax)
    (i cInit thresh : ℕ) :
    (fixLastHash oracle seed i cInit thresh).2.2 ≤ (numSubLevels fam - 1) * thresh := by
  suffices h : ∀ (rem : ℕ) (hrem : rem ≤ numSubLevels fam - 1)
      (curJ : Fin (numSubLevels fam)) (curC calls : ℕ),
      (fixLastHashLoop oracle seed i thresh rem hrem curJ curC calls).2.2 ≤
        calls + rem * thresh by
    simpa [fixLastHash] using h (numSubLevels fam - 1) le_rfl
      ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ cInit 0
  intro rem
  induction rem with
  | zero => intro _ _ _ calls; simp [fixLastHashLoop]
  | succ rem ih =>
    intro hrem curJ curC calls
    dsimp only [fixLastHashLoop]
    set jNext : Fin (numSubLevels fam) := ⟨rem, by omega⟩
    have hc := saturatingCounter_calls_le oracle (levelHolds seed i jNext) thresh
    cases hres : (saturatingCounter oracle (levelHolds seed i jNext) thresh).1 with
    | none => dsimp only; nlinarith
    | some c =>
      dsimp only
      have hrec := ih (by omega) jNext c
        (calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2)
      calc (fixLastHashLoop oracle seed i thresh rem _ jNext c
            (calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2)).2.2
          ≤ calls + (saturatingCounter oracle (levelHolds seed i jNext) thresh).2 +
              rem * thresh := hrec
        _ ≤ calls + thresh + rem * thresh := by linarith
        _ = calls + (rem + 1) * thresh := by ring

/-- Literal pseudocode translation of Algorithm 2 (`FixLastHash`, `main.tex:442-461`) for
`ℋ_shift` with `ℓ = 4`: halves `ℓ ← ⌊ℓ / 2⌋` (`4 → 2 → 1`) while `ℓ > 1`, returning
`some (ℓ, c)` if `SaturatingCounter` saturates (`⊤`), and returning `none` (`⊥`, `main.tex:459`)
upon normal loop termination when `ℓ = 1` also yields `c < thresh`. -/
public def fixLastHashLiteralShift {w : S → ℕ} {Cont : Type*} {mMax : ℕ}
    {F : HybridFormula S w Cont} (oracle : SMTOracle F) (seed : IterSeed w .shift mMax)
    (i cInit thresh : ℕ) : Option (ℕ × ℕ) :=
  -- Iteration 1: `ℓ ← ⌊4 / 2⌋ = 2` (sub-level index 1 in `[1, 2, 3, 4]`).
  match (saturatingCounter oracle (levelHolds seed i ⟨1, by decide⟩) thresh).1 with
  | none => some (4, cInit)
  | some c2 =>
    -- Iteration 2: `ℓ ← ⌊2 / 2⌋ = 1` (sub-level index 0 in `[1, 2, 3, 4]`).
    match (saturatingCounter oracle (levelHolds seed i ⟨0, by decide⟩) thresh).1 with
    | none => some (2, c2)
    | some _ =>
      -- Loop condition `ℓ > 1` is now false (`1 > 1` is false); line 459 executes `return ⊥`.
      none

/-- Literal Algorithm 2 (`fixLastHashLiteralShift`, `main.tex:442-461`) returns `none` (`⊥`)
whenever both the `ℓ = 2` cell and the `ℓ = 1` cell have fewer than `thresh` projected
solutions. -/
public theorem fixLastHashLiteralShift_eq_none_of_small {w : S → ℕ} {Cont : Type*} {mMax : ℕ}
    {F : HybridFormula S w Cont} (oracle : SMTOracle F) (seed : IterSeed w .shift mMax)
    (i cInit thresh : ℕ)
    (h2 : levelCellCard F seed i ⟨1, by decide⟩ < thresh)
    (h1 : levelCellCard F seed i ⟨0, by decide⟩ < thresh) :
    fixLastHashLiteralShift oracle seed i cInit thresh = none := by
  unfold levelCellCard at h2 h1
  unfold fixLastHashLiteralShift
  rw [saturatingCounter_result]
  simp only [h2, ↓reduceIte]
  rw [saturatingCounter_result]
  simp only [h1, ↓reduceIte]

end FixLastHash

/-! ### Algorithm 1 (`pact`, `main.tex:398-425`) -/

section PactAlgorithm

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- One iteration of the main loop of `pact` (Algorithm 1, `main.tex:410-422`), returning
`(estimate, smtCalls)` for a given random seed `seed : IterSeed w fam mMax`. -/
@[expose]
public noncomputable def pactSingleIter {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε : ℝ) (fam : HashFamilyKind)
    (mMax : ℕ) (seed : IterSeed w fam mMax) : ℕ × ℕ :=
  let thresh := pactThreshNat ε
  let q : ℕ → Bool × ℕ := fun i =>
    let r := saturatingCounter oracle (outerPrefixHolds seed i) thresh
    (r.1.isSome, r.2)
  let gs := gallopingSearch q mMax
  match gs.1 with
  | none => (0, gs.2)
  | some i =>
    let ri := saturatingCounter oracle (outerPrefixHolds seed i) thresh
    match ri.1 with
    | none => (0, gs.2 + ri.2)
    | some cInit =>
      let fx := fixLastHash oracle seed i cInit thresh
      (fx.2.1 * levelPartitions fam i fx.1, gs.2 + ri.2 + fx.2.2)

/-- Deterministic SMT call upper bound for one iteration of `pact` when
`F.projectedCount ≥ thresh`. -/
public theorem pactSingleIter_calls_le {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε : ℝ) (fam : HashFamilyKind)
    (mMax : ℕ) (seed : IterSeed w fam mMax)
    (hlarge : pactThreshNat ε ≤ F.projectedCount) :
    (pactSingleIter F oracle ε fam mMax seed).2 ≤
      (2 * Nat.log 2 mMax + 4 + (numSubLevels fam - 1)) * pactThreshNat ε := by
  set thresh := pactThreshNat ε
  let q : ℕ → Bool × ℕ := fun i =>
    let r := saturatingCounter oracle (outerPrefixHolds seed i) thresh
    (r.1.isSome, r.2)
  have hC : ∀ i, (q i).2 ≤ thresh := fun i =>
    saturatingCounter_calls_le oracle (outerPrefixHolds seed i) thresh
  have h0 : (q 0).1 = false := by
    dsimp only [q]
    rw [saturatingCounter_result]
    have hfilt0 : F.projectedSol.filter (outerPrefixHolds seed 0) = F.projectedSol := by
      ext σ; simp [outerPrefixHolds]
    rw [hfilt0, F.card_projectedSol]
    have hnot : ¬ F.projectedCount < thresh := not_lt.mpr hlarge
    simp only [hnot, ↓reduceIte]; rfl
  have hgs : (gallopingSearch q mMax).2 ≤ (2 * Nat.log 2 mMax + 3) * thresh :=
    gallopingSearch_calls_le q mMax thresh hC h0
  unfold pactSingleIter
  change (match (gallopingSearch q mMax).1 with
    | none => (0, (gallopingSearch q mMax).2)
    | some i =>
      let ri := saturatingCounter oracle (outerPrefixHolds seed i) thresh
      match ri.1 with
      | none => (0, (gallopingSearch q mMax).2 + ri.2)
      | some cInit =>
        let fx := fixLastHash oracle seed i cInit thresh
        (fx.2.1 * levelPartitions fam i fx.1, (gallopingSearch q mMax).2 + ri.2 + fx.2.2)).2 ≤ _
  cases (gallopingSearch q mMax).1 with
  | none =>
    dsimp only
    calc (gallopingSearch q mMax).2 ≤ (2 * Nat.log 2 mMax + 3) * thresh := hgs
      _ ≤ (2 * Nat.log 2 mMax + 4 + (numSubLevels fam - 1)) * thresh := by nlinarith
  | some i =>
    dsimp only
    have hri := saturatingCounter_calls_le oracle (outerPrefixHolds seed i) thresh
    cases (saturatingCounter oracle (outerPrefixHolds seed i) thresh).1 with
    | none =>
      dsimp only
      calc (gallopingSearch q mMax).2 +
            (saturatingCounter oracle (outerPrefixHolds seed i) thresh).2
          ≤ (2 * Nat.log 2 mMax + 3) * thresh + thresh := by linarith
        _ ≤ (2 * Nat.log 2 mMax + 4 + (numSubLevels fam - 1)) * thresh := by nlinarith
    | some cInit =>
      dsimp only
      have hfx := fixLastHash_calls_le oracle seed i cInit thresh
      calc (gallopingSearch q mMax).2 +
            (saturatingCounter oracle (outerPrefixHolds seed i) thresh).2 +
            (fixLastHash oracle seed i cInit thresh).2.2
          ≤ (2 * Nat.log 2 mMax + 3) * thresh + thresh + (numSubLevels fam - 1) * thresh := by
            linarith
        _ = (2 * Nat.log 2 mMax + 4 + (numSubLevels fam - 1)) * thresh := by ring

/-- Full deterministic execution of `pact(F, S, ε, δ, family)` (Algorithm 1, `main.tex:398-425`)
given a vector of `pactIters δ fam` independent random iteration seeds, returning
`(estimate, totalSMTCalls)`. -/
@[expose]
public noncomputable def pactRun {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε δ : ℝ) (fam : HashFamilyKind)
    (seeds : Fin (pactIters δ fam) → IterSeed w fam (pactMaxDepth w)) : ℕ × ℕ :=
  let thresh := pactThreshNat ε
  let r0 := saturatingCounter oracle (fun _ => True) thresh
  match r0.1 with
  | some c0 => (c0, r0.2)
  | none =>
    let runs := fun k => pactSingleIter F oracle ε fam (pactMaxDepth w) (seeds k)
    (findMedian (fun k => (runs k).1), r0.2 + ∑ k, (runs k).2)

/-- Output probability distribution of `pact(F, S, ε, δ, family)` (Algorithm 1, `main.tex:398-425`)
over `pactIters δ fam` independent uniformly sampled hash-constraint seeds. -/
@[expose]
public noncomputable def pactDist {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε δ : ℝ) (fam : HashFamilyKind) :
    PMF ℕ :=
  (Cslib.Probability.PMF.pi fun _ : Fin (pactIters δ fam) =>
    Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam (pactMaxDepth w))).map
    fun seeds => (pactRun F oracle ε δ fam seeds).1

/-- Exact structural specification of the count returned by `pactSingleIter` when
`F.projectedCount ≥ pactThreshNat ε`: either the deepest outer cell `mMax` is still large, or
`pactSingleIter` stops at a transition depth `1 ≤ i ≤ mMax` and fix-up sub-level `j` where the
estimate equals `levelCellCard F seed i j * levelPartitions fam i j`, the chosen cell is strictly
below `pactThreshNat ε`, and the immediately coarser outer/sub-level cells are `≥ pactThreshNat ε`.
-/
public theorem pactSingleIter_spec {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε : ℝ) (fam : HashFamilyKind)
    (mMax : ℕ) (seed : IterSeed w fam mMax)
    (hlarge : pactThreshNat ε ≤ F.projectedCount) :
    (¬ levelCellCard F seed mMax ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ <
        pactThreshNat ε) ∨
    (∃ (i : ℕ) (j : Fin (numSubLevels fam)),
      1 ≤ i ∧ i ≤ mMax ∧
      (pactSingleIter F oracle ε fam mMax seed).1 =
        levelCellCard F seed i j * levelPartitions fam i j ∧
      levelCellCard F seed i j < pactThreshNat ε ∧
      levelCellCard F seed i ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ < pactThreshNat ε ∧
      (2 ≤ i → ¬ levelCellCard F seed (i - 1)
          ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ < pactThreshNat ε) ∧
      (∀ hj : 0 < j.val,
        ¬ levelCellCard F seed i ⟨j.val - 1, by omega⟩ < pactThreshNat ε)) := by
  set thresh := pactThreshNat ε
  set jLast : Fin (numSubLevels fam) := ⟨numSubLevels fam - 1, by cases fam <;> decide⟩
  let q : ℕ → Bool × ℕ := fun i =>
    let r := saturatingCounter oracle (outerPrefixHolds seed i) thresh
    (r.1.isSome, r.2)
  have hq_iff : ∀ i, (q i).1 = true ↔
      (F.projectedSol.filter (outerPrefixHolds seed i)).card < thresh := by
    intro i
    dsimp only [q]
    rw [saturatingCounter_result]
    split_ifs with hlt <;> simp [hlt]
  have hq_last : ∀ i, (F.projectedSol.filter (outerPrefixHolds seed i)).card =
      levelCellCard F seed i jLast := by
    intro i
    unfold levelCellCard
    congr 1; ext σ
    simp only [Finset.mem_filter, jLast, levelHolds_last]
  have h0 : (q 0).1 = false := by
    rw [Bool.eq_false_iff, ne_eq, hq_iff]
    have hfilt0 : F.projectedSol.filter (outerPrefixHolds seed 0) = F.projectedSol := by
      ext σ; simp [outerPrefixHolds_zero]
    rw [hfilt0, F.card_projectedSol]
    exact not_lt.mpr hlarge
  have hgs := gallopingSearch_spec q mMax h0
  unfold pactSingleIter
  change (¬ levelCellCard F seed mMax jLast < thresh) ∨
    (∃ (i : ℕ) (j : Fin (numSubLevels fam)),
      1 ≤ i ∧ i ≤ mMax ∧
      (match (gallopingSearch q mMax).1 with
        | none => (0, (gallopingSearch q mMax).2)
        | some i =>
          let ri := saturatingCounter oracle (outerPrefixHolds seed i) thresh
          match ri.1 with
          | none => (0, (gallopingSearch q mMax).2 + ri.2)
          | some cInit =>
            let fx := fixLastHash oracle seed i cInit thresh
            (fx.2.1 * levelPartitions fam i fx.1, (gallopingSearch q mMax).2 + ri.2 + fx.2.2)).1 =
        levelCellCard F seed i j * levelPartitions fam i j ∧
      levelCellCard F seed i j < thresh ∧
      levelCellCard F seed i jLast < thresh ∧
      (2 ≤ i → ¬ levelCellCard F seed (i - 1) jLast < thresh) ∧
      (∀ hj : 0 < j.val, ¬ levelCellCard F seed i ⟨j.val - 1, by omega⟩ < thresh))
  cases hres : (gallopingSearch q mMax).1 with
  | none =>
    rw [hres] at hgs
    left
    rw [← hq_last, ← hq_iff, hgs]; decide
  | some i =>
    rw [hres] at hgs
    obtain ⟨hi1, him, hqi, hqi_prev⟩ := hgs
    have hlt_i : levelCellCard F seed i jLast < thresh := by
      rw [← hq_last]; exact (hq_iff i).mp hqi
    have hsat_i : (saturatingCounter oracle (outerPrefixHolds seed i) thresh).1 =
        some (levelCellCard F seed i jLast) := by
      rw [saturatingCounter_result, hq_last]
      simp only [hlt_i, ↓reduceIte]
    have hfx := fixLastHash_spec oracle seed i (levelCellCard F seed i jLast) thresh rfl hlt_i
    set fx := fixLastHash oracle seed i (levelCellCard F seed i jLast) thresh
    right
    refine ⟨i, fx.1, hi1, him, ?_, hfx.1 ▸ hfx.2.1, hlt_i, ?_, ?_⟩
    · dsimp only
      rw [hsat_i]
      dsimp only
      rw [hfx.1]
    · intro _
      rw [← hq_last, ← hq_iff, hqi_prev]; decide
    · intro hj
      exact not_lt.mpr (hfx.2.2.2.1 hj)

/-- When `F.projectedCount < pactThreshNat ε`, `pactRun` returns the exact count
`F.projectedCount`. -/
public theorem pactRun_fst_of_lt {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε δ : ℝ) (fam : HashFamilyKind)
    (seeds : Fin (pactIters δ fam) → IterSeed w fam (pactMaxDepth w))
    (hsmall : F.projectedCount < pactThreshNat ε) :
    (pactRun F oracle ε δ fam seeds).1 = F.projectedCount := by
  have hr0 := saturatingCounter_result oracle (fun _ => True) (pactThreshNat ε)
  have hfilt : (F.projectedSol.filter (fun _ => True)).card = F.projectedCount := by
    simp [F.card_projectedSol]
  have hres0 : (saturatingCounter oracle (fun _ => True) (pactThreshNat ε)).1 =
      some F.projectedCount := by
    rw [hr0, hfilt]; simp [hsmall]
  unfold pactRun
  dsimp only
  rw [hres0]

/-- When `pactThreshNat ε ≤ F.projectedCount`, `pactRun` returns the median of the `pactIters`
independent `pactSingleIter` estimates. -/
public theorem pactRun_fst_of_le {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε δ : ℝ) (fam : HashFamilyKind)
    (seeds : Fin (pactIters δ fam) → IterSeed w fam (pactMaxDepth w))
    (hlarge : pactThreshNat ε ≤ F.projectedCount) :
    (pactRun F oracle ε δ fam seeds).1 =
      findMedian fun k => (pactSingleIter F oracle ε fam (pactMaxDepth w) (seeds k)).1 := by
  have hr0 := saturatingCounter_result oracle (fun _ => True) (pactThreshNat ε)
  have hfilt : (F.projectedSol.filter (fun _ => True)).card = F.projectedCount := by
    simp [F.card_projectedSol]
  have hres0 : (saturatingCounter oracle (fun _ => True) (pactThreshNat ε)).1 = none := by
    rw [hr0, hfilt]; simp [not_lt.mpr hlarge]
  unfold pactRun
  dsimp only
  rw [hres0]

/-- Deterministic worst-case SMT solver query bound for `pact` on every random seed vector: at most
`(1 + pactIters δ fam * (2 * Nat.log 2 (totalBitWidth w + 2) + 4 + (numSubLevels fam - 1))) *`
`pactThreshNat ε` calls to the SMT oracle. -/
public theorem pactRun_calls_le {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) (ε δ : ℝ) (fam : HashFamilyKind)
    (seeds : Fin (pactIters δ fam) → IterSeed w fam (pactMaxDepth w)) :
    (pactRun F oracle ε δ fam seeds).2 ≤
      (1 + pactIters δ fam *
        (2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1))) * pactThreshNat ε := by
  unfold pactRun
  dsimp only
  have hr0_res := saturatingCounter_result oracle (fun _ => True) (pactThreshNat ε)
  have hr0_calls := saturatingCounter_calls_le oracle (fun _ => True) (pactThreshNat ε)
  cases h0 : (saturatingCounter oracle (fun _ => True) (pactThreshNat ε)).1 with
  | some c0 =>
    dsimp only
    calc (saturatingCounter oracle (fun _ => True) (pactThreshNat ε)).2
        ≤ pactThreshNat ε := hr0_calls
      _ ≤ (1 + pactIters δ fam *
          (2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1))) * pactThreshNat ε :=
        Nat.le_mul_of_pos_left _ (by omega)
  | none =>
    dsimp only
    rw [h0] at hr0_res
    have hlarge : pactThreshNat ε ≤ F.projectedCount := by
      by_contra hlt
      push Not at hlt
      have hfilt : (F.projectedSol.filter (fun _ => True)).card < pactThreshNat ε := by
        simpa [F.card_projectedSol] using hlt
      simp only [hfilt, ↓reduceIte] at hr0_res
      cases hr0_res
    have hsum : ∑ k : Fin (pactIters δ fam),
        (pactSingleIter F oracle ε fam (pactMaxDepth w) (seeds k)).2 ≤
        pactIters δ fam *
          ((2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1)) * pactThreshNat ε) := by
      calc ∑ k : Fin (pactIters δ fam),
            (pactSingleIter F oracle ε fam (pactMaxDepth w) (seeds k)).2
          ≤ ∑ _k : Fin (pactIters δ fam),
              (2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1)) * pactThreshNat ε :=
            Finset.sum_le_sum fun k _ =>
              pactSingleIter_calls_le F oracle ε fam (pactMaxDepth w) (seeds k) hlarge
        _ = pactIters δ fam *
              ((2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1)) *
                pactThreshNat ε) := by
            simp [Finset.sum_const]
    calc (saturatingCounter oracle (fun _ => True) (pactThreshNat ε)).2 +
          ∑ k : Fin (pactIters δ fam),
            (pactSingleIter F oracle ε fam (pactMaxDepth w) (seeds k)).2
        ≤ pactThreshNat ε + pactIters δ fam *
            ((2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1)) * pactThreshNat ε) := by
          linarith
      _ = (1 + pactIters δ fam *
            (2 * Nat.log 2 (pactMaxDepth w) + 4 + (numSubLevels fam - 1))) * pactThreshNat ε := by
          ring

end PactAlgorithm

end Papers.arxiv_2507_18612
