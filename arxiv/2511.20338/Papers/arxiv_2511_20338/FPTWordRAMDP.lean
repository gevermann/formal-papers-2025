module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.FPTWordRAMLayout
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic-Programming Entry Computation on the Word-RAM (Lemma 4)

Implements the read-only Word-RAM subroutine `dpEntryProg` that computes a single DP table entry
`B[ψ, t] = min_{ψ' ∈ φ₂(G_{t-1})} (B[ψ', t - 1] + Cost(ψ', ψ))` together with an attaining
predecessor index in `(2 * n + 1) * |φ₂(G_{t-1})|` memory queries, and certifies **Lemma 4**
(`lem:table_B`, `main.tex:478–487`) as a standalone uniform flat Word-RAM program in `O(n · 2^k)`
instructions.

## Main definitions

* `Papers.arxiv_2511_20338.hammingStep`
* `Papers.arxiv_2511_20338.dpEntryStep`
* `Papers.arxiv_2511_20338.dpEntryProg`
* `Papers.arxiv_2511_20338.encodeDPEntryInput`
* `Papers.arxiv_2511_20338.dpEntryWorkspace`
* `Papers.arxiv_2511_20338.dpEntryStandaloneProg`

## Main results

* `Papers.arxiv_2511_20338.dpTable_le_mul`
* `Papers.arxiv_2511_20338.dpEntryProg_realizes`
* `Papers.arxiv_2511_20338.dpEntryProg_spec_and_cost`
* `Papers.arxiv_2511_20338.validHistory_dpEntryProg`
* `Papers.arxiv_2511_20338.lemma_4_dpEntry_wordRAM`
* `Papers.arxiv_2511_20338.lemma_4_dpEntry_wordRAM_pos`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] StateTransitionSpec.clientState
  runClient_read runClient_write runClient_allocDirty runClient_ite
  StateTransitionSpec.clientState_map memoryCost_bind' memoryCost_pure memoryCost_ite

/-! ### Upper Bound on DP Table Values -/

/-- Every entry `dpTable 𝒢 hBip t ht ψ` on `Fin n` is bounded above by `t * n`. -/
theorem dpTable_le_mul {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ s, DecidableRel (𝒢.snapshot s).Adj] (hBip : 𝒢.IsAlwaysBipartite) :
    ∀ (t : ℕ) (ht : t < T) (ψ : Fin n → Bool), dpTable 𝒢 hBip t ht ψ ≤ t * n
  | 0, _, _ => by simp [dpTable_zero]
  | t + 1, ht, ψ => by
    rw [dpTable_succ]
    have hne : (properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)).Nonempty :=
      (properColoringsFinset_nonempty_iff _).mpr
        ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨t, by omega⟩)
    obtain ⟨ψ', hψ'⟩ := hne
    have hinf := Finset.inf'_le
      (f := fun φ => dpTable 𝒢 hBip t (by omega) φ + hammingDist φ ψ) hψ'
    have ih := dpTable_le_mul 𝒢 hBip t (by omega) ψ'
    have hhd : hammingDist ψ' ψ ≤ n := by
      simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := ψ') (y := ψ))
    have hmul : (t + 1) * n = t * n + n := by ring
    omega

/-! ### Hamming Distance Loop `hammingStep` -/

/-- Single vertex step computing the Hamming distance between two `0`/`1` arrays at
`prevRowBase` and `curRowBase`. -/
@[expose] def hammingStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((prevRowBase, curRowBase), (v, acc)) => do
    let a ← Memory.read (prevRowBase + v)
    let b ← Memory.read (curRowBase + v)
    if a = b then
      pure (v + 1, acc)
    else
      pure (v + 1, acc + 1)

private theorem hammingStep_realizes :
    Realizes .exact hammingStep
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((prevRowBase, curRowBase), (v, acc)) := d
        Fits w (prevRowBase + v) ∧ Fits w (curRowBase + v) ∧
          Fits w (v + 1) ∧ Fits w (acc + 1))
      (fun _ _ => 0) := by
  unfold hammingStep
  realize
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4

private theorem hammingStep_basic (prevRowBase curRowBase v acc : ℕ) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (hammingStep ((prevRowBase, curRowBase), (v, acc)))
    res.1 = v + 1 ∧
    res.2 = acc + (if s.mem (prevRowBase + v) = s.mem (curRowBase + v) then 0 else 1) ∧
    (Memory.spec 0).clientState s (hammingStep ((prevRowBase, curRowBase), (v, acc))) = s ∧
    memoryCost (hammingStep ((prevRowBase, curRowBase), (v, acc))) s = 2 := by
  unfold hammingStep
  simp only [client_simps]
  by_cases h : s.mem (prevRowBase + v) = s.mem (curRowBase + v)
  · simp only [h, ↓reduceIte, client_simps, add_zero]
    exact ⟨trivial, trivial, trivial, trivial⟩
  · simp only [h, ↓reduceIte, client_simps]
    exact ⟨trivial, trivial, trivial, trivial⟩

private theorem hammingLoop_spec (prevRowBase curRowBase n : ℕ) (s : Memory.State) :
    let prog := iterate hammingStep (prevRowBase, curRowBase) n (0, 0)
    (Memory.spec 0).clientResult s prog =
      (n, ∑ v : Fin n, if s.mem (prevRowBase + v.1) = s.mem (curRowBase + v.1) then 0 else 1) ∧
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 2 * n := by
  have hinv : ∀ rem v acc (t : Memory.State), v + rem = n →
      let prog := iterate hammingStep (prevRowBase, curRowBase) rem (v, acc)
      (Memory.spec 0).clientResult t prog =
        (n, acc + ∑ x : Fin n, if v ≤ x.1 then
          (if t.mem (prevRowBase + x.1) = t.mem (curRowBase + x.1) then 0 else 1) else 0) ∧
      (Memory.spec 0).clientState t prog = t ∧
      memoryCost prog t ≤ 2 * rem := by
    intro rem
    induction rem with
    | zero =>
      intro v acc t hsum
      have hvn : v = n := by omega
      subst hvn
      have hzero : (∑ x : Fin v, if v ≤ x.1 then
          (if t.mem (prevRowBase + x.1) = t.mem (curRowBase + x.1) then 0 else 1) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Nat.not_le.mpr x.isLt]
      simp only [iterate, client_simps, hzero, add_zero]
      exact ⟨trivial, trivial, Nat.zero_le _⟩
    | succ rem ih =>
      intro v acc t hsum
      dsimp only [iterate]
      have hb := hammingStep_basic prevRowBase curRowBase v acc t
      have hres_eq : (Memory.spec 0).clientResult t
          (hammingStep ((prevRowBase, curRowBase), (v, acc))) =
          (v + 1, acc + if t.mem (prevRowBase + v) = t.mem (curRowBase + v) then 0 else 1) :=
        Prod.ext hb.1 hb.2.1
      rw [clientResult_bind, clientState_bind, memoryCost_bind', hres_eq, hb.2.2.1, hb.2.2.2]
      obtain ⟨hr, hs, hc⟩ := ih (v + 1) _ t (by omega)
      refine ⟨?_, hs, by omega⟩
      rw [hr]
      congr 1
      have hv_lt : v < n := by omega
      let vf : Fin n := ⟨v, hv_lt⟩
      have hsplit : ∀ x : Fin n,
          (if v ≤ x.1 then
            (if t.mem (prevRowBase + x.1) = t.mem (curRowBase + x.1) then 0 else 1) else 0) =
          (if x = vf then
            (if t.mem (prevRowBase + v) = t.mem (curRowBase + v) then 0 else 1) else 0) +
          (if v + 1 ≤ x.1 then
            (if t.mem (prevRowBase + x.1) = t.mem (curRowBase + x.1) then 0 else 1) else 0) := by
        intro x
        by_cases hx : x = vf
        · subst hx; simp [vf]
        · have hne : x.1 ≠ v := fun h => hx (Fin.ext h)
          by_cases hle : v ≤ x.1
          · have hle' : v + 1 ≤ x.1 := by omega
            simp [hx, hle, hle']
          · have hnot' : ¬ v + 1 ≤ x.1 := by omega
            simp [hx, hle, hnot']
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      omega
  obtain ⟨hr, hs, hc⟩ := hinv n 0 0 s (Nat.zero_add n)
  exact ⟨by simpa using hr, hs, hc⟩

private theorem hammingLoop_dist_eq {n : ℕ} {prevRowBase curRowBase : ℕ} {s : Memory.State}
    (hp : ∀ v : Fin n, s.mem (prevRowBase + v.1) ≤ 1)
    (hc : ∀ v : Fin n, s.mem (curRowBase + v.1) ≤ 1) :
    (∑ v : Fin n, if s.mem (prevRowBase + v.1) = s.mem (curRowBase + v.1) then 0 else 1) =
      hammingDist (fun v : Fin n => s.mem (prevRowBase + v.1) == 1)
        (fun v : Fin n => s.mem (curRowBase + v.1) == 1) := by
  rw [hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 := hp v
  have h2 := hc v
  have hiff : s.mem (prevRowBase + v.1) = s.mem (curRowBase + v.1) ↔
      (s.mem (prevRowBase + v.1) == 1) = (s.mem (curRowBase + v.1) == 1) := by
    have ha : s.mem (prevRowBase + v.1) = 0 ∨ s.mem (prevRowBase + v.1) = 1 := by omega
    have hb : s.mem (curRowBase + v.1) = 0 ∨ s.mem (curRowBase + v.1) = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  by_cases heq : s.mem (prevRowBase + v.1) = s.mem (curRowBase + v.1)
  · simp [heq]
  · have hbe : (s.mem (prevRowBase + v.1) == 1) ≠ (s.mem (curRowBase + v.1) == 1) :=
      mt hiff.mpr heq
    simp [heq, hbe]

private theorem hammingLoop_sum_le (prevRowBase curRowBase n : ℕ) (s : Memory.State) :
    (∑ v : Fin n, if s.mem (prevRowBase + v.1) = s.mem (curRowBase + v.1) then 0 else 1) ≤ n := by
  calc (∑ v : Fin n, if s.mem (prevRowBase + v.1) = s.mem (curRowBase + v.1) then 0 else 1)
      ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => by split_ifs <;> omega
    _ = n := by simp

private theorem validHistory_hammingLoop {w prevRowBase curRowBase n : ℕ} {s : Memory.State}
    (hp : prevRowBase + n ≤ s.frontier) (hc : curRowBase + n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (iterate hammingStep (prevRowBase, curRowBase) n (0, 0))) := by
  have hinv : ∀ rem v acc, v + rem = n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (iterate hammingStep (prevRowBase, curRowBase) rem (v, acc))) := by
    intro rem
    induction rem with
    | zero => intro v acc _; exact validHistory_pure w s (v, acc)
    | succ rem ih =>
      intro v acc hsum
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s
            (hammingStep ((prevRowBase, curRowBase), (v, acc)))) := by
        unfold hammingStep
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        split_ifs <;> exact validHistory_pure w s _
      refine validHistory_bind_step hstep ?_
      have hb := hammingStep_basic prevRowBase curRowBase v acc s
      rw [hb.2.2.1]
      have hres : ((Memory.spec 0).clientResult s
          (hammingStep ((prevRowBase, curRowBase), (v, acc)))).1 = v + 1 := hb.1
      set res := (Memory.spec 0).clientResult s
        (hammingStep ((prevRowBase, curRowBase), (v, acc)))
      have hpair : res = (res.1, res.2) := rfl
      rw [hpair, hres]
      exact ih (v + 1) res.2 (by omega)
  exact hinv n 0 0 (Nat.zero_add n)

/-! ### Single DP Entry Scan `dpEntryProg` -/

/-- One previous-colouring evaluation step of `dpEntryProg`: reads `B[m, t - 1]`, computes
`hammingDist(prevCol_m, curCol)` in `2 * n` reads, and updates `(bestCost, bestPred)`. -/
@[expose] def dpEntryStep :
    ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | (((n, costCap), (curRowBase, prevDpBase)), ((m, rowBase), (bestCost, bestPred))) => do
    let dpVal ← Memory.read (prevDpBase + m)
    let hres ← iterate hammingStep (rowBase, curRowBase) n (0, 0)
    let dist := hres.2
    if dpVal ≤ costCap then
      let cand := dpVal + dist
      if m = 0 then
        pure ((m + 1, rowBase + n), (cand, m))
      else if cand < bestCost then
        pure ((m + 1, rowBase + n), (cand, m))
      else
        pure ((m + 1, rowBase + n), (bestCost, bestPred))
    else
      pure ((m + 1, rowBase + n), (bestCost, bestPred))

private theorem dpEntryStep_realizes :
    Realizes .exact dpEntryStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ =>
        let (((n, costCap), (curRowBase, prevDpBase)), ((m, rowBase), (_, _))) := d
        Fits w (prevDpBase + m + 1) ∧ Fits w (curRowBase + n) ∧
          Fits w (rowBase + n) ∧ Fits w (costCap + n))
      (fun _ _ => 0) := by
  unfold dpEntryStep
  realize [hammingStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨n, costCap⟩, ⟨curRowBase, prevDpBase⟩⟩, ⟨⟨m, rowBase⟩, ⟨bestCost, bestPred⟩⟩⟩
    dsimp only at *
    obtain ⟨hdp, hcur, hrow, hcap⟩ := h
    try exact hdp.of_le (by omega)
    try exact hrow.of_le (by omega)
    try (rw [(hammingLoop_spec rowBase curRowBase n s).1]
         exact hcap.of_le (Nat.add_le_add (by omega) (hammingLoop_sum_le rowBase curRowBase n s)))
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ) _ => st.1 + rem = n ∧ st.2 ≤ st.1) ?_ ⟨Nat.zero_add n, le_rfl⟩
  intro rem st t ⟨hsum, hacc⟩
  have hb := hammingStep_basic rowBase curRowBase st.1 st.2 t
  dsimp only at hb ⊢
  refine ⟨⟨hrow.of_le (by omega), hcur.of_le (by omega),
    hrow.of_le (by omega), hrow.of_le (by omega)⟩, ?_, ?_⟩
  · rw [hb.1]; omega
  · rw [hb.1, hb.2.1]; split_ifs <;> omega

private theorem dpEntryStep_basic
    (ctx : (ℕ × ℕ) × (ℕ × ℕ)) (st : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (dpEntryStep (ctx, st))
    res.1.1 = st.1.1 + 1 ∧
    res.1.2 = st.1.2 + ctx.1.1 ∧
    (Memory.spec 0).clientState s (dpEntryStep (ctx, st)) = s ∧
    memoryCost (dpEntryStep (ctx, st)) s ≤ 2 * ctx.1.1 + 1 := by
  rcases ctx with ⟨⟨n, costCap⟩, ⟨curRowBase, prevDpBase⟩⟩
  rcases st with ⟨⟨m, rowBase⟩, ⟨bestCost, bestPred⟩⟩
  unfold dpEntryStep
  simp only [client_simps]
  obtain ⟨hr, hs, hc⟩ := hammingLoop_spec rowBase curRowBase n s
  dsimp only [StateTransitionSpec.clientState] at hs
  rw [hr, hs]
  split_ifs <;> simp only [client_simps] <;> exact ⟨trivial, trivial, trivial, by omega⟩

/-- Read-only Word-RAM subroutine computing
`min_{m < prevCount} (prevDp[m] + dist(prevCol_m, curCol))` and an attaining index `m < prevCount`
in `(2 * n + 1) * prevCount` memory queries. -/
@[expose] def dpEntryProg : (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase)) => do
    let res ← iterate dpEntryStep ((n, costCap), (curRowBase, prevDpBase))
      prevCount ((0, prevColsBase), (0, 0))
    pure res.2

/-- Unconditional syntactic upper bounds on `dpEntryProg`'s output `(bestCost, bestPred)` and
read-only state preservation for arbitrary memory contents. -/
theorem dpEntryProg_result_le
    (d : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    let (((n, prevCount), costCap), ((_, _), _)) := d
    let res := (Memory.spec 0).clientResult s (dpEntryProg d)
    res.1 ≤ costCap + n ∧ res.2 ≤ prevCount ∧
    (Memory.spec 0).clientState s (dpEntryProg d) = s ∧
    memoryCost (dpEntryProg d) s ≤ (2 * n + 1) * prevCount := by
  rcases d with ⟨⟨⟨n, prevCount⟩, costCap⟩, ⟨⟨curRowBase, prevDpBase⟩, prevColsBase⟩⟩
  let ctx := ((n, costCap), (curRowBase, prevDpBase))
  have hinv := iterate_invariant_of dpEntryStep ctx
    (fun rem st t => t = s ∧ st.1.1 + rem = prevCount ∧
      st.2.1 ≤ costCap + n ∧ st.2.2 ≤ prevCount)
    (fun rem st t ⟨ht, hsum, hbc, hbp⟩ => by
      subst t
      rcases st with ⟨⟨m, rowBase⟩, ⟨bestCost, bestPred⟩⟩
      dsimp only at hsum hbc hbp ⊢
      obtain ⟨hr, hs, _⟩ := hammingLoop_spec rowBase curRowBase n s
      have hdist := hammingLoop_sum_le rowBase curRowBase n s
      unfold dpEntryStep
      simp only [ctx, client_simps]
      dsimp only [StateTransitionSpec.clientState] at hs
      rw [hr, hs]
      split_ifs <;> simp only [client_simps] <;> exact ⟨trivial, by omega, by omega, by omega⟩)
    (n := prevCount) (a := ((0, prevColsBase), (0, 0))) (s := s)
    ⟨rfl, Nat.zero_add prevCount, Nat.zero_le _, Nat.zero_le _⟩
  have hcost : memoryCost (iterate dpEntryStep ctx prevCount ((0, prevColsBase), (0, 0))) s ≤
      (2 * n + 1) * prevCount :=
    memoryCost_iterate_le_of dpEntryStep (2 * n + 1) ctx
      (fun st t => (dpEntryStep_basic ctx st t).2.2.2) prevCount ((0, prevColsBase), (0, 0)) s
  dsimp only [dpEntryProg]
  simp only [client_simps]
  dsimp only [ctx, StateTransitionSpec.clientState] at hinv hcost
  exact ⟨hinv.2.2.1, hinv.2.2.2, hinv.1, by omega⟩

theorem dpEntryProg_realizes :
    Realizes .exact dpEntryProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase)) := d
        Fits w (curRowBase + n) ∧ Fits w (prevDpBase + prevCount) ∧
          Fits w (prevColsBase + prevCount * n) ∧ Fits w (costCap + n))
      (fun _ _ => 0) := by
  unfold dpEntryProg
  realize [dpEntryStep_realizes]
  rcases d with ⟨⟨⟨n, prevCount⟩, costCap⟩, ⟨⟨curRowBase, prevDpBase⟩, prevColsBase⟩⟩
  obtain ⟨hcur, hdp, hcols, hcap⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : (ℕ × ℕ) × (ℕ × ℕ)) _ =>
      st.1.1 + rem = prevCount ∧ st.1.2 = prevColsBase + st.1.1 * n)
    ?_ ⟨Nat.zero_add prevCount, by simp⟩
  intro rem st t ⟨hsum, hrow⟩
  have hb := dpEntryStep_basic ((n, costCap), (curRowBase, prevDpBase)) st t
  dsimp only at hb ⊢
  have hmul_le : st.1.1 * n + n ≤ prevCount * n := by
    have h1 : (st.1.1 + 1) * n ≤ prevCount * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  refine ⟨⟨hdp.of_le (by omega), hcur, hcols.of_le (by omega), hcap⟩, ?_, ?_⟩
  · rw [hb.1]; omega
  · rw [hb.1, hb.2.1, hrow]; ring

theorem validHistory_dpEntryProg {w n prevCount costCap curRowBase prevDpBase prevColsBase : ℕ}
    {s : Memory.State}
    (hcur : curRowBase + n ≤ s.frontier)
    (hdp : prevDpBase + prevCount ≤ s.frontier)
    (hcols : prevColsBase + prevCount * n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (dpEntryProg (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase)))) := by
  unfold dpEntryProg
  refine validHistory_bind_step ?_ (validHistory_pure w _ _)
  have hinv : ∀ rem st, st.1.1 + rem = prevCount → st.1.2 = prevColsBase + st.1.1 * n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (iterate dpEntryStep ((n, costCap), (curRowBase, prevDpBase)) rem st)) := by
    intro rem
    induction rem with
    | zero => intro st _ _; exact validHistory_pure w s st
    | succ rem ih =>
      rintro ⟨⟨m, rowBase⟩, ⟨bestCost, bestPred⟩⟩ hsum hrow
      dsimp only at hsum hrow
      have hrow_le : rowBase + n ≤ s.frontier := by
        have h1 : (m + 1) * n ≤ prevCount * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s
            (dpEntryStep (((n, costCap), (curRowBase, prevDpBase)),
              ((m, rowBase), (bestCost, bestPred))))) := by
        unfold dpEntryStep
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_bind_step (validHistory_hammingLoop hrow_le hcur) ?_
        rw [(hammingLoop_spec rowBase curRowBase n s).2.1]
        dsimp only
        split_ifs <;> exact validHistory_pure w s _
      refine validHistory_bind_step hstep ?_
      have hb := dpEntryStep_basic ((n, costCap), (curRowBase, prevDpBase))
        ((m, rowBase), (bestCost, bestPred)) s
      dsimp only at hb
      rw [hb.2.2.1]
      exact ih _ (by rw [hb.1]; omega) (by rw [hb.1, hb.2.1, hrow]; ring)
  exact hinv prevCount ((0, prevColsBase), (0, 0)) (Nat.zero_add prevCount) (by simp)

/-- Full functional specification, read-only state preservation, and `(2 * n + 1) * prevCount`
memory-query cost bound for `dpEntryProg`. -/
theorem dpEntryProg_spec_and_cost {n prevCount costCap curRowBase prevDpBase prevColsBase : ℕ}
    {s : Memory.State} (hpos : 0 < prevCount)
    (hcap : ∀ m < prevCount, s.mem (prevDpBase + m) ≤ costCap)
    (hcur01 : ∀ v : Fin n, s.mem (curRowBase + v.1) ≤ 1)
    (hprev01 : ∀ m < prevCount, ∀ v : Fin n, s.mem (prevColsBase + m * n + v.1) ≤ 1) :
    let d := (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase))
    let res := (Memory.spec 0).clientResult s (dpEntryProg d)
    let curCol : Fin n → Bool := fun v => s.mem (curRowBase + v.1) == 1
    let prevCol : ℕ → Fin n → Bool := fun m v => s.mem (prevColsBase + m * n + v.1) == 1
    res.2 < prevCount ∧
    res.1 = s.mem (prevDpBase + res.2) + hammingDist (prevCol res.2) curCol ∧
    (∀ m < prevCount, res.1 ≤ s.mem (prevDpBase + m) + hammingDist (prevCol m) curCol) ∧
    (Memory.spec 0).clientState s (dpEntryProg d) = s ∧
    memoryCost (dpEntryProg d) s ≤ (2 * n + 1) * prevCount := by
  let ctx := ((n, costCap), (curRowBase, prevDpBase))
  let curCol : Fin n → Bool := fun v => s.mem (curRowBase + v.1) == 1
  let prevCol : ℕ → Fin n → Bool := fun m v => s.mem (prevColsBase + m * n + v.1) == 1
  let Inv : ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → Prop := fun rem st t =>
    t = s ∧ st.1.1 + rem = prevCount ∧ st.1.2 = prevColsBase + st.1.1 * n ∧
    (0 < st.1.1 →
      st.2.2 < st.1.1 ∧
      st.2.1 = s.mem (prevDpBase + st.2.2) + hammingDist (prevCol st.2.2) curCol ∧
      ∀ j < st.1.1, st.2.1 ≤ s.mem (prevDpBase + j) + hammingDist (prevCol j) curCol)
  have hstep : ∀ rem st t, Inv (rem + 1) st t →
      Inv rem ((Memory.spec 0).clientResult t (dpEntryStep (ctx, st)))
        ((Memory.spec 0).clientState t (dpEntryStep (ctx, st))) := by
    rintro rem ⟨⟨m, rowBase⟩, ⟨bestCost, bestPred⟩⟩ t ⟨ht, hsum, hrow, hopt⟩
    subst t
    dsimp only at hsum hrow hopt
    have hm_lt : m < prevCount := by omega
    have hdp_le : s.mem (prevDpBase + m) ≤ costCap := hcap m hm_lt
    obtain ⟨hr, hs, _⟩ := hammingLoop_spec rowBase curRowBase n s
    have hdist : (∑ v : Fin n, if s.mem (rowBase + v.1) = s.mem (curRowBase + v.1) then 0 else 1) =
        hammingDist (prevCol m) curCol := by
      rw [hrow]
      exact hammingLoop_dist_eq (hprev01 m hm_lt) hcur01
    have hrow_next : rowBase + n = prevColsBase + (m + 1) * n := by rw [hrow]; ring
    dsimp only [Inv, ctx]
    unfold dpEntryStep
    simp only [client_simps]
    dsimp only [StateTransitionSpec.clientState] at hs
    rw [hr, hs, hdist]
    simp only [hdp_le, ↓reduceIte, client_simps]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, client_simps]
      refine ⟨trivial, by omega, hrow_next, fun _ => ⟨Nat.zero_lt_one, trivial, fun j hj => ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact le_rfl
    · simp only [hm0, ↓reduceIte, client_simps]
      obtain ⟨hp_lt, hp_eq, hp_min⟩ := hopt (by omega)
      by_cases hlt : s.mem (prevDpBase + m) + hammingDist (prevCol m) curCol < bestCost
      · simp only [hlt, ↓reduceIte, client_simps]
        refine ⟨trivial, by omega, hrow_next, fun _ => ⟨by omega, trivial, fun j hj => ?_⟩⟩
        by_cases hjm : j < m
        · exact (le_of_lt hlt).trans (hp_min j hjm)
        · have hjeq : j = m := by omega
          subst hjeq; exact le_rfl
      · simp only [hlt, ↓reduceIte, client_simps]
        refine ⟨trivial, by omega, hrow_next, fun _ => ⟨by omega, hp_eq, fun j hj => ?_⟩⟩
        by_cases hjm : j < m
        · exact hp_min j hjm
        · have hjeq : j = m := by omega
          subst hjeq; omega
  have hfinal := iterate_invariant_of dpEntryStep ctx Inv hstep
    (n := prevCount) (a := ((0, prevColsBase), (0, 0))) (s := s)
    ⟨rfl, Nat.zero_add prevCount, by simp, fun h => absurd h (Nat.lt_irrefl _)⟩
  have hcost : memoryCost (iterate dpEntryStep ctx prevCount ((0, prevColsBase), (0, 0))) s ≤
      (2 * n + 1) * prevCount :=
    memoryCost_iterate_le_of dpEntryStep (2 * n + 1) ctx
      (fun st t => (dpEntryStep_basic ctx st t).2.2.2) prevCount ((0, prevColsBase), (0, 0)) s
  obtain ⟨hst_eq, hsumF, _, hoptF⟩ := hfinal
  have hmF : ((Memory.spec 0).clientResult s
      (iterate dpEntryStep ctx prevCount ((0, prevColsBase), (0, 0)))).1.1 = prevCount := by omega
  obtain ⟨hp_lt, hp_eq, hp_min⟩ := hoptF (by omega)
  rw [hmF] at hp_lt hp_min
  dsimp only [dpEntryProg]
  simp only [client_simps]
  dsimp only [ctx, StateTransitionSpec.clientState] at hst_eq hp_lt hp_eq hp_min hcost
  exact ⟨hp_lt, hp_eq, hp_min, hst_eq, by omega⟩

/-! ### Standalone Word-RAM Certification of Lemma 4 (`lem:table_B`) -/

/-- Flat Word-RAM input encoding for **Lemma 4** (`lem:table_B`, `main.tex:478–487`):
`[n, prevCount, costCap] ++ curCol ++ prevDp ++ prevCols`. -/
@[expose] def encodeDPEntryInput {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ s, DecidableRel (𝒢.snapshot s).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (t : ℕ) (ht : t + 1 < T) (ψ : Fin n → Bool) {prevCount : ℕ}
    (enumPrev : Fin prevCount ≃
      {c // c ∈ properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)}) : List ℕ :=
  [n, prevCount, t * n] ++
    ((List.finRange n).map fun v => if ψ v then 1 else 0) ++
    ((List.finRange prevCount).map fun m => dpTable 𝒢 hBip t (by omega) (enumPrev m).1) ++
    ((List.finRange prevCount).flatMap fun m =>
      (List.finRange n).map fun v => if (enumPrev m).1 v then 1 else 0)

/-- Word-size bound required by `dpEntryStandaloneProg` on `encodeDPEntryInput`. -/
@[expose] def dpEntryWorkspace (n t k : ℕ) : ℕ :=
  4 + n + 2 ^ k + 2 ^ k * n + (t + 1) * n

/-- Explicit formula for `dpEntryWorkspace`. -/
theorem dpEntryWorkspace_eq_add (n t k : ℕ) :
    dpEntryWorkspace n t k = 4 + n + 2 ^ k + 2 ^ k * n + (t + 1) * n := rfl

theorem length_encodeDPEntryInput {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ s, DecidableRel (𝒢.snapshot s).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (t : ℕ) (ht : t + 1 < T) (ψ : Fin n → Bool) {prevCount : ℕ}
    (enumPrev : Fin prevCount ≃
      {c // c ∈ properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)}) :
    (encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev).length =
      3 + n + prevCount + prevCount * n := by
  have hflat : ((List.finRange prevCount).flatMap fun m =>
      (List.finRange n).map fun v => if (enumPrev m).1 v then 1 else 0).length =
      prevCount * n := by
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate]
  simp only [encodeDPEntryInput, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange, hflat]

private theorem init_mem_succ_dp (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) :
    (Memory.State.init L).mem (idx + 1) = L[idx]'hidx := by
  change (if idx + 1 = 0 then L.length else L.getD (idx + 1 - 1) 0) = L[idx]'hidx
  simp [List.getElem?_eq_getElem hidx]

private theorem inputFits_encodeDPEntryInput {n T w k : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ s, DecidableRel (𝒢.snapshot s).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (t : ℕ) (ht : t + 1 < T) (ψ : Fin n → Bool) {prevCount : ℕ}
    (enumPrev : Fin prevCount ≃
      {c // c ∈ properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)})
    (hcnt : prevCount ≤ 2 ^ k) (hw : Fits w (dpEntryWorkspace n t k)) :
    InputFits w (encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev) := by
  have hmul : prevCount * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hcnt
  refine ⟨hw.of_le (by
    rw [length_encodeDPEntryInput]; dsimp only [dpEntryWorkspace]; omega), fun x hx => ?_⟩
  simp only [encodeDPEntryInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_finRange, true_and, List.mem_flatMap] at hx
  rcases hx with (((rfl | rfl | rfl) | ⟨v, rfl⟩) | ⟨m, rfl⟩) | ⟨m, v, rfl⟩
  · exact hw.of_le (by dsimp only [dpEntryWorkspace]; omega)
  · exact hw.of_le (by dsimp only [dpEntryWorkspace]; omega)
  · exact hw.of_le (by dsimp only [dpEntryWorkspace]; nlinarith)
  · exact hw.of_le (by dsimp only [dpEntryWorkspace]; split_ifs <;> omega)
  · have hle := dpTable_le_mul 𝒢 hBip t (by omega) (enumPrev m).1
    exact hw.of_le (by dsimp only [dpEntryWorkspace]; nlinarith)
  · exact hw.of_le (by dsimp only [dpEntryWorkspace]; split_ifs <;> omega)

/-- Standalone top-level `Memory.Prog` certifying **Lemma 4**
(`lem:table_B`, `main.tex:478–487`). -/
@[expose] def dpEntryStandaloneProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let prevCount ← Memory.read 2
  let costCap ← Memory.read 3
  let res ← dpEntryProg (((n, prevCount), costCap), ((4, 4 + n), 4 + n + prevCount))
  pure res.1

private theorem dpEntryStandaloneProg_realizes :
    Realizes .exact dpEntryStandaloneProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        let n := s.mem 1
        let prevCount := s.mem 2
        let costCap := s.mem 3
        Fits w (4 + n + prevCount + prevCount * n) ∧ Fits w (costCap + n))
      (fun _ _ => 0) := by
  unfold dpEntryStandaloneProg
  realize [dpEntryProg_realizes]
  all_goals
    obtain ⟨h1, h2⟩ := h
    first | exact h1.of_le (by omega) | exact h2.of_le (by omega)

private theorem dpEntryStandaloneProg_eval (s : Memory.State) :
    let n := s.mem 1
    let prevCount := s.mem 2
    let costCap := s.mem 3
    (Memory.spec 0).clientResult s (dpEntryStandaloneProg ()) =
      ((Memory.spec 0).clientResult s
        (dpEntryProg (((n, prevCount), costCap), ((4, 4 + n), 4 + n + prevCount)))).1 ∧
    memoryCost (dpEntryStandaloneProg ()) s =
      3 + memoryCost
        (dpEntryProg (((n, prevCount), costCap), ((4, 4 + n), 4 + n + prevCount))) s := by
  unfold dpEntryStandaloneProg
  simp only [client_simps]
  exact ⟨trivial, by omega⟩

private theorem validHistory_dpEntryStandaloneProg {w : ℕ} {s : Memory.State}
    (hfr : 4 + s.mem 1 + s.mem 2 + s.mem 2 * s.mem 1 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dpEntryStandaloneProg ())) := by
  unfold dpEntryStandaloneProg
  refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
    (validHistory_read_bind (by omega) ?_))
  refine validHistory_bind_step
    (validHistory_dpEntryProg (by omega) (by omega) (by omega))
    (validHistory_pure w _ _)

private theorem encodeDPEntryInput_mem {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ s, DecidableRel (𝒢.snapshot s).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (t : ℕ) (ht : t + 1 < T) (ψ : Fin n → Bool) {prevCount : ℕ}
    (enumPrev : Fin prevCount ≃
      {c // c ∈ properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)}) :
    let s₀ := Memory.State.init (encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev)
    s₀.mem 1 = n ∧ s₀.mem 2 = prevCount ∧ s₀.mem 3 = t * n ∧
    (∀ v : Fin n, s₀.mem (4 + v.1) = if ψ v then 1 else 0) ∧
    (∀ m : Fin prevCount,
      s₀.mem (4 + n + m.1) = dpTable 𝒢 hBip t (by omega) (enumPrev m).1) ∧
    (∀ (m : Fin prevCount) (v : Fin n),
      s₀.mem (4 + n + prevCount + m.1 * n + v.1) = if (enumPrev m).1 v then 1 else 0) := by
  let words := encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev
  let s₀ := Memory.State.init words
  have hlen : words.length = 3 + n + prevCount + prevCount * n :=
    length_encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev
  let p1 := [n, prevCount, t * n]
  let p2 := (List.finRange n).map fun v => if ψ v then 1 else 0
  let p3 := (List.finRange prevCount).map fun m => dpTable 𝒢 hBip t (by omega) (enumPrev m).1
  let p4 := (List.finRange prevCount).flatMap fun m =>
    (List.finRange n).map fun v => if (enumPrev m).1 v then 1 else 0
  have hp4_len : p4.length = prevCount * n := by
    dsimp only [p4]; rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro v
    have hidx : 3 + v.1 < words.length := by rw [hlen]; omega
    have haddr : 4 + v.1 = 3 + v.1 + 1 := by omega
    rw [haddr, init_mem_succ_dp words (3 + v.1) hidx]
    have hlt1 : 3 + v.1 < (p1 ++ p2 ++ p3).length := by simp [p1, p2, p3]; omega
    have hlt2 : 3 + v.1 < (p1 ++ p2).length := by simp [p1, p2]; omega
    have hstep1 : words[3 + v.1]'hidx = (p1 ++ p2 ++ p3)[3 + v.1]'hlt1 := by
      simpa only [words, encodeDPEntryInput, p1, p2, p3, p4] using List.getElem_append_left hlt1
    rw [hstep1, List.getElem_append_left hlt2, List.getElem_append_right (by simp [p1])]
    simp [p1, p2]
  · intro m
    have hidx : 3 + n + m.1 < words.length := by rw [hlen]; omega
    have haddr : 4 + n + m.1 = 3 + n + m.1 + 1 := by omega
    rw [haddr, init_mem_succ_dp words (3 + n + m.1) hidx]
    have hlt1 : 3 + n + m.1 < (p1 ++ p2 ++ p3).length := by simp [p1, p2, p3]; omega
    have hstep1 : words[3 + n + m.1]'hidx = (p1 ++ p2 ++ p3)[3 + n + m.1]'hlt1 := by
      simpa only [words, encodeDPEntryInput, p1, p2, p3, p4] using List.getElem_append_left hlt1
    rw [hstep1, List.getElem_append_right (by simp [p1, p2]; omega)]
    have hsub : 3 + n + m.1 - (p1 ++ p2).length = m.1 := by simp [p1, p2]; omega
    simp_rw [hsub]
    simp [p3]
  · intro m v
    have hmn : m.1 * n + v.1 < prevCount * n := by
      have : (m.1 + 1) * n ≤ prevCount * n := Nat.mul_le_mul_right n (by omega)
      nlinarith [v.isLt]
    let idx := 3 + n + prevCount + (m.1 * n + v.1)
    have hidx : idx < words.length := by rw [hlen]; dsimp only [idx]; omega
    have haddr : 4 + n + prevCount + m.1 * n + v.1 = idx + 1 := by dsimp only [idx]; omega
    rw [haddr, init_mem_succ_dp words idx hidx]
    have hge1 : (p1 ++ p2 ++ p3).length ≤ idx := by simp [p1, p2, p3, idx]; omega
    have hstep1 : words[idx]'hidx = p4[idx - (p1 ++ p2 ++ p3).length]'(by
        rw [hp4_len]; simp [p1, p2, p3, idx]; omega) := by
      simpa only [words, encodeDPEntryInput, p1, p2, p3, p4] using List.getElem_append_right hge1
    rw [hstep1]
    have hsub : idx - (p1 ++ p2 ++ p3).length = m.1 * n + v.1 := by simp [p1, p2, p3, idx]; omega
    simp_rw [hsub]
    have hfin_split : List.finRange prevCount =
        (List.finRange prevCount).take m.1 ++ [m] ++ (List.finRange prevCount).drop (m.1 + 1) := by
      have hdrop : (List.finRange prevCount).drop m.1 =
          m :: (List.finRange prevCount).drop (m.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [m.isLt])]
        congr 1; exact Fin.ext (by simp)
      rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
    have hpre_len : (((List.finRange prevCount).take m.1).flatMap fun r =>
        (List.finRange n).map fun w => if (enumPrev r).1 w then 1 else 0).length = m.1 * n := by
      rw [List.length_flatMap]
      simp [List.map_const', List.sum_replicate]
    have hp4_eq : p4 =
        ((((List.finRange prevCount).take m.1).flatMap fun r =>
            (List.finRange n).map fun w => if (enumPrev r).1 w then 1 else 0) ++
          ((List.finRange n).map fun w => if (enumPrev m).1 w then 1 else 0)) ++
        (((List.finRange prevCount).drop (m.1 + 1)).flatMap fun r =>
            (List.finRange n).map fun w => if (enumPrev r).1 w then 1 else 0) := by
      dsimp only [p4]
      conv_lhs => rw [hfin_split]
      simp [List.flatMap_append, List.append_assoc]
    simp_rw [hp4_eq]
    rw [List.getElem_append_left (by rw [List.length_append, hpre_len]; simp)]
    rw [List.getElem_append_right (by omega)]
    simp [hpre_len]

/-- **Lemma 4 (`lem:table_B`, `main.tex:478–487`, general form)**: there is a single uniform flat
Word-RAM program over `Cslib.WordRAM.Basis.exact` that, given precomputed entries `B[ψ', t]` for
all `ψ' ∈ φ₂(G_t)` (where `|φ₂(G_t)| ≤ 2 ^ k`) and a target colouring `ψ`, computes exact
`dpTable 𝒢 hBip (t + 1) ht ψ` in `C * (n + 1) * 2 ^ k` instructions. -/
theorem lemma_4_dpEntry_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T) [∀ s, DecidableRel (𝒢.snapshot s).Adj]
        (hBip : 𝒢.IsAlwaysBipartite) (t : ℕ) (ht : t + 1 < T)
        [Fintype (𝒢.snapshot ⟨t, by omega⟩).ConnectedComponent]
        (ψ : Fin n → Bool) {prevCount : ℕ}
        (enumPrev : Fin prevCount ≃
          {c // c ∈ properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)})
        (k w : ℕ),
        Fintype.card (𝒢.snapshot ⟨t, by omega⟩).ConnectedComponent ≤ k →
        Fits w (dpEntryWorkspace n t k) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) * 2 ^ k ∧
          res = dpTable 𝒢 hBip (t + 1) ht ψ := by
  obtain ⟨r, C₀, pc, prog, _, _, hprog⟩ :=
    dpEntryStandaloneProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨r, 6 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n T 𝒢 _ hBip t ht _ ψ prevCount enumPrev k w hcomp hw
  have hBip_t : (𝒢.snapshot ⟨t, by omega⟩).IsBipartite :=
    (TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨t, by omega⟩
  have hcnt_eq : prevCount = (properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)).card := by
    rw [← Fintype.card_fin prevCount, Fintype.card_congr enumPrev, Fintype.card_coe]
  have hcnt_pos : 0 < prevCount := by
    rw [hcnt_eq, Finset.card_pos]
    exact (properColoringsFinset_nonempty_iff _).mpr hBip_t
  have hcnt_le : prevCount ≤ 2 ^ k := by
    rw [hcnt_eq]
    exact card_properColoringsFinset_le _ hBip_t hcomp
  set words := encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev
  set s₀ := Memory.State.init words
  have hlen : words.length = 3 + n + prevCount + prevCount * n :=
    length_encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev
  obtain ⟨hs0_1, hs0_2, hs0_3, hcur_mem, hdp_mem, hprev_mem⟩ :=
    encodeDPEntryInput_mem 𝒢 hBip t ht ψ enumPrev
  have hfr0 : s₀.frontier = 4 + n + prevCount + prevCount * n := by
    change words.length + 1 = 4 + n + prevCount + prevCount * n; omega
  have hmul : prevCount * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hcnt_le
  have hlen_fit : Fits w (words.length + 1) := by
    rw [hlen]; exact hw.of_le (by dsimp only [dpEntryWorkspace]; omega)
  have hin_fit : InputFits w words :=
    inputFits_encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev hcnt_le hw
  have hsafe : Fits w (4 + s₀.mem 1 + s₀.mem 2 + s₀.mem 2 * s₀.mem 1) ∧
      Fits w (s₀.mem 3 + s₀.mem 1) := by
    rw [hs0_1, hs0_2, hs0_3]
    have htn : t * n + n = (t + 1) * n := by ring
    exact ⟨hw.of_le (by dsimp only [dpEntryWorkspace]; omega),
      hw.of_le (by dsimp only [dpEntryWorkspace]; omega)⟩
  have hv : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (dpEntryStandaloneProg ())) :=
    validHistory_dpEntryStandaloneProg (by rw [hs0_1, hs0_2, hfr0])
  obtain ⟨y, steps, hruns, hhalt, _, _, hbound⟩ :=
    hprog w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hlen_fit hin_fit hsafe hv
  rw [clientResult_width w (dpEntryStandaloneProg ())] at hhalt
  obtain ⟨hp_lt, hp_eq, hp_min, _, hdp_cost⟩ := dpEntryProg_spec_and_cost
    (n := n) (prevCount := prevCount) (costCap := t * n)
    (curRowBase := 4) (prevDpBase := 4 + n) (prevColsBase := 4 + n + prevCount) (s := s₀)
    hcnt_pos
    (fun m hm => by rw [hdp_mem ⟨m, hm⟩]; exact dpTable_le_mul 𝒢 hBip t (by omega) _)
    (fun v => by rw [hcur_mem v]; split_ifs <;> omega)
    (fun m hm v => by rw [hprev_mem ⟨m, hm⟩ v]; split_ifs <;> omega)
  dsimp only at hp_eq hp_min
  have hcur_fn : (fun v : Fin n => s₀.mem (4 + v.1) == 1) = ψ := by
    funext v; rw [hcur_mem v]; cases ψ v <;> simp
  have hprev_fn : ∀ (m : ℕ) (hm : m < prevCount),
      (fun v : Fin n => s₀.mem (4 + n + prevCount + m * n + v.1) == 1) = (enumPrev ⟨m, hm⟩).1 := by
    intro m hm; funext v; rw [hprev_mem ⟨m, hm⟩ v]; cases (enumPrev ⟨m, hm⟩).1 v <;> simp
  set resPair := (Memory.spec 0).clientResult s₀
    (dpEntryProg (((n, prevCount), t * n), ((4, 4 + n), 4 + n + prevCount)))
  have hres_dp : resPair.1 = dpTable 𝒢 hBip (t + 1) ht ψ := by
    rw [dpTable_succ]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun φ hφ => ?_
      let m := enumPrev.symm ⟨φ, hφ⟩
      have hle := hp_min m.1 m.isLt
      rw [hdp_mem m, hcur_fn, hprev_fn m.1 m.isLt] at hle
      simpa [m] using hle
    · rw [hp_eq, hdp_mem ⟨resPair.2, hp_lt⟩, hcur_fn, hprev_fn resPair.2 hp_lt]
      exact Finset.inf'_le
        (f := fun φ => dpTable 𝒢 hBip t (by omega) φ + hammingDist φ ψ)
        (enumPrev ⟨resPair.2, hp_lt⟩).2
  have hev := dpEntryStandaloneProg_eval s₀
  rw [hs0_1, hs0_2, hs0_3] at hev
  obtain ⟨hres_eq, hstep_cost⟩ := hev
  have hmc_le : memoryCost (dpEntryStandaloneProg ()) s₀ ≤ 5 * (n + 1) * 2 ^ k := by
    have h1 : (2 * n + 1) * prevCount ≤ (2 * n + 1) * 2 ^ k := Nat.mul_le_mul_left _ hcnt_le
    have h3 : 3 ≤ 3 * ((n + 1) * 2 ^ k) :=
      Nat.le_mul_of_pos_right 3 (Nat.mul_pos (Nat.succ_pos n) (Nat.two_pow_pos k))
    calc memoryCost (dpEntryStandaloneProg ()) s₀
        ≤ 3 + (2 * n + 1) * 2 ^ k := by omega
      _ ≤ 3 * ((n + 1) * 2 ^ k) + (2 * n + 1) * 2 ^ k := Nat.add_le_add_right h3 _
      _ = (5 * n + 4) * 2 ^ k := by ring
      _ ≤ (5 * n + 5) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 5 * (n + 1) * 2 ^ k := by ring
  have h1_le : 1 ≤ (n + 1) * 2 ^ k :=
    Nat.mul_le_mul (show 1 ≤ n + 1 by omega) (Nat.one_le_pow k 2 (by decide))
  have hsteps_le : steps + 1 ≤ (6 * C₀ + 2) * (n + 1) * 2 ^ k := by
    have hc1 : 5 * (n + 1) * 2 ^ k + 1 ≤ 6 * (n + 1) * 2 ^ k := by
      calc 5 * (n + 1) * 2 ^ k + 1
          ≤ 5 * (n + 1) * 2 ^ k + (n + 1) * 2 ^ k := Nat.add_le_add_left h1_le _
        _ = 6 * (n + 1) * 2 ^ k := by ring
    calc steps + 1
        ≤ C₀ * (memoryCost (dpEntryStandaloneProg ()) s₀ + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (5 * (n + 1) * 2 ^ k + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (by omega)) 1
      _ ≤ C₀ * (6 * (n + 1) * 2 ^ k) + (n + 1) * 2 ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left C₀ hc1) h1_le
      _ ≤ C₀ * (6 * (n + 1) * 2 ^ k) + 2 * ((n + 1) * 2 ^ k) :=
          Nat.add_le_add_left (by omega) _
      _ = (6 * C₀ + 2) * (n + 1) * 2 ^ k := by ring
  have hout_eq : WordEncoding.encode (α := ℕ)
      ((Memory.spec 0).clientResult s₀ (dpEntryStandaloneProg ())) 0 = resPair.1 := by
    change (Memory.spec 0).clientResult s₀ (dpEntryStandaloneProg ()) = resPair.1
    exact hres_eq
  rw [hout_eq] at hhalt
  exact ⟨y, steps, resPair.1, hruns, hhalt, hsteps_le, hres_dp⟩

/-- **Lemma 4 (`lem:table_B`, `main.tex:478–487`, exact `O(n · 2 ^ k)` form for `1 ≤ n`)**. -/
theorem lemma_4_dpEntry_wordRAM_pos :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T) [∀ s, DecidableRel (𝒢.snapshot s).Adj]
        (hBip : 𝒢.IsAlwaysBipartite) (t : ℕ) (ht : t + 1 < T)
        [Fintype (𝒢.snapshot ⟨t, by omega⟩).ConnectedComponent]
        (ψ : Fin n → Bool) {prevCount : ℕ}
        (enumPrev : Fin prevCount ≃
          {c // c ∈ properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)})
        (k w : ℕ),
        1 ≤ n →
        Fintype.card (𝒢.snapshot ⟨t, by omega⟩).ConnectedComponent ≤ k →
        Fits w (dpEntryWorkspace n t k) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeDPEntryInput 𝒢 hBip t ht ψ enumPrev)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * n * 2 ^ k ∧
          res = dpTable 𝒢 hBip (t + 1) ht ψ := by
  obtain ⟨r, C, pc, hC, prog, hprog⟩ := lemma_4_dpEntry_wordRAM
  refine ⟨r, 2 * C, pc, by omega, prog, ?_⟩
  intro n T 𝒢 _ hBip t ht _ ψ prevCount enumPrev k w hn hcomp hw
  obtain ⟨y, steps, res, hruns, hhalt, hsteps, hres⟩ :=
    hprog 𝒢 hBip t ht ψ enumPrev k w hcomp hw
  refine ⟨y, steps, res, hruns, hhalt, ?_, hres⟩
  calc steps + 1
      ≤ C * (n + 1) * 2 ^ k := hsteps
    _ ≤ C * (2 * n) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (by omega))
    _ = 2 * C * n * 2 ^ k := by ring

end Papers.arxiv_2511_20338
