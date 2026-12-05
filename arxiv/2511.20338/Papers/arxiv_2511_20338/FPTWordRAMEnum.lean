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

public import Papers.arxiv_2511_20338.FPTWordRAMBFS
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Proper `2`-Colouring Enumeration and Observation 2 (`main.tex:445`)

Implements and certifies `enumColoringsProg` (base-2 odometer enumeration of all `2 ^ c` proper
`2`-colourings of a bipartite graph from `BFSResult`) and the standalone uniform flat Word-RAM
program `staticEnumProg` certifying **Observation 2** (`main.tex:445`) of *Maintaining Bipartite
Colourings on Temporal Graphs on a Budget* (`arXiv:2511.20338`).

## Main definitions

* `Papers.arxiv_2511_20338.enumColoringsProg`
* `Papers.arxiv_2511_20338.ColoringsAt`
* `Papers.arxiv_2511_20338.staticEnumProg`

## Main results

* `Papers.arxiv_2511_20338.enumColoringsProg_realizes`
* `Papers.arxiv_2511_20338.preservesAt_enumColoringsProg`
* `Papers.arxiv_2511_20338.validHistory_enumColoringsProg`
* `Papers.arxiv_2511_20338.enumColoringsProg_spec_and_cost`
* `Papers.arxiv_2511_20338.observation_2_wordRAM`
* `Papers.arxiv_2511_20338.observation_2_wordRAM_no_isolated`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.OddCycleTransversal
  (fillRange fillRange_realizes fillRange_spec preservesAt_fillRange memoryCost_fillRange_le)

attribute [local client_simps] StateTransitionSpec.clientState runClient_read runClient_write
  runClient_allocDirty runClient_ite StateTransitionSpec.clientState_map
  memoryCost_bind' memoryCost_pure memoryCost_ite

/-! ### Base-2 Odometer Enumeration (`enumColoringsProg`) -/

/-- Single carry-propagation step of the base-2 odometer on `bitsBase[0 .. numComp - 1]`. -/
@[expose] def incBitStep : ℕ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (bitsBase, (j, carry)) => do
    let bj ← Memory.read (bitsBase + j)
    if carry = 1 then
      if bj = 0 then
        Memory.write (bitsBase + j) 1
        pure (j + 1, 0)
      else
        Memory.write (bitsBase + j) 0
        pure (j + 1, 1)
    else
      pure (j + 1, 0)

private theorem incBitStep_realizes :
    Realizes .exact incBitStep (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (d.1 + d.2.1 + 1)) (fun _ _ => 0) := by
  unfold incBitStep
  realize
  all_goals
    rcases d with ⟨bitsBase, ⟨j, carry⟩⟩
    dsimp only at *
    exact h.of_le (by omega)

private theorem incBitStep_basic (bitsBase j carry : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (incBitStep (bitsBase, (j, carry)))).1 = j + 1 ∧
    memoryCost (incBitStep (bitsBase, (j, carry))) s ≤ 2 ∧
    ((Memory.spec 0).clientState s (incBitStep (bitsBase, (j, carry)))).frontier = s.frontier := by
  unfold incBitStep
  simp only [client_simps]
  split_ifs <;> simp only [client_simps] <;> exact ⟨trivial, by omega, trivial⟩

/-- Binary integer value of the first `len` bits at `bitsBase[0 .. len - 1]`. -/
private def bitsVal (bitsBase : ℕ) (s : Memory.State) : ℕ → ℕ
  | 0 => 0
  | len + 1 => bitsVal bitsBase s len + s.mem (bitsBase + len) * 2 ^ len

private theorem bitsVal_lt {bitsBase : ℕ} {s : Memory.State} :
    ∀ len, (∀ j < len, s.mem (bitsBase + j) ≤ 1) → bitsVal bitsBase s len < 2 ^ len
  | 0, _ => by simp [bitsVal]
  | len + 1, h01 => by
    have ih := bitsVal_lt len (fun j hj => h01 j (by omega))
    have hlast := h01 len (Nat.lt_succ_self len)
    dsimp only [bitsVal]
    rw [pow_succ']
    nlinarith

private theorem bitsVal_congr {bitsBase : ℕ} {s₁ s₂ : Memory.State} :
    ∀ len, (∀ j < len, s₁.mem (bitsBase + j) = s₂.mem (bitsBase + j)) →
      bitsVal bitsBase s₁ len = bitsVal bitsBase s₂ len
  | 0, _ => rfl
  | len + 1, h => by
    dsimp only [bitsVal]
    rw [bitsVal_congr len (fun j hj => h j (by omega)), h len (Nat.lt_succ_self len)]

private theorem incBit_spec (bitsBase c : ℕ) (s : Memory.State)
    (h01 : ∀ j < c, s.mem (bitsBase + j) ≤ 1) :
    let res := (Memory.spec 0).clientResult s (iterate incBitStep bitsBase c (0, 1))
    let s' := (Memory.spec 0).clientState s (iterate incBitStep bitsBase c (0, 1))
    (∀ j < c, s'.mem (bitsBase + j) ≤ 1) ∧
    bitsVal bitsBase s' c + res.2 * 2 ^ c = bitsVal bitsBase s c + 1 := by
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun rem jc t =>
    jc.1 + rem = c ∧ jc.2 ≤ 1 ∧
    (∀ j < jc.1, t.mem (bitsBase + j) ≤ 1) ∧
    (∀ j, jc.1 ≤ j → j < c → t.mem (bitsBase + j) = s.mem (bitsBase + j)) ∧
    bitsVal bitsBase t jc.1 + jc.2 * 2 ^ jc.1 = bitsVal bitsBase s jc.1 + 1
  have hloop : Inv 0 ((Memory.spec 0).clientResult s (iterate incBitStep bitsBase c (0, 1)))
      ((Memory.spec 0).clientState s (iterate incBitStep bitsBase c (0, 1))) := by
    refine iterate_invariant_of incBitStep bitsBase Inv ?_
      ⟨Nat.zero_add c, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ => rfl, by simp [bitsVal]⟩
    rintro rem ⟨j, carry⟩ t ⟨hsum, hcle, hprev01, htail, hval⟩
    dsimp only at hsum hcle hprev01 htail hval
    unfold incBitStep
    simp only [client_simps]
    have hj_eq : t.mem (bitsBase + j) = s.mem (bitsBase + j) := htail j le_rfl (by omega)
    have hj01 : t.mem (bitsBase + j) ≤ 1 := hj_eq ▸ h01 j (by omega)
    split_ifs with hc h0
    · simp only [client_simps]
      refine ⟨by omega, Nat.zero_le 1, fun i hi => ?_, fun i hi1 hi2 => ?_, ?_⟩
      · dsimp only
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne (by omega)]; exact hprev01 i (by omega)
      · dsimp only
        rw [Function.update_of_ne (by omega)]; exact htail i (by omega) hi2
      · have hcongr := bitsVal_congr (bitsBase := bitsBase)
          (s₁ := ⟨Function.update t.mem (bitsBase + j) 1, t.frontier⟩) (s₂ := t) j
          fun i hi => Function.update_of_ne (by omega) _ _
        dsimp only [bitsVal]
        rw [hcongr, Function.update_self, ← hj_eq, h0]
        rw [hc] at hval
        omega
    · simp only [client_simps]
      have hj1 : t.mem (bitsBase + j) = 1 := by omega
      refine ⟨by omega, le_rfl, fun i hi => ?_, fun i hi1 hi2 => ?_, ?_⟩
      · dsimp only
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne (by omega)]; exact hprev01 i (by omega)
      · dsimp only
        rw [Function.update_of_ne (by omega)]; exact htail i (by omega) hi2
      · have hcongr := bitsVal_congr (bitsBase := bitsBase)
          (s₁ := ⟨Function.update t.mem (bitsBase + j) 0, t.frontier⟩) (s₂ := t) j
          fun i hi => Function.update_of_ne (by omega) _ _
        dsimp only [bitsVal]
        rw [hcongr, Function.update_self, ← hj_eq, hj1, pow_succ']
        rw [hc] at hval
        omega
    · simp only [client_simps]
      have hc0 : carry = 0 := by omega
      refine ⟨by omega, Nat.zero_le 1, fun i hi => ?_, fun i hi1 hi2 => htail i (by omega) hi2, ?_⟩
      · by_cases hij : i = j
        · subst hij; exact hj01
        · exact hprev01 i (by omega)
      · dsimp only [bitsVal]
        rw [hc0] at hval
        rw [hj_eq]
        omega
  obtain ⟨h0, _, h1, _, h2⟩ := hloop
  have hc0 :
      ((Memory.spec 0).clientResult s (iterate incBitStep bitsBase c (0, 1))).1 = c := by omega
  rw [hc0] at h1 h2
  exact ⟨h1, h2⟩

/-- Write one vertex's flipped colour `baseCol ⊕ bits[comp[v]]` into `rowBase + v`. -/
@[expose] def writeColStep :
    ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((_, numComp, compBase), (colBase, bitsBase, rowBase)), v) => do
    let c ← Memory.read (compBase + v)
    let baseCol ← Memory.read (colBase + v)
    if c < numComp then
      let bit ← Memory.read (bitsBase + c)
      if baseCol = bit then
        Memory.write (rowBase + v) 0
        pure (v + 1)
      else
        Memory.write (rowBase + v) 1
        pure (v + 1)
    else
      Memory.write (rowBase + v) 0
      pure (v + 1)

private theorem writeColStep_realizes :
    Realizes .exact writeColStep
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, numComp, compBase), (colBase, bitsBase, rowBase)), v) := d
        Fits w (compBase + n) ∧ Fits w (colBase + n) ∧ Fits w (bitsBase + numComp) ∧
          Fits w (rowBase + n) ∧ Fits w 1 ∧ v < n)
      (fun _ _ => 0) := by
  unfold writeColStep
  realize
  all_goals
    obtain ⟨hcomp, hcol, hbits, hrow, h1, hv⟩ := h
    first
    | exact hcomp.of_le (by omega)
    | exact hcol.of_le (by omega)
    | exact hbits.of_le (by omega)
    | exact hrow.of_le (by omega)

private theorem writeColStep_basic (ctx : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeColStep (ctx, v)) = v + 1 ∧
    memoryCost (writeColStep (ctx, v)) s ≤ 4 ∧
    ((Memory.spec 0).clientState s (writeColStep (ctx, v))).frontier = s.frontier := by
  rcases ctx with ⟨⟨n, numComp, compBase⟩, ⟨colBase, bitsBase, rowBase⟩⟩
  unfold writeColStep
  simp only [client_simps]
  by_cases hc : s.mem (compBase + v) < numComp
  · simp only [hc, ↓reduceIte, client_simps]
    split_ifs <;> simp only [client_simps] <;> exact ⟨trivial, by omega, trivial⟩
  · simp only [hc, ↓reduceIte, client_simps]
    exact ⟨trivial, by omega, trivial⟩

/-- Single mask step of `enumColoringsProg`: emits colouring `m` at `rowBase` and increments the
base-2 odometer in `bitsBase`. -/
@[expose] def enumMaskStep :
    ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((n, numComp, compBase), (colBase, bitsBase, _)), (m, rowBase)) => do
    let _ ← Memory.read 0
    let _ ← iterate writeColStep ((n, numComp, compBase), (colBase, bitsBase, rowBase)) n 0
    let _ ← iterate incBitStep bitsBase numComp (0, 1)
    pure (m + 1, rowBase + n)

private theorem enumMaskStep_realizes :
    Realizes .exact enumMaskStep
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (((n, numComp, compBase), (colBase, bitsBase, _)), (m, rowBase)) := d
        Fits w (compBase + n) ∧ Fits w (colBase + n) ∧ Fits w (bitsBase + numComp) ∧
          Fits w (rowBase + n) ∧ Fits w (m + 1))
      (fun _ _ => 0) := by
  unfold enumMaskStep
  realize [writeColStep_realizes, incBitStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨n, numComp, compBase⟩, ⟨colBase, bitsBase, outBase⟩⟩, ⟨m, rowBase⟩⟩
    dsimp only at *
    obtain ⟨hcomp, hcol, hbits, hrow, hm⟩ := h
    try exact hm.of_le (by omega)
    try exact hrow
  · refine iterationSafe_of_stepInv _ _ w _ (fun rem (v : ℕ) _ => v + rem = n) ?_ (Nat.zero_add n)
    intro rem v t hsum
    dsimp only at *
    exact ⟨⟨hcomp, hcol, hbits, hrow, hm.of_le (by omega), by omega⟩,
      by rw [(writeColStep_basic _ v t).1]; omega⟩
  · refine iterationSafe_of_stepInv _ _ w _ (fun rem (jc : ℕ × ℕ) _ => jc.1 + rem = numComp) ?_
      (Nat.zero_add numComp)
    intro rem jc t hsum
    dsimp only at *
    exact ⟨hbits.of_le (by omega), by rw [(incBitStep_basic _ jc.1 jc.2 t).1]; omega⟩

private theorem enumMaskStep_basic
    (ctx : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (m rowBase : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (enumMaskStep (ctx, (m, rowBase))) = (m + 1, rowBase + ctx.1.1) ∧
    memoryCost (enumMaskStep (ctx, (m, rowBase))) s ≤ 1 + 4 * ctx.1.1 + 2 * ctx.1.2.1 ∧
    ((Memory.spec 0).clientState s (enumMaskStep (ctx, (m, rowBase)))).frontier = s.frontier := by
  rcases ctx with ⟨⟨n, numComp, compBase⟩, ⟨colBase, bitsBase, outBase⟩⟩
  unfold enumMaskStep
  simp only [client_simps]
  have hc1 := memoryCost_iterate_le_of writeColStep 4
    ((n, numComp, compBase), (colBase, bitsBase, rowBase))
    (fun v t => (writeColStep_basic _ v t).2.1) n 0 s
  have hc2 := memoryCost_iterate_le_of incBitStep 2 bitsBase
    (fun jc t => (incBitStep_basic bitsBase jc.1 jc.2 t).2.1) numComp (0, 1)
    ((Memory.spec 0).clientState s
      (iterate writeColStep ((n, numComp, compBase), (colBase, bitsBase, rowBase)) n 0))
  have hfr1 := iterate_invariant_of writeColStep
    ((n, numComp, compBase), (colBase, bitsBase, rowBase))
    (fun _ _ t => t.frontier = s.frontier)
    (fun _ v t ht => (writeColStep_basic _ v t).2.2.trans ht) (n := n) (a := 0) (s := s) rfl
  have hfr2 := iterate_invariant_of incBitStep bitsBase
    (fun _ _ t => t.frontier = s.frontier)
    (fun _ jc t ht => (incBitStep_basic bitsBase jc.1 jc.2 t).2.2.trans ht)
    (n := numComp) (a := (0, 1)) hfr1
  dsimp only [StateTransitionSpec.clientState] at hc1 hc2 hfr1 hfr2
  exact ⟨trivial, by omega, hfr2⟩

/-- Enumerate all `numCols = 2 ^ numComp` proper `2`-colourings of `G` into
`outBase[0 .. numCols * n - 1]`. -/
@[expose] def enumColoringsProg
    (d : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let (((n, numComp, numCols), (compBase, colBase)), (bitsBase, outBase)) := d
  fillRange ((bitsBase, 0), numComp)
  let _ ← iterate enumMaskStep ((n, numComp, compBase), (colBase, bitsBase, outBase))
    numCols (0, outBase)
  pure ()

theorem enumColoringsProg_realizes :
    Realizes .exact enumColoringsProg
      (WordEncoding.encode (α := ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ =>
        let (((n, numComp, numCols), (compBase, colBase)), (bitsBase, outBase)) := d
        Fits w (compBase + n) ∧ Fits w (colBase + n) ∧ Fits w (bitsBase + numComp) ∧
          Fits w (outBase + numCols * n) ∧ Fits w numCols)
      (fun _ _ => 0) := by
  unfold enumColoringsProg
  realize [fillRange_realizes, enumMaskStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨n, numComp, numCols⟩, ⟨compBase, colBase⟩⟩, ⟨bitsBase, outBase⟩⟩
    dsimp only at *
    obtain ⟨hcomp, hcol, hbits, hout, hnc⟩ := h
    try exact hbits
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × ℕ) _ => st.1 + rem = numCols ∧ st.2 = outBase + st.1 * n) ?_
    ⟨Nat.zero_add numCols, by simp⟩
  intro rem st t ⟨hsum, hrow⟩
  dsimp only at *
  have hb := enumMaskStep_basic ((n, numComp, compBase), (colBase, bitsBase, outBase)) st.1 st.2 t
  have hle : outBase + st.1 * n + n ≤ outBase + numCols * n := by
    have hmul : (st.1 + 1) * n ≤ numCols * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  refine ⟨⟨hcomp, hcol, hbits, hout.of_le (by rw [hrow]; exact hle), hnc.of_le (by omega)⟩, ?_, ?_⟩
  · rw [hb.1]; omega
  · rw [hb.1, hrow]; dsimp only; ring

theorem preservesAt_enumColoringsProg {a : ℕ}
    {d : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)}
    (hbits : a < d.2.1 ∨ d.2.1 + d.1.1.2.1 ≤ a)
    (hout : a < d.2.2 ∨ d.2.2 + d.1.1.2.2 * d.1.1.1 ≤ a) :
    PreservesAt a (enumColoringsProg d) := by
  rcases d with ⟨⟨⟨n, numComp, numCols⟩, ⟨compBase, colBase⟩⟩, ⟨bitsBase, outBase⟩⟩
  dsimp only at hbits hout
  intro s
  unfold enumColoringsProg
  simp only [client_simps]
  set s1 := (Memory.spec 0).clientState s (fillRange ((bitsBase, 0), numComp))
  have hs1 : s1.mem a = s.mem a := preservesAt_fillRange hbits s
  have hloop : ((Memory.spec 0).clientState s1
      (iterate enumMaskStep ((n, numComp, compBase), (colBase, bitsBase, outBase))
        numCols (0, outBase))).mem a = s1.mem a :=
    (iterate_invariant_of enumMaskStep ((n, numComp, compBase), (colBase, bitsBase, outBase))
      (fun rem st t => st.1 + rem = numCols ∧ st.2 = outBase + st.1 * n ∧ t.mem a = s1.mem a)
      (fun rem st t ⟨hsum, hrow, hmem⟩ => by
        have hb := enumMaskStep_basic
          ((n, numComp, compBase), (colBase, bitsBase, outBase)) st.1 st.2 t
        have hstep_mem : ((Memory.spec 0).clientState t
            (enumMaskStep (((n, numComp, compBase), (colBase, bitsBase, outBase)), st))).mem a =
            t.mem a := by
          unfold enumMaskStep
          simp only [client_simps]
          have h1 : ((Memory.spec 0).clientState t
              (iterate writeColStep
                ((n, numComp, compBase), (colBase, bitsBase, st.2)) n 0)).mem a =
              t.mem a :=
            (iterate_invariant_of writeColStep _
              (fun r v t' => v + r = n ∧ t'.mem a = t.mem a)
              (fun r v t' ⟨hr, hm⟩ => by
                have hne : a ≠ st.2 + v := by
                  have hmul : (st.1 + 1) * n ≤ numCols * n := Nat.mul_le_mul_right n (by omega)
                  rcases hout with h | h <;> nlinarith
                refine ⟨by rw [(writeColStep_basic _ v t').1]; omega, ?_⟩
                unfold writeColStep
                simp only [client_simps]
                by_cases hc : t'.mem (compBase + v) < numComp
                · simp only [hc, ↓reduceIte, client_simps]
                  split_ifs <;> simp only [client_simps, Function.update_of_ne hne, hm]
                · simp only [hc, ↓reduceIte, client_simps, Function.update_of_ne hne, hm])
              ⟨Nat.zero_add n, rfl⟩).2
          have h2 := (iterate_invariant_of incBitStep bitsBase
            (fun r jc t' => jc.1 + r = numComp ∧ t'.mem a = t.mem a)
            (fun r jc t' ⟨hr, hm⟩ => by
              have hne : a ≠ bitsBase + jc.1 := by omega
              refine ⟨by rw [(incBitStep_basic bitsBase jc.1 jc.2 t').1]; omega, ?_⟩
              unfold incBitStep
              simp only [client_simps]
              split_ifs <;> simp only [client_simps, Function.update_of_ne hne, hm])
            (n := numComp) (a := (0, 1)) ⟨Nat.zero_add numComp, h1⟩).2
          exact h2
        exact ⟨by rw [hb.1]; omega, by rw [hb.1, hrow]; dsimp only; ring, hstep_mem.trans hmem⟩)
      ⟨Nat.zero_add numCols, by simp, rfl⟩).2.2
  exact hloop.trans hs1

theorem validHistory_enumColoringsProg {w : ℕ}
    {d : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)} {s : Memory.State}
    (hpos : 0 < s.frontier)
    (hcomp : d.1.2.1 + d.1.1.1 ≤ s.frontier)
    (hcol : d.1.2.2 + d.1.1.1 ≤ s.frontier)
    (hbits : d.2.1 + d.1.1.2.1 ≤ s.frontier)
    (hout : d.2.2 + d.1.1.2.2 * d.1.1.1 ≤ s.frontier)
    (h1 : Fits w 1) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (enumColoringsProg d)) := by
  rcases d with ⟨⟨⟨n, numComp, numCols⟩, ⟨compBase, colBase⟩⟩, ⟨bitsBase, outBase⟩⟩
  dsimp only at hcomp hcol hbits hout
  unfold enumColoringsProg
  refine validHistory_bind_step (validHistory_fillRange_general hbits (fits_zero w)) ?_
  have hfr1 := frontier_fillRange ((bitsBase, 0), numComp) s
  refine validHistory_bind_step ?_ (validHistory_pure w _ ())
  have hwrite : ∀ rowBase (rem v : ℕ) (t : Memory.State),
      v + rem = n → rowBase + n ≤ s.frontier → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate writeColStep ((n, numComp, compBase), (colBase, bitsBase, rowBase)) rem v)) := by
    intro rowBase rem
    induction rem with
    | zero => intro _ t _ _ _; exact validHistory_pure w t _
    | succ rem ih =>
      intro v t hsum hrb ht
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (writeColStep (((n, numComp, compBase), (colBase, bitsBase, rowBase)), v))) := by
        unfold writeColStep
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        refine validHistory_ite (fun hc => validHistory_read_bind (by omega)
            (validHistory_ite
              (fun _ => validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _))
              (fun _ => validHistory_write_bind (by omega) h1 (validHistory_pure w _ _))))
          (fun _ => validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _))
      refine validHistory_bind_step hstep ?_
      have hb := writeColStep_basic ((n, numComp, compBase), (colBase, bitsBase, rowBase)) v t
      exact ih _ _ (by rw [hb.1]; omega) hrb (hb.2.2.trans ht)
  have hinc : ∀ (rem j c : ℕ) (t : Memory.State),
      j + rem = numComp → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate incBitStep bitsBase rem (j, c))) := by
    intro rem
    induction rem with
    | zero => intro _ _ t _ _; exact validHistory_pure w t _
    | succ rem ih =>
      intro j c t hsum ht
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (incBitStep (bitsBase, (j, c)))) := by
        unfold incBitStep
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite
          (fun _ => validHistory_ite
            (fun _ => validHistory_write_bind (by omega) h1 (validHistory_pure w _ _))
            (fun _ => validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _)))
          (fun _ => validHistory_pure w _ _)
      refine validHistory_bind_step hstep ?_
      have hb := incBitStep_basic bitsBase j c t
      set res := (Memory.spec 0).clientResult t (incBitStep (bitsBase, (j, c)))
      have hpair : res = (res.1, res.2) := rfl
      rw [hpair]
      exact ih res.1 res.2 _ (by rw [hb.1]; omega) (hb.2.2.trans ht)
  have houter : ∀ (rem m rowBase : ℕ) (t : Memory.State),
      m + rem = numCols → rowBase = outBase + m * n → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate enumMaskStep ((n, numComp, compBase), (colBase, bitsBase, outBase))
            rem (m, rowBase))) := by
    intro rem
    induction rem with
    | zero => intro _ _ t _ _ _; exact validHistory_pure w t _
    | succ rem ih =>
      intro m rowBase t hsum hrow ht
      dsimp only [iterate]
      have hrb : rowBase + n ≤ s.frontier := by
        have hmul : (m + 1) * n ≤ numCols * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (enumMaskStep (((n, numComp, compBase), (colBase, bitsBase, outBase)),
              (m, rowBase)))) := by
        unfold enumMaskStep
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_bind_step (hwrite rowBase n 0 t (Nat.zero_add n) hrb ht) ?_
        have hfrw := iterate_invariant_of writeColStep
          ((n, numComp, compBase), (colBase, bitsBase, rowBase))
          (fun _ _ t' => t'.frontier = s.frontier)
          (fun _ v t' ht' => (writeColStep_basic _ v t').2.2.trans ht') (n := n) (a := 0) ht
        exact validHistory_bind_step (hinc numComp 0 1 _ (Nat.zero_add numComp) hfrw)
          (validHistory_pure w _ _)
      refine validHistory_bind_step hstep ?_
      have hb := enumMaskStep_basic
        ((n, numComp, compBase), (colBase, bitsBase, outBase)) m rowBase t
      rw [hb.1]
      exact ih (m + 1) (rowBase + n) _ (by omega) (by rw [hrow]; ring) (hb.2.2.trans ht)
  exact houter numCols 0 outBase _ (Nat.zero_add numCols) (by simp) hfr1

/-- Memory predicate stating that `outBase[0 .. numCols * n - 1]` stores a bijection
`Fin numCols ≃ {c // c ∈ properColoringsFinset G}` of `0`/`1` Boolean vectors. -/
@[expose] def ColoringsAt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (numCols outBase : ℕ) (s : Memory.State) : Prop :=
  (∀ m < numCols, ∀ v : Fin n, s.mem (outBase + m * n + v.1) ≤ 1) ∧
  (∀ m < numCols, (fun v : Fin n => s.mem (outBase + m * n + v.1) == 1) ∈
    properColoringsFinset G) ∧
  (∀ m₁ < numCols, ∀ m₂ < numCols,
    (fun v : Fin n => s.mem (outBase + m₁ * n + v.1) == 1) =
      (fun v : Fin n => s.mem (outBase + m₂ * n + v.1) == 1) → m₁ = m₂) ∧
  (∀ ψ ∈ properColoringsFinset G, ∃ m < numCols,
    (fun v : Fin n => s.mem (outBase + m * n + v.1) == 1) = ψ)

theorem enumColoringsProg_spec_and_cost {n numComp compBase colBase bitsBase outBase : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hBip : G.IsBipartite)
    {s : Memory.State} (hbfs : BFSResult G numComp compBase colBase s)
    (hcb : compBase + n ≤ bitsBase) (hclb : colBase + n ≤ bitsBase)
    (hbo : bitsBase + numComp ≤ outBase) :
    let numCols := 2 ^ numComp
    let d := (((n, numComp, numCols), (compBase, colBase)), (bitsBase, outBase))
    let s' := (Memory.spec 0).clientState s (enumColoringsProg d)
    ColoringsAt G numCols outBase s' ∧
    memoryCost (enumColoringsProg d) s ≤ numComp + (1 + 4 * n + 2 * numComp) * numCols ∧
    s'.frontier = s.frontier := by
  classical
  let numCols := 2 ^ numComp
  let d := (((n, numComp, numCols), (compBase, colBase)), (bitsBase, outBase))
  obtain ⟨hnc_le, hcomp_lt, hcomp_surj, hreach, hcol01, hcol_prop⟩ := hbfs
  dsimp only
  unfold enumColoringsProg
  simp only [client_simps]
  set s1 := (Memory.spec 0).clientState s (fillRange ((bitsBase, 0), numComp))
  have hcost_fill : memoryCost (fillRange ((bitsBase, 0), numComp)) s ≤ numComp :=
    memoryCost_fillRange_le _ s
  have hfr1 : s1.frontier = s.frontier := frontier_fillRange _ s
  have hcomp1 : ∀ v : Fin n, s1.mem (compBase + v.1) = s.mem (compBase + v.1) := fun v =>
    preservesAt_fillRange (a := compBase + v.1) (by left; omega) s
  have hcol1 : ∀ v : Fin n, s1.mem (colBase + v.1) = s.mem (colBase + v.1) := fun v =>
    preservesAt_fillRange (a := colBase + v.1) (by left; omega) s
  have hbits1 : ∀ j < numComp, s1.mem (bitsBase + j) = 0 := fun j hj =>
    (fillRange_spec bitsBase 0 numComp s).1 j hj
  have hval1 : bitsVal bitsBase s1 numComp = 0 := by
    have hzero : ∀ len ≤ numComp, bitsVal bitsBase s1 len = 0 := by
      intro len
      induction len with
      | zero => intro _; rfl
      | succ len ih =>
        intro hle
        dsimp only [bitsVal]
        rw [ih (by omega), hbits1 len (by omega)]
        simp
    exact hzero numComp le_rfl
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun rem st t =>
    st.1 + rem = numCols ∧ st.2 = outBase + st.1 * n ∧ t.frontier = s.frontier ∧
    (∀ v : Fin n, t.mem (compBase + v.1) = s.mem (compBase + v.1)) ∧
    (∀ v : Fin n, t.mem (colBase + v.1) = s.mem (colBase + v.1)) ∧
    (∀ j < numComp, t.mem (bitsBase + j) ≤ 1) ∧
    (st.1 < numCols → bitsVal bitsBase t numComp = st.1) ∧
    (∀ m < st.1,
      (∀ v : Fin n, t.mem (outBase + m * n + v.1) ≤ 1) ∧
      ∃ f : ℕ → ℕ, (∀ j < numComp, f j ≤ 1) ∧
        (∑ j : Fin numComp, f j.1 * 2 ^ j.1 = m) ∧
        ∀ v : Fin n,
          (t.mem (outBase + m * n + v.1) == 1) =
            xor (s.mem (colBase + v.1) == 1) (f (s.mem (compBase + v.1)) == 1))
  have hbitsVal_eq_sum : ∀ (t : Memory.State) (len : ℕ),
      bitsVal bitsBase t len = ∑ j : Fin len, t.mem (bitsBase + j.1) * 2 ^ j.1 := by
    intro t len
    induction len with
    | zero => simp [bitsVal]
    | succ len ih =>
      dsimp only [bitsVal]
      rw [Fin.sum_univ_castSucc, ih]
      rfl
  have hloop : Inv 0
      ((Memory.spec 0).clientResult s1
        (iterate enumMaskStep ((n, numComp, compBase), (colBase, bitsBase, outBase))
          numCols (0, outBase)))
      ((Memory.spec 0).clientState s1
        (iterate enumMaskStep ((n, numComp, compBase), (colBase, bitsBase, outBase))
          numCols (0, outBase))) := by
    refine iterate_invariant_of enumMaskStep
      ((n, numComp, compBase), (colBase, bitsBase, outBase)) Inv ?_
      ⟨Nat.zero_add numCols, by simp, hfr1, hcomp1, hcol1,
        fun j hj => by rw [hbits1 j hj]; exact Nat.zero_le 1,
        fun _ => hval1, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    rintro rem ⟨m, rowBase⟩ t ⟨hsum, hrow, hfr, hct, hclt, hb01, hval, hrows⟩
    dsimp only at hsum hrow hfr hct hclt hb01 hval hrows
    have hm_lt : m < numCols := by omega
    have hval_m : bitsVal bitsBase t numComp = m := hval hm_lt
    unfold enumMaskStep
    simp only [client_simps]
    set t1 := (Memory.spec 0).clientState t
      (iterate writeColStep ((n, numComp, compBase), (colBase, bitsBase, rowBase)) n 0)
    have ht1_inv :
        t1.frontier = s.frontier ∧
        (∀ a, a < rowBase ∨ rowBase + n ≤ a → t1.mem a = t.mem a) ∧
        (∀ v : Fin n, t1.mem (rowBase + v.1) ≤ 1 ∧
          (t1.mem (rowBase + v.1) == 1) =
            xor (s.mem (colBase + v.1) == 1) (t.mem (bitsBase + s.mem (compBase + v.1)) == 1)) := by
      have hw := iterate_invariant_of writeColStep
        ((n, numComp, compBase), (colBase, bitsBase, rowBase))
        (fun r idx t' => idx + r = n ∧ t'.frontier = s.frontier ∧
          (∀ a, a < rowBase ∨ rowBase + n ≤ a → t'.mem a = t.mem a) ∧
          (∀ v : Fin n, v.1 < idx → t'.mem (rowBase + v.1) ≤ 1 ∧
            (t'.mem (rowBase + v.1) == 1) =
              xor (s.mem (colBase + v.1) == 1)
                (t.mem (bitsBase + s.mem (compBase + v.1)) == 1)))
        (fun r idx t' ⟨hr, hfr', hpres, hdone⟩ => by
          have hlt : idx < n := by omega
          let vf : Fin n := ⟨idx, hlt⟩
          have hc_eq : t'.mem (compBase + idx) = s.mem (compBase + vf.1) :=
            (hpres _ (by left; omega)).trans (hct vf)
          have hcl_eq : t'.mem (colBase + idx) = s.mem (colBase + vf.1) :=
            (hpres _ (by left; omega)).trans (hclt vf)
          have hclt' : s.mem (compBase + vf.1) < numComp := hcomp_lt vf
          have hbit_eq : t'.mem (bitsBase + s.mem (compBase + vf.1)) =
              t.mem (bitsBase + s.mem (compBase + vf.1)) :=
            hpres _ (by left; omega)
          unfold writeColStep
          simp only [client_simps, hc_eq, hcl_eq, hclt', ↓reduceIte, hbit_eq]
          have hcl01' := hcol01 vf
          have hb01' := hb01 _ hclt'
          split_ifs with heq <;> simp only [client_simps]
          · refine ⟨by omega, hfr',
              fun a ha => by rw [Function.update_of_ne (by omega)]; exact hpres a ha,
              fun x hx => ?_⟩
            by_cases hxi : x.1 = idx
            · have hxv : x = vf := Fin.ext hxi
              subst hxv
              rw [Function.update_self]
              refine ⟨Nat.zero_le 1, ?_⟩
              have h01 : s.mem (colBase + vf.1) = 0 ∨ s.mem (colBase + vf.1) = 1 := by omega
              rcases h01 with h0 | h0 <;> simp [h0, ← heq]
            · rw [Function.update_of_ne (by omega)]; exact hdone x (by omega)
          · refine ⟨by omega, hfr',
              fun a ha => by rw [Function.update_of_ne (by omega)]; exact hpres a ha,
              fun x hx => ?_⟩
            by_cases hxi : x.1 = idx
            · have hxv : x = vf := Fin.ext hxi
              subst hxv
              rw [Function.update_self]
              refine ⟨le_rfl, ?_⟩
              have h1 : s.mem (colBase + vf.1) = 0 ∨ s.mem (colBase + vf.1) = 1 := by omega
              have h2 : t.mem (bitsBase + s.mem (compBase + vf.1)) = 0 ∨
                  t.mem (bitsBase + s.mem (compBase + vf.1)) = 1 := by omega
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at heq ⊢
            · rw [Function.update_of_ne (by omega)]; exact hdone x (by omega))
        ⟨Nat.zero_add n, hfr, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      exact ⟨hw.2.1, hw.2.2.1, fun v => hw.2.2.2 v (by omega)⟩
    have ht1_bits : ∀ j < numComp, t1.mem (bitsBase + j) = t.mem (bitsBase + j) := fun j hj =>
      ht1_inv.2.1 _ (by left; omega)
    have hinc_pres : ∀ a, a < bitsBase ∨ bitsBase + numComp ≤ a →
        ((Memory.spec 0).clientState t1 (iterate incBitStep bitsBase numComp (0, 1))).mem a =
          t1.mem a := fun a ha =>
      (iterate_invariant_of incBitStep bitsBase
        (fun r jc t' => jc.1 + r = numComp ∧ t'.mem a = t1.mem a)
        (fun r jc t' ⟨hr, hm⟩ => by
          have hne : a ≠ bitsBase + jc.1 := by omega
          refine ⟨by rw [(incBitStep_basic bitsBase jc.1 jc.2 t').1]; omega, ?_⟩
          unfold incBitStep
          simp only [client_simps]
          split_ifs <;> simp only [client_simps, Function.update_of_ne hne, hm])
        ⟨Nat.zero_add numComp, rfl⟩).2
    have hinc_fr :
        ((Memory.spec 0).clientState t1 (iterate incBitStep bitsBase numComp (0, 1))).frontier =
          s.frontier :=
      iterate_invariant_of incBitStep bitsBase (fun _ _ t' => t'.frontier = s.frontier)
        (fun _ jc t' ht' => (incBitStep_basic bitsBase jc.1 jc.2 t').2.2.trans ht') ht1_inv.1
    obtain ⟨hb01', hval'⟩ := incBit_spec bitsBase numComp t1 fun j hj => by
      rw [ht1_bits j hj]; exact hb01 j hj
    rw [bitsVal_congr numComp ht1_bits, hval_m] at hval'
    refine ⟨by omega, by rw [hrow]; ring, hinc_fr,
      fun v => (hinc_pres _ (by left; omega)).trans
        ((ht1_inv.2.1 _ (by left; omega)).trans (hct v)),
      fun v => (hinc_pres _ (by left; omega)).trans
        ((ht1_inv.2.1 _ (by left; omega)).trans (hclt v)),
      hb01', ?_, ?_⟩
    · intro hm1
      have hlt' := bitsVal_lt numComp hb01'
      have hcarry0 :
          ((Memory.spec 0).clientResult t1 (iterate incBitStep bitsBase numComp (0, 1))).2 = 0 := by
        by_contra hne
        have hge : 1 ≤ ((Memory.spec 0).clientResult t1
            (iterate incBitStep bitsBase numComp (0, 1))).2 := by omega
        have hmul : numCols ≤ ((Memory.spec 0).clientResult t1
            (iterate incBitStep bitsBase numComp (0, 1))).2 * 2 ^ numComp := by
          dsimp only [numCols]; nlinarith
        omega
      rw [hcarry0] at hval'
      dsimp only [t1, StateTransitionSpec.clientState] at hval'
      omega
    · intro m' hm'
      dsimp only at hm'
      by_cases hlt' : m' < m
      · obtain ⟨hm01, f, hf01, hfsum, hfxor⟩ := hrows m' hlt'
        have hpres_m : ∀ v : Fin n,
            ((Memory.spec 0).clientState t1
              (iterate incBitStep bitsBase numComp (0, 1))).mem (outBase + m' * n + v.1) =
            t.mem (outBase + m' * n + v.1) := fun v => by
          have hmn : (m' + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
          rw [hinc_pres _ (by right; omega), ht1_inv.2.1 _ (by left; nlinarith [v.isLt])]
        refine ⟨fun v => by rw [hpres_m v]; exact hm01 v, f, hf01, hfsum, fun v => ?_⟩
        rw [hpres_m v]; exact hfxor v
      · have hmeq : m' = m := by omega
        subst m'
        have hpres_m : ∀ v : Fin n,
            ((Memory.spec 0).clientState t1
              (iterate incBitStep bitsBase numComp (0, 1))).mem (outBase + m * n + v.1) =
            t1.mem (rowBase + v.1) := fun v => by
          rw [hrow, hinc_pres _ (by right; omega)]
        refine ⟨fun v => by rw [hpres_m v]; exact (ht1_inv.2.2 v).1,
          fun j => t.mem (bitsBase + j), hb01, by rw [← hbitsVal_eq_sum t numComp, hval_m],
          fun v => by rw [hpres_m v]; exact (ht1_inv.2.2 v).2⟩
  obtain ⟨_, _, hfrF, _, _, _, _, hrowsF⟩ := hloop
  have hcost_loop := memoryCost_iterate_le_of enumMaskStep (1 + 4 * n + 2 * numComp)
    ((n, numComp, compBase), (colBase, bitsBase, outBase))
    (fun st t => (enumMaskStep_basic _ st.1 st.2 t).2.1) numCols (0, outBase) s1
  set sF := (Memory.spec 0).clientState s1
    (iterate enumMaskStep ((n, numComp, compBase), (colBase, bitsBase, outBase))
      numCols (0, outBase))
  have hm01 : ∀ m < numCols, ∀ v : Fin n, sF.mem (outBase + m * n + v.1) ≤ 1 :=
    fun m hm => (hrowsF m (by omega)).1
  have hmem_prop : ∀ m < numCols,
      (fun v : Fin n => sF.mem (outBase + m * n + v.1) == 1) ∈ properColoringsFinset G := by
    intro m hm
    obtain ⟨_, f, _, _, hfxor⟩ := hrowsF m (by omega)
    rw [mem_properColoringsFinset_iff]
    intro u v huv
    rw [hfxor u, hfxor v]
    have hcomp_eq : s.mem (compBase + u.1) = s.mem (compBase + v.1) :=
      (hreach u v).mp huv.reachable
    have hcol_ne : (s.mem (colBase + u.1) == 1) ≠ (s.mem (colBase + v.1) == 1) := by
      have h1 := hcol01 u; have h2 := hcol01 v; have h3 := hcol_prop u v huv
      have hu : s.mem (colBase + u.1) = 0 ∨ s.mem (colBase + u.1) = 1 := by omega
      have hv : s.mem (colBase + v.1) = 0 ∨ s.mem (colBase + v.1) = 1 := by omega
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
    rw [hcomp_eq]
    cases ha : (s.mem (colBase + u.1) == 1) <;> cases hb : (s.mem (colBase + v.1) == 1) <;>
      cases f (s.mem (compBase + v.1)) == 1 <;> simp_all
  have hinj : ∀ m₁ < numCols, ∀ m₂ < numCols,
      (fun v : Fin n => sF.mem (outBase + m₁ * n + v.1) == 1) =
        (fun v : Fin n => sF.mem (outBase + m₂ * n + v.1) == 1) → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨_, f₁, hf₁01, hf₁sum, hf₁xor⟩ := hrowsF m₁ (by omega)
    obtain ⟨_, f₂, hf₂01, hf₂sum, hf₂xor⟩ := hrowsF m₂ (by omega)
    rw [← hf₁sum, ← hf₂sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨r, hr⟩ := hcomp_surj j.1 j.isLt
    have hpt := congrFun heq r
    rw [hf₁xor r, hf₂xor r, hr] at hpt
    have h1 := hf₁01 j.1 j.isLt
    have h2 := hf₂01 j.1 j.isLt
    have hfj : f₁ j.1 = f₂ j.1 := by
      have ha : f₁ j.1 = 0 ∨ f₁ j.1 = 1 := by omega
      have hb : f₂ j.1 = 0 ∨ f₂ j.1 = 1 := by omega
      cases hc : (s.mem (colBase + r.1) == 1) <;>
        rw [hc] at hpt <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          simp [ha, hb] at hpt ⊢
    rw [hfj]
  have hsurj : ∀ ψ ∈ properColoringsFinset G, ∃ m < numCols,
      (fun v : Fin n => sF.mem (outBase + m * n + v.1) == 1) = ψ := by
    let g : Fin numCols → {c // c ∈ properColoringsFinset G} :=
      fun m => ⟨fun v => sF.mem (outBase + m.1 * n + v.1) == 1, hmem_prop m.1 m.isLt⟩
    have hg_inj : Function.Injective g := fun m₁ m₂ h =>
      Fin.ext (hinj m₁.1 m₁.isLt m₂.1 m₂.isLt (congrArg Subtype.val h))
    have hcard : Fintype.card (Fin numCols) = Fintype.card {c // c ∈ properColoringsFinset G} := by
      rw [Fintype.card_fin, Fintype.card_coe, card_properColoringsFinset G hBip,
        BFSResult.card_components_eq ⟨hnc_le, hcomp_lt, hcomp_surj, hreach, hcol01, hcol_prop⟩]
    have hg_bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩
    intro ψ hψ
    obtain ⟨m, hm⟩ := hg_bij.2 ⟨ψ, hψ⟩
    exact ⟨m.1, m.isLt, congrArg Subtype.val hm⟩
  dsimp only [s1, numCols, StateTransitionSpec.clientState] at hcost_loop
  exact ⟨⟨hm01, hmem_prop, hinj, hsurj⟩, by omega, hfrF⟩

/-- `enumColoringsProg` never alters the memory allocation frontier. -/
theorem frontier_enumColoringsProg
    (d : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientState s (enumColoringsProg d)).frontier = s.frontier := by
  rcases d with ⟨⟨⟨n, numComp, numCols⟩, ⟨compBase, colBase⟩⟩, ⟨bitsBase, outBase⟩⟩
  unfold enumColoringsProg
  simp only [client_simps]
  have hfr_fill := frontier_fillRange ((bitsBase, 0), numComp) s
  dsimp only [StateTransitionSpec.clientState] at hfr_fill ⊢
  refine iterate_invariant_of enumMaskStep _ (fun _ _ t' => t'.frontier = s.frontier)
    (fun _ x t' ht' => by
      unfold enumMaskStep; simp only [client_simps]
      have h1 := iterate_invariant_of writeColStep
        ((n, numComp, compBase), (colBase, bitsBase, x.2))
        (fun _ _ u => u.frontier = t'.frontier)
        (fun _ idx u hu => by
          unfold writeColStep; simp only [client_simps]
          split_ifs <;> simp only [client_simps] <;> try exact hu
          split_ifs <;> simp only [client_simps] <;> exact hu)
        (n := n) (a := 0) (s := t') rfl
      have h2 := iterate_invariant_of incBitStep bitsBase
        (fun _ _ u => u.frontier = t'.frontier)
        (fun _ jc u hu => by
          unfold incBitStep; simp only [client_simps]
          split_ifs <;> simp only [client_simps] <;> exact hu)
        (n := numComp) (a := (0, 1)) h1
      dsimp only [StateTransitionSpec.clientState] at h2 ⊢
      exact h2.trans ht') hfr_fill

/-! ### Top-Level Static Enumeration Program & Observation 2 (`main.tex:445`) -/

/-- Top-level static Word-RAM program for **Observation 2** (`main.tex:445`): reads
`encodeStaticCSR G`, computes its connected components and a base proper `2`-colouring via
`bipartiteBFSProg`, allocates the output array, enumerates all `2 ^ |Components(G)|` proper
`2`-colourings at `stOutBase n M`, and returns `|φ₂(G)| = 2 ^ |Components(G)|`. -/
@[expose] def staticEnumProg : Unit → Memory.Prog ℕ
  | () => do
    let n ← Memory.read 1
    let M ← Memory.read 2
    let compBase := 4 + n + M
    let colBase := compBase + n
    let queueBase := colBase + n
    let bitsBase := queueBase + n
    let outBase := bitsBase + n
    let _ ← Memory.allocDirty (4 * n)
    let numComp ← bipartiteBFSProg (((n, M), (3, 4 + n)), ((compBase, colBase), queueBase))
    let numCols ← pow2Prog numComp
    let _ ← Memory.allocDirty (n * numCols)
    enumColoringsProg (((n, numComp, numCols), (compBase, colBase)), (bitsBase, outBase))
    pure numCols

private theorem staticEnumProg_realizes :
    Realizes .exact staticEnumProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        let n := s.mem 1
        let M := s.mem 2
        let s1 : Memory.State := ⟨s.mem, s.frontier + 4 * n⟩
        let numComp := (Memory.spec 0).clientResult s1
          (bipartiteBFSProg (((n, M), (3, 4 + n)),
            ((4 + n + M, 4 + n + M + n), 4 + n + M + n + n)))
        Fits w (staticWorkspace n M numComp))
      (fun _ _ => 0) := by
  unfold staticEnumProg
  realize [bipartiteBFSProg_realizes, pow2Prog_realizes, enumColoringsProg_realizes]
  all_goals
    dsimp only at h
    rw [staticWorkspace_eq_add] at h
    set n := s.mem 1
    set M := s.mem 2
    set s1 : Memory.State := ⟨s.mem, s.frontier + 4 * n⟩
    set numComp := (Memory.spec 0).clientResult s1
      (bipartiteBFSProg (((n, M), (3, 4 + n)),
        ((4 + n + M, 4 + n + M + n), 4 + n + M + n + n)))
    have hnc_le : numComp ≤ n := (bipartiteBFSProg_result_le _ s1).1
    have hpow_le : 2 ^ numComp ≤ 4 + 5 * n + M + n * 2 ^ numComp := by
      by_cases hn0 : n = 0
      · have h0 : numComp = 0 := by omega
        rw [h0]; omega
      · have : 2 ^ numComp ≤ n * 2 ^ numComp := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hcomm : 2 ^ numComp * n = n * 2 ^ numComp := by ring
    try rw [(pow2Prog_spec numComp _).1]
    exact h.of_le (by omega)

private theorem staticEnumProg_eval (s : Memory.State) :
    let n := s.mem 1
    let M := s.mem 2
    let s1 : Memory.State := ⟨s.mem, s.frontier + 4 * n⟩
    let bfs := bipartiteBFSProg (((n, M), (3, 4 + n)),
      ((4 + n + M, 4 + n + M + n), 4 + n + M + n + n))
    let numComp := (Memory.spec 0).clientResult s1 bfs
    let s2 := (Memory.spec 0).clientState s1 bfs
    let s3 := (Memory.spec 0).clientState s2 (Memory.allocDirty (n * 2 ^ numComp))
    let enumP := enumColoringsProg (((n, numComp, 2 ^ numComp),
      (4 + n + M, 4 + n + M + n)), (4 + n + M + n + n + n, 4 + n + M + n + n + n + n))
    (Memory.spec 0).clientResult s (staticEnumProg ()) = 2 ^ numComp ∧
    ((Memory.spec 0).clientState s (staticEnumProg ())).mem =
      ((Memory.spec 0).clientState s3 enumP).mem ∧
    memoryCost (staticEnumProg ()) s =
      4 + memoryCost bfs s1 + memoryCost (pow2Prog numComp) s2 + memoryCost enumP s3 := by
  intro n M s1 bfs numComp s2 s3 enumP
  obtain ⟨hpow_res, hpow_st, _⟩ := pow2Prog_spec numComp s2
  unfold staticEnumProg
  simp only [client_simps]
  change (Memory.spec 0).clientResult s2 (pow2Prog numComp) = 2 ^ numComp ∧
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState ((Memory.spec 0).clientState s2 (pow2Prog numComp))
        (Memory.allocDirty (n * (Memory.spec 0).clientResult s2 (pow2Prog numComp))))
      (enumColoringsProg (((n, numComp, (Memory.spec 0).clientResult s2 (pow2Prog numComp)),
        (4 + n + M, 4 + n + M + n)), (4 + n + M + n + n + n, 4 + n + M + n + n + n + n)))).mem =
      ((Memory.spec 0).clientState s3 enumP).mem ∧
    1 + (1 + (1 + (memoryCost bfs s1 + (memoryCost (pow2Prog numComp) s2 +
      (1 + (memoryCost (enumColoringsProg
        (((n, numComp, (Memory.spec 0).clientResult s2 (pow2Prog numComp)),
          (4 + n + M, 4 + n + M + n)), (4 + n + M + n + n + n, 4 + n + M + n + n + n + n)))
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s2 (pow2Prog numComp))
          (Memory.allocDirty (n * (Memory.spec 0).clientResult s2 (pow2Prog numComp)))) + 0)))))) =
      4 + memoryCost bfs s1 + memoryCost (pow2Prog numComp) s2 + memoryCost enumP s3
  rw [hpow_res, hpow_st]
  exact ⟨rfl, rfl, by dsimp only [enumP, s3]; omega⟩

private theorem validHistory_staticEnumProg {w : ℕ} {s : Memory.State}
    (hfr : s.frontier = 4 + s.mem 1 + s.mem 2)
    (hw : Fits w (staticWorkspace (s.mem 1) (s.mem 2)
      ((Memory.spec 0).clientResult ⟨s.mem, s.frontier + 4 * s.mem 1⟩
        (bipartiteBFSProg (((s.mem 1, s.mem 2), (3, 4 + s.mem 1)),
          ((4 + s.mem 1 + s.mem 2, 4 + s.mem 1 + s.mem 2 + s.mem 1),
            4 + s.mem 1 + s.mem 2 + s.mem 1 + s.mem 1)))))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (staticEnumProg ())) := by
  let n := s.mem 1
  let M := s.mem 2
  let s1 : Memory.State := ⟨s.mem, s.frontier + 4 * n⟩
  let bfs := bipartiteBFSProg (((n, M), (3, 4 + n)),
    ((4 + n + M, 4 + n + M + n), 4 + n + M + n + n))
  let numComp := (Memory.spec 0).clientResult s1 bfs
  have h1_fit : Fits w 1 := hw.of_le (by rw [staticWorkspace_eq_add]; omega)
  have hnc_le : numComp ≤ n := (bipartiteBFSProg_result_le _ s1).1
  have hfr1 : s1.frontier = 4 + 5 * n + M := by dsimp only [s1, n, M]; omega
  have hfr2 : ((Memory.spec 0).clientState s1 bfs).frontier = 4 + 5 * n + M :=
    (bipartiteBFSProg_result_le _ s1).2.trans hfr1
  unfold staticEnumProg
  refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
  refine validHistory_allocDirty_bind (by
    rw [hfr]; exact hw.of_le (by rw [staticWorkspace_eq_add]; omega)) ?_
  refine validHistory_bind_step (validHistory_bipartiteBFSProg
    (by dsimp only; omega)
    (by dsimp only; omega)
    (by dsimp only; omega)
    (by dsimp only; omega)
    (by dsimp only; omega)
    (hw.of_le (by rw [staticWorkspace_eq_add]; dsimp only; omega)) h1_fit) ?_
  refine validHistory_bind_step (validHistory_pow2Prog (by rw [hfr2]; omega)) ?_
  obtain ⟨hpow_res, hpow_st, _⟩ := pow2Prog_spec numComp ((Memory.spec 0).clientState s1 bfs)
  rw [hpow_res, hpow_st]
  refine validHistory_allocDirty_bind (by
    rw [hfr2]
    exact hw.of_le (by rw [staticWorkspace_eq_add])) ?_
  refine validHistory_bind_step (validHistory_enumColoringsProg
    (by dsimp only; rw [hfr2]; dsimp only [n, M]; omega)
    (by dsimp only; rw [hfr2]; dsimp only [n, M]; omega)
    (by dsimp only; rw [hfr2]; dsimp only [n, M]; omega)
    (by dsimp only; rw [hfr2]; dsimp only [n, M, numComp, bfs, s1] at hnc_le ⊢; omega)
    (by
      dsimp only; rw [hfr2]
      have hcomm : 2 ^ numComp * n = n * 2 ^ numComp := by ring
      dsimp only [n, M, numComp, bfs, s1] at hcomm ⊢; omega)
    h1_fit) (validHistory_pure w _ _)

/-- **Observation 2 (`main.tex:445`, general form)**: there is a single uniform flat Word-RAM
program over `Cslib.WordRAM.Basis.exact` that, on any bipartite graph `G : SimpleGraph (Fin n)`
with at most `k` connected components encoded as `encodeStaticCSR G`, enumerates all
`2 ^ |Components(G)|` proper `2`-colourings of `G` in `stOutBase n (2 * |E|)` within
`C * (n + |E| + 1) * 2 ^ k` instructions whenever `staticWorkspace n (2 * |E|) k` fits in a
machine word. -/
theorem observation_2_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
        (k w : ℕ),
        G.IsBipartite →
        Fintype.card G.ConnectedComponent ≤ k →
        Fits w (staticWorkspace n (2 * G.edgeFinset.card) k) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeStaticCSR G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + G.edgeFinset.card + 1) * 2 ^ k ∧
          res = 2 ^ Fintype.card G.ConnectedComponent ∧
          ColoringsAt G res (stOutBase n (2 * G.edgeFinset.card)) ⟨y.mem, 0⟩ := by
  obtain ⟨r, C₀, pc, prog, _, _, hprog⟩ :=
    staticEnumProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨r, 18 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n G _ _ k w hBip hcomp hw
  set words := encodeStaticCSR G
  let M := 2 * G.edgeFinset.card
  set s₀ := Memory.State.init words
  have hs0_1 : s₀.mem 1 = n := rfl
  have hs0_2 : s₀.mem 2 = M := rfl
  have hfr0 : s₀.frontier = 4 + n + M := by
    change words.length + 1 = 4 + n + M; rw [length_encodeStaticCSR]; omega
  have hlen_fit : Fits w (words.length + 1) := by
    rw [length_encodeStaticCSR]
    exact hw.of_le (by rw [staticWorkspace_eq_add]; omega)
  have hin_fit : InputFits w words := inputFits_encodeStaticCSR G hw
  set s1 : Memory.State := ⟨s₀.mem, s₀.frontier + 4 * n⟩
  have hcsr1 : CSRAt G 3 (4 + n) 0 s1 := csrAt_static_init G
  set bfs := bipartiteBFSProg (((n, M), (3, 4 + n)),
    ((4 + n + M, 4 + n + M + n), 4 + n + M + n + n))
  obtain ⟨hbfs, hbfs_cost⟩ := bipartiteBFSProg_spec_and_cost G hBip hcsr1 (M := M)
    (compBase := 4 + n + M) (colBase := 4 + n + M + n) (queueBase := 4 + n + M + n + n)
    (by dsimp only [M]; omega) (by omega) (by dsimp only [M]; omega) (by omega) (by omega)
  set numComp := (Memory.spec 0).clientResult s1 bfs
  have hnc_eq : numComp = Fintype.card G.ConnectedComponent :=
    (BFSResult.card_components_eq hbfs).symm
  have hnc_le_k : numComp ≤ k := hnc_eq ▸ hcomp
  have hpow_le_k : 2 ^ numComp ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hnc_le_k
  have hw_nc : Fits w (staticWorkspace n M numComp) := by
    refine hw.of_le ?_
    rw [staticWorkspace_eq_add, staticWorkspace_eq_add]
    dsimp only [M]
    have := Nat.mul_le_mul_left n hpow_le_k
    omega
  have hsafe : Fits w (staticWorkspace (s₀.mem 1) (s₀.mem 2)
      ((Memory.spec 0).clientResult ⟨s₀.mem, s₀.frontier + 4 * s₀.mem 1⟩
        (bipartiteBFSProg (((s₀.mem 1, s₀.mem 2), (3, 4 + s₀.mem 1)),
          ((4 + s₀.mem 1 + s₀.mem 2, 4 + s₀.mem 1 + s₀.mem 2 + s₀.mem 1),
            4 + s₀.mem 1 + s₀.mem 2 + s₀.mem 1 + s₀.mem 1))))) := by
    simpa only [hs0_1, hs0_2] using hw_nc
  have hv : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (staticEnumProg ())) :=
    validHistory_staticEnumProg (by rw [hs0_1, hs0_2, hfr0]) hsafe
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hlen_fit hin_fit hsafe hv
  rw [clientResult_width w (staticEnumProg ())] at hhalt
  rw [clientState_width w (staticEnumProg ())] at hmem
  set s2 := (Memory.spec 0).clientState s1 bfs
  obtain ⟨_, _, hpow_cost⟩ := pow2Prog_spec numComp s2
  set s3 := (Memory.spec 0).clientState s2 (Memory.allocDirty (n * 2 ^ numComp))
  have hs3_mem : s3.mem = s2.mem := rfl
  have hbfs3 : BFSResult G numComp (4 + n + M) (4 + n + M + n) s3 := hbfs.of_mem_eq hs3_mem
  obtain ⟨hcols, henum_cost, _⟩ := enumColoringsProg_spec_and_cost G hBip hbfs3
    (bitsBase := 4 + n + M + n + n + n) (outBase := 4 + n + M + n + n + n + n)
    (by omega) (by omega) (by have := hbfs.1; omega)
  have hev := staticEnumProg_eval s₀
  rw [hs0_1, hs0_2] at hev
  obtain ⟨hres_eq, hst_eq, hstep_cost⟩ := hev
  have hmc_le : memoryCost (staticEnumProg ()) s₀ ≤ 17 * (n + G.edgeFinset.card + 1) * 2 ^ k := by
    have hnc_le_n : numComp ≤ n := hbfs.1
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have htotal : memoryCost (staticEnumProg ()) s₀ ≤
        4 + (9 * n + 10 * G.edgeFinset.card) + numComp +
          (numComp + (1 + 4 * n + 2 * numComp) * 2 ^ numComp) := by
      dsimp only [s1, bfs, numComp, s2, s3] at hbfs_cost hpow_cost henum_cost ⊢
      rw [hstep_cost]; omega
    have h1 : (1 + 4 * n + 2 * numComp) * 2 ^ numComp ≤ (6 * n + 1) * 2 ^ k := by
      calc (1 + 4 * n + 2 * numComp) * 2 ^ numComp
          ≤ (6 * n + 1) * 2 ^ numComp := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (6 * n + 1) * 2 ^ k := Nat.mul_le_mul_left _ hpow_le_k
    have h2 : 4 + (9 * n + 10 * G.edgeFinset.card) + 2 * numComp ≤
        (11 * n + 10 * G.edgeFinset.card + 4) * 2 ^ k := by
      calc 4 + (9 * n + 10 * G.edgeFinset.card) + 2 * numComp
          ≤ 11 * n + 10 * G.edgeFinset.card + 4 := by omega
        _ ≤ (11 * n + 10 * G.edgeFinset.card + 4) * 2 ^ k :=
            Nat.le_mul_of_pos_right _ hpow_pos
    calc memoryCost (staticEnumProg ()) s₀
        ≤ (11 * n + 10 * G.edgeFinset.card + 4) * 2 ^ k + (6 * n + 1) * 2 ^ k := by omega
      _ = (17 * n + 10 * G.edgeFinset.card + 5) * 2 ^ k := by ring
      _ ≤ (17 * (n + G.edgeFinset.card + 1)) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 17 * (n + G.edgeFinset.card + 1) * 2 ^ k := by ring
  have h1_le : 1 ≤ (n + G.edgeFinset.card + 1) * 2 ^ k :=
    Nat.mul_le_mul (show 1 ≤ n + G.edgeFinset.card + 1 by omega) (Nat.one_le_pow k 2 (by decide))
  have hsteps_le : steps + 1 ≤ (18 * C₀ + 2) * (n + G.edgeFinset.card + 1) * 2 ^ k := by
    have hc1 : 17 * (n + G.edgeFinset.card + 1) * 2 ^ k + 1 ≤
        18 * (n + G.edgeFinset.card + 1) * 2 ^ k := by
      calc 17 * (n + G.edgeFinset.card + 1) * 2 ^ k + 1
          ≤ 17 * (n + G.edgeFinset.card + 1) * 2 ^ k + (n + G.edgeFinset.card + 1) * 2 ^ k :=
            Nat.add_le_add_left h1_le _
        _ = 18 * (n + G.edgeFinset.card + 1) * 2 ^ k := by ring
    calc steps + 1
        ≤ C₀ * (memoryCost (staticEnumProg ()) s₀ + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (17 * (n + G.edgeFinset.card + 1) * 2 ^ k + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (by omega)) 1
      _ ≤ C₀ * (18 * (n + G.edgeFinset.card + 1) * 2 ^ k) +
            (n + G.edgeFinset.card + 1) * 2 ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left C₀ hc1) h1_le
      _ ≤ C₀ * (18 * (n + G.edgeFinset.card + 1) * 2 ^ k) +
            2 * ((n + G.edgeFinset.card + 1) * 2 ^ k) :=
          Nat.add_le_add_left (by omega) _
      _ = (18 * C₀ + 2) * (n + G.edgeFinset.card + 1) * 2 ^ k := by ring
  have hout_eq : WordEncoding.encode (α := ℕ)
      ((Memory.spec 0).clientResult s₀ (staticEnumProg ())) 0 = 2 ^ numComp := by
    change (Memory.spec 0).clientResult s₀ (staticEnumProg ()) = 2 ^ numComp
    exact hres_eq
  rw [hout_eq] at hhalt
  have hymem : y.mem = ((Memory.spec 0).clientState s3
      (enumColoringsProg (((n, numComp, 2 ^ numComp), (4 + n + M, 4 + n + M + n)),
        (4 + n + M + n + n + n, 4 + n + M + n + n + n + n)))).mem :=
    (congrArg Memory.State.mem hmem).trans hst_eq
  have hout_addr : 4 + n + M + n + n + n + n = stOutBase n M := by rw [stOutBase_eq_add]; omega
  refine ⟨y, steps, 2 ^ numComp, hruns, hhalt, hsteps_le, by rw [hnc_eq], ?_⟩
  rw [← hout_addr]
  simpa only [ColoringsAt, hymem] using hcols

/-- **Observation 2 (`main.tex:445`, exact `O(|E| · 2 ^ k)` form without isolated vertices)**:
when `1 ≤ n` and every vertex has positive degree (`∀ v, 0 < G.degree v`), `n ≤ 2 |E|`, so the
uniform Word-RAM enumeration of `observation_2_wordRAM` runs in `O(|E| · 2 ^ k)` instructions. -/
theorem observation_2_wordRAM_no_isolated :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
        (k w : ℕ),
        1 ≤ n →
        (∀ v : Fin n, 0 < G.degree v) →
        G.IsBipartite →
        Fintype.card G.ConnectedComponent ≤ k →
        Fits w (staticWorkspace n (2 * G.edgeFinset.card) k) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeStaticCSR G)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * G.edgeFinset.card * 2 ^ k ∧
          res = 2 ^ Fintype.card G.ConnectedComponent ∧
          ColoringsAt G res (stOutBase n (2 * G.edgeFinset.card)) ⟨y.mem, 0⟩ := by
  obtain ⟨r, C, pc, hC, prog, hprog⟩ := observation_2_wordRAM
  refine ⟨r, 5 * C, pc, by omega, prog, ?_⟩
  intro n G _ _ k w hn hdeg hBip hcomp hw
  obtain ⟨y, steps, res, hruns, hhalt, hsteps, hres, hcols⟩ := hprog G k w hBip hcomp hw
  have hn_le : n ≤ 2 * G.edgeFinset.card := by
    have hsum : ∑ _v : Fin n, 1 ≤ ∑ v : Fin n, G.degree v :=
      Finset.sum_le_sum fun v _ => hdeg v
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
      G.sum_degrees_eq_twice_card_edges] at hsum
    exact hsum
  have hbound : n + G.edgeFinset.card + 1 ≤ 5 * G.edgeFinset.card := by omega
  refine ⟨y, steps, res, hruns, hhalt, ?_, hres, hcols⟩
  calc steps + 1
      ≤ C * (n + G.edgeFinset.card + 1) * 2 ^ k := hsteps
    _ ≤ C * (5 * G.edgeFinset.card) * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hbound)
    _ = 5 * C * G.edgeFinset.card * 2 ^ k := by ring

end Papers.arxiv_2511_20338
