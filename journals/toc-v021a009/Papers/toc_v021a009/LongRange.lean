module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Cslib.Algorithms.Lean.TimeM
public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.IntervalProg
public import Papers.toc_v021a009.LongRangeLower
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long-Range Preprocessing: Sharp Three-Gate Repair of Lemma 3.7 (Section 3.3)

This module proves the sharp **three-gate** repair of Lemma 3.7 of
Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear Operators*, Theory of Computing, Vol. 21,
Article 9, 2025, `doi:10.4086/toc.2025.v021a009`): `longRangeBuild n` runs in `TimeM ℕ` time
`≤ 6 * n` and outputs a binary regular `IntervalProg n` of size `≤ 6 * n` such that every range
`q : Range n` of length `≥ max 1 (Nat.log 2 n)` is answerable in at most **three** additional
binary gates (`lemma_3_7_repaired`). The refutation of the literal two-gate claim is proved in
`Papers.«toc-v021a009».LongRangeLower`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits Cslib.Algorithms.Lean

/-! ## Part 2: Sharp Three-Gate Repair of Lemma 3.7 -/

/-- A range `q` is computable from the wires of `p` using at most three additional binary gates if
appending 0, 1, 2, or 3 binary `mul` gates to `p` yields a wire evaluating to `q.eval x` over every
semigroup `S`. -/
@[expose] def ComputableInThreeExtraGates {n s : ℕ} (p : Program semigroupBinarySig n s)
    (q : Range n) : Prop :=
  ComputableInTwoExtraGates p q ∨
  (∃ l₁ : Line semigroupBinarySig n s, ∃ l₂ : Line semigroupBinarySig n (s + 1),
    ∃ l₃ : Line semigroupBinarySig n (s + 2), ∃ w : Wire n (s + 3),
      ∀ (S : Type) [Semigroup S] (x : Fin n → S),
        (((p.gate l₁).gate l₂).gate l₃).trace (binSemigroupInterp S) x w = q.eval x)

/-- Predicate stating that `q : Range n` is partitioned by a nonempty list of at most `4` wires
of `ip` (hence computable in at most **three** additional binary gates, preserving regularity and
exact evaluation in every semigroup). -/
@[expose] def IntervalProg.AnswerableInThreeGates {n : ℕ} (ip : IntervalProg n)
    (q : Range n) : Prop :=
  ∃ ws : List (Wire n ip.size),
    ∃ hne : ws ≠ [],
    ws.length ≤ 4 ∧
    (∀ j : Fin n,
      (ws.map fun w ↦
        if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum =
      if q.left ≤ j ∧ j ≤ q.right then 1 else 0) ∧
    listProd (ws.map fun w ↦ (ip.wireRange w).word) (by simpa using hne) = q.word

theorem IntervalProg.AnswerableInThreeGates.computableInThreeExtraGates {n : ℕ}
    {ip : IntervalProg n} {q : Range n} (h : ip.AnswerableInThreeGates q) :
    ComputableInThreeExtraGates ip.program q := by
  obtain ⟨ws, hne, hlen, _, hword⟩ := h
  have heval_list : ∀ (S : Type) [Semigroup S] (x : Fin n → S),
      listProd (ws.map fun w ↦ ip.program.trace (binSemigroupInterp S) x w)
        (by simpa using hne) = q.eval x := by
    intro S _ x
    have hmap : ∀ (us : List (Wire n ip.size)) (hus : us ≠ []),
        listProd (us.map fun w ↦ ip.program.trace (binSemigroupInterp S) x w)
          (by simpa using hus) =
          FreeSemigroup.lift x (listProd (us.map fun w ↦ (ip.wireRange w).word)
            (by simpa using hus)) := by
      intro us
      induction us with
      | nil => intro h0; exact absurd rfl h0
      | cons w t ih =>
        intro _
        cases t with
        | nil =>
          change listProd [ip.program.trace (binSemigroupInterp S) x w] _ =
            FreeSemigroup.lift x (listProd [(ip.wireRange w).word] _)
          rw [listProd_singleton, listProd_singleton, ip.eval_wire x w, Range.eval_eq]
        | cons w' t' =>
          change listProd (ip.program.trace (binSemigroupInterp S) x w ::
              ip.program.trace (binSemigroupInterp S) x w' ::
              t'.map fun u ↦ ip.program.trace (binSemigroupInterp S) x u) _ =
            FreeSemigroup.lift x (listProd ((ip.wireRange w).word :: (ip.wireRange w').word ::
              t'.map fun u ↦ (ip.wireRange u).word) _)
          rw [listProd_cons_cons, listProd_cons_cons, map_mul, ip.eval_wire x w, Range.eval_eq]
          congr 1
          exact ih (List.cons_ne_nil _ _)
    rw [hmap ws hne, hword, Range.eval_eq]
  rcases ws with _ | ⟨w₁, ws₁⟩
  · exact absurd rfl hne
  · rcases ws₁ with _ | ⟨w₂, ws₂⟩
    · left; left
      refine ⟨w₁, fun S _ x ↦ ?_⟩
      have h1 := heval_list S x
      change listProd [ip.program.trace (binSemigroupInterp S) x w₁] _ = q.eval x at h1
      rwa [listProd_singleton] at h1
    · rcases ws₂ with _ | ⟨w₃, ws₃⟩
      · left; right; left
        let l₁ : Line semigroupBinarySig n ip.size := ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
        refine ⟨l₁, .gate (Fin.last ip.size), fun S _ x ↦ ?_⟩
        rw [Program.trace_gate_last]
        have h1 := heval_list S x
        change listProd [ip.program.trace (binSemigroupInterp S) x w₁,
          ip.program.trace (binSemigroupInterp S) x w₂] _ = q.eval x at h1
        rw [listProd_cons_cons, listProd_singleton] at h1
        exact h1
      · rcases ws₃ with _ | ⟨w₄, ws₄⟩
        · left; right; right
          let l₁ : Line semigroupBinarySig n ip.size :=
            ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
          let l₂ : Line semigroupBinarySig n (ip.size + 1) :=
            ⟨.mul, fun i ↦ if i.val = 0 then .gate (Fin.last ip.size) else w₃.castSucc⟩
          refine ⟨l₁, l₂, .gate (Fin.last (ip.size + 1)), fun S _ x ↦ ?_⟩
          rw [Program.trace_gate_last]
          change (ip.program.gate l₁).trace (binSemigroupInterp S) x (.gate (Fin.last ip.size)) *
            (ip.program.gate l₁).trace (binSemigroupInterp S) x w₃.castSucc = q.eval x
          rw [Program.trace_gate_last, Program.trace_gate_castSucc]
          have h1 := heval_list S x
          change listProd [ip.program.trace (binSemigroupInterp S) x w₁,
            ip.program.trace (binSemigroupInterp S) x w₂,
            ip.program.trace (binSemigroupInterp S) x w₃] _ = q.eval x at h1
          rw [listProd_cons_cons, listProd_cons_cons, listProd_singleton] at h1
          change (ip.program.trace (binSemigroupInterp S) x w₁ *
            ip.program.trace (binSemigroupInterp S) x w₂) *
            ip.program.trace (binSemigroupInterp S) x w₃ = q.eval x
          rw [mul_assoc]
          exact h1
        · rcases ws₄ with _ | ⟨w₅, ws₅⟩
          · right
            let l₁ : Line semigroupBinarySig n ip.size :=
              ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
            let l₂ : Line semigroupBinarySig n (ip.size + 1) :=
              ⟨.mul, fun i ↦ if i.val = 0 then .gate (Fin.last ip.size) else w₃.castSucc⟩
            let l₃ : Line semigroupBinarySig n (ip.size + 2) :=
              ⟨.mul, fun i ↦ if i.val = 0 then .gate (Fin.last (ip.size + 1))
                             else w₄.castSucc.castSucc⟩
            refine ⟨l₁, l₂, l₃, .gate (Fin.last (ip.size + 2)), fun S _ x ↦ ?_⟩
            rw [Program.trace_gate_last]
            change ((ip.program.gate l₁).gate l₂).trace (binSemigroupInterp S) x
                (.gate (Fin.last (ip.size + 1))) *
              ((ip.program.gate l₁).gate l₂).trace (binSemigroupInterp S) x
                w₄.castSucc.castSucc = q.eval x
            rw [Program.trace_gate_last, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
            change ((ip.program.gate l₁).trace (binSemigroupInterp S) x (.gate (Fin.last ip.size)) *
              (ip.program.gate l₁).trace (binSemigroupInterp S) x w₃.castSucc) *
              ip.program.trace (binSemigroupInterp S) x w₄ = q.eval x
            rw [Program.trace_gate_last, Program.trace_gate_castSucc]
            have h1 := heval_list S x
            change listProd [ip.program.trace (binSemigroupInterp S) x w₁,
              ip.program.trace (binSemigroupInterp S) x w₂,
              ip.program.trace (binSemigroupInterp S) x w₃,
              ip.program.trace (binSemigroupInterp S) x w₄] _ = q.eval x at h1
            rw [listProd_cons_cons, listProd_cons_cons, listProd_cons_cons,
              listProd_singleton] at h1
            change ((ip.program.trace (binSemigroupInterp S) x w₁ *
              ip.program.trace (binSemigroupInterp S) x w₂) *
              ip.program.trace (binSemigroupInterp S) x w₃) *
              ip.program.trace (binSemigroupInterp S) x w₄ = q.eval x
            rw [mul_assoc, mul_assoc]
            exact h1
          · simp at hlen; omega

/-- Block decomposition of `Fin n` into `m` contiguous blocks of size `b` (last block possibly
shorter). -/
def blockRange {n b : ℕ} (hb : 0 < b) (k : ℕ) (hk : k * b < n) : Range n :=
  ⟨⟨k * b, hk⟩, ⟨min n ((k + 1) * b) - 1, by omega⟩, by
    change k * b ≤ min n ((k + 1) * b) - 1
    have : k * b + b = (k + 1) * b := by ring
    omega⟩

/-- Carrier bundling an `IntervalProg n` with wires computing `m` consecutive adjacent blocks. -/
private structure BlockProg (n m : ℕ) (blocks : Fin m → Range n) where
  prog : IntervalProg n
  wire : Fin m → Wire n prog.size
  wire_range : ∀ k, prog.wireRange (wire k) = blocks k

private def BlockProg.addGate {n m : ℕ} {blocks : Fin m → Range n}
    (bp : BlockProg n m blocks) (w₁ w₂ : Wire n bp.prog.size)
    (hadj : (bp.prog.wireRange w₁).right.val + 1 = (bp.prog.wireRange w₂).left.val) :
    BlockProg n m blocks where
  prog := bp.prog.addGate w₁ w₂ hadj
  wire := fun k ↦ (bp.wire k).castSucc
  wire_range := fun k ↦ (bp.prog.wireRange_addGate_castSucc w₁ w₂ hadj _).trans (bp.wire_range k)

private structure BlockProgWithWire (n m : ℕ) (blocks : Fin m → Range n) (q : Range n) where
  bp : BlockProg n m blocks
  resWire : Wire n bp.prog.size
  res_range : bp.prog.wireRange resWire = q

private theorem blocks_mono_left_le_right {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val) :
    ∀ (d : ℕ) (a b : Fin m), b.val = a.val + d → (blocks a).left ≤ (blocks b).right
  | 0, a, b, h => by
    have : a = b := Fin.ext (by omega)
    subst this; exact (blocks a).le
  | d + 1, a, b, h => by
    have ha1 : a.val + 1 < m := by have := b.isLt; omega
    have h1 : (blocks a).left.val ≤ (blocks a).right.val := (blocks a).le
    have h2 : (blocks a).right.val + 1 = (blocks ⟨a.val + 1, ha1⟩).left.val := hadjB a.val ha1
    have h3 : (blocks ⟨a.val + 1, ha1⟩).left.val ≤ (blocks b).right.val :=
      blocks_mono_left_le_right blocks hadjB d ⟨a.val + 1, ha1⟩ b (by dsimp only; omega)
    change (blocks a).left.val ≤ (blocks b).right.val
    omega

/-- Combine block `lo` through `lo + d` from left to right in `d` gates and `d` ticks. -/
private def buildBlockPrefixes {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (lo : Fin m) :
    (d : ℕ) → (hd : lo.val + d < m) → BlockProg n m blocks →
      TimeM ℕ (BlockProgWithWire n m blocks
        ⟨(blocks lo).left, (blocks ⟨lo.val + d, hd⟩).right,
          blocks_mono_left_le_right blocks hadjB d lo ⟨lo.val + d, hd⟩ rfl⟩)
  | 0, hd, bp =>
    pure ⟨bp, bp.wire lo, by
      rw [bp.wire_range lo]
      ext <;> simp⟩
  | d + 1, hd, bp => do
    let prev ← buildBlockPrefixes blocks hadjB lo d (by omega) bp
    TimeM.tick 1
    let nextBlk : Fin m := ⟨lo.val + (d + 1), hd⟩
    have hadj :
        (prev.bp.prog.wireRange prev.resWire).right.val + 1 =
          (prev.bp.prog.wireRange (prev.bp.wire nextBlk)).left.val := by
      rw [prev.res_range, prev.bp.wire_range nextBlk]
      have h1 := hadjB (lo.val + d) (by omega)
      have h2 : (⟨lo.val + d + 1, by omega⟩ : Fin m) = nextBlk :=
        Fin.ext (by dsimp only [nextBlk]; omega)
      simpa [h2] using h1
    let bp' := prev.bp.addGate prev.resWire (prev.bp.wire nextBlk) hadj
    let w' := prev.bp.prog.lastWire prev.resWire (prev.bp.wire nextBlk) hadj
    pure ⟨bp', w', by
      have hw := prev.bp.prog.wireRange_lastWire prev.resWire (prev.bp.wire nextBlk) hadj
      apply Range.ext
      · dsimp only [bp', w', BlockProg.addGate]; rw [hw.1, prev.res_range]
      · dsimp only [bp', w', BlockProg.addGate]; rw [hw.2, prev.bp.wire_range nextBlk]⟩

private theorem buildBlockPrefixes_size {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (lo : Fin m) :
    ∀ (d : ℕ) (hd : lo.val + d < m) (bp : BlockProg n m blocks),
      (buildBlockPrefixes blocks hadjB lo d hd bp).ret.bp.prog.size = bp.prog.size + d
  | 0, _, bp => by simp [buildBlockPrefixes]
  | d + 1, hd, bp => by
    simp only [buildBlockPrefixes, TimeM.ret_bind, TimeM.ret_pure, BlockProg.addGate,
      IntervalProg.size_addGate]
    rw [buildBlockPrefixes_size blocks hadjB lo d (by omega) bp]
    omega

private theorem buildBlockPrefixes_time {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (lo : Fin m) :
    ∀ (d : ℕ) (hd : lo.val + d < m) (bp : BlockProg n m blocks),
      (buildBlockPrefixes blocks hadjB lo d hd bp).time = d
  | 0, _, bp => by simp [buildBlockPrefixes]
  | d + 1, hd, bp => by
    simp only [buildBlockPrefixes, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [buildBlockPrefixes_time blocks hadjB lo d (by omega) bp]

private theorem buildBlockPrefixes_extends {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (lo : Fin m) :
    ∀ (d : ℕ) (hd : lo.val + d < m) (bp : BlockProg n m blocks),
      bp.prog.Extends (buildBlockPrefixes blocks hadjB lo d hd bp).ret.bp.prog
  | 0, _, bp => IntervalProg.extends_refl _
  | d + 1, hd, bp => by
    simp only [buildBlockPrefixes, TimeM.ret_bind, TimeM.ret_pure, BlockProg.addGate]
    exact IntervalProg.extends_trans
      (buildBlockPrefixes_extends blocks hadjB lo d (by omega) bp)
      (IntervalProg.extends_addGate _ _ _ _)

private theorem buildBlockPrefixes_hasRange {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (lo : Fin m) :
    ∀ (d : ℕ) (hd : lo.val + d < m) (bp : BlockProg n m blocks) (r : Fin m)
      (_hlo : lo ≤ r) (_hr : r.val ≤ lo.val + d) (hle : (blocks lo).left ≤ (blocks r).right),
      (buildBlockPrefixes blocks hadjB lo d hd bp).ret.bp.prog.HasRange
        ⟨(blocks lo).left, (blocks r).right, hle⟩
  | 0, hd, bp, r, hlo, hr, _ => by
    have hreq : r = lo := Fin.ext (by change lo.val ≤ r.val at hlo; omega)
    subst hreq
    exact ⟨bp.wire r, bp.wire_range r⟩
  | d + 1, hd, bp, r, hlo, hr, hle => by
    by_cases hlast : r.val = lo.val + (d + 1)
    · refine ⟨(buildBlockPrefixes blocks hadjB lo (d + 1) hd bp).ret.resWire, ?_⟩
      rw [(buildBlockPrefixes blocks hadjB lo (d + 1) hd bp).ret.res_range]
      have hreq : r = ⟨lo.val + (d + 1), hd⟩ := Fin.ext hlast
      subst hreq; rfl
    · have hr' : r.val ≤ lo.val + d := by omega
      have hprev := buildBlockPrefixes_hasRange blocks hadjB lo d (by omega) bp r hlo hr' hle
      simp only [buildBlockPrefixes, TimeM.ret_bind, TimeM.ret_pure, BlockProg.addGate]
      exact hprev.mono (IntervalProg.extends_addGate _ _ _ _)

/-- Combine block `hi - d` through `hi` from right to left in `d` gates and `d` ticks. -/
private def buildBlockSuffixes {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (hi : Fin m) :
    (d : ℕ) → (hd : d ≤ hi.val) → BlockProg n m blocks →
      TimeM ℕ (BlockProgWithWire n m blocks
        ⟨(blocks ⟨hi.val - d, by have := hi.isLt; omega⟩).left, (blocks hi).right,
          blocks_mono_left_le_right blocks hadjB d
            ⟨hi.val - d, by have := hi.isLt; omega⟩ hi (by dsimp only; omega)⟩)
  | 0, hd, bp =>
    pure ⟨bp, bp.wire hi, by
      rw [bp.wire_range hi]
      ext <;> simp⟩
  | d + 1, hd, bp => do
    let prev ← buildBlockSuffixes blocks hadjB hi d (by omega) bp
    TimeM.tick 1
    let prevBlk : Fin m := ⟨hi.val - (d + 1), by have := hi.isLt; omega⟩
    have hadj :
        (prev.bp.prog.wireRange (prev.bp.wire prevBlk)).right.val + 1 =
          (prev.bp.prog.wireRange prev.resWire).left.val := by
      rw [prev.res_range, prev.bp.wire_range prevBlk]
      have h1 := hadjB (hi.val - (d + 1)) (by have := hi.isLt; omega)
      have h2 : (⟨hi.val - (d + 1) + 1, by have := hi.isLt; omega⟩ : Fin m) =
          ⟨hi.val - d, by have := hi.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
      simpa [prevBlk, h2] using h1
    let bp' := prev.bp.addGate (prev.bp.wire prevBlk) prev.resWire hadj
    let w' := prev.bp.prog.lastWire (prev.bp.wire prevBlk) prev.resWire hadj
    pure ⟨bp', w', by
      have hw := prev.bp.prog.wireRange_lastWire (prev.bp.wire prevBlk) prev.resWire hadj
      apply Range.ext
      · dsimp only [bp', w', BlockProg.addGate]; rw [hw.1, prev.bp.wire_range prevBlk]
      · dsimp only [bp', w', BlockProg.addGate]; rw [hw.2, prev.res_range]⟩

private theorem buildBlockSuffixes_size {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (hi : Fin m) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (bp : BlockProg n m blocks),
      (buildBlockSuffixes blocks hadjB hi d hd bp).ret.bp.prog.size = bp.prog.size + d
  | 0, _, bp => by simp [buildBlockSuffixes]
  | d + 1, hd, bp => by
    simp only [buildBlockSuffixes, TimeM.ret_bind, TimeM.ret_pure, BlockProg.addGate,
      IntervalProg.size_addGate]
    rw [buildBlockSuffixes_size blocks hadjB hi d (by omega) bp]
    omega

private theorem buildBlockSuffixes_time {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (hi : Fin m) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (bp : BlockProg n m blocks),
      (buildBlockSuffixes blocks hadjB hi d hd bp).time = d
  | 0, _, bp => by simp [buildBlockSuffixes]
  | d + 1, hd, bp => by
    simp only [buildBlockSuffixes, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [buildBlockSuffixes_time blocks hadjB hi d (by omega) bp]

private theorem buildBlockSuffixes_extends {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (hi : Fin m) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (bp : BlockProg n m blocks),
      bp.prog.Extends (buildBlockSuffixes blocks hadjB hi d hd bp).ret.bp.prog
  | 0, _, bp => IntervalProg.extends_refl _
  | d + 1, hd, bp => by
    simp only [buildBlockSuffixes, TimeM.ret_bind, TimeM.ret_pure, BlockProg.addGate]
    exact IntervalProg.extends_trans
      (buildBlockSuffixes_extends blocks hadjB hi d (by omega) bp)
      (IntervalProg.extends_addGate _ _ _ _)

private theorem buildBlockSuffixes_hasRange {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (hi : Fin m) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (bp : BlockProg n m blocks) (l : Fin m)
      (_hl : hi.val - d ≤ l.val) (_hhi : l ≤ hi) (hle : (blocks l).left ≤ (blocks hi).right),
      (buildBlockSuffixes blocks hadjB hi d hd bp).ret.bp.prog.HasRange
        ⟨(blocks l).left, (blocks hi).right, hle⟩
  | 0, hd, bp, l, hl, hhi, _ => by
    have hleq : l = hi := Fin.ext (by change l.val ≤ hi.val at hhi; omega)
    subst hleq
    exact ⟨bp.wire l, bp.wire_range l⟩
  | d + 1, hd, bp, l, hl, hhi, hle => by
    by_cases hlast : l.val = hi.val - (d + 1)
    · refine ⟨(buildBlockSuffixes blocks hadjB hi (d + 1) hd bp).ret.resWire, ?_⟩
      rw [(buildBlockSuffixes blocks hadjB hi (d + 1) hd bp).ret.res_range]
      have hleq : l = ⟨hi.val - (d + 1), by have := hi.isLt; omega⟩ := Fin.ext hlast
      apply Range.ext
      · dsimp only; rw [hleq]
      · rfl
    · have hl' : hi.val - d ≤ l.val := by omega
      have hprev := buildBlockSuffixes_hasRange blocks hadjB hi d (by omega) bp l hl' hhi hle
      simp only [buildBlockSuffixes, TimeM.ret_bind, TimeM.ret_pure, BlockProg.addGate]
      exact hprev.mono (IntervalProg.extends_addGate _ _ _ _)

/-- Alon–Schieber divide-and-conquer on top of `m` adjacent block wires. -/
private def alonSchieberBlocks {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val)
    (lo : ℕ) : (len : ℕ) → (hhi : lo + len ≤ m) → BlockProg n m blocks →
      TimeM ℕ (BlockProg n m blocks)
  | len, hhi, bp =>
    if hlen : len ≤ 1 then
      pure bp
    else
      let mid := len / 2
      have hmid_lt : mid < len := by omega
      have hr_lt : len - mid < len := by omega
      do
        let sRes ← buildBlockSuffixes blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
          (by change mid - 1 ≤ lo + mid - 1; omega) bp
        let pRes ← buildBlockPrefixes blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
          (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp
        TimeM.tick 2
        let bpL ← alonSchieberBlocks blocks hadjB lo mid (by omega) pRes.bp
        alonSchieberBlocks blocks hadjB (lo + mid) (len - mid) (by omega) bpL
termination_by len _ _ => len

private theorem clog_div_two_le {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 (len / 2) + 1 ≤ Nat.clog 2 len := by
  have hk : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
  have hle : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have hpow : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ, mul_comm]
  have hclog : Nat.clog 2 (len / 2) ≤ Nat.clog 2 len - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).2 (by omega)
  omega

private theorem clog_sub_div_two_le {len : ℕ} (hlen : 2 ≤ len) :
    Nat.clog 2 (len - len / 2) + 1 ≤ Nat.clog 2 len := by
  have hk : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
  have hle : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by omega) len
  have hpow : 2 ^ Nat.clog 2 len = 2 * 2 ^ (Nat.clog 2 len - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ, mul_comm]
  have hclog : Nat.clog 2 (len - len / 2) ≤ Nat.clog 2 len - 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).2 (by omega)
  omega

private theorem alonSchieberBlocks_size {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ m) (bp : BlockProg n m blocks),
      (alonSchieberBlocks blocks hadjB lo len hhi bp).ret.prog.size ≤
        bp.prog.size + len * Nat.clog 2 len := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi bp
    rw [alonSchieberBlocks]
    split_ifs with hlen
    · simp
    · dsimp only [TimeM.ret_bind, TimeM.ret_pure]
      have hge2 : 2 ≤ len := by omega
      set mid := len / 2
      set sRes := (buildBlockSuffixes blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) bp).ret
      set pRes := (buildBlockPrefixes blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp).ret
      set bpL := (alonSchieberBlocks blocks hadjB lo mid (by omega) pRes.bp).ret
      have hL : bpL.prog.size ≤ pRes.bp.prog.size + mid * Nat.clog 2 mid :=
        ih mid (by omega) lo (by omega) pRes.bp
      have hR := ih (len - mid) (by omega) (lo + mid) (by omega) bpL
      have hs : sRes.bp.prog.size = bp.prog.size + (mid - 1) :=
        buildBlockSuffixes_size blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
          (by change mid - 1 ≤ lo + mid - 1; omega) bp
      have hp : pRes.bp.prog.size = sRes.bp.prog.size + (len - mid - 1) :=
        buildBlockPrefixes_size blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
          (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp
      have hclog1 : Nat.clog 2 mid + 1 ≤ Nat.clog 2 len := clog_div_two_le hge2
      have hclog2 : Nat.clog 2 (len - mid) + 1 ≤ Nat.clog 2 len := clog_sub_div_two_le hge2
      have hm1 : mid * Nat.clog 2 mid ≤ mid * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left mid (by omega)
      have hm2 : (len - mid) * Nat.clog 2 (len - mid) ≤ (len - mid) * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left (len - mid) (by omega)
      have hsum_mul :
          mid * (Nat.clog 2 len - 1) + (len - mid) * (Nat.clog 2 len - 1) =
            len * (Nat.clog 2 len - 1) := by rw [← Nat.add_mul]; congr 1; omega
      have hk1 : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
      have hlen_mul : len + len * (Nat.clog 2 len - 1) = len * Nat.clog 2 len := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.mul_add, Nat.mul_one]
        omega
      change (alonSchieberBlocks blocks hadjB (lo + mid) (len - mid) (by omega) bpL).ret.prog.size ≤
        bp.prog.size + len * Nat.clog 2 len
      omega

private theorem alonSchieberBlocks_time {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ m) (bp : BlockProg n m blocks),
      (alonSchieberBlocks blocks hadjB lo len hhi bp).time ≤ len * Nat.clog 2 len := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi bp
    rw [alonSchieberBlocks]
    split_ifs with hlen
    · simp
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have hge2 : 2 ≤ len := by omega
      set mid := len / 2
      set sRes := (buildBlockSuffixes blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) bp).ret
      set pRes := (buildBlockPrefixes blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp).ret
      set bpL := (alonSchieberBlocks blocks hadjB lo mid (by omega) pRes.bp).ret
      have hL := ih mid (by omega) lo (by omega) pRes.bp
      have hR := ih (len - mid) (by omega) (lo + mid) (by omega) bpL
      have hs := buildBlockSuffixes_time blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) bp
      have hp := buildBlockPrefixes_time blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp
      have hclog1 : Nat.clog 2 mid + 1 ≤ Nat.clog 2 len := clog_div_two_le hge2
      have hclog2 : Nat.clog 2 (len - mid) + 1 ≤ Nat.clog 2 len := clog_sub_div_two_le hge2
      have hm1 : mid * Nat.clog 2 mid ≤ mid * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left mid (by omega)
      have hm2 : (len - mid) * Nat.clog 2 (len - mid) ≤ (len - mid) * (Nat.clog 2 len - 1) :=
        Nat.mul_le_mul_left (len - mid) (by omega)
      have hsum_mul :
          mid * (Nat.clog 2 len - 1) + (len - mid) * (Nat.clog 2 len - 1) =
            len * (Nat.clog 2 len - 1) := by rw [← Nat.add_mul]; congr 1; omega
      have hk1 : 1 ≤ Nat.clog 2 len := Nat.clog_pos (by omega) (by omega)
      have hlen_mul : len + len * (Nat.clog 2 len - 1) = len * Nat.clog 2 len := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, Nat.mul_add, Nat.mul_one]
        omega
      change (buildBlockSuffixes blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
          (by change mid - 1 ≤ lo + mid - 1; omega) bp).time +
        ((buildBlockPrefixes blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
          (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp).time +
        (2 + ((alonSchieberBlocks blocks hadjB lo mid (by omega) pRes.bp).time +
          (alonSchieberBlocks blocks hadjB (lo + mid) (len - mid) (by omega) bpL).time))) ≤
        len * Nat.clog 2 len
      omega

private theorem alonSchieberBlocks_extends {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ m) (bp : BlockProg n m blocks),
      bp.prog.Extends (alonSchieberBlocks blocks hadjB lo len hhi bp).ret.prog := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi bp
    rw [alonSchieberBlocks]
    split_ifs with hlen
    · exact IntervalProg.extends_refl _
    · dsimp only [TimeM.ret_bind]
      let mid := len / 2
      let sRes := (buildBlockSuffixes blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) bp).ret
      let pRes := (buildBlockPrefixes blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp).ret
      let bpL := (alonSchieberBlocks blocks hadjB lo mid (by omega) pRes.bp).ret
      exact IntervalProg.extends_trans
        (buildBlockSuffixes_extends blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
          (by change mid - 1 ≤ lo + mid - 1; omega) bp)
        (IntervalProg.extends_trans
          (buildBlockPrefixes_extends blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
            (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp)
          (IntervalProg.extends_trans
            (ih mid (by omega) lo (by omega) pRes.bp)
            (ih (len - mid) (by omega) (lo + mid) (by omega) bpL)))

private theorem alonSchieberBlocks_answerable {n m : ℕ} (blocks : Fin m → Range n)
    (hadjB : ∀ k (hk : k + 1 < m),
      (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val) :
    ∀ (len lo : ℕ) (hhi : lo + len ≤ m) (bp : BlockProg n m blocks) (a b : Fin m),
      lo ≤ a.val → a ≤ b → b.val < lo + len →
      ∀ (hle : (blocks a).left ≤ (blocks b).right),
      (alonSchieberBlocks blocks hadjB lo len hhi bp).ret.prog.AnswerableInOneGate
        ⟨(blocks a).left, (blocks b).right, hle⟩ := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro lo hhi bp a b ha hab hb hle
    rw [alonSchieberBlocks]
    split_ifs with hlen
    · have heq : a = b := Fin.ext (by change a.val ≤ b.val at hab; omega)
      subst heq
      rw [TimeM.ret_pure]
      exact Or.inl ⟨bp.wire a, bp.wire_range a⟩
    · dsimp only [TimeM.ret_bind]
      let mid := len / 2
      let sRes := (buildBlockSuffixes blocks hadjB ⟨lo + mid - 1, by omega⟩ (mid - 1)
        (by change mid - 1 ≤ lo + mid - 1; omega) bp).ret
      let pRes := (buildBlockPrefixes blocks hadjB ⟨lo + mid, by omega⟩ (len - mid - 1)
        (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp).ret
      let bpL := (alonSchieberBlocks blocks hadjB lo mid (by omega) pRes.bp).ret
      let bpR := (alonSchieberBlocks blocks hadjB (lo + mid) (len - mid) (by omega) bpL).ret
      have hextL : pRes.bp.prog.Extends bpR.prog :=
        IntervalProg.extends_trans
          (alonSchieberBlocks_extends blocks hadjB mid lo (by omega) pRes.bp)
          (alonSchieberBlocks_extends blocks hadjB (len - mid) (lo + mid) (by omega) bpL)
      by_cases hleft : b.val < lo + mid
      · have hL := ih mid (by omega) lo (by omega) pRes.bp a b ha hab hleft hle
        exact hL.mono (alonSchieberBlocks_extends blocks hadjB (len - mid) (lo + mid)
          (by omega) bpL)
      · by_cases hright : lo + mid ≤ a.val
        · exact ih (len - mid) (by omega) (lo + mid) (by omega) bpL a b hright hab (by omega) hle
        · have h1 : a ≤ ⟨lo + mid - 1, by omega⟩ := by change a.val ≤ lo + mid - 1; omega
          have h2 : ⟨lo + mid, by omega⟩ ≤ b := by change lo + mid ≤ b.val; omega
          have hle1 : (blocks a).left ≤ (blocks ⟨lo + mid - 1, by omega⟩).right :=
            blocks_mono_left_le_right blocks hadjB (lo + mid - 1 - a.val) a
              ⟨lo + mid - 1, by omega⟩ (by dsimp only; omega)
          have hle2 : (blocks ⟨lo + mid, by omega⟩).left ≤ (blocks b).right :=
            blocks_mono_left_le_right blocks hadjB (b.val - (lo + mid))
              ⟨lo + mid, by omega⟩ b (by dsimp only; omega)
          have hsuf := buildBlockSuffixes_hasRange blocks hadjB ⟨lo + mid - 1, by omega⟩
            (mid - 1) (by change mid - 1 ≤ lo + mid - 1; omega) bp a
            (by change (lo + mid - 1) - (mid - 1) ≤ a.val; omega) h1 hle1
          have hpre := buildBlockPrefixes_hasRange blocks hadjB ⟨lo + mid, by omega⟩
            (len - mid - 1) (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp b h2
            (by change b.val ≤ (lo + mid) + (len - mid - 1); omega) hle2
          have hsuf' := hsuf.mono (buildBlockPrefixes_extends blocks hadjB ⟨lo + mid, by omega⟩
            (len - mid - 1) (by change (lo + mid) + (len - mid - 1) < m; omega) sRes.bp)
          obtain ⟨w₁, hw₁⟩ := hsuf'.mono hextL
          obtain ⟨w₂, hw₂⟩ := hpre.mono hextL
          refine Or.inr ⟨w₁, w₂, ?_, ?_, ?_⟩
          · rw [hw₁]
          · rw [hw₂]
          · rw [hw₁, hw₂]
            have hadjm := hadjB (lo + mid - 1) (by omega)
            have heqm : (lo + mid - 1) + 1 = lo + mid := by omega
            simpa [heqm] using hadjm

/-- Build all prefixes and suffixes within blocks `0, ..., k - 1`, recording full-block wires. -/
private noncomputable def buildAllBlockPS {n m : ℕ} (blocks : Fin m → Range n) :
    (k : ℕ) → (hk : k ≤ m) → IntervalProg n →
      TimeM ℕ (Σ ip : IntervalProg n,
        { ws : Fin k → Wire n ip.size // ∀ i : Fin k,
          ip.wireRange (ws i) = blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ })
  | 0, _, ip => pure ⟨ip, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | k + 1, hk, ip =>
    let prevM := buildAllBlockPS blocks k (by omega) ip
    let ip₁ := prevM.ret.1
    let ws₁ := prevM.ret.2.1
    let hws₁ := prevM.ret.2.2
    let blk := blocks ⟨k, hk⟩
    let d := blk.right.val - blk.left.val
    have hpre_lt : blk.left.val + d < n := by
      have h1 := blk.le; have h2 := blk.right.isLt; change blk.left.val ≤ blk.right.val at h1; omega
    have hsuf_le : d ≤ blk.right.val := by
      have h1 := blk.le; change blk.left.val ≤ blk.right.val at h1; omega
    let pM := IntervalProg.buildPrefixes blk.left d hpre_lt ip₁
    let sM := IntervalProg.buildSuffixes blk.right d hsuf_le pM.ret.prog
    let extPS : ip₁.Extends sM.ret.prog :=
      IntervalProg.extends_trans
        (IntervalProg.buildPrefixes_extends blk.left d hpre_lt ip₁)
        (IntervalProg.buildSuffixes_extends blk.right d hsuf_le pM.ret.prog)
    let f := Classical.choose extPS
    have hf : ∀ w, sM.ret.prog.wireRange (f w) = ip₁.wireRange w := Classical.choose_spec extPS
    let ws' : Fin (k + 1) → Wire n sM.ret.prog.size := fun i ↦
      if h : i.val < k then f (ws₁ ⟨i.val, h⟩) else sM.ret.wire
    { ret := ⟨sM.ret.prog, ⟨ws', fun i ↦ by
        dsimp only [ws']
        split_ifs with hi
        · exact (hf _).trans (hws₁ ⟨i.val, hi⟩)
        · have heq : i.val = k := by have := i.isLt; omega
          rw [sM.ret.range_eq]
          have hblk : blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = blk := by
            congr 1; exact Fin.ext heq
          rw [hblk]
          ext
          · change blk.right.val - (blk.right.val - blk.left.val) = blk.left.val
            have h1 := blk.le; change blk.left.val ≤ blk.right.val at h1; omega
          · rfl⟩⟩
      time := prevM.time + pM.time + sM.time }

private theorem buildAllBlockPS_size {n m : ℕ} (blocks : Fin m → Range n) :
    ∀ (k : ℕ) (hk : k ≤ m) (ip : IntervalProg n),
      (buildAllBlockPS blocks k hk ip).ret.1.size =
        ip.size + ∑ i : Fin k,
          2 * ((blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).right.val -
               (blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).left.val)
  | 0, _, ip => by simp [buildAllBlockPS]
  | k + 1, hk, ip => by
    simp only [buildAllBlockPS, IntervalProg.buildSuffixes_size, IntervalProg.buildPrefixes_size]
    rw [buildAllBlockPS_size blocks k (by omega) ip, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private theorem buildAllBlockPS_time {n m : ℕ} (blocks : Fin m → Range n) :
    ∀ (k : ℕ) (hk : k ≤ m) (ip : IntervalProg n),
      (buildAllBlockPS blocks k hk ip).time =
        ∑ i : Fin k,
          2 * ((blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).right.val -
               (blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).left.val)
  | 0, _, ip => by simp [buildAllBlockPS]
  | k + 1, hk, ip => by
    simp only [buildAllBlockPS, IntervalProg.buildSuffixes_time, IntervalProg.buildPrefixes_time]
    rw [buildAllBlockPS_time blocks k (by omega) ip, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private theorem buildAllBlockPS_extends {n m : ℕ} (blocks : Fin m → Range n) :
    ∀ (k : ℕ) (hk : k ≤ m) (ip : IntervalProg n),
      ip.Extends (buildAllBlockPS blocks k hk ip).ret.1
  | 0, _, ip => IntervalProg.extends_refl _
  | k + 1, hk, ip => by
    simp only [buildAllBlockPS]
    exact IntervalProg.extends_trans
      (buildAllBlockPS_extends blocks k (by omega) ip)
      (IntervalProg.extends_trans
        (IntervalProg.buildPrefixes_extends _ _ _ _)
        (IntervalProg.buildSuffixes_extends _ _ _ _))

private theorem buildAllBlockPS_hasPrefix {n m : ℕ} (blocks : Fin m → Range n) :
    ∀ (k : ℕ) (hk : k ≤ m) (ip : IntervalProg n) (i : Fin k) (r : Fin n)
      (hl : (blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).left ≤ r)
      (_hr : r ≤ (blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).right),
      (buildAllBlockPS blocks k hk ip).ret.1.HasRange
        ⟨(blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).left, r, hl⟩
  | 0, _, _, i, _, _, _ => i.elim0
  | k + 1, hk, ip, i, r, hl, hr => by
    simp only [buildAllBlockPS]
    by_cases hilt : i.val < k
    · have hprev := buildAllBlockPS_hasPrefix blocks k (by omega) ip ⟨i.val, hilt⟩ r hl hr
      exact hprev.mono (IntervalProg.extends_trans
        (IntervalProg.buildPrefixes_extends _ _ _ _)
        (IntervalProg.buildSuffixes_extends _ _ _ _))
    · have heq : i.val = k := by have := i.isLt; omega
      have hblk : blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = blocks ⟨k, hk⟩ := by
        congr 1; exact Fin.ext heq
      have h1 : (blocks ⟨k, hk⟩).left ≤ r := hblk ▸ hl
      have h2 : r.val ≤ (blocks ⟨k, hk⟩).left.val +
          ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) := by
        have hr' : r ≤ (blocks ⟨k, hk⟩).right := hblk ▸ hr
        have hle := (blocks ⟨k, hk⟩).le
        change r.val ≤ (blocks ⟨k, hk⟩).right.val at hr'
        change (blocks ⟨k, hk⟩).left.val ≤ (blocks ⟨k, hk⟩).right.val at hle
        omega
      have hpre_lt : (blocks ⟨k, hk⟩).left.val +
          ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) < n := by
        have hle := (blocks ⟨k, hk⟩).le
        have hlt := (blocks ⟨k, hk⟩).right.isLt
        change (blocks ⟨k, hk⟩).left.val ≤ (blocks ⟨k, hk⟩).right.val at hle
        omega
      have hp := IntervalProg.buildPrefixes_hasRange (blocks ⟨k, hk⟩).left
        ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) hpre_lt
        (buildAllBlockPS blocks k (by omega) ip).ret.1 r h1 h2
      have hsuf_le : (blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val ≤
          (blocks ⟨k, hk⟩).right.val := Nat.sub_le _ _
      have hp' := hp.mono (IntervalProg.buildSuffixes_extends (blocks ⟨k, hk⟩).right
        ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) hsuf_le _)
      convert hp' using 2
      exact congrArg Range.left hblk

private theorem buildAllBlockPS_hasSuffix {n m : ℕ} (blocks : Fin m → Range n) :
    ∀ (k : ℕ) (hk : k ≤ m) (ip : IntervalProg n) (i : Fin k) (l : Fin n)
      (_hl : (blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).left ≤ l)
      (hr : l ≤ (blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).right),
      (buildAllBlockPS blocks k hk ip).ret.1.HasRange
        ⟨l, (blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).right, hr⟩
  | 0, _, _, i, _, _, _ => i.elim0
  | k + 1, hk, ip, i, l, hl, hr => by
    simp only [buildAllBlockPS]
    by_cases hilt : i.val < k
    · have hprev := buildAllBlockPS_hasSuffix blocks k (by omega) ip ⟨i.val, hilt⟩ l hl hr
      exact hprev.mono (IntervalProg.extends_trans
        (IntervalProg.buildPrefixes_extends _ _ _ _)
        (IntervalProg.buildSuffixes_extends _ _ _ _))
    · have heq : i.val = k := by have := i.isLt; omega
      have hblk : blocks ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = blocks ⟨k, hk⟩ := by
        congr 1; exact Fin.ext heq
      have h2 : l ≤ (blocks ⟨k, hk⟩).right := hblk ▸ hr
      have h1 : (blocks ⟨k, hk⟩).right.val -
          ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) ≤ l.val := by
        have hl' : (blocks ⟨k, hk⟩).left ≤ l := hblk ▸ hl
        have hle := (blocks ⟨k, hk⟩).le
        change (blocks ⟨k, hk⟩).left.val ≤ l.val at hl'
        change (blocks ⟨k, hk⟩).left.val ≤ (blocks ⟨k, hk⟩).right.val at hle
        omega
      have hsuf_le : (blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val ≤
          (blocks ⟨k, hk⟩).right.val := Nat.sub_le _ _
      have hpre_lt : (blocks ⟨k, hk⟩).left.val +
          ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) < n := by
        have hle := (blocks ⟨k, hk⟩).le
        have hlt := (blocks ⟨k, hk⟩).right.isLt
        change (blocks ⟨k, hk⟩).left.val ≤ (blocks ⟨k, hk⟩).right.val at hle
        omega
      have hs := IntervalProg.buildSuffixes_hasRange (blocks ⟨k, hk⟩).right
        ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) hsuf_le
        (IntervalProg.buildPrefixes (blocks ⟨k, hk⟩).left
          ((blocks ⟨k, hk⟩).right.val - (blocks ⟨k, hk⟩).left.val) hpre_lt
          (buildAllBlockPS blocks k (by omega) ip).ret.1).ret.prog l h1 h2
      convert hs using 2
      exact congrArg Range.right hblk

private theorem numBlocks_mul_clog_le (n : ℕ) :
    let b := max 1 (Nat.log 2 n)
    let m := (n + b - 1) / b
    m * Nat.clog 2 m ≤ 4 * n := by
  by_cases hn4 : n < 4
  · interval_cases n <;> decide
  · intro b m
    have hb1 : 1 ≤ b := le_max_left _ _
    have hn_ge : 4 ≤ n := by omega
    have hlog2 : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
    have hbeq : b = Nat.log 2 n := max_eq_right (by omega)
    have hm_le_n : m ≤ n := by
      dsimp only [m]
      have : n + b - 1 ≤ n * b := by
        have hnb : n + b ≤ n * b + 1 := by nlinarith
        omega
      exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact this)
    have hclog_le : Nat.clog 2 m ≤ 2 * b := by
      have h1 : Nat.clog 2 m ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hm_le_n
      have h2 : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
        exact (Nat.clog_le_iff_le_pow (by omega)).2 (le_of_lt hlt)
      omega
    have hm_bound : m * b ≤ n + b := by
      dsimp only [m]
      have h1 : (n + b - 1) / b * b ≤ n + b - 1 := Nat.div_mul_le_self _ _
      omega
    have hbn : b ≤ n := by
      rw [hbeq]
      exact Nat.log_le_self 2 n
    calc
      m * Nat.clog 2 m ≤ m * (2 * b) := Nat.mul_le_mul_left m hclog_le
      _ = 2 * (m * b) := by ring
      _ ≤ 2 * (n + b) := Nat.mul_le_mul_left 2 hm_bound
      _ ≤ 4 * n := by omega

/-- **Sharp three-gate Lemma 3.7 builder (`TimeM ℕ`)**: partitions `[0, n)` into blocks of length
`b = max 1 (Nat.log 2 n)`, builds all intra-block prefixes and suffixes, and builds an
Alon–Schieber binary regular circuit over the blocks, in `≤ 6 * n` binary gates and `≤ 6 * n`
ticks. -/
noncomputable def longRangeBuild (n : ℕ) : TimeM ℕ (IntervalProg n) :=
  if hn : n = 0 then
    pure (.empty n)
  else
    let b := max 1 (Nat.log 2 n)
    have hb : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let m := (n + b - 1) / b
    have hkm : ∀ k : Fin m, k.val * b < n := fun k ↦ by
      have hlt : k.val < (n + b - 1) / b := k.isLt
      have h1 : k.val + 1 ≤ (n + b - 1) / b := hlt
      have h2 : (k.val + 1) * b ≤ n + b - 1 :=
        (Nat.mul_le_mul_right b h1).trans (Nat.div_mul_le_self _ _)
      have : (k.val + 1) * b = k.val * b + b := by ring
      omega
    let blocks : Fin m → Range n := fun k ↦ blockRange hb k.val (hkm k)
    have hadjB : ∀ k (hk : k + 1 < m),
        (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val := by
      intro k hk
      have hk1 : (k + 1) * b < n := hkm ⟨k + 1, hk⟩
      dsimp only [blocks, blockRange]
      have hmin : min n ((k + 1) * b) = (k + 1) * b := min_eq_right (le_of_lt hk1)
      rw [hmin]
      have : 1 ≤ (k + 1) * b := by nlinarith
      omega
    do
      let ⟨ip₁, ⟨ws, hws⟩⟩ ← buildAllBlockPS blocks m (le_refl m) (.empty n)
      let bp₁ : BlockProg n m blocks := ⟨ip₁, ws, hws⟩
      let bp₂ ← alonSchieberBlocks blocks hadjB 0 m (by omega) bp₁
      pure bp₂.prog

private theorem sum_block_spans_le {n b m : ℕ} (hb : 0 < b) (hkm : ∀ k : Fin m, k.val * b < n)
    (_hm_cov : ∀ k : Fin m, k.val + 1 = m → n ≤ (k.val + 1) * b) :
    (∑ i : Fin m,
      2 * ((blockRange hb i.val (hkm i)).right.val - (blockRange hb i.val (hkm i)).left.val)) ≤
      2 * n := by
  have h1 :
      (∑ i : Fin m,
        ((blockRange hb i.val (hkm i)).right.val -
          (blockRange hb i.val (hkm i)).left.val)) ≤ n := by
    have htele : ∀ (k : ℕ) (hk : k ≤ m),
        (∑ i : Fin k,
          ((blockRange hb i.val (hkm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).right.val -
           (blockRange hb i.val (hkm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).left.val)) ≤
          min n (k * b) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        have hprev := ih (by omega)
        dsimp only [Fin.val_castSucc, Fin.val_last]
        have hklt : k * b < n := hkm ⟨k, hk⟩
        have hmink : min n (k * b) = k * b := min_eq_right (le_of_lt hklt)
        rw [hmink] at hprev
        have hlast_r : (blockRange hb k (hkm ⟨k, hk⟩)).right.val = min n ((k + 1) * b) - 1 := rfl
        have hlast_l : (blockRange hb k (hkm ⟨k, hk⟩)).left.val = k * b := rfl
        have hmul : (k + 1) * b = k * b + b := by ring
        rw [hlast_r, hlast_l]
        omega
    exact (htele m (le_refl m)).trans (min_le_left _ _)
  calc
    (∑ i : Fin m,
      2 * ((blockRange hb i.val (hkm i)).right.val - (blockRange hb i.val (hkm i)).left.val))
        = 2 * ∑ i : Fin m,
            ((blockRange hb i.val (hkm i)).right.val - (blockRange hb i.val (hkm i)).left.val) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 h1

private theorem longRange_k_mul_lt {n : ℕ}
    (k : Fin ((n + max 1 (Nat.log 2 n) - 1) / max 1 (Nat.log 2 n))) :
    k.val * max 1 (Nat.log 2 n) < n := by
  have hb : 0 < max 1 (Nat.log 2 n) := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have h2 : (k.val + 1) * max 1 (Nat.log 2 n) ≤ n + max 1 (Nat.log 2 n) - 1 :=
    (Nat.mul_le_mul_right _ k.isLt).trans (Nat.div_mul_le_self _ _)
  have : (k.val + 1) * max 1 (Nat.log 2 n) = k.val * max 1 (Nat.log 2 n) + max 1 (Nat.log 2 n) := by
    ring
  omega

private theorem longRange_blocks_adj {n : ℕ}
    (hb : 0 < max 1 (Nat.log 2 n))
    (k : ℕ) (hk : k + 1 < (n + max 1 (Nat.log 2 n) - 1) / max 1 (Nat.log 2 n)) :
    (blockRange hb k (longRange_k_mul_lt ⟨k, by omega⟩)).right.val + 1 =
      (blockRange hb (k + 1) (longRange_k_mul_lt ⟨k + 1, hk⟩)).left.val := by
  have hk1 : (k + 1) * max 1 (Nat.log 2 n) < n := longRange_k_mul_lt ⟨k + 1, hk⟩
  dsimp only [blockRange]
  have hmin : min n ((k + 1) * max 1 (Nat.log 2 n)) = (k + 1) * max 1 (Nat.log 2 n) :=
    min_eq_right (le_of_lt hk1)
  rw [hmin]
  have : 1 ≤ (k + 1) * max 1 (Nat.log 2 n) := by nlinarith
  omega

private theorem longRange_spans_le (n : ℕ) (hb : 0 < max 1 (Nat.log 2 n)) :
    (∑ i : Fin ((n + max 1 (Nat.log 2 n) - 1) / max 1 (Nat.log 2 n)),
      2 * ((blockRange hb i.val (longRange_k_mul_lt i)).right.val -
        (blockRange hb i.val (longRange_k_mul_lt i)).left.val)) ≤ 2 * n := by
  set b := max 1 (Nat.log 2 n)
  set m := (n + b - 1) / b
  refine sum_block_spans_le hb longRange_k_mul_lt fun k hk ↦ ?_
  have hdm := Nat.div_add_mod (n + b - 1) b
  have hmod := Nat.mod_lt (n + b - 1) hb
  have hmul : (m + 1) * b = b * ((n + b - 1) / b) + b := by
    change ((n + b - 1) / b + 1) * b = _; ring
  have hlt : n + b - 1 < (m + 1) * b := by omega
  have : (k.val + 1) * b = m * b := by rw [hk]
  have : m * b + b = (m + 1) * b := by ring
  omega

theorem longRangeBuild_size (n : ℕ) : (longRangeBuild n).ret.size ≤ 6 * n := by
  rw [longRangeBuild]
  split_ifs with hn
  · subst hn; simp [IntervalProg.size_empty]
  · dsimp only [TimeM.ret_bind, TimeM.ret_pure]
    have hb : 0 < max 1 (Nat.log 2 n) := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let m := (n + max 1 (Nat.log 2 n) - 1) / max 1 (Nat.log 2 n)
    let blocks : Fin m → Range n := fun k ↦ blockRange hb k.val (longRange_k_mul_lt k)
    let psRes := (buildAllBlockPS blocks m (le_refl m) (.empty n)).ret
    let bp₁ : BlockProg n m blocks := ⟨psRes.1, psRes.2.1, psRes.2.2⟩
    have h1 := alonSchieberBlocks_size blocks (longRange_blocks_adj hb) m 0 (by omega) bp₁
    have h2 : bp₁.prog.size = (IntervalProg.empty n).size +
        ∑ i : Fin m, 2 * ((blockRange hb i.val (longRange_k_mul_lt i)).right.val -
          (blockRange hb i.val (longRange_k_mul_lt i)).left.val) :=
      buildAllBlockPS_size blocks m (le_refl m) (.empty n)
    have h3 : (∑ i : Fin m, 2 * ((blockRange hb i.val (longRange_k_mul_lt i)).right.val -
        (blockRange hb i.val (longRange_k_mul_lt i)).left.val)) ≤ 2 * n :=
      longRange_spans_le n hb
    have h4 : m * Nat.clog 2 m ≤ 4 * n := numBlocks_mul_clog_le n
    have h0 := IntervalProg.size_empty n
    change (alonSchieberBlocks blocks (longRange_blocks_adj hb) 0 m (by omega) bp₁).ret.prog.size ≤
      6 * n
    omega

theorem longRangeBuild_time (n : ℕ) : (longRangeBuild n).time ≤ 6 * n := by
  rw [longRangeBuild]
  split_ifs with hn
  · subst hn; simp
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    have hb : 0 < max 1 (Nat.log 2 n) := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let m := (n + max 1 (Nat.log 2 n) - 1) / max 1 (Nat.log 2 n)
    let blocks : Fin m → Range n := fun k ↦ blockRange hb k.val (longRange_k_mul_lt k)
    let psRes := (buildAllBlockPS blocks m (le_refl m) (.empty n)).ret
    let bp₁ : BlockProg n m blocks := ⟨psRes.1, psRes.2.1, psRes.2.2⟩
    have h1 := alonSchieberBlocks_time blocks (longRange_blocks_adj hb) m 0 (by omega) bp₁
    have h2 : (buildAllBlockPS blocks m (le_refl m) (.empty n)).time =
        ∑ i : Fin m, 2 * ((blockRange hb i.val (longRange_k_mul_lt i)).right.val -
          (blockRange hb i.val (longRange_k_mul_lt i)).left.val) :=
      buildAllBlockPS_time blocks m (le_refl m) (.empty n)
    have h3 : (∑ i : Fin m, 2 * ((blockRange hb i.val (longRange_k_mul_lt i)).right.val -
        (blockRange hb i.val (longRange_k_mul_lt i)).left.val)) ≤ 2 * n :=
      longRange_spans_le n hb
    have h4 : m * Nat.clog 2 m ≤ 4 * n := numBlocks_mul_clog_le n
    change (buildAllBlockPS blocks m (le_refl m) (.empty n)).time +
      (alonSchieberBlocks blocks (longRange_blocks_adj hb) 0 m (by omega) bp₁).time ≤ 6 * n
    omega

theorem longRangeBuild_answerable (n : ℕ) (q : Range n)
    (hlen : max 1 (Nat.log 2 n) ≤ q.length) :
    (longRangeBuild n).ret.AnswerableInThreeGates q := by
  by_cases hn : n = 0
  · subst hn; exact q.left.elim0
  · rw [longRangeBuild]
    simp only [hn, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure]
    let b := max 1 (Nat.log 2 n)
    have hb : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let m := (n + b - 1) / b
    have hkm : ∀ k : Fin m, k.val * b < n := longRange_k_mul_lt
    let blocks : Fin m → Range n := fun k ↦ blockRange hb k.val (hkm k)
    have hadjB : ∀ k (hk : k + 1 < m),
        (blocks ⟨k, by omega⟩).right.val + 1 = (blocks ⟨k + 1, hk⟩).left.val :=
      longRange_blocks_adj hb
    let psRes := (buildAllBlockPS blocks m (le_refl m) (.empty n)).ret
    let bp₁ : BlockProg n m blocks := ⟨psRes.1, psRes.2.1, psRes.2.2⟩
    let bp₂ := (alonSchieberBlocks blocks hadjB 0 m (by omega) bp₁).ret
    let ip := bp₂.prog
    change ip.AnswerableInThreeGates q
    have hext : psRes.1.Extends ip := alonSchieberBlocks_extends blocks hadjB m 0 (by omega) bp₁
    have hdiv_lt : ∀ x : Fin n, x.val / b < m := fun x ↦ by
      have h1 : x.val < n := x.isLt
      have h2 : x.val / b * b ≤ x.val := Nat.div_mul_le_self _ _
      have h3 : (x.val / b + 1) * b ≤ n + b - 1 := by
        have : (x.val / b + 1) * b = x.val / b * b + b := by ring
        omega
      have h4 : x.val / b + 1 ≤ (n + b - 1) / b :=
        (Nat.le_div_iff_mul_le hb).mpr h3
      exact h4
    let kL : Fin m := ⟨q.left.val / b, hdiv_lt q.left⟩
    let kR : Fin m := ⟨q.right.val / b, hdiv_lt q.right⟩
    have hkLR : kL ≤ kR := Nat.div_le_div_right q.le
    have hqL_in : (blocks kL).left ≤ q.left ∧ q.left ≤ (blocks kL).right := by
      constructor
      · exact Nat.div_mul_le_self q.left.val b
      · change q.left.val ≤ min n ((q.left.val / b + 1) * b) - 1
        have hlt1 : q.left.val < n := q.left.isLt
        have hlt2 : q.left.val < (q.left.val / b + 1) * b := by
          have := Nat.div_add_mod q.left.val b
          have := Nat.mod_lt q.left.val hb
          have : (q.left.val / b + 1) * b = b * (q.left.val / b) + b := by ring
          omega
        omega
    have hqR_in : (blocks kR).left ≤ q.right ∧ q.right ≤ (blocks kR).right := by
      constructor
      · exact Nat.div_mul_le_self q.right.val b
      · change q.right.val ≤ min n ((q.right.val / b + 1) * b) - 1
        have hlt1 : q.right.val < n := q.right.isLt
        have hlt2 : q.right.val < (q.right.val / b + 1) * b := by
          have := Nat.div_add_mod q.right.val b
          have := Nat.mod_lt q.right.val hb
          have : (q.right.val / b + 1) * b = b * (q.right.val / b) + b := by ring
          omega
        omega
    have hcomb2 : ∀ (q₁ q₂ : Range n) (w₁ w₂ : Wire n ip.size),
        ip.wireRange w₁ = q₁ → ip.wireRange w₂ = q₂ →
        q₁.left = q.left → q₂.right = q.right → q₁.right.val + 1 = q₂.left.val →
        ip.AnswerableInThreeGates q := by
      intro q₁ q₂ w₁ w₂ hw₁ hw₂ hl hr hadj
      refine ⟨[w₁, w₂], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw₁, hw₂]
        have h1 := q₁.le; have h2 := q₂.le
        change (if q₁.left.val ≤ j.val ∧ j.val ≤ q₁.right.val then 1 else 0) +
          (if q₂.left.val ≤ j.val ∧ j.val ≤ q₂.right.val then 1 else 0) =
          if q.left.val ≤ j.val ∧ j.val ≤ q.right.val then 1 else 0
        rw [hl, hr]; split_ifs <;> omega
      · change listProd [(ip.wireRange w₁).word, (ip.wireRange w₂).word] _ = q.word
        rw [listProd_cons_cons, listProd_singleton, hw₁, hw₂]
        exact Range.word_append_adjacent q₁ q₂ q hl.symm hr.symm hadj
    by_cases hsame : kL = kR
    · -- Single block: since length ≥ b and block length ≤ b, q equals the whole block!
      have hqeq : q = blocks kL := by
        have hqlen : b ≤ q.right.val - q.left.val + 1 := by rw [← Range.length_eq]; exact hlen
        have hqle : q.left.val ≤ q.right.val := q.le
        have hbl : (blocks kL).left.val = kL.val * b := rfl
        have hbr : (blocks kL).right.val ≤ kL.val * b + b - 1 := by
          change min n ((kL.val + 1) * b) - 1 ≤ kL.val * b + b - 1
          have : (kL.val + 1) * b = kL.val * b + b := by ring
          omega
        have h1 : (blocks kL).left.val ≤ q.left.val := hqL_in.1
        have h2 : q.right.val ≤ (blocks kL).right.val := hsame ▸ hqR_in.2
        ext
        · omega
        · omega
      have hhas : ip.HasRange q := by
        rw [hqeq]
        exact IntervalProg.HasRange.mono hext ⟨bp₁.wire kL, bp₁.wire_range kL⟩
      obtain ⟨w, hw⟩ := hhas
      exact ⟨[w], List.cons_ne_nil _ _, by simp, fun j ↦ by simp [hw], by
        change listProd [(ip.wireRange w).word] _ = q.word
        rw [listProd_singleton, hw]⟩
    · by_cases hadjK : kL.val + 1 = kR.val
      · -- Two adjacent blocks: suffix of kL + prefix of kR (2 wires)
        have hsuf := (buildAllBlockPS_hasSuffix blocks m (le_refl m) (.empty n) kL q.left
          hqL_in.1 hqL_in.2).mono hext
        have hpre := (buildAllBlockPS_hasPrefix blocks m (le_refl m) (.empty n) kR q.right
          hqR_in.1 hqR_in.2).mono hext
        obtain ⟨w₁, hw₁⟩ := hsuf
        obtain ⟨w₂, hw₂⟩ := hpre
        have hadj12 : (blocks kL).right.val + 1 = (blocks kR).left.val := by
          have := hadjB kL.val (by omega)
          have hkr : (⟨kL.val + 1, by omega⟩ : Fin m) = kR := Fin.ext hadjK
          simpa [hkr] using this
        exact hcomb2 ⟨q.left, (blocks kL).right, hqL_in.2⟩ ⟨(blocks kR).left, q.right, hqR_in.1⟩
          w₁ w₂ hw₁ hw₂ rfl rfl hadj12
      · -- At least 3 blocks: suffix of kL + Alon-Schieber(kL+1 .. kR-1) + prefix of kR (≤ 4 wires)
        have hk2 : kL.val + 2 ≤ kR.val := by
          have : kL.val ≠ kR.val := fun h ↦ hsame (Fin.ext h)
          change kL.val ≤ kR.val at hkLR
          omega
        have hsuf := (buildAllBlockPS_hasSuffix blocks m (le_refl m) (.empty n) kL q.left
          hqL_in.1 hqL_in.2).mono hext
        have hpre := (buildAllBlockPS_hasPrefix blocks m (le_refl m) (.empty n) kR q.right
          hqR_in.1 hqR_in.2).mono hext
        obtain ⟨wL, hwL⟩ := hsuf
        obtain ⟨wR, hwR⟩ := hpre
        let aM : Fin m := ⟨kL.val + 1, by have := kR.isLt; omega⟩
        let bM : Fin m := ⟨kR.val - 1, by have := kR.isLt; omega⟩
        have hadjL : (blocks kL).right.val + 1 = (blocks aM).left.val :=
          hadjB kL.val (by have := kR.isLt; omega)
        have hadjR : (blocks bM).right.val + 1 = (blocks kR).left.val := by
          have h1 := hadjB (kR.val - 1) (by have := kR.isLt; omega)
          have h2 : (⟨kR.val - 1 + 1, by have := kR.isLt; omega⟩ : Fin m) = kR :=
            Fin.ext (by dsimp only; omega)
          simpa [bM, h2] using h1
        have hleM : (blocks aM).left ≤ (blocks bM).right := by
          have h1 : (blocks aM).left.val = (kL.val + 1) * b := rfl
          have h2 : (blocks bM).left.val = (kR.val - 1) * b := rfl
          have h3 := (blocks bM).le
          have h4 : (kL.val + 1) * b ≤ (kR.val - 1) * b := Nat.mul_le_mul_right b (by omega)
          change (blocks aM).left.val ≤ (blocks bM).right.val
          change (blocks bM).left.val ≤ (blocks bM).right.val at h3
          omega
        let qL : Range n := ⟨q.left, (blocks kL).right, hqL_in.2⟩
        let qM : Range n := ⟨(blocks aM).left, (blocks bM).right, hleM⟩
        let qR : Range n := ⟨(blocks kR).left, q.right, hqR_in.1⟩
        let qLM : Range n := ⟨q.left, (blocks bM).right, by
          have h1 := qL.le; have h2 := qM.le
          change q.left.val ≤ (blocks bM).right.val
          change q.left.val ≤ (blocks kL).right.val at h1
          change (blocks aM).left.val ≤ (blocks bM).right.val at h2
          omega⟩
        have hM : ip.AnswerableInOneGate qM :=
          alonSchieberBlocks_answerable blocks hadjB m 0 (by omega) bp₁ aM bM
            (Nat.zero_le _) (by change kL.val + 1 ≤ kR.val - 1; omega) (by simp) hleM
        have hwL' : ip.wireRange wL = qL := hwL
        have hwR' : ip.wireRange wR = qR := hwR
        rcases hM with ⟨wM, hwM⟩ | ⟨wM₁, wM₂, hM1, hM2, hMadj⟩
        · refine ⟨[wL, wM, wR], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              hwL', hwM, hwR']
            have h1 := qL.le; have h2 := qM.le; have h3 := qR.le
            change (if q.left.val ≤ j.val ∧ j.val ≤ (blocks kL).right.val then 1 else 0) +
              ((if (blocks aM).left.val ≤ j.val ∧ j.val ≤ (blocks bM).right.val then 1 else 0) +
               (if (blocks kR).left.val ≤ j.val ∧ j.val ≤ q.right.val then 1 else 0)) =
              if q.left.val ≤ j.val ∧ j.val ≤ q.right.val then 1 else 0
            change q.left.val ≤ (blocks kL).right.val at h1
            change (blocks aM).left.val ≤ (blocks bM).right.val at h2
            change (blocks kR).left.val ≤ q.right.val at h3
            split_ifs <;> omega
          · change listProd [(ip.wireRange wL).word, (ip.wireRange wM).word,
              (ip.wireRange wR).word] _ = q.word
            rw [listProd_cons_cons, listProd_cons_cons, listProd_singleton, hwL', hwM, hwR',
              ← mul_assoc, Range.word_append_adjacent qL qM qLM rfl rfl hadjL]
            exact Range.word_append_adjacent qLM qR q rfl rfl hadjR
        · refine ⟨[wL, wM₁, wM₂, wR], List.cons_ne_nil _ _, by simp, fun j ↦ ?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              hwL', hwR']
            have h1 : q.left.val ≤ (blocks kL).right.val := qL.le
            have hM1' : (ip.wireRange wM₁).left = (blocks aM).left := hM1
            have hM2' : (ip.wireRange wM₂).right = (blocks bM).right := hM2
            have h2 : (blocks aM).left.val ≤ (ip.wireRange wM₁).right.val :=
              congrArg Fin.val hM1' ▸ (ip.wireRange wM₁).le
            have h3 : (ip.wireRange wM₂).left.val ≤ (blocks bM).right.val :=
              congrArg Fin.val hM2' ▸ (ip.wireRange wM₂).le
            have h4 : (blocks kR).left.val ≤ q.right.val := qR.le
            change (if q.left.val ≤ j.val ∧ j.val ≤ (blocks kL).right.val then 1 else 0) +
              ((if (ip.wireRange wM₁).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange wM₁).right.val
                  then 1 else 0) +
               ((if (ip.wireRange wM₂).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange wM₂).right.val
                  then 1 else 0) +
                (if (blocks kR).left.val ≤ j.val ∧ j.val ≤ q.right.val then 1 else 0))) =
              if q.left.val ≤ j.val ∧ j.val ≤ q.right.val then 1 else 0
            rw [hM1', hM2']
            split_ifs <;> omega
          · change listProd [(ip.wireRange wL).word, (ip.wireRange wM₁).word,
              (ip.wireRange wM₂).word, (ip.wireRange wR).word] _ = q.word
            rw [listProd_cons_cons, listProd_cons_cons, listProd_cons_cons, listProd_singleton,
              hwL', hwR']
            have hMw : (ip.wireRange wM₁).word * (ip.wireRange wM₂).word = qM.word :=
              Range.word_append_adjacent (ip.wireRange wM₁) (ip.wireRange wM₂) qM
                hM1.symm hM2.symm hMadj
            rw [← mul_assoc (ip.wireRange wM₁).word, hMw, ← mul_assoc,
              Range.word_append_adjacent qL qM qLM rfl rfl hadjL]
            exact Range.word_append_adjacent qLM qR q rfl rfl hadjR

/-- **Sharp three-gate repair of Lemma 3.7**: `longRangeBuild n` runs in `TimeM ℕ` time `≤ 6 * n`
and constructs a binary regular `IntervalProg n` of size `≤ 6 * n` such that every range
`q : Range n` of length `≥ max 1 (Nat.log 2 n)` is answerable in at most **three** additional
binary gates (both as `AnswerableInThreeGates` and as `ComputableInThreeExtraGates`). -/
theorem lemma_3_7_repaired (n : ℕ) :
    (longRangeBuild n).time ≤ 6 * n ∧
    (longRangeBuild n).ret.size ≤ 6 * n ∧
    ∀ q : Range n, max 1 (Nat.log 2 n) ≤ q.length →
      (longRangeBuild n).ret.AnswerableInThreeGates q ∧
      ComputableInThreeExtraGates (longRangeBuild n).ret.program q :=
  ⟨longRangeBuild_time n, longRangeBuild_size n, fun q hq ↦
    let h := longRangeBuild_answerable n q hq
    ⟨h, h.computableInThreeExtraGates⟩⟩

end Papers.toc_v021a009
