module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15192.FinAutomata
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.StronglyConnected.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-!
# Loop Membership in Nondeterministic Logarithmic Space (Lemma 10)

Formalization of the second part of Lemma 10 (`l.SW`, Selivanov–Wagner 2008) of
Ludwig Staiger, *A Polynomial-Time Algorithm for the Automatic Baire Property*
(`arXiv:2501.15192`, Section 4): deciding `Z ∈ LOOP_A` belongs to `Cslib.Complexity.NL`.

## Main definitions

* `Papers.arxiv_2501_15192.LoopInstance`: pair `(A, Z)` of a `FinDA` and state subset `Z`.
* `Papers.arxiv_2501_15192.loopProblem`: the language `{(A, Z) | Z ∈ LOOP_A}`.
* `Papers.arxiv_2501_15192.encLoopInstance`: canonical bit-string encoding of `LoopInstance`.

## Main results

* `Papers.arxiv_2501_15192.loopProblem_mem_NL`: `loopProblem ∈ Cslib.Complexity.NL`,
  established by decomposing `Z ∈ LOOP_A` (via `mem_loopSet_iff_induced`) into three
  predicates decided in `L`, reduced in logspace to `STCON`, and reduced in logspace to
  `StronglyConnected`, then combining them with `Cslib.Complexity.inter_mem_NL`.
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.Automata Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr

/-- An instance `(A, Z)` of the loop membership problem `Z ∈ LOOP_A`. -/
structure LoopInstance where
  /-- Underlying finite deterministic automaton. -/
  da : FinDA
  /-- Candidate subset `Z ⊆ S` represented by its characteristic function. -/
  subset : Fin da.numStates → Bool

/-- The loop membership problem `{(A, Z) | Z ∈ LOOP_A}` (Lemma 10, `l.SW`). -/
def loopProblem : Set LoopInstance :=
  { I | { s : Fin I.da.numStates | I.subset s = true } ∈ loopSet I.da.toDA }

theorem mem_loopProblem {I : LoopInstance} :
    I ∈ loopProblem ↔ { s : Fin I.da.numStates | I.subset s = true } ∈ loopSet I.da.toDA := by
  rfl

private theorem loopInstance_encode_injective :
    Function.Injective (fun I : LoopInstance =>
      encPair encFinDA encBits (I.da, List.ofFn I.subset)) := by
  rintro ⟨A, Z⟩ ⟨A', Z'⟩ h
  have h1 := (encPair encFinDA encBits).injective h
  simp only [Prod.mk.injEq] at h1
  rcases h1 with ⟨rfl, hZ⟩
  have hZeq : Z = Z' := list_ofFn_injective hZ
  subst hZeq
  rfl

/-- Canonical encoding of `LoopInstance` via `encPair encFinDA encBits`. -/
def encLoopInstance : LoopInstance ↪ List Bool :=
  ⟨fun I => encPair encFinDA encBits (I.da, List.ofFn I.subset), loopInstance_encode_injective⟩

private theorem bool_toNat_le_one' (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

/-- Boolean adjacency predicate of a `FinDA` on raw natural indices. -/
private def adjBool (A : FinDA) (u v : ℕ) : Bool :=
  if hu : u < A.numStates then
    if hv : v < A.numStates then
      (List.finRange A.numSymbols).any fun x => decide (A.delta ⟨u, hu⟩ x = ⟨v, hv⟩)
    else false
  else false

private theorem adjBool_eq_true_iff (A : FinDA) {u v : ℕ}
    (hu : u < A.numStates) (hv : v < A.numStates) :
    adjBool A u v = true ↔ ∃ x : Fin A.numSymbols, A.delta ⟨u, hu⟩ x = ⟨v, hv⟩ := by
  simp [adjBool, hu, hv]

private abbrev loopBase (A : FinDA) : ℕ :=
  2 * A.numStates + 2 * A.numSymbols + 2 * A.start.val + 3

private abbrev loopZOff (A : FinDA) : ℕ :=
  2 * (loopBase A + A.numStates * A.numSymbols * A.numStates) + 1

/-- Exact bit access for `encLoopInstance I`. -/
private theorem loopInstance_bits (I : LoopInstance) :
    let A := I.da
    let n := A.numStates
    let r := A.numSymbols
    let s₀ := A.start.val
    let w := encLoopInstance I
    w.length = loopZOff A + n ∧
    (∀ j < 2 * n, w[2 * j + 1]? = some true) ∧
    w[2 * (2 * n) + 1]? = some false ∧
    (∀ j < 2 * r, w[2 * (2 * n + 1 + j) + 1]? = some true) ∧
    w[2 * (2 * n + 1 + 2 * r) + 1]? = some false ∧
    (∀ j < 2 * s₀, w[2 * (2 * n + 1 + 2 * r + 1 + j) + 1]? = some true) ∧
    w[2 * (2 * n + 1 + 2 * r + 1 + 2 * s₀) + 1]? = some false ∧
    (∀ (s x t : ℕ) (hs : s < n) (hx : x < r) (ht : t < n),
      w[2 * (loopBase A + ((s * r + x) * n + t)) + 1]? =
        some (decide (A.delta ⟨s, hs⟩ ⟨x, hx⟩ = ⟨t, ht⟩))) ∧
    (∀ (s : ℕ) (hs : s < n), w[loopZOff A + s]? = some (I.subset ⟨s, hs⟩)) := by
  intro A n r s₀ w
  let base := loopBase A
  let zOff := loopZOff A
  have hbase_def : base = 2 * n + 2 * r + 2 * s₀ + 3 := rfl
  have hzOff_def : zOff = 2 * (base + n * r * n) + 1 := rfl
  have hL : (encFinDA A).length = base + n * r * n := length_encFinDA A
  have hwdef : w = frame (encFinDA A) ++ List.ofFn I.subset := rfl
  have hlen : w.length = zOff + n := by
    rw [hwdef, List.length_append, length_frame, hL, List.length_ofFn]
  have hflat := encFinDA_eq_flat A
  have h1 := getElem?_rep_true_false_append (2 * n)
    (List.replicate (2 * r) true ++ [false] ++
      (List.replicate (2 * s₀) true ++ [false] ++ A.transBits))
  have h2 := getElem?_rep_true_false_append (2 * r)
    (List.replicate (2 * s₀) true ++ [false] ++ A.transBits)
  have h3 := getElem?_rep_true_false_append (2 * s₀) A.transBits
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hwdef, getElem?_frame_append_odd (by rw [hL]; omega), hflat]
    exact h1.1 j hj
  · rw [hwdef, getElem?_frame_append_odd (by rw [hL]; omega), hflat]
    exact h1.2.1
  · intro j hj
    rw [hwdef, getElem?_frame_append_odd (by rw [hL]; omega), hflat, h1.2.2]
    exact h2.1 j hj
  · rw [hwdef, getElem?_frame_append_odd (by rw [hL]; omega), hflat, h1.2.2]
    exact h2.2.1
  · intro j hj
    rw [hwdef, getElem?_frame_append_odd (by rw [hL]; omega), hflat,
      show 2 * n + 1 + 2 * r + 1 + j = 2 * n + 1 + (2 * r + 1 + j) by omega,
      h1.2.2, h2.2.2]
    exact h3.1 j hj
  · rw [hwdef, getElem?_frame_append_odd (by rw [hL]; omega), hflat,
      show 2 * n + 1 + 2 * r + 1 + 2 * s₀ = 2 * n + 1 + (2 * r + 1 + 2 * s₀) by omega,
      h1.2.2, h2.2.2]
    exact h3.2.1
  · intro s x t hs hx ht
    have hlt_tb : (s * r + x) * n + t < n * r * n := by
      have hsr : s * r + x < n * r := by
        rw [Nat.mul_comm s]; exact Nat.mul_add_lt_mul_of_lt_of_lt hs hx
      rw [Nat.mul_comm (s * r + x)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt hsr ht
    rw [hwdef, getElem?_frame_append_odd (by rw [hL]; omega), hflat,
      show base + ((s * r + x) * n + t) =
        2 * n + 1 + (2 * r + 1 + (2 * s₀ + 1 + ((s * r + x) * n + t))) by omega,
      h1.2.2, h2.2.2, h3.2.2]
    exact A.getElem?_transBits hs hx ht
  · intro s hs
    have hlt : s < (List.ofFn I.subset).length := by rw [List.length_ofFn]; exact hs
    rw [hwdef, show zOff + s = 2 * (encFinDA A).length + 1 + s by rw [hL],
      getElem?_frame_append_right, List.getElem?_eq_getElem hlt]
    simp

/-- Shared 11-instruction header reader for `encLoopInstance I` placed at label `0`,
populating registers `[n, r, s₀, base, zOff]` and exiting at label `11`. -/
private def loopHeaderCode : List Instr := [
  read (add (mul (const 2) (reg 0)) (const 1)) 1 2 2,
  assign 0 (add (reg 0) (const 1)) 0,
  read (add (mul (const 2) (add (add (reg 0) (const 1)) (reg 1))) (const 1)) 3 4 4,
  assign 1 (add (reg 1) (const 1)) 2,
  read (add (mul (const 2)
    (add (add (add (add (reg 0) (const 1)) (reg 1)) (const 1)) (reg 2))) (const 1)) 5 6 6,
  assign 2 (add (reg 2) (const 1)) 4,
  assign 3 (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) 7,
  assign 0 (div (reg 0) (const 2)) 8,
  assign 1 (div (reg 1) (const 2)) 9,
  assign 2 (div (reg 2) (const 2)) 10,
  assign 4 (add (mul (const 2) (add (reg 3) (mul (mul (reg 0) (reg 1)) (reg 0)))) (const 1)) 11]

private theorem reachesOut_loopHeader {P : CounterProgram} (hP : P.CodeAt 0 loopHeaderCode)
    (I : LoopInstance) (tail : List ℕ) (htail : ∀ r ∈ tail, r ≤ (encLoopInstance I).length + 1) :
    let B := (encLoopInstance I).length + 1
    P.ReachesOut (encLoopInstance I) (P.Active B)
      (0, [0, 0, 0, 0, 0] ++ tail)
      (11, [I.da.numStates, I.da.numSymbols, I.da.start.val, loopBase I.da, loopZOff I.da] ++ tail)
      [] := by
  intro B
  set n := I.da.numStates
  set r := I.da.numSymbols
  set s₀ := I.da.start.val
  have hbits := loopInstance_bits I
  have hbase_def : loopBase I.da = 2 * n + 2 * r + 2 * s₀ + 3 := rfl
  have hzOff_def : loopZOff I.da = 2 * (loopBase I.da + n * r * n) + 1 := rfl
  have hlen : (encLoopInstance I).length = loopZOff I.da + n := hbits.1
  have h2nB : 2 * n ≤ B := by omega
  have h2rB : 2 * r ≤ B := by omega
  have h2sB : 2 * s₀ ≤ B := by omega
  have hbaseB : loopBase I.da ≤ B := by omega
  simp only [loopHeaderCode, codeAt_cons, codeAt_nil, Nat.zero_add] at hP
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hP
  have hBtail : ∀ a b c d e : ℕ, a ≤ B → b ≤ B → c ≤ B → d ≤ B → e ≤ B →
      ∀ z ∈ [a, b, c, d, e] ++ tail, z ≤ B := by
    intro a b c d e ha hb hc hd he z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | rfl | rfl | rfl | rfl) | hzt <;> [exact ha; exact hb; exact hc;
      exact hd; exact he; exact htail z hzt]
  have hc0 : P.ReachesOut (encLoopInstance I) (P.Active B)
      (0, [0, 0, 0, 0, 0] ++ tail) (2, [2 * n, 0, 0, 0, 0] ++ tail) [] :=
    CounterProgram.reachesOut_count (ρ := fun j => [j, 0, 0, 0, 0] ++ tail) h0 h1
      (fun j _ => by simp [Expr.eval])
      (fun j hj => hBtail j 0 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _))
      (fun j hj => by
        simp only [Expr.eval, List.cons_append, List.getD_cons_zero]
        exact hbits.2.1 j hj)
      (by
        simp only [Expr.eval, List.cons_append, List.getD_cons_zero]
        rw [hbits.2.2.1]; simp)
      0 (Nat.zero_le _)
  have hc1 : P.ReachesOut (encLoopInstance I) (P.Active B)
      (2, [2 * n, 0, 0, 0, 0] ++ tail) (4, [2 * n, 2 * r, 0, 0, 0] ++ tail) [] :=
    CounterProgram.reachesOut_count (ρ := fun j => [2 * n, j, 0, 0, 0] ++ tail) h2 h3
      (fun j _ => by simp [Expr.eval])
      (fun j hj => hBtail (2 * n) j 0 0 0 h2nB (by omega) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _))
      (fun j hj => by
        simp only [Expr.eval, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
        exact hbits.2.2.2.1 j hj)
      (by
        simp only [Expr.eval, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
        rw [hbits.2.2.2.2.1]; simp)
      0 (Nat.zero_le _)
  have hc2 : P.ReachesOut (encLoopInstance I) (P.Active B)
      (4, [2 * n, 2 * r, 0, 0, 0] ++ tail) (6, [2 * n, 2 * r, 2 * s₀, 0, 0] ++ tail) [] :=
    CounterProgram.reachesOut_count (ρ := fun j => [2 * n, 2 * r, j, 0, 0] ++ tail) h4 h5
      (fun j _ => by simp [Expr.eval])
      (fun j hj => hBtail (2 * n) (2 * r) j 0 0 h2nB h2rB (by omega) (Nat.zero_le _)
        (Nat.zero_le _))
      (fun j hj => by
        simp only [Expr.eval, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
        exact hbits.2.2.2.2.2.1 j hj)
      (by
        simp only [Expr.eval, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
        rw [hbits.2.2.2.2.2.2.1]; simp)
      0 (Nat.zero_le _)
  have hsteps : P.ReachesOut (encLoopInstance I) (P.Active B)
      (6, [2 * n, 2 * r, 2 * s₀, 0, 0] ++ tail)
      (11, [n, r, s₀, loopBase I.da, loopZOff I.da] ++ tail) [] := by
    refine ReachesOut.assign h6 (hBtail _ _ _ _ _ h2nB h2rB h2sB (Nat.zero_le _) (Nat.zero_le _)) ?_
    simp only [Expr.eval, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
      List.set_cons_succ]
    refine ReachesOut.assign h7 (hBtail _ _ _ _ _ h2nB h2rB h2sB hbaseB (Nat.zero_le _)) ?_
    simp only [Expr.eval, List.getD_cons_zero, List.set_cons_zero,
      Nat.mul_div_right _ (by decide : 0 < 2)]
    refine ReachesOut.assign h8 (hBtail _ _ _ _ _ (by omega) h2rB h2sB hbaseB (Nat.zero_le _)) ?_
    simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
      List.set_cons_succ, List.set_cons_zero, Nat.mul_div_right _ (by decide : 0 < 2)]
    refine ReachesOut.assign h9
      (hBtail _ _ _ _ _ (by omega) (by omega) h2sB hbaseB (Nat.zero_le _)) ?_
    simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
      List.set_cons_succ, List.set_cons_zero, Nat.mul_div_right _ (by decide : 0 < 2)]
    refine ReachesOut.assign h10
      (hBtail _ _ _ _ _ (by omega) (by omega) (by omega) hbaseB (Nat.zero_le _)) ?_
    simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
      List.set_cons_succ, List.set_cons_zero]
    exact ReachesOut.refl _
  simpa only [List.append_nil] using ((hc0.trans hc1).trans hc2).trans hsteps

private theorem loopHeader_bounds (I : LoopInstance) :
    let B := ((encLoopInstance I).length + 1) ^ 1
    B = (encLoopInstance I).length + 1 ∧
      (encLoopInstance I).length = loopZOff I.da + I.da.numStates ∧
      I.da.numStates + 1 ≤ B ∧ I.da.numSymbols ≤ B ∧ I.da.start.val ≤ B ∧
      ∀ tail : List ℕ, (∀ z ∈ tail, z ≤ B) →
        ∀ z ∈ [I.da.numStates, I.da.numSymbols, I.da.start.val, loopBase I.da, loopZOff I.da] ++
          tail, z ≤ B := by
  intro B
  have hbits := loopInstance_bits I
  have hbase_def : loopBase I.da =
      2 * I.da.numStates + 2 * I.da.numSymbols + 2 * I.da.start.val + 3 := rfl
  have hzOff_def : loopZOff I.da =
      2 * (loopBase I.da + I.da.numStates * I.da.numSymbols * I.da.numStates) + 1 := rfl
  have hlen : (encLoopInstance I).length = loopZOff I.da + I.da.numStates := hbits.1
  have hBeq : B = (encLoopInstance I).length + 1 := pow_one _
  refine ⟨hBeq, hlen, by omega, by omega, by omega, fun tail htail z hz => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (rfl | rfl | rfl | rfl | rfl) | hzt
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact htail z hzt

private theorem reachesOut_loopHeader_pow1 {P : CounterProgram} (hP : P.CodeAt 0 loopHeaderCode)
    (I : LoopInstance) (tail : List ℕ) (htail : ∀ r ∈ tail, r ≤ (encLoopInstance I).length + 1) :
    P.ReachesOut (encLoopInstance I) (P.Active (((encLoopInstance I).length + 1) ^ 1))
      (0, [0, 0, 0, 0, 0] ++ tail)
      (11, [I.da.numStates, I.da.numSymbols, I.da.start.val, loopBase I.da, loopZOff I.da] ++ tail)
      [] := by
  have h := reachesOut_loopHeader hP I tail htail
  rwa [← pow_one ((encLoopInstance I).length + 1)] at h

/-- Shared 6-instruction block at label `b` computing `adjBool A (reg 5) (reg 6)` into `reg 8`
using loop variable `reg 7`, exiting to label `b + 6`. -/
private def checkAdjCode (b : ℕ) : List Instr :=
  [assign 8 (const 0) (b + 1)] ++
  forCode (b + 1) 7 (reg 1) (b + 4) (b + 6) ++
  [read (add (mul (const 2) (add (reg 3)
      (add (mul (add (mul (reg 5) (reg 1)) (reg 7)) (reg 0)) (reg 6)))) (const 1))
      (b + 5) (b + 3) (b + 3),
   assign 8 (const 1) (b + 3)]

private theorem reachesOut_checkAdj {P : CounterProgram} {b : ℕ}
    (hP : P.CodeAt b (checkAdjCode b)) (I : LoopInstance) {u v x₀ f₀ : ℕ}
    (hu : u < I.da.numStates) (hv : v < I.da.numStates)
    (hx₀ : x₀ ≤ (encLoopInstance I).length + 1) (hf₀ : f₀ ≤ (encLoopInstance I).length + 1)
    (extra : List ℕ) (hextra : ∀ z ∈ extra, z ≤ (encLoopInstance I).length + 1) :
    let B := (encLoopInstance I).length + 1
    P.ReachesOut (encLoopInstance I) (P.Active B)
      (b, [I.da.numStates, I.da.numSymbols, I.da.start.val, loopBase I.da, loopZOff I.da,
        u, v, x₀, f₀] ++ extra)
      (b + 6, [I.da.numStates, I.da.numSymbols, I.da.start.val, loopBase I.da, loopZOff I.da,
        u, v, I.da.numSymbols, (adjBool I.da u v).toNat] ++ extra) [] := by
  intro B
  set A := I.da
  set n := A.numStates
  set r := A.numSymbols
  have hbits := loopInstance_bits I
  have hbase_def : loopBase A = 2 * n + 2 * r + 2 * A.start.val + 3 := rfl
  have hzOff_def : loopZOff A = 2 * (loopBase A + n * r * n) + 1 := rfl
  have hlen : (encLoopInstance I).length = loopZOff A + n := hbits.1
  have hrB : r ≤ B := by omega
  have hBlist : ∀ x f : ℕ, x ≤ B → f ≤ B →
      ∀ z ∈ [n, r, A.start.val, loopBase A, loopZOff A, u, v, x, f] ++ extra, z ≤ B := by
    intro x f hx hf z hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hze
    all_goals first | exact hextra z hze | omega
  simp only [checkAdjCode, forCode, List.cons_append, List.nil_append, codeAt_cons,
    codeAt_nil] at hP
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, -⟩ := hP
  rw [show b + 1 + 1 = b + 2 by omega] at hb2
  rw [show b + 1 + 1 + 1 = b + 3 by omega] at hb3
  rw [show b + 1 + 1 + 1 + 1 = b + 4 by omega] at hb4
  rw [show b + 1 + 1 + 1 + 1 + 1 = b + 5 by omega] at hb5
  have hfor : P.CodeAt (b + 1) (forCode (b + 1) 7 (reg 1) (b + 4) (b + 6)) := by
    simp only [forCode, codeAt_cons, codeAt_nil, show b + 1 + 1 = b + 2 by omega,
      show b + 1 + 1 + 1 = b + 3 by omega]
    exact ⟨hb1, hb2, hb3, trivial⟩
  let foundPrefix (k : ℕ) : Bool :=
    (List.range k).any fun x =>
      if hx : x < r then decide (A.delta ⟨u, hu⟩ ⟨x, hx⟩ = ⟨v, hv⟩) else false
  let Inv (k : ℕ) (regs : List ℕ) : Prop :=
    regs = [n, r, A.start.val, loopBase A, loopZOff A, u, v, k, (foundPrefix k).toNat] ++ extra ∧
      k ≤ r
  have hloop := CounterProgram.reachesOut_forCode (P := P) (w := encLoopInstance I) (B := B)
    hfor Inv (fun _ => []) hrB
    (fun k regs hinv => by
      rcases hinv with ⟨rfl, hk⟩
      have hb1' := bool_toNat_le_one' (foundPrefix k)
      refine ⟨by simp, by simp [Expr.eval], by simp,
        hBlist k (foundPrefix k).toNat (by omega) (by omega)⟩)
    (fun k hk regs hinv => by
      rcases hinv with ⟨rfl, -⟩
      have hb1' := bool_toNat_le_one' (foundPrefix k)
      have hBr := hBlist k (foundPrefix k).toNat (by omega) (by omega)
      have hread : (encLoopInstance I)[2 * (loopBase A + ((u * r + k) * n + v)) + 1]? =
          some (decide (A.delta ⟨u, hu⟩ ⟨k, hk⟩ = ⟨v, hv⟩)) :=
        hbits.2.2.2.2.2.2.2.1 u k v hu hk hv
      have hfp_succ : foundPrefix (k + 1) =
          (foundPrefix k || decide (A.delta ⟨u, hu⟩ ⟨k, hk⟩ = ⟨v, hv⟩)) := by
        simp [foundPrefix, List.range_succ, hk]
      cases hdec : decide (A.delta ⟨u, hu⟩ ⟨k, hk⟩ = ⟨v, hv⟩) with
      | false =>
        refine ⟨[n, r, A.start.val, loopBase A, loopZOff A, u, v, k, (foundPrefix k).toNat] ++
          extra, ?_, by simp, hBr, ?_⟩
        · refine ReachesOut.read hb4 hBr ?_
          simp only [Expr.eval, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, hread,
            hdec, readLabel, show b + 1 + 2 = b + 3 by omega]
          exact ReachesOut.refl _
        · refine ⟨?_, by omega⟩
          simp [hfp_succ, hdec]
      | true =>
        have hBr1 := hBlist k 1 (by omega) (by omega)
        refine ⟨[n, r, A.start.val, loopBase A, loopZOff A, u, v, k, 1] ++ extra, ?_, by simp,
          hBr1, ?_⟩
        · refine ReachesOut.read hb4 hBr ?_
          simp only [Expr.eval, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, hread,
            hdec, readLabel]
          refine ReachesOut.assign hb5 hBr ?_
          simp only [Expr.eval, List.set_cons_zero, List.set_cons_succ,
            show b + 1 + 2 = b + 3 by omega]
          exact ReachesOut.refl _
        · refine ⟨?_, by omega⟩
          simp [hfp_succ, hdec])
    ([n, r, A.start.val, loopBase A, loopZOff A, u, v, x₀, 0] ++ extra)
    (hBlist x₀ 0 hx₀ (Nat.zero_le _))
    ⟨by simp [foundPrefix], Nat.zero_le _⟩
  obtain ⟨regs', hloop_out, rfl, -⟩ := hloop
  have hflat : ((List.range r).flatMap fun _ => ([] : List Bool)) = [] := by simp
  rw [hflat] at hloop_out
  have hfp_eq : foundPrefix r = adjBool A u v := by
    apply Bool.eq_iff_iff.mpr
    rw [adjBool_eq_true_iff A hu hv]
    simp only [foundPrefix, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨x, hx, hdx⟩
      simp only [hx, ↓reduceDIte, decide_eq_true_eq] at hdx
      exact ⟨⟨x, hx⟩, hdx⟩
    · rintro ⟨⟨x, hx⟩, hdx⟩
      have hxr : x < r := hx
      exact ⟨x, hxr, by simp only [hxr, ↓reduceDIte, hdx, decide_true]⟩
  rw [hfp_eq] at hloop_out
  refine ReachesOut.assign hb0 (hBlist x₀ f₀ hx₀ hf₀) ?_
  simpa only [Expr.eval, List.cons_append, List.set_cons_zero, List.set_cons_succ] using hloop_out

/-! #### Subproblem 2a: `∃ s ∈ Z, ∃ t ∈ Z, ∃ x, δ(s, x) = t` is in `L ⊆ NL` -/

private def loopHasEdge : Set LoopInstance :=
  { I | ∃ s t : Fin I.da.numStates, I.subset s = true ∧ I.subset t = true ∧
      ∃ x : Fin I.da.numSymbols, I.da.delta s x = t }

private def hasEdgeBool (I : LoopInstance) : Bool :=
  (List.range I.da.numStates).any fun u =>
    if hu : u < I.da.numStates then
      I.subset ⟨u, hu⟩ && (List.range I.da.numStates).any fun v =>
        if hv : v < I.da.numStates then I.subset ⟨v, hv⟩ && adjBool I.da u v else false
    else false

private def hasEdgeProgram : CounterProgram where
  code := List.flatten [
    loopHeaderCode,
    forCode 11 5 (reg 0) 14 27,
    [read (add (reg 4) (reg 5)) 15 13 13],
    forCode 15 6 (reg 0) 18 13,
    [read (add (reg 4) (reg 6)) 19 17 17],
    checkAdjCode 19,
    [lt (const 0) (reg 8) 26 17,
     assign 9 (const 1) 17,
     lt (const 0) (reg 9) 28 29,
     halt [true],
     halt [false]]]
  registers := 10

private theorem loopHasEdge_mem_NL : loopHasEdge ∈ Cslib.Complexity.NL encLoopInstance := by
  apply Cslib.Complexity.L_subset_NL
  refine ⟨hasEdgeBool, ?_, fun I => ?_⟩
  · refine hasEdgeProgram.computableInLogSpace_of_reachesOut 1 fun I => ?_
    obtain ⟨hBeq, hlen, hn1B, hrB, -, hB5⟩ := loopHeader_bounds I
    have hbits := loopInstance_bits I
    set n := I.da.numStates
    set r := I.da.numSymbols
    set zOff := loopZOff I.da
    set B := ((encLoopInstance I).length + 1) ^ 1
    have hnB : n ≤ B := by omega
    have hBregs : ∀ u v x f e : ℕ, u ≤ B → v ≤ B → x ≤ B → f ≤ B → e ≤ B →
        ∀ z ∈ [n, r, I.da.start.val, loopBase I.da, zOff, u, v, x, f, e], z ≤ B :=
      fun u v x f e hu hv hx hf he =>
        hB5 [u, v, x, f, e] fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hhdrCode : hasEdgeProgram.CodeAt 0 loopHeaderCode := by
      simp only [loopHeaderCode, codeAt_cons, codeAt_nil]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    have hhdr := reachesOut_loopHeader_pow1 hhdrCode I [0, 0, 0, 0, 0]
      (fun z hz => by simp at hz; omega)
    have hcheckCode : hasEdgeProgram.CodeAt 19 (checkAdjCode 19) := by
      simp only [checkAdjCode, forCode, List.cons_append, List.nil_append, codeAt_cons, codeAt_nil]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    have houterCode : hasEdgeProgram.CodeAt 11 (forCode 11 5 (reg 0) 14 27) := by
      simp only [forCode, codeAt_cons, codeAt_nil]
      exact ⟨rfl, rfl, rfl, trivial⟩
    have hinnerCode : hasEdgeProgram.CodeAt 15 (forCode 15 6 (reg 0) 18 13) := by
      simp only [forCode, codeAt_cons, codeAt_nil]
      exact ⟨rfl, rfl, rfl, trivial⟩
    let rowEdge (u : ℕ) (k : ℕ) : Bool :=
      (List.range k).any fun v =>
        if hv : v < n then I.subset ⟨v, hv⟩ && adjBool I.da u v else false
    let prefEdge (k : ℕ) : Bool :=
      (List.range k).any fun u =>
        if hu : u < n then I.subset ⟨u, hu⟩ && rowEdge u n else false
    let OutInv (u : ℕ) (regs : List ℕ) : Prop :=
      ∃ v x f,
        regs = [n, r, I.da.start.val, loopBase I.da, zOff, u, v, x, f, (prefEdge u).toNat] ∧
        u ≤ n ∧ v ≤ B ∧ x ≤ B ∧ f ≤ B
    have houter := CounterProgram.reachesOut_forCode (P := hasEdgeProgram) (w := encLoopInstance I)
      (B := B) houterCode OutInv (fun _ => []) hnB
      (fun u regs hinv => by
        rcases hinv with ⟨v, x, f, rfl, hu, hvB, hxB, hfB⟩
        have hb1 := bool_toNat_le_one' (prefEdge u)
        exact ⟨by simp, by simp [Expr.eval], by simp,
          hBregs u v x f (prefEdge u).toNat (by omega) hvB hxB hfB (by omega)⟩)
      (fun u hu regs hinv => by
        rcases hinv with ⟨v₀, x₀, f₀, rfl, -, hv₀B, hx₀B, hf₀B⟩
        have hb1 := bool_toNat_le_one' (prefEdge u)
        have hBcur := hBregs u v₀ x₀ f₀ (prefEdge u).toNat (by omega) hv₀B hx₀B hf₀B (by omega)
        have hzu : (encLoopInstance I)[zOff + u]? = some (I.subset ⟨u, hu⟩) :=
          hbits.2.2.2.2.2.2.2.2 u hu
        have hpref_succ : prefEdge (u + 1) =
            (prefEdge u || (I.subset ⟨u, hu⟩ && rowEdge u n)) := by
          simp [prefEdge, List.range_succ, hu]
        cases hsubu : I.subset ⟨u, hu⟩ with
        | false =>
          refine ⟨[n, r, I.da.start.val, loopBase I.da, zOff, u, v₀, x₀, f₀, (prefEdge u).toNat],
            ?_, by simp, hBcur, v₀, x₀, f₀, ?_, by omega, hv₀B, hx₀B, hf₀B⟩
          · refine ReachesOut.read (show hasEdgeProgram.instr 14 = _ from rfl) hBcur ?_
            simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hzu, hsubu, readLabel]
            exact ReachesOut.refl _
          · simp [hpref_succ, hsubu]
        | true =>
          let InInv (v : ℕ) (regs' : List ℕ) : Prop :=
            ∃ x f,
              regs' = [n, r, I.da.start.val, loopBase I.da, zOff, u, v, x, f,
                (prefEdge u || rowEdge u v).toNat] ∧
              v ≤ n ∧ x ≤ B ∧ f ≤ B
          have hinner := CounterProgram.reachesOut_forCode (P := hasEdgeProgram)
            (w := encLoopInstance I) (B := B) hinnerCode InInv (fun _ => []) hnB
            (fun v regs' hi => by
              rcases hi with ⟨x, f, rfl, hv, hxB, hfB⟩
              have hb2 := bool_toNat_le_one' (prefEdge u || rowEdge u v)
              exact ⟨by simp, by simp [Expr.eval], by simp,
                hBregs u v x f (prefEdge u || rowEdge u v).toNat (by omega) (by omega) hxB hfB
                  (by omega)⟩)
            (fun v hv regs' hi => by
              rcases hi with ⟨x, f, rfl, -, hxB, hfB⟩
              have hb2 := bool_toNat_le_one' (prefEdge u || rowEdge u v)
              have hBin := hBregs u v x f (prefEdge u || rowEdge u v).toNat (by omega) (by omega)
                hxB hfB (by omega)
              have hzv : (encLoopInstance I)[zOff + v]? = some (I.subset ⟨v, hv⟩) :=
                hbits.2.2.2.2.2.2.2.2 v hv
              have hrow_succ : rowEdge u (v + 1) =
                  (rowEdge u v || (I.subset ⟨v, hv⟩ && adjBool I.da u v)) := by
                simp [rowEdge, List.range_succ, hv]
              cases hsubv : I.subset ⟨v, hv⟩ with
              | false =>
                refine ⟨[n, r, I.da.start.val, loopBase I.da, zOff, u, v, x, f,
                    (prefEdge u || rowEdge u v).toNat],
                  ?_, by simp, hBin, x, f, ?_, by omega, hxB, hfB⟩
                · refine ReachesOut.read (show hasEdgeProgram.instr 18 = _ from rfl) hBin ?_
                  simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hzv, hsubv,
                    readLabel]
                  exact ReachesOut.refl _
                · simp [hrow_succ, hsubv]
              | true =>
                have hadj := reachesOut_checkAdj hcheckCode I hu hv
                  (hBeq ▸ hxB) (hBeq ▸ hfB)
                  [(prefEdge u || rowEdge u v).toNat]
                  (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; omega)
                rw [← hBeq] at hadj
                change hasEdgeProgram.ReachesOut (encLoopInstance I) (hasEdgeProgram.Active B)
                  (19, [n, r, I.da.start.val, loopBase I.da, zOff, u, v, x, f,
                    (prefEdge u || rowEdge u v).toNat])
                  (25, [n, r, I.da.start.val, loopBase I.da, zOff, u, v, r,
                    (adjBool I.da u v).toNat, (prefEdge u || rowEdge u v).toNat]) [] at hadj
                have hb3 := bool_toNat_le_one' (adjBool I.da u v)
                have hBafter := hBregs u v r (adjBool I.da u v).toNat
                  (prefEdge u || rowEdge u v).toNat (by omega) (by omega) hrB (by omega) (by omega)
                cases ha : adjBool I.da u v with
                | false =>
                  refine ⟨[n, r, I.da.start.val, loopBase I.da, zOff, u, v, r, 0,
                      (prefEdge u || rowEdge u v).toNat],
                    ?_, by simp, by simpa [ha] using hBafter, r, 0, ?_, by omega, hrB,
                    Nat.zero_le _⟩
                  · refine ReachesOut.read (show hasEdgeProgram.instr 18 = _ from rfl) hBin ?_
                    simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
                    rw [hzv, hsubv]
                    simp only [readLabel]
                    have hadj' : hasEdgeProgram.ReachesOut (encLoopInstance I)
                        (hasEdgeProgram.Active B)
                        (19, [n, r, I.da.start.val, loopBase I.da, zOff, u, v, x, f,
                          (prefEdge u || rowEdge u v).toNat])
                        (25, [n, r, I.da.start.val, loopBase I.da, zOff, u, v, r, 0,
                          (prefEdge u || rowEdge u v).toNat])
                        [] := by simpa [ha] using hadj
                    refine hadj'.trans (ReachesOut.lt (show hasEdgeProgram.instr 25 = _ from rfl)
                      (by simpa [ha] using hBafter) ?_)
                    simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, lt_irrefl,
                      ↓reduceIte]
                    exact ReachesOut.refl _
                  · simp [hrow_succ, hsubv, ha]
                | true =>
                  have hBset := hBregs u v r 1 1 (by omega) (by omega) hrB (by omega) (by omega)
                  refine ⟨[n, r, I.da.start.val, loopBase I.da, zOff, u, v, r, 1, 1], ?_, by simp,
                    hBset, r, 1, ?_, by omega, hrB, by omega⟩
                  · refine ReachesOut.read (show hasEdgeProgram.instr 18 = _ from rfl) hBin ?_
                    simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
                    rw [hzv, hsubv]
                    simp only [readLabel]
                    have hadj' : hasEdgeProgram.ReachesOut (encLoopInstance I)
                        (hasEdgeProgram.Active B)
                        (19, [n, r, I.da.start.val, loopBase I.da, zOff, u, v, x, f,
                          (prefEdge u || rowEdge u v).toNat])
                        (25, [n, r, I.da.start.val, loopBase I.da, zOff, u, v, r, 1,
                          (prefEdge u || rowEdge u v).toNat])
                        [] := by simpa [ha] using hadj
                    refine hadj'.trans (ReachesOut.lt (show hasEdgeProgram.instr 25 = _ from rfl)
                      (by simpa [ha] using hBafter) ?_)
                    simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_lt_one,
                      ↓reduceIte]
                    refine ReachesOut.assign (show hasEdgeProgram.instr 26 = _ from rfl)
                      (by simpa [ha] using hBafter) ?_
                    exact ReachesOut.refl _
                  · simp [hrow_succ, hsubv, ha])
            [n, r, I.da.start.val, loopBase I.da, zOff, u, v₀, x₀, f₀, (prefEdge u).toNat] hBcur
            ⟨x₀, f₀, by simp [rowEdge], Nat.zero_le _, hx₀B, hf₀B⟩
          obtain ⟨regs₁, hinner_out, x₁, f₁, rfl, -, hx₁B, hf₁B⟩ := hinner
          have hflat : ((List.range n).flatMap fun _ => ([] : List Bool)) = [] := by simp
          rw [hflat] at hinner_out
          have hb2 := bool_toNat_le_one' (prefEdge u || rowEdge u n)
          have hBafter := hBregs u n x₁ f₁ (prefEdge u || rowEdge u n).toNat (by omega) hnB hx₁B
            hf₁B (by omega)
          refine ⟨[n, r, I.da.start.val, loopBase I.da, zOff, u, n, x₁, f₁,
              (prefEdge u || rowEdge u n).toNat],
            ?_, by simp, hBafter, n, x₁, f₁, ?_, by omega, hnB, hx₁B, hf₁B⟩
          · refine ReachesOut.read (show hasEdgeProgram.instr 14 = _ from rfl) hBcur ?_
            simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hzu, hsubu, readLabel]
            exact hinner_out
          · simp [hpref_succ, hsubu])
      [n, r, I.da.start.val, loopBase I.da, zOff, 0, 0, 0, 0, 0]
      (hBregs 0 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _))
      ⟨0, 0, 0, by simp [prefEdge], Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    obtain ⟨regs', houter_out, v', x', f', rfl, -, hv'B, hx'B, hf'B⟩ := houter
    have hflat : ((List.range n).flatMap fun _ => ([] : List Bool)) = [] := by simp
    rw [hflat] at houter_out
    have hpeq : prefEdge n = hasEdgeBool I := rfl
    have hb1 := bool_toNat_le_one' (prefEdge n)
    have hBfin := hBregs n v' x' f' (prefEdge n).toNat hnB hv'B hx'B hf'B (by omega)
    have hinit : hasEdgeProgram.init = (0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := rfl
    cases hres : hasEdgeBool I with
    | true =>
      refine ⟨(28, [n, r, I.da.start.val, loopBase I.da, zOff, n, v', x', f', 1]), [], [true],
        ?_, rfl, rfl, by simpa [hpeq, hres] using hBfin⟩
      rw [hinit]
      have htot := hhdr.trans houter_out
      rw [hpeq, hres] at htot
      simp only [Bool.toNat_true, List.append_nil] at htot
      refine htot.trans (ReachesOut.lt (show hasEdgeProgram.instr 27 = _ from rfl)
        (by rw [hpeq, hres] at hBfin; exact hBfin) ?_)
      simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_lt_one, ↓reduceIte]
      exact ReachesOut.refl _
    | false =>
      refine ⟨(29, [n, r, I.da.start.val, loopBase I.da, zOff, n, v', x', f', 0]), [], [false],
        ?_, rfl, rfl, by simpa [hpeq, hres] using hBfin⟩
      rw [hinit]
      have htot := hhdr.trans houter_out
      rw [hpeq, hres] at htot
      simp only [Bool.toNat_false, List.append_nil] at htot
      refine htot.trans (ReachesOut.lt (show hasEdgeProgram.instr 27 = _ from rfl)
        (by rw [hpeq, hres] at hBfin; exact hBfin) ?_)
      simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, ↓reduceIte]
      exact ReachesOut.refl _
  · simp only [loopHasEdge, Set.mem_ofPred_eq, hasEdgeBool, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, hsu, hsv, x, hdx⟩
      refine ⟨u, hu, ?_⟩
      simp only [hu, ↓reduceDIte, hsu, Bool.true_and, List.any_eq_true, List.mem_range]
      refine ⟨v, hv, ?_⟩
      simp only [hv, ↓reduceDIte, hsv, Bool.true_and]
      exact (adjBool_eq_true_iff I.da hu hv).mpr ⟨x, hdx⟩
    · rintro ⟨u, hu, h1⟩
      simp only [hu, ↓reduceDIte, Bool.and_eq_true, List.any_eq_true, List.mem_range] at h1
      rcases h1 with ⟨hsu, v, hv, h2⟩
      simp only [hv, ↓reduceDIte, Bool.and_eq_true] at h2
      obtain ⟨x, hdx⟩ := (adjBool_eq_true_iff I.da hu hv).mp h2.2
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hsu, h2.1, x, hdx⟩

/-! #### Subproblem 2b: `∃ s ∈ Z, ReflTransGen Adj s₀ s` reduces in logspace to `STCON` -/

private def loopReachable : Set LoopInstance :=
  { I | ∃ s : Fin I.da.numStates, I.subset s = true ∧
      Relation.ReflTransGen (fun a b => ∃ x : Fin I.da.numSymbols, I.da.delta a x = b)
        I.da.start s }

/-- Reduce reachability of `Z` from `s₀` to `STCON` by adding a fresh sink `n` with incoming
arcs from every state in `Z`. -/
private def toReachSTCON (I : LoopInstance) : STCONInstance where
  n := I.da.numStates + 1
  adj a b :=
    if ha : a.val < I.da.numStates then
      if b.val < I.da.numStates then adjBool I.da a.val b.val
      else I.subset ⟨a.val, ha⟩
    else false
  s := ⟨I.da.start.val, Nat.lt_succ_of_lt I.da.start.isLt⟩
  t := ⟨I.da.numStates, Nat.lt_succ_self _⟩

private theorem toReachSTCON_mem_iff (I : LoopInstance) :
    toReachSTCON I ∈ STCON ↔ I ∈ loopReachable := by
  let G := toReachSTCON I
  let A := I.da
  let AdjA : Fin A.numStates → Fin A.numStates → Prop :=
    fun a b => ∃ x : Fin A.numSymbols, A.delta a x = b
  rw [mem_STCON]
  constructor
  · intro hpath
    have hkey : ∀ v : Fin (A.numStates + 1),
        Relation.ReflTransGen G.Adj G.s v →
        (∃ hv : v.val < A.numStates, Relation.ReflTransGen AdjA A.start ⟨v.val, hv⟩) ∨
        I ∈ loopReachable := by
      intro v hp
      induction hp with
      | refl =>
        left
        exact ⟨A.start.isLt, Relation.ReflTransGen.refl⟩
      | @tail y z _ hyz ih =>
        rcases ih with ⟨hy, hpy⟩ | hok
        · have hyz' : G.adj y z = true := hyz
          dsimp only [G, toReachSTCON] at hyz'
          simp only [show y.val < I.da.numStates from hy, ↓reduceDIte] at hyz'
          by_cases hz : z.val < A.numStates
          · simp only [show z.val < I.da.numStates from hz, ↓reduceIte] at hyz'
            left
            exact ⟨hz, hpy.tail ((adjBool_eq_true_iff A hy hz).mp hyz')⟩
          · simp only [show ¬ z.val < I.da.numStates from hz, ↓reduceIte] at hyz'
            right
            exact ⟨⟨y.val, hy⟩, hyz', hpy⟩
        · exact Or.inr hok
    rcases hkey G.t hpath with ⟨ht, _⟩ | hok
    · exact absurd ht (lt_irrefl _)
    · exact hok
  · rintro ⟨s, hsZ, hpath⟩
    have hlift : ∀ u : Fin A.numStates, Relation.ReflTransGen AdjA A.start u →
        Relation.ReflTransGen G.Adj G.s ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩ := by
      intro u hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        refine ih.tail ?_
        change G.adj ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ ⟨z.val, Nat.lt_succ_of_lt z.isLt⟩ = true
        dsimp only [G, toReachSTCON]
        simp only [show y.val < I.da.numStates from y.isLt,
          show z.val < I.da.numStates from z.isLt, ↓reduceDIte, ↓reduceIte]
        exact (adjBool_eq_true_iff A y.isLt z.isLt).mpr hyz
    refine (hlift s hpath).tail ?_
    change G.adj ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ G.t = true
    dsimp only [G, toReachSTCON]
    simp [s.isLt, hsZ]

private def reachSTCONProgram : CounterProgram where
  code := List.flatten [
    loopHeaderCode,
    forCode 11 5 (add (reg 0) (const 1)) 14 15,
    [emit true 13, emit false 16],
    forCode 16 5 (reg 2) 19 20,
    [emit true 18, emit false 21],
    forCode 21 5 (reg 0) 24 25,
    [emit true 23, emit false 26],
    forCode 26 5 (add (reg 0) (const 1)) 29 44,
    forCode 29 6 (add (reg 0) (const 1)) 32 28,
    [lt (reg 5) (reg 0) 33 42,
     lt (reg 6) (reg 0) 35 34,
     read (add (reg 4) (reg 5)) 43 42 42],
    checkAdjCode 35,
    [lt (const 0) (reg 8) 43 42,
     emit false 31,
     emit true 31,
     halt []]]
  registers := 9

private theorem flatMap_singleton_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.flatMap fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

private theorem flatMap_range_singleton_true (N : ℕ) :
    ((List.range N).flatMap fun _ => [true]) = List.replicate N true := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']
    rfl

private theorem loopReachable_mem_NL : loopReachable ∈ Cslib.Complexity.NL encLoopInstance := by
  refine LogSpaceReducible.mem_NL ⟨toReachSTCON, ?_, fun I => (toReachSTCON_mem_iff I).symm⟩
    STCON.mem_NL
  refine reachSTCONProgram.computableInLogSpace_of_reachesOut 1 fun I => ?_
  obtain ⟨hBeq, hlen, hn1B, hrB, hs0B, hB5⟩ := loopHeader_bounds I
  have hbits := loopInstance_bits I
  set B := ((encLoopInstance I).length + 1) ^ 1
  set A := I.da
  set n := A.numStates
  set r := A.numSymbols
  set s₀ := A.start.val
  set base := loopBase A
  set zOff := loopZOff A
  have hBregs : ∀ u v x f : ℕ, u ≤ B → v ≤ B → x ≤ B → f ≤ B →
      ∀ z ∈ [n, r, s₀, base, zOff, u, v, x, f], z ≤ B := fun u v x f hu hv hx hf =>
    hB5 [u, v, x, f] fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hhdrCode : reachSTCONProgram.CodeAt 0 loopHeaderCode := by
    simp only [loopHeaderCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have hhdr := reachesOut_loopHeader_pow1 hhdrCode I [0, 0, 0, 0] (fun z hz => by simp at hz; omega)
  have emitUnary : ∀ (b : ℕ) (bound : Expr) (N : ℕ) (u₀ : ℕ),
      reachSTCONProgram.CodeAt b (forCode b 5 bound (b + 3) (b + 4)) →
      reachSTCONProgram.instr (b + 3) = emit true (b + 2) →
      reachSTCONProgram.instr (b + 4) = emit false (b + 5) →
      (∀ k, bound.eval [n, r, s₀, base, zOff, k, 0, 0, 0] = N) →
      N ≤ B → u₀ ≤ B →
      reachSTCONProgram.ReachesOut (encLoopInstance I) (reachSTCONProgram.Active B)
        (b, [n, r, s₀, base, zOff, u₀, 0, 0, 0])
        (b + 5, [n, r, s₀, base, zOff, N, 0, 0, 0])
        (List.replicate N true ++ [false]) := by
    intro b bound N u₀ hfc he1 he0 hbeval hNB hu₀B
    have hl := CounterProgram.reachesOut_forCode (P := reachSTCONProgram) (w := encLoopInstance I)
      (B := B) hfc (fun k regs => regs = [n, r, s₀, base, zOff, k, 0, 0, 0] ∧ k ≤ N)
      (fun _ => [true]) hNB
      (fun k regs ⟨hr, hk⟩ => by
        subst hr
        exact ⟨by simp, hbeval k, by simp,
          hBregs k 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩)
      (fun k hk regs ⟨hr, _⟩ => by
        subst hr
        have hBk := hBregs k 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        refine ⟨[n, r, s₀, base, zOff, k, 0, 0, 0], ReachesOut.emit he1 hBk (ReachesOut.refl _),
          by simp, hBk, by simp, by omega⟩)
      [n, r, s₀, base, zOff, u₀, 0, 0, 0]
      (hBregs u₀ 0 0 0 hu₀B (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      ⟨by simp, Nat.zero_le _⟩
    obtain ⟨regs', hl_out, rfl, -⟩ := hl
    rw [flatMap_range_singleton_true] at hl_out
    refine hl_out.trans (ReachesOut.emit he0
      (hBregs N 0 0 0 hNB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) (ReachesOut.refl _))
  have he_n1 := emitUnary 11 (add (reg 0) (const 1)) (n + 1) 0
    (by simp only [forCode, codeAt_cons, codeAt_nil]; exact ⟨rfl, rfl, rfl, trivial⟩) rfl rfl
    (fun _ => by simp [Expr.eval]) hn1B (Nat.zero_le _)
  have he_s0 := emitUnary 16 (reg 2) s₀ (n + 1)
    (by simp only [forCode, codeAt_cons, codeAt_nil]; exact ⟨rfl, rfl, rfl, trivial⟩) rfl rfl
    (fun _ => by simp [Expr.eval]) hs0B hn1B
  have he_n := emitUnary 21 (reg 0) n s₀
    (by simp only [forCode, codeAt_cons, codeAt_nil]; exact ⟨rfl, rfl, rfl, trivial⟩) rfl rfl
    (fun _ => by simp [Expr.eval]) (by omega) hs0B
  let entry (u v : ℕ) : Bool :=
    if hu : u < n then
      if hv : v < n then adjBool A u v else I.subset ⟨u, hu⟩
    else false
  have hcheckCode : reachSTCONProgram.CodeAt 35 (checkAdjCode 35) := by
    simp only [checkAdjCode, forCode, List.cons_append, List.nil_append, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have houterCode : reachSTCONProgram.CodeAt 26 (forCode 26 5 (add (reg 0) (const 1)) 29 44) := by
    simp only [forCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, trivial⟩
  have hinnerCode : reachSTCONProgram.CodeAt 29 (forCode 29 6 (add (reg 0) (const 1)) 32 28) := by
    simp only [forCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, trivial⟩
  let OutInv (u : ℕ) (regs : List ℕ) : Prop :=
    ∃ v x f, regs = [n, r, s₀, base, zOff, u, v, x, f] ∧ u ≤ n + 1 ∧ v ≤ B ∧ x ≤ B ∧ f ≤ B
  have hmat := CounterProgram.reachesOut_forCode (P := reachSTCONProgram) (w := encLoopInstance I)
    (B := B) houterCode OutInv (fun u => (List.range (n + 1)).map (entry u)) hn1B
    (fun u regs ⟨v, x, f, hr, hu, hvB, hxB, hfB⟩ => by
      subst hr
      exact ⟨by simp, by simp [Expr.eval], by simp,
        hBregs u v x f (by omega) hvB hxB hfB⟩)
    (fun u hu regs ⟨v₀, x₀, f₀, hr, _, hv₀B, hx₀B, hf₀B⟩ => by
      subst hr
      have hBcur := hBregs u v₀ x₀ f₀ (by omega) hv₀B hx₀B hf₀B
      let InInv (v : ℕ) (regs' : List ℕ) : Prop :=
        ∃ x f, regs' = [n, r, s₀, base, zOff, u, v, x, f] ∧ v ≤ n + 1 ∧ x ≤ B ∧ f ≤ B
      have hinner := CounterProgram.reachesOut_forCode (P := reachSTCONProgram)
        (w := encLoopInstance I) (B := B) hinnerCode InInv (fun v => [entry u v]) hn1B
        (fun v regs' ⟨x, f, hr', hv, hxB, hfB⟩ => by
          subst hr'
          exact ⟨by simp, by simp [Expr.eval], by simp,
            hBregs u v x f (by omega) (by omega) hxB hfB⟩)
        (fun v hv regs' ⟨x, f, hr', _, hxB, hfB⟩ => by
          subst hr'
          have hBin := hBregs u v x f (by omega) (by omega) hxB hfB
          by_cases hun : u < n
          · by_cases hvn : v < n
            · have hadj := reachesOut_checkAdj hcheckCode I hun hvn
                (hBeq ▸ hxB) (hBeq ▸ hfB) [] (fun _ h => by cases h)
              rw [← hBeq] at hadj
              change reachSTCONProgram.ReachesOut (encLoopInstance I) (reachSTCONProgram.Active B)
                (35, [n, r, s₀, base, zOff, u, v, x, f])
                (41, [n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat]) [] at hadj
              have hb3 := bool_toNat_le_one' (adjBool A u v)
              have hBafter := hBregs u v r (adjBool A u v).toNat (by omega) (by omega) hrB
                (by omega)
              refine ⟨[n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat], ?_, by simp,
                hBafter, r, (adjBool A u v).toNat, by simp, by omega, hrB, by omega⟩
              refine ReachesOut.lt (show reachSTCONProgram.instr 32 = _ from rfl) hBin ?_
              simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hun, ↓reduceIte]
              refine ReachesOut.lt (show reachSTCONProgram.instr 33 = _ from rfl) hBin ?_
              simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hvn, ↓reduceIte]
              have hstep : reachSTCONProgram.ReachesOut (encLoopInstance I)
                  (reachSTCONProgram.Active B)
                  (41, [n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat])
                  (31, [n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat])
                  [entry u v] := by
                refine ReachesOut.lt (show reachSTCONProgram.instr 41 = _ from rfl) hBafter ?_
                simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, entry, hun, hvn,
                  ↓reduceDIte]
                cases ha : adjBool A u v with
                | false =>
                  simp only [Bool.toNat_false, lt_irrefl, ↓reduceIte]
                  exact ReachesOut.emit (show reachSTCONProgram.instr 42 = _ from rfl)
                    (by simpa [ha] using hBafter) (ReachesOut.refl _)
                | true =>
                  simp only [Bool.toNat_true, Nat.zero_lt_one, ↓reduceIte]
                  exact ReachesOut.emit (show reachSTCONProgram.instr 43 = _ from rfl)
                    (by simpa [ha] using hBafter) (ReachesOut.refl _)
              simpa only [List.nil_append] using hadj.trans hstep
            · have hzu : (encLoopInstance I)[zOff + u]? = some (I.subset ⟨u, hun⟩) :=
                hbits.2.2.2.2.2.2.2.2 u hun
              refine ⟨[n, r, s₀, base, zOff, u, v, x, f], ?_, by simp, hBin, x, f, by simp,
                by omega, hxB, hfB⟩
              refine ReachesOut.lt (show reachSTCONProgram.instr 32 = _ from rfl) hBin ?_
              simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hun, ↓reduceIte]
              refine ReachesOut.lt (show reachSTCONProgram.instr 33 = _ from rfl) hBin ?_
              simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hvn, ↓reduceIte]
              refine ReachesOut.read (show reachSTCONProgram.instr 34 = _ from rfl) hBin ?_
              simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, entry, hun, hvn,
                ↓reduceDIte]
              rw [hzu]
              cases hsu : I.subset ⟨u, hun⟩ with
              | false =>
                exact ReachesOut.emit (show reachSTCONProgram.instr 42 = _ from rfl) hBin
                  (ReachesOut.refl _)
              | true =>
                exact ReachesOut.emit (show reachSTCONProgram.instr 43 = _ from rfl) hBin
                  (ReachesOut.refl _)
          · refine ⟨[n, r, s₀, base, zOff, u, v, x, f], ?_, by simp, hBin, x, f, by simp,
              by omega, hxB, hfB⟩
            refine ReachesOut.lt (show reachSTCONProgram.instr 32 = _ from rfl) hBin ?_
            simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hun, ↓reduceIte,
              entry, ↓reduceDIte]
            exact ReachesOut.emit (show reachSTCONProgram.instr 42 = _ from rfl) hBin
              (ReachesOut.refl _))
        [n, r, s₀, base, zOff, u, v₀, x₀, f₀] hBcur
        ⟨x₀, f₀, by simp, Nat.zero_le _, hx₀B, hf₀B⟩
      obtain ⟨regs₁, hinner_out, x₁, f₁, rfl, -, hx₁B, hf₁B⟩ := hinner
      rw [flatMap_singleton_eq] at hinner_out
      exact ⟨[n, r, s₀, base, zOff, u, n + 1, x₁, f₁], hinner_out, by simp,
        hBregs u (n + 1) x₁ f₁ (by omega) hn1B hx₁B hf₁B,
        n + 1, x₁, f₁, by simp, by omega, hn1B, hx₁B, hf₁B⟩)
    [n, r, s₀, base, zOff, n, 0, 0, 0]
    (hBregs n 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ⟨0, 0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨regs', hmat_out, v', x', f', rfl, -, hv'B, hx'B, hf'B⟩ := hmat
  have htot := (((hhdr.trans he_n1).trans he_s0).trans he_n).trans hmat_out
  have hmat_eq : (toReachSTCON I).matrix =
      (List.range (n + 1)).flatMap (fun u => (List.range (n + 1)).map (entry u)) :=
    (toReachSTCON I).matrix_eq_flatMap entry fun a b => rfl
  have henc_eq : encSTCON (toReachSTCON I) =
      ([] ++ (List.replicate (n + 1) true ++ [false]) ++ (List.replicate s₀ true ++ [false]) ++
        (List.replicate n true ++ [false]) ++
        ((List.range (n + 1)).flatMap fun u => (List.range (n + 1)).map (entry u))) ++ [] := by
    rw [encSTCON_apply, STCONInstance.encode, hmat_eq]
    simp [toReachSTCON, A, n, s₀, List.append_assoc]
  exact ⟨(44, [n, r, s₀, base, zOff, n + 1, v', x', f']), _, [],
    htot, rfl, henc_eq, hBregs (n + 1) v' x' f' hn1B hv'B hx'B hf'B⟩

/-! #### Subproblem 2c: strong connectivity of induced subgraph on `Z` -/

private def loopInducedSC : Set LoopInstance :=
  { I | ∀ s t : Fin I.da.numStates, I.subset s = true → I.subset t = true →
      Relation.ReflTransGen
        (fun a b => I.subset a = true ∧ I.subset b = true ∧
          ∃ x : Fin I.da.numSymbols, I.da.delta a x = b) s t }

/-- Ordered list of state indices belonging to `Z`. -/
private def zList (I : LoopInstance) : List ℕ :=
  (List.range I.da.numStates).filter fun u =>
    if hu : u < I.da.numStates then I.subset ⟨u, hu⟩ else false

private theorem mem_zList_iff (I : LoopInstance) (u : ℕ) :
    u ∈ zList I ↔ ∃ hu : u < I.da.numStates, I.subset ⟨u, hu⟩ = true := by
  simp only [zList, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hu, h⟩
    simp only [hu, ↓reduceDIte] at h
    exact ⟨hu, h⟩
  · rintro ⟨hu, h⟩
    exact ⟨hu, by simp [hu, h]⟩

private theorem zList_getElem_lt (I : LoopInstance) (i : Fin (zList I).length) :
    (zList I)[i.val] < I.da.numStates :=
  ((mem_zList_iff I _).mp (List.getElem_mem i.isLt)).1

private theorem zList_getElem_mem (I : LoopInstance) (i : Fin (zList I).length) :
    I.subset ⟨(zList I)[i.val], zList_getElem_lt I i⟩ = true :=
  ((mem_zList_iff I _).mp (List.getElem_mem i.isLt)).2

/-- Induced digraph of `I.da` on `Z`, encoded as a `DigraphInstance` on `Fin (zList I).length`. -/
private def toInducedDigraph (I : LoopInstance) : DigraphInstance where
  n := (zList I).length
  adj a b := adjBool I.da (zList I)[a.val] (zList I)[b.val]

private theorem toInducedDigraph_mem_iff (I : LoopInstance) :
    toInducedDigraph I ∈ StronglyConnected ↔ I ∈ loopInducedSC := by
  let G := toInducedDigraph I
  let A := I.da
  let IndAdj : Fin A.numStates → Fin A.numStates → Prop :=
    fun a b => I.subset a = true ∧ I.subset b = true ∧ ∃ x : Fin A.numSymbols, A.delta a x = b
  let emb : Fin G.n → Fin A.numStates := fun i => ⟨(zList I)[i.val], zList_getElem_lt I i⟩
  have hemb_mem : ∀ i : Fin G.n, I.subset (emb i) = true := fun i => zList_getElem_mem I i
  have hemb_surj : ∀ s : Fin A.numStates, I.subset s = true → ∃ i : Fin G.n, emb i = s := by
    intro s hs
    have hmem : s.val ∈ zList I := (mem_zList_iff I s.val).mpr ⟨s.isLt, hs⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, Fin.ext hget⟩
  have hadj_iff : ∀ a b : Fin G.n, G.Adj a b ↔ IndAdj (emb a) (emb b) := by
    intro a b
    simp only [DigraphInstance.Adj, G, toInducedDigraph, IndAdj, hemb_mem, true_and]
    exact adjBool_eq_true_iff A (zList_getElem_lt I a) (zList_getElem_lt I b)
  rw [mem_StronglyConnected]
  constructor
  · intro hsc s t hs ht
    obtain ⟨a, rfl⟩ := hemb_surj s hs
    obtain ⟨b, rfl⟩ := hemb_surj t ht
    have hp := hsc a b
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      exact Relation.ReflTransGen.tail (ih (hemb_mem y)) ((hadj_iff y z).mp hyz)
  · intro hind a b
    have hp := hind (emb a) (emb b) (hemb_mem a) (hemb_mem b)
    have hback : ∀ v : Fin A.numStates, Relation.ReflTransGen IndAdj (emb a) v →
        ∀ j : Fin G.n, emb j = v → Relation.ReflTransGen G.Adj a j := by
      intro v hp'
      induction hp' with
      | refl =>
        intro j hj
        have hnodup : (zList I).Nodup := List.Nodup.filter _ List.nodup_range
        have hval : (zList I)[j.val] = (zList I)[a.val] := congrArg Fin.val hj
        have hja : j = a := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
        subst hja
        exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        intro j hj
        obtain ⟨k, rfl⟩ := hemb_surj y hyz.1
        have hkj : G.Adj k j := (hadj_iff k j).mpr (by simpa [hj] using hyz)
        exact (ih k rfl).tail hkj
    exact hback (emb b) hp b rfl

private def inducedDigraphProgram : CounterProgram where
  code := List.flatten [
    loopHeaderCode,
    forCode 11 5 (reg 0) 14 16,
    [read (add (reg 4) (reg 5)) 15 13 13,
     emit true 13,
     emit false 17],
    forCode 17 5 (reg 0) 20 34,
    [read (add (reg 4) (reg 5)) 21 19 19],
    forCode 21 6 (reg 0) 24 19,
    [read (add (reg 4) (reg 6)) 25 23 23],
    checkAdjCode 25,
    [lt (const 0) (reg 8) 33 32,
     emit false 23,
     emit true 23,
     halt []]]
  registers := 9

private theorem flatMap_filter_eq {α β : Type*} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.flatMap fun a => if p a then f a else []) = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hpa : p a <;> simp [hpa, ih]

private theorem loopInducedSC_mem_NL : loopInducedSC ∈ Cslib.Complexity.NL encLoopInstance := by
  refine LogSpaceReducible.mem_NL
    ⟨toInducedDigraph, ?_, fun I => (toInducedDigraph_mem_iff I).symm⟩
    StronglyConnected.mem_NL
  refine inducedDigraphProgram.computableInLogSpace_of_reachesOut 1 fun I => ?_
  obtain ⟨hBeq, hlen, hn1B, hrB, -, hB5⟩ := loopHeader_bounds I
  have hbits := loopInstance_bits I
  set A := I.da
  set n := A.numStates
  set r := A.numSymbols
  set s₀ := A.start.val
  set base := loopBase A
  set zOff := loopZOff A
  set B := ((encLoopInstance I).length + 1) ^ 1
  have hnB : n ≤ B := by omega
  have hBregs : ∀ u v x f : ℕ, u ≤ B → v ≤ B → x ≤ B → f ≤ B →
      ∀ z ∈ [n, r, s₀, base, zOff, u, v, x, f], z ≤ B := fun u v x f hu hv hx hf =>
    hB5 [u, v, x, f] fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hhdrCode : inducedDigraphProgram.CodeAt 0 loopHeaderCode := by
    simp only [loopHeaderCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have hhdr := reachesOut_loopHeader_pow1 hhdrCode I [0, 0, 0, 0] (fun z hz => by simp at hz; omega)
  let predZ (u : ℕ) : Bool := if hu : u < n then I.subset ⟨u, hu⟩ else false
  have hheadCode : inducedDigraphProgram.CodeAt 11 (forCode 11 5 (reg 0) 14 16) := by
    simp only [forCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, trivial⟩
  have hheadLoop := CounterProgram.reachesOut_forCode (P := inducedDigraphProgram)
    (w := encLoopInstance I) (B := B) hheadCode
    (fun u regs => regs = [n, r, s₀, base, zOff, u, 0, 0, 0] ∧ u ≤ n)
    (fun u => if predZ u then [true] else []) hnB
    (fun u regs ⟨hr, hu⟩ => by
      subst hr
      exact ⟨by simp, by simp [Expr.eval], by simp,
        hBregs u 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩)
    (fun u hu regs ⟨hr, _⟩ => by
      subst hr
      have hBu := hBregs u 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      have hzu := hbits.2.2.2.2.2.2.2.2 u hu
      refine ⟨[n, r, s₀, base, zOff, u, 0, 0, 0], ?_, by simp, hBu, by simp, by omega⟩
      refine ReachesOut.read (show inducedDigraphProgram.instr 14 = _ from rfl) hBu ?_
      simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, predZ, hu, ↓reduceDIte]
      rw [hzu]
      cases hsu : I.subset ⟨u, hu⟩ with
      | false =>
        simp only [readLabel]
        exact ReachesOut.refl _
      | true =>
        simp only [readLabel]
        exact ReachesOut.emit (show inducedDigraphProgram.instr 15 = _ from rfl) hBu
          (ReachesOut.refl _))
    [n, r, s₀, base, zOff, 0, 0, 0, 0]
    (hBregs 0 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ⟨by simp, Nat.zero_le _⟩
  obtain ⟨_, hhead_out, rfl, -⟩ := hheadLoop
  have hhead_emit : inducedDigraphProgram.ReachesOut (encLoopInstance I)
      (inducedDigraphProgram.Active B)
      (11, [n, r, s₀, base, zOff, 0, 0, 0, 0])
      (17, [n, r, s₀, base, zOff, n, 0, 0, 0])
      (List.replicate (zList I).length true ++ [false]) := by
    have hrep : ((List.range n).flatMap fun u => if predZ u then [true] else []) =
        List.replicate (zList I).length true := by
      rw [flatMap_filter_eq]
      change ((zList I).flatMap fun _ => [true]) = List.replicate (zList I).length true
      induction (zList I) with
      | nil => rfl
      | cons _ xs ih => simp [ih, List.replicate_succ]
    rw [hrep] at hhead_out
    exact hhead_out.trans (ReachesOut.emit (show inducedDigraphProgram.instr 16 = _ from rfl)
      (hBregs n 0 0 0 hnB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) (ReachesOut.refl _))
  have hcheckCode : inducedDigraphProgram.CodeAt 25 (checkAdjCode 25) := by
    simp only [checkAdjCode, forCode, List.cons_append, List.nil_append, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have houterCode : inducedDigraphProgram.CodeAt 17 (forCode 17 5 (reg 0) 20 34) := by
    simp only [forCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, trivial⟩
  have hinnerCode : inducedDigraphProgram.CodeAt 21 (forCode 21 6 (reg 0) 24 19) := by
    simp only [forCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, trivial⟩
  let OutInv (u : ℕ) (regs : List ℕ) : Prop :=
    ∃ v x f, regs = [n, r, s₀, base, zOff, u, v, x, f] ∧ u ≤ n ∧ v ≤ B ∧ x ≤ B ∧ f ≤ B
  have hmat := CounterProgram.reachesOut_forCode (P := inducedDigraphProgram)
    (w := encLoopInstance I) (B := B) houterCode OutInv
    (fun u => if predZ u then (List.range n).flatMap fun v =>
      if predZ v then [adjBool A u v] else [] else []) hnB
    (fun u regs ⟨v, x, f, hr, hu, hvB, hxB, hfB⟩ => by
      subst hr
      exact ⟨by simp, by simp [Expr.eval], by simp, hBregs u v x f (by omega) hvB hxB hfB⟩)
    (fun u hu regs ⟨v₀, x₀, f₀, hr, _, hv₀B, hx₀B, hf₀B⟩ => by
      subst hr
      have hBcur := hBregs u v₀ x₀ f₀ (by omega) hv₀B hx₀B hf₀B
      have hzu := hbits.2.2.2.2.2.2.2.2 u hu
      cases hsu : I.subset ⟨u, hu⟩ with
      | false =>
        refine ⟨[n, r, s₀, base, zOff, u, v₀, x₀, f₀], ?_, by simp, hBcur,
          v₀, x₀, f₀, by simp, by omega, hv₀B, hx₀B, hf₀B⟩
        refine ReachesOut.read (show inducedDigraphProgram.instr 20 = _ from rfl) hBcur ?_
        simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, predZ, hu, ↓reduceDIte]
        rw [hzu, hsu]
        simp only [readLabel]
        exact ReachesOut.refl _
      | true =>
        let InInv (v : ℕ) (regs' : List ℕ) : Prop :=
          ∃ x f, regs' = [n, r, s₀, base, zOff, u, v, x, f] ∧ v ≤ n ∧ x ≤ B ∧ f ≤ B
        have hinner := CounterProgram.reachesOut_forCode (P := inducedDigraphProgram)
          (w := encLoopInstance I) (B := B) hinnerCode InInv
          (fun v => if predZ v then [adjBool A u v] else []) hnB
          (fun v regs' ⟨x, f, hr', hv, hxB, hfB⟩ => by
            subst hr'
            exact ⟨by simp, by simp [Expr.eval], by simp,
              hBregs u v x f (by omega) (by omega) hxB hfB⟩)
          (fun v hv regs' ⟨x, f, hr', _, hxB, hfB⟩ => by
            subst hr'
            have hBin := hBregs u v x f (by omega) (by omega) hxB hfB
            have hzv := hbits.2.2.2.2.2.2.2.2 v hv
            cases hsv : I.subset ⟨v, hv⟩ with
            | false =>
              refine ⟨[n, r, s₀, base, zOff, u, v, x, f], ?_, by simp, hBin,
                x, f, by simp, by omega, hxB, hfB⟩
              refine ReachesOut.read (show inducedDigraphProgram.instr 24 = _ from rfl) hBin ?_
              simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, predZ, hv,
                ↓reduceDIte]
              rw [hzv, hsv]
              simp only [readLabel]
              exact ReachesOut.refl _
            | true =>
              have hadj := reachesOut_checkAdj hcheckCode I hu hv
                (hBeq ▸ hxB) (hBeq ▸ hfB) [] (fun _ h => by cases h)
              rw [← hBeq] at hadj
              change inducedDigraphProgram.ReachesOut (encLoopInstance I)
                (inducedDigraphProgram.Active B)
                (25, [n, r, s₀, base, zOff, u, v, x, f])
                (31, [n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat]) [] at hadj
              have hb3 := bool_toNat_le_one' (adjBool A u v)
              have hBafter := hBregs u v r (adjBool A u v).toNat (by omega) (by omega) hrB
                (by omega)
              refine ⟨[n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat], ?_, by simp,
                hBafter, r, (adjBool A u v).toNat, by simp, by omega, hrB, by omega⟩
              refine ReachesOut.read (show inducedDigraphProgram.instr 24 = _ from rfl) hBin ?_
              simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, predZ, hv,
                ↓reduceDIte]
              rw [hzv, hsv]
              simp only [readLabel]
              have hstep : inducedDigraphProgram.ReachesOut (encLoopInstance I)
                  (inducedDigraphProgram.Active B)
                  (31, [n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat])
                  (23, [n, r, s₀, base, zOff, u, v, r, (adjBool A u v).toNat])
                  [adjBool A u v] := by
                refine ReachesOut.lt (show inducedDigraphProgram.instr 31 = _ from rfl) hBafter ?_
                simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
                cases ha : adjBool A u v with
                | false =>
                  simp only [Bool.toNat_false, lt_irrefl, ↓reduceIte]
                  exact ReachesOut.emit (show inducedDigraphProgram.instr 32 = _ from rfl)
                    (by simpa [ha] using hBafter) (ReachesOut.refl _)
                | true =>
                  simp only [Bool.toNat_true, Nat.zero_lt_one, ↓reduceIte]
                  exact ReachesOut.emit (show inducedDigraphProgram.instr 33 = _ from rfl)
                    (by simpa [ha] using hBafter) (ReachesOut.refl _)
              simpa only [List.nil_append, ↓reduceIte] using hadj.trans hstep)
          [n, r, s₀, base, zOff, u, v₀, x₀, f₀] hBcur
          ⟨x₀, f₀, by simp, Nat.zero_le _, hx₀B, hf₀B⟩
        obtain ⟨_, hinner_out, x₁, f₁, rfl, -, hx₁B, hf₁B⟩ := hinner
        refine ⟨[n, r, s₀, base, zOff, u, n, x₁, f₁], ?_, by simp,
          hBregs u n x₁ f₁ (by omega) hnB hx₁B hf₁B,
          n, x₁, f₁, by simp, by omega, hnB, hx₁B, hf₁B⟩
        refine ReachesOut.read (show inducedDigraphProgram.instr 20 = _ from rfl) hBcur ?_
        simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, predZ, hu, ↓reduceDIte]
        rw [hzu, hsu]
        simp only [readLabel]
        exact hinner_out)
    [n, r, s₀, base, zOff, n, 0, 0, 0]
    (hBregs n 0 0 0 hnB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ⟨0, 0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨_, hmat_out, v', x', f', rfl, -, hv'B, hx'B, hf'B⟩ := hmat
  have htot := (hhdr.trans hhead_emit).trans hmat_out
  have hmat_eq : adjacencyMatrix (toInducedDigraph I).adj =
      (List.range n).flatMap fun u => if predZ u then (List.range n).flatMap fun v =>
        if predZ v then [adjBool A u v] else [] else [] := by
    rw [flatMap_filter_eq]
    have hinner_eq : ∀ u, ((List.range n).flatMap fun v =>
        if predZ v then [adjBool A u v] else []) = (zList I).map (adjBool A u) := by
      intro u
      rw [flatMap_filter_eq]
      exact flatMap_singleton_eq (zList I) (adjBool A u)
    simp_rw [hinner_eq]
    change (List.finRange (zList I).length).flatMap
        (fun a => List.ofFn fun b : Fin (zList I).length =>
          adjBool A (zList I)[a.val] (zList I)[b.val]) =
      (zList I).flatMap fun u => (zList I).map (adjBool A u)
    have hfin : (List.finRange (zList I).length).map
        (fun i : Fin (zList I).length => (zList I)[i.val]) = zList I :=
      List.ext_getElem (by simp) fun i hi _ => by simp
    conv_rhs => rw [← hfin, List.flatMap_map]
    refine List.flatMap_congr fun a _ => ?_
    apply List.ext_getElem (by simp)
    intro j hj _
    simp
  have henc_eq : encDigraph (toInducedDigraph I) =
      ([] ++ (List.replicate (zList I).length true ++ [false]) ++
        ((List.range n).flatMap fun u => if predZ u then (List.range n).flatMap fun v =>
          if predZ v then [adjBool A u v] else [] else [])) ++ [] := by
    rw [encDigraph_apply, DigraphInstance.encode, hmat_eq]
    simp [toInducedDigraph, List.append_assoc]
  exact ⟨(34, [n, r, s₀, base, zOff, n, v', x', f']), _, [],
    htot, rfl, henc_eq, hBregs n v' x' f' hnB hv'B hx'B hf'B⟩

private theorem exists_mtr_iff_reflTransGen (A : FinDA) (s t : Fin A.numStates) :
    (∃ u : List (Fin A.numSymbols), A.toDA.mtr s u = t) ↔
      Relation.ReflTransGen (fun a b => ∃ x : Fin A.numSymbols, A.delta a x = b) s t := by
  constructor
  · rintro ⟨u, rfl⟩
    induction u generalizing s with
    | nil =>
      rw [FLTS.mtr_nil_eq]
    | cons x xs ih =>
      rw [mtr_cons, FinDA.toDA_tr]
      exact Relation.ReflTransGen.head ⟨x, rfl⟩ (ih (A.delta s x))
  · intro h
    induction h with
    | refl => exact ⟨[], FLTS.mtr_nil_eq⟩
    | @tail y z _ hyz ih =>
      obtain ⟨u, rfl⟩ := ih
      obtain ⟨x, rfl⟩ := hyz
      exact ⟨u ++ [x], by rw [FLTS.mtr_append_eq]; simp [mtr_cons, FLTS.mtr_nil_eq, FinDA.toDA_tr]⟩

/-- **Lemma 10 (`l.SW`), Part 2**: Given a finite deterministic automaton `A` and subset
`Z ⊆ S`, deciding `Z ∈ LOOP_A` belongs to `Cslib.Complexity.NL`. -/
theorem loopProblem_mem_NL : loopProblem ∈ Cslib.Complexity.NL encLoopInstance := by
  have heq : loopProblem = (loopHasEdge ∩ loopReachable) ∩ loopInducedSC := by
    ext I
    simp only [mem_loopProblem, Set.mem_inter_iff, loopHasEdge, loopReachable, loopInducedSC,
      Set.mem_ofPred_eq]
    rw [mem_loopSet_iff_induced]
    simp only [FinDA.toDA_tr, FinDA.toDA_start, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨s, hs, x, hx⟩, hsc⟩
      refine ⟨⟨⟨s, I.da.delta s x, hs, hx, x, rfl⟩,
        ⟨I.da.toDA.mtr I.da.start u, hu,
          (exists_mtr_iff_reflTransGen I.da I.da.start _).mp ⟨u, rfl⟩⟩⟩, ?_⟩
      intro a b ha hb
      exact hsc a ha b hb
    · rintro ⟨⟨⟨s, t, hs, ht, x, hdx⟩, ⟨s', hs', hreach⟩⟩, hsc⟩
      obtain ⟨u, hu⟩ := (exists_mtr_iff_reflTransGen I.da I.da.start s').mpr hreach
      refine ⟨⟨u, by simpa [hu] using hs'⟩,
        ⟨s, hs, x, by simpa [hdx] using ht⟩, ?_⟩
      intro a ha b hb
      exact hsc a b ha hb
  rw [heq]
  exact Cslib.Complexity.inter_mem_NL
    (Cslib.Complexity.inter_mem_NL loopHasEdge_mem_NL loopReachable_mem_NL)
    loopInducedSC_mem_NL

end Papers.arxiv_2501_15192
