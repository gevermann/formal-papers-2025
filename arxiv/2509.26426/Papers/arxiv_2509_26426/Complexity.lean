module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Bringolf, Anne-Laure Ehresmann,
   Hovhannes A. Harutyunyan, "A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle
   Graphs", arXiv:2509.26426, https://arxiv.org/abs/2509.26426. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2509_26426.SimpleKCycle

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time (`O(k) ⊆ O(n)`) Word RAM Complexity of `SIMPLE-K-CYCLE`

Formalizes the linear-time (`O(k)` and `O(n)`) and polynomial-time Word RAM complexity of
`Algorithm 1` (`SIMPLE-K-CYCLE`, Complexity Analysis
`main.tex:169-170`, `Theorem 1`, `Theorem 2`) from Bringolf, Ehresmann, and Harutyunyan
(`arXiv:2509.26426`).

## Main definitions

* `Papers.arxiv_2509_26426.SimpleKCycleInput`: input instance `(K, u)` consisting of a `k`-cycle
  graph `K` and originator vertex `u ∈ V(K)`.
* `Papers.arxiv_2509_26426.SimpleKCycleInput.encode` and `encodeEmb`: injective Word RAM input
  encoding `[k, isCycle, m, p, l_0, …, l_{k-1}]`.
* `Papers.arxiv_2509_26426.SimpleKCycleInput.scheduleWords`: the `2k`-word `Algorithm 1` call
  schedule `[firstCall_0, secondCall_0, …, firstCall_{k-1}, secondCall_{k-1}]`.
* `Papers.arxiv_2509_26426.simpleKCycleScheduleCode` and `simpleKCycleTimeCode`: structured
  standard-basis Word RAM programs computing the full `Algorithm 1` call schedule and the exact
  broadcast time `t_A(u, G)` in `O(k)` instructions.

## Main results

* `Papers.arxiv_2509_26426.simpleKCycleSchedule_computesListInTime`: exact `≤ 22k + 32`
  instruction Word RAM bound computing the full `Algorithm 1` broadcast schedule (with
  redundant second calls suppressed to `0`).
* `Papers.arxiv_2509_26426.simpleKCycleSchedule_uniformComputableListInPolyTime`: uniform
  Word RAM polynomial-time list computation under transdichotomous word size `w ≥ logWidth 3 n`.
* `Papers.arxiv_2509_26426.simpleKCycleTime_uniformComputableInO_numCycles` and
  `simpleKCycleTime_uniformComputableInO_numVertices`: uniform `O(k)` and linear-time `O(n)`
  standard-basis Word RAM complexity of computing `t_A(u, G)`.
* `Papers.arxiv_2509_26426.simpleKCycleTime_uniformComputableInPolyTime`: uniform Word RAM
  polynomial-time complexity under `w ≥ logWidth 3 n`.
* `Papers.arxiv_2509_26426.simpleKCycle_linear_time_approx`: combined end-to-end linear-time
  `O(k) ⊆ O(n)` Word RAM `(1.5 - ε)`-approximation theorem.
-/

public section

namespace Papers.arxiv_2509_26426

open Cslib.WordRAM

/-! ### Input Instances, Encodings, and Word-Width Bounds -/

/-- An input instance to `Algorithm 1` (`SIMPLE-K-CYCLE`): a `k`-cycle graph `graph` together with
an originator vertex `originator : KCycleVertex graph`. -/
structure SimpleKCycleInput where
  /-- The underlying `k`-cycle graph `G_k` (with cycles sorted in non-increasing length order). -/
  graph : KCycleGraph
  /-- The originator vertex `u ∈ V(G_k)`. -/
  originator : KCycleVertex graph

namespace SimpleKCycleInput

/-- Number of cycles `k` of the input `k`-cycle graph. -/
@[expose]
def numCycles (I : SimpleKCycleInput) : ℕ :=
  I.graph.numCycles

/-- Total number of vertices `n = |V(G_k)| = 1 + ∑ i, l_i`. -/
@[expose]
def numVertices (I : SimpleKCycleInput) : ℕ :=
  Fintype.card (KCycleVertex I.graph)

/-- Maximum cycle length `l_1 = l_0` (first entry since `cycleLen` is antitone). -/
@[expose]
def maxCycleLen (I : SimpleKCycleInput) : ℕ :=
  I.graph.cycleLen ⟨0, I.graph.numCycles_pos⟩

/-- Coordinate bound `k + l_1` controlling every intermediate Word RAM value. -/
@[expose]
def maxCoord (I : SimpleKCycleInput) : ℕ :=
  I.numCycles + I.maxCycleLen

/-- Originator type flag: `0` for `center`, `1` for a non-central cycle vertex. -/
@[expose]
def isCycleFlag (I : SimpleKCycleInput) : ℕ :=
  match I.originator with
  | .center => 0
  | .cycle _ _ => 1

/-- Originator cycle index (`0` when `originator = center`). -/
@[expose]
def originCycleIdx (I : SimpleKCycleInput) : ℕ :=
  match I.originator with
  | .center => 0
  | .cycle m _ => m.val

/-- Originator position along its cycle (`0` when `originator = center`). -/
@[expose]
def originPos (I : SimpleKCycleInput) : ℕ :=
  match I.originator with
  | .center => 0
  | .cycle _ p => p.val

/-- Distance `d = dist(u, v_c)` from the originator to `center` (`0` for `center`). -/
@[expose]
def originDist (I : SimpleKCycleInput) : ℕ :=
  match I.originator with
  | .center => 0
  | .cycle m p => min (p.val + 1) (I.graph.cycleLen m - p.val)

/-- Word-RAM input list `[k, isCycle, m, p, l_0, …, l_{k-1}]` representing `(K, u)`. -/
@[expose]
def encode (I : SimpleKCycleInput) : List ℕ :=
  [I.numCycles, I.isCycleFlag, I.originCycleIdx, I.originPos] ++ List.ofFn I.graph.cycleLen

/-- Admissible word width `w` for executing `SIMPLE-K-CYCLE` on `I` without overflow: every
intermediate value and address fits strictly below `4 * (k + l_1) + 16 < 2 ^ w`. -/
@[expose]
def FitsWidth (I : SimpleKCycleInput) (w : ℕ) : Prop :=
  Fits w (4 * I.maxCoord + 16)

/-- The exact broadcast time `t_A(u, G)` achieved by `SIMPLE-K-CYCLE` on instance `I`. -/
@[expose]
def broadcastTimeResult (I : SimpleKCycleInput) : ℕ :=
  simpleKCycleTime I.graph I.originator

/-- The pair `(firstCall, secondCall)` of `1`-indexed call times made by `v_c` to cycle `i` in
`Algorithm 1`, with `0` denoting a skipped first call (`none`) for the originator's own cycle
or a suppressed second call (`none`) when the cycle has no remaining uninformed vertices at the
candidate second call time. -/
@[expose]
def cycleCallPair (I : SimpleKCycleInput) (i : ℕ) : ℕ × ℕ :=
  if h : i < I.numCycles then
    let l := I.graph.cycleLen ⟨i, h⟩
    match I.originator with
    | .center =>
        let c := simpleKCycleCenterCallsExact I.graph.numCycles i l
        (c.1, c.2.getD 0)
    | .cycle m p =>
        let d := min (p.val + 1) (I.graph.cycleLen m - p.val)
        let c := simpleKCycleCycleCallsExact I.graph.numCycles d m.val i l
        (c.1.getD 0, c.2.getD 0)
  else (0, 0)

/-- The flat `2k`-word schedule output of `Algorithm 1`:
`[firstCall_0, secondCall_0, …, firstCall_{k-1}, secondCall_{k-1}]`, with `0` encoding a
skipped first call on the originator's cycle or a suppressed second call when no uninformed
vertices remain in that cycle. -/
@[expose]
def scheduleWords (I : SimpleKCycleInput) : List ℕ :=
  (List.range I.numCycles).flatMap fun i ↦
    let p := I.cycleCallPair i
    [p.1, p.2]

/-- Every cycle length is bounded by `I.maxCycleLen`. -/
theorem cycleLen_le_maxCycleLen (I : SimpleKCycleInput) (i : Fin I.graph.numCycles) :
    I.graph.cycleLen i ≤ I.maxCycleLen :=
  I.graph.cycleLen_antitone (Nat.zero_le i.val)

/-- Every `k`-cycle graph has at least `3` vertices (`k ≥ 1`, `l_0 ≥ 2`). -/
theorem three_le_numVertices (I : SimpleKCycleInput) : 3 ≤ I.numVertices := by
  have hcard : I.numVertices = 1 + ∑ i : Fin I.graph.numCycles, I.graph.cycleLen i :=
    I.graph.card_vertex
  have h0 : I.graph.cycleLen ⟨0, I.graph.numCycles_pos⟩ ≤
      ∑ i : Fin I.graph.numCycles, I.graph.cycleLen i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have h2 := I.graph.two_le_cycleLen ⟨0, I.graph.numCycles_pos⟩
  omega

/-- Strict inequality `k < n` between number of cycles and number of vertices. -/
theorem numCycles_lt_numVertices (I : SimpleKCycleInput) : I.numCycles < I.numVertices :=
  I.graph.numCycles_lt_card

/-- The coordinate bound satisfies `k + l_1 ≤ n`. -/
theorem maxCoord_le_numVertices (I : SimpleKCycleInput) : I.maxCoord ≤ I.numVertices := by
  have hcard : I.numVertices = 1 + ∑ i : Fin I.graph.numCycles, I.graph.cycleLen i :=
    I.graph.card_vertex
  let i0 : Fin I.graph.numCycles := ⟨0, I.graph.numCycles_pos⟩
  have hi0 : I.graph.cycleLen i0 = I.maxCycleLen := rfl
  have hsplit : ∑ i : Fin I.graph.numCycles, I.graph.cycleLen i =
      I.graph.cycleLen i0 + ∑ i ∈ Finset.univ.erase i0, I.graph.cycleLen i :=
    (Finset.add_sum_erase Finset.univ I.graph.cycleLen (Finset.mem_univ i0)).symm
  have hrest : 2 * (I.graph.numCycles - 1) ≤
      ∑ i ∈ Finset.univ.erase i0, I.graph.cycleLen i := by
    calc 2 * (I.graph.numCycles - 1)
        = (Finset.univ.erase i0).card * 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
            ring
      _ = ∑ _i ∈ Finset.univ.erase i0, 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.erase i0, I.graph.cycleLen i :=
            Finset.sum_le_sum fun i _ ↦ I.graph.two_le_cycleLen i
  have hk := I.graph.numCycles_pos
  dsimp only [maxCoord, numCycles]
  omega

/-- Every word-width above `logWidth 3 n` satisfies `I.FitsWidth w`. -/
theorem fitsWidth_of_logWidth_le (I : SimpleKCycleInput) {w : ℕ}
    (hw : logWidth 3 I.numVertices ≤ w) : I.FitsWidth w := by
  have hn3 : 3 ≤ I.numVertices := I.three_le_numVertices
  have hmc : I.maxCoord ≤ I.numVertices := I.maxCoord_le_numVertices
  have hlt : 4 * I.maxCoord + 16 < (I.numVertices + 1) ^ 3 := by
    have h1 : 4 * I.numVertices + 16 < (I.numVertices + 1) ^ 3 := by
      have : 27 ≤ I.numVertices ^ 3 := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ I.numVertices ^ 3 := Nat.pow_le_pow_left hn3 3
      have hexp : (I.numVertices + 1) ^ 3 =
          I.numVertices ^ 3 + 3 * I.numVertices ^ 2 + 3 * I.numVertices + 1 := by ring
      have hsq : 3 * I.numVertices ≤ I.numVertices ^ 2 := by nlinarith
      nlinarith
    omega
  exact (fits_of_lt_pow hlt).mono hw

/-- Every `FitsWidth` word size accommodates the encoded input list `I.encode`. -/
theorem FitsWidth.inputFits {I : SimpleKCycleInput} {w : ℕ} (hw : I.FitsWidth w) :
    InputFits w I.encode := by
  refine ⟨?_, ?_⟩
  · have hlen : I.encode.length = 4 + I.numCycles := by
      simp only [encode, List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
      rfl
    rw [hlen]
    exact hw.of_le (by dsimp only [maxCoord]; omega)
  · intro v hv
    simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hv
    rcases hv with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
    · exact hw.of_le (by dsimp only [maxCoord]; omega)
    · have hflag : I.isCycleFlag ≤ 1 := by
        cases h : I.originator <;> simp [isCycleFlag, h]
      exact hw.of_le (by omega)
    · have hm : I.originCycleIdx ≤ I.numCycles := by
        cases h : I.originator with
        | center => simp [originCycleIdx, h]
        | cycle m p => simp only [originCycleIdx, h, numCycles]; exact le_of_lt m.isLt
      exact hw.of_le (by dsimp only [maxCoord]; omega)
    · have hp : I.originPos ≤ I.maxCycleLen := by
        cases h : I.originator with
        | center => simp [originPos, h]
        | cycle m p =>
            simp only [originPos, h]
            exact le_trans (le_of_lt p.isLt) (I.cycleLen_le_maxCycleLen m)
      exact hw.of_le (by dsimp only [maxCoord]; omega)
    · exact hw.of_le (by
        have hi := I.cycleLen_le_maxCycleLen i
        dsimp only [maxCoord]; omega)

/-- Input admissibility of `SimpleKCycleInput.encode` under `logWidth 3 n ≤ w`. -/
theorem inputAdmissible_logWidth :
    InputAdmissible (fun _ => SimpleKCycleInput.encode)
      (fun I w => logWidth 3 I.numVertices ≤ w) :=
  InputAdmissible.of_width (fun I ↦ logWidth 3 I.numVertices) (fun _ ↦ le_rfl)
    fun I ↦ (I.fitsWidth_of_logWidth_le le_rfl).inputFits

/-- Input admissibility of `SimpleKCycleInput.encode` under `SimpleKCycleInput.FitsWidth`. -/
theorem inputAdmissible_fitsWidth :
    InputAdmissible (fun _ => SimpleKCycleInput.encode) SimpleKCycleInput.FitsWidth :=
  inputAdmissible_logWidth.mono fun I _ hw ↦ I.fitsWidth_of_logWidth_le hw

/-- `SimpleKCycleInput.encode` is injective, yielding a canonical `Function.Embedding`. -/
theorem encode_injective : Function.Injective SimpleKCycleInput.encode := by
  intro ⟨G₁, u₁⟩ ⟨G₂, u₂⟩ h
  simp only [encode, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hk, hflag, hm, hp, hlen⟩ := h
  have hG : G₁ = G₂ := by
    cases G₁ with
    | mk k₁ f₁ hk₁ h2₁ ha₁ =>
      cases G₂ with
      | mk k₂ f₂ hk₂ h2₂ ha₂ =>
        dsimp only [numCycles] at hk
        subst hk
        congr 1
        exact List.ofFn_injective hlen
  subst hG
  congr 1
  cases u₁ with
  | center =>
    cases u₂ with
    | center => rfl
    | cycle m₂ p₂ => simp [isCycleFlag] at hflag
  | cycle m₁ p₁ =>
    cases u₂ with
    | center => simp [isCycleFlag] at hflag
    | cycle m₂ p₂ =>
      simp only [originCycleIdx, originPos] at hm hp
      have hm_eq : m₁ = m₂ := Fin.ext hm
      subst hm_eq
      congr 1
      exact Fin.ext hp

/-- Injective word-list embedding `SimpleKCycleInput ↪ List ℕ`. -/
def encodeEmb : SimpleKCycleInput ↪ List ℕ :=
  ⟨SimpleKCycleInput.encode, encode_injective⟩

/-- Helper: length of `(List.range n).flatMap fun i ↦ [f i, g i]` is `2 * n`. -/
private theorem length_range_flatMap_pair (f g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).flatMap fun i ↦ [f i, g i]).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Helper: `l.getD i 0 = l[i]` whenever `i < l.length`. -/
private theorem getD_eq_getElem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Helper: even and odd elements of `(List.range n).flatMap fun i ↦ [f i, g i]`. -/
private theorem getD_range_flatMap_pair (f g : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    ((List.range n).flatMap fun j ↦ [f j, g j]).getD (2 * i) 0 = f i ∧
    ((List.range n).flatMap fun j ↦ [f j, g j]).getD (2 * i + 1) 0 = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ((List.range n).flatMap fun j ↦ [f j, g j]).length = 2 * n :=
      length_range_flatMap_pair f g n
    by_cases hin : i < n
    · constructor
      · rw [getD_eq_getElem_of_lt (by rw [List.length_append, hlen]; omega),
          List.getElem_append_left (by omega), ← getD_eq_getElem_of_lt (by omega)]
        exact (ih hin).1
      · rw [getD_eq_getElem_of_lt (by rw [List.length_append, hlen]; omega),
          List.getElem_append_left (by omega), ← getD_eq_getElem_of_lt (by omega)]
        exact (ih hin).2
    · have hieq : i = n := by omega
      subst hieq
      constructor
      · rw [getD_eq_getElem_of_lt (by rw [List.length_append, hlen]; simp),
          List.getElem_append_right (by omega)]
        simp [hlen]
      · rw [getD_eq_getElem_of_lt (by rw [List.length_append, hlen]; simp),
          List.getElem_append_right (by omega)]
        simp only [hlen]
        have hsub : 2 * i + 1 - 2 * i = 1 := by omega
        simp [hsub]

/-- `I.scheduleWords` has length `2 * I.numCycles`. -/
theorem length_scheduleWords (I : SimpleKCycleInput) :
    I.scheduleWords.length = 2 * I.numCycles :=
  length_range_flatMap_pair (fun i ↦ (I.cycleCallPair i).1) (fun i ↦ (I.cycleCallPair i).2)
    I.numCycles

/-- Even and odd entries of `I.scheduleWords` equal the `Algorithm 1` call pair for cycle `i`. -/
theorem getD_scheduleWords (I : SimpleKCycleInput) {i : ℕ} (hi : i < I.numCycles) :
    I.scheduleWords.getD (2 * i) 0 = (I.cycleCallPair i).1 ∧
    I.scheduleWords.getD (2 * i + 1) 0 = (I.cycleCallPair i).2 :=
  getD_range_flatMap_pair (fun j ↦ (I.cycleCallPair j).1) (fun j ↦ (I.cycleCallPair j).2)
    I.numCycles i hi

/-- Initial memory reads of `Data.init I.encode`. -/
private theorem init_mem_header (I : SimpleKCycleInput) {r : ℕ} :
    (Data.init I.encode : Data r).mem 1 = I.numCycles ∧
    (Data.init I.encode : Data r).mem 2 = I.isCycleFlag ∧
    (Data.init I.encode : Data r).mem 3 = I.originCycleIdx ∧
    (Data.init I.encode : Data r).mem 4 = I.originPos := by
  simp [Data.init, encode]

/-- Initial memory read of cycle length `l_i` at address `5 + i`. -/
private theorem init_mem_cycleLen (I : SimpleKCycleInput) {r : ℕ} {i : ℕ}
    (hi : i < I.numCycles) :
    (Data.init I.encode : Data r).mem (5 + i) = I.graph.cycleLen ⟨i, hi⟩ := by
  have hi' : i < I.graph.numCycles := hi
  have h5 : 5 + i = (4 + i) + 1 := by omega
  rw [h5, Data.init_mem_succ]
  simp only [encode, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append]
  have hidx : 4 + i = i + 4 := by omega
  rw [hidx]
  simp [hi']

end SimpleKCycleInput

/-! ### Word RAM Register Layout -/

private abbrev rK : Fin 16 := 0
private abbrev rFlag : Fin 16 := 1
private abbrev rM : Fin 16 := 2
private abbrev rD : Fin 16 := 3
private abbrev rI : Fin 16 := 4
/-- Output register (`5 : Fin 16`) holding the schedule address or broadcast time `t_A(u,G)`. -/
abbrev rOut : Fin 16 := 5
private abbrev rPtr : Fin 16 := 6
private abbrev rOne : Fin 16 := 7
private abbrev rZero : Fin 16 := 8
private abbrev rTwo : Fin 16 := 9
private abbrev rFive : Fin 16 := 10
private abbrev rT1 : Fin 16 := 11
private abbrev rT2 : Fin 16 := 12
private abbrev rT3 : Fin 16 := 13
private abbrev rT4 : Fin 16 := 14
private abbrev rKm1 : Fin 16 := 15

/-! ### Program 1: Linear-Time Word RAM Computation of the Full `Algorithm 1` Schedule -/

/-- Setup phase of `simpleKCycleScheduleCode`: loads `[k, isCycle, m, p]`, computes
`d = dist(u, v_c)` and `k - 1` in `O(1)` instructions, writes the length header `2k` at address
`out = 5 + k`, and initializes the loop pointer and counter. -/
def scheduleSetupCode : Code .standard 16 :=
  ram[
    rOne ← #1;
    rZero ← #0;
    rTwo ← #2;
    rFive ← #5;
    rK ← *rOne;
    rFlag ← *rTwo;
    rT1 ← #3;
    rM ← *rT1;
    rT1 ← #4;
    rT2 ← *rT1;
    if rFlag = rZero then [
      rD ← #0
    ] else [
      rT1 ← rFive + rM;
      rT3 ← *rT1;
      rT1 ← rT2 + rOne;
      rT2 ← rT3 - rT2;
      if rT1 < rT2 then [
        rD ← rT1
      ] else [
        rD ← rT2
      ]
    ];
    rT4 ← rD + rK;
    rKm1 ← rK - rOne;
    rOut ← rFive + rK;
    rT1 ← rK + rK;
    *rOut ← rT1;
    rPtr ← rOut + rOne;
    rI ← #0
  ]

/-- Loop body of `simpleKCycleScheduleCode`: reads `l_i = mem (5 + i)`, emits `(firstCall_i,
secondCall_i)` for cycle `i` (suppressing the second call to `0` when no uninformed vertices
remain at the candidate second call time) in `O(1)` instructions, and advances `rPtr` by `2`
and `rI` by `1`. -/
def scheduleBodyCode : Code .standard 16 :=
  ram[
    rT2 ← rFive + rI;
    rT3 ← *rT2;
    if rFlag = rZero then [
      rT1 ← rI + rOne;
      if rK < rT3 then [
        rT2 ← rT4 + rT1
      ] else [
        rT2 ← #0
      ]
    ] else [
      if rI < rM then [
        rT2 ← rD + rI;
        rT1 ← rT2 + rOne;
        if rKm1 < rT3 then [
          rT2 ← rT4 + rI
        ] else [
          rT2 ← #0
        ]
      ] else [
        if rI = rM then [
          rT1 ← #0;
          rT2 ← rT3 - rD;
          rT3 ← rT4 + rM;
          rT3 ← rT3 - rTwo;
          if rT3 < rT2 then [
            rT2 ← rT4 + rI
          ] else [
            rT2 ← #0
          ]
        ] else [
          rT1 ← rD + rI;
          if rK < rT3 then [
            rT2 ← rT4 + rI
          ] else [
            rT2 ← #0
          ]
        ]
      ]
    ];
    *rPtr ← rT1;
    rPtr ← rPtr + rOne;
    *rPtr ← rT2;
    rPtr ← rPtr + rOne;
    rI ← rI + rOne
  ]

/-- Structured standard-basis Word RAM program implementing `Algorithm 1` (`SIMPLE-K-CYCLE`):
outputs the complete `2k`-word broadcast call schedule at memory address `rOut = 5 + k` in
`O(k) ⊆ O(n)` instructions, suppressing redundant second calls to `0`. -/
def simpleKCycleScheduleCode : Code .standard 16 :=
  Code.seq scheduleSetupCode (Code.loop (.lt rI rK) scheduleBodyCode)

/-- Compiled flat Word RAM program for `simpleKCycleScheduleCode`, halting with address `rOut`. -/
def simpleKCycleScheduleProgram : Program .standard 16 :=
  simpleKCycleScheduleCode.program rOut

/-- Loop invariant for `simpleKCycleScheduleCode` after emitting the first `j` cycle schedules. -/
private structure ScheduleInv (I : SimpleKCycleInput) (j : ℕ) (y : Data 16) : Prop where
  hK : y.regs rK = I.numCycles
  hFlag : y.regs rFlag = I.isCycleFlag
  hM : y.regs rM = I.originCycleIdx
  hD : y.regs rD = I.originDist
  hDK : y.regs rT4 = I.originDist + I.numCycles
  hKm1 : y.regs rKm1 = I.numCycles - 1
  hOut : y.regs rOut = 5 + I.numCycles
  hPtr : y.regs rPtr = 5 + I.numCycles + 1 + 2 * j
  hOne : y.regs rOne = 1
  hZero : y.regs rZero = 0
  hTwo : y.regs rTwo = 2
  hFive : y.regs rFive = 5
  hI : y.regs rI = j
  hHeader : y.mem (5 + I.numCycles) = 2 * I.numCycles
  hPrefix : ∀ idx < 2 * j, y.mem (5 + I.numCycles + 1 + idx) = I.scheduleWords.getD idx 0
  hInputMem : ∀ idx < I.numCycles, y.mem (5 + idx) = (Data.init I.encode : Data 16).mem (5 + idx)

private theorem exec_scheduleSetup (I : SimpleKCycleInput) {w : ℕ} (hw : I.FitsWidth w) :
    ∃ y, ExecWithin w scheduleSetupCode (.init I.encode) y 29 ∧ ScheduleInv I 0 y := by
  have hfit : Fits w (4 * I.maxCoord + 16) := hw
  have hmem := I.init_mem_header (r := 16)
  have hmc : I.maxCoord = I.numCycles + I.maxCycleLen := rfl
  have hk_pos : 1 ≤ I.numCycles := I.graph.numCycles_pos
  rcases horig : I.originator with _ | ⟨m, p⟩
  · have hflag : I.isCycleFlag = 0 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hm0 : I.originCycleIdx = 0 := by simp [SimpleKCycleInput.originCycleIdx, horig]
    have hp0 : I.originPos = 0 := by simp [SimpleKCycleInput.originPos, horig]
    have hd0 : I.originDist = 0 := by simp [SimpleKCycleInput.originDist, horig]
    apply WP.exists_execWithin
    dsimp [scheduleSetupCode]
    wram_exec [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm0, hp0]
    constructor <;>
      first
      | (intro idx hidx; omega)
      | (intro idx hidx
         simp only [Data.set_mem, Data.write_mem]
         exact Function.update_of_ne (by omega) _ _)
      | (wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm0, hp0, hd0]; done)
      | (wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm0, hp0, hd0]; omega)
  · have hflag : I.isCycleFlag = 1 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hm_eq : I.originCycleIdx = m.val := by simp [SimpleKCycleInput.originCycleIdx, horig]
    have hp_eq : I.originPos = p.val := by simp [SimpleKCycleInput.originPos, horig]
    have hd_eq : I.originDist = min (p.val + 1) (I.graph.cycleLen m - p.val) := by
      simp [SimpleKCycleInput.originDist, horig]
    have hmlt : m.val < I.numCycles := m.isLt
    have hlm_mem : (Data.init I.encode : Data 16).mem (5 + m.val) = I.graph.cycleLen m :=
      I.init_mem_cycleLen hmlt
    have hlm_le : I.graph.cycleLen m ≤ I.maxCycleLen := I.cycleLen_le_maxCycleLen m
    have hplt : p.val < I.graph.cycleLen m := p.isLt
    by_cases hmin : p.val + 1 < I.graph.cycleLen m - p.val
    · have hd_val : I.originDist = p.val + 1 := by rw [hd_eq]; exact min_eq_left (le_of_lt hmin)
      apply WP.exists_execWithin
      dsimp [scheduleSetupCode]
      wram_exec [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem]
      constructor <;>
        first
        | (intro idx hidx; omega)
        | (intro idx hidx
           simp only [Data.set_mem, Data.write_mem]
           exact Function.update_of_ne (by omega) _ _)
        | (wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem,
            hd_val]; done)
        | (wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem,
            hd_val]; omega)
    · have hd_val : I.originDist = I.graph.cycleLen m - p.val := by
        rw [hd_eq]; exact min_eq_right (Nat.not_lt.mp hmin)
      apply WP.exists_execWithin
      dsimp [scheduleSetupCode]
      wram_exec [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem]
      constructor <;>
        first
        | (intro idx hidx; omega)
        | (intro idx hidx
           simp only [Data.set_mem, Data.write_mem]
           exact Function.update_of_ne (by omega) _ _)
        | (wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem,
            hd_val]; done)
        | (wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem,
            hd_val]; omega)

private theorem exec_scheduleBody (I : SimpleKCycleInput) {w : ℕ} (hw : I.FitsWidth w)
    {j : ℕ} {y : Data 16} (hinv : ScheduleInv I j y) (hj : j < I.numCycles) :
    ∃ z, ExecWithin w scheduleBodyCode y z 20 ∧
      ScheduleInv I (j + 1) z ∧ z.regs rI = j + 1 := by
  have hfit : Fits w (4 * I.maxCoord + 16) := hw
  have hmc : I.maxCoord = I.numCycles + I.maxCycleLen := rfl
  have hk_pos : 1 ≤ I.numCycles := I.graph.numCycles_pos
  have hd_le : I.originDist ≤ I.maxCycleLen := by
    rcases horig : I.originator with _ | ⟨m, p⟩
    · simp [SimpleKCycleInput.originDist, horig]
    · simp only [SimpleKCycleInput.originDist, horig]
      have hlm := I.cycleLen_le_maxCycleLen m
      omega
  have hlj_mem : y.mem (5 + j) = I.graph.cycleLen ⟨j, hj⟩ :=
    (hinv.hInputMem j hj).trans (I.init_mem_cycleLen hj)
  have hlj_le : I.graph.cycleLen ⟨j, hj⟩ ≤ I.maxCycleLen := I.cycleLen_le_maxCycleLen ⟨j, hj⟩
  have hpair := I.getD_scheduleWords hj
  have hmem_step : ∀ (t1 t2 : ℕ),
      t1 = I.scheduleWords.getD (2 * j) 0 →
      t2 = I.scheduleWords.getD (2 * j + 1) 0 →
      let m' := Function.update (Function.update y.mem (5 + I.numCycles + 1 + 2 * j) t1)
          (5 + I.numCycles + 1 + 2 * j + 1) t2
      m' (5 + I.numCycles) = 2 * I.numCycles ∧
        (∀ idx < 2 * (j + 1), m' (5 + I.numCycles + 1 + idx) = I.scheduleWords.getD idx 0) ∧
        (∀ idx < I.numCycles, m' (5 + idx) = (Data.init I.encode : Data 16).mem (5 + idx)) := by
    intro t1 t2 ht1 ht2 m'
    refine ⟨?_, ?_, ?_⟩
    · simp only [m']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hinv.hHeader
    · intro idx hidx
      simp only [m']
      by_cases h2 : idx = 2 * j + 1
      · subst h2
        have heq : 5 + I.numCycles + 1 + (2 * j + 1) = 5 + I.numCycles + 1 + 2 * j + 1 := by omega
        rw [heq, Function.update_self, ht2]
      · rw [Function.update_of_ne (by omega)]
        by_cases h1 : idx = 2 * j
        · subst h1
          rw [Function.update_self, ht1]
        · rw [Function.update_of_ne (by omega)]
          exact hinv.hPrefix idx (by omega)
    · intro idx hidx
      simp only [m']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hinv.hInputMem idx hidx
  rcases horig : I.originator with _ | ⟨m, p⟩
  · have hflag : I.isCycleFlag = 0 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hd0 : I.originDist = 0 := by simp [SimpleKCycleInput.originDist, horig]
    have ht1 : j + 1 = I.scheduleWords.getD (2 * j) 0 := by
      rw [hpair.1]
      simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig]
      rfl
    by_cases hgt : I.numCycles < I.graph.cycleLen ⟨j, hj⟩
    · have ht2 : I.originDist + I.numCycles + (j + 1) = I.scheduleWords.getD (2 * j + 1) 0 := by
        rw [hpair.2, hd0]
        have hgt' : I.graph.numCycles < I.graph.cycleLen ⟨j, hj⟩ := hgt
        simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig,
          simpleKCycleCenterCallsExact_snd_of_gt hgt', Option.getD_some]
        dsimp only [SimpleKCycleInput.numCycles]
        omega
      have hms := hmem_step (j + 1) (I.originDist + I.numCycles + (j + 1)) ht1 ht2
      apply WP.exists_execWithin
      dsimp [scheduleBodyCode]
      wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut, hinv.hPtr,
        hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem, hgt]
      wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut, hinv.hPtr,
        hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem]
      constructor <;>
        first
        | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
            hflag, hlj_mem]; done)
        | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
            hflag, hlj_mem]; omega)
        | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
        | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)
    · have ht2 : 0 = I.scheduleWords.getD (2 * j + 1) 0 := by
        rw [hpair.2]
        have hle' : I.graph.cycleLen ⟨j, hj⟩ ≤ I.graph.numCycles := by
          change ¬ I.graph.numCycles < I.graph.cycleLen ⟨j, hj⟩ at hgt
          omega
        simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig,
          simpleKCycleCenterCallsExact_snd_of_le hle']
        rfl
      have hms := hmem_step (j + 1) 0 ht1 ht2
      apply WP.exists_execWithin
      dsimp [scheduleBodyCode]
      wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut, hinv.hPtr,
        hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem, hgt]
      wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut, hinv.hPtr,
        hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem]
      constructor <;>
        first
        | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
            hflag, hlj_mem]; done)
        | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
            hflag, hlj_mem]; omega)
        | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
        | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)
  · have hflag : I.isCycleFlag = 1 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hm_eq : I.originCycleIdx = m.val := by simp [SimpleKCycleInput.originCycleIdx, horig]
    have hd_eq : I.originDist = min (p.val + 1) (I.graph.cycleLen m - p.val) := by
      simp [SimpleKCycleInput.originDist, horig]
    have hd_le_lm : I.originDist ≤ I.graph.cycleLen m := by
      rw [hd_eq]; have := p.isLt; omega
    by_cases hjm : j < m.val
    · have ht1 : I.originDist + j + 1 = I.scheduleWords.getD (2 * j) 0 := by
        rw [hpair.1, hd_eq]
        simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig,
          simpleKCycleCycleCallsExact_of_lt hjm]
        rfl
      by_cases hgt : I.numCycles - 1 < I.graph.cycleLen ⟨j, hj⟩
      · have ht2 : I.originDist + I.numCycles + j = I.scheduleWords.getD (2 * j + 1) 0 := by
          rw [hpair.2, hd_eq]
          simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig,
            simpleKCycleCycleCallsExact_of_lt hjm]
          dsimp only [SimpleKCycleInput.numCycles] at hgt ⊢
          simp [hgt]
        have hms := hmem_step (I.originDist + j + 1) (I.originDist + I.numCycles + j) ht1 ht2
        apply WP.exists_execWithin
        dsimp [scheduleBodyCode]
        wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
          hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
          hgt]
        wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
          hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
        constructor <;>
          first
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
              hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
              hflag, hm_eq, hlj_mem]; done)
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
              hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
              hflag, hm_eq, hlj_mem]; omega)
          | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
          | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)
      · have ht2 : 0 = I.scheduleWords.getD (2 * j + 1) 0 := by
          rw [hpair.2]
          simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig,
            simpleKCycleCycleCallsExact_of_lt hjm]
          dsimp only [SimpleKCycleInput.numCycles] at hgt ⊢
          simp [hgt]
        have hms := hmem_step (I.originDist + j + 1) 0 ht1 ht2
        apply WP.exists_execWithin
        dsimp [scheduleBodyCode]
        wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
          hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
          hgt]
        wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
          hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
        constructor <;>
          first
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
              hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
              hflag, hm_eq, hlj_mem]; done)
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
              hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
              hflag, hm_eq, hlj_mem]; omega)
          | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
          | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)
    · by_cases heq : j = m.val
      · have hd_pos : 1 ≤ I.originDist := by
          rw [hd_eq]; have := p.isLt; omega
        have ht1 : 0 = I.scheduleWords.getD (2 * j) 0 := by
          rw [hpair.1]
          simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig]
          simp only [heq, simpleKCycleCycleCallsExact_of_eq, Option.getD_none]
        by_cases hgt :
            I.originDist + I.numCycles + m.val - 2 < I.graph.cycleLen ⟨j, hj⟩ - I.originDist
        · have ht2 : I.originDist + I.numCycles + j = I.scheduleWords.getD (2 * j + 1) 0 := by
            rw [hpair.2]
            simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj),
              horig]
            simp only [heq, simpleKCycleCycleCallsExact_of_eq]
            simp only [← heq, ← hd_eq, SimpleKCycleInput.numCycles] at hgt ⊢
            simp [hgt]
          have hms := hmem_step 0 (I.originDist + I.numCycles + j) ht1 ht2
          apply WP.exists_execWithin
          dsimp [scheduleBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem, hgt]
          wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem]
          constructor <;>
            first
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; done)
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; omega)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)
        · have ht2 : 0 = I.scheduleWords.getD (2 * j + 1) 0 := by
            rw [hpair.2]
            simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj),
              horig]
            simp only [heq, simpleKCycleCycleCallsExact_of_eq]
            simp only [← heq, ← hd_eq, SimpleKCycleInput.numCycles] at hgt ⊢
            simp [hgt]
          have hms := hmem_step 0 0 ht1 ht2
          apply WP.exists_execWithin
          dsimp [scheduleBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem, hgt]
          wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem]
          constructor <;>
            first
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; done)
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; omega)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)
      · have hgt_m : m.val < j := by omega
        have ht1 : I.originDist + j = I.scheduleWords.getD (2 * j) 0 := by
          rw [hpair.1, hd_eq]
          simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj), horig,
            simpleKCycleCycleCallsExact_of_gt hgt_m]
          rfl
        by_cases hgt : I.numCycles < I.graph.cycleLen ⟨j, hj⟩
        · have ht2 : I.originDist + I.numCycles + j = I.scheduleWords.getD (2 * j + 1) 0 := by
            rw [hpair.2, hd_eq]
            simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj),
              horig, simpleKCycleCycleCallsExact_of_gt hgt_m]
            dsimp only [SimpleKCycleInput.numCycles] at hgt ⊢
            simp [hgt]
          have hms := hmem_step (I.originDist + j) (I.originDist + I.numCycles + j) ht1 ht2
          apply WP.exists_execWithin
          dsimp [scheduleBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem, hgt]
          wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem]
          constructor <;>
            first
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; done)
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; omega)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)
        · have ht2 : 0 = I.scheduleWords.getD (2 * j + 1) 0 := by
            rw [hpair.2]
            simp only [SimpleKCycleInput.cycleCallPair, dite_eq_left_of_eq_true (eq_true hj),
              horig, simpleKCycleCycleCallsExact_of_gt hgt_m]
            dsimp only [SimpleKCycleInput.numCycles] at hgt ⊢
            simp [hgt]
          have hms := hmem_step (I.originDist + j) 0 ht1 ht2
          apply WP.exists_execWithin
          dsimp [scheduleBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem, hgt]
          wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
            hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq,
            hlj_mem]
          constructor <;>
            first
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; done)
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hDK, hinv.hKm1, hinv.hOut,
                hinv.hPtr, hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hinv.hHeader,
                hflag, hm_eq, hlj_mem]; omega)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.1 idx hidx)
            | (intro idx hidx; simp only [Data.set_mem, Data.write_mem]; exact hms.2.2 idx hidx)

/-- Structured Word RAM execution theorem for `simpleKCycleScheduleCode`: computes the full
`2k`-word `Algorithm 1` broadcast schedule (with suppressed second calls encoded as `0`) in at
most `22 * k + 31` instructions. -/
theorem exec_simpleKCycleScheduleCode (I : SimpleKCycleInput) {w : ℕ} (hw : I.FitsWidth w) :
    ∃ y, ExecWithin w simpleKCycleScheduleCode (.init I.encode) y (22 * I.numCycles + 31) ∧
      outputList y.mem (y.regs rOut) = I.scheduleWords ∧
      Fits w (y.regs rOut + I.scheduleWords.length) := by
  obtain ⟨y0, he0, hinv0⟩ := exec_scheduleSetup I hw
  obtain ⟨yf, hef, hinvf, _⟩ := ExecWithin.loop_count
    (index := rI) (limit := rK) (body := scheduleBodyCode) (N := I.numCycles) (T := 20)
    (ScheduleInv I)
    (fun y h ↦ h.hK)
    (fun y h hlt ↦ by
      have hyi := h.hI
      obtain ⟨z, hz, hinvz, hzi⟩ := exec_scheduleBody I hw h hlt
      exact ⟨z, hz, hinvz, hzi⟩)
    (by rw [hinv0.hI]; exact Nat.zero_le _)
    (by rw [hinv0.hI]; exact hinv0)
  rw [hinv0.hI, Nat.sub_zero] at hef
  refine ⟨yf, (he0.seq hef).mono (by omega), ?_, ?_⟩
  · rw [outputList_eq_iff, hinvf.hOut, I.length_scheduleWords]
    refine ⟨hinvf.hHeader, fun idx ↦ ?_⟩
    have hlt : idx.val < 2 * I.numCycles := lt_of_lt_of_eq idx.isLt I.length_scheduleWords
    have hmem := hinvf.hPrefix idx.val hlt
    rw [SimpleKCycleInput.getD_eq_getElem_of_lt idx.isLt] at hmem
    exact hmem
  · rw [hinvf.hOut, I.length_scheduleWords]
    exact hw.of_le (by dsimp only [SimpleKCycleInput.maxCoord]; omega)

/-- `simpleKCycleScheduleProgram` computes the full `Algorithm 1` schedule in at most
`22 * k + 32` instructions at every `FitsWidth` word size. -/
theorem simpleKCycleSchedule_computesListInTime :
    simpleKCycleScheduleProgram.ComputesListInTime (fun _ ↦ SimpleKCycleInput.encode)
      (fun I _ ↦ 22 * I.numCycles + 32) SimpleKCycleInput.FitsWidth
      SimpleKCycleInput.scheduleWords :=
  simpleKCycleScheduleCode.computesListInTime_program rOut fun I _ hw _ ↦
    exec_simpleKCycleScheduleCode I hw

/-- Uniform Word RAM polynomial-time computation of the full `Algorithm 1` broadcast schedule
under the transdichotomous word-size assumption `w ≥ logWidth 3 n`. -/
theorem simpleKCycleSchedule_uniformComputableListInPolyTime :
    UniformComputableListInPolyTime .standard SimpleKCycleInput.scheduleWords
      (fun _ ↦ SimpleKCycleInput.encode) SimpleKCycleInput.numVertices := by
  refine ⟨fun n ↦ 22 * n + 32, by fun_prop, 3, by omega, 16, simpleKCycleScheduleProgram, ?_,
    SimpleKCycleInput.inputAdmissible_logWidth⟩
  exact simpleKCycleSchedule_computesListInTime.mono
    (fun I _ ↦ by dsimp only; have := I.numCycles_lt_numVertices; omega)
    (fun I _ hw ↦ I.fitsWidth_of_logWidth_le hw)

/-! ### Program 2: Linear-Time Word RAM Computation of `t_A(u, G)` -/

/-- Setup phase of `simpleKCycleTimeCode`: loads `[k, isCycle, m, p]`, computes `d = dist(u, v_c)`
and `k - 1` in `O(1)` instructions, and initializes `rOut = 0` (running maximum) and `rI = 0`. -/
def timeSetupCode : Code .standard 16 :=
  ram[
    rOne ← #1;
    rZero ← #0;
    rTwo ← #2;
    rFive ← #5;
    rK ← *rOne;
    rFlag ← *rTwo;
    rT1 ← #3;
    rM ← *rT1;
    rT1 ← #4;
    rT2 ← *rT1;
    if rFlag = rZero then [
      rD ← #0
    ] else [
      rT1 ← rFive + rM;
      rT3 ← *rT1;
      rT1 ← rT2 + rOne;
      rT2 ← rT3 - rT2;
      if rT1 < rT2 then [
        rD ← rT1
      ] else [
        rD ← rT2
      ]
    ];
    rKm1 ← rK - rOne;
    rOut ← #0;
    rI ← #0
  ]

/-- Loop body of `simpleKCycleTimeCode`: reads `l_i = mem (5 + i)`, computes the exact completion
time of cycle `i` under `SIMPLE-K-CYCLE`, updates `rOut ← max rOut t_i`, and increments `rI`. -/
def timeBodyCode : Code .standard 16 :=
  ram[
    rT2 ← rFive + rI;
    rPtr ← *rT2;
    if rFlag = rZero then [
      if rK < rPtr then [
        rT2 ← rPtr - rK;
        rT2 ← rT2 + rOne;
        rT2 ← rT2 / rTwo;
        rT3 ← rK + rI;
        rT1 ← rT3 + rT2
      ] else [
        rT1 ← rI + rPtr
      ]
    ] else [
      if rI < rM then [
        if rKm1 < rPtr then [
          rT2 ← rPtr - rKm1;
          rT2 ← rT2 + rOne;
          rT2 ← rT2 / rTwo;
          rT3 ← rD + rKm1;
          rT3 ← rT3 + rI;
          rT1 ← rT3 + rT2
        ] else [
          rT3 ← rD + rI;
          rT1 ← rT3 + rPtr
        ]
      ] else [
        if rI = rM then [
          rT4 ← rPtr - rD;
          rT2 ← rD + rK;
          rT2 ← rT2 + rM;
          rT2 ← rT2 - rTwo;
          if rT2 < rT4 then [
            rT3 ← rT4 - rT2;
            rT3 ← rT3 + rOne;
            rT3 ← rT3 / rTwo;
            rT2 ← rD + rKm1;
            rT2 ← rT2 + rM;
            rT1 ← rT2 + rT3
          ] else [
            rT1 ← rOne + rT4
          ]
        ] else [
          if rK < rPtr then [
            rT2 ← rPtr - rK;
            rT2 ← rT2 + rOne;
            rT2 ← rT2 / rTwo;
            rT3 ← rD + rKm1;
            rT3 ← rT3 + rI;
            rT1 ← rT3 + rT2
          ] else [
            rT3 ← rD + rI;
            rT3 ← rT3 - rOne;
            rT1 ← rT3 + rPtr
          ]
        ]
      ]
    ];
    if rOut < rT1 then [
      rOut ← rT1
    ] else [
      rOut ← rOut
    ];
    rI ← rI + rOne
  ]

/-- Structured standard-basis Word RAM program computing the exact broadcast time `t_A(u, G)` of
`SIMPLE-K-CYCLE` in `O(k) ⊆ O(n)` instructions, leaving `t_A(u, G)` in register `rOut`. -/
def simpleKCycleTimeCode : Code .standard 16 :=
  Code.seq timeSetupCode (Code.loop (.lt rI rK) timeBodyCode)

/-- Compiled flat Word RAM program for `simpleKCycleTimeCode`. -/
def simpleKCycleTimeProgram : Program .standard 16 :=
  simpleKCycleTimeCode.program rOut

/-- Per-cycle completion time for `0`-indexed cycle `i` of instance `I`. -/
private def cycleFinishAt (I : SimpleKCycleInput) (i : ℕ) : ℕ :=
  match I.originator with
  | .center =>
      if h : i < I.graph.numCycles then
        cycleFinishCenter I.graph.numCycles i (I.graph.cycleLen ⟨i, h⟩)
      else 0
  | .cycle m p =>
      if h : i < I.graph.numCycles then
        let d := min (p.val + 1) (I.graph.cycleLen m - p.val)
        cycleFinishFromCycle I.graph.numCycles d m.val i (I.graph.cycleLen ⟨i, h⟩)
      else 0

/-- Running maximum of `cycleFinishAt I i` over `0 ≤ i < j`. -/
private def bestPrefix (I : SimpleKCycleInput) : ℕ → ℕ
  | 0 => 0
  | j + 1 => max (bestPrefix I j) (cycleFinishAt I j)

private theorem bestPrefix_le_broadcastTimeResult (I : SimpleKCycleInput) :
    ∀ j ≤ I.numCycles, bestPrefix I j ≤ I.broadcastTimeResult := by
  intro j
  induction j with
  | zero => intro _; exact Nat.zero_le _
  | succ j ih =>
    intro hj
    simp only [bestPrefix]
    refine max_le (ih (by omega)) ?_
    have hjlt : j < I.graph.numCycles := hj
    rcases horig : I.originator with _ | ⟨m, p⟩
    · simp only [cycleFinishAt, horig, hjlt, ↓reduceDIte, SimpleKCycleInput.broadcastTimeResult,
        simpleKCycleTime_center]
      exact cycleFinishCenter_le_simpleKCycleTimeCenter I.graph ⟨j, hjlt⟩
    · simp only [cycleFinishAt, horig, hjlt, ↓reduceDIte, SimpleKCycleInput.broadcastTimeResult,
        simpleKCycleTime_cycle]
      exact cycleFinishFromCycle_le_simpleKCycleTimeCycle I.graph m p ⟨j, hjlt⟩

private theorem cycleFinishAt_le_bestPrefix (I : SimpleKCycleInput) :
    ∀ {j i : ℕ}, i < j → cycleFinishAt I i ≤ bestPrefix I j := by
  intro j
  induction j with
  | zero => intro _ h; omega
  | succ j ih =>
    intro i hi
    simp only [bestPrefix]
    by_cases hlt : i < j
    · exact le_trans (ih hlt) (le_max_left _ _)
    · have heq : i = j := by omega
      subst heq
      exact le_max_right _ _

private theorem bestPrefix_eq_broadcastTimeResult (I : SimpleKCycleInput) :
    bestPrefix I I.numCycles = I.broadcastTimeResult := by
  apply le_antisymm (bestPrefix_le_broadcastTimeResult I I.numCycles le_rfl)
  rcases horig : I.originator with _ | ⟨m, p⟩
  · simp only [SimpleKCycleInput.broadcastTimeResult, horig, simpleKCycleTime_center]
    refine simpleKCycleTimeCenter_le fun i ↦ ?_
    have h := cycleFinishAt_le_bestPrefix I i.isLt
    simpa only [cycleFinishAt, horig, i.isLt, ↓reduceDIte, Fin.eta,
      SimpleKCycleInput.numCycles] using h
  · simp only [SimpleKCycleInput.broadcastTimeResult, horig, simpleKCycleTime_cycle]
    refine simpleKCycleTimeCycle_le fun i ↦ ?_
    have h := cycleFinishAt_le_bestPrefix I i.isLt
    simpa only [cycleFinishAt, horig, i.isLt, ↓reduceDIte, Fin.eta,
      SimpleKCycleInput.numCycles] using h

/-- Loop invariant for `simpleKCycleTimeCode` after processing the first `j` cycles. -/
private structure TimeInv (I : SimpleKCycleInput) (j : ℕ) (y : Data 16) : Prop where
  hK : y.regs rK = I.numCycles
  hFlag : y.regs rFlag = I.isCycleFlag
  hM : y.regs rM = I.originCycleIdx
  hD : y.regs rD = I.originDist
  hKm1 : y.regs rKm1 = I.numCycles - 1
  hOut : y.regs rOut = bestPrefix I j
  hOne : y.regs rOne = 1
  hZero : y.regs rZero = 0
  hTwo : y.regs rTwo = 2
  hFive : y.regs rFive = 5
  hI : y.regs rI = j
  hMem : y.mem = (Data.init I.encode : Data 16).mem

private theorem exec_timeSetup (I : SimpleKCycleInput) {w : ℕ} (hw : I.FitsWidth w) :
    ∃ y, ExecWithin w timeSetupCode (.init I.encode) y 26 ∧ TimeInv I 0 y := by
  have hfit : Fits w (4 * I.maxCoord + 16) := hw
  have hmem := I.init_mem_header (r := 16)
  have hmc : I.maxCoord = I.numCycles + I.maxCycleLen := rfl
  rcases horig : I.originator with _ | ⟨m, p⟩
  · have hflag : I.isCycleFlag = 0 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hm0 : I.originCycleIdx = 0 := by simp [SimpleKCycleInput.originCycleIdx, horig]
    have hp0 : I.originPos = 0 := by simp [SimpleKCycleInput.originPos, horig]
    have hd0 : I.originDist = 0 := by simp [SimpleKCycleInput.originDist, horig]
    apply WP.exists_execWithin
    dsimp [timeSetupCode]
    wram_exec [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm0, hp0]
    constructor <;>
      wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm0, hp0, hd0, bestPrefix]
  · have hflag : I.isCycleFlag = 1 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hm_eq : I.originCycleIdx = m.val := by simp [SimpleKCycleInput.originCycleIdx, horig]
    have hp_eq : I.originPos = p.val := by simp [SimpleKCycleInput.originPos, horig]
    have hd_eq : I.originDist = min (p.val + 1) (I.graph.cycleLen m - p.val) := by
      simp [SimpleKCycleInput.originDist, horig]
    have hmlt : m.val < I.numCycles := m.isLt
    have hlm_mem : (Data.init I.encode : Data 16).mem (5 + m.val) = I.graph.cycleLen m :=
      I.init_mem_cycleLen hmlt
    have hlm_le : I.graph.cycleLen m ≤ I.maxCycleLen := I.cycleLen_le_maxCycleLen m
    have hplt : p.val < I.graph.cycleLen m := p.isLt
    by_cases hmin : p.val + 1 < I.graph.cycleLen m - p.val
    · have hd_val : I.originDist = p.val + 1 := by rw [hd_eq]; exact min_eq_left (le_of_lt hmin)
      apply WP.exists_execWithin
      dsimp [timeSetupCode]
      wram_exec [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem]
      constructor <;>
        wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem,
          hd_val, bestPrefix]
    · have hd_val : I.originDist = I.graph.cycleLen m - p.val := by
        rw [hd_eq]; exact min_eq_right (Nat.not_lt.mp hmin)
      apply WP.exists_execWithin
      dsimp [timeSetupCode]
      wram_exec [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem]
      constructor <;>
        wram_simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, hflag, hm_eq, hp_eq, hlm_mem,
          hd_val, bestPrefix]

private theorem exec_timeBody (I : SimpleKCycleInput) {w : ℕ} (hw : I.FitsWidth w)
    {j : ℕ} {y : Data 16} (hinv : TimeInv I j y) (hj : j < I.numCycles) :
    ∃ z, ExecWithin w timeBodyCode y z 28 ∧ TimeInv I (j + 1) z ∧ z.regs rI = j + 1 := by
  have hfit : Fits w (4 * I.maxCoord + 16) := hw
  have hmc : I.maxCoord = I.numCycles + I.maxCycleLen := rfl
  have hk_pos : 1 ≤ I.numCycles := I.graph.numCycles_pos
  have hlj_mem : y.mem (5 + j) = I.graph.cycleLen ⟨j, hj⟩ := by
    rw [hinv.hMem]; exact I.init_mem_cycleLen hj
  have hlj_le : I.graph.cycleLen ⟨j, hj⟩ ≤ I.maxCycleLen := I.cycleLen_le_maxCycleLen ⟨j, hj⟩
  have hj' : j < I.graph.numCycles := hj
  rcases horig : I.originator with _ | ⟨m, p⟩
  · have hflag : I.isCycleFlag = 0 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hfin : cycleFinishAt I j =
        cycleFinishCenter I.numCycles j (I.graph.cycleLen ⟨j, hj⟩) := by
      simp [cycleFinishAt, horig, hj', SimpleKCycleInput.numCycles]
    by_cases hgt : I.numCycles < I.graph.cycleLen ⟨j, hj⟩
    · have hfin_val : cycleFinishAt I j =
          I.numCycles + j + (I.graph.cycleLen ⟨j, hj⟩ - I.numCycles + 1) / 2 := by
        rw [hfin, cycleFinishCenter_of_gt hgt]
      apply WP.exists_execWithin
      dsimp [timeBodyCode]
      wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
        hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem] <;>
      · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
          hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem]
        constructor <;>
          first
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem, hinv.hMem,
              bestPrefix, hfin_val]; done)
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem, hinv.hMem,
              bestPrefix, hfin_val]; omega)
    · have hfin_val : cycleFinishAt I j = j + I.graph.cycleLen ⟨j, hj⟩ := by
        rw [hfin, cycleFinishCenter_of_le (by omega)]
      apply WP.exists_execWithin
      dsimp [timeBodyCode]
      wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
        hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem] <;>
      · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
          hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem]
        constructor <;>
          first
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem, hinv.hMem,
              bestPrefix, hfin_val]; done)
          | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hlj_mem, hinv.hMem,
              bestPrefix, hfin_val]; omega)
  · have hflag : I.isCycleFlag = 1 := by simp [SimpleKCycleInput.isCycleFlag, horig]
    have hm_eq : I.originCycleIdx = m.val := by simp [SimpleKCycleInput.originCycleIdx, horig]
    have hd_eq : I.originDist = min (p.val + 1) (I.graph.cycleLen m - p.val) := by
      simp [SimpleKCycleInput.originDist, horig]
    have hd_le : I.originDist ≤ I.maxCycleLen := by
      rw [hd_eq]; have := I.cycleLen_le_maxCycleLen m; omega
    have hmlt : m.val < I.numCycles := m.isLt
    have hfin : cycleFinishAt I j =
        cycleFinishFromCycle I.numCycles I.originDist m.val j (I.graph.cycleLen ⟨j, hj⟩) := by
      simp [cycleFinishAt, horig, hj', hd_eq, SimpleKCycleInput.numCycles]
    by_cases hjm : j < m.val
    · have hfin_b : cycleFinishAt I j =
          cycleFinishBefore I.numCycles I.originDist j (I.graph.cycleLen ⟨j, hj⟩) := by
        rw [hfin, cycleFinishFromCycle_of_lt hjm]
      by_cases hgt : I.numCycles - 1 < I.graph.cycleLen ⟨j, hj⟩
      · have hfin_val : cycleFinishAt I j = I.originDist + (I.numCycles - 1) + j +
            (I.graph.cycleLen ⟨j, hj⟩ - (I.numCycles - 1) + 1) / 2 := by
          rw [hfin_b, cycleFinishBefore_of_gt hgt]; omega
        apply WP.exists_execWithin
        dsimp [timeBodyCode]
        wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
          hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem] <;>
        · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
            hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
          constructor <;>
            first
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                hinv.hMem, bestPrefix, hfin_val]; done)
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                hinv.hMem, bestPrefix, hfin_val]; omega)
      · have hfin_val : cycleFinishAt I j = I.originDist + j + I.graph.cycleLen ⟨j, hj⟩ := by
          rw [hfin_b, cycleFinishBefore_of_le (by omega)]
        apply WP.exists_execWithin
        dsimp [timeBodyCode]
        wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
          hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem] <;>
        · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
            hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
          constructor <;>
            first
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                hinv.hMem, bestPrefix, hfin_val]; done)
            | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                hinv.hMem, bestPrefix, hfin_val]; omega)
    · by_cases heq : j = m.val
      · have hfin_o : cycleFinishAt I j =
            cycleFinishOrigin I.numCycles I.originDist m.val (I.graph.cycleLen ⟨j, hj⟩) := by
          calc cycleFinishAt I j
              = cycleFinishFromCycle I.numCycles I.originDist m.val j (I.graph.cycleLen ⟨j, hj⟩) :=
                hfin
            _ = cycleFinishOrigin I.numCycles I.originDist m.val (I.graph.cycleLen ⟨j, hj⟩) := by
                generalize I.graph.cycleLen ⟨j, hj⟩ = l
                rw [heq]
                exact cycleFinishFromCycle_of_eq _ _ _ _
        by_cases hgt :
            I.originDist + I.numCycles + m.val - 2 < I.graph.cycleLen ⟨j, hj⟩ - I.originDist
        · have hfin_val : cycleFinishAt I j = I.originDist + (I.numCycles - 1) + m.val +
              (I.graph.cycleLen ⟨j, hj⟩ - I.originDist -
                (I.originDist + I.numCycles + m.val - 2) + 1) / 2 := by
            rw [hfin_o, cycleFinishOrigin_of_gt hgt]; omega
          apply WP.exists_execWithin
          dsimp [timeBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
            hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem] <;>
          · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
            constructor <;>
              first
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; done)
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; omega)
        · have hfin_val : cycleFinishAt I j = 1 + (I.graph.cycleLen ⟨j, hj⟩ - I.originDist) := by
            rw [hfin_o, cycleFinishOrigin_of_le (by omega)]
          apply WP.exists_execWithin
          dsimp [timeBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
            hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem] <;>
          · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
            constructor <;>
              first
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; done)
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; omega)
      · have hgt_m : m.val < j := by omega
        have hfin_a : cycleFinishAt I j =
            cycleFinishAfter I.numCycles I.originDist j (I.graph.cycleLen ⟨j, hj⟩) := by
          rw [hfin, cycleFinishFromCycle_of_gt hgt_m]
        by_cases hgt : I.numCycles < I.graph.cycleLen ⟨j, hj⟩
        · have hfin_val : cycleFinishAt I j = I.originDist + (I.numCycles - 1) + j +
              (I.graph.cycleLen ⟨j, hj⟩ - I.numCycles + 1) / 2 := by
            rw [hfin_a, cycleFinishAfter_of_gt hgt]; omega
          apply WP.exists_execWithin
          dsimp [timeBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
            hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem] <;>
          · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
            constructor <;>
              first
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; done)
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; omega)
        · have hfin_val : cycleFinishAt I j =
              I.originDist + j - 1 + I.graph.cycleLen ⟨j, hj⟩ := by
            rw [hfin_a, cycleFinishAfter_of_le (by omega)]
          apply WP.exists_execWithin
          dsimp [timeBodyCode]
          wram_exec [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
            hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem] <;>
          · wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
              hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem]
            constructor <;>
              first
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; done)
              | (wram_simp [hinv.hK, hinv.hFlag, hinv.hM, hinv.hD, hinv.hKm1, hinv.hOut,
                  hinv.hOne, hinv.hZero, hinv.hTwo, hinv.hFive, hinv.hI, hflag, hm_eq, hlj_mem,
                  hinv.hMem, bestPrefix, hfin_val]; omega)

/-- Structured Word RAM execution theorem for `simpleKCycleTimeCode`: computes `t_A(u, G)` in at
most `30 * k + 28` instructions. -/
theorem exec_simpleKCycleTimeCode (I : SimpleKCycleInput) {w : ℕ} (hw : I.FitsWidth w) :
    ∃ y, ExecWithin w simpleKCycleTimeCode (.init I.encode) y (30 * I.numCycles + 28) ∧
      y.regs rOut = I.broadcastTimeResult := by
  obtain ⟨y0, he0, hinv0⟩ := exec_timeSetup I hw
  obtain ⟨yf, hef, hinvf, _⟩ := ExecWithin.loop_count
    (index := rI) (limit := rK) (body := timeBodyCode) (N := I.numCycles) (T := 28)
    (TimeInv I)
    (fun y h ↦ h.hK)
    (fun y h hlt ↦ by
      obtain ⟨z, hz, hinvz, hzi⟩ := exec_timeBody I hw h hlt
      exact ⟨z, hz, hinvz, hzi⟩)
    (by rw [hinv0.hI]; exact Nat.zero_le _)
    (by rw [hinv0.hI]; exact hinv0)
  rw [hinv0.hI, Nat.sub_zero] at hef
  refine ⟨yf, (he0.seq hef).mono (by omega), ?_⟩
  rw [hinvf.hOut, bestPrefix_eq_broadcastTimeResult]

/-- `simpleKCycleTimeProgram` computes `t_A(u, G)` in at most `30 * k + 29` instructions at every
`FitsWidth` word size. -/
theorem simpleKCycleTime_computesInTime :
    simpleKCycleTimeProgram.ComputesInTime (fun _ ↦ SimpleKCycleInput.encode)
      (fun I _ ↦ 30 * I.numCycles + 29) SimpleKCycleInput.FitsWidth
      SimpleKCycleInput.broadcastTimeResult :=
  simpleKCycleTimeCode.computesInTime_program rOut fun I _ hw _ ↦
    exec_simpleKCycleTimeCode I hw

/-- Uniform standard-basis Word RAM computability of `t_A(u, G)` in `30 * k + 29` instructions. -/
theorem simpleKCycleTime_uniformComputableInTime :
    UniformComputableInTime .standard SimpleKCycleInput.broadcastTimeResult
      (fun _ ↦ SimpleKCycleInput.encode) (fun I _ ↦ 30 * I.numCycles + 29)
      SimpleKCycleInput.FitsWidth :=
  ⟨16, simpleKCycleTimeProgram, simpleKCycleTime_computesInTime,
    SimpleKCycleInput.inputAdmissible_fitsWidth⟩

/-- Uniform `O(k)` Word RAM running time for `SIMPLE-K-CYCLE` in the number `k` of cycles
(at every transdichotomous word size `w ≥ logWidth 3 n`). -/
theorem simpleKCycleTime_uniformComputableInO_numCycles :
    UniformComputableInO .standard SimpleKCycleInput.broadcastTimeResult
      (fun _ ↦ SimpleKCycleInput.encode) SimpleKCycleInput.numCycles (fun k _ ↦ k)
      (fun I w ↦ logWidth 3 I.numVertices ≤ w) := by
  refine ⟨fun I _ ↦ 30 * I.numCycles + 29, ?_, 59, 1, by omega, fun I _ hk _ ↦ by dsimp only; omega⟩
  exact simpleKCycleTime_uniformComputableInTime.mono (fun _ _ ↦ le_rfl)
    (fun I _ hw ↦ I.fitsWidth_of_logWidth_le hw) SimpleKCycleInput.inputAdmissible_logWidth

/-- **Linear-Time Word RAM Complexity (`O(n)`)** (Abstract & Section 3, `arXiv:2509.26426`):
`SIMPLE-K-CYCLE` runs in uniform `O(n)` standard-basis Word RAM time in the number of vertices
`n = |V(G_k)|` at every transdichotomous word size `w ≥ logWidth 3 n`. -/
theorem simpleKCycleTime_uniformComputableInO_numVertices :
    UniformComputableInO .standard SimpleKCycleInput.broadcastTimeResult
      (fun _ ↦ SimpleKCycleInput.encode) SimpleKCycleInput.numVertices (fun n _ ↦ n)
      (fun I w ↦ logWidth 3 I.numVertices ≤ w) := by
  refine ⟨fun I _ ↦ 30 * I.numCycles + 29, ?_, 59, 1, by omega, fun I _ hn _ ↦ ?_⟩
  · exact simpleKCycleTime_uniformComputableInTime.mono (fun _ _ ↦ le_rfl)
      (fun I _ hw ↦ I.fitsWidth_of_logWidth_le hw) SimpleKCycleInput.inputAdmissible_logWidth
  · dsimp only; have := I.numCycles_lt_numVertices; omega

/-- Uniform Word RAM polynomial-time computability of `t_A(u, G)` under `w ≥ logWidth 3 n`. -/
theorem simpleKCycleTime_uniformComputableInPolyTime :
    UniformComputableInPolyTime .standard SimpleKCycleInput.broadcastTimeResult
      (fun _ ↦ SimpleKCycleInput.encode) SimpleKCycleInput.numVertices := by
  refine UniformComputableInPolyTime.of_program simpleKCycleTimeProgram
    (T := fun n ↦ 30 * n + 29) (by fun_prop) 3 (by omega)
    SimpleKCycleInput.inputAdmissible_logWidth ?_
  exact simpleKCycleTime_computesInTime.mono
    (fun I _ ↦ by have := I.numCycles_lt_numVertices; omega)
    (fun I _ hw ↦ I.fitsWidth_of_logWidth_le hw)

/-- **Combined Linear-Time `(1.5 - ε)`-Approximation Theorem** (`arXiv:2509.26426`, Abstract,
`Theorem 1`, `Theorem 2`, Section 3 Complexity Analysis): on every `k`-cycle graph `G_k` and every
originator `u ∈ V(G_k)`, `SIMPLE-K-CYCLE` constructs a valid broadcast scheme achieving
`t_A(u, G_k) / b(u, G_k) ≤ 3/2 - 1 / (2 * b(u, G_k)) < 3/2`, while both the full `2k`-word
call schedule and `t_A(u, G_k)` are uniformly computable on the standard-basis Word RAM in `O(k)`
and linear `O(n)` time (`w ≥ logWidth 3 n`). -/
theorem simpleKCycle_linear_time_approx :
    (∀ (K : KCycleGraph) (u : KCycleVertex K),
      Nonempty (BroadcastScheme K.toSimpleGraph u (simpleKCycleTime K u)) ∧
      (simpleKCycleTime K u : ℝ) / (broadcastTime K.toSimpleGraph u : ℝ) ≤
        (3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph u : ℝ)) ∧
      (simpleKCycleTime K u : ℝ) / (broadcastTime K.toSimpleGraph u : ℝ) < (3 : ℝ) / 2) ∧
    UniformComputableInO .standard SimpleKCycleInput.broadcastTimeResult
      (fun _ ↦ SimpleKCycleInput.encode) SimpleKCycleInput.numCycles (fun k _ ↦ k)
      (fun I w ↦ logWidth 3 I.numVertices ≤ w) ∧
    UniformComputableInO .standard SimpleKCycleInput.broadcastTimeResult
      (fun _ ↦ SimpleKCycleInput.encode) SimpleKCycleInput.numVertices (fun n _ ↦ n)
      (fun I w ↦ logWidth 3 I.numVertices ≤ w) ∧
    UniformComputableListInPolyTime .standard SimpleKCycleInput.scheduleWords
      (fun _ ↦ SimpleKCycleInput.encode) SimpleKCycleInput.numVertices :=
  ⟨fun K u ↦ ⟨simpleKCycle_exists_scheme K u, (simpleKCycle_approx_ratio K u).1,
      (simpleKCycle_approx_ratio K u).2⟩,
    simpleKCycleTime_uniformComputableInO_numCycles,
    simpleKCycleTime_uniformComputableInO_numVertices,
    simpleKCycleSchedule_uniformComputableListInPolyTime⟩

end Papers.arxiv_2509_26426

end
