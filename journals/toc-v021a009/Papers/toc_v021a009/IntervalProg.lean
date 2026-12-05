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
public import Papers.toc_v021a009.BinaryConversion
public import Papers.toc_v021a009.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Interval-Labeled Regular Binary Programs

This module introduces `IntervalProg n`, a straight-line binary semigroup program over
`semigroupBinarySig` whose gates combine strictly adjacent disjoint intervals `[a, m]` and
`[m + 1, b]`. Every wire evaluates to its exact formal range word over every semigroup `S`, and
every internal gate has `0/1` path multiplicity from every input, yielding regular binary DAG
circuits via `IntervalProg.toDAG`. It also provides timed (`TimeM ℕ`) prefix and suffix builders
`IntervalProg.buildPrefixes` and `IntervalProg.buildSuffixes`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits Cslib.Algorithms.Lean

/-! ## Interval-Labeled Regular Binary Programs -/

/-- Path count from input `j : Fin n` to wire `w : Wire n k` inside a binary semigroup `Program`. -/
def progWirePathCount {n : ℕ} :
    ∀ {k : ℕ}, Program semigroupBinarySig n k → Fin n → Wire n k → ℕ
  | _, _, j, .input i => if i = j then 1 else 0
  | 0, .empty, _, .gate g => g.elim0
  | k + 1, .gate p l, j, .gate g =>
    if h : g.val < k then
      progWirePathCount p j (.gate ⟨g.val, h⟩)
    else
      match l with
      | ⟨.mul, wires⟩ => progWirePathCount p j (wires 0) + progWirePathCount p j (wires 1)

theorem progWirePathCount_input {n k : ℕ} (p : Program semigroupBinarySig n k) (j i : Fin n) :
    progWirePathCount p j (.input i) = if i = j then 1 else 0 := by
  cases p <;> rfl

theorem progWirePathCount_gate_castSucc {n k : ℕ} (p : Program semigroupBinarySig n k)
    (l : Line semigroupBinarySig n k) (j : Fin n) (w : Wire n k) :
    progWirePathCount (p.gate l) j w.castSucc = progWirePathCount p j w := by
  cases w with
  | input i =>
    rw [Wire.castSucc, progWirePathCount_input, progWirePathCount_input]
  | gate g =>
    rw [Wire.castSucc, progWirePathCount]
    simp only [Fin.val_castSucc, g.isLt, ↓reduceDIte]

theorem progWirePathCount_gate_last {n k : ℕ} (p : Program semigroupBinarySig n k)
    (wires : Fin 2 → Wire n k) (j : Fin n) :
    progWirePathCount (p.gate ⟨.mul, wires⟩) j (.gate (Fin.last k)) =
      progWirePathCount p j (wires 0) + progWirePathCount p j (wires 1) := by
  rw [progWirePathCount]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- Homomorphism property of `Program.trace`: evaluating in any semigroup `S` is
`FreeSemigroup.lift` applied to the universal evaluation in `FreeSemigroup (Fin n)`. -/
theorem program_trace_lift {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) :
    ∀ {k : ℕ} (p : Program semigroupBinarySig n k) (w : Wire n k),
      FreeSemigroup.lift x
        (p.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w) =
      p.trace (binSemigroupInterp S) x w
  | _, .empty, .input j => FreeSemigroup.lift_of x j
  | _, .empty, .gate g => g.elim0
  | k + 1, .gate p l, .input j => FreeSemigroup.lift_of x j
  | k + 1, .gate p l, .gate g => by
    refine Fin.lastCases ?_ ?_ g
    · rw [Program.trace_gate_last, Program.trace_gate_last]
      cases l with
      | mk op wires =>
        cases op
        change FreeSemigroup.lift x
          (p.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of (wires 0) *
           p.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of (wires 1)) =
          p.trace (binSemigroupInterp S) x (wires 0) * p.trace (binSemigroupInterp S) x (wires 1)
        rw [map_mul, program_trace_lift x p (wires 0), program_trace_lift x p (wires 1)]
    · intro g'
      change FreeSemigroup.lift x
          ((p.gate l).trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of
            (Wire.gate g').castSucc) =
          (p.gate l).trace (binSemigroupInterp S) x (Wire.gate g').castSucc
      rw [Program.trace_gate_castSucc p l _ _ (.gate g'),
          Program.trace_gate_castSucc p l _ _ (.gate g')]
      exact program_trace_lift x p (.gate g')

/-- A straight-line binary semigroup program whose gates compute contiguous ranges by combining
strictly adjacent disjoint intervals. -/
structure IntervalProg (n : ℕ) where
  /-- Number of binary gates in the program. -/
  size : ℕ
  /-- Underlying `Cslib.Circuits.Program`. -/
  program : Program semigroupBinarySig n size
  /-- Range computed by each internal gate. -/
  gateRange : Fin size → Range n
  /-- Every gate evaluates to its exact formal range word in `FreeSemigroup (Fin n)`. -/
  eval_gate_word : ∀ g : Fin size,
    program.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of (.gate g) =
      (gateRange g).word
  /-- Path multiplicity from input `j` to internal gate `g` is `1` iff `j ∈ gateRange g`. -/
  path_gate : ∀ (g : Fin size) (j : Fin n),
    progWirePathCount program j (.gate g) =
      if (gateRange g).left ≤ j ∧ j ≤ (gateRange g).right then 1 else 0

namespace IntervalProg

/-- Range computed by any wire (input or internal gate) of an `IntervalProg`. -/
def wireRange {n : ℕ} (ip : IntervalProg n) : Wire n ip.size → Range n
  | .input j => Range.singleton j
  | .gate g => ip.gateRange g

theorem wireRange_input {n : ℕ} (ip : IntervalProg n) (j : Fin n) :
    ip.wireRange (.input j) = Range.singleton j := by
  simp only [wireRange]

theorem wireRange_gate {n : ℕ} (ip : IntervalProg n) (g : Fin ip.size) :
    ip.wireRange (.gate g) = ip.gateRange g := by
  simp only [wireRange]

theorem eval_wire_word {n : ℕ} (ip : IntervalProg n) (w : Wire n ip.size) :
    ip.program.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w =
      (ip.wireRange w).word := by
  cases w with
  | input j =>
    have h1 := Range.eval_singleton (S := FreeSemigroup (Fin n)) FreeSemigroup.of j
    rw [Range.eval_eq] at h1
    have hid :
        (FreeSemigroup.lift FreeSemigroup.of : FreeSemigroup (Fin n) →ₙ* FreeSemigroup (Fin n)) =
          MulHom.id (FreeSemigroup (Fin n)) :=
      FreeSemigroup.hom_ext (funext fun k ↦ FreeSemigroup.lift_of FreeSemigroup.of k)
    rw [hid] at h1
    exact h1.symm
  | gate g => exact ip.eval_gate_word g

theorem eval_wire {S : Type*} [Semigroup S] {n : ℕ} (ip : IntervalProg n) (x : Fin n → S)
    (w : Wire n ip.size) :
    ip.program.trace (binSemigroupInterp S) x w = (ip.wireRange w).eval x := by
  rw [← program_trace_lift x ip.program w, ip.eval_wire_word w, Range.eval_eq]

theorem path_wire {n : ℕ} (ip : IntervalProg n) (w : Wire n ip.size) (j : Fin n) :
    progWirePathCount ip.program j w =
      if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0 := by
  cases w with
  | input k =>
    rw [progWirePathCount_input, wireRange_input]
    change (if k = j then 1 else 0) = if k ≤ j ∧ j ≤ k then 1 else 0
    by_cases h : k = j
    · subst h; simp
    · have hnot : ¬ (k ≤ j ∧ j ≤ k) := fun ⟨h1, h2⟩ ↦ h (le_antisymm h1 h2)
      simp [h, hnot]
  | gate g =>
    rw [wireRange_gate]
    exact ip.path_gate g j

/-- Empty interval program (0 gates). -/
def empty (n : ℕ) : IntervalProg n where
  size := 0
  program := .empty
  gateRange := fun g ↦ g.elim0
  eval_gate_word := fun g ↦ g.elim0
  path_gate := fun g _ ↦ g.elim0

theorem size_empty (n : ℕ) : (empty n).size = 0 := by
  simp only [empty]

/-- Append a single binary gate combining two strictly adjacent wires `w₁` and `w₂`. -/
@[expose] def addGate {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val) :
    IntervalProg n where
  size := ip.size + 1
  program := ip.program.gate ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
  gateRange := Fin.lastCases
    ⟨(ip.wireRange w₁).left, (ip.wireRange w₂).right, by
      have h1 := (ip.wireRange w₁).le
      have h2 := (ip.wireRange w₂).le
      change (ip.wireRange w₁).left.val ≤ (ip.wireRange w₂).right.val
      change (ip.wireRange w₁).left.val ≤ (ip.wireRange w₁).right.val at h1
      change (ip.wireRange w₂).left.val ≤ (ip.wireRange w₂).right.val at h2
      omega⟩
    ip.gateRange
  eval_gate_word := fun g ↦ by
    refine Fin.lastCases ?_ ?_ g
    · simp only [Fin.lastCases_last, Program.trace_gate_last]
      change ip.program.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w₁ *
          ip.program.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w₂ = _
      rw [ip.eval_wire_word w₁, ip.eval_wire_word w₂]
      exact Range.word_append_adjacent (ip.wireRange w₁) (ip.wireRange w₂) _ rfl rfl hadj
    · intro g'
      simp only [Fin.lastCases_castSucc]
      have htr := Program.trace_gate_castSucc ip.program
        ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩
        (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of (.gate g')
      exact htr.trans (ip.eval_gate_word g')
  path_gate := fun g j ↦ by
    refine Fin.lastCases ?_ ?_ g
    · simp only [Fin.lastCases_last]
      rw [progWirePathCount_gate_last]
      change progWirePathCount ip.program j w₁ + progWirePathCount ip.program j w₂ = _
      rw [ip.path_wire w₁ j, ip.path_wire w₂ j]
      have h1 := (ip.wireRange w₁).le
      have h2 := (ip.wireRange w₂).le
      change (if (ip.wireRange w₁).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w₁).right.val
          then 1 else 0) +
        (if (ip.wireRange w₂).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w₂).right.val
          then 1 else 0) =
        if (ip.wireRange w₁).left.val ≤ j.val ∧ j.val ≤ (ip.wireRange w₂).right.val
        then 1 else 0
      split_ifs <;> omega
    · intro g'
      simp only [Fin.lastCases_castSucc]
      have hcs := progWirePathCount_gate_castSucc ip.program
        ⟨.mul, fun i ↦ if i.val = 0 then w₁ else w₂⟩ j (.gate g')
      exact hcs.trans (ip.path_gate g' j)

theorem size_addGate {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val) :
    (ip.addGate w₁ w₂ hadj).size = ip.size + 1 := by
  simp only [addGate]

/-- Wire produced by the newly added gate in `ip.addGate`. -/
def lastWire {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val) :
    Wire n (ip.addGate w₁ w₂ hadj).size :=
  .gate (Fin.last ip.size)

theorem wireRange_addGate_castSucc {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val)
    (w : Wire n ip.size) :
    (ip.addGate w₁ w₂ hadj).wireRange w.castSucc = ip.wireRange w := by
  cases w with
  | input j => rfl
  | gate g =>
    change (ip.addGate w₁ w₂ hadj).gateRange g.castSucc = ip.gateRange g
    simp [addGate]

theorem wireRange_lastWire {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val) :
    ((ip.addGate w₁ w₂ hadj).wireRange (ip.lastWire w₁ w₂ hadj)).left = (ip.wireRange w₁).left ∧
    ((ip.addGate w₁ w₂ hadj).wireRange (ip.lastWire w₁ w₂ hadj)).right =
      (ip.wireRange w₂).right := by
  constructor <;> simp [addGate, lastWire, wireRange]

/-- An extension of `ip` preserves all previously computed ranges along a wire embedding. -/
@[expose] def Extends {n : ℕ} (ip ip' : IntervalProg n) : Prop :=
  ∃ f : Wire n ip.size → Wire n ip'.size, ∀ w, ip'.wireRange (f w) = ip.wireRange w

theorem extends_refl {n : ℕ} (ip : IntervalProg n) : ip.Extends ip :=
  ⟨id, fun _ ↦ rfl⟩

theorem extends_trans {n : ℕ} {ip₁ ip₂ ip₃ : IntervalProg n}
    (h₁ : ip₁.Extends ip₂) (h₂ : ip₂.Extends ip₃) : ip₁.Extends ip₃ :=
  let ⟨f, hf⟩ := h₁
  let ⟨g, hg⟩ := h₂
  ⟨g ∘ f, fun w ↦ (hg (f w)).trans (hf w)⟩

theorem extends_addGate {n : ℕ} (ip : IntervalProg n) (w₁ w₂ : Wire n ip.size)
    (hadj : (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val) :
    ip.Extends (ip.addGate w₁ w₂ hadj) :=
  ⟨Wire.castSucc, wireRange_addGate_castSucc ip w₁ w₂ hadj⟩

/-- Predicate stating that a range `q` is already realized by some wire of `ip`. -/
@[expose] def HasRange {n : ℕ} (ip : IntervalProg n) (q : Range n) : Prop :=
  ∃ w : Wire n ip.size, ip.wireRange w = q

theorem hasRange_singleton {n : ℕ} (ip : IntervalProg n) (j : Fin n) :
    ip.HasRange (Range.singleton j) :=
  ⟨.input j, rfl⟩

theorem HasRange.mono {n : ℕ} {ip ip' : IntervalProg n} (hext : ip.Extends ip')
    {q : Range n} (hq : ip.HasRange q) : ip'.HasRange q :=
  let ⟨f, hf⟩ := hext
  let ⟨w, hw⟩ := hq
  ⟨f w, (hf w).trans hw⟩

/-- Predicate stating that a range `q` is either already a wire of `ip`, or the product of two
strictly adjacent wires of `ip` (i.e. computable using at most one additional binary gate). -/
@[expose] def AnswerableInOneGate {n : ℕ} (ip : IntervalProg n) (q : Range n) : Prop :=
  ip.HasRange q ∨
    ∃ w₁ w₂ : Wire n ip.size,
      (ip.wireRange w₁).left = q.left ∧
      (ip.wireRange w₂).right = q.right ∧
      (ip.wireRange w₁).right.val + 1 = (ip.wireRange w₂).left.val

theorem AnswerableInOneGate.mono {n : ℕ} {ip ip' : IntervalProg n} (hext : ip.Extends ip')
    {q : Range n} (hq : ip.AnswerableInOneGate q) : ip'.AnswerableInOneGate q := by
  rcases hq with h | ⟨w₁, w₂, h1, h2, h3⟩
  · exact Or.inl (h.mono hext)
  · obtain ⟨f, hf⟩ := hext
    exact Or.inr ⟨f w₁, f w₂, by rw [hf, h1], by rw [hf, h2], by rw [hf, hf, h3]⟩

/-! ### Timed Prefix and Suffix Builders -/

/-- Carrier pairing an updated `IntervalProg n` with a wire computing an exact target range `q`. -/
structure ProgWithWire (n : ℕ) (q : Range n) where
  /-- Updated interval program. -/
  prog : IntervalProg n
  /-- Wire inside `prog` computing `q`. -/
  wire : Wire n prog.size
  /-- Soundness witness that `wire` computes `q`. -/
  range_eq : prog.wireRange wire = q

/-- Build all prefixes `[lo, lo], [lo, lo + 1], ..., [lo, lo + d]` on top of `ip` in `d` binary
gates and `d` ticks of `TimeM ℕ`. -/
def buildPrefixes {n : ℕ} (lo : Fin n) :
    (d : ℕ) → (hd : lo.val + d < n) → IntervalProg n →
      TimeM ℕ (ProgWithWire n ⟨lo, ⟨lo.val + d, hd⟩, Nat.le_add_right _ _⟩)
  | 0, hd, ip =>
    pure ⟨ip, .input lo, by
      ext
      · rfl
      · change lo.val = lo.val + 0; omega⟩
  | d + 1, hd, ip => do
    let prev ← buildPrefixes lo d (by omega) ip
    TimeM.tick 1
    let next : Fin n := ⟨lo.val + (d + 1), hd⟩
    have hadj :
        (prev.prog.wireRange prev.wire).right.val + 1 =
          (prev.prog.wireRange (.input next)).left.val := by
      rw [prev.range_eq, wireRange_input]
      change lo.val + d + 1 = lo.val + (d + 1)
      omega
    let ip' := prev.prog.addGate prev.wire (.input next) hadj
    let w' := prev.prog.lastWire prev.wire (.input next) hadj
    pure ⟨ip', w', by
      have hw := prev.prog.wireRange_lastWire prev.wire (.input next) hadj
      ext
      · rw [hw.1, prev.range_eq]
      · rw [hw.2, wireRange_input]; rfl⟩

theorem buildPrefixes_size {n : ℕ} (lo : Fin n) :
    ∀ (d : ℕ) (hd : lo.val + d < n) (ip : IntervalProg n),
      (buildPrefixes lo d hd ip).ret.prog.size = ip.size + d
  | 0, _, ip => by simp [buildPrefixes]
  | d + 1, hd, ip => by
    simp only [buildPrefixes, TimeM.ret_bind, TimeM.ret_pure, size_addGate]
    rw [buildPrefixes_size lo d (by omega) ip]
    omega

theorem buildPrefixes_time {n : ℕ} (lo : Fin n) :
    ∀ (d : ℕ) (hd : lo.val + d < n) (ip : IntervalProg n),
      (buildPrefixes lo d hd ip).time = d
  | 0, _, ip => by simp [buildPrefixes]
  | d + 1, hd, ip => by
    simp only [buildPrefixes, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [buildPrefixes_time lo d (by omega) ip]

theorem buildPrefixes_extends {n : ℕ} (lo : Fin n) :
    ∀ (d : ℕ) (hd : lo.val + d < n) (ip : IntervalProg n),
      ip.Extends (buildPrefixes lo d hd ip).ret.prog
  | 0, _, ip => extends_refl ip
  | d + 1, hd, ip => by
    simp only [buildPrefixes, TimeM.ret_bind, TimeM.ret_pure]
    exact extends_trans (buildPrefixes_extends lo d (by omega) ip) (extends_addGate _ _ _ _)

theorem buildPrefixes_hasRange {n : ℕ} (lo : Fin n) :
    ∀ (d : ℕ) (hd : lo.val + d < n) (ip : IntervalProg n) (r : Fin n)
      (hlo : lo ≤ r) (_hr : r.val ≤ lo.val + d),
      (buildPrefixes lo d hd ip).ret.prog.HasRange ⟨lo, r, hlo⟩
  | 0, hd, ip, r, hlo, hr => by
    have hreq : r = lo := Fin.ext (by change lo.val ≤ r.val at hlo; omega)
    subst hreq
    exact hasRange_singleton ip r
  | d + 1, hd, ip, r, hlo, hr => by
    by_cases hlast : r.val = lo.val + (d + 1)
    · refine ⟨(buildPrefixes lo (d + 1) hd ip).ret.wire, ?_⟩
      rw [(buildPrefixes lo (d + 1) hd ip).ret.range_eq]
      ext
      · rfl
      · exact hlast.symm
    · have hr' : r.val ≤ lo.val + d := by omega
      have hprev := buildPrefixes_hasRange lo d (by omega) ip r hlo hr'
      simp only [buildPrefixes, TimeM.ret_bind, TimeM.ret_pure]
      exact hprev.mono (extends_addGate _ _ _ _)

/-- Build all suffixes `[hi - d, hi], ..., [hi, hi]` on top of `ip` in `d` binary gates and
`d` ticks of `TimeM ℕ`. -/
def buildSuffixes {n : ℕ} (hi : Fin n) :
    (d : ℕ) → (hd : d ≤ hi.val) → IntervalProg n →
      TimeM ℕ (ProgWithWire n ⟨⟨hi.val - d, by omega⟩, hi, by
        change hi.val - d ≤ hi.val; omega⟩)
  | 0, hd, ip =>
    pure ⟨ip, .input hi, by
      ext
      · change hi.val = hi.val - 0; omega
      · rfl⟩
  | d + 1, hd, ip => do
    let prev ← buildSuffixes hi d (by omega) ip
    TimeM.tick 1
    let prevIdx : Fin n := ⟨hi.val - (d + 1), by omega⟩
    have hadj :
        (prev.prog.wireRange (.input prevIdx)).right.val + 1 =
          (prev.prog.wireRange prev.wire).left.val := by
      rw [prev.range_eq, wireRange_input]
      change hi.val - (d + 1) + 1 = hi.val - d
      omega
    let ip' := prev.prog.addGate (.input prevIdx) prev.wire hadj
    let w' := prev.prog.lastWire (.input prevIdx) prev.wire hadj
    pure ⟨ip', w', by
      have hw := prev.prog.wireRange_lastWire (.input prevIdx) prev.wire hadj
      ext
      · rw [hw.1, wireRange_input]; rfl
      · rw [hw.2, prev.range_eq]⟩

theorem buildSuffixes_size {n : ℕ} (hi : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (ip : IntervalProg n),
      (buildSuffixes hi d hd ip).ret.prog.size = ip.size + d
  | 0, _, ip => by simp [buildSuffixes]
  | d + 1, hd, ip => by
    simp only [buildSuffixes, TimeM.ret_bind, TimeM.ret_pure, size_addGate]
    rw [buildSuffixes_size hi d (by omega) ip]
    omega

theorem buildSuffixes_time {n : ℕ} (hi : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (ip : IntervalProg n),
      (buildSuffixes hi d hd ip).time = d
  | 0, _, ip => by simp [buildSuffixes]
  | d + 1, hd, ip => by
    simp only [buildSuffixes, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [buildSuffixes_time hi d (by omega) ip]

theorem buildSuffixes_extends {n : ℕ} (hi : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (ip : IntervalProg n),
      ip.Extends (buildSuffixes hi d hd ip).ret.prog
  | 0, _, ip => extends_refl ip
  | d + 1, hd, ip => by
    simp only [buildSuffixes, TimeM.ret_bind, TimeM.ret_pure]
    exact extends_trans (buildSuffixes_extends hi d (by omega) ip) (extends_addGate _ _ _ _)

theorem buildSuffixes_hasRange {n : ℕ} (hi : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ hi.val) (ip : IntervalProg n) (l : Fin n)
      (_hl : hi.val - d ≤ l.val) (hhi : l ≤ hi),
      (buildSuffixes hi d hd ip).ret.prog.HasRange ⟨l, hi, hhi⟩
  | 0, hd, ip, l, hl, hhi => by
    have hleq : l = hi := Fin.ext (by change l.val ≤ hi.val at hhi; omega)
    subst hleq
    exact hasRange_singleton ip l
  | d + 1, hd, ip, l, hl, hhi => by
    by_cases hlast : l.val = hi.val - (d + 1)
    · refine ⟨(buildSuffixes hi (d + 1) hd ip).ret.wire, ?_⟩
      rw [(buildSuffixes hi (d + 1) hd ip).ret.range_eq]
      ext
      · exact hlast.symm
      · rfl
    · have hl' : hi.val - d ≤ l.val := by omega
      have hprev := buildSuffixes_hasRange hi d (by omega) ip l hl' hhi
      simp only [buildSuffixes, TimeM.ret_bind, TimeM.ret_pure]
      exact hprev.mono (extends_addGate _ _ _ _)

/-! ### Converting an `IntervalProg` + Output Wire Lists to a `SemigroupDAGCircuit` -/

/-- Build a `SemigroupDAGCircuit n m` whose internal gates are the binary gates of `ip` and whose
output `i` combines a nonempty list of wires `outWires i` of `ip`. -/
@[expose] def toDAG {n m : ℕ} (ip : IntervalProg n) (outWires : Fin m → List (Wire n ip.size))
    (hne : ∀ i, outWires i ≠ []) : SemigroupDAGCircuit n m where
  numInternal := ip.size
  gateInputs := SemigroupDAGCircuit.progGateInputs ip.program
  gateInputs_ne_nil := fun g h ↦ by
    have hl := SemigroupDAGCircuit.progGateInputs_length ip.program g
    rw [h] at hl
    cases hl
  outInputs := fun i ↦ (outWires i).map SemigroupDAGCircuit.progWireToSum
  outInputs_ne_nil := fun i ↦ by simpa using hne i

theorem wireSize_toDAG {n m : ℕ} (ip : IntervalProg n) (outWires : Fin m → List (Wire n ip.size))
    (hne : ∀ i, outWires i ≠ []) :
    (ip.toDAG outWires hne).wireSize = 2 * ip.size + ∑ i : Fin m, (outWires i).length := by
  rw [SemigroupDAGCircuit.wireSize_eq]
  change (∑ g : Fin ip.size, (SemigroupDAGCircuit.progGateInputs ip.program g).length) +
      (∑ i : Fin m, ((outWires i).map SemigroupDAGCircuit.progWireToSum).length) = _
  simp only [SemigroupDAGCircuit.progGateInputs_length, List.length_map, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem isBinary_toDAG {n m : ℕ} (ip : IntervalProg n) (outWires : Fin m → List (Wire n ip.size))
    (hne : ∀ i, outWires i ≠ []) (hb : ∀ i, (outWires i).length ≤ 2) :
    (ip.toDAG outWires hne).IsBinary := by
  refine ⟨fun g ↦ ?_, fun i ↦ ?_⟩
  · exact le_of_eq (SemigroupDAGCircuit.progGateInputs_length ip.program g)
  · simpa [toDAG] using hb i

private theorem progGateInputs_pathCount_eq {n : ℕ} (j : Fin n) :
    ∀ {k : ℕ} (p : Program semigroupBinarySig n k) (r : ℕ) (hr : r < k),
      ((SemigroupDAGCircuit.progGateInputs p ⟨r, hr⟩).map fun w ↦
        match w with
        | .inl j' => if j' = j then 1 else 0
        | .inr q => progWirePathCount p j (.gate ⟨q.val, lt_trans q.isLt hr⟩)).sum =
      progWirePathCount p j (.gate ⟨r, hr⟩)
  | 0, .empty, _, hr => by omega
  | k + 1, .gate p l, r, hr => by
    by_cases hlt : r < k
    · have hgi := SemigroupDAGCircuit.progGateInputs_gate_lt p l r hlt
      have hpw : progWirePathCount (p.gate l) j (.gate ⟨r, hr⟩) =
          progWirePathCount p j (.gate ⟨r, hlt⟩) :=
        progWirePathCount_gate_castSucc p l j (.gate ⟨r, hlt⟩)
      rw [hgi, hpw, ← progGateInputs_pathCount_eq j p r hlt]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr q =>
        exact progWirePathCount_gate_castSucc p l j (.gate ⟨q.val, lt_trans q.isLt hlt⟩)
    · have heq : r = k := by omega
      subst heq
      cases l with
      | mk op wires =>
        cases op
        have hgi : SemigroupDAGCircuit.progGateInputs (p.gate ⟨.mul, wires⟩) ⟨r, hr⟩ =
            [SemigroupDAGCircuit.progWireToSum (wires 0),
             SemigroupDAGCircuit.progWireToSum (wires 1)] :=
          SemigroupDAGCircuit.progGateInputs_gate_last p wires
        rw [hgi, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
          List.sum_nil, add_zero]
        have hlast : progWirePathCount (p.gate ⟨.mul, wires⟩) j (.gate ⟨r, hr⟩) =
            progWirePathCount p j (wires 0) + progWirePathCount p j (wires 1) :=
          progWirePathCount_gate_last p wires j
        rw [hlast]
        refine congrArg₂ (· + ·) ?_ ?_
        · cases hw0 : wires 0 with
          | input i => exact (progWirePathCount_input p j i).symm
          | gate q => exact progWirePathCount_gate_castSucc p ⟨.mul, wires⟩ j (.gate q)
        · cases hw1 : wires 1 with
          | input i => exact (progWirePathCount_input p j i).symm
          | gate q => exact progWirePathCount_gate_castSucc p ⟨.mul, wires⟩ j (.gate q)

theorem internalPathCount_toDAG {n m : ℕ} (ip : IntervalProg n)
    (outWires : Fin m → List (Wire n ip.size)) (hne : ∀ i, outWires i ≠ [])
    (g : Fin (ip.toDAG outWires hne).numInternal) (j : Fin n) :
    (ip.toDAG outWires hne).internalPathCount j g.val g.isLt =
      if (ip.gateRange g).left ≤ j ∧ j ≤ (ip.gateRange g).right then 1 else 0 := by
  let C := ip.toDAG outWires hne
  have hrec : ∀ (r : ℕ) (hr : r < C.numInternal),
      C.internalPathCount j r hr = progWirePathCount ip.program j (.gate ⟨r, hr⟩) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [SemigroupDAGCircuit.internalPathCount_eq]
      refine (congrArg List.sum (List.map_congr_left fun w _ ↦ ?_)).trans
        (progGateInputs_pathCount_eq j ip.program r hr)
      cases w with
      | inl _ => rfl
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hr)
  exact (hrec g.val g.isLt).trans (ip.path_gate g j)

theorem outPathCount_toDAG {n m : ℕ} (ip : IntervalProg n)
    (outWires : Fin m → List (Wire n ip.size)) (hne : ∀ i, outWires i ≠ [])
    (i : Fin m) (j : Fin n) :
    (ip.toDAG outWires hne).outPathCount i j =
      ((outWires i).map fun w ↦
        if (ip.wireRange w).left ≤ j ∧ j ≤ (ip.wireRange w).right then 1 else 0).sum := by
  let C := ip.toDAG outWires hne
  let f : Fin n ⊕ Fin ip.size → ℕ := C.wirePathCount j
  rw [SemigroupDAGCircuit.outPathCount_eq]
  change ((List.map SemigroupDAGCircuit.progWireToSum (outWires i)).map f).sum = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun w _ ↦ ?_
  cases w with
  | input k =>
    change C.wirePathCount j (.inl k) = _
    rw [SemigroupDAGCircuit.wirePathCount_inl, wireRange_input]
    change (if k = j then 1 else 0) = if k ≤ j ∧ j ≤ k then 1 else 0
    by_cases h : k = j
    · subst h; simp
    · have hnot : ¬ (k ≤ j ∧ j ≤ k) := fun ⟨h1, h2⟩ ↦ h (le_antisymm h1 h2)
      simp [h, hnot]
  | gate g =>
    let g' : Fin C.numInternal := ⟨g.val, g.isLt⟩
    change C.wirePathCount j (.inr g') = _
    rw [SemigroupDAGCircuit.wirePathCount_inr, wireRange_gate]
    exact internalPathCount_toDAG ip outWires hne g' j

private theorem progGateInputs_eval_eq {S : Type*} [Semigroup S] {n : ℕ} (x : Fin n → S) :
    ∀ {k : ℕ} (p : Program semigroupBinarySig n k) (r : ℕ) (hr : r < k),
      listProd ((SemigroupDAGCircuit.progGateInputs p ⟨r, hr⟩).map fun w ↦
        match w with
        | .inl j' => x j'
        | .inr q => p.trace (binSemigroupInterp S) x (.gate ⟨q.val, lt_trans q.isLt hr⟩))
        (by
          intro h
          rw [List.map_eq_nil_iff] at h
          have hl := SemigroupDAGCircuit.progGateInputs_length p ⟨r, hr⟩
          rw [h] at hl; cases hl) =
      p.trace (binSemigroupInterp S) x (.gate ⟨r, hr⟩)
  | 0, .empty, _, hr => by omega
  | k + 1, .gate p l, r, hr => by
    have hcongr : ∀ {l₁ l₂ : List S} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
        listProd l₁ h₁ = listProd l₂ h₂ := by rintro _ _ rfl _ _; rfl
    by_cases hlt : r < k
    · have hgi := SemigroupDAGCircuit.progGateInputs_gate_lt p l r hlt
      have htr : (p.gate l).trace (binSemigroupInterp S) x (.gate ⟨r, hr⟩) =
          p.trace (binSemigroupInterp S) x (.gate ⟨r, hlt⟩) :=
        Program.trace_gate_castSucc p l (binSemigroupInterp S) x (.gate ⟨r, hlt⟩)
      rw [htr, ← progGateInputs_eval_eq x p r hlt]
      refine hcongr ?_ _ _
      rw [hgi]
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr q =>
        exact Program.trace_gate_castSucc p l (binSemigroupInterp S) x
          (.gate ⟨q.val, lt_trans q.isLt hlt⟩)
    · have heq : r = k := by omega
      subst heq
      cases l with
      | mk op wires =>
        cases op
        have hgi : SemigroupDAGCircuit.progGateInputs (p.gate ⟨.mul, wires⟩) ⟨r, hr⟩ =
            [SemigroupDAGCircuit.progWireToSum (wires 0),
             SemigroupDAGCircuit.progWireToSum (wires 1)] :=
          SemigroupDAGCircuit.progGateInputs_gate_last p wires
        refine (hcongr (l₂ := [p.trace (binSemigroupInterp S) x (wires 0),
            p.trace (binSemigroupInterp S) x (wires 1)]) ?_ _ (List.cons_ne_nil _ _)).trans ?_
        · rw [hgi, List.map_cons, List.map_cons, List.map_nil]
          refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
          · cases hw0 : wires 0 with
            | input _ => rfl
            | gate q =>
              exact Program.trace_gate_castSucc p ⟨.mul, wires⟩ (binSemigroupInterp S) x (.gate q)
          · cases hw1 : wires 1 with
            | input _ => rfl
            | gate q =>
              exact Program.trace_gate_castSucc p ⟨.mul, wires⟩ (binSemigroupInterp S) x (.gate q)
        · rw [listProd_cons_cons, listProd_singleton]
          have hlast : (⟨r, hr⟩ : Fin (r + 1)) = Fin.last r := rfl
          rw [hlast, Program.trace_gate_last]
          rfl

theorem eval_toDAG {S : Type*} [Semigroup S] {n m : ℕ} (ip : IntervalProg n)
    (outWires : Fin m → List (Wire n ip.size)) (hne : ∀ i, outWires i ≠ [])
    (x : Fin n → S) (i : Fin m) :
    (ip.toDAG outWires hne).eval x i =
      listProd ((outWires i).map fun w ↦ (ip.wireRange w).eval x) (by simpa using hne i) := by
  let C := ip.toDAG outWires hne
  have hcongr : ∀ {l₁ l₂ : List S} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      listProd l₁ h₁ = listProd l₂ h₂ := by rintro _ _ rfl _ _; rfl
  have hint : ∀ (r : ℕ) (hr : r < C.numInternal),
      C.evalInternal x r hr = ip.program.trace (binSemigroupInterp S) x (.gate ⟨r, hr⟩) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [SemigroupDAGCircuit.evalInternal_eq]
      refine (hcongr ?_ _ _).trans (progGateInputs_eval_eq x ip.program r hr)
      refine List.map_congr_left fun w _ ↦ ?_
      cases w with
      | inl _ => rfl
      | inr p => exact ih p.val p.isLt (lt_trans p.isLt hr)
  rw [SemigroupDAGCircuit.eval_eq]
  refine hcongr ?_ _ _
  let f : Fin n ⊕ Fin ip.size → S := C.evalWire x
  change ((outWires i).map SemigroupDAGCircuit.progWireToSum).map f = _
  rw [List.map_map]
  refine List.map_congr_left fun w _ ↦ ?_
  cases w with
  | input j =>
    change C.evalWire x (.inl j) = _
    rw [SemigroupDAGCircuit.evalWire_inl, wireRange_input]
    exact (Range.eval_singleton x j).symm
  | gate g =>
    let g' : Fin C.numInternal := ⟨g.val, g.isLt⟩
    change C.evalWire x (.inr g') = _
    rw [SemigroupDAGCircuit.evalWire_inr, wireRange_gate]
    exact (hint g'.val g'.isLt).trans (ip.eval_wire x (.gate g))

end IntervalProg


end Papers.toc_v021a009
