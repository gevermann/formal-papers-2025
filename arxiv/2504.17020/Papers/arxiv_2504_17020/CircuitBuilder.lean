module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Depth
public import Papers.arxiv_2504_17020.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-Tracked Circuit Builder and Homogeneous DAG Decomposition

Shared infrastructure for `DepthReduction.lean` (Valiant–Skyum–Berkowitz–Rackoff, Theorem 1),
`RationalCircuits.lean` (Strassen division elimination, Theorem 2), and `ValueCircuits.lean`
(Theorems 5 and 7) of `arXiv:2504.17020`:

* `DepthProg`: straight-line arithmetic program over `Cslib.Circuits.arithSignature ℚ` tracking
  size, depth, and constant set simultaneously, with balanced binary summation
  (`DepthProg.exists_balancedSum`) and batch synthesis (`DepthProg.exists_batch`).
* `HomogDAG`: positive-degree homogeneous arithmetic DAG with VSBR relative derivatives
  `HomogDAG.rel`, frontier decomposition identities (`val_eq_sum_frontier`,
  `rel_eq_sum_frontier`), degree-preserving scalar coefficients `relConst`, and integer-bound
  tracking (`relConst_int_bound`).
* `HomogBuilder` and `homogenize_program`: homogenization of any arithmetic `Program` up to
  degree `d ≥ 1` into a `HomogDAG` of size `≤ (g + 1) * (2 * d² + 4 * d + 2)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Cslib.Circuits

/-! ### Depth-and-Constant-Tracking Circuit Builder -/

/-- A straight-line arithmetic program over `ℚ` carrying its gate count, used to synthesize
circuits with simultaneous size, depth, and constant-set guarantees. -/
structure DepthProg (m : ℕ) where
  /-- Number of internal gates. -/
  size : ℕ
  /-- Underlying `Cslib.Circuits.Program`. -/
  prog : Program (arithSignature ℚ) m size

namespace DepthProg

variable {m : ℕ}

/-- The formal polynomial `MvPolynomial (Fin m) ℚ` computed at wire `w` of `P`. -/
@[expose] noncomputable def wirePoly (P : DepthProg m) (w : Wire m P.size) :
    MvPolynomial (Fin m) ℚ :=
  P.prog.trace (arithInterpretationWith ℚ C) X w

/-- `P.HasWire f d` holds when `P` contains a wire computing `f` of depth at most `d`. -/
@[expose] def HasWire (P : DepthProg m) (f : MvPolynomial (Fin m) ℚ) (d : ℕ) : Prop :=
  ∃ w : Wire m P.size, P.wirePoly w = f ∧ P.prog.wireDepths w ≤ d

/-- Every `.const q` gate of `P` has `q ∈ S`. -/
@[expose] def ConstsIn (P : DepthProg m) (S : Set ℚ) : Prop :=
  ∀ j : Fin P.size, ∀ q : ℚ, (P.prog.lines j).op = .const q → q ∈ S

/-- `P₂` extends `P₁` if every polynomial computed by `P₁` within depth `d` is still computed by
`P₂` within depth `d`. -/
@[expose] def Extends (P₁ P₂ : DepthProg m) : Prop :=
  ∀ f d, P₁.HasWire f d → P₂.HasWire f d

theorem Extends.refl (P : DepthProg m) : P.Extends P := fun _ _ h => h

theorem Extends.trans {P₁ P₂ P₃ : DepthProg m} (h₁ : P₁.Extends P₂) (h₂ : P₂.Extends P₃) :
    P₁.Extends P₃ := fun f d hf => h₂ f d (h₁ f d hf)

theorem HasWire.mono {P : DepthProg m} {f : MvPolynomial (Fin m) ℚ} {d₁ d₂ : ℕ}
    (h : P.HasWire f d₁) (hd : d₁ ≤ d₂) : P.HasWire f d₂ := by
  obtain ⟨w, hw, hdw⟩ := h
  exact ⟨w, hw, hdw.trans hd⟩

/-- Empty program (`0` gates). -/
@[expose] def empty (m : ℕ) : DepthProg m := ⟨0, .empty⟩

theorem size_empty (m : ℕ) : (empty m).size = 0 := rfl

theorem constsIn_empty (S : Set ℚ) : (empty m).ConstsIn S := fun j => j.elim0

theorem hasWire_input (P : DepthProg m) (i : Fin m) : P.HasWire (X i) 0 :=
  ⟨.input i, rfl, le_rfl⟩

/-- Append one gate to `P`. -/
def push (P : DepthProg m) (line : Line (arithSignature ℚ) m P.size) : DepthProg m :=
  ⟨P.size + 1, P.prog.gate line⟩

theorem extends_push (P : DepthProg m) (line : Line (arithSignature ℚ) m P.size) :
    P.Extends (P.push line) := by
  intro f d ⟨w, hw, hdw⟩
  refine ⟨w.castSucc, ?_, ?_⟩
  · simpa [push, wirePoly] using hw
  · simpa [push] using hdw

theorem constsIn_push {P : DepthProg m} {S : Set ℚ} (hP : P.ConstsIn S)
    {line : Line (arithSignature ℚ) m P.size}
    (hline : ∀ q : ℚ, line.op = .const q → q ∈ S) :
    (P.push line).ConstsIn S := by
  intro j q hq
  dsimp only [push] at j hq
  induction j using Fin.lastCases with
  | last =>
    rw [Program.lines_gate_last] at hq
    exact hline q hq
  | cast k =>
    rw [Program.lines_gate_castSucc] at hq
    exact hP k q hq

/-- Evaluating the trace of `p.gate line` at its newly added gate equals `line.eval`. -/
theorem program_trace_gate_last {σ : Signature} {U : Type*} {m g : ℕ}
    (p : Program σ m g) (line : Line σ m g) (I : Interpretation σ U) (x : Fin m → U) :
    (p.gate line).trace I x (.gate (Fin.last g)) = line.eval I x (p.eval I x) := by
  change (p.gate line).eval I x (Fin.last g) = _
  exact Program.eval_gate_last p line I x

/-- Add a constant gate `C q` (1 gate, depth `1`). -/
theorem exists_push_const (P : DepthProg m) (q : ℚ) {S : Set ℚ} (hP : P.ConstsIn S) (hq : q ∈ S) :
    ∃ P' : DepthProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧ P'.ConstsIn S ∧
      P'.HasWire (C q) 1 := by
  let line : Line (arithSignature ℚ) m P.size := ⟨.const q, Fin.elim0⟩
  refine ⟨P.push line, rfl, extends_push P line, constsIn_push hP ?_,
    ⟨.gate (Fin.last P.size), ?_, ?_⟩⟩
  · intro q' hq'
    cases hq'; exact hq
  · dsimp only [push, wirePoly]
    rw [program_trace_gate_last]
    rfl
  · simp only [push, Program.wireDepths_gateWire, Program.depths_gate_last]
    exact (Line.depth_le_add_one_iff line P.prog.wireDepths).mpr fun j => j.elim0

/-- Add an addition gate `f₁ + f₂` (1 gate, depth `max d₁ d₂ + 1`). -/
theorem exists_push_add (P : DepthProg m) {f₁ f₂ : MvPolynomial (Fin m) ℚ} {d₁ d₂ : ℕ}
    {S : Set ℚ} (hP : P.ConstsIn S) (h₁ : P.HasWire f₁ d₁) (h₂ : P.HasWire f₂ d₂) :
    ∃ P' : DepthProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧ P'.ConstsIn S ∧
      P'.HasWire (f₁ + f₂) (max d₁ d₂ + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁
  obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  let line : Line (arithSignature ℚ) m P.size := ⟨.add, ![w₁, w₂]⟩
  refine ⟨P.push line, rfl, extends_push P line, constsIn_push hP (by simp [line]),
    ⟨.gate (Fin.last P.size), ?_, ?_⟩⟩
  · dsimp only [push, wirePoly]
    rw [program_trace_gate_last]
    change P.wirePoly w₁ + P.wirePoly w₂ = f₁ + f₂
    rw [hw₁, hw₂]
  · simp only [push, Program.wireDepths_gateWire, Program.depths_gate_last]
    refine (Line.depth_le_add_one_iff line P.prog.wireDepths).mpr fun j => ?_
    fin_cases j
    · exact hd₁.trans (le_max_left d₁ d₂)
    · exact hd₂.trans (le_max_right d₁ d₂)

/-- Add a multiplication gate `f₁ * f₂` (1 gate, depth `max d₁ d₂ + 1`). -/
theorem exists_push_mul (P : DepthProg m) {f₁ f₂ : MvPolynomial (Fin m) ℚ} {d₁ d₂ : ℕ}
    {S : Set ℚ} (hP : P.ConstsIn S) (h₁ : P.HasWire f₁ d₁) (h₂ : P.HasWire f₂ d₂) :
    ∃ P' : DepthProg m, P'.size = P.size + 1 ∧ P.Extends P' ∧ P'.ConstsIn S ∧
      P'.HasWire (f₁ * f₂) (max d₁ d₂ + 1) := by
  obtain ⟨w₁, hw₁, hd₁⟩ := h₁
  obtain ⟨w₂, hw₂, hd₂⟩ := h₂
  let line : Line (arithSignature ℚ) m P.size := ⟨.mul, ![w₁, w₂]⟩
  refine ⟨P.push line, rfl, extends_push P line, constsIn_push hP (by simp [line]),
    ⟨.gate (Fin.last P.size), ?_, ?_⟩⟩
  · dsimp only [push, wirePoly]
    rw [program_trace_gate_last]
    change P.wirePoly w₁ * P.wirePoly w₂ = f₁ * f₂
    rw [hw₁, hw₂]
  · simp only [push, Program.wireDepths_gateWire, Program.depths_gate_last]
    refine (Line.depth_le_add_one_iff line P.prog.wireDepths).mpr fun j => ?_
    fin_cases j
    · exact hd₁.trans (le_max_left d₁ d₂)
    · exact hd₂.trans (le_max_right d₁ d₂)

/-- Balanced binary summation of a list `L` of polynomials already available in `P` at depth `≤ d`:
adds at most `max L.length 1 - 1` (hence `≤ L.length`) gates and reaches depth
`≤ d + Nat.clog 2 (max L.length 1)`. -/
theorem exists_balancedSum (P : DepthProg m) (L : List (MvPolynomial (Fin m) ℚ)) (d : ℕ)
    {S : Set ℚ} (hP : P.ConstsIn S) (h0 : P.HasWire 0 d) (hL : ∀ f ∈ L, P.HasWire f d) :
    ∃ P' : DepthProg m, P'.size ≤ P.size + L.length ∧ P.Extends P' ∧ P'.ConstsIn S ∧
      P'.HasWire L.sum (d + Nat.clog 2 (max L.length 1)) := by
  suffices hgen : ∀ k : ℕ, ∀ (P : DepthProg m) (L : List (MvPolynomial (Fin m) ℚ)),
      L.length ≤ k → P.ConstsIn S → P.HasWire 0 d → (∀ f ∈ L, P.HasWire f d) →
      ∃ P' : DepthProg m, P'.size + 1 ≤ P.size + max L.length 1 ∧ P.Extends P' ∧ P'.ConstsIn S ∧
        P'.HasWire L.sum (d + Nat.clog 2 (max L.length 1)) by
    obtain ⟨P', hs, he, hc, hw⟩ := hgen L.length P L le_rfl hP h0 hL
    exact ⟨P', by omega, he, hc, hw⟩
  intro k
  induction k with
  | zero =>
    intro P L hlen hP h0 _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨P, by simp, Extends.refl P, hP, by simpa using h0⟩
  | succ k ih =>
    intro P L hlen hP h0 hL
    by_cases hle1 : L.length ≤ 1
    · match L with
      | [] => exact ⟨P, by simp, Extends.refl P, hP, by simpa using h0⟩
      | [f] =>
        refine ⟨P, by simp, Extends.refl P, hP, ?_⟩
        simpa using hL f List.mem_cons_self
      | _ :: _ :: _ => simp at hle1
    · push Not at hle1
      let half := L.length / 2
      let L₁ := L.take half
      let L₂ := L.drop half
      have hL_eq : L₁ ++ L₂ = L := List.take_append_drop half L
      have hL₁_len : L₁.length = half := List.length_take_of_le (Nat.div_le_self _ _)
      have hL₂_len : L₂.length = L.length - half := List.length_drop
      have hhalf_pos : 0 < half := Nat.div_pos hle1 (by decide)
      have hL₁_le : L₁.length ≤ k := by omega
      have hL₂_le : L₂.length ≤ k := by omega
      have hL₁_mem : ∀ f ∈ L₁, P.HasWire f d := fun f hf => hL f (List.mem_of_mem_take hf)
      have hL₂_mem : ∀ f ∈ L₂, P.HasWire f d := fun f hf => hL f (List.mem_of_mem_drop hf)
      obtain ⟨P₁, hs₁, he₁, hc₁, hw₁⟩ := ih P L₁ hL₁_le hP h0 hL₁_mem
      obtain ⟨P₂, hs₂, he₂, hc₂, hw₂⟩ := ih P₁ L₂ hL₂_le hc₁ (he₁ _ _ h0)
        (fun f hf => he₁ _ _ (hL₂_mem f hf))
      have hw₁' := he₂ _ _ hw₁
      obtain ⟨P₃, hs₃, he₃, hc₃, hw₃⟩ := exists_push_add P₂ hc₂ hw₁' hw₂
      refine ⟨P₃, ?_, (he₁.trans he₂).trans he₃, hc₃, ?_⟩
      · have hm1 : max L₁.length 1 = L₁.length := Nat.max_eq_left (by omega)
        have hm2 : max L₂.length 1 = L₂.length := Nat.max_eq_left (by omega)
        have hmL : max L.length 1 = L.length := Nat.max_eq_left (by omega)
        rw [hm1] at hs₁; rw [hm2] at hs₂; rw [hmL]
        omega
      · have hsum : L₁.sum + L₂.sum = L.sum := by rw [← List.sum_append, hL_eq]
        rw [hsum] at hw₃
        refine hw₃.mono ?_
        have hclog : max (Nat.clog 2 (max L₁.length 1)) (Nat.clog 2 (max L₂.length 1)) + 1 ≤
            Nat.clog 2 (max L.length 1) := by
          have hmaxL : max L.length 1 = L.length := Nat.max_eq_left (by omega)
          have hmax1 : max L₁.length 1 = L₁.length := Nat.max_eq_left (by omega)
          have hmax2 : max L₂.length 1 = L₂.length := Nat.max_eq_left (by omega)
          rw [hmaxL, hmax1, hmax2]
          have hc_eq : Nat.clog 2 L.length = Nat.clog 2 ((L.length + 1) / 2) + 1 :=
            Nat.clog_of_one_lt (by decide) hle1
          rw [hc_eq]
          have h1 : Nat.clog 2 L₁.length ≤ Nat.clog 2 ((L.length + 1) / 2) :=
            Nat.clog_mono_right 2 (by omega)
          have h2 : Nat.clog 2 L₂.length ≤ Nat.clog 2 ((L.length + 1) / 2) :=
            Nat.clog_mono_right 2 (by omega)
          omega
        omega

/-- Batch synthesis: given a list `ts` of targets and a step adding each target within budget `B`,
synthesize all targets simultaneously within `ts.length * B` additional gates. -/
theorem exists_batch {α : Type*} (P : DepthProg m) (ts : List α)
    (val : α → MvPolynomial (Fin m) ℚ) (d' B : ℕ) {S : Set ℚ} (hP : P.ConstsIn S)
    (hstep : ∀ Q : DepthProg m, P.Extends Q → Q.ConstsIn S → ∀ a ∈ ts,
      ∃ Q' : DepthProg m, Q'.size ≤ Q.size + B ∧ Q.Extends Q' ∧ Q'.ConstsIn S ∧
        Q'.HasWire (val a) d') :
    ∃ P' : DepthProg m, P'.size ≤ P.size + ts.length * B ∧ P.Extends P' ∧ P'.ConstsIn S ∧
      ∀ a ∈ ts, P'.HasWire (val a) d' := by
  induction ts with
  | nil => exact ⟨P, by simp, Extends.refl P, hP, fun _ h => by simp at h⟩
  | cons a rest ih =>
    obtain ⟨P₂, hs₂, he₂, hc₂, hw₂⟩ := ih (fun Q hPQ hQS b hb =>
      hstep Q hPQ hQS b (List.mem_cons_of_mem a hb))
    obtain ⟨P₃, hs₃, he₃, hc₃, hw₃⟩ := hstep P₂ he₂ hc₂ a List.mem_cons_self
    refine ⟨P₃, ?_, he₂.trans he₃, hc₃, fun b hb => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hw₃
      · exact he₃ _ _ (hw₂ b hb)

/-- Extract a single-output `Circuit (arithSignature ℚ) m 1` from a `DepthProg` witness. -/
theorem HasWire.toCircuit {P : DepthProg m} {f : MvPolynomial (Fin m) ℚ} {d : ℕ}
    (hw : P.HasWire f d) :
    ∃ c : Circuit (arithSignature ℚ) m 1,
      c.size = P.size ∧ c.depth ≤ d ∧ c.polynomial 0 = f ∧
      (∀ j : Fin c.size, ∀ q : ℚ, (c.program.lines j).op = .const q →
        ∃ j' : Fin P.size, (P.prog.lines j').op = .const q) := by
  obtain ⟨w, hwf, hwd⟩ := hw
  refine ⟨⟨P.prog, fun _ => w⟩, rfl, ?_, hwf, fun j q hq => ⟨j, hq⟩⟩
  exact (Circuit.depth_le_iff _).mpr fun _ => hwd

end DepthProg

/-! ### Positive-Degree Homogeneous DAG (`HomogDAG`) -/

/-- Node operations of a positive-degree homogeneous arithmetic DAG.
Every `mul` gate carries the invariant `1 ≤ fdeg b ≤ fdeg a` and `fdeg a + fdeg b = fdeg v`. -/
inductive HomogOp (m g : ℕ) : Type
  /-- Zero polynomial at any positive formal degree. -/
  | zero
  /-- Input variable `X i` (formal degree `1`). -/
  | var (i : Fin m)
  /-- Rational scalar multiple `q · a` (preserves formal degree). -/
  | scale (q : ℚ) (a : Fin g)
  /-- Addition `a + b` (same formal degree). -/
  | add (a b : Fin g)
  /-- Multiplication `a * b` (formal degrees add, `fdeg b ≤ fdeg a`). -/
  | mul (a b : Fin g)

/-- Cast the index bound of a `HomogOp` along an equality `g₁ = g₂`. -/
def HomogOp.cast {m g₁ g₂ : ℕ} (h : g₁ = g₂) : HomogOp m g₁ → HomogOp m g₂
  | .zero => .zero
  | .var i => .var i
  | .scale q a => .scale q ⟨a.val, h ▸ a.isLt⟩
  | .add a b => .add ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩
  | .mul a b => .mul ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩

@[simp] theorem HomogOp.cast_rfl {m g : ℕ} (op : HomogOp m g) : op.cast rfl = op := by
  cases op <;> rfl

/-- A topologically ordered homogeneous DAG with `size` nodes, every node having positive formal
degree `fdeg v ≥ 1` and well-typed degree laws. -/
structure HomogDAG (m : ℕ) where
  /-- Number of nodes `S`. -/
  size : ℕ
  /-- Formal degree `fdeg v ≥ 1` of each node. -/
  fdeg : Fin size → ℕ
  /-- Every node has strictly positive formal degree. -/
  fdeg_pos : ∀ v : Fin size, 1 ≤ fdeg v
  /-- Operation of node `v`, referencing strictly earlier nodes `Fin v.val`. -/
  op : (v : Fin size) → HomogOp m v.val
  /-- Degree consistency of every node operation. -/
  op_deg : ∀ v : Fin size, match op v with
    | .zero => True
    | .var _ => fdeg v = 1
    | .scale _ a => fdeg ⟨a.val, lt_trans a.isLt v.isLt⟩ = fdeg v
    | .add a b =>
        fdeg ⟨a.val, lt_trans a.isLt v.isLt⟩ = fdeg v ∧
        fdeg ⟨b.val, lt_trans b.isLt v.isLt⟩ = fdeg v
    | .mul a b =>
        fdeg ⟨b.val, lt_trans b.isLt v.isLt⟩ ≤ fdeg ⟨a.val, lt_trans a.isLt v.isLt⟩ ∧
        fdeg ⟨a.val, lt_trans a.isLt v.isLt⟩ + fdeg ⟨b.val, lt_trans b.isLt v.isLt⟩ = fdeg v

namespace HomogDAG

variable {m : ℕ}

/-- Helper casting `a : Fin v.val` into `Fin H.size`. -/
@[expose] def liftIdx {H : HomogDAG m} {v : Fin H.size} (a : Fin v.val) : Fin H.size :=
  ⟨a.val, lt_trans a.isLt v.isLt⟩

/-- Polynomial value computed at node `u` of `H`, defined by strong recursion on `u.val`. -/
noncomputable def val (H : HomogDAG m) (u : Fin H.size) : MvPolynomial (Fin m) ℚ :=
  match H.op u with
  | .zero => 0
  | .var i => X i
  | .scale q a => C q * H.val (liftIdx a)
  | .add a b => H.val (liftIdx a) + H.val (liftIdx b)
  | .mul a b => H.val (liftIdx a) * H.val (liftIdx b)
termination_by u.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

/-- Unfolding lemma for `HomogDAG.val`. -/
theorem val_eq (H : HomogDAG m) (u : Fin H.size) :
    H.val u =
      match H.op u with
      | .zero => 0
      | .var i => X i
      | .scale q a => C q * H.val (liftIdx a)
      | .add a b => H.val (liftIdx a) + H.val (liftIdx b)
      | .mul a b => H.val (liftIdx a) * H.val (liftIdx b) := by
  rw [val]; rfl

/-- Relative derivative polynomial `[u; v]` (VSBR frontier coefficient of `v` in `u`, valid
whenever `fdeg u < 2 * fdeg v`), defined by strong recursion on `u.val`. -/
noncomputable def rel (H : HomogDAG m) (u v : Fin H.size) : MvPolynomial (Fin m) ℚ :=
  if u = v then 1
  else if H.fdeg u < H.fdeg v then 0
  else match H.op u with
    | .zero => 0
    | .var _ => 0
    | .scale q a => C q * H.rel (liftIdx a) v
    | .add a b => H.rel (liftIdx a) v + H.rel (liftIdx b) v
    | .mul a b => H.rel (liftIdx a) v * H.val (liftIdx b)
termination_by u.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

theorem rel_self (H : HomogDAG m) (u : Fin H.size) : H.rel u u = 1 := by
  rw [rel]; simp

theorem rel_of_fdeg_lt (H : HomogDAG m) {u v : Fin H.size} (hlt : H.fdeg u < H.fdeg v) :
    H.rel u v = 0 := by
  have hne : u ≠ v := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  rw [rel]; simp [hne, hlt]

/-- `u` belongs to the VSBR frontier `F_t` if `u` is a `mul` gate with `fdeg u > t` and heavier
child `a` having `fdeg a ≤ t` (hence both children have `fdeg ≤ t`). -/
def isFrontier (H : HomogDAG m) (t : ℕ) (u : Fin H.size) : Bool :=
  match H.op u with
  | .mul a _ => decide (t < H.fdeg u ∧ H.fdeg (liftIdx a) ≤ t)
  | _ => false

theorem isFrontier_true_iff (H : HomogDAG m) (t : ℕ) (u : Fin H.size) :
    H.isFrontier t u = true ↔
      ∃ a b : Fin u.val, H.op u = .mul a b ∧ t < H.fdeg u ∧ H.fdeg (liftIdx a) ≤ t := by
  unfold isFrontier
  cases hop : H.op u with
  | mul a b =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨a, b, rfl, h.1, h.2⟩
    · rintro ⟨a', b', heq, h1, h2⟩
      injection heq with ha hb
      subst ha; exact ⟨h1, h2⟩
  | zero => simp
  | var _ => simp
  | scale _ _ => simp
  | add _ _ => simp

theorem rel_frontier_ne (H : HomogDAG m) {t : ℕ} {u w : Fin H.size}
    (hu : H.isFrontier t u = true) (hw : H.isFrontier t w = true) (hne : u ≠ w) :
    H.rel u w = 0 := by
  obtain ⟨a, b, hopu, _, hfa⟩ := (H.isFrontier_true_iff t u).mp hu
  obtain ⟨_, _, _, hfw, _⟩ := (H.isFrontier_true_iff t w).mp hw
  rw [rel]
  split_ifs with h1 h2
  · exact absurd h1 hne
  · rfl
  · simp only [hopu]
    have ha_lt : H.fdeg (liftIdx a) < H.fdeg w := lt_of_le_of_lt hfa hfw
    rw [H.rel_of_fdeg_lt ha_lt, zero_mul]

theorem rel_scale (H : HomogDAG m) {u w : Fin H.size} {q : ℚ} {a : Fin u.val}
    (hop : H.op u = .scale q a) (hne : u ≠ w) :
    H.rel u w = C q * H.rel (liftIdx a) w := by
  have hdeg := H.op_deg u
  rw [hop] at hdeg; dsimp only at hdeg
  rw [rel]
  split_ifs with h1 h2
  · exact absurd h1 hne
  · have hlt' : H.fdeg (liftIdx a) < H.fdeg w := by simpa [liftIdx, hdeg] using h2
    rw [H.rel_of_fdeg_lt hlt', mul_zero]
  · simp [hop]

theorem rel_add (H : HomogDAG m) {u w : Fin H.size} {a b : Fin u.val}
    (hop : H.op u = .add a b) (hne : u ≠ w) :
    H.rel u w = H.rel (liftIdx a) w + H.rel (liftIdx b) w := by
  have hdeg := H.op_deg u
  rw [hop] at hdeg; dsimp only at hdeg
  rw [rel]
  split_ifs with h1 h2
  · exact absurd h1 hne
  · have ha : H.fdeg (liftIdx a) < H.fdeg w := by simpa [liftIdx, hdeg.1] using h2
    have hb : H.fdeg (liftIdx b) < H.fdeg w := by simpa [liftIdx, hdeg.2] using h2
    rw [H.rel_of_fdeg_lt ha, H.rel_of_fdeg_lt hb, add_zero]
  · simp [hop]

theorem rel_mul (H : HomogDAG m) {u w : Fin H.size} {a b : Fin u.val}
    (hop : H.op u = .mul a b) (hne : u ≠ w) :
    H.rel u w = H.rel (liftIdx a) w * H.val (liftIdx b) := by
  have hdeg := H.op_deg u
  rw [hop] at hdeg; dsimp only at hdeg
  have hbp := H.fdeg_pos (liftIdx b)
  rw [rel]
  split_ifs with h1 h2
  · exact absurd h1 hne
  · have ha : H.fdeg (liftIdx a) < H.fdeg w := by
      change H.fdeg ⟨a.val, lt_trans a.isLt u.isLt⟩ < H.fdeg w
      omega
    rw [H.rel_of_fdeg_lt ha, zero_mul]
  · simp [hop]

/-- **VSBR Identity 1 (Value decomposition)**: for any threshold `t` and any node `u` with
`t < fdeg u ≤ 2 * t`, `val u = ∑_{w ∈ F_t} rel u w * val w`. -/
theorem val_eq_sum_frontier (H : HomogDAG m) (t : ℕ) (u : Fin H.size)
    (hlo : t < H.fdeg u) (hhi : H.fdeg u ≤ 2 * t) :
    H.val u = ∑ w ∈ Finset.univ.filter (fun w => H.isFrontier t w = true),
      H.rel u w * H.val w := by
  suffices hgen : ∀ k : ℕ, ∀ u : Fin H.size, u.val < k → t < H.fdeg u → H.fdeg u ≤ 2 * t →
      H.val u = ∑ w ∈ Finset.univ.filter (fun w => H.isFrontier t w = true),
        H.rel u w * H.val w from
    hgen (u.val + 1) u (Nat.lt_succ_self _) hlo hhi
  intro k
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u huk hlo hhi
    let Ft := Finset.univ.filter (fun w : Fin H.size => H.isFrontier t w = true)
    by_cases huF : H.isFrontier t u = true
    · have hu_mem : u ∈ Ft := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huF⟩
      rw [Finset.sum_eq_single u]
      · rw [H.rel_self, one_mul]
      · intro w hw hwu
        have hwF : H.isFrontier t w = true := (Finset.mem_filter.mp hw).2
        rw [H.rel_frontier_ne huF hwF (Ne.symm hwu), zero_mul]
      · intro hnot; exact absurd hu_mem hnot
    · have hne : ∀ w ∈ Ft, u ≠ w := by
        intro w hw heq; subst heq; exact huF (Finset.mem_filter.mp hw).2
      have hdeg := H.op_deg u
      cases hop : H.op u with
      | zero =>
        rw [val]; simp only [hop]
        symm
        refine Finset.sum_eq_zero fun w hw => ?_
        have hrel0 : H.rel u w = 0 := by
          rw [rel]; split_ifs with h1 _
          · exact absurd h1 (hne w hw)
          · rfl
          · simp [hop]
        rw [hrel0, zero_mul]
      | var i =>
        rw [hop] at hdeg; dsimp only at hdeg; omega
      | scale q a =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have ha_lo : t < H.fdeg (liftIdx a) := by simpa [liftIdx, hdeg] using hlo
        have ha_hi : H.fdeg (liftIdx a) ≤ 2 * t := by simpa [liftIdx, hdeg] using hhi
        rw [val]; simp only [hop]
        rw [ih (liftIdx a) ha_lt ha_lo ha_hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [H.rel_scale hop (hne w hw), mul_assoc]
      | add a b =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have hb_lt : (liftIdx b).val < k := by change b.val < k; have := b.isLt; omega
        have ha_lo : t < H.fdeg (liftIdx a) := by simpa [liftIdx, hdeg.1] using hlo
        have ha_hi : H.fdeg (liftIdx a) ≤ 2 * t := by simpa [liftIdx, hdeg.1] using hhi
        have hb_lo : t < H.fdeg (liftIdx b) := by simpa [liftIdx, hdeg.2] using hlo
        have hb_hi : H.fdeg (liftIdx b) ≤ 2 * t := by simpa [liftIdx, hdeg.2] using hhi
        rw [val]; simp only [hop]
        rw [ih (liftIdx a) ha_lt ha_lo ha_hi, ih (liftIdx b) hb_lt hb_lo hb_hi,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [H.rel_add hop (hne w hw), add_mul]
      | mul a b =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_gt : t < H.fdeg (liftIdx a) := by
          by_contra hle; push Not at hle
          exact huF ((H.isFrontier_true_iff t u).mpr ⟨a, b, hop, hlo, hle⟩)
        have hbp := H.fdeg_pos (liftIdx b)
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have ha_hi : H.fdeg (liftIdx a) ≤ 2 * t := by
          change H.fdeg ⟨a.val, lt_trans a.isLt u.isLt⟩ ≤ 2 * t; omega
        rw [val]; simp only [hop]
        rw [ih (liftIdx a) ha_lt ha_gt ha_hi, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [H.rel_mul hop (hne w hw)]; ring

/-- **VSBR Identity 2 (Relative-derivative decomposition)**: for any `u, v` and threshold `t`
with `fdeg v ≤ t < fdeg u < 2 * fdeg v`, `rel u v = ∑_{w ∈ F_t} rel u w * rel w v`. -/
theorem rel_eq_sum_frontier (H : HomogDAG m) (t : ℕ) (u v : Fin H.size)
    (hv_le : H.fdeg v ≤ t) (hlo : t < H.fdeg u) (hhi : H.fdeg u < 2 * H.fdeg v) :
    H.rel u v = ∑ w ∈ Finset.univ.filter (fun w => H.isFrontier t w = true),
      H.rel u w * H.rel w v := by
  suffices hgen : ∀ k : ℕ, ∀ u : Fin H.size, u.val < k →
      t < H.fdeg u → H.fdeg u < 2 * H.fdeg v →
      H.rel u v = ∑ w ∈ Finset.univ.filter (fun w => H.isFrontier t w = true),
        H.rel u w * H.rel w v from
    hgen (u.val + 1) u (Nat.lt_succ_self _) hlo hhi
  intro k
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u huk hlo hhi
    let Ft := Finset.univ.filter (fun w : Fin H.size => H.isFrontier t w = true)
    have huv : u ≠ v := fun h => by rw [h] at hlo; omega
    by_cases huF : H.isFrontier t u = true
    · have hu_mem : u ∈ Ft := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huF⟩
      rw [Finset.sum_eq_single u]
      · rw [H.rel_self, one_mul]
      · intro w hw hwu
        have hwF : H.isFrontier t w = true := (Finset.mem_filter.mp hw).2
        rw [H.rel_frontier_ne huF hwF (Ne.symm hwu), zero_mul]
      · intro hnot; exact absurd hu_mem hnot
    · have hne : ∀ w ∈ Ft, u ≠ w := by
        intro w hw heq; subst heq; exact huF (Finset.mem_filter.mp hw).2
      have hdeg := H.op_deg u
      cases hop : H.op u with
      | zero =>
        have h0 : H.rel u v = 0 := by
          rw [rel]; split_ifs with h1 _
          · exact absurd h1 huv
          · rfl
          · simp [hop]
        rw [h0]; symm
        refine Finset.sum_eq_zero fun w hw => ?_
        have hrel0 : H.rel u w = 0 := by
          rw [rel]; split_ifs with h1 _
          · exact absurd h1 (hne w hw)
          · rfl
          · simp [hop]
        rw [hrel0, zero_mul]
      | var i =>
        rw [hop] at hdeg; dsimp only at hdeg; have hvp := H.fdeg_pos v; omega
      | scale q a =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have ha_lo : t < H.fdeg (liftIdx a) := by simpa [liftIdx, hdeg] using hlo
        have ha_hi : H.fdeg (liftIdx a) < 2 * H.fdeg v := by simpa [liftIdx, hdeg] using hhi
        rw [H.rel_scale hop huv, ih (liftIdx a) ha_lt ha_lo ha_hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [H.rel_scale hop (hne w hw), mul_assoc]
      | add a b =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have hb_lt : (liftIdx b).val < k := by change b.val < k; have := b.isLt; omega
        have ha_lo : t < H.fdeg (liftIdx a) := by simpa [liftIdx, hdeg.1] using hlo
        have ha_hi : H.fdeg (liftIdx a) < 2 * H.fdeg v := by simpa [liftIdx, hdeg.1] using hhi
        have hb_lo : t < H.fdeg (liftIdx b) := by simpa [liftIdx, hdeg.2] using hlo
        have hb_hi : H.fdeg (liftIdx b) < 2 * H.fdeg v := by simpa [liftIdx, hdeg.2] using hhi
        rw [H.rel_add hop huv, ih (liftIdx a) ha_lt ha_lo ha_hi,
          ih (liftIdx b) hb_lt hb_lo hb_hi, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [H.rel_add hop (hne w hw), add_mul]
      | mul a b =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_gt : t < H.fdeg (liftIdx a) := by
          by_contra hle; push Not at hle
          exact huF ((H.isFrontier_true_iff t u).mpr ⟨a, b, hop, hlo, hle⟩)
        have hbp := H.fdeg_pos (liftIdx b)
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have ha_hi : H.fdeg (liftIdx a) < 2 * H.fdeg v := by
          change H.fdeg ⟨a.val, lt_trans a.isLt u.isLt⟩ < 2 * H.fdeg v; omega
        rw [H.rel_mul hop huv, ih (liftIdx a) ha_lt ha_gt ha_hi, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [H.rel_mul hop (hne w hw)]; ring

/-- Scalar coefficient `relConst u v : ℚ` capturing `rel u v` when `fdeg u = fdeg v`. -/
def relConst (H : HomogDAG m) (u v : Fin H.size) : ℚ :=
  if u = v then 1
  else if H.fdeg u ≠ H.fdeg v then 0
  else match H.op u with
    | .zero => 0
    | .var _ => 0
    | .scale q a => q * H.relConst (liftIdx a) v
    | .add a b => H.relConst (liftIdx a) v + H.relConst (liftIdx b) v
    | .mul _ _ => 0
termination_by u.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

/-- Whenever `fdeg u = fdeg v`, `rel u v = C (relConst u v)`. -/
theorem rel_eq_C_relConst (H : HomogDAG m) (u v : Fin H.size) (heq : H.fdeg u = H.fdeg v) :
    H.rel u v = C (H.relConst u v) := by
  suffices hgen : ∀ k : ℕ, ∀ u : Fin H.size, u.val < k → H.fdeg u = H.fdeg v →
      H.rel u v = C (H.relConst u v) from
    hgen (u.val + 1) u (Nat.lt_succ_self _) heq
  intro k
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u huk heq
    by_cases huv : u = v
    · subst huv
      rw [rel_self, relConst]; simp
    · have hdeg := H.op_deg u
      have hnotlt : ¬ H.fdeg u < H.fdeg v := by omega
      have hnotne : ¬ H.fdeg u ≠ H.fdeg v := not_not.mpr heq
      rw [rel, relConst]
      simp only [huv, ite_false, hnotlt, hnotne]
      cases hop : H.op u with
      | zero => simp
      | var _ => simp
      | scale q a =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have ha_eq : H.fdeg (liftIdx a) = H.fdeg v := by simpa [liftIdx, hdeg] using heq
        simp only [map_mul]
        rw [ih (liftIdx a) ha_lt ha_eq]
      | add a b =>
        rw [hop] at hdeg; dsimp only at hdeg
        have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
        have hb_lt : (liftIdx b).val < k := by change b.val < k; have := b.isLt; omega
        have ha_eq : H.fdeg (liftIdx a) = H.fdeg v := by simpa [liftIdx, hdeg.1] using heq
        have hb_eq : H.fdeg (liftIdx b) = H.fdeg v := by simpa [liftIdx, hdeg.2] using heq
        simp only [map_add]
        rw [ih (liftIdx a) ha_lt ha_eq, ih (liftIdx b) hb_lt hb_eq]
      | mul a b =>
        rw [hop] at hdeg; dsimp only at hdeg
        have hbp := H.fdeg_pos (liftIdx b)
        change 1 ≤ H.fdeg ⟨b.val, lt_trans b.isLt u.isLt⟩ at hbp
        have ha_lt : H.fdeg (liftIdx a) < H.fdeg v := by
          change H.fdeg ⟨a.val, lt_trans a.isLt u.isLt⟩ < H.fdeg v; omega
        simp only [map_zero, H.rel_of_fdeg_lt ha_lt, zero_mul]

/-- Every node `u` of formal degree `1` is the linear combination
`∑_{v : var i} relConst u v * X i`. -/
theorem val_eq_sum_var_of_fdeg_one (H : HomogDAG m) (u : Fin H.size) (h1 : H.fdeg u = 1) :
    H.val u = ∑ v : Fin H.size,
      match H.op v with
      | .var i => C (H.relConst u v) * X i
      | _ => 0 := by
  suffices hgen : ∀ k : ℕ, ∀ u : Fin H.size, u.val < k → H.fdeg u = 1 →
      H.val u = ∑ v : Fin H.size,
        match H.op v with
        | .var i => C (H.relConst u v) * X i
        | _ => 0 from
    hgen (u.val + 1) u (Nat.lt_succ_self _) h1
  intro k
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u huk h1
    have hdeg := H.op_deg u
    cases hop : H.op u with
    | zero =>
      rw [val]; simp only [hop]; symm
      refine Finset.sum_eq_zero fun v _ => ?_
      cases hv : H.op v with
      | var i =>
        have huv : u ≠ v := fun h => by subst h; rw [hop] at hv; cases hv
        rw [relConst]; simp [huv, hop]
      | _ => rfl
    | var i =>
      rw [val]; simp only [hop]; symm
      rw [Finset.sum_eq_single u]
      · simp [hop, relConst]
      · intro v _ hvu
        cases hv : H.op v with
        | var j =>
          rw [relConst]; simp [Ne.symm hvu, hop]
        | _ => rfl
      · intro h; exact absurd (Finset.mem_univ u) h
    | scale q a =>
      rw [hop] at hdeg; dsimp only at hdeg
      have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
      have ha1 : H.fdeg (liftIdx a) = 1 := by simpa [liftIdx, hdeg] using h1
      rw [val]; simp only [hop]
      rw [ih (liftIdx a) ha_lt ha1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases hv : H.op v with
      | var i =>
        have huv : u ≠ v := fun h => by subst h; rw [hop] at hv; cases hv
        have hv1 : H.fdeg v = 1 := by have := H.op_deg v; rw [hv] at this; exact this
        have hfeq : ¬ H.fdeg u ≠ H.fdeg v := by omega
        conv_rhs => rw [relConst]
        simp only [huv, ite_false, hfeq, hop, map_mul, mul_assoc]
      | _ => simp
    | add a b =>
      rw [hop] at hdeg; dsimp only at hdeg
      have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
      have hb_lt : (liftIdx b).val < k := by change b.val < k; have := b.isLt; omega
      have ha1 : H.fdeg (liftIdx a) = 1 := by simpa [liftIdx, hdeg.1] using h1
      have hb1 : H.fdeg (liftIdx b) = 1 := by simpa [liftIdx, hdeg.2] using h1
      rw [val]; simp only [hop]
      rw [ih (liftIdx a) ha_lt ha1, ih (liftIdx b) hb_lt hb1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases hv : H.op v with
      | var i =>
        have huv : u ≠ v := fun h => by subst h; rw [hop] at hv; cases hv
        have hv1 : H.fdeg v = 1 := by have := H.op_deg v; rw [hv] at this; exact this
        have hfeq : ¬ H.fdeg u ≠ H.fdeg v := by omega
        conv_rhs => rw [relConst]
        simp only [huv, ite_false, hfeq, hop, map_add, add_mul]
      | _ => simp
    | mul a b =>
      rw [hop] at hdeg; dsimp only at hdeg
      have hap := H.fdeg_pos (liftIdx a)
      have hbp := H.fdeg_pos (liftIdx b)
      have hsum : H.fdeg (liftIdx a) + H.fdeg (liftIdx b) = H.fdeg u := hdeg.2
      omega

/-- Set of constants needed to synthesize `H` via VSBR: `{0, 1}` together with all `relConst`. -/
@[expose] def vsbrConsts (H : HomogDAG m) : Set ℚ :=
  {0, 1} ∪ Set.range fun p : Fin H.size × Fin H.size => H.relConst p.1 p.2

/-- If every `scale q` constant in `H` is an integer bounded by `K`, then every `relConst u v` is
an integer bounded by `(max 2 K) ^ u.val`. -/
theorem relConst_int_bound (H : HomogDAG m) (K : ℕ)
    (hscale : ∀ u : Fin H.size, ∀ q : ℚ, ∀ a : Fin u.val, H.op u = .scale q a →
      ∃ z : ℤ, q = z ∧ z.natAbs ≤ K) (u v : Fin H.size) :
    ∃ z : ℤ, H.relConst u v = z ∧ z.natAbs ≤ (max 2 K) ^ u.val := by
  suffices hgen : ∀ k : ℕ, ∀ u : Fin H.size, u.val < k →
      ∃ z : ℤ, H.relConst u v = z ∧ z.natAbs ≤ (max 2 K) ^ u.val from
    hgen (u.val + 1) u (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u huk
    by_cases huv : u = v
    · subst huv
      refine ⟨1, by rw [relConst]; simp, Nat.one_le_pow _ _ (by omega)⟩
    · by_cases hdeg : H.fdeg u ≠ H.fdeg v
      · exact ⟨0, by rw [relConst]; simp [huv, hdeg], Nat.zero_le _⟩
      · rw [relConst]; simp only [huv, ite_false, hdeg]
        cases hop : H.op u with
        | zero => exact ⟨0, by simp, Nat.zero_le _⟩
        | var _ => exact ⟨0, by simp, Nat.zero_le _⟩
        | mul _ _ => exact ⟨0, by simp, Nat.zero_le _⟩
        | scale q a =>
          obtain ⟨zq, hzq, hzq_le⟩ := hscale u q a hop
          have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
          obtain ⟨za, hza, hza_le⟩ := ih (liftIdx a) ha_lt
          refine ⟨zq * za, by simp [hzq, hza], ?_⟩
          rw [Int.natAbs_mul]
          have h1 : zq.natAbs ≤ max 2 K := hzq_le.trans (le_max_right 2 K)
          have h2 : (max 2 K) ^ (a.val + 1) ≤ (max 2 K) ^ u.val :=
            Nat.pow_le_pow_right (by omega) a.isLt
          calc zq.natAbs * za.natAbs
              ≤ max 2 K * (max 2 K) ^ a.val := Nat.mul_le_mul h1 hza_le
            _ = (max 2 K) ^ (a.val + 1) := by rw [Nat.pow_succ, mul_comm]
            _ ≤ (max 2 K) ^ u.val := h2
        | add a b =>
          have ha_lt : (liftIdx a).val < k := by change a.val < k; have := a.isLt; omega
          have hb_lt : (liftIdx b).val < k := by change b.val < k; have := b.isLt; omega
          obtain ⟨za, hza, hza_le⟩ := ih (liftIdx a) ha_lt
          obtain ⟨zb, hzb, hzb_le⟩ := ih (liftIdx b) hb_lt
          refine ⟨za + zb, by simp [hza, hzb], ?_⟩
          have ha_pow : (max 2 K) ^ a.val ≤ (max 2 K) ^ (u.val - 1) :=
            Nat.pow_le_pow_right (by omega) (by have := a.isLt; omega)
          have hb_pow : (max 2 K) ^ b.val ≤ (max 2 K) ^ (u.val - 1) :=
            Nat.pow_le_pow_right (by omega) (by have := b.isLt; omega)
          have hu_pos : 1 ≤ u.val := by have := a.isLt; omega
          calc (za + zb).natAbs ≤ za.natAbs + zb.natAbs := Int.natAbs_add_le za zb
            _ ≤ (max 2 K) ^ (u.val - 1) + (max 2 K) ^ (u.val - 1) :=
                Nat.add_le_add (hza_le.trans ha_pow) (hzb_le.trans hb_pow)
            _ = 2 * (max 2 K) ^ (u.val - 1) := (two_mul _).symm
            _ ≤ max 2 K * (max 2 K) ^ (u.val - 1) :=
                Nat.mul_le_mul_right _ (le_max_left 2 K)
            _ = (max 2 K) ^ u.val := by
                rw [← pow_succ', Nat.sub_add_cancel hu_pos]

end HomogDAG

/-! ### Homogenizing an Arithmetic Program into a `HomogDAG` -/

/-- Mutable builder for `HomogDAG` supporting appending one node at a time while preserving
values, formal degrees `≤ d`, and scale-constant sets. -/
structure HomogBuilder (m d : ℕ) where
  /-- Current homogeneous DAG. -/
  dag : HomogDAG m
  /-- Every node has formal degree at most `d`. -/
  fdeg_le : ∀ u : Fin dag.size, dag.fdeg u ≤ d

namespace HomogBuilder

variable {m d : ℕ}

/-- Empty homogeneous builder. -/
@[expose] def empty (m d : ℕ) : HomogBuilder m d where
  dag := ⟨0, Fin.elim0, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0⟩
  fdeg_le := fun v => v.elim0

/-- Append one node of formal degree `k` (`1 ≤ k ≤ d`) to `B`. -/
@[expose] def push (B : HomogBuilder m d) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (op : HomogOp m B.dag.size)
    (hop : match op with
      | .zero => True
      | .var _ => k = 1
      | .scale _ a => B.dag.fdeg a = k
      | .add a b => B.dag.fdeg a = k ∧ B.dag.fdeg b = k
      | .mul a b => B.dag.fdeg b ≤ B.dag.fdeg a ∧ B.dag.fdeg a + B.dag.fdeg b = k) :
    HomogBuilder m d where
  dag :=
    { size := B.dag.size + 1
      fdeg := fun v => if h : v.val < B.dag.size then B.dag.fdeg ⟨v.val, h⟩ else k
      fdeg_pos := fun v => by
        by_cases h : v.val < B.dag.size
        · simp [h, B.dag.fdeg_pos]
        · simp [h, hk1]
      op := fun v =>
        if h : v.val = B.dag.size then op.cast h.symm
        else B.dag.op ⟨v.val, by omega⟩
      op_deg := fun v => by
        by_cases h : v.val = B.dag.size
        · have hv : v = Fin.last B.dag.size := Fin.ext h
          subst hv
          simp only [Fin.val_last, dite_true, HomogOp.cast_rfl, lt_irrefl, dite_false]
          cases op with
          | zero => trivial
          | var i => exact hop
          | scale q a => simpa [a.isLt] using hop
          | add a b => simpa [a.isLt, b.isLt] using hop
          | mul a b => simpa [a.isLt, b.isLt] using hop
        · have hlt : v.val < B.dag.size := by omega
          simp only [h, dite_false, hlt, dite_true]
          have hprev := B.dag.op_deg ⟨v.val, hlt⟩
          cases hcur : B.dag.op ⟨v.val, hlt⟩ with
          | zero => trivial
          | var i => simpa [hcur] using hprev
          | scale q a => simpa [hcur, lt_trans a.isLt hlt] using hprev
          | add a b => simpa [hcur, lt_trans a.isLt hlt, lt_trans b.isLt hlt] using hprev
          | mul a b => simpa [hcur, lt_trans a.isLt hlt, lt_trans b.isLt hlt] using hprev }
  fdeg_le := fun v => by
    by_cases h : v.val < B.dag.size
    · simp [h, B.fdeg_le]
    · simp [h, hkd]

theorem val_push_cast (B : HomogBuilder m d) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (op : HomogOp m B.dag.size) (hop) (u : Fin B.dag.size) :
    (B.push k hk1 hkd op hop).dag.val u.castSucc = B.dag.val u := by
  suffices hgen : ∀ n : ℕ, ∀ u : Fin B.dag.size, u.val < n →
      (B.push k hk1 hkd op hop).dag.val u.castSucc = B.dag.val u from
    hgen (u.val + 1) u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hun
    let B' := B.push k hk1 hkd op hop
    have hne : u.val ≠ B.dag.size := Nat.ne_of_lt u.isLt
    have hop_eq : B'.dag.op u.castSucc = B.dag.op u := by simp [B', HomogBuilder.push, hne]
    refine (HomogDAG.val_eq B'.dag u.castSucc).trans ?_
    rw [HomogDAG.val_eq B.dag u]
    cases hcur : B.dag.op u with
    | zero => simp [hop_eq, hcur]
    | var i => simp [hop_eq, hcur]
    | scale q a =>
      simp only [hop_eq, hcur]
      congr 1
      exact ih ⟨a.val, lt_trans a.isLt u.isLt⟩ (by dsimp only; have := a.isLt; omega)
    | add a b =>
      simp only [hop_eq, hcur]
      congr 1
      · exact ih ⟨a.val, lt_trans a.isLt u.isLt⟩ (by dsimp only; have := a.isLt; omega)
      · exact ih ⟨b.val, lt_trans b.isLt u.isLt⟩ (by dsimp only; have := b.isLt; omega)
    | mul a b =>
      simp only [hop_eq, hcur]
      congr 1
      · exact ih ⟨a.val, lt_trans a.isLt u.isLt⟩ (by dsimp only; have := a.isLt; omega)
      · exact ih ⟨b.val, lt_trans b.isLt u.isLt⟩ (by dsimp only; have := b.isLt; omega)

theorem fdeg_push_cast (B : HomogBuilder m d) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (op : HomogOp m B.dag.size) (hop) (u : Fin B.dag.size) :
    (B.push k hk1 hkd op hop).dag.fdeg u.castSucc = B.dag.fdeg u := by
  simp [HomogBuilder.push, u.isLt]

theorem fdeg_push_last (B : HomogBuilder m d) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (op : HomogOp m B.dag.size) (hop) :
    (B.push k hk1 hkd op hop).dag.fdeg (Fin.last B.dag.size) = k := by
  simp [HomogBuilder.push]

theorem val_push_last (B : HomogBuilder m d) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (op : HomogOp m B.dag.size) (hop) :
    (B.push k hk1 hkd op hop).dag.val (Fin.last B.dag.size) =
      match op with
      | .zero => 0
      | .var i => X i
      | .scale q a => C q * B.dag.val a
      | .add a b => B.dag.val a + B.dag.val b
      | .mul a b => B.dag.val a * B.dag.val b := by
  refine (HomogDAG.val_eq (B.push k hk1 hkd op hop).dag (Fin.last B.dag.size)).trans ?_
  have hop_last : (B.push k hk1 hkd op hop).dag.op (Fin.last B.dag.size) = op := by
    simp [HomogBuilder.push]
  cases op with
  | zero => simp [hop_last]
  | var i => simp [hop_last]
  | scale q a =>
    simp only [hop_last]
    congr 1
    exact B.val_push_cast k hk1 hkd _ hop a
  | add a b =>
    simp only [hop_last]
    congr 1
    · exact B.val_push_cast k hk1 hkd _ hop a
    · exact B.val_push_cast k hk1 hkd _ hop b
  | mul a b =>
    simp only [hop_last]
    congr 1
    · exact B.val_push_cast k hk1 hkd _ hop a
    · exact B.val_push_cast k hk1 hkd _ hop b

/-- `B.HasNode f k` holds when `B.dag` contains a node of formal degree `k` computing `f`. -/
@[expose] def HasNode (B : HomogBuilder m d) (f : MvPolynomial (Fin m) ℚ) (k : ℕ) : Prop :=
  ∃ u : Fin B.dag.size, B.dag.fdeg u = k ∧ B.dag.val u = f

/-- `B₂` extends `B₁` if every `(f, k)` computed in `B₁` is still computed in `B₂`. -/
@[expose] def Extends (B₁ B₂ : HomogBuilder m d) : Prop :=
  ∀ f k, B₁.HasNode f k → B₂.HasNode f k

/-- Every `scale q` weight in `B.dag` belongs to `S`. -/
@[expose] def ScalesIn (B : HomogBuilder m d) (S : Set ℚ) : Prop :=
  ∀ u : Fin B.dag.size, ∀ q : ℚ, ∀ a : Fin u.val, B.dag.op u = .scale q a → q ∈ S

theorem scale_push (B : HomogBuilder m d) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (op : HomogOp m B.dag.size) (hop) {S : Set ℚ} (hB : B.ScalesIn S)
    (hopS : ∀ q : ℚ, ∀ a : Fin B.dag.size, op = .scale q a → q ∈ S) :
    (B.push k hk1 hkd op hop).ScalesIn S := by
  intro u q a hu
  by_cases hlast : u.val = B.dag.size
  · have hv : u = Fin.last B.dag.size := Fin.ext hlast
    subst hv
    simp only [HomogBuilder.push, Fin.val_last, dite_true, HomogOp.cast_rfl] at hu
    exact hopS q a hu
  · have hlt : u.val < B.dag.size := by
      have hu_lt : u.val < B.dag.size + 1 := u.isLt
      omega
    simp only [HomogBuilder.push, hlast, dite_false] at hu
    exact hB ⟨u.val, hlt⟩ q a hu

theorem extends_push (B : HomogBuilder m d) (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (op : HomogOp m B.dag.size) (hop) :
    B.Extends (B.push k hk1 hkd op hop) := by
  intro f r ⟨u, hud, huv⟩
  exact ⟨u.castSucc, by rw [B.fdeg_push_cast, hud], by rw [B.val_push_cast, huv]⟩

theorem exists_push_add (B : HomogBuilder m d) {f g : MvPolynomial (Fin m) ℚ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) {S : Set ℚ} (hS : B.ScalesIn S)
    (hf : B.HasNode f k) (hg : B.HasNode g k) :
    ∃ B' : HomogBuilder m d, B'.dag.size = B.dag.size + 1 ∧ B.Extends B' ∧ B'.ScalesIn S ∧
      B'.HasNode (f + g) k := by
  obtain ⟨u, hud, huv⟩ := hf
  obtain ⟨v, hvd, hvv⟩ := hg
  refine ⟨B.push k hk1 hkd (.add u v) ⟨hud, hvd⟩, rfl, B.extends_push _ _ _ _ _,
    B.scale_push _ _ _ _ _ hS (by simp),
    ⟨Fin.last B.dag.size, B.fdeg_push_last _ _ _ _ _, ?_⟩⟩
  rw [B.val_push_last]; dsimp only; rw [huv, hvv]

theorem exists_push_scale (B : HomogBuilder m d) {f : MvPolynomial (Fin m) ℚ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (q : ℚ) {S : Set ℚ}
    (hS : B.ScalesIn S) (hq : q ∈ S) (hf : B.HasNode f k) :
    ∃ B' : HomogBuilder m d, B'.dag.size = B.dag.size + 1 ∧ B.Extends B' ∧ B'.ScalesIn S ∧
      B'.HasNode (C q * f) k := by
  obtain ⟨u, hud, huv⟩ := hf
  refine ⟨B.push k hk1 hkd (.scale q u) hud, rfl, B.extends_push _ _ _ _ _,
    B.scale_push _ _ _ _ _ hS (fun q' _ h => by cases h; exact hq),
    ⟨Fin.last B.dag.size, B.fdeg_push_last _ _ _ _ _, ?_⟩⟩
  rw [B.val_push_last]; dsimp only; rw [huv]

theorem exists_push_mul (B : HomogBuilder m d) {f g : MvPolynomial (Fin m) ℚ}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hkd : k₁ + k₂ ≤ d)
    {S : Set ℚ} (hS : B.ScalesIn S) (hf : B.HasNode f k₁) (hg : B.HasNode g k₂) :
    ∃ B' : HomogBuilder m d, B'.dag.size = B.dag.size + 1 ∧ B.Extends B' ∧ B'.ScalesIn S ∧
      B'.HasNode (f * g) (k₁ + k₂) := by
  obtain ⟨u, hud, huv⟩ := hf
  obtain ⟨v, hvd, hvv⟩ := hg
  by_cases hle : k₂ ≤ k₁
  · refine ⟨B.push (k₁ + k₂) (by omega) hkd (.mul u v) ⟨by omega, by omega⟩, rfl,
      B.extends_push _ _ _ _ _, B.scale_push _ _ _ _ _ hS (by simp),
      ⟨Fin.last B.dag.size, B.fdeg_push_last _ _ _ _ _, ?_⟩⟩
    rw [B.val_push_last]; dsimp only; rw [huv, hvv]
  · refine ⟨B.push (k₁ + k₂) (by omega) hkd (.mul v u) ⟨by omega, by omega⟩, rfl,
      B.extends_push _ _ _ _ _, B.scale_push _ _ _ _ _ hS (by simp),
      ⟨Fin.last B.dag.size, B.fdeg_push_last _ _ _ _ _, ?_⟩⟩
    rw [B.val_push_last]; dsimp only; rw [huv, hvv, mul_comm]

theorem exists_push_zero (B : HomogBuilder m d) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {S : Set ℚ} (hS : B.ScalesIn S) :
    ∃ B' : HomogBuilder m d, B'.dag.size = B.dag.size + 1 ∧ B.Extends B' ∧ B'.ScalesIn S ∧
      B'.HasNode 0 k :=
  ⟨B.push k hk1 hkd .zero trivial, rfl, B.extends_push _ _ _ _ _,
    B.scale_push _ _ _ _ _ hS (by simp),
    ⟨Fin.last B.dag.size, B.fdeg_push_last _ _ _ _ _, B.val_push_last _ _ _ _ _⟩⟩

theorem exists_push_var (B : HomogBuilder m d) (hd : 1 ≤ d) (i : Fin m)
    {S : Set ℚ} (hS : B.ScalesIn S) :
    ∃ B' : HomogBuilder m d, B'.dag.size = B.dag.size + 1 ∧ B.Extends B' ∧ B'.ScalesIn S ∧
      B'.HasNode (X i) 1 :=
  ⟨B.push 1 le_rfl hd (.var i) rfl, rfl, B.extends_push _ _ _ _ _,
    B.scale_push _ _ _ _ _ hS (by simp),
    ⟨Fin.last B.dag.size, B.fdeg_push_last _ _ _ _ _, B.val_push_last _ _ _ _ _⟩⟩

end HomogBuilder

/-- The degree-0 homogeneous component of `f` is `C (eval 0 f)`. -/
theorem homogeneousComponent_zero_eq_eval_zero {m : ℕ} (f : MvPolynomial (Fin m) ℚ) :
    homogeneousComponent 0 f = C (MvPolynomial.eval 0 f) := by
  ext α
  rw [coeff_homogeneousComponent, coeff_C]
  have hconst : MvPolynomial.eval 0 f = f.coeff 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [hconst]
  by_cases hα : α = 0
  · subst hα; simp
  · have hdeg_ne : α.degree ≠ 0 := by
      intro h0
      apply hα
      ext i
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hi : i ∈ α.support
      · have hle : α i ≤ ∑ j ∈ α.support, α j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        change ∑ j ∈ α.support, α j = 0 at h0
        omega
      · exact Finsupp.notMem_support_iff.mp hi
    simp [hdeg_ne, Ne.symm hα]

/-- The degree-`k` homogeneous component of `X i` is `X i` for `k = 1` and `0` otherwise. -/
theorem homogeneousComponent_X {m : ℕ} (k : ℕ) (i : Fin m) :
    homogeneousComponent k (X i : MvPolynomial (Fin m) ℚ) = if k = 1 then X i else 0 := by
  ext α
  rw [coeff_homogeneousComponent]
  by_cases hk : k = 1
  · subst hk
    simp only [ite_true]
    by_cases hα : α = Finsupp.single i 1
    · subst hα; simp [Finsupp.degree_single]
    · simp [MvPolynomial.coeff_X, Ne.symm hα]
  · simp only [hk, ite_false, AddMonoidAlgebra.coeff_zero]
    by_cases hα : α = Finsupp.single i 1
    · subst hα; simp [Finsupp.degree_single, Ne.symm hk]
    · simp [MvPolynomial.coeff_X, Ne.symm hα]

/-- Every positive-degree homogeneous component of a constant `C q` is `0`. -/
theorem homogeneousComponent_C {m : ℕ} (k : ℕ) (q : ℚ) (hk : 1 ≤ k) :
    homogeneousComponent k (C q : MvPolynomial (Fin m) ℚ) = 0 := by
  ext α
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  by_cases hα : α = 0
  · subst hα; simp [show (0 : ℕ) ≠ k by omega]
  · simp [coeff_C, Ne.symm hα]

/-- Convolution formula for homogeneous components of a product of multivariate polynomials. -/
theorem homogeneousComponent_mul_eq_sum {m : ℕ} (k : ℕ) (f₁ f₂ : MvPolynomial (Fin m) ℚ) :
    homogeneousComponent k (f₁ * f₂) =
      ∑ ij ∈ Finset.antidiagonal k,
        homogeneousComponent ij.1 f₁ * homogeneousComponent ij.2 f₂ := by
  ext α
  rw [coeff_homogeneousComponent, coeff_mul, MvPolynomial.coeff_sum]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  by_cases hα : α.degree = k
  · simp only [hα, ite_true]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq : ab.1 + ab.2 = α := Finset.mem_antidiagonal.mp hab
    have hdeg_add : ab.1.degree + ab.2.degree = k := by
      rw [← hα, ← hab_eq, map_add]
    rw [Finset.sum_eq_single (ab.1.degree, ab.2.degree)]
    · simp
    · intro ij hij hne
      have hne' : ab.1.degree ≠ ij.1 ∨ ab.2.degree ≠ ij.2 := by
        by_contra h; push Not at h
        exact hne (Prod.ext h.1.symm h.2.symm)
      rcases hne' with h1 | h2
      · simp [h1]
      · simp [h2]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hdeg_add) hnot
  · simp only [hα, ite_false]
    symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hab_eq : ab.1 + ab.2 = α := Finset.mem_antidiagonal.mp hab
    have hdeg_ne : ab.1.degree + ab.2.degree ≠ k := by
      rw [← map_add, hab_eq]; exact hα
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hij_eq : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ab.1.degree = ij.1
    · have h2 : ab.2.degree ≠ ij.2 := by omega
      simp [h1, h2]
    · simp [h1]

private theorem trace_gate_last_eq {σ : Signature} {U : Type*} {m g : ℕ}
    (p : Program σ m g) (line : Line σ m g) (I : Interpretation σ U) (x : Fin m → U) :
    (p.gate line).trace I x (.gate (Fin.last g)) = line.eval I x (p.eval I x) := by
  change (p.gate line).eval I x (Fin.last g) = _
  exact Program.eval_gate_last p line I x

/-- Homogenize any `Program (arithSignature ℚ) m g` up to degree `d ≥ 1` into a `HomogBuilder` of
size `≤ (g + 1) * (2 * d² + 4 * d + 2)`, where every `scale` constant is `eval 0 (wire w)` for
some wire `w` of `p`. -/
theorem homogenize_program {m d : ℕ} (hd : 1 ≤ d) :
    ∀ {g : ℕ} (p : Program (arithSignature ℚ) m g),
      let S0 : Set ℚ := Set.range fun w : Wire m g =>
        MvPolynomial.eval 0 (p.trace (arithInterpretationWith ℚ C) X w)
      ∃ B : HomogBuilder m d,
        B.dag.size ≤ (g + 1) * (2 * d ^ 2 + 4 * d + 2) ∧
        B.ScalesIn S0 ∧
        (∀ w : Wire m g, ∀ k : ℕ, 1 ≤ k → k ≤ d →
          (∀ i : Fin m, w ≠ .input i) →
          B.HasNode (homogeneousComponent k (p.trace (arithInterpretationWith ℚ C) X w)) k) := by
  intro g p
  induction p with
  | empty =>
    refine ⟨HomogBuilder.empty m d, by simp [HomogBuilder.empty], fun u => u.elim0, ?_⟩
    intro w _ _ _ hnot
    cases w with
    | input i => exact absurd rfl (hnot i)
    | gate j => exact j.elim0
  | @gate g p line ih =>
    obtain ⟨B, hBsize, hBscales, hBhas⟩ := ih
    let S0' : Set ℚ := Set.range fun w : Wire m (g + 1) =>
      MvPolynomial.eval 0 ((p.gate line).trace (arithInterpretationWith ℚ C) X w)
    have hS0_sub : (Set.range fun w : Wire m g =>
        MvPolynomial.eval 0 (p.trace (arithInterpretationWith ℚ C) X w)) ⊆ S0' := by
      rintro q ⟨w, rfl⟩
      exact ⟨w.castSucc, by simp [Program.trace_gate_castSucc]⟩
    have hBscales' : B.ScalesIn S0' := fun u q a h => hS0_sub (hBscales u q a h)
    have ensure_wire : ∀ (B₁ : HomogBuilder m d) (w : Wire m g),
        B.Extends B₁ → B₁.ScalesIn S0' →
        ∃ B₂ : HomogBuilder m d, B₂.dag.size ≤ B₁.dag.size + d ∧ B₁.Extends B₂ ∧
          B₂.ScalesIn S0' ∧ ∀ k : ℕ, 1 ≤ k → k ≤ d →
            B₂.HasNode (homogeneousComponent k
              (p.trace (arithInterpretationWith ℚ C) X w)) k := by
      intro B₁ w hBB₁ hS₁
      cases w with
      | gate j =>
        exact ⟨B₁, Nat.le_add_right _ _, fun _ _ h => h, hS₁,
          fun k hk1 hkd => hBB₁ _ _ (hBhas (.gate j) k hk1 hkd (fun _ h => by cases h))⟩
      | input i =>
        have hstep : ∀ r : ℕ, r ≤ d → ∃ B₂ : HomogBuilder m d,
            B₂.dag.size ≤ B₁.dag.size + r ∧ B₁.Extends B₂ ∧ B₂.ScalesIn S0' ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ r →
              B₂.HasNode (homogeneousComponent k (X i)) k := by
          intro r hr
          induction r with
          | zero => exact ⟨B₁, by simp, fun _ _ h => h, hS₁, fun k hk1 hk0 => by omega⟩
          | succ r ihr =>
            obtain ⟨B₂, hs₂, he₂, hS₂, hw₂⟩ := ihr (by omega)
            by_cases hr0 : r = 0
            · subst hr0
              obtain ⟨B₃, hs₃, he₃, hS₃, hvar⟩ := B₂.exists_push_var hd i hS₂
              refine ⟨B₃, by omega, fun f t h => he₃ _ _ (he₂ _ _ h), hS₃, fun k hk1 hk1' => ?_⟩
              have hk : k = 1 := by omega
              subst hk; simpa [homogeneousComponent_X] using hvar
            · obtain ⟨B₃, hs₃, he₃, hS₃, hzero⟩ :=
                B₂.exists_push_zero (k := r + 1) (by omega) hr hS₂
              refine ⟨B₃, by omega, fun f t h => he₃ _ _ (he₂ _ _ h), hS₃, fun k hk1 hkr => ?_⟩
              by_cases hkr' : k ≤ r
              · exact he₃ _ _ (hw₂ k hk1 hkr')
              · have hk : k = r + 1 := by omega
                subst hk; simpa [homogeneousComponent_X, hr0] using hzero
        simpa [Program.trace_input] using hstep d le_rfl
    have hnew : ∃ B' : HomogBuilder m d,
        B'.dag.size ≤ B.dag.size + (2 * d ^ 2 + 4 * d + 2) ∧
        B.Extends B' ∧ B'.ScalesIn S0' ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ d →
          B'.HasNode (homogeneousComponent k
            (line.eval (arithInterpretationWith ℚ C) X
              (p.eval (arithInterpretationWith ℚ C) X))) k := by
      cases hop : line.op with
      | const q =>
        have hloop : ∀ r : ℕ, r ≤ d → ∃ B₁ : HomogBuilder m d,
            B₁.dag.size ≤ B.dag.size + r ∧ B.Extends B₁ ∧ B₁.ScalesIn S0' ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ r → B₁.HasNode 0 k := by
          intro r hr
          induction r with
          | zero => exact ⟨B, by simp, fun _ _ h => h, hBscales', fun k h1 h2 => by omega⟩
          | succ r ihr =>
            obtain ⟨B₁, hs₁, he₁, hS₁, hw₁⟩ := ihr (by omega)
            obtain ⟨B₂, hs₂, he₂, hS₂, hz⟩ := B₁.exists_push_zero (k := r + 1) (by omega) hr hS₁
            refine ⟨B₂, by omega, fun f t h => he₂ _ _ (he₁ _ _ h), hS₂, fun k h1 h2 => ?_⟩
            by_cases hle : k ≤ r
            · exact he₂ _ _ (hw₁ k h1 hle)
            · have : k = r + 1 := by omega
              subst this; exact hz
        obtain ⟨B₁, hs₁, he₁, hS₁, hw₁⟩ := hloop d le_rfl
        refine ⟨B₁, by nlinarith, he₁, hS₁, fun k hk1 hkd => ?_⟩
        have hev : line.eval (arithInterpretationWith ℚ C) X
            (p.eval (arithInterpretationWith ℚ C) X) = C q := by
          cases line with
          | mk op' wires' =>
            dsimp only at hop
            subst hop; rfl
        rw [hev, homogeneousComponent_C k q hk1]
        exact hw₁ k hk1 hkd
      | add =>
        let w₁ := line.wires (hop ▸ (0 : Fin 2))
        let w₂ := line.wires (hop ▸ (1 : Fin 2))
        obtain ⟨B₁, hs₁, he₁, hS₁, hw₁⟩ := ensure_wire B w₁ (fun _ _ h => h) hBscales'
        obtain ⟨B₂, hs₂, he₂, hS₂, hw₂⟩ := ensure_wire B₁ w₂ he₁ hS₁
        have hloop : ∀ r : ℕ, r ≤ d → ∃ B₃ : HomogBuilder m d,
            B₃.dag.size ≤ B₂.dag.size + r ∧ B₂.Extends B₃ ∧ B₃.ScalesIn S0' ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ r →
              B₃.HasNode (homogeneousComponent k
                (p.trace (arithInterpretationWith ℚ C) X w₁ +
                 p.trace (arithInterpretationWith ℚ C) X w₂)) k := by
          intro r hr
          induction r with
          | zero => exact ⟨B₂, by simp, fun _ _ h => h, hS₂, fun k h1 h2 => by omega⟩
          | succ r ihr =>
            obtain ⟨B₃, hs₃, he₃, hS₃, hprev⟩ := ihr (by omega)
            obtain ⟨B₄, hs₄, he₄, hS₄, hadd⟩ := B₃.exists_push_add (k := r + 1) (by omega) hr hS₃
              (he₃ _ _ (he₂ _ _ (hw₁ (r + 1) (by omega) hr)))
              (he₃ _ _ (hw₂ (r + 1) (by omega) hr))
            refine ⟨B₄, by omega, fun f t h => he₄ _ _ (he₃ _ _ h), hS₄, fun k h1 h2 => ?_⟩
            by_cases hle : k ≤ r
            · exact he₄ _ _ (hprev k h1 hle)
            · have : k = r + 1 := by omega
              subst this; simpa [map_add] using hadd
        obtain ⟨B₃, hs₃, he₃, hS₃, hw₃⟩ := hloop d le_rfl
        refine ⟨B₃, by nlinarith, fun f t h => he₃ _ _ (he₂ _ _ (he₁ _ _ h)), hS₃,
          fun k hk1 hkd => ?_⟩
        have hev : line.eval (arithInterpretationWith ℚ C) X
            (p.eval (arithInterpretationWith ℚ C) X) =
            p.trace (arithInterpretationWith ℚ C) X w₁ +
              p.trace (arithInterpretationWith ℚ C) X w₂ := by
          cases line with
          | mk op' wires' =>
            dsimp only at hop w₁ w₂
            subst hop; rfl
        rw [hev]
        exact hw₃ k hk1 hkd
      | mul =>
        let w₁ := line.wires (hop ▸ (0 : Fin 2))
        let w₂ := line.wires (hop ▸ (1 : Fin 2))
        let f₁ := p.trace (arithInterpretationWith ℚ C) X w₁
        let f₂ := p.trace (arithInterpretationWith ℚ C) X w₂
        let q₁ := MvPolynomial.eval 0 f₁
        let q₂ := MvPolynomial.eval 0 f₂
        have hq₁S : q₁ ∈ S0' := hS0_sub ⟨w₁, rfl⟩
        have hq₂S : q₂ ∈ S0' := hS0_sub ⟨w₂, rfl⟩
        obtain ⟨B₁, hs₁, he₁, hS₁, hw₁⟩ := ensure_wire B w₁ (fun _ _ h => h) hBscales'
        obtain ⟨B₂, hs₂, he₂, hS₂, hw₂⟩ := ensure_wire B₁ w₂ he₁ hS₁
        have hsingle : ∀ (Bcur : HomogBuilder m d) (k : ℕ), 1 ≤ k → k ≤ d →
            B₂.Extends Bcur → Bcur.ScalesIn S0' →
            ∃ Bnext : HomogBuilder m d, Bnext.dag.size ≤ Bcur.dag.size + (2 * k + 1) ∧
              Bcur.Extends Bnext ∧ Bnext.ScalesIn S0' ∧
              Bnext.HasNode (homogeneousComponent k (f₁ * f₂)) k := by
          intro Bcur k hk1 hkd hB₂c hSc
          obtain ⟨Ba, hsa, hea, hSa, hwa⟩ := Bcur.exists_push_scale hk1 hkd q₁ hSc hq₁S
            (hB₂c _ _ (hw₂ k hk1 hkd))
          obtain ⟨Bb, hsb, heb, hSb, hwb⟩ := Ba.exists_push_scale hk1 hkd q₂ hSa hq₂S
            (hea _ _ (hB₂c _ _ (he₂ _ _ (hw₁ k hk1 hkd))))
          obtain ⟨Bc, hsc, hec, hSc', hwc⟩ := Bb.exists_push_add hk1 hkd hSb (heb _ _ hwa) hwb
          have hacc : ∀ r : ℕ, r ≤ k - 1 → ∃ Bd : HomogBuilder m d,
              Bd.dag.size ≤ Bc.dag.size + 2 * r ∧ Bc.Extends Bd ∧ Bd.ScalesIn S0' ∧
              Bd.HasNode (C q₁ * homogeneousComponent k f₂ + C q₂ * homogeneousComponent k f₁ +
                ∑ i ∈ Finset.Icc 1 r,
                  homogeneousComponent i f₁ * homogeneousComponent (k - i) f₂) k := by
            intro r hr
            induction r with
            | zero =>
              refine ⟨Bc, by simp, fun _ _ h => h, hSc', ?_⟩
              simpa using hwc
            | succ r ihr =>
              obtain ⟨Bd, hsd, hed, hSd, hwd⟩ := ihr (by omega)
              have hi1 : 1 ≤ r + 1 := Nat.succ_pos r
              have hki1 : 1 ≤ k - (r + 1) := by omega
              have hsumk : (r + 1) + (k - (r + 1)) = k := by omega
              have hB₂d : B₂.Extends Bd :=
                fun f t h => hed _ _ (hec _ _ (heb _ _ (hea _ _ (hB₂c _ _ h))))
              obtain ⟨Be, hse, hee, hSe, hmul⟩ := Bd.exists_push_mul hi1 hki1 (by omega) hSd
                (hB₂d _ _ (he₂ _ _ (hw₁ (r + 1) hi1 (by omega))))
                (hB₂d _ _ (hw₂ (k - (r + 1)) hki1 (by omega)))
              rw [hsumk] at hmul
              obtain ⟨Bf, hsf, hef, hSf, hadd⟩ :=
                Be.exists_push_add hk1 hkd hSe (hee _ _ hwd) hmul
              refine ⟨Bf, by omega, fun f t h => hef _ _ (hee _ _ (hed _ _ h)), hSf, ?_⟩
              have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp)]
              have heq : (C q₁ * homogeneousComponent k f₂ + C q₂ * homogeneousComponent k f₁ +
                  ∑ i ∈ Finset.Icc 1 r,
                    homogeneousComponent i f₁ * homogeneousComponent (k - i) f₂) +
                  homogeneousComponent (r + 1) f₁ * homogeneousComponent (k - (r + 1)) f₂ =
                C q₁ * homogeneousComponent k f₂ + C q₂ * homogeneousComponent k f₁ +
                  (homogeneousComponent (r + 1) f₁ * homogeneousComponent (k - (r + 1)) f₂ +
                    ∑ i ∈ Finset.Icc 1 r,
                      homogeneousComponent i f₁ * homogeneousComponent (k - i) f₂) := by ring
              rwa [heq] at hadd
          obtain ⟨Bd, hsd, hed, hSd, hwd⟩ := hacc (k - 1) le_rfl
          refine ⟨Bd, by omega, fun f t h => hed _ _ (hec _ _ (heb _ _ (hea _ _ h))), hSd, ?_⟩
          have hconv : homogeneousComponent k (f₁ * f₂) =
              C q₁ * homogeneousComponent k f₂ + C q₂ * homogeneousComponent k f₁ +
              ∑ i ∈ Finset.Icc 1 (k - 1),
                homogeneousComponent i f₁ * homogeneousComponent (k - i) f₂ := by
            rw [homogeneousComponent_mul_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => homogeneousComponent i f₁ * homogeneousComponent j f₂) k]
            rw [Finset.sum_range_succ]
            have hkr : k = (k - 1) + 1 := by omega
            have hsplit : ∑ i ∈ Finset.range k,
                homogeneousComponent i f₁ * homogeneousComponent (k - i) f₂ =
                (∑ x ∈ Finset.range (k - 1),
                  homogeneousComponent (x + 1) f₁ * homogeneousComponent (k - (x + 1)) f₂) +
                homogeneousComponent 0 f₁ * homogeneousComponent k f₂ := by
              conv_lhs => rw [hkr]
              rw [Finset.sum_range_succ', Nat.sub_zero, ← hkr]
            rw [hsplit, Nat.sub_self, homogeneousComponent_zero_eq_eval_zero,
              homogeneousComponent_zero_eq_eval_zero]
            have hmid : ∑ x ∈ Finset.range (k - 1),
                homogeneousComponent (x + 1) f₁ * homogeneousComponent (k - (x + 1)) f₂ =
                ∑ i ∈ Finset.Icc 1 (k - 1),
                  homogeneousComponent i f₁ * homogeneousComponent (k - i) f₂ := by
              refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
              · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
              · intro x₁ _ x₂ _ h; omega
              · intro i hi; rw [Finset.mem_Icc] at hi
                exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro x _; rfl
            rw [hmid]
            ring
          rwa [← hconv] at hwd
        have hloop : ∀ r : ℕ, r ≤ d → ∃ B₃ : HomogBuilder m d,
            B₃.dag.size ≤ B₂.dag.size + r * (2 * d + 1) ∧ B₂.Extends B₃ ∧ B₃.ScalesIn S0' ∧
            ∀ k : ℕ, 1 ≤ k → k ≤ r → B₃.HasNode (homogeneousComponent k (f₁ * f₂)) k := by
          intro r hr
          induction r with
          | zero => exact ⟨B₂, by simp, fun _ _ h => h, hS₂, fun k h1 h2 => by omega⟩
          | succ r ihr =>
            obtain ⟨B₃, hs₃, he₃, hS₃, hprev⟩ := ihr (by omega)
            obtain ⟨B₄, hs₄, he₄, hS₄, hcur⟩ := hsingle B₃ (r + 1) (by omega) hr he₃ hS₃
            refine ⟨B₄, ?_, fun f t h => he₄ _ _ (he₃ _ _ h), hS₄, fun k h1 h2 => ?_⟩
            · simp only [Nat.add_mul, one_mul]; omega
            · by_cases hle : k ≤ r
              · exact he₄ _ _ (hprev k h1 hle)
              · have : k = r + 1 := by omega
                subst this; exact hcur
        obtain ⟨B₃, hs₃, he₃, hS₃, hw₃⟩ := hloop d le_rfl
        refine ⟨B₃, by nlinarith, fun f t h => he₃ _ _ (he₂ _ _ (he₁ _ _ h)), hS₃,
          fun k hk1 hkd => ?_⟩
        have hev : line.eval (arithInterpretationWith ℚ C) X
            (p.eval (arithInterpretationWith ℚ C) X) = f₁ * f₂ := by
          cases line with
          | mk op' wires' =>
            dsimp only at hop w₁ w₂ f₁ f₂
            subst hop; rfl
        rw [hev]
        exact hw₃ k hk1 hkd
    obtain ⟨B', hB'size, hB'ext, hB'scales, hB'new⟩ := hnew
    refine ⟨B', ?_, hB'scales, fun w k hk1 hkd hnot => ?_⟩
    · simp only [Nat.add_mul, one_mul]; nlinarith
    · cases w with
      | input i => exact absurd rfl (hnot i)
      | gate j =>
        induction j using Fin.lastCases with
        | last => simpa [trace_gate_last_eq] using hB'new k hk1 hkd
        | cast j' =>
          have := hB'ext _ _ (hBhas (.gate j') k hk1 hkd (fun _ h => by cases h))
          simpa [Program.trace_gate_castSucc] using this

end Papers.arxiv_2504_17020
