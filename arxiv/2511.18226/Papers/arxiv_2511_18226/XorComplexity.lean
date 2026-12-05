module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buji Xu, Xiaoming Sun, "Utilizing Circulant
   Structure to Optimize the Implementations of Linear Layers", arXiv:2511.18226,
   https://arxiv.org/abs/2511.18226. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Complexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_18226.Elementary

import Cslib.Computability.Circuit.Composition
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# XOR Counts, Circuit Depth, Layered Quantum Depth, and Cost Functions

This module formalizes the complexity definitions and properties in Section 2 (`main.tex:146-168`)
and the heuristic cost functions of Section 3 (`main.tex:185-190, 208-215`) of Buji Xu and
Xiaoming Sun, *Utilizing Circulant Structure to Optimize the Implementations of Linear Layers*
(`arXiv:2511.18226`).

## Main definitions

* `XorOp`, `xorSignature`, `xorInterpretation`: the single-gate binary XOR basis over $\mathbb{F}_2$
  using `Cslib.Circuits.Circuit`.
* `IsGXorImpl`, `gXorECount`, `gXorCount`: the general XOR (g-XOR) implementation and minimal
  g-XOR count (`main.tex:146-151`), realized via `Cslib.Circuits.ecomplexity`.
* `IsSXorImpl`, `IsSXorImplUpToPerm`, `sXorCount`, `sXorCountUpToPerm`: in-place XOR (s-XOR)
  implementations and minimal s-XOR counts (`main.tex:153-158`).
* `IsParallelLayer`, `IsValidLayered`, `layeredGateCount`, `asapQuantumDepth`: parallel layered
  CNOT circuits and ASAP quantum depth.
* `hSum`, `hSumTotal`, `hProd`, `hProdTotal`, `hSq`, `hProdHat`, `hSqHat`: the cost functions of
  de Brugière et al. and Shi–Feng (`main.tex:185-190, 208-215`).

## Main results

* `gXorECount_ne_top_iff`: an $m \times n$ matrix over $\mathbb{F}_2$ admits a g-XOR circuit iff
  `0 < n ∨ m = 0`.
* `gXorCount_le_sXorCountUpToPerm`, `sXorCountUpToPerm_le_sXorCount`: every in-place s-XOR
  implementation (even up to output rewiring) yields a g-XOR circuit of the same gate count.
* `wireDepths_input_eq_zero`, `circuit_depth_eq_sup`, `xorLine_depth_eq_max_add_one`:
  Definition of Depth (`main.tex:160-164`) and Property 1 (`main.tex:166-168`).
* `asapQuantumDepth_flatten_le`: ASAP quantum depth is bounded by the number of valid parallel
  layers.
-/

public section

namespace Papers.arxiv_2511_18226

open Matrix Cslib.Circuits

/-! ### g-XOR circuits via `Cslib.Circuits` (`main.tex:146-151`) -/

section GXor

/-- The single binary XOR gate operation symbol. -/
inductive XorOp where
  /-- Binary XOR gate `x ⊕ y`. -/
  | xor
  deriving DecidableEq

/-- The circuit signature consisting of a single binary XOR gate. -/
abbrev xorSignature : Signature where
  Op := XorOp
  Arity _ := 2

/-- The $\mathbb{F}_2$ interpretation of `xorSignature` as addition in `ZMod 2`. -/
def xorInterpretation : Interpretation xorSignature (ZMod 2)
  | .xor, args => args 0 + args 1

/-- A g-XOR implementation of an $m \times n$ matrix `M` over $\mathbb{F}_2$ (`main.tex:146-151`):
a straight-line XOR circuit computing `x ↦ M *ᵥ x`. -/
def IsGXorImpl {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (c : Cslib.Circuits.Circuit xorSignature n m) : Prop :=
  c.Computes xorInterpretation M.mulVec

/-- The extended g-XOR count of `M` in `ℕ∞`, equal to `Cslib.Circuits.ecomplexity`. -/
noncomputable def gXorECount {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ∞ :=
  ecomplexity xorInterpretation M.mulVec

/-- The minimal g-XOR count of `M` (`main.tex:150`). -/
noncomputable def gXorCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  (gXorECount M).toNat

/-- Helper: build an XOR circuit computing the sum of a nonempty list of input coordinates. -/
private def sumInputsCircuit {n : ℕ} (i₀ : Fin n) :
    List (Fin n) → Cslib.Circuits.Circuit xorSignature n 1
  | [] => ⟨.empty, fun _ => .input i₀⟩
  | j :: js =>
    let c := sumInputsCircuit i₀ js
    ⟨c.program.gate ⟨.xor, ![c.outputs 0, .input j]⟩,
      fun _ => .gate (Fin.last c.size)⟩

private theorem sumInputsCircuit_eval {n : ℕ} (i₀ : Fin n) (js : List (Fin n))
    (x : Fin n → ZMod 2) :
    (sumInputsCircuit i₀ js).eval xorInterpretation x 0 =
      x i₀ + (js.map x).sum := by
  induction js with
  | nil =>
    change (Program.empty : Program xorSignature n 0).trace xorInterpretation x (.input i₀) =
      x i₀ + 0
    simp
  | cons j js ih =>
    have hprev : (sumInputsCircuit i₀ js).program.trace xorInterpretation x
        ((sumInputsCircuit i₀ js).outputs 0) = x i₀ + (js.map x).sum := ih
    change ((sumInputsCircuit i₀ js).program.gate
        ⟨.xor, ![(sumInputsCircuit i₀ js).outputs 0, .input j]⟩).trace xorInterpretation x
        (.gate (Fin.last (sumInputsCircuit i₀ js).size)) =
      x i₀ + (x j + (js.map x).sum)
    simp only [Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval,
      xorInterpretation]
    change (sumInputsCircuit i₀ js).program.trace xorInterpretation x
        ((sumInputsCircuit i₀ js).outputs 0) + x j = x i₀ + (x j + (js.map x).sum)
    rw [hprev]
    abel

/-- Build an XOR circuit computing a single linear form `x ↦ v ⬝ᵥ x` when `0 < n`. -/
private def linearFormCircuit {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 2) :
    Cslib.Circuits.Circuit xorSignature n 1 :=
  match (List.finRange n).filter (fun j : Fin n => decide (v j = 1)) with
  | [] =>
    let i₀ : Fin n := ⟨0, hn⟩
    ⟨Program.empty.gate ⟨.xor, ![.input i₀, .input i₀]⟩, fun _ => .gate (Fin.last 0)⟩
  | j :: js => sumInputsCircuit j js

private theorem linearFormCircuit_computes {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 2) :
    (linearFormCircuit hn v).Computes xorInterpretation (single (fun x => v ⬝ᵥ x)) := by
  intro x
  funext k
  fin_cases k
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsum : v ⬝ᵥ x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => v j = 1), x j := by
    rw [dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hz2 (v j) with hv | hv <;> simp [hv]
  have hlist :
      (((List.finRange n).filter (fun j : Fin n => decide (v j = 1))).map x).sum = v ⬝ᵥ x := by
    rw [hsum]
    have hnd : ((List.finRange n).filter (fun j : Fin n => decide (v j = 1))).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.sum_toFinset _ hnd]
    congr 1
    ext j
    simp
  unfold linearFormCircuit
  cases h : (List.finRange n).filter (fun j : Fin n => decide (v j = 1)) with
  | nil =>
    rw [h] at hlist
    simp only [List.map_nil, List.sum_nil] at hlist
    rw [Cslib.Circuits.single_apply, ← hlist]
    change ((Program.empty : Program xorSignature n 0).gate
        ⟨XorOp.xor, ![.input ⟨0, hn⟩, .input ⟨0, hn⟩]⟩).trace
        xorInterpretation x (.gate (Fin.last 0)) = 0
    simp only [Program.trace_gateWire, Program.gateFunction_gate_last, Line.eval,
      xorInterpretation]
    change x ⟨0, hn⟩ + x ⟨0, hn⟩ = 0
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    exact h2 _
  | cons j js =>
    rw [h] at hlist
    simp only [List.map_cons, List.sum_cons] at hlist
    rw [Cslib.Circuits.single_apply, ← hlist]
    exact sumInputsCircuit_eval j js x

/-- Every $m \times n$ matrix over $\mathbb{F}_2$ with `0 < n ∨ m = 0` admits a g-XOR circuit
(`main.tex:146-151`). -/
theorem exists_gXorImpl {m n : ℕ} (h : 0 < n ∨ m = 0)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ c : Cslib.Circuits.Circuit xorSignature n m, IsGXorImpl M c := by
  induction m with
  | zero =>
    refine ⟨Cslib.Circuits.Circuit.wiring xorSignature Fin.elim0, fun x => funext fun i => ?_⟩
    exact i.elim0
  | succ m ih =>
    have hn : 0 < n := h.resolve_right (Nat.succ_ne_zero m)
    obtain ⟨c, hc⟩ := ih (Or.inl hn) (Matrix.of fun i j => M i.castSucc j)
    let d := linearFormCircuit hn (M (Fin.last m))
    have hd := linearFormCircuit_computes hn (M (Fin.last m))
    refine ⟨c.append d, fun x => ?_⟩
    rw [Cslib.Circuits.Circuit.eval_append, hc x, hd x]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [Fin.append_right_eq_snoc, Matrix.mulVec]
    · simp [Fin.append_right_eq_snoc, Matrix.mulVec, dotProduct]

/-- A matrix `M` over $\mathbb{F}_2$ has finite g-XOR complexity iff `0 < n ∨ m = 0`. -/
theorem gXorECount_ne_top_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    gXorECount M ≠ ⊤ ↔ 0 < n ∨ m = 0 := by
  rw [gXorECount, ecomplexity_ne_top_iff]
  constructor
  · rintro ⟨c, hc⟩
    by_contra h
    push Not at h
    rcases h with ⟨hn, hm⟩
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hstep : ∀ {r : ℕ}, Program xorSignature 0 r → r = 0 := by
      intro r pr
      induction pr with
      | empty => rfl
      | @gate r' pr' l' ih' =>
        have hr0 : r' = 0 := ih'
        subst hr0
        cases l'.wires 0 with
        | input i => exact i.elim0
        | gate g => exact g.elim0
    have hsize0 : c.size = 0 := hstep c.program
    have w0 : Wire 0 c.size := c.outputs ⟨0, hpos⟩
    rw [hsize0] at w0
    cases w0 with
    | input i => exact i.elim0
    | gate g => exact g.elim0
  · intro h
    exact exists_gXorImpl h M

/-- When `0 < n ∨ m = 0`, `gXorECount M` equals `(gXorCount M : ℕ∞)`. -/
theorem gXorECount_eq_natCast {m n : ℕ} (h : 0 < n ∨ m = 0)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    gXorECount M = (gXorCount M : ℕ∞) :=
  (ENat.natCast_toNat ((gXorECount_ne_top_iff M).mpr h)).symm

/-- Every g-XOR implementation of `M` has size at least `gXorCount M`. -/
theorem gXorCount_le_of_isGXorImpl {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {c : Cslib.Circuits.Circuit xorSignature n m} (hc : IsGXorImpl M c) :
    gXorCount M ≤ c.size := by
  have hle : gXorECount M ≤ c.size :=
    ecomplexity_le_of_computes c hc
  have hne : gXorECount M ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rw [← ENat.natCast_toNat hne] at hle
  exact_mod_cast hle

/-- The minimal g-XOR count is attained by some g-XOR circuit whenever `0 < n ∨ m = 0`. -/
theorem exists_isGXorImpl_size_eq_gXorCount {m n : ℕ} (h : 0 < n ∨ m = 0)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ c : Cslib.Circuits.Circuit xorSignature n m, IsGXorImpl M c ∧ c.size = gXorCount M := by
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_ecomplexity (exists_gXorImpl h M)
  refine ⟨c, hc, ?_⟩
  rw [gXorCount, gXorECount, ← hsize]
  simp

/-! ### s-XOR circuits and bridge to g-XOR (`main.tex:153-158`) -/

/-- An exact in-place s-XOR implementation of `M` (`main.tex:153-158`): a sequence of in-place XOR
instructions `x_i ← x_i ⊕ x_j` whose matrix equals `M`. -/
def IsSXorImpl {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (C : List (CNOTGate n)) : Prop :=
  CNOTGate.circuitMatrix C = M

/-- Characterization of `IsSXorImpl`. -/
theorem isSXorImpl_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)} {C : List (CNOTGate n)} :
    IsSXorImpl M C ↔ CNOTGate.circuitMatrix C = M :=
  Iff.rfl

/-- An in-place s-XOR implementation of `M` up to free output wire permutation (`main.tex:135`,
Tables 4 and 5). -/
def IsSXorImplUpToPerm {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (C : List (CNOTGate n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), CNOTGate.circuitMatrix C = σ.permMatrix (ZMod 2) * M

/-- Characterization of `IsSXorImplUpToPerm`. -/
theorem isSXorImplUpToPerm_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    {C : List (CNOTGate n)} :
    IsSXorImplUpToPerm M C ↔
      ∃ σ : Equiv.Perm (Fin n), CNOTGate.circuitMatrix C = σ.permMatrix (ZMod 2) * M :=
  Iff.rfl

/-- Minimal number of in-place XOR instructions to implement `A : GL (Fin n) (ZMod 2)` exactly
(`main.tex:157`). -/
noncomputable def sXorCount {n : ℕ} (A : GL (Fin n) (ZMod 2)) : ℕ :=
  sInf { k : ℕ | ∃ C : List (CNOTGate n), IsSXorImpl (A : Matrix (Fin n) (Fin n) (ZMod 2)) C ∧
    C.length = k }

/-- Minimal number of in-place XOR instructions to implement `A : GL (Fin n) (ZMod 2)` up to output
permutation (`main.tex:135, 157`). -/
noncomputable def sXorCountUpToPerm {n : ℕ} (A : GL (Fin n) (ZMod 2)) : ℕ :=
  sInf { k : ℕ | ∃ C : List (CNOTGate n),
    IsSXorImplUpToPerm (A : Matrix (Fin n) (Fin n) (ZMod 2)) C ∧ C.length = k }

theorem sXorCount_le_of_isSXorImpl {n : ℕ} {A : GL (Fin n) (ZMod 2)}
    {C : List (CNOTGate n)} (hC : IsSXorImpl (A : Matrix (Fin n) (Fin n) (ZMod 2)) C) :
    sXorCount A ≤ C.length :=
  Nat.sInf_le ⟨C, hC, rfl⟩

theorem sXorCountUpToPerm_le_of_isSXorImplUpToPerm {n : ℕ} {A : GL (Fin n) (ZMod 2)}
    {C : List (CNOTGate n)} (hC : IsSXorImplUpToPerm (A : Matrix (Fin n) (Fin n) (ZMod 2)) C) :
    sXorCountUpToPerm A ≤ C.length :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- Every `A : GL (Fin n) (ZMod 2)` attains `sXorCount A` (`main.tex:156-157`). -/
theorem exists_isSXorImpl_length_eq_sXorCount {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ C : List (CNOTGate n),
      IsSXorImpl (A : Matrix (Fin n) (Fin n) (ZMod 2)) C ∧ C.length = sXorCount A := by
  have hne : { k : ℕ | ∃ C : List (CNOTGate n),
      IsSXorImpl (A : Matrix (Fin n) (Fin n) (ZMod 2)) C ∧ C.length = k }.Nonempty := by
    rcases exists_cnot_circuit_eq_gl A with ⟨C, hC⟩
    exact ⟨C.length, C, hC, rfl⟩
  exact Nat.sInf_mem hne

/-- Every `A : GL (Fin n) (ZMod 2)` attains `sXorCountUpToPerm A`. -/
theorem exists_isSXorImplUpToPerm_length_eq {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ C : List (CNOTGate n),
      IsSXorImplUpToPerm (A : Matrix (Fin n) (Fin n) (ZMod 2)) C ∧
        C.length = sXorCountUpToPerm A := by
  have hne : { k : ℕ | ∃ C : List (CNOTGate n),
      IsSXorImplUpToPerm (A : Matrix (Fin n) (Fin n) (ZMod 2)) C ∧ C.length = k }.Nonempty := by
    rcases exists_cnot_circuit_eq_gl A with ⟨C, hC⟩
    exact ⟨C.length, C, ⟨1, by simpa using hC⟩, rfl⟩
  exact Nat.sInf_mem hne

/-- Allowing free output rewiring can only reduce or preserve the s-XOR count. -/
theorem sXorCountUpToPerm_le_sXorCount {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    sXorCountUpToPerm A ≤ sXorCount A := by
  rcases exists_isSXorImpl_length_eq_sXorCount A with ⟨C, hC, hlen⟩
  rw [← hlen]
  exact sXorCountUpToPerm_le_of_isSXorImplUpToPerm ⟨1, by rw [IsSXorImpl] at hC; simpa using hC⟩

/-- Build a straight-line XOR program from a reversed gate list (head gate executed last). -/
private def compileCNOTRev {n : ℕ} :
    (C : List (CNOTGate n)) →
      Σ' (_ : Program xorSignature n C.length), (Fin n → Wire n C.length)
  | [] => ⟨.empty, Wire.input⟩
  | g :: C =>
    let ⟨p, env⟩ := compileCNOTRev C
    let line : Line xorSignature n C.length := ⟨.xor, ![env g.target, env g.control]⟩
    let env' : Fin n → Wire n (C.length + 1) :=
      Function.update (Wire.castSucc ∘ env) g.target (.gate (Fin.last C.length))
    ⟨p.gate line, env'⟩

private theorem compileCNOTRev_trace {n : ℕ} (C : List (CNOTGate n)) (x : Fin n → ZMod 2) :
    ∀ i : Fin n, (compileCNOTRev C).1.trace xorInterpretation x ((compileCNOTRev C).2 i) =
      ((CNOTGate.circuitMatrix C.reverse) *ᵥ x) i := by
  induction C with
  | nil =>
    intro i
    simp [compileCNOTRev]
  | cons g C ih =>
    intro i
    simp only [List.reverse_cons, CNOTGate.circuitMatrix_append, CNOTGate.circuitMatrix_singleton]
    rw [← Matrix.mulVec_mulVec]
    set v := CNOTGate.circuitMatrix C.reverse *ᵥ x
    by_cases hi : i = g.target
    · subst hi
      simp only [compileCNOTRev, Function.update_self, Program.trace_gateWire,
        Program.gateFunction_gate_last]
      change (compileCNOTRev C).1.trace xorInterpretation x ((compileCNOTRev C).2 g.target) +
        (compileCNOTRev C).1.trace xorInterpretation x ((compileCNOTRev C).2 g.control) =
        (g.toMatrix *ᵥ v) g.target
      rw [ih g.target, ih g.control, CNOTGate.toMatrix_mulVec_target]
    · simp only [compileCNOTRev, Function.update_of_ne hi, Function.comp_apply,
        Program.trace_gate_castSucc]
      rw [ih i, CNOTGate.toMatrix_mulVec_of_ne g v hi]

/-- Compile an in-place CNOT circuit `C` together with output permutation `σ` into a g-XOR circuit
of size `C.length`. -/
def cnotToGXorCircuit {n : ℕ} (C : List (CNOTGate n)) (σ : Equiv.Perm (Fin n)) :
    Cslib.Circuits.Circuit xorSignature n n :=
  let ⟨p, env⟩ := compileCNOTRev C.reverse
  ⟨p, env ∘ (σ.symm : Fin n → Fin n)⟩

@[simp]
theorem cnotToGXorCircuit_size {n : ℕ} (C : List (CNOTGate n)) (σ : Equiv.Perm (Fin n)) :
    (cnotToGXorCircuit C σ).size = C.length := by
  simp [cnotToGXorCircuit]

/-- If `circuitMatrix C = σ.permMatrix (ZMod 2) * M`, then `cnotToGXorCircuit C σ` is a g-XOR
implementation of `M`. -/
theorem cnotToGXorCircuit_isGXorImpl {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    {C : List (CNOTGate n)} {σ : Equiv.Perm (Fin n)}
    (hC : CNOTGate.circuitMatrix C = σ.permMatrix (ZMod 2) * M) :
    IsGXorImpl M (cnotToGXorCircuit C σ) := by
  intro x
  funext i
  change (compileCNOTRev C.reverse).1.trace xorInterpretation x
      ((compileCNOTRev C.reverse).2 (σ.symm i)) = (M *ᵥ x) i
  have htr := compileCNOTRev_trace C.reverse x (σ.symm i)
  rw [List.reverse_reverse, hC] at htr
  rw [htr, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  simp

/-- The minimal g-XOR count of `A` is at most its s-XOR count (even up to output rewiring). -/
theorem gXorCount_le_sXorCountUpToPerm {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    gXorCount (A : Matrix (Fin n) (Fin n) (ZMod 2)) ≤ sXorCountUpToPerm A := by
  rcases exists_isSXorImplUpToPerm_length_eq A with ⟨C, ⟨σ, hC⟩, hlen⟩
  rw [← hlen, ← cnotToGXorCircuit_size C σ]
  exact gXorCount_le_of_isGXorImpl (cnotToGXorCircuit_isGXorImpl hC)

/-- The minimal g-XOR count of `A` is at most its exact s-XOR count. -/
theorem gXorCount_le_sXorCount {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    gXorCount (A : Matrix (Fin n) (Fin n) (ZMod 2)) ≤ sXorCount A :=
  (gXorCount_le_sXorCountUpToPerm A).trans (sXorCountUpToPerm_le_sXorCount A)

end GXor

/-! ### Circuit Depth and Property 1 (`main.tex:160-168`) -/

section Depth

/-- Helper: `Fin.foldl m (fun acc k => max acc (f k)) init = max init (Finset.univ.sup f)`. -/
private theorem fin_foldl_max_eq_sup {m : ℕ} (f : Fin m → ℕ) (init : ℕ) :
    Fin.foldl m (fun acc k => max acc (f k)) init = max init (Finset.univ.sup f) := by
  induction m generalizing init with
  | zero =>
    simp [Fin.foldl_zero]
  | succ m ih =>
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert (Fin.last m) (Finset.univ.image Fin.castSucc) := by
      ext x
      refine Fin.lastCases ?_ (fun y => ?_) x
      · simp
      · simp
    rw [Fin.foldl_succ_last, ih, huniv, Finset.sup_insert, Finset.sup_image]
    simp only [Function.comp_def, max_assoc]
    rw [max_comm (f (Fin.last m))]

/-- **Definition of Depth (`main.tex:162`)**: Every input node has depth `0`. -/
@[simp]
theorem wireDepths_input_eq_zero {σ : Signature} {n g : ℕ} (p : Program σ n g) (i : Fin n) :
    p.wireDepths (.input i) = 0 :=
  rfl

/-- **Definition of Depth (`main.tex:163`)**: The depth of a circuit equals the maximum depth of
all output nodes: `d(I) = max_{0 ≤ i < m} d(y_i)`. -/
theorem circuit_depth_eq_sup {σ : Signature} {n m : ℕ} (c : Cslib.Circuits.Circuit σ n m) :
    c.depth = Finset.univ.sup c.outputDepths := by
  change Fin.foldl m (fun acc k => max acc (c.outputDepths k)) 0 = Finset.univ.sup c.outputDepths
  rw [fin_foldl_max_eq_sup, Nat.zero_max]

/-- **Property 1 (`main.tex:166-168`)**: For a binary XOR gate generating node `t₁` from two nodes
`t₂` and `t₃`, `d(t₁) = max(d(t₂), d(t₃)) + 1`. -/
theorem xorLine_depth_eq_max_add_one {n g : ℕ} (line : Line xorSignature n g)
    (wireDepths : Wire n g → ℕ) :
    line.depth wireDepths =
      max (wireDepths (line.wires 0)) (wireDepths (line.wires 1)) + 1 := by
  simp [Line.depth, Fin.foldl_succ, Fin.foldl_zero]

/-- **Property 1 on straight-line XOR programs (`main.tex:166-168`)**: Appending a binary XOR gate
assigns the new node depth `max(d(t₂), d(t₃)) + 1`. -/
theorem xorProgram_wireDepths_gate_last {n g : ℕ} (p : Program xorSignature n g)
    (line : Line xorSignature n g) :
    (p.gate line).wireDepths (.gate (Fin.last g)) =
      max (p.wireDepths (line.wires 0)) (p.wireDepths (line.wires 1)) + 1 := by
  simp only [Program.wireDepths, Program.depths, Wire.elim_gate, Fin.lastCases_last]
  exact xorLine_depth_eq_max_add_one line (Wire.elim (fun _ => 0) p.depths)

/-- Earlier wire depths are unchanged when appending a gate to a program. -/
@[simp]
theorem program_wireDepths_gate_castSucc {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (line : Line σ n g) (w : Wire n g) :
    (p.gate line).wireDepths w.castSucc = p.wireDepths w := by
  cases w with
  | input i => rfl
  | gate k => simp [Program.wireDepths, Program.depths]

end Depth

/-! ### Parallel Layered CNOT Circuits and Quantum Depth -/

section QuantumDepth

/-- The two qubits touched by a CNOT gate. -/
@[expose]
def CNOTGate.qubits {n : ℕ} (g : CNOTGate n) : List (Fin n) :=
  [g.control, g.target]

theorem CNOTGate.qubits_eq {n : ℕ} (g : CNOTGate n) :
    g.qubits = [g.control, g.target] :=
  rfl

/-- A layer of CNOT gates can be executed in parallel in one quantum time step iff all qubits
touched by gates in the layer are pairwise distinct (`main.tex:195-196, 773-822`). -/
def IsParallelLayer {n : ℕ} (L : List (CNOTGate n)) : Prop :=
  (L.flatMap CNOTGate.qubits).Nodup

theorem isParallelLayer_iff {n : ℕ} (L : List (CNOTGate n)) :
    IsParallelLayer L ↔ (L.flatMap CNOTGate.qubits).Nodup :=
  Iff.rfl

@[simp]
theorem isParallelLayer_nil {n : ℕ} :
    IsParallelLayer ([] : List (CNOTGate n)) :=
  List.nodup_nil

theorem isParallelLayer_append_singleton {n : ℕ} {L : List (CNOTGate n)} {g : CNOTGate n}
    (hL : IsParallelLayer L)
    (hc : g.control ∉ L.flatMap CNOTGate.qubits)
    (ht : g.target ∉ L.flatMap CNOTGate.qubits) :
    IsParallelLayer (L ++ [g]) := by
  rw [isParallelLayer_iff, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
  refine ⟨hL, by simp [CNOTGate.qubits, g.ne], ?_⟩
  intro q hq r hr heq
  subst heq
  simp only [CNOTGate.qubits, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hc hq
  · exact ht hq

/-- Every valid parallel layer has an involutive matrix (`M * M = 1`) because all gates in the
layer act on pairwise disjoint qubits and therefore commute. -/
theorem IsParallelLayer.circuitMatrix_mul_self {n : ℕ} {L : List (CNOTGate n)}
    (hL : IsParallelLayer L) :
    CNOTGate.circuitMatrix L * CNOTGate.circuitMatrix L = 1 := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [isParallelLayer_iff] at hL
    simp only [List.flatMap_cons, CNOTGate.qubits, List.cons_append, List.nil_append,
      List.nodup_cons] at hL
    rcases hL with ⟨hc, ht, hL'⟩
    have hcomm : Commute (CNOTGate.circuitMatrix L) g.toMatrix := by
      have hall : ∀ g' ∈ L, Commute g'.toMatrix g.toMatrix := by
        intro g' hg'
        have hct : g.control ≠ g'.target := by
          intro heq
          exact hc (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨g', hg', by simp [CNOTGate.qubits, heq]⟩))
        have htc : g'.control ≠ g.target := by
          intro heq
          exact ht (List.mem_flatMap.mpr
            ⟨g', hg', by simp [CNOTGate.qubits, heq]⟩)
        exact (CNOTGate.commute_toMatrix_iff g' g).mpr
          ((CNOTGate.exchangeEquiv_iff g' g).mpr ⟨htc, hct⟩)
      clear hc ht hL' ih
      induction L with
      | nil => exact Commute.one_left _
      | cons g' L ihL =>
        rw [CNOTGate.circuitMatrix_cons]
        exact (ihL fun x hx => hall x (List.mem_cons_of_mem _ hx)).mul_left
          (hall g' List.mem_cons_self)
    rw [CNOTGate.circuitMatrix_cons]
    calc
      CNOTGate.circuitMatrix L * g.toMatrix * (CNOTGate.circuitMatrix L * g.toMatrix)
        = CNOTGate.circuitMatrix L * (g.toMatrix * CNOTGate.circuitMatrix L) * g.toMatrix := by
            simp only [Matrix.mul_assoc]
      _ = CNOTGate.circuitMatrix L * (CNOTGate.circuitMatrix L * g.toMatrix) * g.toMatrix := by
            rw [hcomm.eq]
      _ = (CNOTGate.circuitMatrix L * CNOTGate.circuitMatrix L) * (g.toMatrix * g.toMatrix) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih hL', CNOTGate.toMatrix_mul_self, Matrix.mul_one]

instance instDecidableIsParallelLayer {n : ℕ} (L : List (CNOTGate n)) :
    Decidable (IsParallelLayer L) :=
  inferInstanceAs (Decidable (L.flatMap CNOTGate.qubits).Nodup)

/-- A layered CNOT circuit is valid iff every layer is a parallel layer. -/
def IsValidLayered {n : ℕ} (Ls : List (List (CNOTGate n))) : Prop :=
  ∀ L ∈ Ls, IsParallelLayer L

@[simp]
theorem isValidLayered_nil {n : ℕ} :
    IsValidLayered ([] : List (List (CNOTGate n))) := by
  intro _ h
  exact absurd h List.not_mem_nil

theorem isValidLayered_cons {n : ℕ} {L : List (CNOTGate n)} {Ls : List (List (CNOTGate n))} :
    IsValidLayered (L :: Ls) ↔ IsParallelLayer L ∧ IsValidLayered Ls := by
  constructor
  · intro h
    exact ⟨h L List.mem_cons_self, fun L' hL' => h L' (List.mem_cons_of_mem _ hL')⟩
  · rintro ⟨hL, hLs⟩ L' hL'
    rcases List.mem_cons.mp hL' with rfl | hmem
    · exact hL
    · exact hLs L' hmem

/-- Executing a valid layered CNOT circuit forward and then in reverse layer order cancels
to `1`. -/
theorem IsValidLayered.circuitMatrix_flatten_mul_reverse {n : ℕ}
    {Ls : List (List (CNOTGate n))} (h : IsValidLayered Ls) :
    CNOTGate.circuitMatrix Ls.flatten * CNOTGate.circuitMatrix Ls.reverse.flatten = 1 := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    obtain ⟨hL, hLs⟩ := isValidLayered_cons.mp h
    rw [List.flatten_cons, List.reverse_cons, List.flatten_append, List.flatten_singleton,
      CNOTGate.circuitMatrix_append, CNOTGate.circuitMatrix_append]
    calc
      CNOTGate.circuitMatrix Ls.flatten * CNOTGate.circuitMatrix L *
          (CNOTGate.circuitMatrix L * CNOTGate.circuitMatrix Ls.reverse.flatten)
        = CNOTGate.circuitMatrix Ls.flatten *
            (CNOTGate.circuitMatrix L * CNOTGate.circuitMatrix L) *
            CNOTGate.circuitMatrix Ls.reverse.flatten := by simp only [Matrix.mul_assoc]
      _ = CNOTGate.circuitMatrix Ls.flatten * CNOTGate.circuitMatrix Ls.reverse.flatten := by
            rw [hL.circuitMatrix_mul_self, Matrix.mul_one]
      _ = 1 := ih hLs

instance instDecidableIsValidLayered {n : ℕ} (Ls : List (List (CNOTGate n))) :
    Decidable (IsValidLayered Ls) :=
  inferInstanceAs (Decidable (∀ L ∈ Ls, IsParallelLayer L))

/-- Total number of CNOT gates across all layers of a layered circuit. -/
@[expose]
def layeredGateCount {n : ℕ} (Ls : List (List (CNOTGate n))) : ℕ :=
  (Ls.map List.length).sum

@[simp]
theorem layeredGateCount_nil {n : ℕ} :
    layeredGateCount ([] : List (List (CNOTGate n))) = 0 :=
  rfl

@[simp]
theorem layeredGateCount_cons {n : ℕ} (L : List (CNOTGate n)) (Ls : List (List (CNOTGate n))) :
    layeredGateCount (L :: Ls) = L.length + layeredGateCount Ls :=
  rfl

/-- Reversing layer order preserves total gate count. -/
theorem layeredGateCount_reverse {n : ℕ} (Ls : List (List (CNOTGate n))) :
    layeredGateCount Ls.reverse = layeredGateCount Ls := by
  simp [layeredGateCount]

/-- Gate count of concatenated layered circuits is the sum of gate counts. -/
theorem layeredGateCount_append {n : ℕ} (Ls₁ Ls₂ : List (List (CNOTGate n))) :
    layeredGateCount (Ls₁ ++ Ls₂) = layeredGateCount Ls₁ + layeredGateCount Ls₂ := by
  simp [layeredGateCount]

@[simp]
theorem layeredGateCount_eq_flatten_length {n : ℕ} (Ls : List (List (CNOTGate n))) :
    layeredGateCount Ls = Ls.flatten.length := by
  induction Ls with
  | nil => rfl
  | cons L Ls _ => simp [layeredGateCount]

/-- Reversing the layer order of a valid layered CNOT circuit preserves validity. -/
theorem IsValidLayered.reverse {n : ℕ} {Ls : List (List (CNOTGate n))}
    (h : IsValidLayered Ls) : IsValidLayered Ls.reverse := by
  intro L hL
  exact h L (List.mem_reverse.mp hL)

/-- Updating per-qubit ASAP quantum depth by one CNOT gate: both control and target advance to
`max(d(control), d(target)) + 1`. -/
def asapDepthStep {n : ℕ} (d : Fin n → ℕ) (g : CNOTGate n) : Fin n → ℕ :=
  let nd := max (d g.control) (d g.target) + 1
  Function.update (Function.update d g.control nd) g.target nd

/-- The per-qubit ASAP quantum depth vector after executing CNOT circuit `C`. -/
def asapDepthVec {n : ℕ} (C : List (CNOTGate n)) : Fin n → ℕ :=
  C.foldl asapDepthStep (fun _ => 0)

/-- The ASAP quantum depth of a CNOT circuit `C`. -/
def asapQuantumDepth {n : ℕ} (C : List (CNOTGate n)) : ℕ :=
  Finset.univ.sup (asapDepthVec C)

/-- Applying a parallel layer raises every qubit's ASAP depth by at most `1`. -/
private theorem foldl_asapDepthStep_parallel_le {n : ℕ} (L : List (CNOTGate n))
    (hL : IsParallelLayer L) (d : Fin n → ℕ) (B : ℕ) (hd : ∀ q, d q ≤ B) :
    ∀ q, L.foldl asapDepthStep d q ≤ B + 1 := by
  have haux : ∀ (L : List (CNOTGate n)), (L.flatMap CNOTGate.qubits).Nodup →
      ∀ (d : Fin n → ℕ),
        (∀ q ∈ L.flatMap CNOTGate.qubits, d q ≤ B) →
        (∀ q, d q ≤ B + 1) →
        ∀ q, L.foldl asapDepthStep d q ≤ B + 1 := by
    intro L
    induction L with
    | nil =>
      intro _ d _ hB1 q
      exact hB1 q
    | cons g L ih =>
      intro hnd d hB hB1 q
      simp only [List.flatMap_cons, CNOTGate.qubits, List.cons_append, List.nil_append,
        List.nodup_cons] at hnd
      rcases hnd with ⟨hc_not, ht_not, hndL⟩
      have hct : g.control ∉ L.flatMap CNOTGate.qubits := fun h => hc_not (List.mem_cons_of_mem _ h)
      have htt : g.target ∉ L.flatMap CNOTGate.qubits := ht_not
      apply ih hndL (asapDepthStep d g)
      · intro r hr
        have hrc : r ≠ g.control := fun heq => hct (heq ▸ hr)
        have hrt : r ≠ g.target := fun heq => htt (heq ▸ hr)
        simp only [asapDepthStep, Function.update_of_ne hrt, Function.update_of_ne hrc]
        exact hB r (by simp [CNOTGate.qubits, hr])
      · intro r
        have hdc : d g.control ≤ B := hB g.control (by simp [CNOTGate.qubits])
        have hdt : d g.target ≤ B := hB g.target (by simp [CNOTGate.qubits])
        by_cases hrt : r = g.target
        · subst hrt
          simp only [asapDepthStep, Function.update_self]
          exact Nat.succ_le_succ (max_le hdc hdt)
        · by_cases hrc : r = g.control
          · subst hrc
            simp only [asapDepthStep, Function.update_of_ne hrt, Function.update_self]
            exact Nat.succ_le_succ (max_le hdc hdt)
          · simp only [asapDepthStep, Function.update_of_ne hrt, Function.update_of_ne hrc]
            exact hB1 r
  exact haux L hL d (fun q _ => hd q) (fun q => Nat.le_succ_of_le (hd q))

/-- The ASAP quantum depth of a valid layered CNOT circuit is at most its number of layers. -/
theorem asapQuantumDepth_flatten_le {n : ℕ} {Ls : List (List (CNOTGate n))}
    (h : IsValidLayered Ls) :
    asapQuantumDepth Ls.flatten ≤ Ls.length := by
  have hvec : ∀ (Ls : List (List (CNOTGate n))), IsValidLayered Ls →
      ∀ (d : Fin n → ℕ) (B : ℕ), (∀ q, d q ≤ B) →
        ∀ q, Ls.flatten.foldl asapDepthStep d q ≤ B + Ls.length := by
    intro Ls
    induction Ls with
    | nil =>
      intro _ d B hd q
      simpa using hd q
    | cons L Ls ih =>
      intro hval d B hd q
      rw [List.flatten_cons, List.foldl_append, List.length_cons]
      have h1 : ∀ r, L.foldl asapDepthStep d r ≤ B + 1 :=
        foldl_asapDepthStep_parallel_le L (hval L (by simp)) d B hd
      have h2 := ih (fun L' hL' => hval L' (List.mem_cons_of_mem _ hL'))
        (L.foldl asapDepthStep d) (B + 1) h1 q
      omega
  rw [asapQuantumDepth, Finset.sup_le_iff]
  intro q _
  have hq := hvec Ls h (fun _ => 0) 0 (fun _ => le_rfl) q
  rw [zero_add] at hq
  exact hq

end QuantumDepth

/-! ### Section 3 Cost Functions (Equations 6–12, `main.tex:185-190, 208-215`) -/

section CostFunctions

/-- Number of nonzero entries (`1`s) in row `i` of a binary matrix `A`. -/
def rowWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).card

/-- **Equation (6) (`main.tex:186`)**: `h_sum(A) = ∑_{i, j} a_{ij}` (total Hamming weight of
`A`). -/
def hSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  ∑ i : Fin m, rowWeight A i

/-- **Equation (7) (`main.tex:187`)**: `H_sum(A) = h_sum(A) + h_sum(A⁻¹)`. -/
def hSumTotal {n : ℕ} (A : GL (Fin n) (ZMod 2)) : ℕ :=
  hSum A.val + hSum A⁻¹.val

/-- **Equation (8) (`main.tex:188`)**: `h_prod(A) = ∑_i log₂(∑_j a_{ij})`. -/
noncomputable def hProd {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : ℝ :=
  ∑ i : Fin m, Real.logb 2 (rowWeight A i : ℝ)

/-- **Equation (9) (`main.tex:189`)**: `H_prod(A) = h_prod(A) + h_prod(A⁻¹)`. -/
noncomputable def hProdTotal {n : ℕ} (A : GL (Fin n) (ZMod 2)) : ℝ :=
  hProd A.val + hProd A⁻¹.val

/-- **Equation (12) (`main.tex:214`)**: `h_sq(A) = ∑_i (∑_j a_{ij})²`. -/
def hSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  ∑ i : Fin m, (rowWeight A i) ^ 2

/-- **Equation (10) (`main.tex:209`)**:
`Ĥ_prod(A) = max(h_prod(A) + h_prod((A⁻¹)ᵀ), h_prod(Aᵀ) + h_prod(A⁻¹))`. -/
noncomputable def hProdHat {n : ℕ} (A : GL (Fin n) (ZMod 2)) : ℝ :=
  max (hProd A.val + hProd A⁻¹.valᵀ) (hProd A.valᵀ + hProd A⁻¹.val)

/-- **Equation (11) (`main.tex:210`)**:
`Ĥ_sq(A) = max(h_sq(A) + h_sq((A⁻¹)ᵀ), h_sq(Aᵀ) + h_sq(A⁻¹))`. -/
def hSqHat {n : ℕ} (A : GL (Fin n) (ZMod 2)) : ℕ :=
  max (hSq A.val + hSq A⁻¹.valᵀ) (hSq A.valᵀ + hSq A⁻¹.val)

/-- Every row of a permutation matrix over `ZMod 2` has weight `1`. -/
@[simp]
theorem rowWeight_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rowWeight (σ.permMatrix (ZMod 2)) i = 1 := by
  have hfilter : Finset.univ.filter (fun j : Fin n => σ.permMatrix (ZMod 2) i j ≠ 0) = {σ i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq]
    by_cases h : σ i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [rowWeight, hfilter, Finset.card_singleton]

@[simp]
theorem hSum_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hSum (σ.permMatrix (ZMod 2)) = n := by
  simp [hSum]

@[simp]
theorem hProd_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hProd (σ.permMatrix (ZMod 2)) = 0 := by
  simp [hProd]

@[simp]
theorem hSq_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    hSq (σ.permMatrix (ZMod 2)) = n := by
  simp [hSq]

end CostFunctions

end Papers.arxiv_2511_18226
