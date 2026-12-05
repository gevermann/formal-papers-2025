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

public import Papers.arxiv_2511_18226.CirculantTriangular
public import Papers.arxiv_2511_18226.XorComplexity
public import TauCeti.LinearAlgebra.Matrix.LDU

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Circulant & Unit Upper-Triangular Synthesis Algorithms (Algorithms 1, 2, and 3)

This module formalizes Algorithms 1 and 2 (`\label{alg:circ_tri}`,
`main.tex:401-497`) and Algorithm 3 (`\label{alg:upper_tri}`, `main.tex:744-767`) of Buji Xu and
Xiaoming Sun, *Utilizing Circulant Structure to Optimize the Implementations of Linear Layers*
(`arXiv:2511.18226`).

## Main definitions

* `colApplyMatrix`: right-multiplication matrix of a sequence of recorded column-addition CNOT
  operations, satisfying `colApplyMatrix (C₁ ++ C₂) = colApplyMatrix C₁ * colApplyMatrix C₂` and
  `(colApplyMatrix C)⁻¹ = CNOTGate.circuitMatrix (C.map CNOTGate.transpose)`.
* `dyadicLayerGates`, `processCirculantRun`: executable implementation of Algorithm 1
  (`\label{alg:circ_tri}`, `main.tex:401-451`) using the sound outer-before-inner gate-list
  concatenation (`C'_r ++ C''_r`, `C'_c ++ C''_c`).
* `assembleCirculantCircuit`, `synthesizeCirculant`: Algorithm 2 (`\label{alg:circ_full}`,
  `main.tex:468-497`) combining `processCirculantRun` candidates with an arbitrary sound heuristic
  CNOT synthesizer `Heu` (including the fallback `block_size = 2^n`).
* `offDiagWeight`, `alg3Step`, `synthUnitUpperTriangular`: Algorithm 3 (`\label{alg:upper_tri}`,
  `main.tex:744-767`) for synthesizing any unit upper-triangular matrix
  (`Matrix.BlockUnitriangular M id` from `TauCeti.LinearAlgebra.Matrix.LDU`).

## Main results

* `dyadicLayerGates_isParallel`, `processCirculantRun_spec`: every candidate `(M', C_r, C_c)`
  produced by `processCirculantRun` satisfies
  `CNOTGate.circuitMatrix C_r * M * colApplyMatrix C_c = M'` and uses `d` parallel layers of row
  and column operations.
* `assembleCirculantCircuit_sound`, `synthesizeCirculant_sound`: soundness of Algorithm 2 — every
  assembled circuit and the best returned circuit faithfully implement `π(M)`.
* `alg1_alg2_literal_order_counterexample`: compiling 4×4 counterexample (`## Formalization Notes`)
  showing that the literal `C''_r.extend(C'_r)` order in `main.tex:444` combined with
  `reverse(C_r)` in `main.tex:486` fails to implement `M` when layers 1 and 2 do not commute.
* `synthUnitUpperTriangular_spec`: termination, layered validity, exact matrix synthesis
  (`circuitMatrix Ls.reverse.flatten = M`), and exact gate count (`layeredGateCount Ls =
  offDiagWeight M`) for Algorithm 3 on every unit upper-triangular matrix over $\mathbb{F}_2$.
* `alg3_forward_order_counterexample`: compiling 3×3 witness (`## Formalization Notes`) showing
  that forward execution of the row-reduction gates yields `M⁻¹ ≠ M`, whereas reverse execution
  yields `M`.
-/

public section

namespace Papers.arxiv_2511_18226

open Matrix

/-! ### Row/column application semantics and Algorithm 2 assembly -/

section Assembly

/-- Right-multiplication matrix of a sequence `C_c` of recorded column-addition operations
`(src, dst)` applied in order first-to-last (`M ↦ M * colApplyMatrix C_c`), where recording
`(c₂, c₁)` means adding column `c₂` to column `c₁` (right-multiplying by `E(c₂ + c₁) =
(CNOTGate c₂ c₁).transpose.toMatrix`). -/
@[expose]
def colApplyMatrix {n : ℕ} (C_c : List (CNOTGate n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  CNOTGate.circuitMatrix (C_c.reverse.map CNOTGate.transpose)

@[simp]
theorem colApplyMatrix_nil {n : ℕ} :
    colApplyMatrix ([] : List (CNOTGate n)) = 1 :=
  rfl

@[simp]
theorem colApplyMatrix_singleton {n : ℕ} (g : CNOTGate n) :
    colApplyMatrix [g] = g.transpose.toMatrix := by
  simp [colApplyMatrix]

@[simp]
theorem colApplyMatrix_append {n : ℕ} (C₁ C₂ : List (CNOTGate n)) :
    colApplyMatrix (C₁ ++ C₂) = colApplyMatrix C₁ * colApplyMatrix C₂ := by
  simp [colApplyMatrix, List.reverse_append]

/-- The inverse of `colApplyMatrix C_c` is `CNOTGate.circuitMatrix (C_c.map CNOTGate.transpose)`. -/
@[simp]
theorem colApplyMatrix_mul_transpose_circuit {n : ℕ} (C_c : List (CNOTGate n)) :
    colApplyMatrix C_c * CNOTGate.circuitMatrix (C_c.map CNOTGate.transpose) = 1 := by
  rw [colApplyMatrix, List.map_reverse]
  exact CNOTGate.circuitMatrix_reverse_mul (C_c.map CNOTGate.transpose)

/-- Left inverse counterpart to `colApplyMatrix_mul_transpose_circuit`. -/
@[simp]
theorem transpose_circuit_mul_colApplyMatrix {n : ℕ} (C_c : List (CNOTGate n)) :
    CNOTGate.circuitMatrix (C_c.map CNOTGate.transpose) * colApplyMatrix C_c = 1 := by
  rw [colApplyMatrix, List.map_reverse]
  exact CNOTGate.circuitMatrix_mul_reverse (C_c.map CNOTGate.transpose)

/-- Algorithm 2 circuit assembly (`main.tex:484-488`): given row ops `C_r`, column ops `C_c`,
a CNOT circuit `C` implementing `σ(M')`, assemble `transpose(C_c) ++ C ++ perm(σ⁻¹, reverse(C_r))`.
Note: in Mathlib's `Equiv.Perm.permMatrix` convention (`(σ.permMatrix * M) i j = M (σ i) j`),
conjugating `C_r.reverse` by `σ.permMatrix` relabels qubits by `σ⁻¹`. -/
def assembleCirculantCircuit {n : ℕ} (C_r C_c C : List (CNOTGate n)) (σ : Equiv.Perm (Fin n)) :
    List (CNOTGate n) :=
  C_c.map CNOTGate.transpose ++ C ++ (C_r.reverse.map (CNOTGate.perm σ⁻¹))

/-- **Soundness of Algorithm 2 circuit assembly (`main.tex:482-489`)**: If
`M' = circuitMatrix C_r * M * colApplyMatrix C_c` and `circuitMatrix C = σ.permMatrix * M'`,
then `assembleCirculantCircuit C_r C_c C σ` implements `σ.permMatrix * M`. -/
theorem assembleCirculantCircuit_sound {n : ℕ}
    {M M' : Matrix (Fin n) (Fin n) (ZMod 2)}
    {C_r C_c C : List (CNOTGate n)} {σ : Equiv.Perm (Fin n)}
    (hred : CNOTGate.circuitMatrix C_r * M * colApplyMatrix C_c = M')
    (hC : CNOTGate.circuitMatrix C = σ.permMatrix (ZMod 2) * M') :
    CNOTGate.circuitMatrix (assembleCirculantCircuit C_r C_c C σ) =
      σ.permMatrix (ZMod 2) * M := by
  rw [assembleCirculantCircuit, CNOTGate.circuitMatrix_append, CNOTGate.circuitMatrix_append, hC,
    ← hred]
  calc
    CNOTGate.circuitMatrix (C_r.reverse.map (CNOTGate.perm σ⁻¹)) *
        (σ.permMatrix (ZMod 2) * (CNOTGate.circuitMatrix C_r * M * colApplyMatrix C_c) *
          CNOTGate.circuitMatrix (C_c.map CNOTGate.transpose))
      = (CNOTGate.circuitMatrix (C_r.reverse.map (CNOTGate.perm σ⁻¹)) * σ.permMatrix (ZMod 2)) *
          CNOTGate.circuitMatrix C_r * M *
          (colApplyMatrix C_c * CNOTGate.circuitMatrix (C_c.map CNOTGate.transpose)) := by
            simp only [Matrix.mul_assoc]
    _ = (σ.permMatrix (ZMod 2) * CNOTGate.circuitMatrix C_r.reverse) *
          CNOTGate.circuitMatrix C_r * M * 1 := by
            rw [← CNOTGate.permMatrix_mul_circuitMatrix, colApplyMatrix_mul_transpose_circuit]
    _ = σ.permMatrix (ZMod 2) * (CNOTGate.circuitMatrix C_r.reverse * CNOTGate.circuitMatrix C_r) *
          M := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = σ.permMatrix (ZMod 2) * M := by
            rw [CNOTGate.circuitMatrix_reverse_mul, Matrix.mul_one]

end Assembly

/-! ### Algorithm 1 (`ProcessCirculant`, `main.tex:401-451`) and Algorithm 2 (`main.tex:468-497`) -/

section ProcessCirculant

/-- Build one parallel layer of `2 ^ (n - 1)` CNOT gates at dyadic step `step = 2 ^ s` with
`2 ^ r` blocks (`2 ^ r * (2 * 2 ^ s) = 2 ^ n`) specified by a boolean choice vector `bits`.
When `bits i = false`, adds `r₂ = r₁ + step` to `r₁` (`CNOT(r₂, r₁)`); when `bits i = true`,
adds `r₁` to `r₂` (`CNOT(r₁, r₂)`). Matches lines 423–438 of `main.tex`. -/
@[expose]
def dyadicLayerGates {n r s : ℕ} (hdim : 2 ^ r * (2 * 2 ^ s) = 2 ^ n)
    (bits : Fin (2 ^ r) → Bool) : List (CNOTGate (2 ^ n)) :=
  (List.finRange (2 ^ r)).flatMap fun (i : Fin (2 ^ r)) =>
    (List.finRange (2 ^ s)).map fun (j : Fin (2 ^ s)) =>
      have h1 : i.val * (2 * 2 ^ s) + j.val < 2 ^ n := by
        have hlt1 : i.val + 1 ≤ 2 ^ r := i.isLt
        have hlt2 : j.val < 2 ^ s := j.isLt
        have hmul : (i.val + 1) * (2 * 2 ^ s) ≤ 2 ^ r * (2 * 2 ^ s) :=
          Nat.mul_le_mul_right _ hlt1
        have hexp : (i.val + 1) * (2 * 2 ^ s) = i.val * (2 * 2 ^ s) + 2 * 2 ^ s := by ring
        omega
      have h2 : i.val * (2 * 2 ^ s) + j.val + 2 ^ s < 2 ^ n := by
        have hlt1 : i.val + 1 ≤ 2 ^ r := i.isLt
        have hlt2 : j.val < 2 ^ s := j.isLt
        have hmul : (i.val + 1) * (2 * 2 ^ s) ≤ 2 ^ r * (2 * 2 ^ s) :=
          Nat.mul_le_mul_right _ hlt1
        have hexp : (i.val + 1) * (2 * 2 ^ s) = i.val * (2 * 2 ^ s) + 2 * 2 ^ s := by ring
        omega
      let r₁ : Fin (2 ^ n) := ⟨i.val * (2 * 2 ^ s) + j.val, h1⟩
      let r₂ : Fin (2 ^ n) := ⟨i.val * (2 * 2 ^ s) + j.val + 2 ^ s, h2⟩
      have hne : r₁ ≠ r₂ := by
        intro heq
        have hval := congrArg Fin.val heq
        have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
        dsimp [r₁, r₂] at hval
        omega
      if bits i then ⟨r₁, r₂, hne⟩ else ⟨r₂, r₁, hne.symm⟩

/-- Every `dyadicLayerGates` layer has length `2 ^ r * 2 ^ s`. -/
theorem length_dyadicLayerGates {n r s : ℕ} (hdim : 2 ^ r * (2 * 2 ^ s) = 2 ^ n)
    (bits : Fin (2 ^ r) → Bool) :
    (dyadicLayerGates hdim bits).length = 2 ^ r * 2 ^ s := by
  simp [dyadicLayerGates, List.length_flatMap]

/-- Every `dyadicLayerGates` layer is a valid parallel layer (all `2 ^ n` touched qubits are
pairwise distinct). -/
theorem dyadicLayerGates_isParallel {n r s : ℕ} (hdim : 2 ^ r * (2 * 2 ^ s) = 2 ^ n)
    (bits : Fin (2 ^ r) → Bool) :
    IsParallelLayer (dyadicLayerGates hdim bits) := by
  rw [isParallelLayer_iff]
  unfold dyadicLayerGates
  rw [List.flatMap_assoc, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · cases bits i <;> simp [CNOTGate.qubits_eq, Fin.ext_iff]
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab q hqa hqb
      simp only [List.length_finRange] at ha hb
      simp only [List.getElem_finRange] at hqa hqb
      cases hbi : bits i <;>
        simp only [hbi, ↓reduceIte, Bool.false_eq_true, CNOTGate.qubits_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hqa hqb <;>
        rcases hqa with rfl | rfl <;> rcases hqb with hq | hq <;>
        (have hval := congrArg Fin.val hq; dsimp at hval; omega)
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab q hqa hqb
    simp only [List.length_finRange] at ha hb
    simp only [List.getElem_finRange, List.flatMap_map, List.mem_flatMap, List.mem_finRange,
      true_and] at hqa hqb
    rcases hqa with ⟨ja, hqa⟩
    rcases hqb with ⟨jb, hqb⟩
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hexpa : (a + 1) * (2 * 2 ^ s) = a * (2 * 2 ^ s) + 2 * 2 ^ s := by ring
    have hexpb : (b + 1) * (2 * 2 ^ s) = b * (2 * 2 ^ s) + 2 * 2 ^ s := by ring
    have hqa_bnd : a * (2 * 2 ^ s) ≤ q.val ∧ q.val < (a + 1) * (2 * 2 ^ s) := by
      split_ifs at hqa <;>
        simp only [CNOTGate.qubits_eq, List.mem_cons, List.not_mem_nil, or_false] at hqa <;>
        rcases hqa with rfl | rfl <;>
        (simp only [Fin.val_cast]; have := ja.isLt; constructor <;> omega)
    have hqb_bnd : b * (2 * 2 ^ s) ≤ q.val ∧ q.val < (b + 1) * (2 * 2 ^ s) := by
      split_ifs at hqb <;>
        simp only [CNOTGate.qubits_eq, List.mem_cons, List.not_mem_nil, or_false] at hqb <;>
        rcases hqb with rfl | rfl <;>
        (simp only [Fin.val_cast]; have := jb.isLt; constructor <;> omega)
    have hmul : (a + 1) * (2 * 2 ^ s) ≤ b * (2 * 2 ^ s) := Nat.mul_le_mul_right _ hab
    omega

/-- Candidate record produced by Algorithm 1 (`ProcessCirculant`, `main.tex:406-448`). -/
@[ext]
structure CirculantCandidate (n : ℕ) where
  /-- Transformed matrix `M' = circuitMatrix rowOps * M * colApplyMatrix colOps`. -/
  matrix : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Row addition operations in outer-before-inner application order. -/
  rowOps : List (CNOTGate n)
  /-- Column addition operations in outer-before-inner application order. -/
  colOps : List (CNOTGate n)

/-- Shift a per-level bit-string schedule by one recursion level. -/
private def tailChoices {d r : ℕ}
    (choices : ∀ l : Fin (d + 1),
      (Fin (2 ^ (r + l.val)) → Bool) × (Fin (2 ^ (r + l.val)) → Bool)) :
    ∀ l : Fin d, (Fin (2 ^ (r + 1 + l.val)) → Bool) × (Fin (2 ^ (r + 1 + l.val)) → Bool) :=
  fun l =>
    let l' : Fin (d + 1) := ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩
    have heq : r + 1 + l.val = r + l'.val := by dsimp [l']; omega
    let p := choices l'
    (fun i => p.1 (Fin.cast (congrArg (2 ^ ·) heq) i),
     fun i => p.2 (Fin.cast (congrArg (2 ^ ·) heq) i))

/-- Single choice-driven execution of Algorithm 1 (`ProcessCirculant`, `main.tex:407-449`) for `d`
dyadic recursion levels starting at block count `2 ^ r` and step size `2 ^ (s + d - 1)` down to
`2 ^ s` (`2 ^ r * 2 ^ d * 2 ^ s = 2 ^ n`), given explicit per-level boolean bit-strings.
Uses the sound outer-before-inner list order `C'_r ++ C''_r`, `C'_c ++ C''_c`. -/
def processCirculantRun {n : ℕ} :
    ∀ (d r s : ℕ) (_hdim : 2 ^ r * (2 ^ d * 2 ^ s) = 2 ^ n),
      (∀ l : Fin d, (Fin (2 ^ (r + l.val)) → Bool) × (Fin (2 ^ (r + l.val)) → Bool)) →
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) → CirculantCandidate (2 ^ n)
  | 0, _, _, _, _, M => ⟨M, [], []⟩
  | d + 1, r, s, hdim, choices, M =>
    have hlayer : 2 ^ r * (2 * 2 ^ (d + s)) = 2 ^ n := by
      have : 2 ^ (d + 1) * 2 ^ s = 2 * 2 ^ (d + s) := by
        rw [pow_succ', pow_add]
        ring
      rw [← this, hdim]
    have hrec : 2 ^ (r + 1) * (2 ^ d * 2 ^ s) = 2 ^ n := by
      have : 2 ^ (r + 1) * (2 ^ d * 2 ^ s) = 2 ^ r * (2 ^ (d + 1) * 2 ^ s) := by
        rw [pow_succ, pow_succ']
        ring
      rw [this, hdim]
    let cr := dyadicLayerGates hlayer (choices ⟨0, Nat.succ_pos d⟩).1
    let cc := dyadicLayerGates hlayer (choices ⟨0, Nat.succ_pos d⟩).2
    let M' := CNOTGate.circuitMatrix cr * M * colApplyMatrix cc
    let sub := processCirculantRun d (r + 1) s hrec (tailChoices choices) M'
    ⟨sub.matrix, cr ++ sub.rowOps, cc ++ sub.colOps⟩

/-- At recursion depth `2` with constant per-level bit choices `(br, bc)`, the row and column
operation lists emitted by `processCirculantRun` equal the concatenation of the two dyadic layers
at strides `2 ^ (1 + s)` and `2 ^ s`. -/
theorem processCirculantRun_ops_depth2 {n s : ℕ}
    (hdim : 2 ^ 0 * (2 ^ 2 * 2 ^ s) = 2 ^ n)
    (hlayer0 : 2 ^ 0 * (2 * 2 ^ (1 + s)) = 2 ^ n)
    (hlayer1 : 2 ^ 1 * (2 * 2 ^ s) = 2 ^ n)
    (br bc : Bool) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) :
    let cand := processCirculantRun 2 0 s hdim (fun _ => (fun _ => br, fun _ => bc)) M
    cand.rowOps = dyadicLayerGates hlayer0 (fun _ => br) ++
      dyadicLayerGates hlayer1 (fun _ => br) ∧
    cand.colOps = dyadicLayerGates hlayer0 (fun _ => bc) ++
      dyadicLayerGates hlayer1 (fun _ => bc) := by
  simp [processCirculantRun, tailChoices]

/-- **Invariant of Algorithm 1 (`main.tex:401-451`)**: For every choice of bit-strings at every
recursion depth `d`, `processCirculantRun` produces `(M', C_r, C_c)` satisfying:
1. `circuitMatrix C_r * M * colApplyMatrix C_c = M'`;
2. `C_r.length = C_c.length` and `C_r.length + C_c.length = d * 2 ^ n`. -/
theorem processCirculantRun_spec {n : ℕ} :
    ∀ (d r s : ℕ) (hdim : 2 ^ r * (2 ^ d * 2 ^ s) = 2 ^ n)
      (choices : ∀ l : Fin d, (Fin (2 ^ (r + l.val)) → Bool) × (Fin (2 ^ (r + l.val)) → Bool))
      (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)),
      let res := processCirculantRun d r s hdim choices M
      CNOTGate.circuitMatrix res.rowOps * M * colApplyMatrix res.colOps = res.matrix ∧
      res.rowOps.length = res.colOps.length ∧
      res.rowOps.length + res.colOps.length = d * 2 ^ n
  | 0, _, _, _, _, M => by
    simp [processCirculantRun]
  | d + 1, r, s, hdim, choices, M => by
    have hlayer : 2 ^ r * (2 * 2 ^ (d + s)) = 2 ^ n := by
      have : 2 ^ (d + 1) * 2 ^ s = 2 * 2 ^ (d + s) := by
        rw [pow_succ', pow_add]
        ring
      rw [← this, hdim]
    have hrec : 2 ^ (r + 1) * (2 ^ d * 2 ^ s) = 2 ^ n := by
      have : 2 ^ (r + 1) * (2 ^ d * 2 ^ s) = 2 ^ r * (2 ^ (d + 1) * 2 ^ s) := by
        rw [pow_succ, pow_succ']
        ring
      rw [this, hdim]
    let cr := dyadicLayerGates hlayer (choices ⟨0, Nat.succ_pos d⟩).1
    let cc := dyadicLayerGates hlayer (choices ⟨0, Nat.succ_pos d⟩).2
    let M' := CNOTGate.circuitMatrix cr * M * colApplyMatrix cc
    obtain ⟨hsub_eq, hsub_bal, hsub_len⟩ :=
      processCirculantRun_spec d (r + 1) s hrec (tailChoices choices) M'
    refine ⟨?_, ?_, ?_⟩
    · simp only [processCirculantRun, CNOTGate.circuitMatrix_append, colApplyMatrix_append]
      calc
        CNOTGate.circuitMatrix
            (processCirculantRun d (r + 1) s hrec (tailChoices choices) M').rowOps *
            CNOTGate.circuitMatrix cr * M *
            (colApplyMatrix cc *
              colApplyMatrix
                (processCirculantRun d (r + 1) s hrec (tailChoices choices) M').colOps)
          = CNOTGate.circuitMatrix
              (processCirculantRun d (r + 1) s hrec (tailChoices choices) M').rowOps *
              (CNOTGate.circuitMatrix cr * M * colApplyMatrix cc) *
              colApplyMatrix
                (processCirculantRun d (r + 1) s hrec (tailChoices choices) M').colOps := by
                simp only [Matrix.mul_assoc]
        _ = (processCirculantRun d (r + 1) s hrec (tailChoices choices) M').matrix := hsub_eq
    · simp only [processCirculantRun, List.length_append, length_dyadicLayerGates]
      exact congrArg (2 ^ r * 2 ^ (d + s) + ·) hsub_bal
    · simp only [processCirculantRun, List.length_append, length_dyadicLayerGates]
      have hhalf : 2 * (2 ^ r * 2 ^ (d + s)) = 2 ^ n := by
        calc 2 * (2 ^ r * 2 ^ (d + s)) = 2 ^ r * (2 * 2 ^ (d + s)) := by ring
          _ = 2 ^ n := hlayer
      have hmul : (d + 1) * 2 ^ n = d * 2 ^ n + 2 ^ n := by ring
      change 2 ^ r * 2 ^ (d + s) +
          (processCirculantRun d (r + 1) s hrec (tailChoices choices) M').rowOps.length +
          (2 ^ r * 2 ^ (d + s) +
            (processCirculantRun d (r + 1) s hrec (tailChoices choices) M').colOps.length) =
        (d + 1) * 2 ^ n
      omega

/-- A sound underlying CNOT synthesis heuristic `Heu` (`main.tex:481-483`): given any invertible
matrix `M'`, returns a CNOT circuit `C` and output permutation `σ` implementing `σ.permMatrix * M'`.
Note that `exists_cnot_circuit_eq_gl` ensures such a synthesizer always exists unconditionally. -/
structure CNOTSynthesizer (n : ℕ) where
  /-- Synthesize a CNOT circuit and output permutation for an invertible matrix. -/
  synth : GL (Fin n) (ZMod 2) → List (CNOTGate n) × Equiv.Perm (Fin n)
  /-- Soundness: the returned circuit implements `σ.permMatrix * M'`. -/
  sound : ∀ M' : GL (Fin n) (ZMod 2),
    CNOTGate.circuitMatrix (synth M').1 = (synth M').2.permMatrix (ZMod 2) * (M' : Matrix _ _ _)

/-- Computable lift of a reduced `CirculantCandidate` matrix `M' = L * M * R` into
`GL (Fin n) (ZMod 2)` whenever `M` is invertible. -/
def candidateToGL {n : ℕ} (M : GL (Fin n) (ZMod 2))
    (cand : CirculantCandidate n)
    (hred : CNOTGate.circuitMatrix cand.rowOps * (M : Matrix (Fin n) (Fin n) (ZMod 2)) *
      colApplyMatrix cand.colOps = cand.matrix) : GL (Fin n) (ZMod 2) where
  val := cand.matrix
  inv := CNOTGate.circuitMatrix (cand.colOps.map CNOTGate.transpose) * M.inv *
    CNOTGate.circuitMatrix cand.rowOps.reverse
  val_inv := by
    rw [← hred]
    calc
      CNOTGate.circuitMatrix cand.rowOps * M.val * colApplyMatrix cand.colOps *
          (CNOTGate.circuitMatrix (cand.colOps.map CNOTGate.transpose) * M.inv *
            CNOTGate.circuitMatrix cand.rowOps.reverse)
        = CNOTGate.circuitMatrix cand.rowOps *
            (M.val * (colApplyMatrix cand.colOps *
              CNOTGate.circuitMatrix (cand.colOps.map CNOTGate.transpose)) * M.inv) *
            CNOTGate.circuitMatrix cand.rowOps.reverse := by simp only [Matrix.mul_assoc]
      _ = CNOTGate.circuitMatrix cand.rowOps * (M.val * M.inv) *
            CNOTGate.circuitMatrix cand.rowOps.reverse := by
              rw [colApplyMatrix_mul_transpose_circuit, Matrix.mul_one]
      _ = CNOTGate.circuitMatrix cand.rowOps * CNOTGate.circuitMatrix cand.rowOps.reverse := by
              rw [M.val_inv, Matrix.mul_one]
      _ = 1 := CNOTGate.circuitMatrix_mul_reverse cand.rowOps
  inv_val := by
    rw [← hred]
    calc
      CNOTGate.circuitMatrix (cand.colOps.map CNOTGate.transpose) * M.inv *
          CNOTGate.circuitMatrix cand.rowOps.reverse *
          (CNOTGate.circuitMatrix cand.rowOps * M.val * colApplyMatrix cand.colOps)
        = CNOTGate.circuitMatrix (cand.colOps.map CNOTGate.transpose) *
            (M.inv * (CNOTGate.circuitMatrix cand.rowOps.reverse *
              CNOTGate.circuitMatrix cand.rowOps) * M.val) *
            colApplyMatrix cand.colOps := by simp only [Matrix.mul_assoc]
      _ = CNOTGate.circuitMatrix (cand.colOps.map CNOTGate.transpose) * (M.inv * M.val) *
            colApplyMatrix cand.colOps := by
              rw [CNOTGate.circuitMatrix_reverse_mul, Matrix.mul_one]
      _ = CNOTGate.circuitMatrix (cand.colOps.map CNOTGate.transpose) *
            colApplyMatrix cand.colOps := by
              rw [M.inv_val, Matrix.mul_one]
      _ = 1 := transpose_circuit_mul_colApplyMatrix cand.colOps

/-- **Algorithm 2 (`\label{alg:circ_full}`, `main.tex:468-497`)**: Given an invertible `2^n × 2^n`
matrix `M`, a list of candidate reductions (including the fallback `d = 0` identity candidate), a
sound synthesizer `heu`, and a cost score `score` to minimize (fixing the `C ← bestC` typo at
`main.tex:491` to `bestC ← C`), select the best assembled CNOT circuit and output permutation. -/
def synthesizeCirculant {n : ℕ} (M : GL (Fin (2 ^ n)) (ZMod 2))
    (heu : CNOTSynthesizer (2 ^ n))
    (score : List (CNOTGate (2 ^ n)) → ℕ)
    (candidates : List { c : CirculantCandidate (2 ^ n) //
      CNOTGate.circuitMatrix c.rowOps * (M : Matrix _ _ _) * colApplyMatrix c.colOps = c.matrix }) :
    List (CNOTGate (2 ^ n)) × Equiv.Perm (Fin (2 ^ n)) :=
  let fallback := heu.synth M
  candidates.foldl (fun best ⟨cand, hred⟩ =>
    let (C, σ) := heu.synth (candidateToGL M cand hred)
    let assembled := assembleCirculantCircuit cand.rowOps cand.colOps C σ
    if score assembled < score best.1 then (assembled, σ) else best) fallback

/-- **Soundness of Algorithm 2 (`\label{alg:circ_full}`, `main.tex:468-497`)**: The CNOT circuit
and permutation `(bestC, bestσ)` returned by `synthesizeCirculant` always faithfully implement
`bestσ.permMatrix * M` (and have score at most the fallback `heu.synth M`). -/
theorem synthesizeCirculant_sound {n : ℕ} (M : GL (Fin (2 ^ n)) (ZMod 2))
    (heu : CNOTSynthesizer (2 ^ n))
    (score : List (CNOTGate (2 ^ n)) → ℕ)
    (candidates : List { c : CirculantCandidate (2 ^ n) //
      CNOTGate.circuitMatrix c.rowOps * (M : Matrix _ _ _) * colApplyMatrix c.colOps = c.matrix }) :
    let res := synthesizeCirculant M heu score candidates
    CNOTGate.circuitMatrix res.1 = res.2.permMatrix (ZMod 2) * (M : Matrix _ _ _) ∧
    score res.1 ≤ score (heu.synth M).1 := by
  have hfold :
      ∀ (l : List { c : CirculantCandidate (2 ^ n) //
          CNOTGate.circuitMatrix c.rowOps * (M : Matrix _ _ _) *
            colApplyMatrix c.colOps = c.matrix })
        (init : List (CNOTGate (2 ^ n)) × Equiv.Perm (Fin (2 ^ n))),
        CNOTGate.circuitMatrix init.1 = init.2.permMatrix (ZMod 2) * (M : Matrix _ _ _) →
        let res := l.foldl (fun best ⟨cand, hred⟩ =>
          let (C, σ) := heu.synth (candidateToGL M cand hred)
          let assembled := assembleCirculantCircuit cand.rowOps cand.colOps C σ
          if score assembled < score best.1 then (assembled, σ) else best) init
        CNOTGate.circuitMatrix res.1 = res.2.permMatrix (ZMod 2) * (M : Matrix _ _ _) ∧
        score res.1 ≤ score init.1 := by
    intro l
    induction l with
    | nil =>
      intro init hinit
      exact ⟨hinit, le_rfl⟩
    | cons x l ih =>
      intro init hinit
      rcases x with ⟨cand, hred⟩
      simp only [List.foldl_cons]
      set p := heu.synth (candidateToGL M cand hred)
      set assembled := assembleCirculantCircuit cand.rowOps cand.colOps p.1 p.2
      have hass : CNOTGate.circuitMatrix assembled =
          p.2.permMatrix (ZMod 2) * (M : Matrix _ _ _) := by
        have hp : CNOTGate.circuitMatrix p.1 = p.2.permMatrix (ZMod 2) * cand.matrix :=
          heu.sound (candidateToGL M cand hred)
        exact assembleCirculantCircuit_sound hred hp
      by_cases hlt : score assembled < score init.1
      · simp only [hlt, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih (assembled, p.2) hass
        exact ⟨h1, h2.trans (Nat.le_of_lt hlt)⟩
      · simp only [hlt, ↓reduceIte]
        exact ih init hinit
  exact hfold candidates (heu.synth M) (heu.sound M)

/-! ### Formalization Note witness: Algorithm 1 line 444 vs Algorithm 2 lines 484–488 -/

/-- **Compiling counterexample (`## Formalization Notes`, `main.tex:444` vs `main.tex:484-488`)**:
On a concrete 4×4 matrix with asymmetric depth-2 bit choices (`L₁` adding rows `2 → 0, 3 → 1` and
`L₂` adding `1 → 0` in the top half and `2 → 3` in the bottom half), `L₁` and `L₂` do not commute.
Consequently, concatenating `C''_r ++ C'_r` (as written in `main.tex:444`) and then reversing `C_r`
(as in `main.tex:486`) yields `circuitMatrix (C''_r ++ C'_r).reverse * M' ≠ M`, whereas the repaired
outer-before-inner order `C'_r ++ C''_r` yields `M` identically. -/
theorem alg1_alg2_literal_order_counterexample :
    let L₁ : List (CNOTGate 4) := [⟨2, 0, by decide⟩, ⟨3, 1, by decide⟩]
    let L₂ : List (CNOTGate 4) := [⟨1, 0, by decide⟩, ⟨2, 3, by decide⟩]
    let M : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1
    let M' : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      CNOTGate.circuitMatrix L₂ * (CNOTGate.circuitMatrix L₁ * M)
    let C_r_literal : List (CNOTGate 4) := L₂ ++ L₁
    let C_r_repaired : List (CNOTGate 4) := L₁ ++ L₂
    CNOTGate.circuitMatrix C_r_literal.reverse * M' ≠ M ∧
    CNOTGate.circuitMatrix C_r_repaired.reverse * M' = M := by
  dsimp only
  let g₁ : CNOTGate 4 := ⟨2, 0, by decide⟩
  let g₂ : CNOTGate 4 := ⟨3, 1, by decide⟩
  let g₃ : CNOTGate 4 := ⟨1, 0, by decide⟩
  let g₄ : CNOTGate 4 := ⟨2, 3, by decide⟩
  constructor
  · intro heq
    have h12 := congrFun (congrFun heq 1) 2
    change (CNOTGate.circuitMatrix ([g₃, g₄] ++ [g₁, g₂]).reverse *
        (CNOTGate.circuitMatrix [g₃, g₄] *
          (CNOTGate.circuitMatrix [g₁, g₂] * (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))))) 1 2 =
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) 1 2 at h12
    simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
      CNOTGate.circuitMatrix_cons, CNOTGate.circuitMatrix_nil, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc] at h12
    rw [CNOTGate.toMatrix_mul_apply_of_ne (g := g₃) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₄) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₁) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_target (g := g₂),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₄) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₃) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_target (g := g₂),
      CNOTGate.toMatrix_mul_apply_target (g := g₄),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₃) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₃) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₂) (ha := by decide),
      CNOTGate.toMatrix_mul_apply_of_ne (g := g₂) (ha := by decide)] at h12
    simp only [g₁, g₂, g₄, CNOTGate.toMatrix_apply, Matrix.one_apply] at h12
    revert h12
    decide
  · rw [Matrix.mul_one, ← CNOTGate.circuitMatrix_append, CNOTGate.circuitMatrix_reverse_mul]

end ProcessCirculant

/-! ### Algorithm 3: Unit Upper-Triangular Matrix Synthesis (`\label{alg:upper_tri}`,
`main.tex:744-767`) -/

section UnitUpperTriangular

/-- Number of nonzero entries strictly above the diagonal in a binary matrix `M`. -/
@[expose]
def offDiagWeight {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ M p.1 p.2 ≠ 0).card

/-- Card formula for `offDiagWeight`. -/
theorem offDiagWeight_eq_card {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    offDiagWeight M =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ M p.1 p.2 ≠ 0).card :=
  rfl

/-- A unit upper-triangular matrix with `offDiagWeight M = 0` equals the identity matrix `1`. -/
theorem eq_one_of_blockUnitriangular_of_offDiagWeight_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : M.BlockUnitriangular id) (hw : offDiagWeight M = 0) :
    M = 1 := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Matrix.one_apply_ne (ne_of_lt hij)]
    by_contra hne
    have hmem : (i, j) ∈ Finset.univ.filter
        (fun p : Fin n × Fin n => p.1 < p.2 ∧ M p.1 p.2 ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hne⟩
    have hpos : 0 < offDiagWeight M := Finset.card_pos.mpr ⟨(i, j), hmem⟩
    omega
  · simpa using hU.apply_of_eq (i := i) (j := i) rfl
  · rw [Matrix.one_apply_ne (ne_of_gt hji)]
    exact hU.blockTriangular hji

/-- Predicate testing membership in `S = { i : ∀ k ≠ i, M[i][k] = 0 }` (`main.tex:752`). -/
def isUnitRow {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) : Bool :=
  (List.finRange n).all fun k => decide (k = i ∨ M i k = 0)

theorem isUnitRow_eq_true_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) :
    isUnitRow M i = true ↔ ∀ k : Fin n, k ≠ i → M i k = 0 := by
  simp only [isUnitRow, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro h k hki
    exact (h k).resolve_left hki
  · intro h k
    by_cases hki : k = i
    · exact Or.inl hki
    · exact Or.inr (h k hki)

/-- One `while`-loop iteration of Algorithm 3 (`\label{alg:upper_tri}`, `main.tex:752-763`):
computes `S` and `T`, greedily matches disjoint `(i, j)` pairs with `i ∈ S`, `j ∈ T`,
`M[j][i] = 1`, adding row `i` to row `j` and appending `CNOT(i, j)` to the parallel layer. -/
def alg3Step {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) × List (CNOTGate n) :=
  let S : List (Fin n) := (List.finRange n).filter (fun i => isUnitRow M i)
  let T : List (Fin n) :=
    (List.finRange n).filter (fun j => S.any fun i => decide (i ≠ j ∧ M j i = 1))
  let res := T.foldl
    (fun (st : Matrix (Fin n) (Fin n) (ZMod 2) × List (CNOTGate n) × List (Fin n)) j =>
      S.foldl
        (fun (st' : Matrix (Fin n) (Fin n) (ZMod 2) × List (CNOTGate n) × List (Fin n)) i =>
          let (curM, curGates, usedL) := st'
          if h : i ≠ j ∧ curM j i = 1 ∧ i ∉ usedL ∧ j ∉ usedL then
            let g : CNOTGate n := ⟨i, j, h.1⟩
            (g.toMatrix * curM, curGates ++ [g], i :: j :: usedL)
          else st')
        st)
    (M, [], [])
  (res.1, res.2.1)

/-- Adding a unit row `i` (`M i = e_i`) to row `j` (`j < i`, `M j i = 1`) flips ONLY entry
`(j, i)` from `1` to `0`, preserving `BlockUnitriangular id` and reducing `offDiagWeight` by 1. -/
private theorem unitRow_elim_step {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : M.BlockUnitriangular id) {i j : Fin n} (hij : i ≠ j)
    (hi : ∀ k, k ≠ i → M i k = 0) (hji : M j i = 1) :
    let g : CNOTGate n := ⟨i, j, hij⟩
    let M' := g.toMatrix * M
    (∀ a b, M' a b = if a = j ∧ b = i then 0 else M a b) ∧
    M'.BlockUnitriangular id ∧
    offDiagWeight M' + 1 = offDiagWeight M := by
  have hlt : j < i := by
    rcases lt_trichotomy j i with h | h | h
    · exact h
    · exact absurd h.symm hij
    · have h0 : M j i = 0 := hU.blockTriangular h
      rw [hji] at h0
      exact absurd h0 (by decide)
  have hMii : M i i = 1 := by simpa using hU.apply_of_eq (i := i) (j := i) rfl
  let g : CNOTGate n := ⟨i, j, hij⟩
  have hentry : ∀ a b : Fin n, (g.toMatrix * M) a b = if a = j ∧ b = i then 0 else M a b := by
    intro a b
    by_cases ha : a = j
    · subst ha
      rw [CNOTGate.toMatrix_mul_apply_target]
      by_cases hb : b = i
      · subst hb
        simp only [true_and, ↓reduceIte, g, hji, hMii]
        decide
      · simp only [hb, and_false, ↓reduceIte, g, hi b hb, add_zero]
    · rw [CNOTGate.toMatrix_mul_apply_of_ne (ha := ha)]
      simp [ha]
  have hU' : (g.toMatrix * M).BlockUnitriangular id := by
    rw [Matrix.blockUnitriangular_iff]
    refine ⟨?_, ?_⟩
    · intro a b hba
      rw [hentry]
      split_ifs with h
      · rfl
      · exact hU.blockTriangular hba
    · intro a b hab
      subst hab
      rw [hentry]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hij.symm
      · exact hU.apply_of_eq rfl
  have hwt : offDiagWeight (g.toMatrix * M) + 1 = offDiagWeight M := by
    let s := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ M p.1 p.2 ≠ 0
    let s' := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (g.toMatrix * M) p.1 p.2 ≠ 0
    have hmem : (j, i) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by rw [hji]; decide⟩
    have hserase : s' = s.erase (j, i) := by
      ext ⟨a, b⟩
      simp only [s', s, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hentry]
      by_cases h : a = j ∧ b = i
      · simp [h]
      · simp [h]
    change s'.card + 1 = s.card
    rw [hserase, Finset.card_erase_add_one hmem]
  exact ⟨hentry, hU', hwt⟩

/-- Key invariant and progress theorem for one iteration of Algorithm 3 (`main.tex:752-763`). -/
theorem alg3Step_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : M.BlockUnitriangular id) :
    (alg3Step M).1.BlockUnitriangular id ∧
    CNOTGate.circuitMatrix (alg3Step M).2 * M = (alg3Step M).1 ∧
    IsParallelLayer (alg3Step M).2 ∧
    offDiagWeight (alg3Step M).1 + (alg3Step M).2.length = offDiagWeight M ∧
    (M ≠ 1 → 1 ≤ (alg3Step M).2.length) := by
  let S : List (Fin n) := (List.finRange n).filter (fun i => isUnitRow M i)
  let T : List (Fin n) :=
    (List.finRange n).filter (fun j => S.any fun i => decide (i ≠ j ∧ M j i = 1))
  let Inv : Matrix (Fin n) (Fin n) (ZMod 2) × List (CNOTGate n) × List (Fin n) → Prop :=
    fun ⟨curM, curGates, usedL⟩ =>
      curM.BlockUnitriangular id ∧
      CNOTGate.circuitMatrix curGates * M = curM ∧
      IsParallelLayer curGates ∧
      (∀ q ∈ curGates.flatMap CNOTGate.qubits, q ∈ usedL) ∧
      (∀ i ∈ S, ∀ k, k ≠ i → curM i k = 0) ∧
      offDiagWeight curM + curGates.length = offDiagWeight M ∧
      (curGates = [] → curM = M ∧ usedL = [])
  let innerStep (j : Fin n)
      (st' : Matrix (Fin n) (Fin n) (ZMod 2) × List (CNOTGate n) × List (Fin n)) (i : Fin n) :=
    let (curM, curGates, usedL) := st'
    if h : i ≠ j ∧ curM j i = 1 ∧ i ∉ usedL ∧ j ∉ usedL then
      let g : CNOTGate n := ⟨i, j, h.1⟩
      (g.toMatrix * curM, curGates ++ [g], i :: j :: usedL)
    else st'
  have hinner_pres : ∀ (j i : Fin n) (hiS : i ∈ S)
      (st : Matrix (Fin n) (Fin n) (ZMod 2) × List (CNOTGate n) × List (Fin n)),
      Inv st → Inv (innerStep j st i) := by
    intro j i hiS ⟨curM, curGates, usedL⟩ hInv
    rcases hInv with ⟨hcurU, hcurEq, hcurPar, hcurSub, hcurS, hcurWt, hcurNil⟩
    dsimp only [innerStep]
    split_ifs with h
    · rcases h with ⟨hij, hji, hiNot, hjNot⟩
      let g : CNOTGate n := ⟨i, j, hij⟩
      have hstep := unitRow_elim_step hcurU hij (hcurS i hiS) hji
      rcases hstep with ⟨hentry, hU', hwt'⟩
      refine ⟨hU', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [CNOTGate.circuitMatrix_append, CNOTGate.circuitMatrix_singleton, Matrix.mul_assoc,
          hcurEq]
      · exact isParallelLayer_append_singleton hcurPar
          (fun hm => hiNot (hcurSub i hm))
          (fun hm => hjNot (hcurSub j hm))
      · intro q hq
        rw [List.flatMap_append, List.flatMap_singleton, List.mem_append] at hq
        rcases hq with hq | hq
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hcurSub q hq))
        · simp only [CNOTGate.qubits_eq, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro i' hi' k hki'
        rw [hentry]
        split_ifs with hcond
        · rfl
        · exact hcurS i' hi' k hki'
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro hnil
        exact absurd hnil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · exact ⟨hcurU, hcurEq, hcurPar, hcurSub, hcurS, hcurWt, hcurNil⟩
  have hinit : Inv (M, [], []) := by
    refine ⟨hU, by simp, isParallelLayer_nil, by simp, ?_, by simp, fun _ => ⟨rfl, rfl⟩⟩
    intro i hiS
    have his : isUnitRow M i = true := (List.mem_filter.mp hiS).2
    exact (isUnitRow_eq_true_iff M i).mp his
  have houter_pres : ∀ (lT : List (Fin n)) (st : _), Inv st →
      Inv (lT.foldl (fun st j => S.foldl (innerStep j) st) st) := by
    intro lT
    induction lT with
    | nil => intro st hst; exact hst
    | cons j lT ih =>
      intro st hst
      rw [List.foldl_cons]
      apply ih
      have hfoldS : ∀ (lS : List (Fin n)), (∀ i ∈ lS, i ∈ S) →
          ∀ st', Inv st' → Inv (lS.foldl (innerStep j) st') := by
        intro lS
        induction lS with
        | nil => intro _ st' hst'; exact hst'
        | cons i lS ihS =>
          intro hsub st' hst'
          rw [List.foldl_cons]
          exact ihS (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) _
            (hinner_pres j i (hsub i List.mem_cons_self) st' hst')
      exact hfoldS S (fun _ h => h) st hst
  have hnonempty_inner : ∀ (j : Fin n) (lS : List (Fin n)) (st : _),
      st.2.1 ≠ [] → (lS.foldl (innerStep j) st).2.1 ≠ [] := by
    intro j lS
    induction lS with
    | nil => intro st h; exact h
    | cons i lS ih =>
      intro ⟨curM, curGates, usedL⟩ h
      rw [List.foldl_cons]
      apply ih
      dsimp only [innerStep]
      split_ifs
      · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · exact h
  have hnonempty_outer : ∀ (lT : List (Fin n)) (st : _),
      st.2.1 ≠ [] → (lT.foldl (fun st j => S.foldl (innerStep j) st) st).2.1 ≠ [] := by
    intro lT
    induction lT with
    | nil => intro st h; exact h
    | cons j lT ih =>
      intro st h
      rw [List.foldl_cons]
      exact ih _ (hnonempty_inner j S st h)
  have hres := houter_pres T (M, [], []) hinit
  rcases hres with ⟨hresU, hresEq, hresPar, _, _, hresWt, _⟩
  refine ⟨hresU, hresEq, hresPar, hresWt, ?_⟩
  intro hMne1
  have hwpos : 0 < offDiagWeight M := by
    by_contra h0
    have hw0 : offDiagWeight M = 0 := Nat.eq_zero_of_not_pos h0
    exact hMne1 (eq_one_of_blockUnitriangular_of_offDiagWeight_zero hU hw0)
  let Uset := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ M p.1 p.2 ≠ 0
  have hUne : Uset.Nonempty := Finset.card_pos.mp hwpos
  obtain ⟨⟨j₀, i₀⟩, hmem₀, hmax⟩ := Finset.exists_max_image Uset (fun p => p.2.val) hUne
  have hmem₀' := Finset.mem_filter.mp hmem₀
  have hj₀i₀ : j₀ < i₀ := hmem₀'.2.1
  have hMj₀i₀ : M j₀ i₀ = 1 := by
    have hne0 : M j₀ i₀ ≠ 0 := hmem₀'.2.2
    have hval : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact hval _ hne0
  have hi₀S : i₀ ∈ S := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange i₀, (isUnitRow_eq_true_iff M i₀).mpr ?_⟩
    intro k hki₀
    rcases lt_trichotomy k i₀ with hlt | heq | hgt
    · exact hU.blockTriangular hlt
    · exact absurd heq hki₀
    · by_contra hne0
      have hkmem : (i₀, k) ∈ Uset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hne0⟩
      have hle : k.val ≤ i₀.val := hmax (i₀, k) hkmem
      have hgtval : i₀.val < k.val := hgt
      omega
  have hj₀T : j₀ ∈ T := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange j₀, List.any_eq_true.mpr ⟨i₀, hi₀S, ?_⟩⟩
    exact decide_eq_true ⟨ne_of_gt hj₀i₀, hMj₀i₀⟩
  have hne_nil : (T.foldl (fun st j => S.foldl (innerStep j) st) (M, [], [])).2.1 ≠ [] := by
    have htrigger : ∀ (lT : List (Fin n)), j₀ ∈ lT →
        ∀ st, Inv st → (lT.foldl (fun st j => S.foldl (innerStep j) st) st).2.1 ≠ [] := by
      intro lT
      induction lT with
      | nil => intro hmem; exact absurd hmem List.not_mem_nil
      | cons j lT ih =>
        intro hmem st hst
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · apply hnonempty_outer lT
          have htrS : ∀ (lS : List (Fin n)), i₀ ∈ lS → (∀ i ∈ lS, i ∈ S) →
              ∀ st', Inv st' → (lS.foldl (innerStep j₀) st').2.1 ≠ [] := by
            intro lS
            induction lS with
            | nil => intro hm; exact absurd hm List.not_mem_nil
            | cons i lS ihS =>
              intro hm hsub st' hst'
              rw [List.foldl_cons]
              rcases List.mem_cons.mp hm with rfl | hm'
              · apply hnonempty_inner j₀ lS
                rcases st' with ⟨curM, curGates, usedL⟩
                by_cases hcg : curGates = []
                · obtain ⟨hMeq, hLeq⟩ := hst'.2.2.2.2.2.2 hcg
                  dsimp only [innerStep]
                  have hcond : i₀ ≠ j₀ ∧ curM j₀ i₀ = 1 ∧ i₀ ∉ usedL ∧ j₀ ∉ usedL := by
                    rw [hMeq, hLeq]
                    exact ⟨ne_of_gt hj₀i₀, hMj₀i₀, List.not_mem_nil, List.not_mem_nil⟩
                  simp [hcond]
                · dsimp only [innerStep]
                  split_ifs
                  · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
                  · exact hcg
              · exact ihS hm' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) _
                  (hinner_pres j₀ i (hsub i List.mem_cons_self) st' hst')
          exact htrS S hi₀S (fun _ h => h) st hst
        · have hstep_inv : Inv (S.foldl (innerStep j) st) := by
            have hfoldS : ∀ (lS : List (Fin n)), (∀ i ∈ lS, i ∈ S) →
                ∀ st', Inv st' → Inv (lS.foldl (innerStep j) st') := by
              intro lS
              induction lS with
              | nil => intro _ st' hst'; exact hst'
              | cons i lS ihS =>
                intro hsub st' hst'
                rw [List.foldl_cons]
                exact ihS (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) _
                  (hinner_pres j i (hsub i List.mem_cons_self) st' hst')
            exact hfoldS S (fun _ h => h) st hst
          exact ih hmem' _ hstep_inv
    exact htrigger T hj₀T (M, [], []) hinit
  exact List.length_pos_of_ne_nil hne_nil

/-- Fuel-bounded recursion for Algorithm 3 (`\label{alg:upper_tri}`, `main.tex:751-765`). -/
def synthUnitUpperTriangularAux {n : ℕ} :
    ℕ → Matrix (Fin n) (Fin n) (ZMod 2) → List (List (CNOTGate n))
  | 0, _ => []
  | fuel + 1, M =>
    if M = 1 then []
    else
      let (M', layer) := alg3Step M
      layer :: synthUnitUpperTriangularAux fuel M'

/-- **Algorithm 3 (`\label{alg:upper_tri}`, `main.tex:744-767`)**: Synthesizes a valid layered
CNOT circuit for any unit upper-triangular matrix `M : Matrix (Fin n) (Fin n) (ZMod 2)`.
Returns layers in reduction order; executing `Ls.reverse.flatten` implements `M`. -/
def synthUnitUpperTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    List (List (CNOTGate n)) :=
  synthUnitUpperTriangularAux (offDiagWeight M) M

private theorem synthUnitUpperTriangularAux_spec {n : ℕ} :
    ∀ (fuel : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      M.BlockUnitriangular id → offDiagWeight M ≤ fuel →
      let Ls := synthUnitUpperTriangularAux fuel M
      IsValidLayered Ls ∧
      CNOTGate.circuitMatrix Ls.reverse.flatten = M ∧
      layeredGateCount Ls = offDiagWeight M
  | 0, M, hU, hle => by
    have hw0 : offDiagWeight M = 0 := Nat.le_zero.mp hle
    have hM1 : M = 1 := eq_one_of_blockUnitriangular_of_offDiagWeight_zero hU hw0
    refine ⟨isValidLayered_nil, ?_, ?_⟩
    · simp [synthUnitUpperTriangularAux, hM1]
    · simp [synthUnitUpperTriangularAux, hw0]
  | fuel + 1, M, hU, hle => by
    simp only [synthUnitUpperTriangularAux]
    by_cases hM1 : M = 1
    · subst hM1
      have hw0 : offDiagWeight (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 0 := by
        rw [offDiagWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨i, j⟩ _ ⟨hij, hne⟩
        exact hne (Matrix.one_apply_ne (ne_of_lt hij))
      simp [hw0]
    · simp only [hM1, ↓reduceIte]
      obtain ⟨hU', hEq', hPar', hWt', hProg'⟩ := alg3Step_spec hU
      have hlen_pos : 1 ≤ (alg3Step M).2.length := hProg' hM1
      have hle' : offDiagWeight (alg3Step M).1 ≤ fuel := by omega
      obtain ⟨hVal, hMat, hCnt⟩ :=
        synthUnitUpperTriangularAux_spec fuel (alg3Step M).1 hU' hle'
      refine ⟨isValidLayered_cons.mpr ⟨hPar', hVal⟩, ?_, ?_⟩
      · rw [List.reverse_cons, List.flatten_append, List.flatten_singleton,
          CNOTGate.circuitMatrix_append, hMat]
        calc
          CNOTGate.circuitMatrix (alg3Step M).2 * (alg3Step M).1
            = CNOTGate.circuitMatrix (alg3Step M).2 *
                (CNOTGate.circuitMatrix (alg3Step M).2 * M) := by rw [← hEq']
          _ = (CNOTGate.circuitMatrix (alg3Step M).2 * CNOTGate.circuitMatrix (alg3Step M).2) *
                M := by rw [Matrix.mul_assoc]
          _ = M := by rw [hPar'.circuitMatrix_mul_self, Matrix.one_mul]
      · rw [layeredGateCount_cons, hCnt]
        omega

/-- **Main Correctness Theorem for Algorithm 3 (`\label{alg:upper_tri}`, `main.tex:744-767`)**:
For every unit upper-triangular binary matrix `M` (`M.BlockUnitriangular id`):
1. `synthUnitUpperTriangular M` produces a valid layered CNOT circuit `Ls` (hence `Ls.reverse` is
   also a valid layered CNOT circuit);
2. Executing `Ls.reverse.flatten` implements `M` exactly (`circuitMatrix Ls.reverse.flatten = M`),
   while forward execution `Ls.flatten` implements `M⁻¹` (`circuitMatrix Ls.flatten * M = 1`);
3. The total CNOT gate count equals `offDiagWeight M` (one CNOT per strictly upper-triangular `1`);
4. The ASAP quantum depth is at most `Ls.length`. -/
theorem synthUnitUpperTriangular_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : M.BlockUnitriangular id) :
    let Ls := synthUnitUpperTriangular M
    IsValidLayered Ls.reverse ∧
    CNOTGate.circuitMatrix Ls.reverse.flatten = M ∧
    CNOTGate.circuitMatrix Ls.flatten * M = 1 ∧
    layeredGateCount Ls.reverse = offDiagWeight M ∧
    asapQuantumDepth Ls.reverse.flatten ≤ Ls.length := by
  obtain ⟨hVal, hMat, hCnt⟩ :=
    synthUnitUpperTriangularAux_spec (offDiagWeight M) M hU le_rfl
  dsimp only [synthUnitUpperTriangular]
  refine ⟨hVal.reverse, hMat, ?_, ?_, ?_⟩
  · have hcancel := hVal.circuitMatrix_flatten_mul_reverse
    rwa [hMat] at hcancel
  · rw [layeredGateCount_reverse]
    exact hCnt
  · simpa using asapQuantumDepth_flatten_le hVal.reverse

/-- **Formalization Note witness (`main.tex:759`)**: On the 3×3 unit upper-triangular matrix
`M = [[1, 1, 0], [0, 1, 1], [0, 0, 1]]`, executing the row-reduction gates of Algorithm 3 in
forward (append) order gives `M⁻¹ ≠ M`, whereas reversing the layers (`Ls.reverse.flatten`) gives
`M` exactly. -/
theorem alg3_forward_order_counterexample :
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
      Matrix.of fun i j => if i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
    let Ls := synthUnitUpperTriangular M
    M.BlockUnitriangular id ∧
    CNOTGate.circuitMatrix Ls.reverse.flatten = M ∧
    CNOTGate.circuitMatrix Ls.flatten ≠ M := by
  dsimp only
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j => if i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
  have hU : M.BlockUnitriangular id := by
    rw [Matrix.blockUnitriangular_iff]
    refine ⟨?_, ?_⟩
    · intro i j hji
      fin_cases i <;> fin_cases j <;> simp_all [M]
    · intro i j hij
      subst hij
      fin_cases i <;> simp [M, Matrix.one_apply]
  obtain ⟨_, hMat, hInv, _, _⟩ := synthUnitUpperTriangular_spec hU
  refine ⟨hU, hMat, ?_⟩
  intro hEq
  rw [hEq] at hInv
  have h02 := congrFun (congrFun hInv 0) 2
  simp [M, Matrix.mul_apply, Fin.sum_univ_three] at h02

end UnitUpperTriangular

end Papers.arxiv_2511_18226
