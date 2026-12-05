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

public import Papers.arxiv_2511_18226.Algorithms

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete Cryptographic Applications: AES MixColumn and Whirlwind $M_0$

This module formalizes the concrete linear-layer implementations and verification results from
Section 4.4, Section 5, and Appendices A–C of Buji Xu and Xiaoming Sun, *Utilizing Circulant
Structure to Optimize the Implementations of Linear Layers* (`arXiv:2511.18226`).

## Main definitions

* `bitRowsToMatrix`, `bitRowsId`, `bitRowsApplyGate`, `bitRowsApplyColGate`, `bitRowsSim`,
  `bitRowsPerm`: a fast `List (BitVec n)` binary matrix simulator proved symbolically sound against
  `CNOTGate.circuitMatrix`, `colApplyMatrix`, and `Equiv.Perm.permMatrix` over `ZMod 2`.
* `aesByte01`, `aesByte02`, `aesByte03`, `aesMixColumnMatrix`, `aesUpperTriMatrix`: exact
  $\mathbb{F}_2$-matrix definitions of AES MixColumn and its unit upper-triangular reduction
  (Appendix A, Equations (24)–(26), `main.tex:709-739`).
* `aesRowOps`, `aesColOps`, `aesUpperTriLayers`, `aesMixColumnDepth10Layers`: the 64-CNOT
  Theorem 3 reduction (Algorithm 1 at depth 2), the 7-layer 41-CNOT Algorithm 3 synthesis of
  $U_{\mathrm{AES}}$, and the compacted depth-10, 105-CNOT quantum circuit for AES MixColumn
  (Table 3 `Ours(Alg. 3)`, `main.tex:627`).
* `whirlwindM0Matrix`, `whirlwindDepth17Layers`, `whirlwindDepth17Perm`, `whirlwind159Gates`,
  `whirlwind159Perm`: exact matrix and circuit data for Whirlwind $M_0$ from Appendix B (Table 4,
  depth 17, 200 CNOTs, `main.tex:530, 769-824`) and Appendix C (Table 5, 159 XORs,
  `main.tex:665, 827-901`).
* `exactCNOTSynthesizer`: unconditional non-vacuity instance of `CNOTSynthesizer` for Algorithm 2.

## Main results

* `bitRowsSim_sound`, `bitRowsColSim_sound`, `bitRowsPerm_sound`: symbolic soundness of the
  `BitVec` matrix simulator under standard Lean axioms.
* `aesUpperTriMatrix_unitUpperTriangular`, `offDiagWeight_aesUpperTriMatrix`: $U_{\mathrm{AES}}$
  is unit upper-triangular with exactly `41` strictly upper-triangular nonzero entries.
* `aesMixColumn_processCirculantRun`, `aesMixColumn_to_upperTri`: Algorithm 1 at depth 2 maps
  `aesMixColumnMatrix` to `aesUpperTriMatrix` via 32 row and 32 column CNOT operations.
* `aesUpperTri_depth_7_gates_41`: `aesUpperTriLayers` is a valid 7-layer, 41-CNOT circuit
  implementing `aesUpperTriMatrix`.
* `aesMixColumn_depth_10_gates_105`, `aesMixColumn_complexity_bounds`: `aesMixColumnDepth10Layers`
  is a valid 10-layer, 105-CNOT circuit implementing `aesMixColumnMatrix` exactly, proving
  `asapQuantumDepth ≤ 10`, `sXorCount ≤ 105`, and `gXorCount ≤ 105`.
* `whirlwindDepth17_spec`, `whirlwind159_spec`, `whirlwindM0_complexity_bounds`,
  `whirlwindM0_blockSymmetric`: Tables 4 and 5 both implement the exact same invertible 32×32
  matrix `whirlwindM0Matrix` (3-level 2×2 block-circulant at block sizes 16, 8, and 4), certifying
  quantum depth `≤ 17` (200 CNOTs), `sXorCountUpToPerm ≤ 159`, and `gXorCount ≤ 159`.
-/

public section

namespace Papers.arxiv_2511_18226

open Matrix

/-! ### Verified `List (BitVec n)` binary matrix simulator -/

section BitVecSimulator

/-- Interpret a list of `n`-bit row bitvectors as an `n × n` matrix over `ZMod 2`. -/
def bitRowsToMatrix {n : ℕ} (rows : List (BitVec n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if (rows.getD i.val 0).getLsbD j.val then 1 else 0

/-- Identity matrix rows encoded as `BitVec n`. -/
def bitRowsId (n : ℕ) : List (BitVec n) :=
  (List.finRange n).map fun i => BitVec.ofNat n (2 ^ i.val)

/-- Apply a row-addition CNOT gate (`row[target] ← row[target] ⊕ row[control]`). -/
def bitRowsApplyGate {n : ℕ} (rows : List (BitVec n)) (g : CNOTGate n) : List (BitVec n) :=
  rows.set g.target.val (rows.getD g.target.val 0 ^^^ rows.getD g.control.val 0)

/-- Simulate a CNOT circuit `C` starting from `rows` (left-multiplying by `circuitMatrix C`). -/
def bitRowsApplyList {n : ℕ} (rows : List (BitVec n)) (C : List (CNOTGate n)) : List (BitVec n) :=
  C.foldl bitRowsApplyGate rows

/-- Simulate a CNOT circuit `C` starting from the identity matrix. -/
def bitRowsSim (n : ℕ) (C : List (CNOTGate n)) : List (BitVec n) :=
  bitRowsApplyList (bitRowsId n) C

/-- Apply a column-addition operation `g` (`col[target] ← col[target] ⊕ col[control]`, i.e.,
right-multiplying by `g.transpose.toMatrix`). -/
def bitRowsApplyColGate {n : ℕ} (rows : List (BitVec n)) (g : CNOTGate n) : List (BitVec n) :=
  let mask := BitVec.ofNat n (2 ^ g.target.val)
  rows.map fun r => if r.getLsbD g.control.val then r ^^^ mask else r

/-- Simulate right-multiplying `rows` by `colApplyMatrix C`. -/
def bitRowsApplyColList {n : ℕ} (rows : List (BitVec n)) (C : List (CNOTGate n)) :
    List (BitVec n) :=
  C.foldl bitRowsApplyColGate rows

/-- Permute rows of a `List (BitVec n)` by `σ` (left-multiplying by `σ.permMatrix (ZMod 2)`). -/
def bitRowsPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (rows : List (BitVec n)) : List (BitVec n) :=
  (List.finRange n).map fun i => rows.getD (σ i).val 0

/-- Build a `CNOTGate n` list from `(control, target)` index pairs. -/
def pairsToGates {n : ℕ} (ps : List (ℕ × ℕ)) : List (CNOTGate n) :=
  ps.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 then
      some ⟨⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩, fun heq => h.2.2 (congrArg Fin.val heq)⟩
    else none

private theorem zmod2_ite_xor (b₁ b₂ : Bool) :
    (if b₁ ^^ b₂ then (1 : ZMod 2) else 0) =
      (if b₁ then (1 : ZMod 2) else 0) + (if b₂ then (1 : ZMod 2) else 0) := by
  cases b₁ <;> cases b₂ <;> decide

private theorem bitRowsId_length (n : ℕ) : (bitRowsId n).length = n := by
  simp [bitRowsId]

private theorem bitRowsApplyGate_length {n : ℕ} (rows : List (BitVec n)) (g : CNOTGate n) :
    (bitRowsApplyGate rows g).length = rows.length := by
  simp [bitRowsApplyGate]

private theorem bitRowsApplyList_length {n : ℕ} (rows : List (BitVec n)) (C : List (CNOTGate n)) :
    (bitRowsApplyList rows C).length = rows.length := by
  induction C generalizing rows with
  | nil => rfl
  | cons g C ih =>
    simpa [bitRowsApplyList, List.foldl_cons, bitRowsApplyGate_length] using
      ih (bitRowsApplyGate rows g)

private theorem bitRowsApplyColGate_length {n : ℕ} (rows : List (BitVec n)) (g : CNOTGate n) :
    (bitRowsApplyColGate rows g).length = rows.length := by
  simp [bitRowsApplyColGate]

private theorem bitRowsApplyList_append {n : ℕ} (rows : List (BitVec n))
    (C₁ C₂ : List (CNOTGate n)) :
    bitRowsApplyList rows (C₁ ++ C₂) = bitRowsApplyList (bitRowsApplyList rows C₁) C₂ :=
  List.foldl_append

private theorem bitRowsApplyColList_append {n : ℕ} (rows : List (BitVec n))
    (C₁ C₂ : List (CNOTGate n)) :
    bitRowsApplyColList rows (C₁ ++ C₂) =
      bitRowsApplyColList (bitRowsApplyColList rows C₁) C₂ :=
  List.foldl_append

/-- `bitRowsId n` represents the `n × n` identity matrix over `ZMod 2`. -/
theorem bitRowsToMatrix_id (n : ℕ) :
    bitRowsToMatrix (bitRowsId n) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by
  ext i j
  have hi : i.val < (List.finRange n).length := by simp
  have hget : (bitRowsId n).getD i.val 0 = BitVec.ofNat n (2 ^ i.val) := by
    simp only [bitRowsId, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, List.getElem_finRange, Option.map_some, Option.getD_some]
    rfl
  simp only [bitRowsToMatrix, hget, BitVec.getLsbD_ofNat, j.isLt, decide_true, Bool.true_and,
    Nat.testBit_two_pow, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hval]

/-- Applying `bitRowsApplyGate` left-multiplies the matrix by `g.toMatrix`. -/
theorem bitRowsToMatrix_applyGate {n : ℕ} {rows : List (BitVec n)} (hlen : rows.length = n)
    (g : CNOTGate n) :
    bitRowsToMatrix (bitRowsApplyGate rows g) = g.toMatrix * bitRowsToMatrix rows := by
  ext i j
  by_cases hi : i = g.target
  · subst hi
    rw [CNOTGate.toMatrix_mul_apply_target]
    simp only [bitRowsToMatrix, bitRowsApplyGate, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by omega : g.target.val < rows.length), Option.getD_some,
      BitVec.getLsbD_xor, zmod2_ite_xor]
  · rw [CNOTGate.toMatrix_mul_apply_of_ne g _ hi]
    have hne : g.target.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp only [bitRowsToMatrix, bitRowsApplyGate, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne hne]

/-- Soundness of `bitRowsApplyList`: folding `bitRowsApplyGate` left-multiplies by
`CNOTGate.circuitMatrix C`. -/
theorem bitRowsApplyList_sound {n : ℕ} {rows : List (BitVec n)} (hlen : rows.length = n)
    (C : List (CNOTGate n)) :
    bitRowsToMatrix (bitRowsApplyList rows C) =
      CNOTGate.circuitMatrix C * bitRowsToMatrix rows := by
  induction C generalizing rows with
  | nil =>
    simp [bitRowsApplyList]
  | cons g C ih =>
    have hstep : bitRowsApplyList rows (g :: C) =
        bitRowsApplyList (bitRowsApplyGate rows g) C := rfl
    have hlen' : (bitRowsApplyGate rows g).length = n := by
      rw [bitRowsApplyGate_length, hlen]
    rw [hstep, CNOTGate.circuitMatrix_cons, ih hlen', bitRowsToMatrix_applyGate hlen g,
      Matrix.mul_assoc]

/-- **Soundness of `bitRowsSim`**: `bitRowsToMatrix (bitRowsSim n C) = CNOTGate.circuitMatrix C`. -/
theorem bitRowsSim_sound (n : ℕ) (C : List (CNOTGate n)) :
    bitRowsToMatrix (bitRowsSim n C) = CNOTGate.circuitMatrix C := by
  rw [bitRowsSim, bitRowsApplyList_sound (bitRowsId_length n), bitRowsToMatrix_id,
    Matrix.mul_one]

/-- Applying `bitRowsApplyColGate` right-multiplies the matrix by `g.transpose.toMatrix`. -/
theorem bitRowsToMatrix_applyColGate {n : ℕ} {rows : List (BitVec n)} (hlen : rows.length = n)
    (g : CNOTGate n) :
    bitRowsToMatrix (bitRowsApplyColGate rows g) =
      bitRowsToMatrix rows * g.transpose.toMatrix := by
  ext i j
  have hi : i.val < rows.length := by omega
  have hget : (bitRowsApplyColGate rows g).getD i.val 0 =
      let r := rows.getD i.val 0
      if r.getLsbD g.control.val then r ^^^ BitVec.ofNat n (2 ^ g.target.val) else r := by
    simp only [bitRowsApplyColGate, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  by_cases hj : j = g.target
  · subst hj
    have hmul : (bitRowsToMatrix rows * g.transpose.toMatrix) i g.target =
        bitRowsToMatrix rows i g.target + bitRowsToMatrix rows i g.control := by
      simpa [CNOTGate.transpose_control, CNOTGate.transpose_target] using
        CNOTGate.mul_toMatrix_apply_control g.transpose (bitRowsToMatrix rows) i
    rw [hmul, bitRowsToMatrix, hget]
    clear hget hmul
    dsimp only
    set r : BitVec n := rows.getD i.val 0
    by_cases hctrl : r.getLsbD g.control.val = true
    · simp only [hctrl, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, g.target.isLt,
        decide_true, Bool.true_and, Nat.testBit_two_pow, zmod2_ite_xor]
      simp only [bitRowsToMatrix, r, hctrl, ↓reduceIte]
    · simp only [hctrl, Bool.false_eq_true, ↓reduceIte, bitRowsToMatrix, r, add_zero]
  · have hmul : (bitRowsToMatrix rows * g.transpose.toMatrix) i j =
        bitRowsToMatrix rows i j := by
      simpa [CNOTGate.transpose_control, CNOTGate.transpose_target] using
        CNOTGate.mul_toMatrix_apply_of_ne g.transpose (bitRowsToMatrix rows) i hj
    rw [hmul, bitRowsToMatrix, hget]
    clear hget hmul
    dsimp only
    set r : BitVec n := rows.getD i.val 0
    have hne : g.target.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    by_cases hctrl : r.getLsbD g.control.val = true
    · simp only [hctrl, ↓reduceIte, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow, hne, decide_false, Bool.and_false, Bool.xor_false, bitRowsToMatrix, r]
    · simp only [hctrl, Bool.false_eq_true, ↓reduceIte, bitRowsToMatrix, r]

/-- **Soundness of `bitRowsApplyColList`**: folding `bitRowsApplyColGate` right-multiplies by
`colApplyMatrix C`. -/
theorem bitRowsColSim_sound {n : ℕ} {rows : List (BitVec n)} (hlen : rows.length = n)
    (C : List (CNOTGate n)) :
    bitRowsToMatrix (bitRowsApplyColList rows C) =
      bitRowsToMatrix rows * colApplyMatrix C := by
  induction C generalizing rows with
  | nil =>
    simp [bitRowsApplyColList]
  | cons g C ih =>
    have hstep : bitRowsApplyColList rows (g :: C) =
        bitRowsApplyColList (bitRowsApplyColGate rows g) C := rfl
    have hlen' : (bitRowsApplyColGate rows g).length = n := by
      rw [bitRowsApplyColGate_length, hlen]
    have hcol : colApplyMatrix (g :: C) = g.transpose.toMatrix * colApplyMatrix C := by
      simpa using colApplyMatrix_append [g] C
    rw [hstep, ih hlen', bitRowsToMatrix_applyColGate hlen g, hcol, Matrix.mul_assoc]

/-- **Soundness of `bitRowsPerm`**: permuting bit-rows by `σ` left-multiplies by
`σ.permMatrix (ZMod 2)`. -/
theorem bitRowsPerm_sound {n : ℕ} (σ : Equiv.Perm (Fin n)) (rows : List (BitVec n)) :
    bitRowsToMatrix (bitRowsPerm σ rows) = σ.permMatrix (ZMod 2) * bitRowsToMatrix rows := by
  ext i j
  have hperm : (σ.permMatrix (ZMod 2) * bitRowsToMatrix rows) i j =
      bitRowsToMatrix rows (σ i) j := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  rw [hperm]
  have hi : i.val < (List.finRange n).length := by simp
  have hget : (bitRowsPerm σ rows).getD i.val 0 = rows.getD (σ i).val 0 := by
    simp only [bitRowsPerm, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, List.getElem_finRange, Option.map_some, Option.getD_some]
    rfl
  simp only [bitRowsToMatrix, hget]

/-- Decidable `Nat`-index check certifying `IsParallelLayer` without unfolding module opacity. -/
private def checkParallelLayer {n : ℕ} (L : List (CNOTGate n)) : Bool :=
  decide (L.flatMap fun g => [g.control.val, g.target.val]).Nodup

private theorem isParallelLayer_of_check {n : ℕ} {L : List (CNOTGate n)}
    (h : checkParallelLayer L = true) : IsParallelLayer L := by
  rw [isParallelLayer_iff]
  have hnodup : (L.flatMap fun g => [g.control.val, g.target.val]).Nodup :=
    of_decide_eq_true h
  have hmap : (L.flatMap CNOTGate.qubits).map Fin.val =
      L.flatMap fun g => [g.control.val, g.target.val] := by
    rw [List.map_flatMap]
    congr 1
  exact List.Nodup.of_map Fin.val (hmap.symm ▸ hnodup)

private def checkValidLayered {n : ℕ} (Ls : List (List (CNOTGate n))) : Bool :=
  Ls.all checkParallelLayer

private theorem isValidLayered_of_check {n : ℕ} {Ls : List (List (CNOTGate n))}
    (h : checkValidLayered Ls = true) : IsValidLayered Ls := by
  induction Ls with
  | nil => exact isValidLayered_nil
  | cons L Ls ih =>
    simp only [checkValidLayered, List.all_cons, Bool.and_eq_true] at h
    exact isValidLayered_cons.mpr ⟨isParallelLayer_of_check h.1, ih h.2⟩

end BitVecSimulator

/-! ### AES MixColumn and Appendix A (`main.tex:613-634, 706-742`) -/

section AESMixColumn

/-- The `8 × 8` identity block `(01)_{𝔽_{2^8}}` (Equation (25), `main.tex:719-728`). -/
def aesByte01 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  fun i j => if i = j then 1 else 0

/-- `aesByte01` is the `8 × 8` identity matrix over `ZMod 2`. -/
theorem aesByte01_eq_one : aesByte01 = (1 : Matrix (Fin 8) (Fin 8) (ZMod 2)) := by
  ext i j
  simp [aesByte01, Matrix.one_apply]

/-- The `8 × 8` multiplication-by-`x` block `(02)_{𝔽_{2^8}}` modulo `x^8 + x^4 + x^3 + x + 1`
(Equation (26), `main.tex:729-738`). -/
def aesByte02 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  fun i j =>
    if i.val = j.val + 1 ∨ (j.val = 7 ∧ (i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 4)) then
      1
    else 0

/-- The `8 × 8` multiplication-by-`(x + 1)` block `(03)_{𝔽_{2^8}} = (02) + (01)`. -/
def aesByte03 : Matrix (Fin 8) (Fin 8) (ZMod 2) := aesByte02 + aesByte01

/-- The `4 × 4` block-circulant layout of the AES MixColumn matrix over `8 × 8` blocks:
first block row `((02), (03), (01), (01))`. -/
def aesMixBlock (br bc : Fin 4) : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  match bc - br with
  | ⟨0, _⟩ => aesByte02
  | ⟨1, _⟩ => aesByte03
  | ⟨2, _⟩ => aesByte01
  | ⟨3, _⟩ => aesByte01

/-- The `32 × 32` binary matrix of the AES MixColumns linear layer (`main.tex:517, 613-634`). -/
def aesMixColumnMatrix : Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  fun i j =>
    let pi := (finProdFinEquiv (m := 4) (n := 8)).symm i
    let pj := (finProdFinEquiv (m := 4) (n := 8)).symm j
    aesMixBlock pi.1 pj.1 pi.2 pj.2

/-- The `4 × 4` block layout of the unit upper-triangular matrix `U_AES` from Equation (24)
(`main.tex:709-716`). -/
def aesUpperTriBlock (br bc : Fin 4) : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  match br.val, bc.val with
  | 0, 0 => aesByte01
  | 0, 1 => aesByte02
  | 0, 3 => aesByte01
  | 1, 1 => aesByte01
  | 1, 2 => aesByte02
  | 2, 2 => aesByte01
  | 2, 3 => aesByte02
  | 3, 3 => aesByte01
  | _, _ => 0

/-- The `32 × 32` unit upper-triangular matrix `U_AES` from Appendix A, Equation (24)
(`main.tex:709-716`). -/
def aesUpperTriMatrix : Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  fun i j =>
    let pi := (finProdFinEquiv (m := 4) (n := 8)).symm i
    let pj := (finProdFinEquiv (m := 4) (n := 8)).symm j
    aesUpperTriBlock pi.1 pj.1 pi.2 pj.2

/-- `U_AES` is unit upper-triangular over `ZMod 2` (`main.tex:741`). -/
theorem aesUpperTriMatrix_unitUpperTriangular :
    aesUpperTriMatrix.BlockUnitriangular id := by
  refine Matrix.blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hnot => ?_
  have hle : j.val ≤ i.val := Nat.not_lt.mp hnot
  have hdiv : j.val / 8 ≤ i.val / 8 := Nat.div_le_div_right hle
  simp only [aesUpperTriMatrix, finProdFinEquiv_symm_apply]
  have hidiv : (i.divNat (m := 4) (n := 8)).val = i.val / 8 := rfl
  have hjdiv : (j.divNat (m := 4) (n := 8)).val = j.val / 8 := rfl
  have himod : (i.modNat (m := 4) (n := 8)).val = i.val % 8 := rfl
  have hjmod : (j.modNat (m := 4) (n := 8)).val = j.val % 8 := rfl
  rcases eq_or_lt_of_le hdiv with heq | hlt_blk
  · have hblk_eq : i.divNat (m := 4) (n := 8) = j.divNat (m := 4) (n := 8) := Fin.ext (by omega)
    have hblk : aesUpperTriBlock (i.divNat (m := 4) (n := 8)) (j.divNat (m := 4) (n := 8)) =
        aesByte01 := by
      rw [hblk_eq]
      generalize j.divNat (m := 4) (n := 8) = b
      fin_cases b <;> rfl
    rw [hblk]
    simp only [aesByte01, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hmodne : i.modNat (m := 4) (n := 8) ≠ j.modNat (m := 4) (n := 8) := fun h => by
        have hv := congrArg Fin.val h
        exact hij (Fin.ext (by omega))
      simp [hij, hmodne]
  · have hne : i ≠ j := fun h => by subst h; omega
    have hblk : aesUpperTriBlock (i.divNat (m := 4) (n := 8)) (j.divNat (m := 4) (n := 8)) = 0 := by
      have hlt' : (j.divNat (m := 4) (n := 8)).val < (i.divNat (m := 4) (n := 8)).val := by omega
      generalize i.divNat (m := 4) (n := 8) = a at hlt'
      generalize j.divNat (m := 4) (n := 8) = b at hlt'
      fin_cases a <;> fin_cases b <;> first | (dsimp at hlt'; omega) | rfl
    simp [hblk, hne]

private theorem aesByte01_card :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => aesByte01 p.1 p.2 ≠ 0).card = 8 := by
  decide

private theorem aesByte02_card :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => aesByte02 p.1 p.2 ≠ 0).card = 11 := by
  decide

private theorem aesByte01_upper_card :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ aesByte01 p.1 p.2 ≠ 0).card = 0 := by
  decide

/-- `U_AES` has exactly `41` strictly upper-triangular nonzero entries (`11 + 11 + 11 + 8`),
so Algorithm 3 synthesizes it in `41` CNOT gates (`main.tex:627, 741`). -/
theorem offDiagWeight_aesUpperTriMatrix :
    offDiagWeight aesUpperTriMatrix = 41 := by
  rw [offDiagWeight_eq_card]
  let e : (Fin 4 × Fin 8) × (Fin 4 × Fin 8) ≃ Fin 32 × Fin 32 :=
    Equiv.prodCongr (finProdFinEquiv (m := 4) (n := 8)) (finProdFinEquiv (m := 4) (n := 8))
  rw [← Finset.card_map e.symm.toEmbedding]
  have hset :
      (Finset.univ.filter fun p : Fin 32 × Fin 32 => p.1 < p.2 ∧ aesUpperTriMatrix p.1 p.2 ≠ 0).map
          e.symm.toEmbedding =
      Finset.univ.filter fun q : (Fin 4 × Fin 8) × (Fin 4 × Fin 8) =>
        (q.1.1 < q.2.1 ∨ (q.1.1 = q.2.1 ∧ q.1.2 < q.2.2)) ∧
          aesUpperTriBlock q.1.1 q.2.1 q.1.2 q.2.2 ≠ 0 := by
    ext ⟨⟨br, dr⟩, ⟨bc, dc⟩⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      e, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hlt, hnz⟩, heq⟩
      have h1 : (finProdFinEquiv (m := 4) (n := 8)).symm i = (br, dr) := congrArg Prod.fst heq
      have h2 : (finProdFinEquiv (m := 4) (n := 8)).symm j = (bc, dc) := congrArg Prod.snd heq
      have hi : i = finProdFinEquiv (m := 4) (n := 8) (br, dr) := by
        rw [← h1, Equiv.apply_symm_apply]
      have hj : j = finProdFinEquiv (m := 4) (n := 8) (bc, dc) := by
        rw [← h2, Equiv.apply_symm_apply]
      refine ⟨?_, ?_⟩
      · subst hi; subst hj
        simp only [Fin.lt_def, finProdFinEquiv_apply_val] at hlt ⊢
        have := dr.isLt; have := dc.isLt
        by_cases hbr : br.val < bc.val
        · exact Or.inl hbr
        · right
          have heqb : br.val = bc.val := by omega
          exact ⟨Fin.ext heqb, by omega⟩
      · simpa [aesUpperTriMatrix, h1, h2] using hnz
    · rintro ⟨hlt, hnz⟩
      refine ⟨(finProdFinEquiv (m := 4) (n := 8) (br, dr),
        finProdFinEquiv (m := 4) (n := 8) (bc, dc)), ⟨?_, ?_⟩, by simp⟩
      · simp only [Fin.lt_def, finProdFinEquiv_apply_val]
        have := dr.isLt; have := dc.isLt
        rcases hlt with h1 | ⟨h1, h2⟩
        · have : br.val < bc.val := h1; omega
        · have : br.val = bc.val := congrArg Fin.val h1
          have : dr.val < dc.val := h2; omega
      · simpa [aesUpperTriMatrix] using hnz
  rw [hset]
  let f : Fin 4 × Fin 4 → Finset (Fin 8 × Fin 8) := fun bb =>
    Finset.univ.filter fun dd : Fin 8 × Fin 8 =>
      (bb.1 < bb.2 ∨ (bb.1 = bb.2 ∧ dd.1 < dd.2)) ∧
        aesUpperTriBlock bb.1 bb.2 dd.1 dd.2 ≠ 0
  have hbij :
      (Finset.univ.filter fun q : (Fin 4 × Fin 8) × (Fin 4 × Fin 8) =>
        (q.1.1 < q.2.1 ∨ (q.1.1 = q.2.1 ∧ q.1.2 < q.2.2)) ∧
          aesUpperTriBlock q.1.1 q.2.1 q.1.2 q.2.2 ≠ 0).card =
      ∑ bb : Fin 4 × Fin 4, (f bb).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun q _ => ⟨(q.1.1, q.2.1), (q.1.2, q.2.2)⟩) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [f, hq]
    · intro q₁ _ q₂ _ h
      rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
      rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      injection h with h1 h2
      simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      rfl
    · intro s hs
      rcases s with ⟨⟨br, bc⟩, ⟨dr, dc⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, f, Finset.mem_filter] at hs
      exact ⟨((br, dr), (bc, dc)), by simp [hs], rfl⟩
  rw [hbij, Fintype.sum_prod_type]
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [Fin.sum_univ_four, f, aesUpperTriBlock, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
    lt_self_iff_false, false_or, true_and, Fin.isValue, Fin.reduceLT, true_or, Fin.reduceEq,
    false_and, or_self, ne_eq, Matrix.zero_apply, not_true_eq_false, and_false,
    Finset.filter_false, Finset.card_empty, aesByte01_upper_card, aesByte01_card, aesByte02_card]
  rfl

/-- `BitVec 32` rows of `aesMixColumnMatrix`. -/
def aesMixColumnBitRows : List (BitVec 32) :=
  [ 0x01018180#32, 0x02028381#32, 0x04040602#32, 0x08088c84#32,
    0x10109888#32, 0x20203010#32, 0x40406020#32, 0x8080c040#32,
    0x01818001#32, 0x02838102#32, 0x04060204#32, 0x088c8408#32,
    0x10988810#32, 0x20301020#32, 0x40602040#32, 0x80c04080#32,
    0x81800101#32, 0x83810202#32, 0x06020404#32, 0x8c840808#32,
    0x98881010#32, 0x30102020#32, 0x60204040#32, 0xc0408080#32,
    0x80010181#32, 0x81020283#32, 0x02040406#32, 0x8408088c#32,
    0x88101098#32, 0x10202030#32, 0x20404060#32, 0x408080c0#32 ]

/-- `BitVec 32` rows of `aesUpperTriMatrix` (`U_AES`, Equation (24)). -/
def aesUpperTriBitRows : List (BitVec 32) :=
  [ 0x01008001#32, 0x02008102#32, 0x04000204#32, 0x08008408#32,
    0x10008810#32, 0x20001020#32, 0x40002040#32, 0x80004080#32,
    0x00800100#32, 0x00810200#32, 0x00020400#32, 0x00840800#32,
    0x00881000#32, 0x00102000#32, 0x00204000#32, 0x00408000#32,
    0x80010000#32, 0x81020000#32, 0x02040000#32, 0x84080000#32,
    0x88100000#32, 0x10200000#32, 0x20400000#32, 0x40800000#32,
    0x01000000#32, 0x02000000#32, 0x04000000#32, 0x08000000#32,
    0x10000000#32, 0x20000000#32, 0x40000000#32, 0x80000000#32 ]

private def byte00Rows : Fin 8 → BitVec 8 := fun _ => 0#8
private def byte01Rows : Fin 8 → BitVec 8 := ![0x01#8, 0x02#8, 0x04#8, 0x08#8, 0x10#8, 0x20#8,
  0x40#8, 0x80#8]
private def byte02Rows : Fin 8 → BitVec 8 := ![0x80#8, 0x81#8, 0x02#8, 0x84#8, 0x88#8, 0x10#8,
  0x20#8, 0x40#8]
private def byte03Rows : Fin 8 → BitVec 8 := ![0x81#8, 0x83#8, 0x06#8, 0x8c#8, 0x98#8, 0x30#8,
  0x60#8, 0xc0#8]

private theorem byte01Rows_spec :
    ∀ dr dc : Fin 8, (if (byte01Rows dr).getLsbD dc.val then (1 : ZMod 2) else 0) =
      aesByte01 dr dc := by
  intro dr dc
  fin_cases dr <;> fin_cases dc <;> decide

private theorem byte02Rows_spec :
    ∀ dr dc : Fin 8, (if (byte02Rows dr).getLsbD dc.val then (1 : ZMod 2) else 0) =
      aesByte02 dr dc := by
  intro dr dc
  fin_cases dr <;> fin_cases dc <;> decide

private theorem byte03Rows_spec :
    ∀ dr dc : Fin 8, (if (byte03Rows dr).getLsbD dc.val then (1 : ZMod 2) else 0) =
      aesByte03 dr dc := by
  intro dr dc
  fin_cases dr <;> fin_cases dc <;> decide

private theorem bitRows32_eq_blockMatrix (rows : List (BitVec 32))
    (blk : Fin 4 → Fin 4 → Matrix (Fin 8) (Fin 8) (ZMod 2))
    (blkRows : Fin 4 → Fin 4 → Fin 8 → BitVec 8)
    (hchunk : ∀ br bc : Fin 4, ∀ dr : Fin 8,
      BitVec.truncate 8 ((rows.getD (8 * br.val + dr.val) 0) >>> (8 * bc.val)) =
        blkRows br bc dr)
    (hblk : ∀ br bc : Fin 4, ∀ dr dc : Fin 8,
      (if (blkRows br bc dr).getLsbD dc.val then (1 : ZMod 2) else 0) = blk br bc dr dc) :
    bitRowsToMatrix rows = fun i j =>
      let pi := (finProdFinEquiv (m := 4) (n := 8)).symm i
      let pj := (finProdFinEquiv (m := 4) (n := 8)).symm j
      blk pi.1 pj.1 pi.2 pj.2 := by
  ext i j
  simp only [bitRowsToMatrix]
  set br : Fin 4 := ((finProdFinEquiv (m := 4) (n := 8)).symm i).1
  set dr : Fin 8 := ((finProdFinEquiv (m := 4) (n := 8)).symm i).2
  set bc : Fin 4 := ((finProdFinEquiv (m := 4) (n := 8)).symm j).1
  set dc : Fin 8 := ((finProdFinEquiv (m := 4) (n := 8)).symm j).2
  have hi : i.val = 8 * br.val + dr.val := by
    have h1 : br.val = i.val / 8 := rfl
    have h2 : dr.val = i.val % 8 := rfl
    omega
  have hj : j.val = 8 * bc.val + dc.val := by
    have h1 : bc.val = j.val / 8 := rfl
    have h2 : dc.val = j.val % 8 := rfl
    omega
  rw [hi, hj, ← hblk br bc dr dc, ← hchunk br bc dr]
  have hbit :
      (BitVec.truncate 8 ((rows.getD (8 * br.val + dr.val) 0) >>> (8 * bc.val))).getLsbD dc.val =
      (rows.getD (8 * br.val + dr.val) 0).getLsbD (8 * bc.val + dc.val) := by
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    simp [dc.isLt]
  rw [hbit]

private def aesMixBlockRows (br bc : Fin 4) : Fin 8 → BitVec 8 :=
  match bc - br with
  | ⟨0, _⟩ => byte02Rows
  | ⟨1, _⟩ => byte03Rows
  | ⟨2, _⟩ => byte01Rows
  | ⟨3, _⟩ => byte01Rows

private def aesUpperTriBlockRows (br bc : Fin 4) : Fin 8 → BitVec 8 :=
  match br.val, bc.val with
  | 0, 0 => byte01Rows
  | 0, 1 => byte02Rows
  | 0, 3 => byte01Rows
  | 1, 1 => byte01Rows
  | 1, 2 => byte02Rows
  | 2, 2 => byte01Rows
  | 2, 3 => byte02Rows
  | 3, 3 => byte01Rows
  | _, _ => byte00Rows

/-- `aesMixColumnBitRows` encodes `aesMixColumnMatrix` identically. -/
theorem bitRowsToMatrix_aesMixColumn :
    bitRowsToMatrix aesMixColumnBitRows = aesMixColumnMatrix := by
  refine bitRows32_eq_blockMatrix aesMixColumnBitRows aesMixBlock aesMixBlockRows
    (by decide) ?_
  intro br bc dr dc
  unfold aesMixBlock aesMixBlockRows
  rcases bc - br with ⟨k, hk⟩
  interval_cases k
  · exact byte02Rows_spec dr dc
  · exact byte03Rows_spec dr dc
  · exact byte01Rows_spec dr dc
  · exact byte01Rows_spec dr dc

/-- `aesUpperTriBitRows` encodes `aesUpperTriMatrix` (`U_AES`) identically. -/
theorem bitRowsToMatrix_aesUpperTri :
    bitRowsToMatrix aesUpperTriBitRows = aesUpperTriMatrix := by
  refine bitRows32_eq_blockMatrix aesUpperTriBitRows aesUpperTriBlock aesUpperTriBlockRows
    (by decide) ?_
  intro br bc dr dc
  unfold aesUpperTriBlock aesUpperTriBlockRows
  rcases br with ⟨a, ha⟩
  rcases bc with ⟨b, hb⟩
  dsimp only
  interval_cases a <;> interval_cases b <;>
    first
    | exact byte01Rows_spec dr dc
    | exact byte02Rows_spec dr dc
    | simp [byte00Rows]

/-- The 32 row CNOT operations (2 parallel layers of 16 gates) produced by Algorithm 1 at depth 2
on AES MixColumn. -/
def aesRowOps : List (CNOTGate 32) :=
  pairsToGates
    [ (0, 16), (1, 17), (2, 18), (3, 19), (4, 20), (5, 21), (6, 22), (7, 23),
      (8, 24), (9, 25), (10, 26), (11, 27), (12, 28), (13, 29), (14, 30), (15, 31),
      (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15),
      (16, 24), (17, 25), (18, 26), (19, 27), (20, 28), (21, 29), (22, 30), (23, 31) ]

private def aesColLayer1 : List (CNOTGate 32) :=
  pairsToGates
    [ (16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (23, 7),
      (24, 8), (25, 9), (26, 10), (27, 11), (28, 12), (29, 13), (30, 14), (31, 15) ]

private def aesColLayer2 : List (CNOTGate 32) :=
  pairsToGates
    [ (8, 0), (9, 1), (10, 2), (11, 3), (12, 4), (13, 5), (14, 6), (15, 7),
      (24, 16), (25, 17), (26, 18), (27, 19), (28, 20), (29, 21), (30, 22), (31, 23) ]

/-- The 32 column CNOT operations (2 parallel layers of 16 gates) produced by Algorithm 1 at depth 2
on AES MixColumn. -/
def aesColOps : List (CNOTGate 32) := aesColLayer1 ++ aesColLayer2

private def aesAfterRowsBitRows : List (BitVec 32) :=
  [ 0x01018180#32, 0x02028381#32, 0x04040602#32, 0x08088c84#32,
    0x10109888#32, 0x20203010#32, 0x40406020#32, 0x8080c040#32,
    0x00800181#32, 0x00810283#32, 0x00020406#32, 0x0084088c#32,
    0x00881098#32, 0x00102030#32, 0x00204060#32, 0x004080c0#32,
    0x80818081#32, 0x81838183#32, 0x02060206#32, 0x848c848c#32,
    0x88988898#32, 0x10301030#32, 0x20602060#32, 0x40c040c0#32,
    0x01010101#32, 0x02020202#32, 0x04040404#32, 0x08080808#32,
    0x10101010#32, 0x20202020#32, 0x40404040#32, 0x80808080#32 ]

private def aesAfterCol1BitRows : List (BitVec 32) :=
  [ 0x01018081#32, 0x02028183#32, 0x04040206#32, 0x0808848c#32,
    0x10108898#32, 0x20201030#32, 0x40402060#32, 0x808040c0#32,
    0x00800101#32, 0x00810202#32, 0x00020404#32, 0x00840808#32,
    0x00881010#32, 0x00102020#32, 0x00204040#32, 0x00408080#32,
    0x80810000#32, 0x81830000#32, 0x02060000#32, 0x848c0000#32,
    0x88980000#32, 0x10300000#32, 0x20600000#32, 0x40c00000#32,
    0x01010000#32, 0x02020000#32, 0x04040000#32, 0x08080000#32,
    0x10100000#32, 0x20200000#32, 0x40400000#32, 0x80800000#32 ]

/-- **AES MixColumn reduction to `U_AES` (Appendix A, `main.tex:708-716`)**: The 64 CNOT row and
column operations (`aesRowOps`, `aesColOps`) transform `aesMixColumnMatrix` identically into the
unit upper-triangular matrix `aesUpperTriMatrix`. -/
theorem aesMixColumn_to_upperTri :
    aesRowOps.length = 32 ∧ aesColOps.length = 32 ∧
    CNOTGate.circuitMatrix aesRowOps * aesMixColumnMatrix * colApplyMatrix aesColOps =
      aesUpperTriMatrix := by
  refine ⟨by decide, by decide, ?_⟩
  rw [← bitRowsToMatrix_aesMixColumn, ← bitRowsToMatrix_aesUpperTri,
    ← bitRowsApplyList_sound (by decide : aesMixColumnBitRows.length = 32) aesRowOps,
    ← bitRowsColSim_sound (by rw [bitRowsApplyList_length]; decide) aesColOps]
  have h1 : bitRowsApplyList aesMixColumnBitRows aesRowOps = aesAfterRowsBitRows := rfl
  have h2 : bitRowsApplyColList aesAfterRowsBitRows aesColLayer1 = aesAfterCol1BitRows := rfl
  have h3 : bitRowsApplyColList aesAfterCol1BitRows aesColLayer2 = aesUpperTriBitRows := rfl
  rw [h1, aesColOps, bitRowsApplyColList_append, h2, h3]

private theorem cnotList_eq_of_map_val {n : ℕ} {C₁ C₂ : List (CNOTGate n)}
    (h : C₁.map (fun g => (g.control.val, g.target.val)) =
      C₂.map (fun g => (g.control.val, g.target.val))) : C₁ = C₂ :=
  List.map_injective_iff.mpr (fun _ _ hab => by
    simp only [Prod.mk.injEq] at hab
    exact CNOTGate.ext (Fin.ext hab.1) (Fin.ext hab.2)) h

/-- Algorithm 1 (`processCirculantRun` at `n = 5, d = 2, r = 0, s = 3`) with all-`true` row bits
and all-`false` column bits produces the exact reduction `(aesUpperTriMatrix, aesRowOps, aesColOps)`
on `aesMixColumnMatrix`. -/
theorem aesMixColumn_processCirculantRun :
    let hdim : 2 ^ 0 * (2 ^ 2 * 2 ^ 3) = 2 ^ 5 := by decide
    let cand := processCirculantRun (n := 5) 2 0 3 hdim
      (fun _ => (fun _ => true, fun _ => false)) aesMixColumnMatrix
    cand.rowOps = aesRowOps ∧ cand.colOps = aesColOps ∧ cand.matrix = aesUpperTriMatrix := by
  dsimp only
  obtain ⟨hrow_eq, hcol_eq⟩ :=
    processCirculantRun_ops_depth2 (by decide : 2 ^ 0 * (2 ^ 2 * 2 ^ 3) = 2 ^ 5)
      (by decide : 2 ^ 0 * (2 * 2 ^ (1 + 3)) = 2 ^ 5)
      (by decide : 2 ^ 1 * (2 * 2 ^ 3) = 2 ^ 5) true false aesMixColumnMatrix
  have hrow : (processCirculantRun (n := 5) 2 0 3 (by decide)
      (fun _ => (fun _ => true, fun _ => false)) aesMixColumnMatrix).rowOps = aesRowOps := by
    rw [hrow_eq]
    exact cnotList_eq_of_map_val rfl
  have hcol : (processCirculantRun (n := 5) 2 0 3 (by decide)
      (fun _ => (fun _ => true, fun _ => false)) aesMixColumnMatrix).colOps = aesColOps := by
    rw [hcol_eq]
    exact cnotList_eq_of_map_val rfl
  have hspec := (processCirculantRun_spec (n := 5) 2 0 3 (by decide)
    (fun _ => (fun _ => true, fun _ => false)) aesMixColumnMatrix).1
  rw [hrow, hcol] at hspec
  refine ⟨hrow, hcol, ?_⟩
  rw [← hspec]
  exact aesMixColumn_to_upperTri.2.2

/-- The 7-layer, 41-CNOT quantum circuit synthesized by Algorithm 3 for
the unit upper-triangular matrix `U_AES`. -/
def aesUpperTriLayers : List (List (CNOTGate 32)) :=
  [ [(15, 4), (12, 5), (13, 6)],
    [(15, 3), (11, 4), (23, 12), (20, 13)],
    [(15, 1), (9, 2), (10, 3), (23, 11), (19, 12), (31, 20)],
    [(15, 0), (8, 1), (14, 7), (23, 9), (17, 10), (31, 19)],
    [(23, 8), (16, 9), (18, 11), (21, 14), (22, 15), (31, 17)],
    [(31, 16), (24, 17), (25, 18), (26, 19), (27, 20), (28, 21), (29, 22), (30, 23)],
    [(24, 0), (25, 1), (26, 2), (27, 3), (28, 4), (29, 5), (30, 6), (31, 7)]
  ].map pairsToGates

/-- `aesUpperTriLayers` is a valid 7-layer, 41-CNOT quantum circuit implementing `U_AES`. -/
theorem aesUpperTri_depth_7_gates_41 :
    IsValidLayered aesUpperTriLayers ∧
    aesUpperTriLayers.length = 7 ∧
    layeredGateCount aesUpperTriLayers = 41 ∧
    CNOTGate.circuitMatrix aesUpperTriLayers.flatten = aesUpperTriMatrix := by
  refine ⟨isValidLayered_of_check (by decide), by decide, by decide, ?_⟩
  rw [← bitRowsSim_sound 32 aesUpperTriLayers.flatten, ← bitRowsToMatrix_aesUpperTri]
  exact congrArg bitRowsToMatrix rfl

/-- The compacted depth-10, 105-CNOT quantum circuit for AES MixColumns (`Table 3`, row
`Ours(Alg. 3)`, `main.tex:627`), obtained from `assembleCirculantCircuit aesRowOps aesColOps
aesUpperTriLayers.flatten 1` via exchange-equivalence compaction. -/
def aesMixColumnDepth10Layers : List (List (CNOTGate 32)) :=
  [ [(0, 16), (1, 17), (2, 18), (3, 19), (4, 20), (5, 21), (6, 22), (7, 23),
     (8, 24), (9, 25), (10, 26), (11, 27), (12, 28), (13, 29), (14, 30), (15, 31)],
    [(0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15),
     (16, 24), (17, 25), (18, 26), (19, 27), (20, 28), (21, 29), (22, 30), (23, 31)],
    [(15, 4), (12, 5), (13, 6), (9, 2), (10, 3), (8, 1), (14, 7), (24, 0)],
    [(15, 3), (11, 4), (23, 12), (20, 13), (17, 10), (16, 9), (21, 14), (25, 1),
     (26, 2), (29, 5), (30, 6), (31, 7)],
    [(15, 1), (23, 11), (19, 12), (31, 20), (24, 17), (28, 21), (27, 3), (2, 10),
     (5, 13), (6, 14)],
    [(15, 0), (23, 9), (31, 19), (18, 11), (27, 20), (28, 4)],
    [(23, 8), (22, 15), (31, 17), (25, 18), (26, 19), (1, 9), (3, 11), (4, 12), (20, 28)],
    [(31, 16), (29, 22), (30, 23), (0, 8), (7, 15), (17, 25), (18, 26), (19, 27),
     (4, 20), (12, 28)],
    [(16, 24), (21, 29), (22, 30), (23, 31), (1, 17), (2, 18), (3, 19), (9, 25),
     (10, 26), (11, 27)],
    [(0, 16), (5, 21), (6, 22), (7, 23), (8, 24), (13, 29), (14, 30), (15, 31)]
  ].map pairsToGates

/-- **Table 3 (`Ours(Alg. 3)`, `main.tex:627`)**: `aesMixColumnDepth10Layers` is a valid 10-layer,
105-CNOT quantum circuit implementing `aesMixColumnMatrix` identically (no output permutation). -/
theorem aesMixColumn_depth_10_gates_105 :
    IsValidLayered aesMixColumnDepth10Layers ∧
    aesMixColumnDepth10Layers.length = 10 ∧
    layeredGateCount aesMixColumnDepth10Layers = 105 ∧
    CNOTGate.circuitMatrix aesMixColumnDepth10Layers.flatten = aesMixColumnMatrix := by
  refine ⟨isValidLayered_of_check (by decide), by decide, by decide, ?_⟩
  rw [← bitRowsSim_sound 32 aesMixColumnDepth10Layers.flatten, ← bitRowsToMatrix_aesMixColumn]
  exact congrArg bitRowsToMatrix rfl

/-- The AES MixColumn matrix as an explicit element of `GL (Fin 32) (ZMod 2)`. -/
def aesMixColumnGL : GL (Fin 32) (ZMod 2) where
  val := aesMixColumnMatrix
  inv := CNOTGate.circuitMatrix aesMixColumnDepth10Layers.flatten.reverse
  val_inv := by
    rw [← aesMixColumn_depth_10_gates_105.2.2.2]
    exact CNOTGate.circuitMatrix_mul_reverse _
  inv_val := by
    rw [← aesMixColumn_depth_10_gates_105.2.2.2]
    exact CNOTGate.circuitMatrix_reverse_mul _

/-- Complexity upper bounds certified for AES MixColumn (`Table 3`, `main.tex:627, 653`):
quantum depth `≤ 10`, exact `sXorCount ≤ 105`, and `gXorCount ≤ 105`. -/
theorem aesMixColumn_complexity_bounds :
    asapQuantumDepth aesMixColumnDepth10Layers.flatten ≤ 10 ∧
    sXorCount aesMixColumnGL ≤ 105 ∧
    gXorCount aesMixColumnMatrix ≤ 105 := by
  obtain ⟨hval, hlen, hcnt, hmat⟩ := aesMixColumn_depth_10_gates_105
  have hdepth : asapQuantumDepth aesMixColumnDepth10Layers.flatten ≤ 10 := by
    simpa [hlen] using asapQuantumDepth_flatten_le hval
  have hsxor : sXorCount aesMixColumnGL ≤ 105 := by
    have hle := sXorCount_le_of_isSXorImpl (A := aesMixColumnGL) (isSXorImpl_iff.mpr hmat)
    have hfl : aesMixColumnDepth10Layers.flatten.length = 105 := by
      simpa [layeredGateCount_eq_flatten_length] using hcnt
    simpa [hfl] using hle
  have hgx : gXorCount aesMixColumnMatrix ≤ 105 :=
    (gXorCount_le_sXorCount aesMixColumnGL).trans hsxor
  exact ⟨hdepth, hsxor, hgx⟩

end AESMixColumn

/-! ### Whirlwind $M_0$: Appendices B & C (Tables 4 & 5, `main.tex:530, 665, 769-901`) -/

section WhirlwindM0

/-- `BitVec 32` rows of the Whirlwind $M_0$ linear-layer matrix (`main.tex:530, 665, 769-901`). -/
def whirlwindM0BitRows : List (BitVec 32) :=
  [ 0x9278ca45#32, 0xb6895fce#32, 0x6c12be9d#32, 0xc9346d2a#32,
    0x2987ac54#32, 0x6b98f5ec#32, 0xc621ebd9#32, 0x9c43d6a2#32,
    0x789245ca#32, 0x89b6ce5f#32, 0x126c9dbe#32, 0x34c92a6d#32,
    0x872954ac#32, 0x986becf5#32, 0x21c6d9eb#32, 0x439ca2d6#32,
    0xca459278#32, 0x5fceb689#32, 0xbe9d6c12#32, 0x6d2ac934#32,
    0xac542987#32, 0xf5ec6b98#32, 0xebd9c621#32, 0xd6a29c43#32,
    0x45ca7892#32, 0xce5f89b6#32, 0x9dbe126c#32, 0x2a6d34c9#32,
    0x54ac8729#32, 0xecf5986b#32, 0xd9eb21c6#32, 0xa2d6439c#32 ]

/-- The `32 × 32` binary matrix of Whirlwind $M_0$ (`main.tex:769-901`). -/
def whirlwindM0Matrix : Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  bitRowsToMatrix whirlwindM0BitRows

/-- Whirlwind $M_0$ is `2 × 2` block-circulant (symmetric across opposite quadrants) at dyadic
block sizes `16`, `8`, and `4`, enabling 3 levels of Theorem 3 / Algorithm 1 decomposition. -/
theorem whirlwindM0_blockSymmetric :
    (∀ i j : Fin 32,
      whirlwindM0Matrix i j =
        whirlwindM0Matrix ⟨(i.val + 16) % 32, Nat.mod_lt _ (by omega)⟩
          ⟨(j.val + 16) % 32, Nat.mod_lt _ (by omega)⟩) ∧
    (∀ i j : Fin 32,
      whirlwindM0Matrix i j =
        whirlwindM0Matrix ⟨i.val ^^^ 8, by revert i; decide⟩
          ⟨j.val ^^^ 8, by revert j; decide⟩) ∧
    (∀ i j : Fin 32,
      whirlwindM0Matrix i j =
        whirlwindM0Matrix ⟨i.val ^^^ 4, by revert i; decide⟩
          ⟨j.val ^^^ 4, by revert j; decide⟩) := by
  have h16 : ∀ i : Fin 32,
      let r1 := whirlwindM0BitRows.getD i.val 0
      let r2 := whirlwindM0BitRows.getD ((i.val + 16) % 32) 0
      r1 = (r2 >>> 16) ||| (r2 <<< 16) := by decide
  have h8 : ∀ i : Fin 32,
      let r1 := whirlwindM0BitRows.getD i.val 0
      let r2 := whirlwindM0BitRows.getD (i.val ^^^ 8) 0
      r1 = ((r2 &&& 0x00ff00ff#32) <<< 8) ||| ((r2 &&& 0xff00ff00#32) >>> 8) := by decide
  have h4 : ∀ i : Fin 32,
      let r1 := whirlwindM0BitRows.getD i.val 0
      let r2 := whirlwindM0BitRows.getD (i.val ^^^ 4) 0
      r1 = ((r2 &&& 0x0f0f0f0f#32) <<< 4) ||| ((r2 &&& 0xf0f0f0f0#32) >>> 4) := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [whirlwindM0Matrix, bitRowsToMatrix]
    have hrow := h16 i
    dsimp only at hrow
    rw [hrow]
    have hbit : ∀ (x : BitVec 32) (k : Fin 32),
        ((x >>> 16) ||| (x <<< 16)).getLsbD k.val = x.getLsbD ((k.val + 16) % 32) := by
      intro x k
      fin_cases k <;> simp
    rw [hbit]
  · intro i j
    simp only [whirlwindM0Matrix, bitRowsToMatrix]
    have hrow := h8 i
    dsimp only at hrow
    rw [hrow]
    have hbit : ∀ (x : BitVec 32) (k : Fin 32),
        (((x &&& 0x00ff00ff#32) <<< 8) ||| ((x &&& 0xff00ff00#32) >>> 8)).getLsbD k.val =
        x.getLsbD (k.val ^^^ 8) := by
      intro x k
      fin_cases k <;> simp
    rw [hbit]
  · intro i j
    simp only [whirlwindM0Matrix, bitRowsToMatrix]
    have hrow := h4 i
    dsimp only at hrow
    rw [hrow]
    have hbit : ∀ (x : BitVec 32) (k : Fin 32),
        (((x &&& 0x0f0f0f0f#32) <<< 4) ||| ((x &&& 0xf0f0f0f0#32) >>> 4)).getLsbD k.val =
        x.getLsbD (k.val ^^^ 4) := by
      intro x k
      fin_cases k <;> simp
    rw [hbit]

private def whirlwindD17Part1 : List (List (CNOTGate 32)) :=
  [ [(0, 16), (1, 17), (2, 18), (3, 19), (4, 20), (5, 21), (6, 22), (7, 23),
     (8, 24), (9, 25), (10, 26), (11, 27), (12, 28), (13, 29), (14, 30), (15, 31)],
    [(10, 4), (6, 8), (14, 0), (2, 12), (22, 24), (30, 16), (18, 28), (26, 20),
     (3, 13), (7, 9), (11, 5), (15, 1), (31, 17), (19, 29), (23, 25), (27, 21)],
    [(25, 22), (29, 18), (21, 26), (17, 30), (1, 14), (13, 2), (5, 10), (9, 6),
     (8, 11), (12, 15), (4, 7), (0, 3), (24, 27), (16, 19), (28, 31), (20, 23)],
    [(28, 25), (24, 29), (16, 21), (20, 17), (3, 11), (7, 15), (30, 1), (22, 9),
     (26, 5), (18, 13), (23, 10), (31, 2), (27, 6), (19, 14)]
  ].map pairsToGates

private def whirlwindD17Part2 : List (List (CNOTGate 32)) :=
  [ [(23, 16), (19, 20), (31, 24), (27, 28), (4, 12), (0, 8), (17, 18), (21, 22),
     (15, 6), (11, 2), (1, 3), (25, 26), (13, 7), (29, 30), (9, 10)],
    [(11, 4), (22, 12), (18, 8), (15, 0), (20, 27), (1, 2), (16, 31), (24, 23),
     (28, 19), (9, 3), (5, 6), (13, 14), (30, 10), (26, 7)],
    [(26, 8), (15, 14), (29, 4), (25, 0), (17, 20), (21, 16), (11, 10), (30, 12),
     (31, 3), (5, 7)],
    [(21, 12), (17, 8), (4, 3), (20, 7)],
    [(8, 15), (12, 11)]
  ].map pairsToGates

private def whirlwindD17Part3 : List (List (CNOTGate 32)) :=
  [ [(29, 12), (25, 8), (30, 3), (0, 7)],
    [(12, 9), (8, 13), (24, 11), (25, 14), (28, 15), (29, 10), (16, 3), (27, 7)],
    [(8, 5), (12, 1), (29, 24), (25, 28), (18, 0), (22, 4), (23, 3), (19, 7),
     (20, 15), (21, 2), (17, 6), (16, 11), (30, 9)],
    [(7, 15), (3, 11), (16, 29), (20, 25), (28, 17), (24, 21), (4, 12), (0, 8),
     (26, 13), (30, 10), (18, 5), (22, 1)]
  ].map pairsToGates

private def whirlwindD17Part4 : List (List (CNOTGate 32)) :=
  [ [(22, 8), (30, 0), (18, 12), (26, 4), (7, 13), (3, 9), (15, 5), (11, 1),
     (31, 24), (27, 28), (19, 20), (23, 16)],
    [(14, 8), (6, 0), (10, 12), (2, 4), (24, 13), (28, 9), (20, 1), (16, 5),
     (22, 31), (26, 19), (30, 23), (18, 27)],
    [(17, 11), (21, 15), (25, 3), (29, 7), (19, 2), (31, 14), (23, 6), (27, 10),
     (18, 20), (22, 16), (26, 28), (30, 24), (8, 5), (12, 1), (4, 9), (0, 13)],
    [(1, 28), (2, 27), (11, 25), (4, 18), (5, 24), (6, 31), (15, 29), (0, 22),
     (9, 20), (10, 19), (3, 17), (12, 26), (13, 16), (14, 23), (7, 21), (8, 30)]
  ].map pairsToGates

/-- The 17-layer, 200-CNOT quantum circuit for Whirlwind $M_0$ from Appendix B, Table 4
(`main.tex:771-824`). -/
def whirlwindDepth17Layers : List (List (CNOTGate 32)) :=
  whirlwindD17Part1 ++ whirlwindD17Part2 ++ whirlwindD17Part3 ++ whirlwindD17Part4

/-- Output wire permutation of Table 4 (`main.tex:773`): wire `whirlwindDepth17Perm k` carries
output `|y_k⟩`. -/
def whirlwindDepth17Perm : Equiv.Perm (Fin 32) where
  toFun :=
    ![28, 27, 25, 18, 24, 31, 29, 22, 20, 19, 17, 26, 16, 23, 21, 30,
      1, 2, 11, 4, 5, 6, 15, 0, 9, 10, 3, 12, 13, 14, 7, 8]
  invFun :=
    ![23, 16, 17, 26, 19, 20, 21, 30, 31, 24, 25, 18, 27, 28, 29, 22,
      12, 10, 3, 9, 8, 14, 7, 13, 4, 2, 11, 1, 0, 6, 15, 5]
  left_inv := by decide
  right_inv := by decide

private def w4Mid1 : List (BitVec 32) :=
  [ 0x00004001#32, 0xc0024000#32, 0x9004b008#32, 0x00004009#32,
    0x00000410#32, 0x0c200400#32, 0x09400b80#32, 0x00000490#32,
    0x00000140#32, 0x02c00040#32, 0x049008b0#32, 0x00004949#32,
    0x00001004#32, 0x200c0004#32, 0x4009800b#32, 0x00009494#32,
    0x40014001#32, 0x84128412#32, 0x200c200c#32, 0x40094009#32,
    0x04100410#32, 0x48214821#32, 0x02c002c0#32, 0x04900490#32,
    0x01400140#32, 0x12841284#32, 0x0c200c20#32, 0x09400940#32,
    0x10041004#32, 0x21482148#32, 0xc002c002#32, 0x90049004#32 ]

private def w4Mid2 : List (BitVec 32) :=
  [ 0x1284c611#32, 0xc0024000#32, 0x5006b941#32, 0x371fb8cd#32,
    0x21486c11#32, 0x0c200400#32, 0x05609b14#32, 0xf283de3b#32,
    0x3ea87fe9#32, 0x02c00040#32, 0xe71aa0f3#32, 0xe38abed7#32,
    0xe38af79e#32, 0x200c0004#32, 0x6005149b#32, 0x3ea8eb7d#32,
    0x0cb00cb0#32, 0x84128412#32, 0xa41ea41e#32, 0x594d594d#32,
    0xc00bc00b#32, 0x48214821#32, 0x4ae14ae1#32, 0x95d495d4#32,
    0x91449144#32, 0x12841284#32, 0x1ea41ea4#32, 0x4d594d59#32,
    0x19441944#32, 0x21482148#32, 0xe14ae14a#32, 0xd495d495#32 ]

private def w4Mid3 : List (BitVec 32) :=
  [ 0xb69a620f#32, 0x4821dc37#32, 0x1827f160#32, 0x4f31c0e3#32,
    0x6ba926f0#32, 0x8412cd73#32, 0x81721f06#32, 0xf4130c3e#32,
    0x9ab60f62#32, 0x214837dc#32, 0x271860f1#32, 0x314fe3c0#32,
    0xa96bf026#32, 0x128473cd#32, 0x7281061f#32, 0x13f43e0c#32,
    0x0cb00cb0#32, 0x8fd28fd2#32, 0xa41ea41e#32, 0x594d594d#32,
    0xc00bc00b#32, 0xf82df82d#32, 0x4ae14ae1#32, 0x95d495d4#32,
    0xb00cb00c#32, 0xd28fd28f#32, 0x1ea41ea4#32, 0x4d594d59#32,
    0x0bc00bc0#32, 0x2df82df8#32, 0xe14ae14a#32, 0xd495d495#32 ]

private def w4Mid4 : List (BitVec 32) :=
  [ 0xd6a29c43#32, 0xca459278#32, 0x5fceb689#32, 0x9dbe126c#32,
    0x6d2ac934#32, 0xac542987#32, 0xf5ec6b98#32, 0xd9eb21c6#32,
    0xa2d6439c#32, 0x45ca7892#32, 0xce5f89b6#32, 0xbe9d6c12#32,
    0x2a6d34c9#32, 0x54ac8729#32, 0xecf5986b#32, 0xebd9c621#32,
    0x872954ac#32, 0x126c9dbe#32, 0xc9346d2a#32, 0x89b6ce5f#32,
    0x789245ca#32, 0x21c6d9eb#32, 0x9c43d6a2#32, 0x986becf5#32,
    0x2987ac54#32, 0x6c12be9d#32, 0x34c92a6d#32, 0xb6895fce#32,
    0x9278ca45#32, 0xc621ebd9#32, 0x439ca2d6#32, 0x6b98f5ec#32 ]

/-- **Appendix B, Table 4 (`main.tex:530, 771-824`)**: `whirlwindDepth17Layers` is a valid
17-layer, 200-CNOT quantum circuit whose output wires permuted by `whirlwindDepth17Perm`
implement `whirlwindM0Matrix` identically. -/
theorem whirlwindDepth17_spec :
    IsValidLayered whirlwindDepth17Layers ∧
    whirlwindDepth17Layers.length = 17 ∧
    layeredGateCount whirlwindDepth17Layers = 200 ∧
    whirlwindDepth17Perm.permMatrix (ZMod 2) *
      CNOTGate.circuitMatrix whirlwindDepth17Layers.flatten = whirlwindM0Matrix := by
  have hval : IsValidLayered whirlwindDepth17Layers := by
    refine isValidLayered_of_check ?_
    simp only [whirlwindDepth17Layers, checkValidLayered, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩
  have hlen : whirlwindDepth17Layers.length = 17 := by
    simp only [whirlwindDepth17Layers, List.length_append]
    decide
  have hcnt : layeredGateCount whirlwindDepth17Layers = 200 := by
    simp only [whirlwindDepth17Layers, layeredGateCount_append]
    decide
  refine ⟨hval, hlen, hcnt, ?_⟩
  rw [← bitRowsSim_sound 32 whirlwindDepth17Layers.flatten,
    ← bitRowsPerm_sound whirlwindDepth17Perm, whirlwindM0Matrix]
  have hsim : bitRowsSim 32 whirlwindDepth17Layers.flatten = w4Mid4 := by
    simp only [whirlwindDepth17Layers, bitRowsSim, List.flatten_append, bitRowsApplyList_append]
    have h1 : bitRowsApplyList (bitRowsId 32) whirlwindD17Part1.flatten = w4Mid1 := rfl
    have h2 : bitRowsApplyList w4Mid1 whirlwindD17Part2.flatten = w4Mid2 := rfl
    have h3 : bitRowsApplyList w4Mid2 whirlwindD17Part3.flatten = w4Mid3 := rfl
    have h4 : bitRowsApplyList w4Mid3 whirlwindD17Part4.flatten = w4Mid4 := rfl
    rw [h1, h2, h3, h4]
  rw [hsim]
  exact congrArg bitRowsToMatrix rfl

private def whirlwind159Part1 : List (CNOTGate 32) :=
  pairsToGates
    [ (0, 16), (1, 17), (2, 18), (3, 19), (4, 20), (5, 21), (6, 22), (7, 23),
      (8, 24), (9, 25), (10, 26), (11, 27), (12, 28), (13, 29), (14, 30), (15, 31),
      (29, 20), (31, 20), (20, 8), (5, 7), (25, 16), (7, 6), (25, 14), (27, 16),
      (26, 27), (8, 1), (21, 11), (19, 24), (17, 26), (9, 0), (18, 15), (13, 4),
      (22, 9), (6, 14), (4, 6), (30, 31), (21, 30), (1, 9), (6, 5), (18, 19),
      (15, 4), (14, 15), (23, 28), (22, 23), (3, 1), (14, 5), (11, 3), (0, 11),
      (23, 30), (1, 2), (27, 5), (10, 0), (5, 13) ]

private def whirlwind159Part2 : List (CNOTGate 32) :=
  pairsToGates
    [ (3, 10), (27, 18), (16, 12), (23, 1), (7, 5), (18, 3), (13, 15), (16, 6),
      (28, 21), (10, 8), (26, 14), (24, 6), (17, 5), (29, 22), (31, 22), (24, 17),
      (12, 13), (2, 3), (9, 2), (0, 9), (30, 8), (20, 26), (16, 30), (8, 3),
      (26, 12), (4, 0), (19, 26), (30, 0), (28, 0), (12, 7), (31, 28), (29, 10),
      (23, 29), (16, 19), (19, 23), (25, 19), (21, 25), (30, 24), (24, 31), (27, 24),
      (20, 27), (2, 10), (17, 4), (16, 27), (3, 12), (27, 31), (25, 18), (4, 3),
      (28, 11), (25, 4), (11, 2), (29, 3), (20, 29) ]

private def whirlwind159Part3 : List (CNOTGate 32) :=
  pairsToGates
    [ (22, 25), (17, 22), (5, 12), (1, 5), (30, 1), (11, 14), (15, 5), (26, 10),
      (7, 10), (19, 0), (22, 19), (25, 23), (18, 29), (18, 13), (22, 11), (19, 25),
      (26, 28), (29, 25), (8, 6), (15, 9), (2, 13), (28, 27), (23, 8), (23, 20),
      (14, 8), (31, 2), (31, 21), (5, 2), (27, 17), (9, 11), (17, 15), (12, 0),
      (0, 1), (13, 4), (10, 15), (25, 16), (6, 7), (13, 20), (2, 19), (0, 27),
      (3, 26), (9, 25), (15, 29), (6, 31), (14, 30), (7, 21), (8, 24), (11, 16),
      (10, 18), (1, 17), (12, 28), (4, 23), (5, 22) ]

/-- The 159-XOR in-place circuit for Whirlwind $M_0$ from Appendix C, Table 5
(`main.tex:829-901`). -/
def whirlwind159Gates : List (CNOTGate 32) :=
  whirlwind159Part1 ++ whirlwind159Part2 ++ whirlwind159Part3

/-- Output wire permutation of Table 5 (`main.tex:831`): wire `whirlwind159Perm k` carries
output `y_k`. -/
def whirlwind159Perm : Equiv.Perm (Fin 32) where
  toFun :=
    ![20, 19, 27, 26, 25, 29, 31, 30, 21, 24, 16, 18, 17, 28, 23, 22,
      13, 2, 0, 3, 9, 15, 6, 14, 7, 8, 11, 10, 1, 12, 4, 5]
  invFun :=
    ![18, 28, 17, 19, 30, 31, 22, 24, 25, 20, 27, 26, 29, 16, 23, 21,
      10, 12, 11, 1, 0, 8, 15, 14, 9, 4, 3, 2, 13, 5, 7, 6]
  left_inv := by decide
  right_inv := by decide

private def w5Mid1 : List (BitVec 32) :=
  [ 0x00000601#32, 0xa010a11a#32, 0xa010a11e#32, 0x00200828#32,
    0x0004a014#32, 0x0e006e30#32, 0x000020f0#32, 0x000000a0#32,
    0xa010a110#32, 0xa050a352#32, 0x00000400#32, 0x00200a21#32,
    0x00001000#32, 0x0e004e30#32, 0x020042e0#32, 0x0204c2e4#32,
    0x0a010a01#32, 0x00020002#32, 0x00040004#32, 0x000c000c#32,
    0xa010a010#32, 0x00200020#32, 0x00400040#32, 0x00c000c0#32,
    0x01080108#32, 0x02000200#32, 0x04020402#32, 0x0c000c00#32,
    0x10801080#32, 0x20002000#32, 0x40e040e0#32, 0xc000c000#32 ]

private def w5Mid2 : List (BitVec 32) :=
  [ 0x5a65fc74#32, 0xa0d0a1da#32, 0xd0e0d8ed#32, 0x6d2ac934#32,
    0x13aeb3be#32, 0x0e026e92#32, 0x0b092bf9#32, 0xae13beb3#32,
    0xe0d0edd8#32, 0xa050a553#32, 0x20602e64#32, 0xd0a0daa1#32,
    0xe2f7f6f9#32, 0x04015431#32, 0x060246e2#32, 0x0c048cd4#32,
    0x0a010a01#32, 0x010a010a#32, 0x1ea41ea4#32, 0x080d080d#32,
    0xa010a010#32, 0x10a010a0#32, 0xe040e040#32, 0x0acd0acd#32,
    0x47e947e9#32, 0x12a012a0#32, 0xa41ea41e#32, 0xa611a611#32,
    0xd080d080#32, 0x80d080d0#32, 0x4ae14ae1#32, 0x2df82df8#32 ]

private def w5Mid3 : List (BitVec 32) :=
  [ 0xbe9d6c12#32, 0x54ac8729#32, 0x5fceb689#32, 0x6d2ac934#32,
    0xd9eb21c6#32, 0xa2d6439c#32, 0xebd9c621#32, 0x45ca7892#32,
    0xce5f89b6#32, 0xac542987#32, 0x2a6d34c9#32, 0x9dbe126c#32,
    0xecf5986b#32, 0xca459278#32, 0xd6a29c43#32, 0xf5ec6b98#32,
    0x126c9dbe#32, 0x872954ac#32, 0x34c92a6d#32, 0xb6895fce#32,
    0x9278ca45#32, 0x789245ca#32, 0x439ca2d6#32, 0x21c6d9eb#32,
    0x89b6ce5f#32, 0x2987ac54#32, 0xc9346d2a#32, 0x6c12be9d#32,
    0x986becf5#32, 0x6b98f5ec#32, 0x9c43d6a2#32, 0xc621ebd9#32 ]

/-- **Appendix C, Table 5 (`main.tex:665, 829-901`)**: `whirlwind159Gates` uses `159` XOR gates and
implements the exact same matrix `whirlwindM0Matrix` under output permutation `whirlwind159Perm`. -/
theorem whirlwind159_spec :
    whirlwind159Gates.length = 159 ∧
    whirlwind159Perm.permMatrix (ZMod 2) * CNOTGate.circuitMatrix whirlwind159Gates =
      whirlwindM0Matrix := by
  have hlen : whirlwind159Gates.length = 159 := by
    simp only [whirlwind159Gates, List.length_append]
    decide
  refine ⟨hlen, ?_⟩
  rw [← bitRowsSim_sound 32 whirlwind159Gates, ← bitRowsPerm_sound whirlwind159Perm,
    whirlwindM0Matrix]
  have hsim : bitRowsSim 32 whirlwind159Gates = w5Mid3 := by
    simp only [whirlwind159Gates, bitRowsSim, bitRowsApplyList_append]
    have h1 : bitRowsApplyList (bitRowsId 32) whirlwind159Part1 = w5Mid1 := rfl
    have h2 : bitRowsApplyList w5Mid1 whirlwind159Part2 = w5Mid2 := rfl
    have h3 : bitRowsApplyList w5Mid2 whirlwind159Part3 = w5Mid3 := rfl
    rw [h1, h2, h3]
  rw [hsim]
  exact congrArg bitRowsToMatrix rfl

/-- The Whirlwind $M_0$ matrix as an explicit element of `GL (Fin 32) (ZMod 2)`. -/
def whirlwindM0GL : GL (Fin 32) (ZMod 2) where
  val := whirlwindM0Matrix
  inv := CNOTGate.circuitMatrix whirlwind159Gates.reverse * whirlwind159Perm⁻¹.permMatrix (ZMod 2)
  val_inv := by
    rw [← whirlwind159_spec.2, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CNOTGate.circuitMatrix whirlwind159Gates),
      CNOTGate.circuitMatrix_mul_reverse, Matrix.one_mul, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by
    rw [← whirlwind159_spec.2, Matrix.mul_assoc,
      ← Matrix.mul_assoc (whirlwind159Perm⁻¹.permMatrix (ZMod 2)),
      ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul,
      CNOTGate.circuitMatrix_reverse_mul]

/-- Complexity upper bounds certified for Whirlwind $M_0$ (`Table 1` & `Table 4`, `main.tex:530`;
`Table 3/5`, `main.tex:665`): quantum depth `≤ 17`, `sXorCountUpToPerm ≤ 159`, and
`gXorCount ≤ 159`. -/
theorem whirlwindM0_complexity_bounds :
    asapQuantumDepth whirlwindDepth17Layers.flatten ≤ 17 ∧
    sXorCountUpToPerm whirlwindM0GL ≤ 159 ∧
    gXorCount whirlwindM0Matrix ≤ 159 := by
  obtain ⟨hval, hlen, _, _⟩ := whirlwindDepth17_spec
  obtain ⟨h159len, h159mat⟩ := whirlwind159_spec
  have hdepth : asapQuantumDepth whirlwindDepth17Layers.flatten ≤ 17 := by
    simpa [hlen] using asapQuantumDepth_flatten_le hval
  have hup : IsSXorImplUpToPerm whirlwindM0Matrix whirlwind159Gates := by
    rw [isSXorImplUpToPerm_iff]
    refine ⟨whirlwind159Perm⁻¹, ?_⟩
    rw [← h159mat, ← Matrix.mul_assoc, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one, Matrix.one_mul]
  have hsxor : sXorCountUpToPerm whirlwindM0GL ≤ 159 := by
    simpa [h159len] using sXorCountUpToPerm_le_of_isSXorImplUpToPerm (A := whirlwindM0GL) hup
  have hgx : gXorCount whirlwindM0Matrix ≤ 159 :=
    (gXorCount_le_sXorCountUpToPerm whirlwindM0GL).trans hsxor
  exact ⟨hdepth, hsxor, hgx⟩

end WhirlwindM0

/-! ### Non-vacuity witness for Algorithm 2 (`CNOTSynthesizer` & `synthesizeCirculant`) -/

section NonVacuity

/-- Unconditional existence instance of `CNOTSynthesizer n` derived from Theorem 2
(`exists_cnot_circuit_eq_gl`), certifying non-vacuity of `synthesizeCirculant_sound`. -/
noncomputable def exactCNOTSynthesizer (n : ℕ) : CNOTSynthesizer n where
  synth M := (Classical.choose (exists_cnot_circuit_eq_gl M), 1)
  sound M := by
    rw [Matrix.permMatrix_one, Matrix.one_mul]
    exact Classical.choose_spec (exists_cnot_circuit_eq_gl M)

/-- End-to-end non-vacuity witness instantiating Algorithm 2 (`synthesizeCirculant`) on
`aesMixColumnGL` with the depth-2 Algorithm 1 candidate (`aesUpperTriMatrix`), demonstrating that
all hypotheses of `synthesizeCirculant_sound` are jointly satisfiable on a non-trivial `32 × 32`
cryptographic linear layer. -/
theorem algorithm2_nonvacuity_witness :
    ∃ (C : List (CNOTGate (2 ^ 5))) (σ : Equiv.Perm (Fin (2 ^ 5))),
      CNOTGate.circuitMatrix C = σ.permMatrix (ZMod 2) * aesMixColumnMatrix ∧
      C.length ≤ ((exactCNOTSynthesizer (2 ^ 5)).synth aesMixColumnGL).1.length := by
  have hred : CNOTGate.circuitMatrix (n := 2 ^ 5) aesRowOps *
      (aesMixColumnGL : Matrix (Fin (2 ^ 5)) (Fin (2 ^ 5)) (ZMod 2)) *
      colApplyMatrix (n := 2 ^ 5) aesColOps = aesUpperTriMatrix :=
    aesMixColumn_to_upperTri.2.2
  let cand : CirculantCandidate (2 ^ 5) := ⟨aesUpperTriMatrix, aesRowOps, aesColOps⟩
  let res := synthesizeCirculant (n := 5) aesMixColumnGL (exactCNOTSynthesizer (2 ^ 5))
    List.length [⟨cand, hred⟩]
  exact ⟨res.1, res.2,
    synthesizeCirculant_sound (n := 5) aesMixColumnGL (exactCNOTSynthesizer (2 ^ 5))
      List.length [⟨cand, hred⟩]⟩

end NonVacuity

end Papers.arxiv_2511_18226
