module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_01801.SchonhageCircuit

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strassen's Fast Square Matrix Multiplication (`ω = log 7 / log 2`)

This module constructs Strassen's recursive `2 × 2` rank-7 straight-line real arithmetic circuit
for square matrix multiplication, establishing a concrete matrix multiplication exponent
`matMulExponent = log 7 / log 2 ∈ (2, 3)` under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2501_01801.matMulExponent`: `Real.log 7 / Real.log 2`.
- `Papers.arxiv_2501_01801.emitStrassen`: recursive `2^k × 2^k` Strassen circuit.

## Main results

- `Papers.arxiv_2501_01801.two_lt_matMulExponent` and
  `Papers.arxiv_2501_01801.matMulExponent_lt_three`: `2 < ω < 3`.
- `Papers.arxiv_2501_01801.strassen_square_matmul`: for every `d ≥ 1`, there is a verified
  `MatMulAlgorithm d d d` using `O(d ^ matMulExponent)` real field operations.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2501_01801

/-- Concrete matrix multiplication exponent `ω = log 7 / log 2` realized unconditionally by
Strassen's recursive `2 × 2` rank-7 algorithm. -/
noncomputable def matMulExponent : ℝ := Real.log 7 / Real.log 2

/-- `2 < matMulExponent`. -/
theorem two_lt_matMulExponent : (2 : ℝ) < matMulExponent := by
  unfold matMulExponent
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
  calc (2 : ℝ) * Real.log 2 = Real.log (2 ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num
    _ < Real.log 7 := Real.log_lt_log (by norm_num) (by norm_num)

/-- `matMulExponent < 3`. -/
theorem matMulExponent_lt_three : matMulExponent < (3 : ℝ) := by
  unfold matMulExponent
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
  calc Real.log 7 < Real.log (2 ^ (3 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
    _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num

/-- Helper emitting entrywise binary operations (`add` or `sub`) on two `m × m` wire grids. -/
def emitMatBinOp (m : ℕ) (isAdd : Bool) (wX wY : Fin m → Fin m → ℕ) (base : ℕ) :
    List ArithOp × (Fin m → Fin m → ℕ) :=
  let pairs := (List.finRange (m * m)).map finProdFinEquiv.symm
  let res := emitSeq (fun b p ↦
    ([if isAdd then ArithOp.add (wX p.1 p.2) (wY p.1 p.2)
      else ArithOp.sub (wX p.1 p.2) (wY p.1 p.2)], b)) base pairs
  (res.1, fun i j ↦ res.2 (i, j))

/-- Length of `emitMatBinOp` is at most `m * m`. -/
theorem emitMatBinOp_length_le (m : ℕ) (isAdd : Bool) (wX wY : Fin m → Fin m → ℕ) (base : ℕ) :
    (emitMatBinOp m isAdd wX wY base).1.length ≤ m * m := by
  have h := emitSeq_length_le (α := Fin m × Fin m)
    (fun b p ↦ ([if isAdd then ArithOp.add (wX p.1 p.2) (wY p.1 p.2)
      else ArithOp.sub (wX p.1 p.2) (wY p.1 p.2)], b))
    1 (fun _ _ ↦ by simp) base ((List.finRange (m * m)).map finProdFinEquiv.symm)
  simpa [emitMatBinOp, List.length_map, List.length_finRange] using h

/-- Wire bound and exactness for `emitMatBinOp`. -/
theorem emitMatBinOp_spec (m : ℕ) (isAdd : Bool) (wX wY : Fin m → Fin m → ℕ) (base : ℕ)
    (w : ℕ → ℝ) (X Y : Matrix (Fin m) (Fin m) ℝ)
    (hX : ∀ i j, w (wX i j) = X i j) (hY : ∀ i j, w (wY i j) = Y i j)
    (hXlt : ∀ i j, wX i j < base) (hYlt : ∀ i j, wY i j < base) :
    (∀ i j, (emitMatBinOp m isAdd wX wY base).2 i j <
      base + (emitMatBinOp m isAdd wX wY base).1.length) ∧
    (∀ i j, runArithOps base (emitMatBinOp m isAdd wX wY base).1 w
      ((emitMatBinOp m isAdd wX wY base).2 i j) =
      if isAdd then (X + Y) i j else (X - Y) i j) := by
  let pairs := (List.finRange (m * m)).map finProdFinEquiv.symm
  have hnodup : pairs.Nodup := (List.nodup_finRange (m * m)).map finProdFinEquiv.symm.injective
  have hmem : ∀ i j, (i, j) ∈ pairs := fun i j ↦
    List.mem_map.mpr ⟨finProdFinEquiv (i, j), List.mem_finRange _, by simp⟩
  constructor
  · intro i j
    exact emitSeq_wire_lt _ base pairs (fun b _ _ _ ↦ by simp) (i, j) (hmem i j)
  · intro i j
    exact emitSeq_correct _ (fun p : Fin m × Fin m ↦
      if isAdd then (X + Y) p.1 p.2 else (X - Y) p.1 p.2)
      base pairs w hnodup (fun b _ _ _ ↦ by simp)
      (fun b p w' _ _ hw' ↦ by
        cases isAdd <;>
          simp [hw' _ (hXlt p.1 p.2), hw' _ (hYlt p.1 p.2), hX, hY])
      (i, j) (hmem i j)

/-- Split an index `Fin (2 ^ (k + 1))` into quadrant bit `Fin 2` and sub-index `Fin (2 ^ k)`. -/
def splitPow2 {k : ℕ} (i : Fin (2 ^ (k + 1))) : Fin 2 × Fin (2 ^ k) :=
  ⟨⟨i.val / 2 ^ k, Nat.div_lt_of_lt_mul (by
      have hi : i.val < 2 ^ (k + 1) := i.isLt
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      omega)⟩,
    ⟨i.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by norm_num))⟩⟩

/-- Combine quadrant bit `b : Fin 2` and sub-index `i : Fin (2 ^ k)` into `Fin (2 ^ (k + 1))`. -/
def joinPow2 {k : ℕ} (b : Fin 2) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨b.val * 2 ^ k + i.val, by
    have hb : b.val ≤ 1 := by omega
    have hi : i.val < 2 ^ k := i.isLt
    rw [pow_succ]; nlinarith⟩

private theorem joinPow2_splitPow2 {k : ℕ} (x : Fin (2 ^ (k + 1))) :
    joinPow2 (splitPow2 x).1 (splitPow2 x).2 = x := by
  ext
  simp only [joinPow2, splitPow2]
  have h := Nat.div_add_mod x.val (2 ^ k)
  rw [mul_comm] at h
  exact h

private theorem splitPow2_joinPow2 {k : ℕ} (b : Fin 2) (x : Fin (2 ^ k)) :
    splitPow2 (joinPow2 b x) = (b, x) := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  ext
  · simp only [splitPow2, joinPow2]
    rw [mul_comm b.val (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt x.isLt, add_zero]
  · simp only [splitPow2, joinPow2]
    rw [mul_comm b.val (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]

/-- A wire-grid representation of an `m × m` matrix plus the emitted instructions that produced
it, used to factor Strassen's recursion cleanly into sequential steps without exponential term
expansion. -/
private structure StageResult (m : ℕ) where
  ops : List ArithOp
  wire : Fin m → Fin m → ℕ

/-- Append two stages `s₁` and `s₂` (where `s₂` starts at `base + s₁.ops.length`). -/
private def StageStep (m : ℕ) := ℕ → List ArithOp × (Fin m → Fin m → ℕ)

/-- Combine two wire grids sequentially: run `step1` at `base`, then `step2` at `base + len₁`,
returning concatenated ops and both wire maps. -/
private def seq2 {α β : Type*} (step1 : List ArithOp × α) (step2 : ℕ → List ArithOp × β)
    (base : ℕ) : List ArithOp × (α × β) :=
  let r2 := step2 (base + step1.1.length)
  (step1.1 ++ r2.1, (step1.2, r2.2))

/-- Cleanly factored Strassen linear-combination stage computing the 10 quadrant sums/diffs. -/
private def strassenLinearComb (m : ℕ) (base : ℕ)
    (A11 A12 A21 A22 B11 B12 B21 B22 : Fin m → Fin m → ℕ) :
    List ArithOp × (Fin 10 → Fin m → Fin m → ℕ) :=
  let s0 := emitMatBinOp m true A11 A22 base
  let b1 := base + s0.1.length
  let s1 := emitMatBinOp m true B11 B22 b1
  let b2 := b1 + s1.1.length
  let s2 := emitMatBinOp m true A21 A22 b2
  let b3 := b2 + s2.1.length
  let s3 := emitMatBinOp m false B12 B22 b3
  let b4 := b3 + s3.1.length
  let s4 := emitMatBinOp m false B21 B11 b4
  let b5 := b4 + s4.1.length
  let s5 := emitMatBinOp m true A11 A12 b5
  let b6 := b5 + s5.1.length
  let s6 := emitMatBinOp m false A21 A11 b6
  let b7 := b6 + s6.1.length
  let s7 := emitMatBinOp m true B11 B12 b7
  let b8 := b7 + s7.1.length
  let s8 := emitMatBinOp m false A12 A22 b8
  let b9 := b8 + s8.1.length
  let s9 := emitMatBinOp m true B21 B22 b9
  let ops := s0.1 ++ s1.1 ++ s2.1 ++ s3.1 ++ s4.1 ++ s5.1 ++ s6.1 ++ s7.1 ++ s8.1 ++ s9.1
  let out : Fin 10 → Fin m → Fin m → ℕ
    | ⟨0, _⟩ => s0.2
    | ⟨1, _⟩ => s1.2
    | ⟨2, _⟩ => s2.2
    | ⟨3, _⟩ => s3.2
    | ⟨4, _⟩ => s4.2
    | ⟨5, _⟩ => s5.2
    | ⟨6, _⟩ => s6.2
    | ⟨7, _⟩ => s7.2
    | ⟨8, _⟩ => s8.2
    | ⟨9, _⟩ => s9.2
  (ops, out)

private theorem strassenLinearComb_length_le (m base : ℕ)
    (A11 A12 A21 A22 B11 B12 B21 B22 : Fin m → Fin m → ℕ) :
    (strassenLinearComb m base A11 A12 A21 A22 B11 B12 B21 B22).1.length ≤ 10 * (m * m) := by
  dsimp only [strassenLinearComb]
  set s0 := emitMatBinOp m true A11 A22 base
  set b1 := base + s0.1.length
  set s1 := emitMatBinOp m true B11 B22 b1
  set b2 := b1 + s1.1.length
  set s2 := emitMatBinOp m true A21 A22 b2
  set b3 := b2 + s2.1.length
  set s3 := emitMatBinOp m false B12 B22 b3
  set b4 := b3 + s3.1.length
  set s4 := emitMatBinOp m false B21 B11 b4
  set b5 := b4 + s4.1.length
  set s5 := emitMatBinOp m true A11 A12 b5
  set b6 := b5 + s5.1.length
  set s6 := emitMatBinOp m false A21 A11 b6
  set b7 := b6 + s6.1.length
  set s7 := emitMatBinOp m true B11 B12 b7
  set b8 := b7 + s7.1.length
  set s8 := emitMatBinOp m false A12 A22 b8
  set b9 := b8 + s8.1.length
  set s9 := emitMatBinOp m true B21 B22 b9
  simp only [List.length_append]
  have h0 : s0.1.length ≤ m * m := emitMatBinOp_length_le m true A11 A22 base
  have h1 : s1.1.length ≤ m * m := emitMatBinOp_length_le m true B11 B22 b1
  have h2 : s2.1.length ≤ m * m := emitMatBinOp_length_le m true A21 A22 b2
  have h3 : s3.1.length ≤ m * m := emitMatBinOp_length_le m false B12 B22 b3
  have h4 : s4.1.length ≤ m * m := emitMatBinOp_length_le m false B21 B11 b4
  have h5 : s5.1.length ≤ m * m := emitMatBinOp_length_le m true A11 A12 b5
  have h6 : s6.1.length ≤ m * m := emitMatBinOp_length_le m false A21 A11 b6
  have h7 : s7.1.length ≤ m * m := emitMatBinOp_length_le m true B11 B12 b7
  have h8 : s8.1.length ≤ m * m := emitMatBinOp_length_le m false A12 A22 b8
  have h9 : s9.1.length ≤ m * m := emitMatBinOp_length_le m true B21 B22 b9
  omega

/-- Helper executing a single `emitMatBinOp` stage and advancing the wire state while preserving
all wires `< base`. -/
private theorem matBinOp_step {m : ℕ} (isAdd : Bool) (wX wY : Fin m → Fin m → ℕ)
    (base : ℕ) (w : ℕ → ℝ) (X Y : Matrix (Fin m) (Fin m) ℝ)
    (hX : ∀ i j, w (wX i j) = X i j) (hY : ∀ i j, w (wY i j) = Y i j)
    (hXlt : ∀ i j, wX i j < base) (hYlt : ∀ i j, wY i j < base) :
    let res := emitMatBinOp m isAdd wX wY base
    (∀ i j, res.2 i j < base + res.1.length) ∧
    (∀ i j, runArithOps base res.1 w (res.2 i j) =
      if isAdd then (X + Y) i j else (X - Y) i j) :=
  emitMatBinOp_spec m isAdd wX wY base w X Y hX hY hXlt hYlt

/-- Cleanly factored Strassen quadrant-assembly stage computing `C11, C12, C21, C22` from the
7 Strassen products `P 0, …, P 6`. -/
private def strassenAssemble (m : ℕ) (base : ℕ) (P : Fin 7 → Fin m → Fin m → ℕ) :
    List ArithOp × (Fin 2 → Fin 2 → Fin m → Fin m → ℕ) :=
  let t1 := emitMatBinOp m true (P 0) (P 3) base
  let bt1 := base + t1.1.length
  let t2 := emitMatBinOp m false t1.2 (P 4) bt1
  let bt2 := bt1 + t2.1.length
  let c11 := emitMatBinOp m true t2.2 (P 6) bt2
  let bc11 := bt2 + c11.1.length
  let c12 := emitMatBinOp m true (P 2) (P 4) bc11
  let bc12 := bc11 + c12.1.length
  let c21 := emitMatBinOp m true (P 1) (P 3) bc12
  let bc21 := bc12 + c21.1.length
  let t3 := emitMatBinOp m false (P 0) (P 1) bc21
  let bt3 := bc21 + t3.1.length
  let t4 := emitMatBinOp m true t3.2 (P 2) bt3
  let bt4 := bt3 + t4.1.length
  let c22 := emitMatBinOp m true t4.2 (P 5) bt4
  let ops := t1.1 ++ t2.1 ++ c11.1 ++ c12.1 ++ c21.1 ++ t3.1 ++ t4.1 ++ c22.1
  let out : Fin 2 → Fin 2 → Fin m → Fin m → ℕ := fun bi bj ↦
    match bi.val, bj.val with
    | 0, 0 => c11.2
    | 0, _ => c12.2
    | _, 0 => c21.2
    | _, _ => c22.2
  (ops, out)

private theorem strassenAssemble_length_le (m base : ℕ) (P : Fin 7 → Fin m → Fin m → ℕ) :
    (strassenAssemble m base P).1.length ≤ 8 * (m * m) := by
  dsimp only [strassenAssemble]
  set t1 := emitMatBinOp m true (P 0) (P 3) base
  set bt1 := base + t1.1.length
  set t2 := emitMatBinOp m false t1.2 (P 4) bt1
  set bt2 := bt1 + t2.1.length
  set c11 := emitMatBinOp m true t2.2 (P 6) bt2
  set bc11 := bt2 + c11.1.length
  set c12 := emitMatBinOp m true (P 2) (P 4) bc11
  set bc12 := bc11 + c12.1.length
  set c21 := emitMatBinOp m true (P 1) (P 3) bc12
  set bc21 := bc12 + c21.1.length
  set t3 := emitMatBinOp m false (P 0) (P 1) bc21
  set bt3 := bc21 + t3.1.length
  set t4 := emitMatBinOp m true t3.2 (P 2) bt3
  set bt4 := bt3 + t4.1.length
  set c22 := emitMatBinOp m true t4.2 (P 5) bt4
  simp only [List.length_append]
  have h1 : t1.1.length ≤ m * m := emitMatBinOp_length_le m true (P 0) (P 3) base
  have h2 : t2.1.length ≤ m * m := emitMatBinOp_length_le m false t1.2 (P 4) bt1
  have h3 : c11.1.length ≤ m * m := emitMatBinOp_length_le m true t2.2 (P 6) bt2
  have h4 : c12.1.length ≤ m * m := emitMatBinOp_length_le m true (P 2) (P 4) bc11
  have h5 : c21.1.length ≤ m * m := emitMatBinOp_length_le m true (P 1) (P 3) bc12
  have h6 : t3.1.length ≤ m * m := emitMatBinOp_length_le m false (P 0) (P 1) bc21
  have h7 : t4.1.length ≤ m * m := emitMatBinOp_length_le m true t3.2 (P 2) bt3
  have h8 : c22.1.length ≤ m * m := emitMatBinOp_length_le m true t4.2 (P 5) bt4
  omega

/-- Cleanly factored 7-product stage calling an abstract `mulRec` on the 7 Strassen pairs. -/
private def strassenSevenProds (m : ℕ)
    (mulRec : ℕ → (Fin m → Fin m → ℕ) → (Fin m → Fin m → ℕ) →
      List ArithOp × (Fin m → Fin m → ℕ))
    (base : ℕ) (L R : Fin 7 → Fin m → Fin m → ℕ) :
    List ArithOp × (Fin 7 → Fin m → Fin m → ℕ) :=
  let p0 := mulRec base (L 0) (R 0)
  let b1 := base + p0.1.length
  let p1 := mulRec b1 (L 1) (R 1)
  let b2 := b1 + p1.1.length
  let p2 := mulRec b2 (L 2) (R 2)
  let b3 := b2 + p2.1.length
  let p3 := mulRec b3 (L 3) (R 3)
  let b4 := b3 + p3.1.length
  let p4 := mulRec b4 (L 4) (R 4)
  let b5 := b4 + p4.1.length
  let p5 := mulRec b5 (L 5) (R 5)
  let b6 := b5 + p5.1.length
  let p6 := mulRec b6 (L 6) (R 6)
  let ops := p0.1 ++ p1.1 ++ p2.1 ++ p3.1 ++ p4.1 ++ p5.1 ++ p6.1
  let out : Fin 7 → Fin m → Fin m → ℕ
    | ⟨0, _⟩ => p0.2
    | ⟨1, _⟩ => p1.2
    | ⟨2, _⟩ => p2.2
    | ⟨3, _⟩ => p3.2
    | ⟨4, _⟩ => p4.2
    | ⟨5, _⟩ => p5.2
    | ⟨6, _⟩ => p6.2
  (ops, out)

private theorem strassenSevenProds_length_le (m : ℕ)
    (mulRec : ℕ → (Fin m → Fin m → ℕ) → (Fin m → Fin m → ℕ) →
      List ArithOp × (Fin m → Fin m → ℕ))
    (B : ℕ) (hB : ∀ b X Y, (mulRec b X Y).1.length ≤ B)
    (base : ℕ) (L R : Fin 7 → Fin m → Fin m → ℕ) :
    (strassenSevenProds m mulRec base L R).1.length ≤ 7 * B := by
  dsimp only [strassenSevenProds]
  set p0 := mulRec base (L 0) (R 0)
  set b1 := base + p0.1.length
  set p1 := mulRec b1 (L 1) (R 1)
  set b2 := b1 + p1.1.length
  set p2 := mulRec b2 (L 2) (R 2)
  set b3 := b2 + p2.1.length
  set p3 := mulRec b3 (L 3) (R 3)
  set b4 := b3 + p3.1.length
  set p4 := mulRec b4 (L 4) (R 4)
  set b5 := b4 + p4.1.length
  set p5 := mulRec b5 (L 5) (R 5)
  set b6 := b5 + p5.1.length
  set p6 := mulRec b6 (L 6) (R 6)
  simp only [List.length_append]
  have h0 : p0.1.length ≤ B := hB base (L 0) (R 0)
  have h1 : p1.1.length ≤ B := hB b1 (L 1) (R 1)
  have h2 : p2.1.length ≤ B := hB b2 (L 2) (R 2)
  have h3 : p3.1.length ≤ B := hB b3 (L 3) (R 3)
  have h4 : p4.1.length ≤ B := hB b4 (L 4) (R 4)
  have h5 : p5.1.length ≤ B := hB b5 (L 5) (R 5)
  have h6 : p6.1.length ≤ B := hB b6 (L 6) (R 6)
  omega

private def strassenLeftArg {m : ℕ} (A11 A22 : Fin m → Fin m → ℕ)
    (combOut : Fin 10 → Fin m → Fin m → ℕ) : Fin 7 → Fin m → Fin m → ℕ
  | ⟨0, _⟩ => combOut 0
  | ⟨1, _⟩ => combOut 2
  | ⟨2, _⟩ => A11
  | ⟨3, _⟩ => A22
  | ⟨4, _⟩ => combOut 5
  | ⟨5, _⟩ => combOut 6
  | ⟨6, _⟩ => combOut 8

private def strassenRightArg {m : ℕ} (B11 B22 : Fin m → Fin m → ℕ)
    (combOut : Fin 10 → Fin m → Fin m → ℕ) : Fin 7 → Fin m → Fin m → ℕ
  | ⟨0, _⟩ => combOut 1
  | ⟨1, _⟩ => B11
  | ⟨2, _⟩ => combOut 3
  | ⟨3, _⟩ => combOut 4
  | ⟨4, _⟩ => B22
  | ⟨5, _⟩ => combOut 7
  | ⟨6, _⟩ => combOut 9

/-- Recursive Strassen `2^k × 2^k` matrix multiplication straight-line circuit
(`≤ 7 * 7^k` ops). -/
def emitStrassen :
    (k : ℕ) → ℕ → (Fin (2 ^ k) → Fin (2 ^ k) → ℕ) → (Fin (2 ^ k) → Fin (2 ^ k) → ℕ) →
      List ArithOp × (Fin (2 ^ k) → Fin (2 ^ k) → ℕ)
  | 0, base, wA, wB =>
    ([.mul (wA 0 0) (wB 0 0)], fun _ _ ↦ base)
  | k + 1, base, wA, wB =>
    let m := 2 ^ k
    let A11 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 0 i) (joinPow2 0 j)
    let A12 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 0 i) (joinPow2 1 j)
    let A21 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 1 i) (joinPow2 0 j)
    let A22 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 1 i) (joinPow2 1 j)
    let B11 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 0 i) (joinPow2 0 j)
    let B12 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 0 i) (joinPow2 1 j)
    let B21 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 1 i) (joinPow2 0 j)
    let B22 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 1 i) (joinPow2 1 j)
    let comb := strassenLinearComb m base A11 A12 A21 A22 B11 B12 B21 B22
    let bProd := base + comb.1.length
    let leftArg := strassenLeftArg A11 A22 comb.2
    let rightArg := strassenRightArg B11 B22 comb.2
    let prods := strassenSevenProds m (emitStrassen k) bProd leftArg rightArg
    let bAsm := bProd + prods.1.length
    let asm := strassenAssemble m bAsm prods.2
    (comb.1 ++ prods.1 ++ asm.1, fun i j ↦
      let (bi, i') := splitPow2 i
      let (bj, j') := splitPow2 j
      asm.2 bi bj i' j')

/-- Exact operation count bound for `emitStrassen`: `≤ 7 * 7^k - 6 * 4^k ≤ 7 * 7^k`. -/
theorem emitStrassen_length_le (k : ℕ) :
    ∀ (base : ℕ) (wA wB : Fin (2 ^ k) → Fin (2 ^ k) → ℕ),
      (emitStrassen k base wA wB).1.length + 6 * 4 ^ k ≤ 7 * 7 ^ k := by
  induction k with
  | zero =>
    intro base wA wB
    simp [emitStrassen]
  | succ k ih =>
    intro base wA wB
    dsimp only [emitStrassen]
    set m := 2 ^ k
    set A11 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 0 i) (joinPow2 0 j)
    set A12 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 0 i) (joinPow2 1 j)
    set A21 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 1 i) (joinPow2 0 j)
    set A22 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 1 i) (joinPow2 1 j)
    set B11 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 0 i) (joinPow2 0 j)
    set B12 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 0 i) (joinPow2 1 j)
    set B21 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 1 i) (joinPow2 0 j)
    set B22 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 1 i) (joinPow2 1 j)
    set comb := strassenLinearComb m base A11 A12 A21 A22 B11 B12 B21 B22
    set bProd := base + comb.1.length
    set leftArg := strassenLeftArg A11 A22 comb.2
    set rightArg := strassenRightArg B11 B22 comb.2
    set prods := strassenSevenProds m (emitStrassen k) bProd leftArg rightArg
    set bAsm := bProd + prods.1.length
    set asm := strassenAssemble m bAsm prods.2
    simp only [List.length_append]
    have h4 : m * m = 4 ^ k := by dsimp only [m]; rw [← mul_pow]; norm_num
    have hcomb : comb.1.length ≤ 10 * (m * m) :=
      strassenLinearComb_length_le m base A11 A12 A21 A22 B11 B12 B21 B22
    have hmul_bound : ∀ b X Y, (emitStrassen k b X Y).1.length ≤ 7 * 7 ^ k - 6 * 4 ^ k := by
      intro b X Y; have := ih b X Y; omega
    have hprods : prods.1.length ≤ 7 * (7 * 7 ^ k - 6 * 4 ^ k) :=
      strassenSevenProds_length_le m (emitStrassen k)
        (7 * 7 ^ k - 6 * 4 ^ k) hmul_bound bProd leftArg rightArg
    have hasm : asm.1.length ≤ 8 * (m * m) := strassenAssemble_length_le m bAsm prods.2
    have h64 : 6 * 4 ^ k ≤ 7 * 7 ^ k := by
      have : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by norm_num) k
      omega
    rw [pow_succ 7, pow_succ 4]
    omega

private theorem strassenLinearComb_spec (m base : ℕ) (w : ℕ → ℝ)
    (A11 A12 A21 A22 B11 B12 B21 B22 : Fin m → Fin m → ℕ)
    (MA11 MA12 MA21 MA22 MB11 MB12 MB21 MB22 : Matrix (Fin m) (Fin m) ℝ)
    (hAlt11 : ∀ i j, A11 i j < base) (hAlt12 : ∀ i j, A12 i j < base)
    (hAlt21 : ∀ i j, A21 i j < base) (hAlt22 : ∀ i j, A22 i j < base)
    (hBlt11 : ∀ i j, B11 i j < base) (hBlt12 : ∀ i j, B12 i j < base)
    (hBlt21 : ∀ i j, B21 i j < base) (hBlt22 : ∀ i j, B22 i j < base)
    (hA11 : ∀ i j, w (A11 i j) = MA11 i j) (hA12 : ∀ i j, w (A12 i j) = MA12 i j)
    (hA21 : ∀ i j, w (A21 i j) = MA21 i j) (hA22 : ∀ i j, w (A22 i j) = MA22 i j)
    (hB11 : ∀ i j, w (B11 i j) = MB11 i j) (hB12 : ∀ i j, w (B12 i j) = MB12 i j)
    (hB21 : ∀ i j, w (B21 i j) = MB21 i j) (hB22 : ∀ i j, w (B22 i j) = MB22 i j) :
    let res := strassenLinearComb m base A11 A12 A21 A22 B11 B12 B21 B22
    let w' := runArithOps base res.1 w
    let target : Fin 10 → Matrix (Fin m) (Fin m) ℝ
      | ⟨0, _⟩ => MA11 + MA22
      | ⟨1, _⟩ => MB11 + MB22
      | ⟨2, _⟩ => MA21 + MA22
      | ⟨3, _⟩ => MB12 - MB22
      | ⟨4, _⟩ => MB21 - MB11
      | ⟨5, _⟩ => MA11 + MA12
      | ⟨6, _⟩ => MA21 - MA11
      | ⟨7, _⟩ => MB11 + MB12
      | ⟨8, _⟩ => MA12 - MA22
      | ⟨9, _⟩ => MB21 + MB22
    (∀ idx i j, res.2 idx i j < base + res.1.length) ∧
    (∀ idx i j, w' (res.2 idx i j) = target idx i j) := by
  dsimp only [strassenLinearComb]
  set s0 := emitMatBinOp m true A11 A22 base
  set b1 := base + s0.1.length
  set w1 := runArithOps base s0.1 w
  set s1 := emitMatBinOp m true B11 B22 b1
  set b2 := b1 + s1.1.length
  set w2 := runArithOps b1 s1.1 w1
  set s2 := emitMatBinOp m true A21 A22 b2
  set b3 := b2 + s2.1.length
  set w3 := runArithOps b2 s2.1 w2
  set s3 := emitMatBinOp m false B12 B22 b3
  set b4 := b3 + s3.1.length
  set w4 := runArithOps b3 s3.1 w3
  set s4 := emitMatBinOp m false B21 B11 b4
  set b5 := b4 + s4.1.length
  set w5 := runArithOps b4 s4.1 w4
  set s5 := emitMatBinOp m true A11 A12 b5
  set b6 := b5 + s5.1.length
  set w6 := runArithOps b5 s5.1 w5
  set s6 := emitMatBinOp m false A21 A11 b6
  set b7 := b6 + s6.1.length
  set w7 := runArithOps b6 s6.1 w6
  set s7 := emitMatBinOp m true B11 B12 b7
  set b8 := b7 + s7.1.length
  set w8 := runArithOps b7 s7.1 w7
  set s8 := emitMatBinOp m false A12 A22 b8
  set b9 := b8 + s8.1.length
  set w9 := runArithOps b8 s8.1 w8
  set s9 := emitMatBinOp m true B21 B22 b9
  set w10 := runArithOps b9 s9.1 w9
  have hpres : ∀ idx < base, w1 idx = w idx ∧ w2 idx = w idx ∧ w3 idx = w idx ∧ w4 idx = w idx ∧
      w5 idx = w idx ∧ w6 idx = w idx ∧ w7 idx = w idx ∧ w8 idx = w idx ∧ w9 idx = w idx := by
    intro idx hlt
    have e1 : w1 idx = w idx := runArithOps_lt base s0.1 w hlt
    have e2 : w2 idx = w idx := (runArithOps_lt b1 s1.1 w1 (by omega)).trans e1
    have e3 : w3 idx = w idx := (runArithOps_lt b2 s2.1 w2 (by omega)).trans e2
    have e4 : w4 idx = w idx := (runArithOps_lt b3 s3.1 w3 (by omega)).trans e3
    have e5 : w5 idx = w idx := (runArithOps_lt b4 s4.1 w4 (by omega)).trans e4
    have e6 : w6 idx = w idx := (runArithOps_lt b5 s5.1 w5 (by omega)).trans e5
    have e7 : w7 idx = w idx := (runArithOps_lt b6 s6.1 w6 (by omega)).trans e6
    have e8 : w8 idx = w idx := (runArithOps_lt b7 s7.1 w7 (by omega)).trans e7
    have e9 : w9 idx = w idx := (runArithOps_lt b8 s8.1 w8 (by omega)).trans e8
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  have hs0 := emitMatBinOp_spec m true A11 A22 base w MA11 MA22 hA11 hA22 hAlt11 hAlt22
  have hs1 := emitMatBinOp_spec m true B11 B22 b1 w1 MB11 MB22
    (fun i j ↦ (hpres _ (hBlt11 i j)).1.trans (hB11 i j))
    (fun i j ↦ (hpres _ (hBlt22 i j)).1.trans (hB22 i j))
    (fun i j ↦ by have := hBlt11 i j; omega) (fun i j ↦ by have := hBlt22 i j; omega)
  have hs2 := emitMatBinOp_spec m true A21 A22 b2 w2 MA21 MA22
    (fun i j ↦ (hpres _ (hAlt21 i j)).2.1.trans (hA21 i j))
    (fun i j ↦ (hpres _ (hAlt22 i j)).2.1.trans (hA22 i j))
    (fun i j ↦ by have := hAlt21 i j; omega) (fun i j ↦ by have := hAlt22 i j; omega)
  have hs3 := emitMatBinOp_spec m false B12 B22 b3 w3 MB12 MB22
    (fun i j ↦ (hpres _ (hBlt12 i j)).2.2.1.trans (hB12 i j))
    (fun i j ↦ (hpres _ (hBlt22 i j)).2.2.1.trans (hB22 i j))
    (fun i j ↦ by have := hBlt12 i j; omega) (fun i j ↦ by have := hBlt22 i j; omega)
  have hs4 := emitMatBinOp_spec m false B21 B11 b4 w4 MB21 MB11
    (fun i j ↦ (hpres _ (hBlt21 i j)).2.2.2.1.trans (hB21 i j))
    (fun i j ↦ (hpres _ (hBlt11 i j)).2.2.2.1.trans (hB11 i j))
    (fun i j ↦ by have := hBlt21 i j; omega) (fun i j ↦ by have := hBlt11 i j; omega)
  have hs5 := emitMatBinOp_spec m true A11 A12 b5 w5 MA11 MA12
    (fun i j ↦ (hpres _ (hAlt11 i j)).2.2.2.2.1.trans (hA11 i j))
    (fun i j ↦ (hpres _ (hAlt12 i j)).2.2.2.2.1.trans (hA12 i j))
    (fun i j ↦ by have := hAlt11 i j; omega) (fun i j ↦ by have := hAlt12 i j; omega)
  have hs6 := emitMatBinOp_spec m false A21 A11 b6 w6 MA21 MA11
    (fun i j ↦ (hpres _ (hAlt21 i j)).2.2.2.2.2.1.trans (hA21 i j))
    (fun i j ↦ (hpres _ (hAlt11 i j)).2.2.2.2.2.1.trans (hA11 i j))
    (fun i j ↦ by have := hAlt21 i j; omega) (fun i j ↦ by have := hAlt11 i j; omega)
  have hs7 := emitMatBinOp_spec m true B11 B12 b7 w7 MB11 MB12
    (fun i j ↦ (hpres _ (hBlt11 i j)).2.2.2.2.2.2.1.trans (hB11 i j))
    (fun i j ↦ (hpres _ (hBlt12 i j)).2.2.2.2.2.2.1.trans (hB12 i j))
    (fun i j ↦ by have := hBlt11 i j; omega) (fun i j ↦ by have := hBlt12 i j; omega)
  have hs8 := emitMatBinOp_spec m false A12 A22 b8 w8 MA12 MA22
    (fun i j ↦ (hpres _ (hAlt12 i j)).2.2.2.2.2.2.2.1.trans (hA12 i j))
    (fun i j ↦ (hpres _ (hAlt22 i j)).2.2.2.2.2.2.2.1.trans (hA22 i j))
    (fun i j ↦ by have := hAlt12 i j; omega) (fun i j ↦ by have := hAlt22 i j; omega)
  have hs9 := emitMatBinOp_spec m true B21 B22 b9 w9 MB21 MB22
    (fun i j ↦ (hpres _ (hBlt21 i j)).2.2.2.2.2.2.2.2.trans (hB21 i j))
    (fun i j ↦ (hpres _ (hBlt22 i j)).2.2.2.2.2.2.2.2.trans (hB22 i j))
    (fun i j ↦ by have := hBlt21 i j; omega) (fun i j ↦ by have := hBlt22 i j; omega)
  have hrun : runArithOps base
      (s0.1 ++ s1.1 ++ s2.1 ++ s3.1 ++ s4.1 ++ s5.1 ++ s6.1 ++ s7.1 ++ s8.1 ++ s9.1) w = w10 := by
    simp only [runArithOps_append, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, b9, b8, b7, b6, b5, b4,
      b3, b2, b1, List.length_append, Nat.add_assoc]
  have htail9 : ∀ idx < b9, w10 idx = w9 idx := fun idx h ↦ runArithOps_lt b9 s9.1 w9 h
  have htail8 : ∀ idx < b8, w10 idx = w8 idx := fun idx h ↦
    (htail9 idx (by omega)).trans (runArithOps_lt b8 s8.1 w8 h)
  have htail7 : ∀ idx < b7, w10 idx = w7 idx := fun idx h ↦
    (htail8 idx (by omega)).trans (runArithOps_lt b7 s7.1 w7 h)
  have htail6 : ∀ idx < b6, w10 idx = w6 idx := fun idx h ↦
    (htail7 idx (by omega)).trans (runArithOps_lt b6 s6.1 w6 h)
  have htail5 : ∀ idx < b5, w10 idx = w5 idx := fun idx h ↦
    (htail6 idx (by omega)).trans (runArithOps_lt b5 s5.1 w5 h)
  have htail4 : ∀ idx < b4, w10 idx = w4 idx := fun idx h ↦
    (htail5 idx (by omega)).trans (runArithOps_lt b4 s4.1 w4 h)
  have htail3 : ∀ idx < b3, w10 idx = w3 idx := fun idx h ↦
    (htail4 idx (by omega)).trans (runArithOps_lt b3 s3.1 w3 h)
  have htail2 : ∀ idx < b2, w10 idx = w2 idx := fun idx h ↦
    (htail3 idx (by omega)).trans (runArithOps_lt b2 s2.1 w2 h)
  have htail1 : ∀ idx < b1, w10 idx = w1 idx := fun idx h ↦
    (htail2 idx (by omega)).trans (runArithOps_lt b1 s1.1 w1 h)
  constructor
  · intro idx i j
    simp only [List.length_append]
    fin_cases idx <;> dsimp only
    · have h : s0.2 i j < base + s0.1.length := hs0.1 i j; omega
    · have h : s1.2 i j < b1 + s1.1.length := hs1.1 i j; omega
    · have h : s2.2 i j < b2 + s2.1.length := hs2.1 i j; omega
    · have h : s3.2 i j < b3 + s3.1.length := hs3.1 i j; omega
    · have h : s4.2 i j < b4 + s4.1.length := hs4.1 i j; omega
    · have h : s5.2 i j < b5 + s5.1.length := hs5.1 i j; omega
    · have h : s6.2 i j < b6 + s6.1.length := hs6.1 i j; omega
    · have h : s7.2 i j < b7 + s7.1.length := hs7.1 i j; omega
    · have h : s8.2 i j < b8 + s8.1.length := hs8.1 i j; omega
    · have h : s9.2 i j < b9 + s9.1.length := hs9.1 i j; omega
  · intro idx i j
    rw [hrun]
    fin_cases idx
    · rw [htail1 _ (hs0.1 i j)]; simpa [w1] using hs0.2 i j
    · rw [htail2 _ (hs1.1 i j)]; simpa [w2] using hs1.2 i j
    · rw [htail3 _ (hs2.1 i j)]; simpa [w3] using hs2.2 i j
    · rw [htail4 _ (hs3.1 i j)]; simpa [w4] using hs3.2 i j
    · rw [htail5 _ (hs4.1 i j)]; simpa [w5] using hs4.2 i j
    · rw [htail6 _ (hs5.1 i j)]; simpa [w6] using hs5.2 i j
    · rw [htail7 _ (hs6.1 i j)]; simpa [w7] using hs6.2 i j
    · rw [htail8 _ (hs7.1 i j)]; simpa [w8] using hs7.2 i j
    · rw [htail9 _ (hs8.1 i j)]; simpa [w9] using hs8.2 i j
    · simpa [w10] using hs9.2 i j

private theorem strassenSevenProds_spec (m : ℕ)
    (mulRec : ℕ → (Fin m → Fin m → ℕ) → (Fin m → Fin m → ℕ) →
      List ArithOp × (Fin m → Fin m → ℕ))
    (hmul : ∀ (b : ℕ) (wX wY : Fin m → Fin m → ℕ) (w : ℕ → ℝ) (X Y : Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, wX i j < b) → (∀ i j, wY i j < b) →
      (∀ i j, w (wX i j) = X i j) → (∀ i j, w (wY i j) = Y i j) →
      (∀ i j, (mulRec b wX wY).2 i j < b + (mulRec b wX wY).1.length) ∧
      (∀ i j, runArithOps b (mulRec b wX wY).1 w ((mulRec b wX wY).2 i j) = (X * Y) i j))
    (base : ℕ) (w : ℕ → ℝ) (L R : Fin 7 → Fin m → Fin m → ℕ)
    (ML MR : Fin 7 → Matrix (Fin m) (Fin m) ℝ)
    (hLlt : ∀ idx i j, L idx i j < base) (hRlt : ∀ idx i j, R idx i j < base)
    (hL : ∀ idx i j, w (L idx i j) = ML idx i j) (hR : ∀ idx i j, w (R idx i j) = MR idx i j) :
    let res := strassenSevenProds m mulRec base L R
    (∀ idx i j, res.2 idx i j < base + res.1.length) ∧
    (∀ idx i j, runArithOps base res.1 w (res.2 idx i j) = (ML idx * MR idx) i j) := by
  dsimp only [strassenSevenProds]
  set p0 := mulRec base (L 0) (R 0)
  set b1 := base + p0.1.length
  set w1 := runArithOps base p0.1 w
  set p1 := mulRec b1 (L 1) (R 1)
  set b2 := b1 + p1.1.length
  set w2 := runArithOps b1 p1.1 w1
  set p2 := mulRec b2 (L 2) (R 2)
  set b3 := b2 + p2.1.length
  set w3 := runArithOps b2 p2.1 w2
  set p3 := mulRec b3 (L 3) (R 3)
  set b4 := b3 + p3.1.length
  set w4 := runArithOps b3 p3.1 w3
  set p4 := mulRec b4 (L 4) (R 4)
  set b5 := b4 + p4.1.length
  set w5 := runArithOps b4 p4.1 w4
  set p5 := mulRec b5 (L 5) (R 5)
  set b6 := b5 + p5.1.length
  set w6 := runArithOps b5 p5.1 w5
  set p6 := mulRec b6 (L 6) (R 6)
  set w7 := runArithOps b6 p6.1 w6
  have hpres : ∀ idx < base, w1 idx = w idx ∧ w2 idx = w idx ∧ w3 idx = w idx ∧ w4 idx = w idx ∧
      w5 idx = w idx ∧ w6 idx = w idx := by
    intro idx hlt
    have e1 : w1 idx = w idx := runArithOps_lt base p0.1 w hlt
    have e2 : w2 idx = w idx := (runArithOps_lt b1 p1.1 w1 (by omega)).trans e1
    have e3 : w3 idx = w idx := (runArithOps_lt b2 p2.1 w2 (by omega)).trans e2
    have e4 : w4 idx = w idx := (runArithOps_lt b3 p3.1 w3 (by omega)).trans e3
    have e5 : w5 idx = w idx := (runArithOps_lt b4 p4.1 w4 (by omega)).trans e4
    have e6 : w6 idx = w idx := (runArithOps_lt b5 p5.1 w5 (by omega)).trans e5
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  have hp0 := hmul base (L 0) (R 0) w (ML 0) (MR 0) (hLlt 0) (hRlt 0) (hL 0) (hR 0)
  have hp1 := hmul b1 (L 1) (R 1) w1 (ML 1) (MR 1)
    (fun i j ↦ by have := hLlt 1 i j; omega) (fun i j ↦ by have := hRlt 1 i j; omega)
    (fun i j ↦ (hpres _ (hLlt 1 i j)).1.trans (hL 1 i j))
    (fun i j ↦ (hpres _ (hRlt 1 i j)).1.trans (hR 1 i j))
  have hp2 := hmul b2 (L 2) (R 2) w2 (ML 2) (MR 2)
    (fun i j ↦ by have := hLlt 2 i j; omega) (fun i j ↦ by have := hRlt 2 i j; omega)
    (fun i j ↦ (hpres _ (hLlt 2 i j)).2.1.trans (hL 2 i j))
    (fun i j ↦ (hpres _ (hRlt 2 i j)).2.1.trans (hR 2 i j))
  have hp3 := hmul b3 (L 3) (R 3) w3 (ML 3) (MR 3)
    (fun i j ↦ by have := hLlt 3 i j; omega) (fun i j ↦ by have := hRlt 3 i j; omega)
    (fun i j ↦ (hpres _ (hLlt 3 i j)).2.2.1.trans (hL 3 i j))
    (fun i j ↦ (hpres _ (hRlt 3 i j)).2.2.1.trans (hR 3 i j))
  have hp4 := hmul b4 (L 4) (R 4) w4 (ML 4) (MR 4)
    (fun i j ↦ by have := hLlt 4 i j; omega) (fun i j ↦ by have := hRlt 4 i j; omega)
    (fun i j ↦ (hpres _ (hLlt 4 i j)).2.2.2.1.trans (hL 4 i j))
    (fun i j ↦ (hpres _ (hRlt 4 i j)).2.2.2.1.trans (hR 4 i j))
  have hp5 := hmul b5 (L 5) (R 5) w5 (ML 5) (MR 5)
    (fun i j ↦ by have := hLlt 5 i j; omega) (fun i j ↦ by have := hRlt 5 i j; omega)
    (fun i j ↦ (hpres _ (hLlt 5 i j)).2.2.2.2.1.trans (hL 5 i j))
    (fun i j ↦ (hpres _ (hRlt 5 i j)).2.2.2.2.1.trans (hR 5 i j))
  have hp6 := hmul b6 (L 6) (R 6) w6 (ML 6) (MR 6)
    (fun i j ↦ by have := hLlt 6 i j; omega) (fun i j ↦ by have := hRlt 6 i j; omega)
    (fun i j ↦ (hpres _ (hLlt 6 i j)).2.2.2.2.2.trans (hL 6 i j))
    (fun i j ↦ (hpres _ (hRlt 6 i j)).2.2.2.2.2.trans (hR 6 i j))
  have hrun : runArithOps base (p0.1 ++ p1.1 ++ p2.1 ++ p3.1 ++ p4.1 ++ p5.1 ++ p6.1) w = w7 := by
    simp only [runArithOps_append, w7, w6, w5, w4, w3, w2, w1, b6, b5, b4, b3, b2, b1,
      List.length_append, Nat.add_assoc]
  have htail6 : ∀ idx < b6, w7 idx = w6 idx := fun idx h ↦ runArithOps_lt b6 p6.1 w6 h
  have htail5 : ∀ idx < b5, w7 idx = w5 idx := fun idx h ↦
    (htail6 idx (by omega)).trans (runArithOps_lt b5 p5.1 w5 h)
  have htail4 : ∀ idx < b4, w7 idx = w4 idx := fun idx h ↦
    (htail5 idx (by omega)).trans (runArithOps_lt b4 p4.1 w4 h)
  have htail3 : ∀ idx < b3, w7 idx = w3 idx := fun idx h ↦
    (htail4 idx (by omega)).trans (runArithOps_lt b3 p3.1 w3 h)
  have htail2 : ∀ idx < b2, w7 idx = w2 idx := fun idx h ↦
    (htail3 idx (by omega)).trans (runArithOps_lt b2 p2.1 w2 h)
  have htail1 : ∀ idx < b1, w7 idx = w1 idx := fun idx h ↦
    (htail2 idx (by omega)).trans (runArithOps_lt b1 p1.1 w1 h)
  constructor
  · intro idx i j
    simp only [List.length_append]
    fin_cases idx <;> dsimp only
    · have h : p0.2 i j < base + p0.1.length := hp0.1 i j; omega
    · have h : p1.2 i j < b1 + p1.1.length := hp1.1 i j; omega
    · have h : p2.2 i j < b2 + p2.1.length := hp2.1 i j; omega
    · have h : p3.2 i j < b3 + p3.1.length := hp3.1 i j; omega
    · have h : p4.2 i j < b4 + p4.1.length := hp4.1 i j; omega
    · have h : p5.2 i j < b5 + p5.1.length := hp5.1 i j; omega
    · have h : p6.2 i j < b6 + p6.1.length := hp6.1 i j; omega
  · intro idx i j
    rw [hrun]
    fin_cases idx
    · rw [htail1 _ (hp0.1 i j)]; exact hp0.2 i j
    · rw [htail2 _ (hp1.1 i j)]; exact hp1.2 i j
    · rw [htail3 _ (hp2.1 i j)]; exact hp2.2 i j
    · rw [htail4 _ (hp3.1 i j)]; exact hp3.2 i j
    · rw [htail5 _ (hp4.1 i j)]; exact hp4.2 i j
    · rw [htail6 _ (hp5.1 i j)]; exact hp5.2 i j
    · exact hp6.2 i j

private theorem strassenAssemble_spec (m base : ℕ) (w : ℕ → ℝ) (P : Fin 7 → Fin m → Fin m → ℕ)
    (M : Fin 7 → Matrix (Fin m) (Fin m) ℝ)
    (hPlt : ∀ idx i j, P idx i j < base) (hP : ∀ idx i j, w (P idx i j) = M idx i j) :
    let res := strassenAssemble m base P
    let target : Fin 2 → Fin 2 → Matrix (Fin m) (Fin m) ℝ := fun bi bj ↦
      match bi.val, bj.val with
      | 0, 0 => M 0 + M 3 - M 4 + M 6
      | 0, _ => M 2 + M 4
      | _, 0 => M 1 + M 3
      | _, _ => M 0 - M 1 + M 2 + M 5
    (∀ bi bj i j, res.2 bi bj i j < base + res.1.length) ∧
    (∀ bi bj i j, runArithOps base res.1 w (res.2 bi bj i j) = target bi bj i j) := by
  dsimp only [strassenAssemble]
  set t1 := emitMatBinOp m true (P 0) (P 3) base
  set bt1 := base + t1.1.length
  set wt1 := runArithOps base t1.1 w
  set t2 := emitMatBinOp m false t1.2 (P 4) bt1
  set bt2 := bt1 + t2.1.length
  set wt2 := runArithOps bt1 t2.1 wt1
  set c11 := emitMatBinOp m true t2.2 (P 6) bt2
  set bc11 := bt2 + c11.1.length
  set wc11 := runArithOps bt2 c11.1 wt2
  set c12 := emitMatBinOp m true (P 2) (P 4) bc11
  set bc12 := bc11 + c12.1.length
  set wc12 := runArithOps bc11 c12.1 wc11
  set c21 := emitMatBinOp m true (P 1) (P 3) bc12
  set bc21 := bc12 + c21.1.length
  set wc21 := runArithOps bc12 c21.1 wc12
  set t3 := emitMatBinOp m false (P 0) (P 1) bc21
  set bt3 := bc21 + t3.1.length
  set wt3 := runArithOps bc21 t3.1 wc21
  set t4 := emitMatBinOp m true t3.2 (P 2) bt3
  set bt4 := bt3 + t4.1.length
  set wt4 := runArithOps bt3 t4.1 wt3
  set c22 := emitMatBinOp m true t4.2 (P 5) bt4
  set wc22 := runArithOps bt4 c22.1 wt4
  have hpres : ∀ idx < base, wt1 idx = w idx ∧ wt2 idx = w idx ∧ wc11 idx = w idx ∧
      wc12 idx = w idx ∧ wc21 idx = w idx ∧ wt3 idx = w idx ∧ wt4 idx = w idx := by
    intro idx hlt
    have e1 : wt1 idx = w idx := runArithOps_lt base t1.1 w hlt
    have e2 : wt2 idx = w idx := (runArithOps_lt bt1 t2.1 wt1 (by omega)).trans e1
    have e3 : wc11 idx = w idx := (runArithOps_lt bt2 c11.1 wt2 (by omega)).trans e2
    have e4 : wc12 idx = w idx := (runArithOps_lt bc11 c12.1 wc11 (by omega)).trans e3
    have e5 : wc21 idx = w idx := (runArithOps_lt bc12 c21.1 wc12 (by omega)).trans e4
    have e6 : wt3 idx = w idx := (runArithOps_lt bc21 t3.1 wc21 (by omega)).trans e5
    have e7 : wt4 idx = w idx := (runArithOps_lt bt3 t4.1 wt3 (by omega)).trans e6
    exact ⟨e1, e2, e3, e4, e5, e6, e7⟩
  have ht1 := emitMatBinOp_spec m true (P 0) (P 3) base w (M 0) (M 3)
    (hP 0) (hP 3) (hPlt 0) (hPlt 3)
  have ht2 := emitMatBinOp_spec m false t1.2 (P 4) bt1 wt1 (M 0 + M 3) (M 4)
    (fun i j ↦ by simpa [wt1] using ht1.2 i j)
    (fun i j ↦ (hpres _ (hPlt 4 i j)).1.trans (hP 4 i j))
    (fun i j ↦ ht1.1 i j) (fun i j ↦ by have := hPlt 4 i j; omega)
  have hc11 := emitMatBinOp_spec m true t2.2 (P 6) bt2 wt2 (M 0 + M 3 - M 4) (M 6)
    (fun i j ↦ by simpa [wt2] using ht2.2 i j)
    (fun i j ↦ (hpres _ (hPlt 6 i j)).2.1.trans (hP 6 i j))
    (fun i j ↦ ht2.1 i j) (fun i j ↦ by have := hPlt 6 i j; omega)
  have hc12 := emitMatBinOp_spec m true (P 2) (P 4) bc11 wc11 (M 2) (M 4)
    (fun i j ↦ (hpres _ (hPlt 2 i j)).2.2.1.trans (hP 2 i j))
    (fun i j ↦ (hpres _ (hPlt 4 i j)).2.2.1.trans (hP 4 i j))
    (fun i j ↦ by have := hPlt 2 i j; omega) (fun i j ↦ by have := hPlt 4 i j; omega)
  have hc21 := emitMatBinOp_spec m true (P 1) (P 3) bc12 wc12 (M 1) (M 3)
    (fun i j ↦ (hpres _ (hPlt 1 i j)).2.2.2.1.trans (hP 1 i j))
    (fun i j ↦ (hpres _ (hPlt 3 i j)).2.2.2.1.trans (hP 3 i j))
    (fun i j ↦ by have := hPlt 1 i j; omega) (fun i j ↦ by have := hPlt 3 i j; omega)
  have ht3 := emitMatBinOp_spec m false (P 0) (P 1) bc21 wc21 (M 0) (M 1)
    (fun i j ↦ (hpres _ (hPlt 0 i j)).2.2.2.2.1.trans (hP 0 i j))
    (fun i j ↦ (hpres _ (hPlt 1 i j)).2.2.2.2.1.trans (hP 1 i j))
    (fun i j ↦ by have := hPlt 0 i j; omega) (fun i j ↦ by have := hPlt 1 i j; omega)
  have ht4 := emitMatBinOp_spec m true t3.2 (P 2) bt3 wt3 (M 0 - M 1) (M 2)
    (fun i j ↦ by simpa [wt3] using ht3.2 i j)
    (fun i j ↦ (hpres _ (hPlt 2 i j)).2.2.2.2.2.1.trans (hP 2 i j))
    (fun i j ↦ ht3.1 i j) (fun i j ↦ by have := hPlt 2 i j; omega)
  have hc22 := emitMatBinOp_spec m true t4.2 (P 5) bt4 wt4 (M 0 - M 1 + M 2) (M 5)
    (fun i j ↦ by simpa [wt4] using ht4.2 i j)
    (fun i j ↦ (hpres _ (hPlt 5 i j)).2.2.2.2.2.2.trans (hP 5 i j))
    (fun i j ↦ ht4.1 i j) (fun i j ↦ by have := hPlt 5 i j; omega)
  have hrun : runArithOps base
      (t1.1 ++ t2.1 ++ c11.1 ++ c12.1 ++ c21.1 ++ t3.1 ++ t4.1 ++ c22.1) w = wc22 := by
    simp only [runArithOps_append, wc22, wt4, wt3, wc21, wc12, wc11, wt2, wt1, bt4, bt3, bc21, bc12,
      bc11, bt2, bt1, List.length_append, Nat.add_assoc]
  have htail7 : ∀ idx < bt4, wc22 idx = wt4 idx := fun idx h ↦ runArithOps_lt bt4 c22.1 wt4 h
  have htail6 : ∀ idx < bt3, wc22 idx = wt3 idx := fun idx h ↦
    (htail7 idx (by omega)).trans (runArithOps_lt bt3 t4.1 wt3 h)
  have htail5 : ∀ idx < bc21, wc22 idx = wc21 idx := fun idx h ↦
    (htail6 idx (by omega)).trans (runArithOps_lt bc21 t3.1 wc21 h)
  have htail4 : ∀ idx < bc12, wc22 idx = wc12 idx := fun idx h ↦
    (htail5 idx (by omega)).trans (runArithOps_lt bc12 c21.1 wc12 h)
  have htail3 : ∀ idx < bc11, wc22 idx = wc11 idx := fun idx h ↦
    (htail4 idx (by omega)).trans (runArithOps_lt bc11 c12.1 wc11 h)
  constructor
  · intro bi bj i j
    simp only [List.length_append]
    fin_cases bi <;> fin_cases bj <;> simp only
    · have h : c11.2 i j < bt2 + c11.1.length := hc11.1 i j; omega
    · have h : c12.2 i j < bc11 + c12.1.length := hc12.1 i j; omega
    · have h : c21.2 i j < bc12 + c21.1.length := hc21.1 i j; omega
    · have h : c22.2 i j < bt4 + c22.1.length := hc22.1 i j; omega
  · intro bi bj i j
    rw [hrun]
    fin_cases bi <;> fin_cases bj
    · change wc22 (c11.2 i j) = _; rw [htail3 _ (hc11.1 i j)]; simpa [wc11] using hc11.2 i j
    · change wc22 (c12.2 i j) = _; rw [htail4 _ (hc12.1 i j)]; simpa [wc12] using hc12.2 i j
    · change wc22 (c21.2 i j) = _; rw [htail5 _ (hc21.1 i j)]; simpa [wc21] using hc21.2 i j
    · change wc22 (c22.2 i j) = _; simpa [wc22] using hc22.2 i j

/-- Combined wire-bound and exactness theorem for `emitStrassen`. -/
theorem emitStrassen_spec (k : ℕ) :
    ∀ (base : ℕ) (wA wB : Fin (2 ^ k) → Fin (2 ^ k) → ℕ) (w : ℕ → ℝ)
      (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ),
      (∀ i j, wA i j < base) → (∀ i j, wB i j < base) →
      (∀ i j, w (wA i j) = A i j) → (∀ i j, w (wB i j) = B i j) →
      (∀ i j, (emitStrassen k base wA wB).2 i j < base + (emitStrassen k base wA wB).1.length) ∧
      (∀ i j, runArithOps base (emitStrassen k base wA wB).1 w
        ((emitStrassen k base wA wB).2 i j) = (A * B) i j) := by
  induction k with
  | zero =>
    intro base wA wB w A B _ _ hA hB
    constructor
    · intro i j; simp [emitStrassen]
    · intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi; subst hj
      simp [emitStrassen, hA, hB, Matrix.mul_apply]
  | succ k ih =>
    intro base wA wB w A B hAlt hBlt hA hB
    set m := 2 ^ k
    let qA : Fin 2 → Fin 2 → Matrix (Fin m) (Fin m) ℝ := fun bi bj ↦
      Matrix.of fun i j ↦ A (joinPow2 bi i) (joinPow2 bj j)
    let qB : Fin 2 → Fin 2 → Matrix (Fin m) (Fin m) ℝ := fun bi bj ↦
      Matrix.of fun i j ↦ B (joinPow2 bi i) (joinPow2 bj j)
    have hblk_mul : ∀ (bi bj : Fin 2) (i j : Fin m),
        (A * B) (joinPow2 bi i) (joinPow2 bj j) =
          (qA bi 0 * qB 0 bj + qA bi 1 * qB 1 bj) i j := by
      intro bi bj i j
      simp only [Matrix.add_apply, Matrix.mul_apply, qA, qB, Matrix.of_apply]
      let e : Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin m :=
        { toFun := splitPow2
          invFun := fun p ↦ joinPow2 p.1 p.2
          left_inv := joinPow2_splitPow2
          right_inv := fun ⟨b, x⟩ ↦ splitPow2_joinPow2 b x }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [e, Equiv.coe_fn_symm_mk]
    dsimp only [emitStrassen]
    set A11 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 0 i) (joinPow2 0 j)
    set A12 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 0 i) (joinPow2 1 j)
    set A21 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 1 i) (joinPow2 0 j)
    set A22 : Fin m → Fin m → ℕ := fun i j ↦ wA (joinPow2 1 i) (joinPow2 1 j)
    set B11 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 0 i) (joinPow2 0 j)
    set B12 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 0 i) (joinPow2 1 j)
    set B21 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 1 i) (joinPow2 0 j)
    set B22 : Fin m → Fin m → ℕ := fun i j ↦ wB (joinPow2 1 i) (joinPow2 1 j)
    set comb := strassenLinearComb m base A11 A12 A21 A22 B11 B12 B21 B22
    set bProd := base + comb.1.length
    set wComb := runArithOps base comb.1 w
    have hcomb := strassenLinearComb_spec m base w A11 A12 A21 A22 B11 B12 B21 B22
      (qA 0 0) (qA 0 1) (qA 1 0) (qA 1 1) (qB 0 0) (qB 0 1) (qB 1 0) (qB 1 1)
      (fun i j ↦ hAlt _ _) (fun i j ↦ hAlt _ _) (fun i j ↦ hAlt _ _) (fun i j ↦ hAlt _ _)
      (fun i j ↦ hBlt _ _) (fun i j ↦ hBlt _ _) (fun i j ↦ hBlt _ _) (fun i j ↦ hBlt _ _)
      (fun i j ↦ hA _ _) (fun i j ↦ hA _ _) (fun i j ↦ hA _ _) (fun i j ↦ hA _ _)
      (fun i j ↦ hB _ _) (fun i j ↦ hB _ _) (fun i j ↦ hB _ _) (fun i j ↦ hB _ _)
    set leftArg := strassenLeftArg A11 A22 comb.2
    set rightArg := strassenRightArg B11 B22 comb.2
    let ML : Fin 7 → Matrix (Fin m) (Fin m) ℝ
      | ⟨0, _⟩ => qA 0 0 + qA 1 1
      | ⟨1, _⟩ => qA 1 0 + qA 1 1
      | ⟨2, _⟩ => qA 0 0
      | ⟨3, _⟩ => qA 1 1
      | ⟨4, _⟩ => qA 0 0 + qA 0 1
      | ⟨5, _⟩ => qA 1 0 - qA 0 0
      | ⟨6, _⟩ => qA 0 1 - qA 1 1
    let MR : Fin 7 → Matrix (Fin m) (Fin m) ℝ
      | ⟨0, _⟩ => qB 0 0 + qB 1 1
      | ⟨1, _⟩ => qB 0 0
      | ⟨2, _⟩ => qB 0 1 - qB 1 1
      | ⟨3, _⟩ => qB 1 0 - qB 0 0
      | ⟨4, _⟩ => qB 1 1
      | ⟨5, _⟩ => qB 0 0 + qB 0 1
      | ⟨6, _⟩ => qB 1 0 + qB 1 1
    have hLlt : ∀ idx i j, leftArg idx i j < bProd := by
      intro idx i j; fin_cases idx
      · exact hcomb.1 0 i j
      · exact hcomb.1 2 i j
      · have h := hAlt (joinPow2 0 i) (joinPow2 0 j)
        dsimp only [leftArg, strassenLeftArg, A11, bProd]; omega
      · have h := hAlt (joinPow2 1 i) (joinPow2 1 j)
        dsimp only [leftArg, strassenLeftArg, A22, bProd]; omega
      · exact hcomb.1 5 i j
      · exact hcomb.1 6 i j
      · exact hcomb.1 8 i j
    have hRlt : ∀ idx i j, rightArg idx i j < bProd := by
      intro idx i j; fin_cases idx
      · exact hcomb.1 1 i j
      · have h := hBlt (joinPow2 0 i) (joinPow2 0 j)
        dsimp only [rightArg, strassenRightArg, B11, bProd]; omega
      · exact hcomb.1 3 i j
      · exact hcomb.1 4 i j
      · have h := hBlt (joinPow2 1 i) (joinPow2 1 j)
        dsimp only [rightArg, strassenRightArg, B22, bProd]; omega
      · exact hcomb.1 7 i j
      · exact hcomb.1 9 i j
    have hLval : ∀ idx i j, wComb (leftArg idx i j) = ML idx i j := by
      intro idx i j; fin_cases idx
      · exact hcomb.2 0 i j
      · exact hcomb.2 2 i j
      · exact (runArithOps_lt base comb.1 w (hAlt _ _)).trans (hA _ _)
      · exact (runArithOps_lt base comb.1 w (hAlt _ _)).trans (hA _ _)
      · exact hcomb.2 5 i j
      · exact hcomb.2 6 i j
      · exact hcomb.2 8 i j
    have hRval : ∀ idx i j, wComb (rightArg idx i j) = MR idx i j := by
      intro idx i j; fin_cases idx
      · exact hcomb.2 1 i j
      · exact (runArithOps_lt base comb.1 w (hBlt _ _)).trans (hB _ _)
      · exact hcomb.2 3 i j
      · exact hcomb.2 4 i j
      · exact (runArithOps_lt base comb.1 w (hBlt _ _)).trans (hB _ _)
      · exact hcomb.2 7 i j
      · exact hcomb.2 9 i j
    set prods := strassenSevenProds m (emitStrassen k) bProd leftArg rightArg
    set bAsm := bProd + prods.1.length
    set wProd := runArithOps bProd prods.1 wComb
    have hprods := strassenSevenProds_spec m (emitStrassen k) ih bProd wComb leftArg rightArg
      ML MR hLlt hRlt hLval hRval
    set asm := strassenAssemble m bAsm prods.2
    have hasm := strassenAssemble_spec m bAsm wProd prods.2 (fun idx ↦ ML idx * MR idx)
      hprods.1 hprods.2
    have hstr11 : ML 0 * MR 0 + ML 3 * MR 3 - ML 4 * MR 4 + ML 6 * MR 6 =
        qA 0 0 * qB 0 0 + qA 0 1 * qB 1 0 := by
      simp only [ML, MR, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hstr12 : ML 2 * MR 2 + ML 4 * MR 4 = qA 0 0 * qB 0 1 + qA 0 1 * qB 1 1 := by
      simp only [ML, MR, Matrix.add_mul, Matrix.mul_sub]; abel
    have hstr21 : ML 1 * MR 1 + ML 3 * MR 3 = qA 1 0 * qB 0 0 + qA 1 1 * qB 1 0 := by
      simp only [ML, MR, Matrix.add_mul, Matrix.mul_sub]; abel
    have hstr22 : ML 0 * MR 0 - ML 1 * MR 1 + ML 2 * MR 2 + ML 5 * MR 5 =
        qA 1 0 * qB 0 1 + qA 1 1 * qB 1 1 := by
      simp only [ML, MR, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]; abel
    constructor
    · intro i j
      simp only [List.length_append]
      have h : asm.2 (splitPow2 i).1 (splitPow2 j).1 (splitPow2 i).2 (splitPow2 j).2 <
          bAsm + asm.1.length :=
        hasm.1 (splitPow2 i).1 (splitPow2 j).1 (splitPow2 i).2 (splitPow2 j).2
      omega
    · intro i j
      rw [runArithOps_append, runArithOps_append]
      have hlen : base + (comb.1 ++ prods.1).length = bAsm := by
        simp only [List.length_append, bAsm, bProd]; omega
      rw [hlen]
      have hval := hasm.2 (splitPow2 i).1 (splitPow2 j).1 (splitPow2 i).2 (splitPow2 j).2
      change runArithOps bAsm asm.1 wProd
        (asm.2 (splitPow2 i).1 (splitPow2 j).1 (splitPow2 i).2 (splitPow2 j).2) = _ at hval
      rw [hval]
      conv_rhs => rw [← joinPow2_splitPow2 i, ← joinPow2_splitPow2 j]
      rw [hblk_mul]
      dsimp only
      generalize (splitPow2 i).1 = bi
      generalize (splitPow2 j).1 = bj
      fin_cases bi <;> fin_cases bj
      · exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M _ _) hstr11
      · exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M _ _) hstr12
      · exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M _ _) hstr21
      · exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M _ _) hstr22

/-- Verified Strassen `d × d` square matrix multiplication algorithm with
`O(d ^ matMulExponent)` field operations (`matMulExponent = log 7 / log 2`). -/
theorem strassen_square_matmul :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ alg : MatMulAlgorithm d d d,
        (alg.prog.numOps : ℝ) ≤ C * (d : ℝ) ^ matMulExponent := by
  classical
  refine ⟨50, by positivity, fun d hd ↦ ?_⟩
  have hex : ∃ k : ℕ, d ≤ 2 ^ k := ⟨d, le_of_lt Nat.lt_two_pow_self⟩
  let k := Nat.find hex
  have hk : d ≤ 2 ^ k := Nat.find_spec hex
  let base0 := d * d + d * d
  let zeroWire := base0
  let wA : Fin (2 ^ k) → Fin (2 ^ k) → ℕ := fun i j ↦
    if h : i.val < d ∧ j.val < d then
      leftMatWire (m := d) (k := d) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else zeroWire
  let wB : Fin (2 ^ k) → Fin (2 ^ k) → ℕ := fun i j ↦
    if h : i.val < d ∧ j.val < d then
      rightMatWire (m := d) (k := d) (t := d) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
    else zeroWire
  let str := emitStrassen k (base0 + 1) wA wB
  let alg : MatMulAlgorithm d d d :=
    { prog := ⟨ArithOp.const 0 :: str.1, fun idx ↦
        let p := finProdFinEquiv.symm idx
        str.2 ⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt hk⟩
          ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt hk⟩⟩
      correct := fun A B ↦ by
        let Apad : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
          Matrix.of fun i j ↦
            if h : i.val < d ∧ j.val < d then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0
        let Bpad : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
          Matrix.of fun i j ↦
            if h : i.val < d ∧ j.val < d then B ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0
        let w0 := Function.update (initWires (encodeMatPair A B)) base0 0
        have hw0_zero : w0 zeroWire = 0 := Function.update_self base0 0 _
        have hspec := emitStrassen_spec k (base0 + 1) wA wB w0 Apad Bpad
          (fun i j ↦ by
            dsimp only [wA]; split_ifs with h
            · exact Nat.lt_succ_of_lt
                (Nat.lt_of_lt_of_le (leftMatWire_lt ⟨i.val, h.1⟩ ⟨j.val, h.2⟩)
                  (Nat.le_add_right _ _))
            · omega)
          (fun i j ↦ by
            dsimp only [wB]; split_ifs with h
            · exact Nat.lt_succ_of_lt (rightMatWire_lt (m := d) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩)
            · omega)
          (fun i j ↦ by
            dsimp only [wA, Apad, Matrix.of_apply]; split_ifs with h
            · have hlt : leftMatWire (m := d) (k := d) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ < base0 :=
                Nat.lt_of_lt_of_le (leftMatWire_lt ⟨i.val, h.1⟩ ⟨j.val, h.2⟩)
                  (Nat.le_add_right _ _)
              dsimp only [w0]
              rw [Function.update_of_ne (Nat.ne_of_lt hlt), initWires_encodeMatPair_left]
            · exact hw0_zero)
          (fun i j ↦ by
            dsimp only [wB, Bpad, Matrix.of_apply]; split_ifs with h
            · have hlt : rightMatWire (m := d) (k := d) (t := d) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ <
                  base0 := rightMatWire_lt (m := d) ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
              dsimp only [w0]
              rw [Function.update_of_ne (Nat.ne_of_lt hlt), initWires_encodeMatPair_right]
            · exact hw0_zero)
        ext i j
        simp only [decodeMat_apply, ArithProgram.eval_apply, Equiv.symm_apply_apply,
          runArithOps_cons, evalArithOp_const]
        rw [hspec.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
          Matrix.mul_apply, Matrix.mul_apply]
        symm
        refine Fintype.sum_of_injective
          (fun r : Fin d ↦ (⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ : Fin (2 ^ k)))
          (fun r₁ r₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) _ _ ?_ ?_
        · intro r hr
          simp only [Apad, Bpad, Matrix.of_apply, i.isLt, j.isLt, true_and, and_true]
          split_ifs with h
          · exact (hr ⟨⟨r.val, h⟩, Fin.ext rfl⟩).elim
          · ring
        · intro r
          simp only [Apad, Bpad, Matrix.of_apply, i.isLt, j.isLt, r.isLt, and_true,
            ↓reduceDIte, Fin.eta] }
  refine ⟨alg, ?_⟩
  have hlen : alg.prog.numOps ≤ 1 + 7 * 7 ^ k := by
    have h := emitStrassen_length_le k (base0 + 1) wA wB
    simp only [alg, ArithProgram.numOps_mk, List.length_cons]
    dsimp only [str]
    omega
  have h7_eq : (7 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ matMulExponent := by
    have h2 : (2 : ℝ) ^ matMulExponent = 7 := by
      unfold matMulExponent
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
        Real.exp_log (by norm_num)]
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ),
      Real.rpow_mul (by norm_num), h2, Real.rpow_natCast]
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * (d : ℝ) := by
    by_cases hk0 : k = 0
    · rw [hk0]; norm_num; exact_mod_cast (by omega : 1 ≤ 2 * d)
    · have hprev : 2 ^ (k - 1) < d := by
        by_contra hle; push Not at hle
        exact Nat.find_min hex (m := k - 1) (by omega) hle
      have h1 : 2 ^ k ≤ 2 * d := by
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, mul_comm]
        omega
      exact_mod_cast h1
  have h7k_le : (7 : ℝ) ^ k ≤ 7 * (d : ℝ) ^ matMulExponent := by
    have h2w : (2 : ℝ) ^ matMulExponent = 7 := by
      unfold matMulExponent
      rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
        Real.exp_log (by norm_num)]
    calc (7 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ matMulExponent := h7_eq
      _ ≤ (2 * (d : ℝ)) ^ matMulExponent :=
          Real.rpow_le_rpow (by positivity) h2k_le (by linarith [two_lt_matMulExponent])
      _ = (2 : ℝ) ^ matMulExponent * (d : ℝ) ^ matMulExponent :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg d)
      _ = 7 * (d : ℝ) ^ matMulExponent := by rw [h2w]
  have hd_pow : (1 : ℝ) ≤ (d : ℝ) ^ matMulExponent :=
    Real.one_le_rpow (by exact_mod_cast hd) (by linarith [two_lt_matMulExponent])
  have hlen_r : (alg.prog.numOps : ℝ) ≤ 1 + 7 * (7 : ℝ) ^ k := by exact_mod_cast hlen
  nlinarith

end Papers.arxiv_2501_01801
