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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Rectangular Matrix Multiplication

This module establishes unconditional straight-line real arithmetic algorithms for fast rectangular
matrix multiplication (`thm:fast-matrix-multiplication` and `cor:fast-matrix-multiplication` of
`main.tex:340-353`) under standard Lean axioms, assembling the transposed Schönhage circuit from
`SchonhageCircuit.lean`.

## Main definitions

- `Papers.arxiv_2501_01801.rectMatMulAlpha`: the concrete rectangular exponent `α = 1 / 10`
  (satisfying `α ≥ 0.1`), realized unconditionally by transposing the `L = 10 k` tensor power
  of Schönhage's 10-term identity (`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩`).
- `Papers.arxiv_2501_01801.emitSchonhageBlock`: straight-line block circuit multiplying an
  `N × N` matrix by an `N × t` matrix at Schönhage level `k`.
- `Papers.arxiv_2501_01801.blockSchonhageMatMul`: block-partitioned `n × d` by `d × t` matrix
  multiplication algorithm.

## Main results

- `Papers.arxiv_2501_01801.fast_rectangular_matmul_square` (`thm:fast-matrix-multiplication`,
  `main.tex:340-343`): for `α = 1 / 10 ≥ 0.1` and every `m ≥ 1`, `t ≤ ⌊m ^ α⌋`, there is a
  verified `MatMulAlgorithm m m t` using `O(m^2 (log (m + 2))^2)` real field operations.
- `Papers.arxiv_2501_01801.fast_rectangular_matmul` (`cor:fast-matrix-multiplication`,
  `main.tex:347-353`): for `n ≥ d ≥ 1` and `t ≥ 1`, block-partitioning yields a verified
  `MatMulAlgorithm n d t` using `O((n * d + n * t ^ 11) * (log (t + 2))^2)` real field operations.
-/

public section

open scoped BigOperators
open Cslib.Algorithms.MatrixMultiplication.Schonhage

namespace Papers.arxiv_2501_01801

/-! ### Rectangular Matrix Multiplication Exponent and Block Circuit -/

/-- The rectangular matrix multiplication exponent `α = 1 / 10` (`≥ 0.1`), achieved
unconditionally by the transposed `L = 10 k` Schönhage tensor power. -/
noncomputable def rectMatMulAlpha : ℝ := 1 / 10

/-- `rectMatMulAlpha ≥ 0.1`. -/
theorem rectMatMulAlpha_ge : (0.1 : ℝ) ≤ rectMatMulAlpha := by
  norm_num [rectMatMulAlpha]

/-- Canonical subset family `{Q ⊆ Fin (10 k) | Q.card = k}` used at Schönhage level `k`. -/
private def levelSubsets (k : ℕ) : Finset (Finset (Fin (10 * k))) :=
  (Finset.univ : Finset (Finset (Fin (10 * k)))).filter fun Q ↦ Q.card = k

private theorem card_levelSubsets (k : ℕ) : (levelSubsets k).card = (10 * k).choose k := by
  have h : levelSubsets k = Finset.powersetCard k (Finset.univ : Finset (Fin (10 * k))) := by
    ext Q; simp [levelSubsets, Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def levelSubEquiv (k : ℕ) :
    {Q : Finset (Fin (10 * k)) // Q ∈ levelSubsets k} ≃ Fin ((10 * k).choose k) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_levelSubsets])

private noncomputable def levelOuterEquiv (k : ℕ) : OuterStr (10 * k) k ≃ Fin (3 ^ (9 * k)) :=
  Fintype.equivFinOfCardEq (by
    have hsub : 10 * k - k = 9 * k := by omega
    simp [OuterStr, hsub])

private noncomputable def levelInnerEquiv (k : ℕ) : InnerStr k ≃ Fin (4 ^ k) :=
  Fintype.equivFinOfCardEq (by simp [InnerStr, Fintype.card_prod])

private noncomputable def blockToSub (k : ℕ)
    (pq : Fin (Nat.sqrt ((10 * k).choose k)) × Fin (Nat.sqrt ((10 * k).choose k))) :
    {Q : Finset (Fin (10 * k)) // Q ∈ levelSubsets k} :=
  let B := Nat.sqrt ((10 * k).choose k)
  have hlt : pq.1.val * B + pq.2.val < (10 * k).choose k := by
    have hsq : B * B ≤ (10 * k).choose k := Nat.sqrt_le _
    have h1 : pq.1.val + 1 ≤ B := pq.1.isLt
    have h2 : pq.2.val < B := pq.2.isLt
    nlinarith
  (levelSubEquiv k).symm ⟨pq.1.val * B + pq.2.val, hlt⟩

private noncomputable def subToBlock (k : ℕ) (Q : Finset (Fin (10 * k))) :
    Option (Fin (Nat.sqrt ((10 * k).choose k)) × Fin (Nat.sqrt ((10 * k).choose k))) :=
  let B := Nat.sqrt ((10 * k).choose k)
  if h : Q ∈ levelSubsets k then
    let idx := (levelSubEquiv k ⟨Q, h⟩).val
    if hlt : idx < B * B then
      have hBpos : 0 < B :=
        Nat.le_sqrt.mpr (by simpa using Nat.succ_le_of_lt (Nat.choose_pos (by omega : k ≤ 10 * k)))
      some (⟨idx / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
        ⟨idx % B, Nat.mod_lt _ hBpos⟩)
    else none
  else none

private theorem subToBlock_blockToSub (k : ℕ)
    (pq : Fin (Nat.sqrt ((10 * k).choose k)) × Fin (Nat.sqrt ((10 * k).choose k))) :
    subToBlock k (blockToSub k pq).1 = some pq := by
  let B := Nat.sqrt ((10 * k).choose k)
  have hBpos : 0 < B :=
    Nat.le_sqrt.mpr (by simpa using Nat.succ_le_of_lt (Nat.choose_pos (by omega : k ≤ 10 * k)))
  have hmem : (blockToSub k pq).1 ∈ levelSubsets k := (blockToSub k pq).2
  have hlt : pq.1.val * B + pq.2.val < B * B := by
    have h1 : pq.1.val + 1 ≤ B := pq.1.isLt
    have h2 : pq.2.val < B := pq.2.isLt
    nlinarith
  have hval : (levelSubEquiv k ⟨(blockToSub k pq).1, hmem⟩).val = pq.1.val * B + pq.2.val := by
    simp [blockToSub, B]
  dsimp only [subToBlock]
  rw [dite_eq_left hmem]
  have hlt' : (levelSubEquiv k ⟨(blockToSub k pq).1, hmem⟩).val < B * B := by rwa [hval]
  rw [dite_eq_left hlt']
  congr 1
  ext
  · simp only [hval]
    rw [mul_comm pq.1.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt pq.2.isLt, add_zero]
  · simp only [hval]
    rw [mul_comm pq.1.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt pq.2.isLt]

/-- Emit a level-`k` block-assembled square × thin matrix multiplication (`N × N` by `N × t`)
reading inputs from arbitrary wire maps `wA`, `wB` and a zero wire `zeroWire`, all `< base`. -/
noncomputable def emitSchonhageBlock (k N t base zeroWire : ℕ) (hN : N ≤ schonDim k)
    (ht : t ≤ 4 ^ k) (wA : Fin N → Fin N → ℕ) (wB : Fin N → Fin t → ℕ) :
    List ArithOp × (Fin N × Fin t → ℕ) :=
  let L := 10 * k
  let B := Nat.sqrt (L.choose k)
  let a := 3 ^ (9 * k)
  let eO := levelOuterEquiv k
  let eI := levelInnerEquiv k
  let wO : OutStr L → ℕ := fun w ↦
    if h : (innerSetO w).card = k then
      match subToBlock k (innerSetO w) with
      | some (p, q) =>
        let rowIdx := p.val * a + (eO (colO w h)).val
        let colIdx := q.val * a + (eO (rowO w h)).val
        if hrc : rowIdx < N ∧ colIdx < N then wA ⟨rowIdx, hrc.1⟩ ⟨colIdx, hrc.2⟩ else zeroWire
      | none => zeroWire
    else zeroWire
  let wL : LeftStr L → ℕ := fun u ↦
    if h : (innerSetL u).card = k then
      match subToBlock k (innerSetL u) with
      | some (_, q) =>
        let rowIdx := q.val * a + (eO (outerPartL u h)).val
        let colIdx := (eI (innerPartL u h)).val
        if hrc : rowIdx < N ∧ colIdx < t then wB ⟨rowIdx, hrc.1⟩ ⟨colIdx, hrc.2⟩ else zeroWire
      | none => zeroWire
    else zeroWire
  let sch := emitSchonhageTransposed L base wO wL
  let bSum := base + sch.1.length
  let outPairs := (List.finRange (N * t)).map finProdFinEquiv.symm
  let sumStep : ℕ → Fin N × Fin t → List ArithOp × ℕ := fun b (i, r) ↦
    have ha_pos : 0 < a := Nat.pow_pos (by norm_num)
    have hN_Ba : N ≤ B * a := by simpa [B, L, a, schonDim_eq] using hN
    have hp_lt : i.val / a < B :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_lt_of_le i.isLt hN_Ba)
    let p : Fin B := ⟨i.val / a, hp_lt⟩
    let i₀ : OuterStr L k := eO.symm ⟨i.val % a, Nat.mod_lt _ ha_pos⟩
    let r₀ : InnerStr k := eI.symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt ht⟩
    let wires : List ℕ := (List.finRange B).map fun q ↦
      let Q := (blockToSub k (p, q)).1
      have hQ : Q.card = k := (Finset.mem_filter.mp (blockToSub k (p, q)).2).2
      sch.2 (rightStrOf Q hQ r₀ i₀)
    emitSumWires b wires
  let sums := emitSeq sumStep bSum outPairs
  (sch.1 ++ sums.1, sums.2)

/-- Length bound for `emitSchonhageBlock`. -/
theorem emitSchonhageBlock_length_le (k N t base zeroWire : ℕ) (hN : N ≤ schonDim k)
    (ht : t ≤ 4 ^ k) (wA : Fin N → Fin N → ℕ) (wB : Fin N → Fin t → ℕ) :
    (emitSchonhageBlock k N t base zeroWire hN ht wA wB).1.length ≤
      171 * (10 * k + 1) * 10 ^ (10 * k) + N * t * (Nat.sqrt ((10 * k).choose k) + 1) := by
  dsimp only [emitSchonhageBlock]
  rw [List.length_append]
  set L := 10 * k
  set B := Nat.sqrt (L.choose k)
  set a := 3 ^ (9 * k)
  set eO := levelOuterEquiv k
  set eI := levelInnerEquiv k
  set wO : OutStr L → ℕ := fun w ↦
    if h : (innerSetO w).card = k then
      match subToBlock k (innerSetO w) with
      | some (p, q) =>
        let rowIdx := p.val * a + (eO (colO w h)).val
        let colIdx := q.val * a + (eO (rowO w h)).val
        if hrc : rowIdx < N ∧ colIdx < N then wA ⟨rowIdx, hrc.1⟩ ⟨colIdx, hrc.2⟩ else zeroWire
      | none => zeroWire
    else zeroWire
  set wL : LeftStr L → ℕ := fun u ↦
    if h : (innerSetL u).card = k then
      match subToBlock k (innerSetL u) with
      | some (_, q) =>
        let rowIdx := q.val * a + (eO (outerPartL u h)).val
        let colIdx := (eI (innerPartL u h)).val
        if hrc : rowIdx < N ∧ colIdx < t then wB ⟨rowIdx, hrc.1⟩ ⟨colIdx, hrc.2⟩ else zeroWire
      | none => zeroWire
    else zeroWire
  have h1 := emitSchonhageTransposed_length_le L base wO wL
  have h2 := emitSeq_length_le (α := Fin N × Fin t)
    (fun b (i, r) ↦
      have ha_pos : 0 < a := Nat.pow_pos (by norm_num)
      have hN_Ba : N ≤ B * a := by simpa [B, L, a, schonDim_eq] using hN
      have hp_lt : i.val / a < B :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_lt_of_le i.isLt hN_Ba)
      emitSumWires b ((List.finRange B).map fun q ↦
        (emitSchonhageTransposed L base wO wL).2 (rightStrOf
          (blockToSub k (⟨i.val / a, hp_lt⟩, q)).1
          (Finset.mem_filter.mp (blockToSub k (⟨i.val / a, hp_lt⟩, q)).2).2
          (eI.symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt ht⟩)
          (eO.symm ⟨i.val % a, Nat.mod_lt _ ha_pos⟩))))
    (B + 1)
    (fun b p ↦ by
      rcases p with ⟨i, r⟩
      dsimp only
      have h := emitSumWires_length_le b ((List.finRange B).map fun q ↦
        (emitSchonhageTransposed L base wO wL).2 (rightStrOf
          (blockToSub k (⟨i.val / a, Nat.div_lt_of_lt_mul (by
            rw [mul_comm]
            exact Nat.lt_of_lt_of_le i.isLt (by simpa [B, L, a, schonDim_eq] using hN))⟩, q)).1
          (Finset.mem_filter.mp (blockToSub k _).2).2
          (eI.symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt ht⟩)
          (eO.symm ⟨i.val % a, Nat.mod_lt _ (Nat.pow_pos (by norm_num))⟩)))
      exact le_trans (by simpa only [List.length_map, List.length_finRange] using h) (by omega))
    (base + (emitSchonhageTransposed L base wO wL).1.length)
    ((List.finRange (N * t)).map finProdFinEquiv.symm)
  simp only [List.length_map, List.length_finRange] at h2
  exact Nat.add_le_add h1 h2

/-- Combined wire-bound and exactness theorem for `emitSchonhageBlock`. -/
theorem emitSchonhageBlock_spec (k N t base zeroWire : ℕ) (hN : N ≤ schonDim k)
    (ht : t ≤ 4 ^ k) (wA : Fin N → Fin N → ℕ) (wB : Fin N → Fin t → ℕ) (w : ℕ → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (Bmat : Matrix (Fin N) (Fin t) ℝ)
    (hzero_lt : zeroWire < base) (hzero_val : w zeroWire = 0)
    (hwA_lt : ∀ i j, wA i j < base) (hwB_lt : ∀ j r, wB j r < base)
    (hwA_val : ∀ i j, w (wA i j) = A i j) (hwB_val : ∀ j r, w (wB j r) = Bmat j r) :
    (∀ p : Fin N × Fin t,
      (emitSchonhageBlock k N t base zeroWire hN ht wA wB).2 p <
        base + (emitSchonhageBlock k N t base zeroWire hN ht wA wB).1.length) ∧
    (∀ i r,
      runArithOps base (emitSchonhageBlock k N t base zeroWire hN ht wA wB).1 w
        ((emitSchonhageBlock k N t base zeroWire hN ht wA wB).2 (i, r)) = (A * Bmat) i r) := by
  dsimp only [emitSchonhageBlock]
  set L := 10 * k
  set B := Nat.sqrt (L.choose k)
  set a := 3 ^ (9 * k)
  set eO := levelOuterEquiv k
  set eI := levelInnerEquiv k
  set wO : OutStr L → ℕ := fun w ↦
    if h : (innerSetO w).card = k then
      match subToBlock k (innerSetO w) with
      | some (p, q) =>
        let rowIdx := p.val * a + (eO (colO w h)).val
        let colIdx := q.val * a + (eO (rowO w h)).val
        if hrc : rowIdx < N ∧ colIdx < N then wA ⟨rowIdx, hrc.1⟩ ⟨colIdx, hrc.2⟩ else zeroWire
      | none => zeroWire
    else zeroWire
  set wL : LeftStr L → ℕ := fun u ↦
    if h : (innerSetL u).card = k then
      match subToBlock k (innerSetL u) with
      | some (_, q) =>
        let rowIdx := q.val * a + (eO (outerPartL u h)).val
        let colIdx := (eI (innerPartL u h)).val
        if hrc : rowIdx < N ∧ colIdx < t then wB ⟨rowIdx, hrc.1⟩ ⟨colIdx, hrc.2⟩ else zeroWire
      | none => zeroWire
    else zeroWire
  set sch := emitSchonhageTransposed L base wO wL
  set bSum := base + sch.1.length
  set outPairs := (List.finRange (N * t)).map finProdFinEquiv.symm
  set sumStep : ℕ → Fin N × Fin t → List ArithOp × ℕ := fun b (i, r) ↦
    have ha_pos : 0 < a := Nat.pow_pos (by norm_num)
    have hN_Ba : N ≤ B * a := by simpa [B, L, a, schonDim_eq] using hN
    have hp_lt : i.val / a < B :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_lt_of_le i.isLt hN_Ba)
    let p : Fin B := ⟨i.val / a, hp_lt⟩
    let i₀ : OuterStr L k := eO.symm ⟨i.val % a, Nat.mod_lt _ ha_pos⟩
    let r₀ : InnerStr k := eI.symm ⟨r.val, Nat.lt_of_lt_of_le r.isLt ht⟩
    let wires : List ℕ := (List.finRange B).map fun q ↦
      let Q := (blockToSub k (p, q)).1
      have hQ : Q.card = k := (Finset.mem_filter.mp (blockToSub k (p, q)).2).2
      sch.2 (rightStrOf Q hQ r₀ i₀)
    emitSumWires b wires
  let X : Finset (Fin L) → Matrix (OuterStr L k) (OuterStr L k) ℝ := fun Q ↦
    match subToBlock k Q with
    | some (p, q) => Matrix.of fun c r ↦
        if h : p.val * a + (eO c).val < N ∧ q.val * a + (eO r).val < N then
          A ⟨p.val * a + (eO c).val, h.1⟩ ⟨q.val * a + (eO r).val, h.2⟩
        else 0
    | none => 0
  let Y : Finset (Fin L) → Matrix (OuterStr L k) (InnerStr k) ℝ := fun Q ↦
    match subToBlock k Q with
    | some (_, q) => Matrix.of fun r π ↦
        if h : q.val * a + (eO r).val < N ∧ (eI π).val < t then
          Bmat ⟨q.val * a + (eO r).val, h.1⟩ ⟨(eI π).val, h.2⟩
        else 0
    | none => 0
  have hwO_lt : ∀ u, wO u < base := fun u ↦ by
    dsimp only [wO]
    split_ifs <;> try exact hzero_lt
    cases subToBlock k (innerSetO u) with
    | none => exact hzero_lt
    | some pq =>
      dsimp only
      split_ifs
      · exact hwA_lt _ _
      · exact hzero_lt
  have hwL_lt : ∀ u, wL u < base := fun u ↦ by
    dsimp only [wL]
    split_ifs <;> try exact hzero_lt
    cases subToBlock k (innerSetL u) with
    | none => exact hzero_lt
    | some pq =>
      dsimp only
      split_ifs
      · exact hwB_lt _ _
      · exact hzero_lt
  have hwO_val : ∀ u, w (wO u) = arrayOReal k X u := fun u ↦ by
    by_cases hc : (innerSetO u).card = k
    · rw [arrayOReal_apply_of_card X u hc]
      dsimp only [wO, X]
      rw [dite_eq_left hc]
      cases subToBlock k (innerSetO u) with
      | none => simp [hzero_val]
      | some pq =>
        rcases pq with ⟨p, q⟩
        simp only [Matrix.of_apply]
        split_ifs
        · exact hwA_val _ _
        · exact hzero_val
    · rw [arrayOReal_apply_of_ne X u hc]
      dsimp only [wO]
      rw [dite_eq_right hc]
      exact hzero_val
  have hwL_val : ∀ u, w (wL u) = arrayLReal k Y u := fun u ↦ by
    by_cases hc : (innerSetL u).card = k
    · rw [arrayLReal_apply_of_card Y u hc]
      dsimp only [wL, Y]
      rw [dite_eq_left hc]
      cases subToBlock k (innerSetL u) with
      | none => simp [hzero_val]
      | some pq =>
        rcases pq with ⟨p, q⟩
        simp only [Matrix.of_apply]
        split_ifs
        · exact hwB_val _ _
        · exact hzero_val
    · rw [arrayLReal_apply_of_ne Y u hc]
      dsimp only [wL]
      rw [dite_eq_right hc]
      exact hzero_val
  have hsch := emitSchonhageTransposed_spec L base wO wL w
    (arrayOReal k X) (arrayLReal k Y) hwO_lt hwL_lt hwO_val hwL_val
  have hnodup_pairs : outPairs.Nodup :=
    (List.nodup_finRange (N * t)).map finProdFinEquiv.symm.injective
  have hmem_pair : ∀ p : Fin N × Fin t, p ∈ outPairs := fun p ↦
    List.mem_map.mpr ⟨finProdFinEquiv p, List.mem_finRange _, by simp⟩
  have hsum_wire : ∀ p : Fin N × Fin t,
      (emitSeq sumStep bSum outPairs).2 p < bSum + (emitSeq sumStep bSum outPairs).1.length :=
    fun p ↦ emitSeq_wire_lt sumStep bSum outPairs
      (fun b' q _ hb' ↦ emitSumWires_wire_lt b' _ fun idx hidx ↦ by
        rcases List.mem_map.mp hidx with ⟨r, _, rfl⟩
        exact Nat.lt_of_lt_of_le (hsch.1 _) hb') p (hmem_pair p)
  constructor
  · intro p
    simp only [List.length_append]
    have h := hsum_wire p
    omega
  · intro i r
    rw [runArithOps_append]
    set w1 := runArithOps base sch.1 w
    exact emitSeq_correct sumStep (fun p : Fin N × Fin t ↦ (A * Bmat) p.1 p.2)
      bSum outPairs w1 hnodup_pairs
      (fun b' q _ hb' ↦ emitSumWires_wire_lt b' _ fun idx hidx ↦ by
        rcases List.mem_map.mp hidx with ⟨q', _, rfl⟩
        exact Nat.lt_of_lt_of_le (hsch.1 _) hb')
      (fun b' q w' _ hb' hw' ↦ by
        rcases q with ⟨i', r'⟩
        dsimp only [sumStep]
        rw [emitSumWires_correct b' _ w' fun idx hidx ↦ by
          rcases List.mem_map.mp hidx with ⟨q', _, rfl⟩
          exact Nat.lt_of_lt_of_le (hsch.1 _) hb']
        rw [List.map_map, ← Fin.sum_univ_def]
        have ha_pos : 0 < a := Nat.pow_pos (by norm_num)
        have hN_Ba : N ≤ B * a := by simpa [B, L, a, schonDim_eq] using hN
        have hp_lt : i'.val / a < B :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_lt_of_le i'.isLt hN_Ba)
        let p0 : Fin B := ⟨i'.val / a, hp_lt⟩
        let i₀ : OuterStr L k := eO.symm ⟨i'.val % a, Nat.mod_lt _ ha_pos⟩
        let r₀ : InnerStr k := eI.symm ⟨r'.val, Nat.lt_of_lt_of_le r'.isLt ht⟩
        have hterm : ∀ q' : Fin B,
            (w' ∘ fun q' : Fin B ↦
              sch.2 (rightStrOf (blockToSub k (p0, q')).1
                (Finset.mem_filter.mp (blockToSub k (p0, q')).2).2 r₀ i₀)) q' =
            ∑ u : Fin a,
              (if h : q'.val * a + u.val < N then A i' ⟨q'.val * a + u.val, h⟩ *
                Bmat ⟨q'.val * a + u.val, h⟩ r' else 0) := by
          intro q'
          simp only [Function.comp_apply]
          have hlt_sch := hsch.1 (rightStrOf (blockToSub k (p0, q')).1
            (Finset.mem_filter.mp (blockToSub k (p0, q')).2).2 r₀ i₀)
          rw [hw' _ hlt_sch]
          have hsch_val := hsch.2 (rightStrOf (blockToSub k (p0, q')).1
            (Finset.mem_filter.mp (blockToSub k (p0, q')).2).2 r₀ i₀)
          dsimp only [w1]
          change runArithOps base sch.1 w _ = _ at hsch_val
          rw [hsch_val, transposedSchonhageReal_batch_eq_mul, Matrix.mul_apply]
          have hQ := subToBlock_blockToSub k (p0, q')
          rw [← eO.symm.sum_comp]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hi'_eq : p0.val * a + (eO i₀).val = i'.val := by
            simp only [p0, i₀, Equiv.apply_symm_apply]
            have hdiv := Nat.div_add_mod i'.val a; rw [mul_comm] at hdiv; exact hdiv
          have hr'_eq : (eI r₀).val = r'.val := by simp [r₀]
          simp only [X, Y, hQ, Matrix.of_apply, Equiv.apply_symm_apply, hi'_eq, hr'_eq,
            i'.isLt, r'.isLt, true_and, and_true]
          split_ifs with h
          · simp only [Fin.eta]
          · ring
        have hsum_eq : ∑ q' : Fin B,
            (w' ∘ fun q' : Fin B ↦
              sch.2 (rightStrOf (blockToSub k (p0, q')).1
                (Finset.mem_filter.mp (blockToSub k (p0, q')).2).2 r₀ i₀)) q' =
            ∑ q' : Fin B, ∑ u : Fin a,
              (if h : q'.val * a + u.val < N then A i' ⟨q'.val * a + u.val, h⟩ *
                Bmat ⟨q'.val * a + u.val, h⟩ r' else 0) :=
          Finset.sum_congr rfl fun q' _ ↦ hterm q'
        rw [hsum_eq, ← Fintype.sum_prod_type', Matrix.mul_apply]
        symm
        refine Fintype.sum_of_injective
          (fun j : Fin N ↦ (⟨j.val / a,
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_lt_of_le j.isLt hN_Ba)⟩,
            ⟨j.val % a, Nat.mod_lt _ ha_pos⟩)) ?_ _ _ ?_ ?_
        · intro j₁ j₂ h
          ext
          have h1 : j₁.val / a = j₂.val / a := congrArg (fun p : Fin B × Fin a ↦ p.1.val) h
          have h2 : j₁.val % a = j₂.val % a := congrArg (fun p : Fin B × Fin a ↦ p.2.val) h
          have hd1 := Nat.div_add_mod j₁.val a
          have hd2 := Nat.div_add_mod j₂.val a
          rw [h1, h2] at hd1
          omega
        · rintro ⟨q', u⟩ hnot
          split_ifs with h
          · exfalso
            refine hnot ⟨⟨q'.val * a + u.val, h⟩, ?_⟩
            simp only [Prod.mk.injEq, Fin.ext_iff]
            constructor
            · rw [mul_comm q'.val a, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt u.isLt, add_zero]
            · rw [mul_comm q'.val a, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
          · rfl
        · intro j
          have hj : (j.val / a) * a + j.val % a = j.val := by
            have hdiv := Nat.div_add_mod j.val a; rw [mul_comm] at hdiv; exact hdiv
          simp only [hj, j.isLt, ↓reduceDIte, Fin.eta])
      (i, r) (hmem_pair (i, r))

/-- Level-`k` square × thin matrix multiplication algorithm (`N × N` by `N × t`) built directly
from `emitSchonhageBlock`. -/
noncomputable def schonhageLevelMatMul (k N t : ℕ) (hN : N ≤ schonDim k) (ht : t ≤ 4 ^ k) :
    MatMulAlgorithm N N t :=
  let base0 := N * N + N * t
  let blk := emitSchonhageBlock k N t (base0 + 1) base0 hN ht
    (fun i j ↦ leftMatWire (m := N) (k := N) i j)
    (fun j r ↦ rightMatWire (m := N) (k := N) (t := t) j r)
  { prog := ⟨ArithOp.const 0 :: blk.1, fun idx ↦ blk.2 (finProdFinEquiv.symm idx)⟩
    correct := fun A Bmat ↦ by
      ext i r
      simp only [decodeMat_apply, ArithProgram.eval_apply, Equiv.symm_apply_apply,
        runArithOps_cons, evalArithOp_const]
      have hspec := emitSchonhageBlock_spec k N t (base0 + 1) base0 hN ht
        (fun i j ↦ leftMatWire (m := N) (k := N) i j)
        (fun j r ↦ rightMatWire (m := N) (k := N) (t := t) j r)
        (Function.update (initWires (encodeMatPair A Bmat)) base0 0) A Bmat
        (Nat.lt_succ_self base0) (Function.update_self base0 0 _)
        (fun i j ↦
          Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (leftMatWire_lt i j) (Nat.le_add_right _ _)))
        (fun j r ↦ Nat.lt_succ_of_lt (rightMatWire_lt (m := N) j r))
        (fun i j ↦ by
          have hlt : leftMatWire (m := N) (k := N) i j < base0 :=
            Nat.lt_of_lt_of_le (leftMatWire_lt i j) (Nat.le_add_right _ _)
          rw [Function.update_of_ne (Nat.ne_of_lt hlt), initWires_encodeMatPair_left])
        (fun j r ↦ by
          have hlt : rightMatWire (m := N) (k := N) (t := t) j r < base0 :=
            rightMatWire_lt (m := N) j r
          rw [Function.update_of_ne (Nat.ne_of_lt hlt), initWires_encodeMatPair_right])
      exact hspec.2 i r }

/-- Operation count bound for `schonhageLevelMatMul`. -/
theorem schonhageLevelMatMul_numOps_le (k N t : ℕ) (hN : N ≤ schonDim k) (ht : t ≤ 4 ^ k) :
    (schonhageLevelMatMul k N t hN ht).prog.numOps ≤
      1 + 171 * (10 * k + 1) * 10 ^ (10 * k) + N * t * (Nat.sqrt ((10 * k).choose k) + 1) := by
  simp only [schonhageLevelMatMul, ArithProgram.numOps_mk, List.length_cons]
  have h := emitSchonhageBlock_length_le k N t (N * N + N * t + 1) (N * N + N * t) hN ht
    (fun i j ↦ leftMatWire (m := N) (k := N) i j)
    (fun j r ↦ rightMatWire (m := N) (k := N) (t := t) j r)
  omega

/-- **Theorem `thm:fast-matrix-multiplication` (`main.tex:340-343`)**:
For `α = 1 / 10 ≥ 0.1`, there is an absolute constant `C > 0` such that for all `m ≥ 1` and
`t : ℕ` with `(t : ℝ) ≤ (m : ℝ) ^ rectMatMulAlpha`, there exists a verified straight-line
real arithmetic algorithm `MatMulAlgorithm m m t` using at most `C * m^2 * (log (m + 2))^2`
field operations. -/
theorem fast_rectangular_matmul_square :
    ∃ C : ℝ, 0 < C ∧ ∀ (m t : ℕ), 1 ≤ m → (t : ℝ) ≤ (m : ℝ) ^ rectMatMulAlpha →
      ∃ alg : MatMulAlgorithm m m t,
        (alg.prog.numOps : ℝ) ≤ C * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by
  classical
  refine ⟨(10 : ℝ) ^ 24, by positivity, fun m t hm ht ↦ ?_⟩
  have hex : ∃ k : ℕ, 1 ≤ k ∧ m ≤ schonDim k := exists_le_schonDim m
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ m ≤ schonDim k := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hm_le : m ≤ schonDim k := hk_spec.2
  have ht_le : t ≤ 4 ^ k := by
    have hm10 : (m : ℝ) ≤ (10 : ℝ) ^ (5 * k) := by
      exact_mod_cast le_trans hm_le (schonDim_le_ten_pow k)
    have hrpow : (m : ℝ) ^ rectMatMulAlpha ≤ (4 : ℝ) ^ k := by
      rw [rectMatMulAlpha]
      calc (m : ℝ) ^ (1 / 10 : ℝ)
          ≤ ((10 : ℝ) ^ (5 * k)) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hm10 (by norm_num)
        _ = (10 : ℝ) ^ ((5 * k : ℕ) * (1 / 10 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = ((10 : ℝ) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        _ ≤ (4 : ℝ) ^ (k : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (Nat.cast_nonneg k)
            rw [← Real.sqrt_eq_rpow]
            have : Real.sqrt 10 ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by norm_num)
            have h16 : Real.sqrt 16 = 4 := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            linarith
        _ = (4 : ℝ) ^ k := Real.rpow_natCast 4 k
    exact_mod_cast le_trans ht hrpow
  refine ⟨schonhageLevelMatMul k m t hm_le ht_le, ?_⟩
  have hops_nat := schonhageLevelMatMul_numOps_le k m t hm_le ht_le
  have h10_le := ten_pow_le_schonDim_sq k
  have hsum_le : m * t * (Nat.sqrt ((10 * k).choose k) + 1) ≤ 2 * (schonDim k) ^ 2 := by
    have h4_le_3 : 4 ^ k ≤ 3 ^ (9 * k) := by
      calc 4 ^ k ≤ (3 ^ 9) ^ k := Nat.pow_le_pow_left (by norm_num) k
        _ = 3 ^ (9 * k) := (pow_mul 3 9 k).symm
    have hB1 : Nat.sqrt ((10 * k).choose k) + 1 ≤ 2 * Nat.sqrt ((10 * k).choose k) := by
      have : 1 ≤ Nat.sqrt ((10 * k).choose k) := by
        rw [Nat.le_sqrt]; exact Nat.choose_pos (by omega)
      omega
    have ht_le_a : t ≤ 3 ^ (9 * k) := le_trans ht_le h4_le_3
    calc m * t * (Nat.sqrt ((10 * k).choose k) + 1)
        ≤ schonDim k * 3 ^ (9 * k) * (2 * Nat.sqrt ((10 * k).choose k)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hm_le ht_le_a) hB1
      _ = 2 * (schonDim k) ^ 2 := by rw [schonDim_eq]; ring
  have hops_comb : (schonhageLevelMatMul k m t hm_le ht_le).prog.numOps ≤
      1000 * (10 * k + 1) ^ 2 * (schonDim k) ^ 2 := by
    have hdim_pos : 1 ≤ (schonDim k) ^ 2 := Nat.one_le_pow 2 _ (schonDim_pos k)
    have hsq1 : 1 ≤ (10 * k + 1) ^ 2 := by nlinarith
    calc (schonhageLevelMatMul k m t hm_le ht_le).prog.numOps
        ≤ 1 + 171 * (10 * k + 1) * (4 * (10 * k + 1) * (schonDim k) ^ 2) +
            2 * (schonDim k) ^ 2 := by
          have := Nat.mul_le_mul_left (171 * (10 * k + 1)) h10_le
          omega
      _ = 1 + (684 * (10 * k + 1) ^ 2 + 2) * (schonDim k) ^ 2 := by ring
      _ ≤ 1000 * (10 * k + 1) ^ 2 * (schonDim k) ^ 2 := by nlinarith
  have hlog_ge : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) + 2 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((m : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) h3
  have hops_real : ((schonhageLevelMatMul k m t hm_le ht_le).prog.numOps : ℝ) ≤
      1000 * (10 * (k : ℝ) + 1) ^ 2 * (schonDim k : ℝ) ^ 2 := by
    exact_mod_cast hops_comb
  by_cases hk_eq : k = 1
  · have hdim1 : (schonDim k : ℝ) ≤ (10 : ℝ) ^ 5 := by
      rw [hk_eq]
      exact_mod_cast schonDim_le_ten_pow 1
    have hk_r : (k : ℝ) = 1 := by exact_mod_cast hk_eq
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hlog_sq : (1 : ℝ) ≤ (Real.log ((m : ℝ) + 2)) ^ 2 := by nlinarith
    rw [hk_r] at hops_real
    calc ((schonhageLevelMatMul k m t hm_le ht_le).prog.numOps : ℝ)
        ≤ 1000 * (10 * 1 + 1) ^ 2 * ((10 : ℝ) ^ 5) ^ 2 :=
          le_trans hops_real (by gcongr)
      _ ≤ (10 : ℝ) ^ 24 * 1 * 1 := by norm_num
      _ ≤ (10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by
          nlinarith [hm_sq, hlog_sq]
  · have hk2 : 2 ≤ k := by omega
    have hprev_lt : schonDim (k - 1) < m := by
      by_contra hle
      push Not at hle
      have hmin := Nat.find_min hex (m := k - 1) (by omega)
      exact hmin ⟨by omega, hle⟩
    have hdim_le : (schonDim k : ℝ) ≤ 5000000 * (m : ℝ) := by
      have h1 : schonDim k ≤ 5000000 * schonDim (k - 1) := by
        have h := schonDim_succ_le (k - 1)
        rwa [Nat.sub_add_cancel (by omega)] at h
      have h2 : schonDim k ≤ 5000000 * m := le_trans h1 (Nat.mul_le_mul_left _ hprev_lt.le)
      exact_mod_cast h2
    have hk_le_log : (k : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
      have h3_le : 3 ^ (9 * (k - 1)) ≤ schonDim (k - 1) := by
        have h1 : 1 ≤ Nat.sqrt ((10 * (k - 1)).choose (k - 1)) := by
          rw [Nat.le_sqrt]; exact Nat.choose_pos (by omega)
        calc 3 ^ (9 * (k - 1)) = 1 * 3 ^ (9 * (k - 1)) := (one_mul _).symm
          _ ≤ schonDim (k - 1) := by rw [schonDim_eq]; exact Nat.mul_le_mul_right _ h1
      have h3_lt_m : ((3 : ℝ) ^ (9 * (k - 1))) ≤ (m : ℝ) + 2 := by
        have : 3 ^ (9 * (k - 1)) ≤ m + 2 := by omega
        exact_mod_cast this
      have hexp_le : Real.exp ((k : ℝ) / 2) ≤ (3 : ℝ) ^ (9 * (k - 1)) := by
        have h1 : Real.exp 1 ≤ (3 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h2 : (k : ℝ) / 2 ≤ (9 * (k - 1) : ℕ) := by
          have : k ≤ 2 * (9 * (k - 1)) := by omega
          have hreal : (k : ℝ) ≤ 2 * ((9 * (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        calc Real.exp ((k : ℝ) / 2) ≤ Real.exp ((9 * (k - 1) : ℕ) : ℝ) :=
              Real.exp_le_exp.mpr h2
          _ = (Real.exp 1) ^ (9 * (k - 1)) := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (3 : ℝ) ^ (9 * (k - 1)) := pow_le_pow_left₀ (Real.exp_pos 1).le h1 _
      have hlog : (k : ℝ) / 2 ≤ Real.log ((m : ℝ) + 2) := by
        calc (k : ℝ) / 2 = Real.log (Real.exp ((k : ℝ) / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log ((m : ℝ) + 2) :=
              Real.log_le_log (Real.exp_pos _) (le_trans hexp_le h3_lt_m)
      linarith
    have h10k1 : 10 * (k : ℝ) + 1 ≤ 21 * Real.log ((m : ℝ) + 2) := by linarith
    calc ((schonhageLevelMatMul k m t hm_le ht_le).prog.numOps : ℝ)
        ≤ 1000 * (10 * (k : ℝ) + 1) ^ 2 * (schonDim k : ℝ) ^ 2 := hops_real
      _ ≤ 1000 * (21 * Real.log ((m : ℝ) + 2)) ^ 2 * (5000000 * (m : ℝ)) ^ 2 := by
          gcongr
      _ = 1000 * 21 ^ 2 * 5000000 ^ 2 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by ring
      _ ≤ (10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by
          have hconst : (1000 * 21 ^ 2 * 5000000 ^ 2 : ℝ) ≤ (10 : ℝ) ^ 24 := by norm_num
          have hm0 : 0 ≤ (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by positivity
          nlinarith

/-! ### Block-Partitioning Rectangular Multiplication (`cor:fast-matrix-multiplication`) -/

/-- Helper sequentially emitting block matrix products over a list of block coordinates. -/
private noncomputable def emitBlockList (n d t m k : ℕ) (hmk : m ≤ schonDim k) (htk : t ≤ 4 ^ k)
    (R C zeroWire : ℕ) (b : ℕ) :
    List (Fin R × Fin C) → List ArithOp × (Fin R × Fin C → Fin m × Fin t → ℕ)
  | [] => ([], fun _ _ ↦ 0)
  | (p, q) :: rest =>
    let wA : Fin m → Fin m → ℕ := fun i j ↦
      if h : p.val * m + i.val < n ∧ q.val * m + j.val < d then
        leftMatWire (m := n) (k := d) ⟨p.val * m + i.val, h.1⟩ ⟨q.val * m + j.val, h.2⟩
      else zeroWire
    let wB : Fin m → Fin t → ℕ := fun j r ↦
      if h : q.val * m + j.val < d then
        rightMatWire (m := n) (k := d) (t := t) ⟨q.val * m + j.val, h⟩ r
      else zeroWire
    let res := emitSchonhageBlock k m t b zeroWire hmk htk wA wB
    let tail := emitBlockList n d t m k hmk htk R C zeroWire (b + res.1.length) rest
    (res.1 ++ tail.1, fun pq' ↦ if pq' = (p, q) then res.2 else tail.2 pq')

private theorem emitBlockList_length_le (n d t m k : ℕ) (hmk : m ≤ schonDim k) (htk : t ≤ 4 ^ k)
    (R C zeroWire b : ℕ) (L : List (Fin R × Fin C)) :
    (emitBlockList n d t m k hmk htk R C zeroWire b L).1.length ≤
      L.length *
        (171 * (10 * k + 1) * 10 ^ (10 * k) + m * t * (Nat.sqrt ((10 * k).choose k) + 1)) := by
  induction L generalizing b with
  | nil => simp [emitBlockList]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [emitBlockList, List.length_append, List.length_cons]
    let wA : Fin m → Fin m → ℕ := fun i j ↦
      if h : p.val * m + i.val < n ∧ q.val * m + j.val < d then
        leftMatWire (m := n) (k := d) ⟨p.val * m + i.val, h.1⟩ ⟨q.val * m + j.val, h.2⟩
      else zeroWire
    let wB : Fin m → Fin t → ℕ := fun j r ↦
      if h : q.val * m + j.val < d then
        rightMatWire (m := n) (k := d) (t := t) ⟨q.val * m + j.val, h⟩ r
      else zeroWire
    have h1 := emitSchonhageBlock_length_le k m t b zeroWire hmk htk wA wB
    have h2 := ih (b + (emitSchonhageBlock k m t b zeroWire hmk htk wA wB).1.length)
    set M := 171 * (10 * k + 1) * 10 ^ (10 * k) + m * t * (Nat.sqrt ((10 * k).choose k) + 1)
    calc _ ≤ M + rest.length * M := Nat.add_le_add h1 h2
      _ = (rest.length + 1) * M := by ring

/-- Block-partitioned rectangular matrix multiplication (`n × d` by `d × t`) delegating each
`m × m` by `m × t` block product to `emitSchonhageBlock k m t`. -/
noncomputable def blockSchonhageMatMul (n d t m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ schonDim k)
    (htk : t ≤ 4 ^ k) : MatMulAlgorithm n d t := by
  let R := (n + m - 1) / m
  let C := (d + m - 1) / m
  let base0 := n * d + d * t
  let zeroWire := base0
  let blockPairs := (List.finRange (R * C)).map finProdFinEquiv.symm
  let blocks := emitBlockList n d t m k hmk htk R C zeroWire (base0 + 1) blockPairs
  let bSum := base0 + 1 + blocks.1.length
  let outPairs := (List.finRange (n * t)).map finProdFinEquiv.symm
  let sumStep : ℕ → Fin n × Fin t → List ArithOp × ℕ := fun b (i, r) ↦
    have hp_lt : i.val / m < R := by
      have hi : i.val < n := i.isLt
      have hRm : n ≤ R * m := by
        have hdiv := Nat.div_add_mod (n + m - 1) m
        have hmod := Nat.mod_lt (n + m - 1) (by omega : 0 < m)
        dsimp only [R]; rw [mul_comm] at hdiv; omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    let p : Fin R := ⟨i.val / m, hp_lt⟩
    let i₀ : Fin m := ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
    let wires : List ℕ := (List.finRange C).map fun q ↦ blocks.2 (p, q) (i₀, r)
    emitSumWires b wires
  let sums := emitSeq sumStep bSum outPairs
  refine
    { prog := ⟨ArithOp.const 0 :: (blocks.1 ++ sums.1),
        fun idx ↦ sums.2 (finProdFinEquiv.symm idx)⟩
      correct := ?_ }
  intro A Bmat
  let w0 := Function.update (initWires (encodeMatPair A Bmat)) base0 0
  have hw0_zero : w0 zeroWire = 0 := Function.update_self base0 0 _
  have hw0_L : ∀ i j, w0 (leftMatWire (m := n) (k := d) i j) = A i j := fun i j ↦ by
    have hlt : leftMatWire (m := n) (k := d) i j < base0 :=
      Nat.lt_of_lt_of_le (leftMatWire_lt i j) (Nat.le_add_right _ _)
    dsimp only [w0]
    rw [Function.update_of_ne (Nat.ne_of_lt hlt), initWires_encodeMatPair_left]
  have hw0_R : ∀ j r, w0 (rightMatWire (m := n) (k := d) (t := t) j r) = Bmat j r := fun j r ↦ by
    have hlt : rightMatWire (m := n) (k := d) (t := t) j r < base0 :=
      rightMatWire_lt (m := n) j r
    dsimp only [w0]
    rw [Function.update_of_ne (Nat.ne_of_lt hlt), initWires_encodeMatPair_right]
  let Ablk : Fin R → Fin C → Matrix (Fin m) (Fin m) ℝ := fun p q ↦
    Matrix.of fun i j ↦
      if h : p.val * m + i.val < n ∧ q.val * m + j.val < d then
        A ⟨p.val * m + i.val, h.1⟩ ⟨q.val * m + j.val, h.2⟩
      else 0
  let Bblk : Fin C → Matrix (Fin m) (Fin t) ℝ := fun q ↦
    Matrix.of fun j r ↦
      if h : q.val * m + j.val < d then Bmat ⟨q.val * m + j.val, h⟩ r else 0
  have hblocks_spec : ∀ (b : ℕ) (L : List (Fin R × Fin C)) (w : ℕ → ℝ),
      base0 + 1 ≤ b → L.Nodup → (∀ r < base0 + 1, w r = w0 r) →
      (∀ pq ∈ L, ∀ x,
        (emitBlockList n d t m k hmk htk R C zeroWire b L).2 pq x <
          b + (emitBlockList n d t m k hmk htk R C zeroWire b L).1.length) ∧
      (∀ pq ∈ L, ∀ i₀ r,
        runArithOps b (emitBlockList n d t m k hmk htk R C zeroWire b L).1 w
          ((emitBlockList n d t m k hmk htk R C zeroWire b L).2 pq (i₀, r)) =
          (Ablk pq.1 pq.2 * Bblk pq.2) i₀ r) := by
    intro b L
    induction L generalizing b with
    | nil => intro _ _ _ _; exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
    | cons pq₀ rest ihr =>
      rcases pq₀ with ⟨p₀, q₀⟩
      intro w hb hnodup hw
      obtain ⟨_, hnodup_rest⟩ := List.nodup_cons.mp hnodup
      let wA : Fin m → Fin m → ℕ := fun i j ↦
        if h : p₀.val * m + i.val < n ∧ q₀.val * m + j.val < d then
          leftMatWire (m := n) (k := d) ⟨p₀.val * m + i.val, h.1⟩ ⟨q₀.val * m + j.val, h.2⟩
        else zeroWire
      let wB : Fin m → Fin t → ℕ := fun j r ↦
        if h : q₀.val * m + j.val < d then
          rightMatWire (m := n) (k := d) (t := t) ⟨q₀.val * m + j.val, h⟩ r
        else zeroWire
      have hres := emitSchonhageBlock_spec k m t b zeroWire hmk htk wA wB w
        (Ablk p₀ q₀) (Bblk q₀) (by omega) (by rw [hw zeroWire (by omega), hw0_zero])
        (fun i j ↦ by
          dsimp only [wA]; split_ifs
          · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt
              (Nat.lt_of_lt_of_le (leftMatWire_lt _ _) (Nat.le_add_right _ _))) hb
          · omega)
        (fun j r ↦ by
          dsimp only [wB]; split_ifs
          · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (rightMatWire_lt (m := n) _ _)) hb
          · omega)
        (fun i j ↦ by
          dsimp only [wA, Ablk, Matrix.of_apply]; split_ifs
          · rw [hw _ (Nat.lt_succ_of_lt
              (Nat.lt_of_lt_of_le (leftMatWire_lt _ _) (Nat.le_add_right _ _))), hw0_L]
          · rw [hw zeroWire (by omega), hw0_zero])
        (fun j r ↦ by
          dsimp only [wB, Bblk, Matrix.of_apply]; split_ifs
          · rw [hw _ (Nat.lt_succ_of_lt (rightMatWire_lt (m := n) _ _)), hw0_R]
          · rw [hw zeroWire (by omega), hw0_zero])
      set res := emitSchonhageBlock k m t b zeroWire hmk htk wA wB
      set w1 := runArithOps b res.1 w
      have hrest := ihr (b + res.1.length) w1 (Nat.le_trans hb (Nat.le_add_right _ _))
        hnodup_rest fun idx hidx ↦ by
          dsimp only [w1]
          rw [runArithOps_lt b res.1 w (Nat.lt_of_lt_of_le hidx hb), hw idx hidx]
      constructor
      · intro pq hpq x
        simp only [emitBlockList, List.length_append]
        by_cases h : pq = (p₀, q₀)
        · subst h; simp only [↓reduceIte]
          have h1 := hres.1 x; dsimp only [res, wA, wB] at h1; omega
        · simp only [h, ↓reduceIte]
          have h2 := hrest.1 pq ((List.mem_cons.mp hpq).resolve_left h) x
          dsimp only [res, wA, wB] at h2
          omega
      · intro pq hpq i₀ r
        simp only [emitBlockList]
        rw [runArithOps_append]
        by_cases h : pq = (p₀, q₀)
        · subst h; simp only [↓reduceIte]
          rw [runArithOps_lt (b + res.1.length) _ w1 (hres.1 (i₀, r))]
          exact hres.2 i₀ r
        · simp only [h, ↓reduceIte]
          exact hrest.2 pq ((List.mem_cons.mp hpq).resolve_left h) i₀ r
  have hnodup_bp : blockPairs.Nodup :=
    (List.nodup_finRange (R * C)).map finProdFinEquiv.symm.injective
  have hmem_bp : ∀ pq : Fin R × Fin C, pq ∈ blockPairs := fun pq ↦
    List.mem_map.mpr ⟨finProdFinEquiv pq, List.mem_finRange _, by simp⟩
  have hblk := hblocks_spec (base0 + 1) blockPairs w0 le_rfl hnodup_bp fun _ _ ↦ rfl
  set w1 := runArithOps (base0 + 1) blocks.1 w0
  ext i r
  simp only [decodeMat_apply, ArithProgram.eval_apply, Equiv.symm_apply_apply,
    runArithOps_cons, evalArithOp_const]
  rw [runArithOps_append]
  have hnodup_op : outPairs.Nodup :=
    (List.nodup_finRange (n * t)).map finProdFinEquiv.symm.injective
  have hmem_op : (i, r) ∈ outPairs :=
    List.mem_map.mpr ⟨finProdFinEquiv (i, r), List.mem_finRange _, by simp⟩
  have hC_bound : d ≤ C * m := by
    have hdiv := Nat.div_add_mod (d + m - 1) m
    have hmod := Nat.mod_lt (d + m - 1) (by omega : 0 < m)
    dsimp only [C]; rw [mul_comm] at hdiv; omega
  have hR_bound : n ≤ R * m := by
    have hdiv := Nat.div_add_mod (n + m - 1) m
    have hmod := Nat.mod_lt (n + m - 1) (by omega : 0 < m)
    dsimp only [R]; rw [mul_comm] at hdiv; omega
  exact emitSeq_correct sumStep (fun p : Fin n × Fin t ↦ (A * Bmat) p.1 p.2)
    bSum outPairs w1 hnodup_op
    (fun b' q _ hb' ↦ emitSumWires_wire_lt b' _ fun idx hidx ↦ by
      rcases List.mem_map.mp hidx with ⟨c, _, rfl⟩
      exact Nat.lt_of_lt_of_le (hblk.1 _ (hmem_bp _) _) hb')
    (fun b' q w' _ hb' hw' ↦ by
      rcases q with ⟨i', r'⟩
      dsimp only [sumStep]
      rw [emitSumWires_correct b' _ w' fun idx hidx ↦ by
        rcases List.mem_map.mp hidx with ⟨c, _, rfl⟩
        exact Nat.lt_of_lt_of_le (hblk.1 _ (hmem_bp _) _) hb']
      rw [List.map_map, ← Fin.sum_univ_def]
      have hp_lt : i'.val / m < R :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_lt_of_le i'.isLt hR_bound)
      let p0 : Fin R := ⟨i'.val / m, hp_lt⟩
      let i₀ : Fin m := ⟨i'.val % m, Nat.mod_lt _ (by omega)⟩
      have hterm : ∀ q' : Fin C,
          (w' ∘ fun q' : Fin C ↦ blocks.2 (p0, q') (i₀, r')) q' =
          ∑ u : Fin m,
            (if h : q'.val * m + u.val < d then A i' ⟨q'.val * m + u.val, h⟩ *
              Bmat ⟨q'.val * m + u.val, h⟩ r' else 0) := by
        intro q'
        simp only [Function.comp_apply]
        rw [hw' _ (hblk.1 _ (hmem_bp _) _)]
        have hblk_val := hblk.2 (p0, q') (hmem_bp (p0, q')) i₀ r'
        dsimp only [w1]
        change runArithOps _ blocks.1 _ _ = _ at hblk_val
        rw [hblk_val, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hi'_eq : p0.val * m + i₀.val = i'.val := by
          simp only [p0, i₀]; have hdiv := Nat.div_add_mod i'.val m; rw [mul_comm] at hdiv
          exact hdiv
        simp only [Ablk, Bblk, Matrix.of_apply, hi'_eq, i'.isLt, true_and]
        split_ifs with h
        · simp only [Fin.eta]
        · ring
      have hsum_eq : ∑ q' : Fin C, (w' ∘ fun q' : Fin C ↦ blocks.2 (p0, q') (i₀, r')) q' =
          ∑ q' : Fin C, ∑ u : Fin m,
            (if h : q'.val * m + u.val < d then A i' ⟨q'.val * m + u.val, h⟩ *
              Bmat ⟨q'.val * m + u.val, h⟩ r' else 0) :=
        Finset.sum_congr rfl fun q' _ ↦ hterm q'
      rw [hsum_eq, ← Fintype.sum_prod_type', Matrix.mul_apply]
      symm
      refine Fintype.sum_of_injective
        (fun j : Fin d ↦ (⟨j.val / m,
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.lt_of_lt_of_le j.isLt hC_bound)⟩,
          ⟨j.val % m, Nat.mod_lt _ (by omega)⟩)) ?_ _ _ ?_ ?_
      · intro j₁ j₂ h
        ext
        have h1 : j₁.val / m = j₂.val / m := congrArg (fun p : Fin C × Fin m ↦ p.1.val) h
        have h2 : j₁.val % m = j₂.val % m := congrArg (fun p : Fin C × Fin m ↦ p.2.val) h
        have hd1 := Nat.div_add_mod j₁.val m
        have hd2 := Nat.div_add_mod j₂.val m
        rw [h1, h2] at hd1
        omega
      · rintro ⟨q', u⟩ hnot
        split_ifs with h
        · exfalso
          refine hnot ⟨⟨q'.val * m + u.val, h⟩, ?_⟩
          simp only [Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rw [mul_comm q'.val m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt u.isLt,
              add_zero]
          · rw [mul_comm q'.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
        · rfl
      · intro j
        have hj : (j.val / m) * m + j.val % m = j.val := by
          have hdiv := Nat.div_add_mod j.val m; rw [mul_comm] at hdiv; exact hdiv
        simp only [hj, j.isLt, ↓reduceDIte, Fin.eta])
    (i, r) hmem_op

/-- Operation count bound for `blockSchonhageMatMul`. -/
theorem blockSchonhageMatMul_numOps_le (n d t m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ schonDim k)
    (htk : t ≤ 4 ^ k) :
    (blockSchonhageMatMul n d t m k hm hmk htk).prog.numOps ≤
      1 + ((n + m - 1) / m) * ((d + m - 1) / m) *
          (171 * (10 * k + 1) * 10 ^ (10 * k) + m * t * (Nat.sqrt ((10 * k).choose k) + 1)) +
        n * t * ((d + m - 1) / m + 1) := by
  let R := (n + m - 1) / m
  let C := (d + m - 1) / m
  simp only [blockSchonhageMatMul, ArithProgram.numOps_mk, List.length_cons, List.length_append]
  have hb := emitBlockList_length_le n d t m k hmk htk R C (n * d + d * t) (n * d + d * t + 1)
    ((List.finRange (R * C)).map finProdFinEquiv.symm)
  simp only [List.length_map, List.length_finRange] at hb
  set blocks := emitBlockList n d t m k hmk htk R C (n * d + d * t) (n * d + d * t + 1)
    ((List.finRange (R * C)).map finProdFinEquiv.symm)
  have hs := emitSeq_length_le (α := Fin n × Fin t)
    (fun b (i, r) ↦
      have hp_lt : i.val / m < R := by
        have hi : i.val < n := i.isLt
        have hRm : n ≤ R * m := by
          have hdiv := Nat.div_add_mod (n + m - 1) m
          have hmod := Nat.mod_lt (n + m - 1) (by omega : 0 < m)
          dsimp only [R]; rw [mul_comm] at hdiv; omega
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      emitSumWires b ((List.finRange C).map fun q ↦
        blocks.2 (⟨i.val / m, hp_lt⟩, q) (⟨i.val % m, Nat.mod_lt _ (by omega)⟩, r)))
    (C + 1)
    (fun b p ↦ by
      rcases p with ⟨i, r⟩
      dsimp only
      have h := emitSumWires_length_le b ((List.finRange C).map fun q ↦
        blocks.2 (⟨i.val / m, by
          have hi : i.val < n := i.isLt
          have hRm : n ≤ R * m := by
            have hdiv := Nat.div_add_mod (n + m - 1) m
            have hmod := Nat.mod_lt (n + m - 1) (by omega : 0 < m)
            dsimp only [R]; rw [mul_comm] at hdiv; omega
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩, q)
          (⟨i.val % m, Nat.mod_lt _ (by omega)⟩, r))
      simp only [List.length_map, List.length_finRange] at h
      exact le_trans h (Nat.max_le.mpr ⟨Nat.le_add_left 1 C, Nat.le_succ C⟩))
    (n * d + d * t + 1 + blocks.1.length) ((List.finRange (n * t)).map finProdFinEquiv.symm)
  simp only [List.length_map, List.length_finRange] at hs
  have hsum := Nat.add_le_add hb hs
  dsimp only [R, C] at hsum ⊢
  omega

/-- Per-block Schönhage operation cost bound in terms of `m^2 * (log (m + 2))^2`. -/
private theorem schonhageBlock_cost_le (m t k : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ schonDim k)
    (htk : t ≤ 4 ^ k) (hmin : k = 1 ∨ (2 ≤ k ∧ schonDim (k - 1) < m)) :
    ((171 * (10 * k + 1) * 10 ^ (10 * k) +
        m * t * (Nat.sqrt ((10 * k).choose k) + 1) : ℕ) : ℝ) ≤
      (10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by
  have h10_le := ten_pow_le_schonDim_sq k
  have hsum_le : m * t * (Nat.sqrt ((10 * k).choose k) + 1) ≤ 2 * (schonDim k) ^ 2 := by
    have h4_le_3 : 4 ^ k ≤ 3 ^ (9 * k) := by
      calc 4 ^ k ≤ (3 ^ 9) ^ k := Nat.pow_le_pow_left (by norm_num) k
        _ = 3 ^ (9 * k) := (pow_mul 3 9 k).symm
    have hB1 : Nat.sqrt ((10 * k).choose k) + 1 ≤ 2 * Nat.sqrt ((10 * k).choose k) := by
      have : 1 ≤ Nat.sqrt ((10 * k).choose k) := by
        rw [Nat.le_sqrt]; exact Nat.choose_pos (by omega)
      omega
    calc m * t * (Nat.sqrt ((10 * k).choose k) + 1)
        ≤ schonDim k * 3 ^ (9 * k) * (2 * Nat.sqrt ((10 * k).choose k)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hmk (le_trans htk h4_le_3)) hB1
      _ = 2 * (schonDim k) ^ 2 := by rw [schonDim_eq]; ring
  have hnat : 171 * (10 * k + 1) * 10 ^ (10 * k) +
      m * t * (Nat.sqrt ((10 * k).choose k) + 1) ≤
      1000 * (10 * k + 1) ^ 2 * (schonDim k) ^ 2 := by
    have hdim_pos : 1 ≤ (schonDim k) ^ 2 := Nat.one_le_pow 2 _ (schonDim_pos k)
    have hsq1 : 1 ≤ (10 * k + 1) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_left (171 * (10 * k + 1)) h10_le
    calc 171 * (10 * k + 1) * 10 ^ (10 * k) +
          m * t * (Nat.sqrt ((10 * k).choose k) + 1)
        ≤ 171 * (10 * k + 1) * (4 * (10 * k + 1) * (schonDim k) ^ 2) +
            2 * (schonDim k) ^ 2 := Nat.add_le_add hmul hsum_le
      _ = (684 * (10 * k + 1) ^ 2 + 2) * (schonDim k) ^ 2 := by ring
      _ ≤ 1000 * (10 * k + 1) ^ 2 * (schonDim k) ^ 2 := by nlinarith
  have hreal : ((171 * (10 * k + 1) * 10 ^ (10 * k) +
      m * t * (Nat.sqrt ((10 * k).choose k) + 1) : ℕ) : ℝ) ≤
      1000 * (10 * (k : ℝ) + 1) ^ 2 * (schonDim k : ℝ) ^ 2 := by exact_mod_cast hnat
  have hlogm_ge : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) + 2 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((m : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) h3
  rcases hmin with hk_eq | ⟨hk2, hprev_lt⟩
  · have hdim1 : (schonDim k : ℝ) ≤ (10 : ℝ) ^ 5 := by
      rw [hk_eq]; exact_mod_cast schonDim_le_ten_pow 1
    have hk_r : (k : ℝ) = 1 := by exact_mod_cast hk_eq
    have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hlogm_sq : (1 : ℝ) ≤ (Real.log ((m : ℝ) + 2)) ^ 2 := by nlinarith
    rw [hk_r] at hreal
    calc _ ≤ 1000 * (10 * 1 + 1) ^ 2 * ((10 : ℝ) ^ 5) ^ 2 :=
          le_trans hreal (by gcongr)
      _ ≤ (10 : ℝ) ^ 24 * 1 * 1 := by norm_num
      _ ≤ (10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by
          nlinarith [hm_sq, hlogm_sq]
  · have hdim_le : (schonDim k : ℝ) ≤ 5000000 * (m : ℝ) := by
      have h2 := schonDim_succ_le (k - 1)
      rw [Nat.sub_add_cancel (by omega)] at h2
      exact_mod_cast le_trans h2 (Nat.mul_le_mul_left _ hprev_lt.le)
    have hk_le_log : (k : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
      have h3_le : 3 ^ (9 * (k - 1)) ≤ schonDim (k - 1) := by
        have h1 : 1 ≤ Nat.sqrt ((10 * (k - 1)).choose (k - 1)) := by
          rw [Nat.le_sqrt]; exact Nat.choose_pos (by omega)
        calc 3 ^ (9 * (k - 1)) = 1 * 3 ^ (9 * (k - 1)) := (one_mul _).symm
          _ ≤ schonDim (k - 1) := by rw [schonDim_eq]; exact Nat.mul_le_mul_right _ h1
      have h3_lt_m : ((3 : ℝ) ^ (9 * (k - 1))) ≤ (m : ℝ) + 2 := by
        have : 3 ^ (9 * (k - 1)) ≤ m + 2 := by omega
        exact_mod_cast this
      have hexp_le : Real.exp ((k : ℝ) / 2) ≤ (3 : ℝ) ^ (9 * (k - 1)) := by
        have h1 : Real.exp 1 ≤ (3 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h2 : (k : ℝ) / 2 ≤ (9 * (k - 1) : ℕ) := by
          have : k ≤ 2 * (9 * (k - 1)) := by omega
          have hreal : (k : ℝ) ≤ 2 * ((9 * (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        calc Real.exp ((k : ℝ) / 2) ≤ Real.exp ((9 * (k - 1) : ℕ) : ℝ) :=
              Real.exp_le_exp.mpr h2
          _ = (Real.exp 1) ^ (9 * (k - 1)) := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (3 : ℝ) ^ (9 * (k - 1)) := pow_le_pow_left₀ (Real.exp_pos 1).le h1 _
      have hlog : (k : ℝ) / 2 ≤ Real.log ((m : ℝ) + 2) := by
        calc (k : ℝ) / 2 = Real.log (Real.exp ((k : ℝ) / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log ((m : ℝ) + 2) :=
              Real.log_le_log (Real.exp_pos _) (le_trans hexp_le h3_lt_m)
      linarith
    have h10k1 : 10 * (k : ℝ) + 1 ≤ 21 * Real.log ((m : ℝ) + 2) := by linarith
    calc _ ≤ 1000 * (21 * Real.log ((m : ℝ) + 2)) ^ 2 * (5000000 * (m : ℝ)) ^ 2 :=
          le_trans hreal (by gcongr)
      _ = 1000 * 21 ^ 2 * 5000000 ^ 2 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by ring
      _ ≤ (10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by
          have hconst : (1000 * 21 ^ 2 * 5000000 ^ 2 : ℝ) ≤ (10 : ℝ) ^ 24 := by norm_num
          have hm0 : 0 ≤ (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by positivity
          nlinarith

/-- **Corollary `cor:fast-matrix-multiplication` (`main.tex:347-353`)**:
For `α = 1 / 10 ≥ 0.1`, there is an absolute constant `C > 0` such that for all `n ≥ d ≥ 1` and
`t ≥ 1`, there exists a verified straight-line real arithmetic algorithm `MatMulAlgorithm n d t`
using at most `C * (n * d + n * t ^ 11) * (log (t + 2))^2` real field operations. -/
theorem fast_rectangular_matmul :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d t : ℕ), 1 ≤ d → d ≤ n → 1 ≤ t →
      ∃ alg : MatMulAlgorithm n d t,
        (alg.prog.numOps : ℝ) ≤
          C * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
  classical
  refine ⟨(10 : ℝ) ^ 28, by positivity, fun n d t hd hdn ht ↦ ?_⟩
  have hlog_ge : (1 : ℝ) ≤ Real.log ((t : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (t : ℝ) + 2 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((t : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) h3
  have hlog_sq_ge : (1 : ℝ) ≤ (Real.log ((t : ℝ) + 2)) ^ 2 := by nlinarith
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = t ^ 10 := ⟨t ^ 10, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm_def]; exact Nat.one_le_pow 10 t ht
  by_cases hdm : d ≤ m
  · refine ⟨standardMatMulAlgorithm n d t, ?_⟩
    have h1 : (standardMatMulAlgorithm n d t).prog.numOps ≤ n * t * (2 * d + 1) :=
      standardMatMulAlgorithm_numOps_le n d t
    have h2 : n * t * (2 * d + 1) ≤ 3 * n * t ^ 11 := by
      have hd3 : 2 * d + 1 ≤ 3 * t ^ 10 := by rw [hm_def] at hdm; omega
      calc n * t * (2 * d + 1) ≤ n * t * (3 * t ^ 10) := Nat.mul_le_mul_left _ hd3
        _ = 3 * n * t ^ 11 := by ring
    have h3 : ((standardMatMulAlgorithm n d t).prog.numOps : ℝ) ≤ 3 * (n : ℝ) * (t : ℝ) ^ 11 := by
      exact_mod_cast le_trans h1 h2
    have hnd : 0 ≤ (n : ℝ) * (d : ℝ) := by positivity
    have hnt : 0 ≤ (n : ℝ) * (t : ℝ) ^ 11 := by positivity
    calc ((standardMatMulAlgorithm n d t).prog.numOps : ℝ)
        ≤ 3 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11) * 1 := by linarith
      _ ≤ (10 : ℝ) ^ 28 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11) *
            (Real.log ((t : ℝ) + 2)) ^ 2 := by
          have hstep : 3 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11) ≤
              (10 : ℝ) ^ 28 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11) := by linarith
          calc 3 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11) * 1
              ≤ ((10 : ℝ) ^ 28 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11)) *
                  (Real.log ((t : ℝ) + 2)) ^ 2 :=
                mul_le_mul hstep hlog_sq_ge zero_le_one (by positivity)
            _ = _ := by ring
  · have hmd : m ≤ d := by omega
    have hmn : m ≤ n := le_trans hmd hdn
    have hex : ∃ k : ℕ, 1 ≤ k ∧ m ≤ schonDim k := exists_le_schonDim m
    let k := Nat.find hex
    have hk_spec : 1 ≤ k ∧ m ≤ schonDim k := Nat.find_spec hex
    have hk1 : 1 ≤ k := hk_spec.1
    have hmk : m ≤ schonDim k := hk_spec.2
    have htk : t ≤ 4 ^ k := by
      have hm10 : (m : ℝ) ≤ (10 : ℝ) ^ (5 * k) := by
        exact_mod_cast le_trans hmk (schonDim_le_ten_pow k)
      have ht_eq : (t : ℝ) = (m : ℝ) ^ (1 / 10 : ℝ) := by
        rw [hm_def, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t)]
        norm_num
      have hrpow : (t : ℝ) ≤ (4 : ℝ) ^ k := by
        rw [ht_eq]
        calc (m : ℝ) ^ (1 / 10 : ℝ)
            ≤ ((10 : ℝ) ^ (5 * k)) ^ (1 / 10 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg m) hm10 (by norm_num)
          _ = ((10 : ℝ) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num)]
              congr 1; push_cast; ring
          _ ≤ (4 : ℝ) ^ (k : ℝ) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (Nat.cast_nonneg k)
              rw [← Real.sqrt_eq_rpow]
              have : Real.sqrt 10 ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by norm_num)
              have h16 : Real.sqrt 16 = 4 := by
                rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              linarith
          _ = (4 : ℝ) ^ k := Real.rpow_natCast 4 k
      exact_mod_cast hrpow
    refine ⟨blockSchonhageMatMul n d t m k hm1 hmk htk, ?_⟩
    have hops := blockSchonhageMatMul_numOps_le n d t m k hm1 hmk htk
    have hR_le : (((n + m - 1) / m : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
      have h1 : (n + m - 1) / m * m ≤ n + m - 1 := Nat.div_mul_le_self _ _
      have h2 : n + m - 1 ≤ 2 * n := by omega
      have h3 : (((n + m - 1) / m : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast le_trans h1 h2
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact (le_div_iff₀ hmpos).mpr h3
    have hC_le : (((d + m - 1) / m : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (m : ℝ) := by
      have h1 : (d + m - 1) / m * m ≤ d + m - 1 := Nat.div_mul_le_self _ _
      have h2 : d + m - 1 ≤ 2 * d := by omega
      have h3 : (((d + m - 1) / m : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast le_trans h1 h2
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact (le_div_iff₀ hmpos).mpr h3
    have hblock_cost :
        ((171 * (10 * k + 1) * 10 ^ (10 * k) +
            m * t * (Nat.sqrt ((10 * k).choose k) + 1) : ℕ) : ℝ) ≤
          (10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 := by
      refine schonhageBlock_cost_le m t k hm1 hmk htk ?_
      by_cases hk_eq : k = 1
      · exact Or.inl hk_eq
      · refine Or.inr ⟨by omega, ?_⟩
        by_contra hle; push Not at hle
        exact Nat.find_min hex (m := k - 1) (by omega) ⟨by omega, hle⟩
    have hlogm_le : Real.log ((m : ℝ) + 2) ≤ 11 * Real.log ((t : ℝ) + 2) := by
      have hm2 : (m : ℝ) + 2 ≤ ((t : ℝ) + 2) ^ 11 := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have hm_eq : (m : ℝ) = (t : ℝ) ^ 10 := by rw [hm_def, Nat.cast_pow]
        rw [hm_eq]
        have h1 : (t : ℝ) ^ 10 ≤ ((t : ℝ) + 2) ^ 10 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 10
        have h2 : (3 : ℝ) ≤ (t : ℝ) + 2 := by linarith
        have h3 : (1 : ℝ) ≤ ((t : ℝ) + 2) ^ 10 := one_le_pow₀ (by linarith)
        rw [pow_succ]
        nlinarith
      calc Real.log ((m : ℝ) + 2)
          ≤ Real.log (((t : ℝ) + 2) ^ 11) := Real.log_le_log (by positivity) hm2
        _ = 11 * Real.log ((t : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have hsum_term : ((n * t * ((d + m - 1) / m + 1) : ℕ) : ℝ) ≤ 3 * (n : ℝ) * (d : ℝ) := by
      have ht_le_m : t ≤ m := by
        rw [hm_def]
        calc t = t ^ 1 := (pow_one t).symm
          _ ≤ t ^ 10 := Nat.pow_le_pow_right ht (by norm_num)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1 : (((d + m - 1) / m : ℕ) : ℝ) + 1 ≤ 3 * (d : ℝ) / (m : ℝ) := by
        have hdm_r : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
        have hdiv1 : 1 ≤ (d : ℝ) / (m : ℝ) := (one_le_div hmpos).mpr hdm_r
        have h3d : 2 * (d : ℝ) / (m : ℝ) + (d : ℝ) / (m : ℝ) = 3 * (d : ℝ) / (m : ℝ) := by ring
        linarith [hC_le, hdiv1, h3d]
      have ht_r : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast ht_le_m
      calc ((n * t * ((d + m - 1) / m + 1) : ℕ) : ℝ)
          = (n : ℝ) * (t : ℝ) * ((((d + m - 1) / m : ℕ) : ℝ) + 1) := by push_cast; ring
        _ ≤ (n : ℝ) * (m : ℝ) * (3 * (d : ℝ) / (m : ℝ)) := by gcongr
        _ = 3 * (n : ℝ) * (d : ℝ) := by field_simp [hmpos.ne']
    have hops_r : ((blockSchonhageMatMul n d t m k hm1 hmk htk).prog.numOps : ℝ) ≤
        1 + (((n + m - 1) / m : ℕ) : ℝ) * (((d + m - 1) / m : ℕ) : ℝ) *
          ((171 * (10 * k + 1) * 10 ^ (10 * k) +
            m * t * (Nat.sqrt ((10 * k).choose k) + 1) : ℕ) : ℝ) +
        ((n * t * ((d + m - 1) / m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hops
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hprod_bound :
        (((n + m - 1) / m : ℕ) : ℝ) * (((d + m - 1) / m : ℕ) : ℝ) *
          ((10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2) ≤
        4 * 121 * (10 : ℝ) ^ 24 * (n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
      have hlogsq : (Real.log ((m : ℝ) + 2)) ^ 2 ≤ 121 * (Real.log ((t : ℝ) + 2)) ^ 2 := by
        have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hpos : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
        nlinarith [hlogm_le]
      calc (((n + m - 1) / m : ℕ) : ℝ) * (((d + m - 1) / m : ℕ) : ℝ) *
              ((10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2)
          ≤ (2 * (n : ℝ) / (m : ℝ)) * (2 * (d : ℝ) / (m : ℝ)) *
              ((10 : ℝ) ^ 24 * (m : ℝ) ^ 2 * (121 * (Real.log ((t : ℝ) + 2)) ^ 2)) := by
            gcongr
        _ = 4 * 121 * (10 : ℝ) ^ 24 * (n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
            field_simp [hmpos.ne']; ring
    have hnd1 : (1 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hd hdn
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hnt0 : 0 ≤ (n : ℝ) * (t : ℝ) ^ 11 := by positivity
    have hnd_log : (n : ℝ) * (d : ℝ) ≤ (n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
      calc (n : ℝ) * (d : ℝ) = (n : ℝ) * (d : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq_ge (by positivity)
    have h1_log : (1 : ℝ) ≤ (n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 :=
      le_trans hnd1 hnd_log
    have hconst : (4 * 121 * (10 : ℝ) ^ 24 + 4 : ℝ) ≤ (10 : ℝ) ^ 28 := by norm_num
    have hmul_nd : (4 * 121 * (10 : ℝ) ^ 24 + 4) *
        ((n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2) ≤
        (10 : ℝ) ^ 28 * ((n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    have hnt_nonneg : 0 ≤ (10 : ℝ) ^ 28 * ((n : ℝ) * (t : ℝ) ^ 11) *
        (Real.log ((t : ℝ) + 2)) ^ 2 := by positivity
    calc ((blockSchonhageMatMul n d t m k hm1 hmk htk).prog.numOps : ℝ)
        ≤ 1 + 4 * 121 * (10 : ℝ) ^ 24 * (n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 +
            3 * (n : ℝ) * (d : ℝ) := by
          have hstep := mul_le_mul_of_nonneg_left hblock_cost (by positivity :
            0 ≤ (((n + m - 1) / m : ℕ) : ℝ) * (((d + m - 1) / m : ℕ) : ℝ))
          linarith [hops_r, hstep, hprod_bound, hsum_term]
      _ ≤ (4 * 121 * (10 : ℝ) ^ 24 + 4) *
            ((n : ℝ) * (d : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2) := by
          linarith [h1_log, hnd_log]
      _ ≤ (10 : ℝ) ^ 28 * ((n : ℝ) * (d : ℝ) + (n : ℝ) * (t : ℝ) ^ 11) *
            (Real.log ((t : ℝ) + 2)) ^ 2 := by
          linarith [hmul_nd, hnt_nonneg]

end Papers.arxiv_2501_01801
