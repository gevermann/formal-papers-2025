module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Quantum binary field
   multiplication with subquadratic Toffoli gate count and low space-time cost",
   arXiv:2501.16136, https://arxiv.org/abs/2501.16136. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16136.LayeredCircuit
public import Papers.arxiv_2501_16136.BinaryField
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Subquadratic Binary Field Multiplication and CNOT Linear Maps

This module implements:
1. Parallel CNOT register primitives (`maskedCnotLayer`, `regCnotLayer`) and an exact zero-ancilla
   depth-`n` pure-CNOT circuit `linearMapCnotCircuit` realizing `|c, y⟩ ↦ |c, y ⊕ M c⟩` for any
   `n × n` binary matrix `M`.
2. The Section 3.1 zero-ancilla subquadratic binary field multiplier (`zeroAncillaMultiplier` and
   its `{H, CNOT, Toffoli}` translation `zeroAncillaMultiplierToffoli`), acting on exactly `3 * n`
   qubits with at most `3 ^ Nat.clog 2 n` CCZ / Toffoli gates via the recursive Karatsuba-like
   decomposition of Theorems 1 and 2.

## Main definitions

* `Papers.arxiv_2501_16136.maskedCnotLayer`, `regCnotLayer`: parallel depth-1 CNOT register
  layers.
* `Papers.arxiv_2501_16136.linearMapCnotCircuit`: depth-`n` pure-CNOT circuit implementing
  `|c, y⟩ ↦ |c, y ⊕ M c⟩`.
* `Papers.arxiv_2501_16136.karatsubaTerms`: recursive decomposition of `g(a, b, c) + h(a, b, c')`
  on `2^k`-bit vectors into `3^k` rank-1 cubic terms.
* `Papers.arxiv_2501_16136.zeroAncillaMultiplier`, `zeroAncillaMultiplierToffoli`: Section 3.1
  zero-ancilla `GF(2^n)` multiplier on `3 * n` qubits with `≤ 3 ^ Nat.clog 2 n` CCZ/Toffoli gates.

## Main results

* `Papers.arxiv_2501_16136.eval_linearMapCnotCircuit_ket`, `depth_linearMapCnotCircuit`: exact
  semantics and depth `n` of `linearMapCnotCircuit`.
* `Papers.arxiv_2501_16136.eval_zeroAncillaMultiplier_ket`, `cczCount_zeroAncillaMultiplier_le`:
  Section 3.1 zero-ancilla subquadratic multiplier correctness and CCZ bound `≤ 3 ^ Nat.clog 2 n`.
* `Papers.arxiv_2501_16136.le_pow_clog_two`, `two_pow_succ`: shared power-of-two arithmetic
  identities used across the recursive Theorem 1/2 padding and multiplier modules.
-/

public section

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Polynomial Finset

/-! ### Bit-ring and `Nat.clog` helper lemmas -/

theorem bitEquiv_zero : bitEquiv (0 : ZMod 2) = false := by
  rw [← bitEquiv_symm_false]
  exact bitEquiv.apply_symm_apply false

theorem bitEquiv_one : bitEquiv (1 : ZMod 2) = true := by
  rw [← bitEquiv_symm_true]
  exact bitEquiv.apply_symm_apply true

theorem bitEquiv_add (x y : ZMod 2) : bitEquiv (x + y) = (bitEquiv x ^^ bitEquiv y) := by
  rw [map_add]
  cases bitEquiv x <;> cases bitEquiv y <;> rfl

theorem bitEquiv_symm_xor (a b : Bool) :
    bitEquiv.symm (a ^^ b) = bitEquiv.symm a + bitEquiv.symm b := by
  cases a <;> cases b <;>
    simp [bitEquiv_symm_false, bitEquiv_symm_true, show (1 : ZMod 2) + 1 = 0 by decide]

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

theorem zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl h

theorem le_pow_clog_two (n : ℕ) : n ≤ 2 ^ Nat.clog 2 n :=
  Nat.le_pow_clog (by omega) n

theorem pow_clog_two_le_two_mul_pred {n : ℕ} (hn : 1 < n) :
    2 ^ Nat.clog 2 n ≤ 2 * (n - 1) := by
  have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) hn
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mp (Nat.sub_lt hpos (by omega : 0 < 1))
  have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ']
  omega

theorem pow_clog_two_lt_two_mul {n : ℕ} (hn : 0 < n) : 2 ^ Nat.clog 2 n < 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp
  · have h := pow_clog_two_le_two_mul_pred (by omega : 1 < n)
    omega

theorem pow_clog_two_sub_lt {n : ℕ} (hn : 0 < n) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 n) (hge : ¬ i < n) : i - n < n - 1 := by
  by_cases h1 : n = 1
  · subst h1; simp at hi; omega
  · have h := pow_clog_two_le_two_mul_pred (by omega : 1 < n)
    omega

/-! ### Parallel CNOT register layers and general depth-`n` linear maps -/

private theorem pairwise_masked_cnots {m N : ℕ} (mask : Fin m → Bool)
    (ctrl tgt : Fin m ↪ Fin N) (hdisj : ∀ i j, ctrl i ≠ tgt j) :
    ((List.finRange m).filterMap fun i ↦
        if mask i then some (PaperGate.cnot (ctrl i) (tgt i) (hdisj i i)) else none).Pairwise
      fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires := by
  have hsub : ∀ l : List (Fin m), l.Nodup →
      (l.filterMap fun i ↦
        if mask i then some (PaperGate.cnot (ctrl i) (tgt i) (hdisj i i)) else none).Pairwise
        fun g₁ g₂ ↦ Disjoint g₁.wires g₂.wires := by
    intro l hnd
    induction hnd with
    | nil => exact List.Pairwise.nil
    | @cons a l ha _ ih =>
      simp only [List.filterMap_cons]
      cases hma : mask a
      · simpa using ih
      · simp only [↓reduceIte, List.pairwise_cons]
        refine ⟨?_, ih⟩
        intro g' hg'
        rw [List.mem_filterMap] at hg'
        rcases hg' with ⟨b, hb, hgb⟩
        have hne : a ≠ b := ha b hb
        split_ifs at hgb with hmb
        simp only [Option.some.injEq] at hgb
        subst hgb
        simp only [PaperGate.wires_cnot, Finset.disjoint_insert_left, Finset.mem_insert,
          Finset.mem_singleton, Finset.disjoint_singleton_left, not_or]
        exact ⟨⟨ctrl.injective.ne hne, hdisj a b⟩,
          ⟨(hdisj b a).symm, tgt.injective.ne hne⟩⟩
  exact hsub (List.finRange m) (List.nodup_finRange m)

/-- A depth-1 parallel layer applying `CNOT(ctrl i, tgt i)` for every `i : Fin m` with
`mask i = true`, where the control and target registers are disjoint. -/
def maskedCnotLayer {m N : ℕ} (mask : Fin m → Bool)
    (ctrl tgt : Fin m ↪ Fin N) (hdisj : ∀ i j, ctrl i ≠ tgt j) : GateLayer N :=
  ⟨(List.finRange m).filterMap fun i ↦
      if mask i then some (PaperGate.cnot (ctrl i) (tgt i) (hdisj i i)) else none,
    pairwise_masked_cnots mask ctrl tgt hdisj⟩

theorem isCnotOnly_maskedCnotLayer {m N : ℕ} (mask : Fin m → Bool)
    (ctrl tgt : Fin m ↪ Fin N) (hdisj : ∀ i j, ctrl i ≠ tgt j) :
    (maskedCnotLayer mask ctrl tgt hdisj).IsCnotOnly := by
  apply GateLayer.isCnotOnly_mk
  intro g hg
  rw [List.mem_filterMap] at hg
  rcases hg with ⟨i, _, hgi⟩
  split_ifs at hgi
  simp only [Option.some.injEq] at hgi
  subst hgi
  simp

theorem wires_maskedCnotLayer_subset {m N : ℕ} (mask : Fin m → Bool)
    (ctrl tgt : Fin m ↪ Fin N) (hdisj : ∀ i j, ctrl i ≠ tgt j) :
    (maskedCnotLayer mask ctrl tgt hdisj).wires ⊆
      Finset.univ.map ctrl ∪ Finset.univ.map tgt := by
  intro w hw
  rw [GateLayer.mem_wires_iff] at hw
  rcases hw with ⟨g, hg, hwg⟩
  change g ∈ (List.finRange m).filterMap _ at hg
  rw [List.mem_filterMap] at hg
  rcases hg with ⟨i, _, hgi⟩
  split_ifs at hgi
  simp only [Option.some.injEq] at hgi
  subst hgi
  simp only [PaperGate.wires_cnot, Finset.mem_insert, Finset.mem_singleton] at hwg
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
  rcases hwg with rfl | rfl
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- Exact computational-basis action of `maskedCnotLayer`. -/
theorem eval_maskedCnotLayer_ket {m N : ℕ} (mask : Fin m → Bool)
    (ctrl tgt : Fin m ↪ Fin N) (hdisj : ∀ i j, ctrl i ≠ tgt j) (x : Fin N → Bool) :
    (maskedCnotLayer mask ctrl tgt hdisj).eval (ket x) =
      ket (glue tgt (fun i ↦ if mask i then x (tgt i) ^^ x (ctrl i) else x (tgt i)) x) := by
  induction m generalizing x with
  | zero =>
    have hL : maskedCnotLayer mask ctrl tgt hdisj = GateLayer.empty N :=
      GateLayer.ext (by simp [maskedCnotLayer, GateLayer.gates_empty])
    rw [hL, GateLayer.eval_empty]
    apply congr_arg ket
    funext w
    exact (glue_of_not tgt _ x (fun i ↦ Fin.elim0 i)).symm
  | succ m ih =>
    let ctrl' : Fin m ↪ Fin N := (Fin.succEmb m).trans ctrl
    let tgt' : Fin m ↪ Fin N := (Fin.succEmb m).trans tgt
    let mask' : Fin m → Bool := mask ∘ Fin.succ
    have hdisj' : ∀ i j, ctrl' i ≠ tgt' j := fun i j ↦ hdisj i.succ j.succ
    have htail :
        (((List.finRange m).map Fin.succ).filterMap fun i ↦
          if mask i then some (PaperGate.cnot (ctrl i) (tgt i) (hdisj i i)) else none) =
        (maskedCnotLayer mask' ctrl' tgt' hdisj').gates := by
      simp [maskedCnotLayer, List.filterMap_map, Function.comp_def, mask', ctrl', tgt']
    cases hm0 : mask 0 with
    | false =>
      have hL : maskedCnotLayer mask ctrl tgt hdisj =
          maskedCnotLayer mask' ctrl' tgt' hdisj' :=
        GateLayer.ext (by
          simp only [maskedCnotLayer, List.finRange_succ, List.filterMap_cons, hm0,
            Bool.false_eq_true, ↓reduceIte, htail])
      rw [hL, ih mask' ctrl' tgt' hdisj' x]
      congr 1
      funext w
      by_cases hw0 : w = tgt 0
      · subst hw0
        have hnot : ∀ i : Fin m, tgt' i ≠ tgt 0 := fun i ↦ tgt.injective.ne (Fin.succ_ne_zero i)
        rw [glue_of_not tgt' _ x hnot, glue_apply_emb, hm0]
        rfl
      · by_cases hwt : ∃ i : Fin m, tgt' i = w
        · rcases hwt with ⟨i, rfl⟩
          rw [glue_apply_emb]
          change (if mask' i then x (tgt' i) ^^ x (ctrl' i) else x (tgt' i)) =
            glue tgt _ x (tgt i.succ)
          rw [glue_apply_emb]
          rfl
        · have hnot' : ∀ i : Fin m, tgt' i ≠ w := fun i hi ↦ hwt ⟨i, hi⟩
          have hnot : ∀ i : Fin (m + 1), tgt i ≠ w :=
            Fin.cases (Ne.symm hw0) hnot'
          rw [glue_of_not tgt' _ x hnot', glue_of_not tgt _ x hnot]
    | true =>
      have hg : (maskedCnotLayer mask ctrl tgt hdisj).gates =
          PaperGate.cnot (ctrl 0) (tgt 0) (hdisj 0 0) ::
            (maskedCnotLayer mask' ctrl' tgt' hdisj').gates := by
        simp only [maskedCnotLayer, List.finRange_succ, List.filterMap_cons, hm0, ↓reduceIte, htail]
      have heval : (maskedCnotLayer mask ctrl tgt hdisj).eval (ket x) =
          (maskedCnotLayer mask' ctrl' tgt' hdisj').eval
            ((PaperGate.cnot (ctrl 0) (tgt 0) (hdisj 0 0)).toPlacedGate.eval (ket x)) := by
        have hmk : maskedCnotLayer mask ctrl tgt hdisj =
            ⟨PaperGate.cnot (ctrl 0) (tgt 0) (hdisj 0 0) ::
              (maskedCnotLayer mask' ctrl' tgt' hdisj').gates,
              hg ▸ (maskedCnotLayer mask ctrl tgt hdisj).disjoint⟩ :=
          GateLayer.ext hg
        rw [hmk, GateLayer.eval_mk_cons]
      rw [heval, PaperGate.eval_cnot_ket, ih mask' ctrl' tgt' hdisj']
      congr 1
      funext w
      set x' := Function.update x (tgt 0) (x (tgt 0) ^^ x (ctrl 0))
      by_cases hw0 : w = tgt 0
      · subst hw0
        have hnot : ∀ i : Fin m, tgt' i ≠ tgt 0 := fun i ↦ tgt.injective.ne (Fin.succ_ne_zero i)
        rw [glue_of_not tgt' _ x' hnot, glue_apply_emb]
        simp [x', hm0, Bool.xor_comm]
      · by_cases hwt : ∃ i : Fin m, tgt' i = w
        · rcases hwt with ⟨i, rfl⟩
          rw [glue_apply_emb]
          have hne1 : tgt' i ≠ tgt 0 := tgt.injective.ne (Fin.succ_ne_zero i)
          have hne2 : ctrl' i ≠ tgt 0 := hdisj i.succ 0
          simp only [x', Function.update_of_ne hne1, Function.update_of_ne hne2]
          change (if mask' i then x (tgt' i) ^^ x (ctrl' i) else x (tgt' i)) =
            glue tgt _ x (tgt i.succ)
          rw [glue_apply_emb]
          rfl
        · have hnot' : ∀ i : Fin m, tgt' i ≠ w := fun i hi ↦ hwt ⟨i, hi⟩
          have hnot : ∀ i : Fin (m + 1), tgt i ≠ w :=
            Fin.cases (Ne.symm hw0) hnot'
          rw [glue_of_not tgt' _ x' hnot', glue_of_not tgt _ x hnot]
          exact Function.update_of_ne hw0 _ x

/-- Parallel depth-1 CNOT layer adding register `ctrl` bitwise into disjoint register `tgt`. -/
def regCnotLayer {m N : ℕ} (ctrl tgt : Fin m ↪ Fin N)
    (hdisj : ∀ i j, ctrl i ≠ tgt j) : GateLayer N :=
  maskedCnotLayer (fun _ ↦ true) ctrl tgt hdisj

theorem isCnotOnly_regCnotLayer {m N : ℕ} (ctrl tgt : Fin m ↪ Fin N)
    (hdisj : ∀ i j, ctrl i ≠ tgt j) : (regCnotLayer ctrl tgt hdisj).IsCnotOnly :=
  isCnotOnly_maskedCnotLayer _ ctrl tgt hdisj

theorem wires_regCnotLayer_subset {m N : ℕ} (ctrl tgt : Fin m ↪ Fin N)
    (hdisj : ∀ i j, ctrl i ≠ tgt j) :
    (regCnotLayer ctrl tgt hdisj).wires ⊆ Finset.univ.map ctrl ∪ Finset.univ.map tgt :=
  wires_maskedCnotLayer_subset _ ctrl tgt hdisj

theorem eval_regCnotLayer_ket {m N : ℕ} (ctrl tgt : Fin m ↪ Fin N)
    (hdisj : ∀ i j, ctrl i ≠ tgt j) (x : Fin N → Bool) :
    (regCnotLayer ctrl tgt hdisj).eval (ket x) =
      ket (glue tgt (fun i ↦ x (tgt i) ^^ x (ctrl i)) x) := by
  simpa [regCnotLayer] using eval_maskedCnotLayer_ket (fun _ ↦ true) ctrl tgt hdisj x

/-- Cyclic shift bijection `i ↦ (i + t) mod n` on `Fin n` (valid for all `n : ℕ`). -/
def finShiftEquiv {n : ℕ} (t : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨((i : ℕ) + (t : ℕ)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  invFun j :=
    ⟨((j : ℕ) + (n - (t : ℕ))) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  left_inv i := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le (le_of_lt t.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv j := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt t.isLt),
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Cyclic-shift depth-1 CNOT layer for shift `t : Fin n` in `linearMapCnotCircuit`. -/
def linearMapShiftLayer {n N : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (src dst : Fin n ↪ Fin N) (hdisj : ∀ j i, src j ≠ dst i) (t : Fin n) : GateLayer N :=
  maskedCnotLayer (fun i ↦ bitEquiv (M i (finShiftEquiv t i)))
    ((finShiftEquiv t).toEmbedding.trans src) dst (fun i j ↦ hdisj (finShiftEquiv t i) j)

/-- Exact zero-ancilla pure-CNOT circuit of depth `n` implementing `|c, y⟩ ↦ |c, y ⊕ M c⟩` for any
`n × n` binary matrix `M` across disjoint registers `src` and `dst`. -/
def linearMapCnotCircuit {n N : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (src dst : Fin n ↪ Fin N) (hdisj : ∀ j i, src j ≠ dst i) : LayeredCircuit N :=
  ⟨(List.finRange n).map (linearMapShiftLayer M src dst hdisj)⟩

theorem depth_linearMapCnotCircuit {n N : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (src dst : Fin n ↪ Fin N) (hdisj : ∀ j i, src j ≠ dst i) :
    (linearMapCnotCircuit M src dst hdisj).depth = n := by
  rw [linearMapCnotCircuit, LayeredCircuit.depth_mk, List.length_map, List.length_finRange]

theorem isCnotOnly_linearMapCnotCircuit {n N : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (src dst : Fin n ↪ Fin N) (hdisj : ∀ j i, src j ≠ dst i) :
    (linearMapCnotCircuit M src dst hdisj).IsCnotOnly := by
  apply LayeredCircuit.isCnotOnly_mk
  intro L hL
  rw [List.mem_map] at hL
  rcases hL with ⟨t, _, rfl⟩
  exact isCnotOnly_maskedCnotLayer _ _ _ _

theorem wires_linearMapCnotCircuit_subset {n N : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (src dst : Fin n ↪ Fin N) (hdisj : ∀ j i, src j ≠ dst i) :
    (linearMapCnotCircuit M src dst hdisj).wires ⊆
      Finset.univ.map src ∪ Finset.univ.map dst := by
  intro w hw
  rw [LayeredCircuit.mem_wires_iff] at hw
  rcases hw with ⟨L, hL, hwL⟩
  change L ∈ (List.finRange n).map (linearMapShiftLayer M src dst hdisj) at hL
  rw [List.mem_map] at hL
  rcases hL with ⟨t, _, rfl⟩
  unfold linearMapShiftLayer at hwL
  have hsub := wires_maskedCnotLayer_subset _ _ _ _ hwL
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hsub ⊢
  rcases hsub with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨finShiftEquiv t i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- Exact computational-basis action of `linearMapCnotCircuit`: XORs `M *ᵥ (x ∘ src)` into `dst`
while leaving all other wires unchanged. -/
theorem eval_linearMapCnotCircuit_ket {n N : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (src dst : Fin n ↪ Fin N) (hdisj : ∀ j i, src j ≠ dst i) (x : Fin N → Bool) :
    (linearMapCnotCircuit M src dst hdisj).eval (ket x) =
      ket (glue dst
        (fun i ↦ x (dst i) ^^ bitEquiv ((M *ᵥ (fun j ↦ bitEquiv.symm (x (src j)))) i)) x) := by
  have hlist : ∀ (ts : List (Fin n)) (y : Fin N → Bool),
      (⟨ts.map (linearMapShiftLayer M src dst hdisj)⟩ : LayeredCircuit N).eval (ket y) =
        ket (glue dst (fun i ↦ y (dst i) ^^
          bitEquiv ((ts.map fun t ↦
            M i (finShiftEquiv t i) * bitEquiv.symm (y (src (finShiftEquiv t i)))).sum)) y) := by
    intro ts
    induction ts with
    | nil =>
      intro y
      simp only [List.map_nil, LayeredCircuit.eval_nil, List.sum_nil, bitEquiv_zero, Bool.xor_false]
      congr 1
      funext w
      by_cases hw : ∃ i, dst i = w
      · rcases hw with ⟨i, rfl⟩; simp [glue_apply_emb]
      · exact (glue_of_not dst _ y (fun i hi ↦ hw ⟨i, hi⟩)).symm
    | cons t ts ih =>
      intro y
      simp only [List.map_cons, LayeredCircuit.eval_cons]
      have hstep : (linearMapShiftLayer M src dst hdisj t).eval (ket y) =
          ket (glue dst (fun i ↦ if bitEquiv (M i (finShiftEquiv t i)) then
            y (dst i) ^^ y (src (finShiftEquiv t i)) else y (dst i)) y) := by
        unfold linearMapShiftLayer
        simpa [Function.Embedding.trans_apply] using
          eval_maskedCnotLayer_ket (fun i ↦ bitEquiv (M i (finShiftEquiv t i)))
            ((finShiftEquiv t).toEmbedding.trans src) dst
            (fun i j ↦ hdisj (finShiftEquiv t i) j) y
      rw [hstep, ih]
      congr 1
      funext w
      set y' := glue dst (fun i ↦ if bitEquiv (M i (finShiftEquiv t i)) then
        y (dst i) ^^ y (src (finShiftEquiv t i)) else y (dst i)) y
      have hsrc : ∀ j : Fin n, y' (src j) = y (src j) := fun j ↦
        glue_of_not dst _ y (fun i hi ↦ hdisj j i hi.symm)
      by_cases hw : ∃ i, dst i = w
      · rcases hw with ⟨i, rfl⟩
        rw [glue_apply_emb, glue_apply_emb]
        simp_rw [hsrc]
        have hd : y' (dst i) = (y (dst i) ^^
            bitEquiv (M i (finShiftEquiv t i) * bitEquiv.symm (y (src (finShiftEquiv t i))))) := by
          simp only [y', glue_apply_emb]
          have hbit : ∀ (m : ZMod 2) (a b : Bool),
              (if bitEquiv m = true then a ^^ b else a) =
                (a ^^ bitEquiv (m * bitEquiv.symm b)) := by
            intro m a b
            rw [← bitEquiv.symm_apply_apply m]
            generalize bitEquiv m = u
            cases u <;> simp [bitEquiv_symm_false, bitEquiv_symm_true, bitEquiv_zero]
          exact hbit _ _ _
        rw [hd, List.sum_cons, bitEquiv_add, Bool.xor_assoc]
      · have hnot : ∀ i, dst i ≠ w := fun i hi ↦ hw ⟨i, hi⟩
        rw [glue_of_not dst _ y' hnot, glue_of_not dst _ y hnot]
        exact glue_of_not dst _ y hnot
  rw [linearMapCnotCircuit, hlist]
  congr 1
  funext w
  by_cases hw : ∃ i, dst i = w
  · rcases hw with ⟨i, rfl⟩
    rw [glue_apply_emb, glue_apply_emb]
    congr 2
    have hsum : ((List.finRange n).map fun t ↦
        M i (finShiftEquiv t i) * bitEquiv.symm (x (src (finShiftEquiv t i)))).sum =
        ∑ t : Fin n, M i (finShiftEquiv t i) * bitEquiv.symm (x (src (finShiftEquiv t i))) := by
      rw [Fin.sum_univ_def]
    rw [hsum]
    change (∑ t : Fin n, M i (finShiftEquiv t i) * bitEquiv.symm (x (src (finShiftEquiv t i)))) =
      ∑ j : Fin n, M i j * bitEquiv.symm (x (src j))
    refine Fintype.sum_equiv (finShiftEquiv i) _ _ fun t ↦ ?_
    have hcomm : finShiftEquiv t i = finShiftEquiv i t := by
      apply Fin.ext; simp [finShiftEquiv, add_comm]
    rw [hcomm]
  · have hnot : ∀ i, dst i ≠ w := fun i hi ↦ hw ⟨i, hi⟩
    rw [glue_of_not dst _ x hnot, glue_of_not dst _ x hnot]

/-! ### Section 3.1: Recursive Karatsuba Decomposition and Zero-Ancilla Multiplier -/

/-- A rank-1 trilinear term `(ma · a) * (mb · b) * (mc · c + mc' · c')` over `ZMod 2`. -/
@[ext]
structure FourLinearTerm (m : ℕ) where
  /-- Linear mask on register `a`. -/
  ma : Fin m → ZMod 2
  /-- Linear mask on register `b`. -/
  mb : Fin m → ZMod 2
  /-- Linear mask on register `c`. -/
  mc : Fin m → ZMod 2
  /-- Linear mask on register `c'`. -/
  mc' : Fin m → ZMod 2

/-- Evaluate a `FourLinearTerm m` on `(a, b, c, c')`. -/
def FourLinearTerm.eval {m : ℕ} (t : FourLinearTerm m) (a b c c' : Fin m → ZMod 2) : ZMod 2 :=
  (t.ma ⬝ᵥ a) * (t.mb ⬝ᵥ b) * (t.mc ⬝ᵥ c + t.mc' ⬝ᵥ c')

/-- Concatenate two length-`m` vectors into a length-`2 * m` vector matching `leftHalf` /
`rightHalf`. -/
def concatVec {m : ℕ} (u v : Fin m → ZMod 2) : Fin (2 * m) → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) < m then u ⟨i, h⟩ else v ⟨(i : ℕ) - m, by omega⟩

theorem concatVec_dotProduct {m : ℕ} (u v : Fin m → ZMod 2) (x : Fin (2 * m) → ZMod 2) :
    concatVec u v ⬝ᵥ x = u ⬝ᵥ leftHalf x + v ⬝ᵥ rightHalf x := by
  simp only [dotProduct]
  have hrew : (∑ i : Fin (2 * m), concatVec u v i * x i) =
      ∑ k ∈ Finset.range (m + m),
        if h : k < 2 * m then concatVec u v ⟨k, h⟩ * x ⟨k, h⟩ else 0 := by
    have hr : Finset.range (m + m) = Finset.range (2 * m) := by congr 1; omega
    rw [hr, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hrew, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < 2 * m := by omega
    simp [hi, concatVec, i.isLt, leftHalf_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : m + (i : ℕ) < 2 * m := by omega
    have hi2 : ¬ m + (i : ℕ) < m := by omega
    simp only [hi1, ↓reduceDIte, concatVec, hi2, Nat.add_sub_cancel_left, rightHalf_apply, Fin.eta]

/-- Power-of-two successor identity `2 ^ (k + 1) = 2 * 2 ^ k`. -/
theorem two_pow_succ (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'

/-- Lift a length-`2^k` pair `(u, v)` to a length-`2^(k+1)` vector via `finCongr`. -/
def liftHalfVec {k : ℕ} (u v : Fin (2 ^ k) → ZMod 2) : Fin (2 ^ (k + 1)) → ZMod 2 :=
  fun i ↦ concatVec u v (finCongr (two_pow_succ k) i)

theorem liftHalfVec_dotProduct {k : ℕ} (u v : Fin (2 ^ k) → ZMod 2)
    (x : Fin (2 ^ (k + 1)) → ZMod 2) :
    liftHalfVec u v ⬝ᵥ x =
      u ⬝ᵥ leftHalf (x ∘ (finCongr (two_pow_succ k)).symm) +
      v ⬝ᵥ rightHalf (x ∘ (finCongr (two_pow_succ k)).symm) := by
  rw [← concatVec_dotProduct]
  unfold dotProduct liftHalfVec
  exact Fintype.sum_equiv (finCongr (two_pow_succ k)) _ _ fun i ↦ by simp

private theorem polyG_finCongr {m n : ℕ} (h : m = n) (a b c : Fin m → ZMod 2) :
    polyG a b c =
      polyG (a ∘ (finCongr h).symm) (b ∘ (finCongr h).symm) (c ∘ (finCongr h).symm) := by
  subst h; rfl

private theorem polyH_finCongr {m n : ℕ} (h : m = n) (a b c' : Fin m → ZMod 2) :
    polyH a b c' =
      polyH (a ∘ (finCongr h).symm) (b ∘ (finCongr h).symm) (c' ∘ (finCongr h).symm) := by
  subst h; rfl

/-- Recursive Karatsuba decomposition (Theorem 1) of `g(a, b, c) + h(a, b, c')` on `2^k`-bit
vectors into `3^k` rank-1 cubic terms. -/
def karatsubaTerms : (k : ℕ) → List (FourLinearTerm (2 ^ k))
  | 0 => [⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩]
  | k + 1 =>
      (karatsubaTerms k).flatMap fun t ↦
        [⟨liftHalfVec t.ma t.ma, liftHalfVec t.mb t.mb,
            liftHalfVec 0 t.mc, liftHalfVec t.mc' 0⟩,
         ⟨liftHalfVec 0 t.ma, liftHalfVec 0 t.mb,
            liftHalfVec 0 t.mc, liftHalfVec (t.mc + t.mc') t.mc'⟩,
         ⟨liftHalfVec t.ma 0, liftHalfVec t.mb 0,
            liftHalfVec t.mc (t.mc + t.mc'), liftHalfVec t.mc' 0⟩]

theorem length_karatsubaTerms (k : ℕ) : (karatsubaTerms k).length = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [karatsubaTerms, List.length_flatMap]
    have hconst : ((karatsubaTerms k).map fun _ ↦ (3 : ℕ)).sum = 3 * (karatsubaTerms k).length := by
      simp [mul_comm]
    calc
      ((karatsubaTerms k).map fun _ ↦ 3).sum = 3 * (karatsubaTerms k).length := hconst
      _ = 3 * 3 ^ k := by rw [ih]
      _ = 3 ^ (k + 1) := by rw [Nat.pow_succ']

theorem sum_karatsubaTerms (k : ℕ) (a b c c' : Fin (2 ^ k) → ZMod 2) :
    ((karatsubaTerms k).map fun t ↦ t.eval a b c c').sum = polyG a b c + polyH a b c' := by
  induction k with
  | zero =>
    rw [gf_mult_one]
    simp only [karatsubaTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      FourLinearTerm.eval, dotProduct, one_mul, zero_mul, Finset.sum_const_zero]
    change (∑ x : Fin 1, a x) * (∑ x : Fin 1, b x) * (∑ x : Fin 1, c x) = a 0 * b 0 * c 0
    simp
  | succ k ih =>
    set e := finCongr (two_pow_succ k)
    set a' := a ∘ e.symm
    set b' := b ∘ e.symm
    set c'' := c ∘ e.symm
    set c''' := c' ∘ e.symm
    have hflat : ∀ (ts : List (FourLinearTerm (2 ^ k))),
        ((ts.flatMap fun t ↦
          [(⟨liftHalfVec t.ma t.ma, liftHalfVec t.mb t.mb,
              liftHalfVec 0 t.mc, liftHalfVec t.mc' 0⟩ : FourLinearTerm (2 ^ (k + 1))),
           ⟨liftHalfVec 0 t.ma, liftHalfVec 0 t.mb,
              liftHalfVec 0 t.mc, liftHalfVec (t.mc + t.mc') t.mc'⟩,
           ⟨liftHalfVec t.ma 0, liftHalfVec t.mb 0,
              liftHalfVec t.mc (t.mc + t.mc'), liftHalfVec t.mc' 0⟩]).map
          fun s ↦ s.eval a b c c').sum =
        (ts.map fun t ↦ t.eval (leftHalf a' + rightHalf a') (leftHalf b' + rightHalf b')
            (rightHalf c'') (leftHalf c''')).sum +
        (ts.map fun t ↦ t.eval (rightHalf a') (rightHalf b')
            (leftHalf c''' + rightHalf c'') (leftHalf c''' + rightHalf c''')).sum +
        (ts.map fun t ↦ t.eval (leftHalf a') (leftHalf b')
            (leftHalf c'' + rightHalf c'') (leftHalf c''' + rightHalf c'')).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts iht =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.map_nil, List.sum_nil, add_zero, iht]
        have ht1 : (⟨liftHalfVec t.ma t.ma, liftHalfVec t.mb t.mb,
            liftHalfVec 0 t.mc, liftHalfVec t.mc' 0⟩ : FourLinearTerm (2 ^ (k + 1))).eval
            a b c c' =
            t.eval (leftHalf a' + rightHalf a') (leftHalf b' + rightHalf b')
              (rightHalf c'') (leftHalf c''') := by
          simp only [FourLinearTerm.eval, liftHalfVec_dotProduct, zero_dotProduct, zero_add,
            add_zero, dotProduct_add, a', b', c'', c''', e]
        have ht2 : (⟨liftHalfVec 0 t.ma, liftHalfVec 0 t.mb,
            liftHalfVec 0 t.mc, liftHalfVec (t.mc + t.mc') t.mc'⟩ :
            FourLinearTerm (2 ^ (k + 1))).eval a b c c' =
            t.eval (rightHalf a') (rightHalf b')
              (leftHalf c''' + rightHalf c'') (leftHalf c''' + rightHalf c''') := by
          simp only [FourLinearTerm.eval, liftHalfVec_dotProduct, zero_dotProduct, zero_add,
            dotProduct_add, add_dotProduct, a', b', c'', c''', e]
          ring
        have ht3 : (⟨liftHalfVec t.ma 0, liftHalfVec t.mb 0,
            liftHalfVec t.mc (t.mc + t.mc'), liftHalfVec t.mc' 0⟩ :
            FourLinearTerm (2 ^ (k + 1))).eval a b c c' =
            t.eval (leftHalf a') (leftHalf b')
              (leftHalf c'' + rightHalf c'') (leftHalf c''' + rightHalf c'') := by
          simp only [FourLinearTerm.eval, liftHalfVec_dotProduct, zero_dotProduct, add_zero,
            dotProduct_add, add_dotProduct, a', b', c'', c''', e]
          ring
        rw [ht1, ht2, ht3]
        ring
    rw [karatsubaTerms, hflat, ih, ih, ih,
      polyG_finCongr (two_pow_succ k), polyH_finCongr (two_pow_succ k),
      gf_mult_even a' b' c'' c''']

/-- Pack three `n`-bit registers `(a, b, c)` onto `3 * n` qubits. -/
def pack3 {n : ℕ} (a b c : Fin n → Bool) : Fin (3 * n) → Bool :=
  fun w ↦
    if h1 : (w : ℕ) < n then a ⟨w, h1⟩
    else if h2 : (w : ℕ) < 2 * n then b ⟨(w : ℕ) - n, by omega⟩
    else c ⟨(w : ℕ) - 2 * n, by omega⟩

/-- Register `A` embedding into `3 * n` qubits (`0 .. n-1`). -/
def embA3 (n : ℕ) : Fin n ↪ Fin (3 * n) :=
  ⟨fun i ↦ ⟨i, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h)⟩

/-- Register `B` embedding into `3 * n` qubits (`n .. 2n-1`). -/
def embB3 (n : ℕ) : Fin n ↪ Fin (3 * n) :=
  ⟨fun i ↦ ⟨n + i, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congr_arg Fin.val h; dsimp at this; omega)⟩

/-- Register `C` embedding into `3 * n` qubits (`2n .. 3n-1`). -/
def embC3 (n : ℕ) : Fin n ↪ Fin (3 * n) :=
  ⟨fun i ↦ ⟨2 * n + i, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congr_arg Fin.val h; dsimp at this; omega)⟩

@[simp]
theorem val_embA3 (n : ℕ) (i : Fin n) : ((embA3 n i : Fin (3 * n)) : ℕ) = i := by rfl

@[simp]
theorem val_embB3 (n : ℕ) (i : Fin n) : ((embB3 n i : Fin (3 * n)) : ℕ) = n + i := by rfl

@[simp]
theorem val_embC3 (n : ℕ) (i : Fin n) : ((embC3 n i : Fin (3 * n)) : ℕ) = 2 * n + i := by rfl

theorem pack3_embA3 {n : ℕ} (a b c : Fin n → Bool) (i : Fin n) :
    pack3 a b c (embA3 n i) = a i := by
  simp [pack3, i.isLt]

theorem pack3_embB3 {n : ℕ} (a b c : Fin n → Bool) (i : Fin n) :
    pack3 a b c (embB3 n i) = b i := by
  have h1 : ¬ n + (i : ℕ) < n := by omega
  have h2 : n + (i : ℕ) < 2 * n := by omega
  simp [pack3, h1, h2]

theorem pack3_embC3 {n : ℕ} (a b c : Fin n → Bool) (i : Fin n) :
    pack3 a b c (embC3 n i) = c i := by
  have h1 : ¬ 2 * n + (i : ℕ) < n := by omega
  have h2 : ¬ 2 * n + (i : ℕ) < 2 * n := by omega
  simp [pack3, h1, h2]

theorem glue_embC3_pack3 {n : ℕ} (a b c c' : Fin n → Bool) :
    glue (embC3 n) c' (pack3 a b c) = pack3 a b c' := by
  funext w
  by_cases h1 : (w : ℕ) < n
  · have hnot : ∀ i : Fin n, embC3 n i ≠ w := fun i hi ↦ by
      have hv := congr_arg Fin.val hi; rw [val_embC3] at hv; omega
    rw [glue_of_not _ _ _ hnot]
    simp [pack3, h1]
  · by_cases h2 : (w : ℕ) < 2 * n
    · have hnot : ∀ i : Fin n, embC3 n i ≠ w := fun i hi ↦ by
        have hv := congr_arg Fin.val hi; rw [val_embC3] at hv; omega
      rw [glue_of_not _ _ _ hnot]
      simp [pack3, h1, h2]
    · have hw : w = embC3 n ⟨(w : ℕ) - 2 * n, by omega⟩ := by
        apply Fin.ext; rw [val_embC3]; dsimp; omega
      rw [hw, glue_apply_emb, pack3_embC3]

/-- In-place CNOT fan-in circuit XORing `x (e i)` into `e piv` for every `i ≠ piv` with `u i = 1`,
storing `u · (x ∘ e)` on wire `e piv` without ancillas. -/
def parityToPivot {n N : ℕ} (e : Fin n ↪ Fin N) (u : Fin n → ZMod 2) (piv : Fin n) :
    LayeredCircuit N :=
  ⟨(List.finRange n).filterMap fun i ↦
    if h : i ≠ piv ∧ u i = 1 then
      some ⟨[PaperGate.cnot (e i) (e piv) (e.injective.ne h.1)], List.pairwise_singleton _ _⟩
    else none⟩

theorem isCnotOnly_parityToPivot {n N : ℕ} (e : Fin n ↪ Fin N) (u : Fin n → ZMod 2)
    (piv : Fin n) : (parityToPivot e u piv).IsCnotOnly := by
  apply LayeredCircuit.isCnotOnly_mk
  intro L hL
  rw [List.mem_filterMap] at hL
  rcases hL with ⟨i, _, hi⟩
  split_ifs at hi
  simp only [Option.some.injEq] at hi
  subst hi
  apply GateLayer.isCnotOnly_mk
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  simp

theorem eval_parityToPivot_ket {n N : ℕ} (e : Fin n ↪ Fin N) (u : Fin n → ZMod 2)
    (piv : Fin n) (hpiv : u piv = 1) (x : Fin N → Bool) :
    (parityToPivot e u piv).eval (ket x) =
      ket (Function.update x (e piv) (bitEquiv (u ⬝ᵥ fun i ↦ bitEquiv.symm (x (e i))))) := by
  have hlist : ∀ (is : List (Fin n)) (y : Fin N → Bool),
      (⟨is.filterMap fun i ↦
        if h : i ≠ piv ∧ u i = 1 then
          some ⟨[PaperGate.cnot (e i) (e piv) (e.injective.ne h.1)], List.pairwise_singleton _ _⟩
        else none⟩ : LayeredCircuit N).eval (ket y) =
      ket (Function.update y (e piv) (bitEquiv (bitEquiv.symm (y (e piv)) +
        (is.map fun i ↦ if i ≠ piv then u i * bitEquiv.symm (y (e i)) else 0).sum))) := by
    intro is
    induction is with
    | nil =>
      intro y
      simp only [List.filterMap_nil, LayeredCircuit.eval_nil, List.map_nil, List.sum_nil, add_zero]
      rw [bitEquiv.apply_symm_apply, Function.update_eq_self]
    | cons i is ih =>
      intro y
      by_cases h : i ≠ piv ∧ u i = 1
      · have hfilt : ((i :: is).filterMap fun j ↦
            if h : j ≠ piv ∧ u j = 1 then
              some (⟨[PaperGate.cnot (e j) (e piv) (e.injective.ne h.1)],
                List.pairwise_singleton _ _⟩ : GateLayer N)
            else none) =
            (⟨[PaperGate.cnot (e i) (e piv) (e.injective.ne h.1)],
              List.pairwise_singleton _ _⟩ : GateLayer N) ::
              (is.filterMap fun j ↦
                if h : j ≠ piv ∧ u j = 1 then
                  some (⟨[PaperGate.cnot (e j) (e piv) (e.injective.ne h.1)],
                    List.pairwise_singleton _ _⟩ : GateLayer N)
                else none) := by
          simp [h]
        have hstep1 : (⟨[PaperGate.cnot (e i) (e piv) (e.injective.ne h.1)],
            List.pairwise_singleton _ _⟩ : GateLayer N).eval (ket y) =
            ket (Function.update y (e piv) (y (e piv) ^^ y (e i))) := by
          rw [GateLayer.eval_mk_cons]
          have he : (⟨[], (List.pairwise_cons.mp
              (List.pairwise_singleton (fun g₁ g₂ : PaperGate N ↦ Disjoint g₁.wires g₂.wires)
                (PaperGate.cnot (e i) (e piv) (e.injective.ne h.1)))).2⟩ : GateLayer N) =
              GateLayer.empty N := GateLayer.ext (by simp [GateLayer.gates_empty])
          rw [he, GateLayer.eval_empty, PaperGate.eval_cnot_ket]
        rw [hfilt, LayeredCircuit.eval_cons, hstep1, ih]
        congr 1
        set y' := Function.update y (e piv) (y (e piv) ^^ y (e i))
        have hmap : (is.map fun j ↦ if j ≠ piv then u j * bitEquiv.symm (y' (e j)) else 0) =
            (is.map fun j ↦ if j ≠ piv then u j * bitEquiv.symm (y (e j)) else 0) := by
          refine List.map_congr_left fun j _ ↦ ?_
          by_cases hj : j ≠ piv
          · simp [hj, y', e.injective.ne hj]
          · simp [hj]
        rw [hmap, Function.update_idem]
        congr 1
        have hsum : bitEquiv.symm (y' (e piv)) =
            bitEquiv.symm (y (e piv)) + u i * bitEquiv.symm (y (e i)) := by
          simp only [y', Function.update_self, h.2, one_mul, bitEquiv_symm_xor]
        rw [hsum, List.map_cons, List.sum_cons, add_assoc]
        simp [h.1]
      · have hfilt : ((i :: is).filterMap fun j ↦
            if h : j ≠ piv ∧ u j = 1 then
              some (⟨[PaperGate.cnot (e j) (e piv) (e.injective.ne h.1)],
                List.pairwise_singleton _ _⟩ : GateLayer N)
            else none) =
            is.filterMap fun j ↦
              if h : j ≠ piv ∧ u j = 1 then
                some (⟨[PaperGate.cnot (e j) (e piv) (e.injective.ne h.1)],
                  List.pairwise_singleton _ _⟩ : GateLayer N)
              else none := by
          simp [h]
        rw [hfilt, ih]
        congr 2
        have h0 : (if i ≠ piv then u i * bitEquiv.symm (y (e i)) else 0) = 0 := by
          by_cases hne : i ≠ piv
          · have hu : u i ≠ 1 := fun hu1 ↦ h ⟨hne, hu1⟩
            simp [hne, zmod2_eq_zero_of_ne_one hu]
          · simp [hne]
        rw [List.map_cons, List.sum_cons, h0, zero_add]
  rw [parityToPivot, hlist]
  congr 1
  congr 1
  congr 1
  have hsum : ((List.finRange n).map fun i ↦
      if i ≠ piv then u i * bitEquiv.symm (x (e i)) else 0).sum =
      ∑ i : Fin n, if i ≠ piv then u i * bitEquiv.symm (x (e i)) else 0 := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  have hsplit : u ⬝ᵥ (fun i ↦ bitEquiv.symm (x (e i))) =
      u piv * bitEquiv.symm (x (e piv)) +
        ∑ i ∈ Finset.univ.erase piv, u i * bitEquiv.symm (x (e i)) :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ u i * bitEquiv.symm (x (e i)))
      (Finset.mem_univ piv)).symm
  rw [hsplit, hpiv, one_mul]
  congr 1
  have hsum_ite : (∑ i : Fin n, if i ≠ piv then u i * bitEquiv.symm (x (e i)) else 0) =
      ∑ i ∈ Finset.univ.erase piv, u i * bitEquiv.symm (x (e i)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext i
    simp [Finset.mem_erase]
  exact hsum_ite

/-- Zero-ancilla `{CNOT, CCZ}` circuit on `3 * n` qubits implementing the rank-1 cubic phase
`(-1)^((u · a) * (v · b) * (w · c))` with at most 1 CCZ gate. -/
def rankOnePhaseCircuit {n : ℕ} (u v w : Fin n → ZMod 2) : LayeredCircuit (3 * n) :=
  match (List.finRange n).find? (fun i ↦ decide (u i = 1)),
        (List.finRange n).find? (fun j ↦ decide (v j = 1)),
        (List.finRange n).find? (fun k ↦ decide (w k = 1)) with
  | some i₀, some j₀, some k₀ =>
      let prep :=
        (parityToPivot (embA3 n) u i₀).append
          ((parityToPivot (embB3 n) v j₀).append (parityToPivot (embC3 n) w k₀))
      have hab : embA3 n i₀ ≠ embB3 n j₀ := fun h ↦ by
        have hv := congr_arg Fin.val h; rw [val_embA3, val_embB3] at hv; omega
      have hac : embA3 n i₀ ≠ embC3 n k₀ := fun h ↦ by
        have hv := congr_arg Fin.val h; rw [val_embA3, val_embC3] at hv; omega
      have hbc : embB3 n j₀ ≠ embC3 n k₀ := fun h ↦ by
        have hv := congr_arg Fin.val h; rw [val_embB3, val_embC3] at hv; omega
      prep.append
        ((LayeredCircuit.ofGate (PaperGate.ccz (embA3 n i₀) (embB3 n j₀) (embC3 n k₀)
          hab hac hbc)).append prep.reverse)
  | _, _, _ => LayeredCircuit.empty (3 * n)

theorem cczCount_rankOnePhaseCircuit_le {n : ℕ} (u v w : Fin n → ZMod 2) :
    (rankOnePhaseCircuit u v w).cczCount ≤ 1 := by
  unfold rankOnePhaseCircuit
  split
  · next i₀ j₀ k₀ _ _ _ =>
    have hp : ((parityToPivot (embA3 n) u i₀).append
        ((parityToPivot (embB3 n) v j₀).append (parityToPivot (embC3 n) w k₀))).IsCnotOnly :=
      LayeredCircuit.isCnotOnly_append (isCnotOnly_parityToPivot _ _ _)
        (LayeredCircuit.isCnotOnly_append (isCnotOnly_parityToPivot _ _ _)
          (isCnotOnly_parityToPivot _ _ _))
    simp [LayeredCircuit.cczCount_eq_zero_of_isCnotOnly hp]
  · simp

theorem isCnotCcz_rankOnePhaseCircuit {n : ℕ} (u v w : Fin n → ZMod 2) :
    (rankOnePhaseCircuit u v w).IsCnotCcz := by
  unfold rankOnePhaseCircuit
  split
  · next i₀ j₀ k₀ _ _ _ =>
    have hp : ((parityToPivot (embA3 n) u i₀).append
        ((parityToPivot (embB3 n) v j₀).append (parityToPivot (embC3 n) w k₀))).IsCnotOnly :=
      LayeredCircuit.isCnotOnly_append (isCnotOnly_parityToPivot _ _ _)
        (LayeredCircuit.isCnotOnly_append (isCnotOnly_parityToPivot _ _ _)
          (isCnotOnly_parityToPivot _ _ _))
    exact LayeredCircuit.isCnotCcz_append (LayeredCircuit.isCnotOnly_to_isCnotCcz hp)
      (LayeredCircuit.isCnotCcz_append (LayeredCircuit.isCnotCcz_ofGate (Or.inr (by simp)))
        (LayeredCircuit.isCnotOnly_to_isCnotCcz (LayeredCircuit.isCnotOnly_reverse hp)))
  · exact LayeredCircuit.isCnotCcz_empty _

theorem eval_rankOnePhaseCircuit_ket {n : ℕ} (u v w : Fin n → ZMod 2)
    (a b c : Fin n → Bool) :
    (rankOnePhaseCircuit u v w).eval (ket (pack3 a b c)) =
      zmod2Phase ((u ⬝ᵥ (bitEquiv.symm ∘ a)) * (v ⬝ᵥ (bitEquiv.symm ∘ b)) *
        (w ⬝ᵥ (bitEquiv.symm ∘ c))) • ket (pack3 a b c) := by
  have hzero : ∀ (m : Fin n → ZMod 2),
      (List.finRange n).find? (fun i ↦ decide (m i = 1)) = none →
      ∀ f : Fin n → ZMod 2, m ⬝ᵥ f = 0 := by
    intro m hm f
    rw [List.find?_eq_none] at hm
    apply Finset.sum_eq_zero
    intro i _
    have hi := hm i (List.mem_finRange i)
    simp only [decide_eq_true_eq] at hi
    rw [zmod2_eq_zero_of_ne_one hi, zero_mul]
  unfold rankOnePhaseCircuit
  cases hu : (List.finRange n).find? (fun i ↦ decide (u i = 1)) with
  | none =>
    simp [hzero u hu]
  | some i₀ =>
    cases hv : (List.finRange n).find? (fun j ↦ decide (v j = 1)) with
    | none =>
      simp [hzero v hv]
    | some j₀ =>
      cases hw : (List.finRange n).find? (fun k ↦ decide (w k = 1)) with
      | none =>
        simp [hzero w hw]
      | some k₀ =>
        have hui : u i₀ = 1 := by
          have h := List.find?_some hu; exact of_decide_eq_true h
        have hvj : v j₀ = 1 := by
          have h := List.find?_some hv; exact of_decide_eq_true h
        have hwk : w k₀ = 1 := by
          have h := List.find?_some hw; exact of_decide_eq_true h
        dsimp only
        set prep := (parityToPivot (embA3 n) u i₀).append
          ((parityToPivot (embB3 n) v j₀).append (parityToPivot (embC3 n) w k₀))
        have hprep : prep.eval (ket (pack3 a b c)) =
            ket (Function.update
              (Function.update
                (Function.update (pack3 a b c) (embA3 n i₀)
                  (bitEquiv (u ⬝ᵥ (bitEquiv.symm ∘ a))))
                (embB3 n j₀) (bitEquiv (v ⬝ᵥ (bitEquiv.symm ∘ b))))
              (embC3 n k₀) (bitEquiv (w ⬝ᵥ (bitEquiv.symm ∘ c)))) := by
          simp only [prep, LayeredCircuit.eval_append]
          rw [eval_parityToPivot_ket (embA3 n) u i₀ hui (pack3 a b c)]
          have hpa : (fun i ↦ bitEquiv.symm (pack3 a b c (embA3 n i))) = bitEquiv.symm ∘ a := by
            funext i; simp [pack3_embA3]
          rw [hpa, eval_parityToPivot_ket (embB3 n) v j₀ hvj]
          have hpb : (fun j ↦ bitEquiv.symm (Function.update (pack3 a b c) (embA3 n i₀)
              (bitEquiv (u ⬝ᵥ (bitEquiv.symm ∘ a))) (embB3 n j))) = bitEquiv.symm ∘ b := by
            funext j
            have hne : embB3 n j ≠ embA3 n i₀ := fun h ↦ by
              have hv := congr_arg Fin.val h; rw [val_embB3, val_embA3] at hv; omega
            simp [Function.update_of_ne hne, pack3_embB3]
          rw [hpb, eval_parityToPivot_ket (embC3 n) w k₀ hwk]
          have hpc : (fun k ↦ bitEquiv.symm (Function.update
              (Function.update (pack3 a b c) (embA3 n i₀) (bitEquiv (u ⬝ᵥ (bitEquiv.symm ∘ a))))
              (embB3 n j₀) (bitEquiv (v ⬝ᵥ (bitEquiv.symm ∘ b))) (embC3 n k))) =
              bitEquiv.symm ∘ c := by
            funext k
            have hne1 : embC3 n k ≠ embB3 n j₀ := fun h ↦ by
              have hv := congr_arg Fin.val h; rw [val_embC3, val_embB3] at hv; omega
            have hne2 : embC3 n k ≠ embA3 n i₀ := fun h ↦ by
              have hv := congr_arg Fin.val h; rw [val_embC3, val_embA3] at hv; omega
            simp [Function.update_of_ne hne1, Function.update_of_ne hne2, pack3_embC3]
          rw [hpc]
        simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_ofGate]
        rw [hprep, PaperGate.eval_ccz_ket, map_smul, ← hprep, LayeredCircuit.eval_reverse_eval]
        congr 1
        have hneAC : embA3 n i₀ ≠ embC3 n k₀ := fun h ↦ by
          have hv := congr_arg Fin.val h; rw [val_embA3, val_embC3] at hv; omega
        have hneAB : embA3 n i₀ ≠ embB3 n j₀ := fun h ↦ by
          have hv := congr_arg Fin.val h; rw [val_embA3, val_embB3] at hv; omega
        have hneBC : embB3 n j₀ ≠ embC3 n k₀ := fun h ↦ by
          have hv := congr_arg Fin.val h; rw [val_embB3, val_embC3] at hv; omega
        simp only [Function.update_self, Function.update_of_ne hneAC,
          Function.update_of_ne hneAB, Function.update_of_ne hneBC]
        have hph : ∀ p q r : ZMod 2,
            (if (bitEquiv p && bitEquiv q && bitEquiv r) = true then (-1 : ℂ) else 1) =
              zmod2Phase (p * q * r) := by
          intro p q r
          rw [← bitEquiv.symm_apply_apply p, ← bitEquiv.symm_apply_apply q,
            ← bitEquiv.symm_apply_apply r]
          generalize bitEquiv p = u; generalize bitEquiv q = v; generalize bitEquiv r = w'
          cases u <;> cases v <;> cases w' <;>
            simp [bitEquiv_symm_false, bitEquiv_symm_true]
        exact hph _ _ _

/-- Project a padded length-`N` mask onto `Fin n` (corresponding to `padZeroTo`). -/
def restrictMask {n N : ℕ} (m : Fin N → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if h : (i : ℕ) < N then m ⟨i, h⟩ else 0

theorem dotProduct_padZeroTo {n N : ℕ} (hN : n ≤ N) (m : Fin N → ZMod 2) (a : Fin n → ZMod 2) :
    m ⬝ᵥ padZeroTo a = restrictMask m ⬝ᵥ a := by
  simp only [dotProduct]
  have hrew : (∑ i : Fin N, m i * padZeroTo a i) =
      ∑ k ∈ Finset.range N, if h : k < N then m ⟨k, h⟩ * padZeroTo a ⟨k, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hrew, ← Finset.sum_subset (Finset.range_mono hN)]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < N := by omega
    simp only [hi, ↓reduceDIte, restrictMask]
    rw [padZeroTo_apply_lt a ⟨i, hi⟩ i.isLt]
  · intro x hx1 hx2
    simp only [Finset.mem_range] at hx1 hx2
    simp only [hx1, ↓reduceDIte]
    rw [padZeroTo_apply_ge a ⟨x, hx1⟩ hx2, mul_zero]

/-- Project padded `(mc, mc')` masks onto `(c, c')` for `padCTo` and `padCPrimeTo`. -/
noncomputable def combineCMask {n N : ℕ} (P : (ZMod 2)[X]) (mc mc' : Fin N → ZMod 2) :
    Fin n → ZMod 2 :=
  let wC : Fin n → ZMod 2 := fun i ↦ if h : (i : ℕ) < N then mc ⟨i, h⟩ else 0
  let wC' : Fin n → ZMod 2 := fun i ↦
    (if h1 : (i : ℕ) < n - 1 ∧ n + (i : ℕ) < N then mc ⟨n + i, h1.2⟩ else 0) +
    (if h2 : (i : ℕ) < n - 1 ∧ N - n ≤ (i : ℕ) ∧ (i : ℕ) - (N - n) < N then
      mc' ⟨(i : ℕ) - (N - n), h2.2.2⟩ else 0)
  wC + (reductionTransposeMat n P)ᵀ *ᵥ wC'

theorem dotProduct_padCTo_add_padCPrimeTo {n N : ℕ} (hN : n ≤ N) (P : (ZMod 2)[X])
    (mc mc' : Fin N → ZMod 2) (c : Fin n → ZMod 2) :
    mc ⬝ᵥ padCTo c (reductionTransposeVec n P c) +
      mc' ⬝ᵥ padCPrimeTo (reductionTransposeVec n P c) =
      combineCMask P mc mc' ⬝ᵥ c := by
  set c' := reductionTransposeVec n P c
  let wC : Fin n → ZMod 2 := fun i ↦ if h : (i : ℕ) < N then mc ⟨i, h⟩ else 0
  let wC'1 : Fin n → ZMod 2 := fun i ↦
    if h1 : (i : ℕ) < n - 1 ∧ n + (i : ℕ) < N then mc ⟨n + i, h1.2⟩ else 0
  let wC'2 : Fin n → ZMod 2 := fun i ↦
    if h2 : (i : ℕ) < n - 1 ∧ N - n ≤ (i : ℕ) ∧ (i : ℕ) - (N - n) < N then
      mc' ⟨(i : ℕ) - (N - n), h2.2.2⟩ else 0
  have h1 : mc ⬝ᵥ padCTo c c' = wC ⬝ᵥ c + wC'1 ⬝ᵥ c' := by
    simp only [dotProduct]
    have hrew : (∑ i : Fin N, mc i * padCTo c c' i) =
        ∑ k ∈ Finset.range (n + (N - n)),
          if h : k < N then mc ⟨k, h⟩ * padCTo c c' ⟨k, h⟩ else 0 := by
      have hr : Finset.range (n + (N - n)) = Finset.range N := by congr 1; omega
      rw [hr, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hrew, Finset.sum_range_add]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < N := by omega
      simp only [hi, ↓reduceDIte, wC]
      rw [padCTo_apply_lt c c' ⟨i, hi⟩ i.isLt]
    · have hmin : (∑ x ∈ Finset.range (N - n),
          if h : n + x < N then mc ⟨n + x, h⟩ * padCTo c c' ⟨n + x, h⟩ else 0) =
          ∑ x ∈ Finset.range (min (N - n) (n - 1)),
            if h : n + x < N ∧ x < n then mc ⟨n + x, h.1⟩ * c' ⟨x, h.2⟩ else 0 := by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [Finset.mem_range, lt_min_iff] at hx
          have h1 : n + x < N := by omega
          have h2 : ¬ n + x < n := by omega
          have h3 : n + x - n < n - 1 := by omega
          have hx' : n + x < N ∧ x < n := by omega
          simp only [h1, hx', ↓reduceDIte]
          rw [padCTo_apply_mid c c' ⟨n + x, h1⟩ h2 h3]
          congr 2; apply Fin.ext; dsimp; omega
        · intro x hx1 hx2
          simp only [Finset.mem_range, lt_min_iff] at hx1 hx2
          have h1 : n + x < N := by omega
          have h2 : ¬ n + x < n := by omega
          have h3 : ¬ n + x - n < n - 1 := by omega
          simp only [h1, ↓reduceDIte]
          rw [padCTo_apply_ge c c' ⟨n + x, h1⟩ h2 h3, mul_zero]
      rw [hmin]
      have hrhs : (∑ i : Fin n, wC'1 i * c' i) =
          ∑ x ∈ Finset.range (min (N - n) (n - 1)),
            if h : n + x < N ∧ x < n then mc ⟨n + x, h.1⟩ * c' ⟨x, h.2⟩ else 0 := by
        have hr : (∑ i : Fin n, wC'1 i * c' i) =
            ∑ x ∈ Finset.range n, if hx : x < n then wC'1 ⟨x, hx⟩ * c' ⟨x, hx⟩ else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
        rw [hr, ← Finset.sum_subset (Finset.range_mono (by omega : min (N - n) (n - 1) ≤ n))]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [Finset.mem_range, lt_min_iff] at hx
          have hxn : x < n := by omega
          have hnx : n + x < N := by omega
          have hc1 : x < n - 1 ∧ n + x < N := ⟨hx.2, hnx⟩
          simp only [hxn, wC'1, hc1, and_self, ↓reduceDIte]
        · intro x hx1 hx2
          simp only [Finset.mem_range, lt_min_iff] at hx1 hx2
          have hnot : ¬ (x < n - 1 ∧ n + x < N) := by omega
          simp only [hx1, wC'1, hnot, ↓reduceDIte, zero_mul]
      rw [hrhs]
  have h2 : mc' ⬝ᵥ padCPrimeTo c' = wC'2 ⬝ᵥ c' := by
    simp only [dotProduct]
    by_cases hle : N - n < n - 1
    · have hlen : n - 1 - (N - n) ≤ N := by omega
      have hL : (∑ i : Fin N, mc' i * padCPrimeTo c' i) =
          ∑ x ∈ Finset.range (n - 1 - (N - n)),
            if h : x < N ∧ (N - n) + x < n then
              mc' ⟨x, h.1⟩ * c' ⟨(N - n) + x, h.2⟩ else 0 := by
        have hr : (∑ i : Fin N, mc' i * padCPrimeTo c' i) =
            ∑ x ∈ Finset.range N, if hx : x < N then mc' ⟨x, hx⟩ * padCPrimeTo c' ⟨x, hx⟩
              else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
        rw [hr, ← Finset.sum_subset (Finset.range_mono hlen)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [Finset.mem_range] at hx
          have hxN : x < N := by omega
          have hxp : (N - n) + x < n - 1 := by omega
          have hxn : (N - n) + x < n := by omega
          simp only [hxN, hxn, and_self, ↓reduceDIte]
          rw [padCPrimeTo_apply_lt c' ⟨x, hxN⟩ hxp]
        · intro x hx1 hx2
          simp only [Finset.mem_range] at hx1 hx2
          have hxp : ¬ (N - n) + x < n - 1 := by omega
          simp only [hx1, ↓reduceDIte]
          rw [padCPrimeTo_apply_ge c' ⟨x, hx1⟩ hxp, mul_zero]
      have hR : (∑ i : Fin n, wC'2 i * c' i) =
          ∑ x ∈ Finset.range (n - 1 - (N - n)),
            if h : x < N ∧ (N - n) + x < n then
              mc' ⟨x, h.1⟩ * c' ⟨(N - n) + x, h.2⟩ else 0 := by
        have hr : (∑ i : Fin n, wC'2 i * c' i) =
            ∑ k ∈ Finset.range n, if hk : k < n then wC'2 ⟨k, hk⟩ * c' ⟨k, hk⟩ else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
        have hsubIco : Finset.Ico (N - n) (n - 1) ⊆ Finset.range n := by
          intro k hk
          simp only [Finset.mem_Ico] at hk
          exact Finset.mem_range.mpr (by omega)
        rw [hr, ← Finset.sum_subset hsubIco]
        · rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [Finset.mem_range] at hx
          have hkn : (N - n) + x < n := by omega
          have hc : (N - n) + x < n - 1 ∧ N - n ≤ (N - n) + x ∧
              ((N - n) + x) - (N - n) < N := by omega
          have hxN : x < N := by omega
          simp only [hkn, wC'2, hc, hxN, and_self, ↓reduceDIte]
          congr 1
          congr 1
          apply Fin.ext; dsimp; omega
        · intro k hk1 hk2
          simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
          have hnot : ¬ (k < n - 1 ∧ N - n ≤ k ∧ k - (N - n) < N) := by omega
          simp only [hk1, wC'2, hnot, ↓reduceDIte, zero_mul]
      rw [hL, hR]
    · have hL : (∑ i : Fin N, mc' i * padCPrimeTo c' i) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have hnot : ¬ (N - n) + (i : ℕ) < n - 1 := by omega
        rw [padCPrimeTo_apply_ge c' i hnot, mul_zero]
      have hR : (∑ i : Fin n, wC'2 i * c' i) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have hnot : ¬ ((i : ℕ) < n - 1 ∧ N - n ≤ (i : ℕ) ∧ (i : ℕ) - (N - n) < N) := by omega
        simp only [wC'2, hnot, ↓reduceDIte, zero_mul]
      rw [hL, hR]
  rw [h1, h2, add_assoc, ← add_dotProduct wC'1 wC'2]
  change wC ⬝ᵥ c + (wC'1 + wC'2) ⬝ᵥ reductionTransposeVec n P c =
    (wC + (reductionTransposeMat n P)ᵀ *ᵥ (wC'1 + wC'2)) ⬝ᵥ c
  rw [reductionTransposeVec_eq_mulVec, add_dotProduct wC, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Zero-ancilla `{CNOT, CCZ}` phase circuit on `3 * n` qubits implementing the diagonal phase
`(-1)^(c · (a · b mod P))` with at most `3 ^ Nat.clog 2 n` CCZ gates. -/
noncomputable def zeroAncillaPhaseCircuit (n : ℕ) (P : (ZMod 2)[X]) : LayeredCircuit (3 * n) :=
  ((karatsubaTerms (Nat.clog 2 n)).map fun t ↦
      rankOnePhaseCircuit (restrictMask t.ma) (restrictMask t.mb) (combineCMask P t.mc t.mc')).foldr
    LayeredCircuit.append (LayeredCircuit.empty (3 * n))

theorem cczCount_zeroAncillaPhaseCircuit_le (n : ℕ) (P : (ZMod 2)[X]) :
    (zeroAncillaPhaseCircuit n P).cczCount ≤ 3 ^ Nat.clog 2 n := by
  have hfold : ∀ (ts : List (FourLinearTerm (2 ^ Nat.clog 2 n))),
      ((ts.map fun t ↦
        rankOnePhaseCircuit (restrictMask t.ma) (restrictMask t.mb)
          (combineCMask P t.mc t.mc')).foldr
        LayeredCircuit.append (LayeredCircuit.empty (3 * n))).cczCount ≤ ts.length := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.foldr_cons, LayeredCircuit.cczCount_append, List.length_cons]
      have h1 := cczCount_rankOnePhaseCircuit_le (n := n) (restrictMask t.ma) (restrictMask t.mb)
        (combineCMask P t.mc t.mc')
      omega
  calc
    (zeroAncillaPhaseCircuit n P).cczCount ≤ (karatsubaTerms (Nat.clog 2 n)).length := hfold _
    _ = 3 ^ Nat.clog 2 n := length_karatsubaTerms _

theorem isCnotCcz_zeroAncillaPhaseCircuit (n : ℕ) (P : (ZMod 2)[X]) :
    (zeroAncillaPhaseCircuit n P).IsCnotCcz := by
  have hfold : ∀ (ts : List (FourLinearTerm (2 ^ Nat.clog 2 n))),
      ((ts.map fun t ↦
        rankOnePhaseCircuit (restrictMask t.ma) (restrictMask t.mb)
          (combineCMask P t.mc t.mc')).foldr
        LayeredCircuit.append (LayeredCircuit.empty (3 * n))).IsCnotCcz := by
    intro ts
    induction ts with
    | nil => exact LayeredCircuit.isCnotCcz_empty _
    | cons t ts ih =>
      exact LayeredCircuit.isCnotCcz_append (isCnotCcz_rankOnePhaseCircuit _ _ _) ih
  exact hfold _

theorem eval_zeroAncillaPhaseCircuit_ket {n : ℕ} {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (a b c : Fin n → Bool) :
    (zeroAncillaPhaseCircuit n P).eval (ket (pack3 a b c)) =
      zmod2Phase (dotProduct (bitEquiv.symm ∘ c)
        (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b))) • ket (pack3 a b c) := by
  set a' := bitEquiv.symm ∘ a
  set b' := bitEquiv.symm ∘ b
  set c' := bitEquiv.symm ∘ c
  have hfold : ∀ (ts : List (FourLinearTerm (2 ^ Nat.clog 2 n))),
      ((ts.map fun t ↦
        rankOnePhaseCircuit (restrictMask t.ma) (restrictMask t.mb)
          (combineCMask P t.mc t.mc')).foldr
        LayeredCircuit.append (LayeredCircuit.empty (3 * n))).eval (ket (pack3 a b c)) =
      zmod2Phase ((ts.map fun t ↦ t.eval (padZeroTo a') (padZeroTo b')
        (padCTo c' (reductionTransposeVec n P c'))
        (padCPrimeTo (reductionTransposeVec n P c'))).sum) • ket (pack3 a b c) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.foldr_cons, LayeredCircuit.eval_append, List.sum_cons]
      rw [eval_rankOnePhaseCircuit_ket, map_smul, ih, smul_smul, ← zmod2Phase_add]
      congr 2
      have hN : n ≤ 2 ^ Nat.clog 2 n := le_pow_clog_two n
      simp only [FourLinearTerm.eval, dotProduct_padZeroTo hN,
        dotProduct_padCTo_add_padCPrimeTo hN]
      ring
  rw [zeroAncillaPhaseCircuit, hfold, sum_karatsubaTerms,
    ← gf_mult_padTo (le_pow_clog_two n), polyG_add_polyH_transpose_eq_dotProduct_mul hPm hPd]

/-- **Section 3.1 zero-ancilla subquadratic multiplier** (`main.tex:347-430`) over `{H, CNOT, CCZ}`
on `3 * n` qubits (zero ancillas), with at most `3 ^ Nat.clog 2 n` CCZ gates. -/
noncomputable def zeroAncillaMultiplier (n : ℕ) (P : (ZMod 2)[X]) : LayeredCircuit (3 * n) :=
  (LayeredCircuit.ofLayer (LayeredCircuit.hadamardLayer (embC3 n))).append
    ((zeroAncillaPhaseCircuit n P).append
      (LayeredCircuit.ofLayer (LayeredCircuit.hadamardLayer (embC3 n))))

theorem cczCount_zeroAncillaMultiplier_le (n : ℕ) (P : (ZMod 2)[X]) :
    (zeroAncillaMultiplier n P).cczCount ≤ 3 ^ Nat.clog 2 n := by
  simp only [zeroAncillaMultiplier, LayeredCircuit.cczCount_append, LayeredCircuit.cczCount_ofLayer,
    LayeredCircuit.hadamardLayer_cczCount, zero_add, add_zero]
  exact cczCount_zeroAncillaPhaseCircuit_le n P

theorem isHadamardCnotCcz_zeroAncillaMultiplier (n : ℕ) (P : (ZMod 2)[X]) :
    (zeroAncillaMultiplier n P).IsHadamardCnotCcz :=
  LayeredCircuit.isHadamardCnotCcz_append
    (LayeredCircuit.isHadamardCnotCcz_ofLayer (LayeredCircuit.hadamardLayer_isHadamard _))
    (LayeredCircuit.isHadamardCnotCcz_append
      (LayeredCircuit.isCnotCcz_to_isHadamardCnotCcz (isCnotCcz_zeroAncillaPhaseCircuit n P))
      (LayeredCircuit.isHadamardCnotCcz_ofLayer (LayeredCircuit.hadamardLayer_isHadamard _)))

/-- Exact multiplication semantics of the Section 3.1 zero-ancilla `{H, CNOT, CCZ}` multiplier:
`|a, b, y⟩ ↦ |a, b, y ⊕ (a · b mod P)⟩` on `3 * n` qubits with zero ancillas. -/
theorem eval_zeroAncillaMultiplier_ket {n : ℕ} {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (a b y : Fin n → Bool) :
    (zeroAncillaMultiplier n P).eval (ket (pack3 a b y)) =
      ket (pack3 a b fun i ↦
        y i ^^ bitEquiv (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i)) := by
  unfold zeroAncillaMultiplier
  rw [LayeredCircuit.eval_hadamardConj_phase (embC3 n) (zeroAncillaPhaseCircuit n P)
      (pack3 a b y) (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b))]
  · conv_rhs => rw [← glue_embC3_pack3 (c := y)]
    simp_rw [pack3_embC3]
  · intro z
    rw [glue_embC3_pack3, eval_zeroAncillaPhaseCircuit_ket hPm hPd]
    rfl

/-- Section 3.1 zero-ancilla subquadratic multiplier over `{H, CNOT, Toffoli}` on `3 * n` qubits
with at most `3 ^ Nat.clog 2 n` Toffoli gates. -/
noncomputable def zeroAncillaMultiplierToffoli (n : ℕ) (P : (ZMod 2)[X]) :
    LayeredCircuit (3 * n) :=
  (zeroAncillaMultiplier n P).cczToToffoli

theorem isHadamardCnotToffoli_zeroAncillaMultiplierToffoli (n : ℕ) (P : (ZMod 2)[X]) :
    (zeroAncillaMultiplierToffoli n P).IsHadamardCnotToffoli :=
  LayeredCircuit.isHadamardCnotToffoli_cczToToffoli _

theorem toffoliCount_zeroAncillaMultiplierToffoli_le (n : ℕ) (P : (ZMod 2)[X]) :
    (zeroAncillaMultiplierToffoli n P).toffoliCount ≤ 3 ^ Nat.clog 2 n := by
  rw [zeroAncillaMultiplierToffoli, LayeredCircuit.toffoliCount_cczToToffoli _
    (LayeredCircuit.toffoliCount_eq_zero_of_isHadamardCnotCcz
      (isHadamardCnotCcz_zeroAncillaMultiplier n P))]
  exact cczCount_zeroAncillaMultiplier_le n P

theorem eval_zeroAncillaMultiplierToffoli_ket {n : ℕ} {P : (ZMod 2)[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (a b y : Fin n → Bool) :
    (zeroAncillaMultiplierToffoli n P).eval (ket (pack3 a b y)) =
      ket (pack3 a b fun i ↦
        y i ^^ bitEquiv (vecMulMod n P (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i)) := by
  rw [zeroAncillaMultiplierToffoli, LayeredCircuit.eval_cczToToffoli,
    eval_zeroAncillaMultiplier_ket hPm hPd]

end Papers.arxiv_2501_16136
