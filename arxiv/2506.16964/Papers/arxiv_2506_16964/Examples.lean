module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964v1,
   https://arxiv.org/abs/2506.16964v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.Main
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Concrete Non-Vacuity Witnesses

This module formalizes **Examples 1, 2, and 3** of Luo–Li–Li (`arXiv:2506.16964v1`) together with
concrete, non-degenerate joint-hypothesis non-vacuity witnesses exercising all regimes of
**Theorem 1** (restated as **Theorem 9**, `sparseStatePrep_tradeoff`) and **Lemma 6**
(`phase1_exists`):

* `example1_nrUnaryEncode` (**Example 1**, `examp:1`, `main.tex:292-309`): verifies the exact
  16-bit `(8, 2)`-unary encodings of `q_0 = 11011000`, `q_1 = 00011001`, `q_2 = 10001111`,
  `q_3 = 01011011`.
* `example2_partition` (**Example 2**, `main.tex:329-333`, Table 1): verifies the prefix partition
  `S_0 = {0, 1, 2, 3}`, `S_1 = {4, 5, 6}` for `d = 7`, `k = 4`, `ℓ_n = 3`, `ℓ_k = 2`.
* `example3_phase1_workflow` (**Example 3**, `main.tex:493-531`): instantiates `phase1_exists`
  (**Lemma 6**) on the four basis strings of Example 1 with `k = 2` on `34` qubits.
* Concrete non-degenerate witnesses (`witness_tradeoff_single_qubit`, `witness_tradeoff_bell`,
  `witness_tradeoff_ex1_large_ancilla`, `witness_d_eq_one`) inhabiting all hypotheses of
  `sparseStatePrep_tradeoff` and `sparseStatePrep_d_eq_one` on genuine quantum states.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

/-! ### Example 1 (`examp:1`, `main.tex:292-309`) -/

/-- Basis string `q_0 = 11011000` of Example 1 (`main.tex:293`). -/
def ex1Q0 : Fin 8 → Bool :=
  ![true, true, false, true, true, false, false, false]

/-- Basis string `q_1 = 00011001` of Example 1 (`main.tex:293`). -/
def ex1Q1 : Fin 8 → Bool :=
  ![false, false, false, true, true, false, false, true]

/-- Basis string `q_2 = 10001111` of Example 1 (`main.tex:293`). -/
def ex1Q2 : Fin 8 → Bool :=
  ![true, false, false, false, true, true, true, true]

/-- Basis string `q_3 = 01011011` of Example 1 (`main.tex:293`). -/
def ex1Q3 : Fin 8 → Bool :=
  ![false, true, false, true, true, false, true, true]

/-- Expected `(8, 2)`-unary encoding `0001 0100 0010 1000` of `q_0` (`main.tex:299`). -/
def ex1U0 : Fin 16 → Bool :=
  ![false, false, false, true, false, true, false, false,
    false, false, true, false, true, false, false, false]

/-- Expected `(8, 2)`-unary encoding `1000 0100 0010 0100` of `q_1` (`main.tex:300`). -/
def ex1U1 : Fin 16 → Bool :=
  ![true, false, false, false, false, true, false, false,
    false, false, true, false, false, true, false, false]

/-- Expected `(8, 2)`-unary encoding `0010 1000 0001 0001` of `q_2` (`main.tex:301`). -/
def ex1U2 : Fin 16 → Bool :=
  ![false, false, true, false, true, false, false, false,
    false, false, false, true, false, false, false, true]

/-- Expected `(8, 2)`-unary encoding `0100 0100 0010 0001` of `q_3` (`main.tex:301`). -/
def ex1U3 : Fin 16 → Bool :=
  ![false, true, false, false, false, true, false, false,
    false, false, true, false, false, false, false, true]

private theorem bitStringToNat_fin2 (x : Fin 2 → Bool) :
    bitStringToNat x = (if x 0 then 2 else 0) + (if x 1 then 1 else 0) := by
  let v := (if x 0 then 2 else 0) + (if x 1 then 1 else 0)
  have hv : v < 2 ^ 2 := by
    dsimp only [v]; cases x 0 <;> cases x 1 <;> decide
  have hx : natToBitString 2 v = x := by
    funext i
    rw [natToBitString_testBit]
    dsimp only [v]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    all_goals first
      | (rw [hx0]; decide)
      | (change _ = x 1; rw [hx1]; decide)
  conv_lhs => rw [← hx]
  exact bitStringToNat_natToBitString hv

private theorem nrUnaryEncode_8_2_check (x : Fin 8 → Bool) (u : Fin 16 → Bool)
    (h : ∀ (j : Fin 4) (ℓ : Fin 4),
      u ⟨j.val * 4 + ℓ.val, by omega⟩ =
        decide (ℓ.val = (if x ⟨j.val * 2, by omega⟩ then 2 else 0) +
          (if x ⟨j.val * 2 + 1, by omega⟩ then 1 else 0))) :
    nrUnaryEncode 8 2 (by omega) ⟨4, rfl⟩ x = u := by
  funext idx
  let j : Fin (8 / 2) := ⟨idx.val / 4, by omega⟩
  let ℓ : Fin (2 ^ 2) := ⟨idx.val % 4, by omega⟩
  have hidx : idx = ⟨j.val * 2 ^ 2 + ℓ.val, by omega⟩ := Fin.ext (by dsimp [j, ℓ]; omega)
  have hj : (j.val + 1) * 2 ≤ 8 := by omega
  rw [hidx, nrUnaryEncode_block (by omega) ⟨4, rfl⟩ x j ℓ hj]
  have hslice : bitStringToNat (bitSlice x (j.val * 2) ((j.val + 1) * 2) hj) =
      (if x ⟨j.val * 2, by omega⟩ then 2 else 0) +
      (if x ⟨j.val * 2 + 1, by omega⟩ then 1 else 0) := by
    have hlen : (j.val + 1) * 2 - j.val * 2 = 2 := by omega
    have hcast : ∀ (m : ℕ) (hm : m = 2) (f : Fin m → Bool),
        bitStringToNat f = bitStringToNat (fun i : Fin 2 => f ⟨i.val, hm ▸ i.isLt⟩) := by
      rintro _ rfl _; rfl
    rw [hcast _ hlen, bitStringToNat_fin2]
    simp only [bitSlice_get, Fin.val_zero, Fin.val_one, add_zero]
  rw [hslice]
  exact (h j ℓ).symm

/-- **Example 1** (`examp:1`, `main.tex:292-309`): the `(8, 2)`-unary encodings of
`q_0 = 11011000`, `q_1 = 00011001`, `q_2 = 10001111`, and `q_3 = 01011011` are
`0001 0100 0010 1000`, `1000 0100 0010 0100`, `0010 1000 0001 0001`, and
`0100 0100 0010 0001`. -/
theorem example1_nrUnaryEncode :
    nrUnaryEncode 8 2 (by omega) ⟨4, rfl⟩ ex1Q0 = ex1U0 ∧
    nrUnaryEncode 8 2 (by omega) ⟨4, rfl⟩ ex1Q1 = ex1U1 ∧
    nrUnaryEncode 8 2 (by omega) ⟨4, rfl⟩ ex1Q2 = ex1U2 ∧
    nrUnaryEncode 8 2 (by omega) ⟨4, rfl⟩ ex1Q3 = ex1U3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nrUnaryEncode_8_2_check; intro j ℓ; fin_cases j <;> fin_cases ℓ <;> rfl
  · apply nrUnaryEncode_8_2_check; intro j ℓ; fin_cases j <;> fin_cases ℓ <;> rfl
  · apply nrUnaryEncode_8_2_check; intro j ℓ; fin_cases j <;> fin_cases ℓ <;> rfl
  · apply nrUnaryEncode_8_2_check; intro j ℓ; fin_cases j <;> fin_cases ℓ <;> rfl

/-- The four distinct `8`-bit basis strings of Example 1 packaged as an embedding
`Fin 4 ↪ (Fin 8 → Bool)`. -/
def ex1Basis : Fin 4 ↪ (Fin 8 → Bool) where
  toFun := ![ex1Q0, ex1Q1, ex1Q2, ex1Q3]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         have h0 := congrFun hij 0
         have h1 := congrFun hij 1
         simp [ex1Q0, ex1Q1, ex1Q2, ex1Q3] at h0 h1)

/-- Sparse `8`-qubit `4`-sparse state on the four basis strings of Example 1 with arbitrary
normalized amplitudes `α`. -/
def ex1SparseState (α : Fin 4 → ℂ) (hα : ∑ i : Fin 4, ‖α i‖ ^ 2 = 1) : SparseState 8 4 where
  amp := α
  basis := ex1Basis
  norm_sq_eq_one := hα

/-! ### Example 2 (`main.tex:329-333`, Table 1) -/

/-- **Example 2** (`main.tex:329-333`, Table 1): for `d = 7` and `k = 4` (`ℓ_n = 3`, `ℓ_k = 2`),
the index set `{0, …, 6}` partitions into `S_0 = {0, 1, 2, 3}` (prefix `0`) and
`S_1 = {4, 5, 6}` (prefix `1`), with binary decompositions matching Table 1. -/
theorem example2_partition :
    Nat.clog 2 7 = 3 ∧
    (Finset.univ.filter (fun i : Fin 7 => i.val / 4 = 0) = {0, 1, 2, 3}) ∧
    (Finset.univ.filter (fun i : Fin 7 => i.val / 4 = 1) = {4, 5, 6}) ∧
    (∀ i : Fin 7,
      natToBitString 3 i.val 0 = decide (4 ≤ i.val) ∧
      natToBitString 3 i.val 1 = decide ((i.val / 2) % 2 = 1) ∧
      natToBitString 3 i.val 2 = decide (i.val % 2 = 1)) := by
  refine ⟨by decide, by decide, by decide, fun i => ?_⟩
  simp only [natToBitString_testBit]
  fin_cases i <;> decide

/-! ### Example 3 (`main.tex:493-531`) -/

/-- **Example 3** (`main.tex:493-531`): instantiating **Lemma 6** (`phase1_exists`) on the four
`8`-bit basis strings of Example 1 with `r = 2` and `k = 2` (`ℓ_k = 1`) yields an elementary
circuit on `2 + 4 * 2 + 4 * 2 + 16 = 34` qubits mapping
`∑_{i=0}^{3} α_i |i⟩_2 |0⟩_{32}` to the exact `16`-qubit `(8, 2)`-unary intermediate state of
Example 1 (`main.tex:525-528`). -/
theorem example3_phase1_workflow (α : Fin 4 → ℂ) (hα : ∑ i : Fin 4, ‖α i‖ ^ 2 = 1) :
    ∃ C : Circuit 34,
      IsElementary C ∧
      Circuit.eval C (∑ i : Fin 4, α i • ket (fun q : Fin 34 =>
          if h : q.val < 2 then natToBitString 2 i.val ⟨q.val, h⟩ else false)) =
        ∑ i : Fin 4, α i • ket (fun q : Fin 34 =>
          if h : 18 ≤ q.val then
            ![ex1U0, ex1U1, ex1U2, ex1U3] i ⟨q.val - 18, by omega⟩
          else false) := by
  let ψ := ex1SparseState α hα
  have hclog : Nat.clog 2 4 = 2 := by decide
  let N := Nat.clog 2 4 + 4 * 2 ^ 1 + 8 / 2 * 2 ^ 1 + 8 / 2 * 2 ^ 2
  have hN : N = 34 := by dsimp only [N]; rw [hclog]; norm_num
  obtain ⟨C, hEl, _, _, hEv⟩ := phase1_exists (n := 8) (r := 2) (d := 4) (ℓ_k := 1)
    (by omega) (by omega) ⟨4, rfl⟩ (by decide) ψ
  let e : Fin N ↪ Fin 34 := blockEmb 0 (by omega)
  refine ⟨Circuit.mapWires e C, isElementary_mapWires e hEl, ?_⟩
  have hglue : ∀ (f : Fin N → Bool) (q : Fin 34),
      glue e f (fun _ => false) q = f ⟨q.val, by omega⟩ := by
    intro f q
    dsimp only [e]
    rw [glue_blockEmb_apply]
    have hq : 0 ≤ q.val ∧ q.val < 0 + N := by omega
    simp only [hq, and_self, ↓reduceDIte, Nat.sub_zero]
  have hnat_cast : ∀ (m : ℕ) (hm : m = 2) (v : ℕ) (i : Fin m),
      natToBitString m v i = natToBitString 2 v ⟨i.val, hm ▸ i.isLt⟩ := by
    rintro _ rfl _ _; rfl
  have hin : (∑ i : Fin 4, α i • ket (fun q : Fin 34 =>
      if h : q.val < 2 then natToBitString 2 i.val ⟨q.val, h⟩ else false)) =
      embedState e (fun _ => false)
        (∑ i : Fin 4, ψ.amp i • ket (fun q : Fin N =>
          if h : q.val < Nat.clog 2 4 then natToBitString (Nat.clog 2 4) i.val ⟨q.val, h⟩
          else false)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, embedState_ket]
    refine congrArg (fun v : Fin 34 → Bool => α i • ket v) ?_
    funext q
    rw [hglue]
    by_cases hq : q.val < 2
    · have hq' : q.val < Nat.clog 2 4 := by omega
      simp only [hq, hq', ↓reduceDIte]
      exact (hnat_cast _ hclog i.val ⟨q.val, hq'⟩).symm
    · have hq' : ¬q.val < Nat.clog 2 4 := by omega
      simp only [hq, hq', ↓reduceDIte]
  rw [hin, Circuit.eval_mapWires_embedState, hEv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, embedState_ket]
  refine congrArg (fun v : Fin 34 → Bool => α i • ket v) ?_
  funext q
  rw [hglue]
  by_cases hq : 18 ≤ q.val
  · have hq' : Nat.clog 2 4 + 4 * 2 ^ 1 + 8 / 2 * 2 ^ 1 ≤ q.val := by omega
    simp only [hq, hq', ↓reduceDIte]
    have hidx : (⟨q.val - (Nat.clog 2 4 + 4 * 2 ^ 1 + 8 / 2 * 2 ^ 1), by omega⟩ :
        Fin ((8 / 2) * 2 ^ 2)) = ⟨q.val - 18, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    have h1 := example1_nrUnaryEncode
    fin_cases i
    · exact congrFun h1.1 _
    · exact congrFun h1.2.1 _
    · exact congrFun h1.2.2.1 _
    · exact congrFun h1.2.2.2 _
  · have hq' : ¬Nat.clog 2 4 + 4 * 2 ^ 1 + 8 / 2 * 2 ^ 1 ≤ q.val := by omega
    simp only [hq, hq', ↓reduceDIte]

/-! ### Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- The `1`-qubit `2`-sparse state `|+⟩ = (1/√2)(|0⟩ + |1⟩)` (`n = 1, d = 2`). -/
noncomputable def plusState : SparseState 1 2 where
  amp := fun _ => (1 / Real.sqrt 2 : ℝ)
  basis := ⟨fun i _ => i = 1, fun i j hij => by
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp_all⟩
  norm_sq_eq_one := by
    rw [Fin.sum_univ_two]
    have h1 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
    linarith

/-- Non-vacuity witness for **Theorem 1** in the `n = 1` regime (`|+⟩`, `n = 1, d = 2, m = 6`). -/
theorem witness_tradeoff_single_qubit :
    ∃ C : Circuit (1 + 6),
      IsElementary C ∧
      PreparesWithAncillas C plusState.toQubits ∧
      (circuitSize C : ℝ) ≤
        1000000 * ((1 : ℝ) * (2 : ℝ) / Real.logb 2 ((6 : ℝ) / (1 : ℝ)) +
          (1 : ℝ) * (2 : ℝ) / Real.logb 2 (2 : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        50000000 * ((1 : ℝ) * (2 : ℝ) * Real.logb 2 (6 : ℝ) /
            ((6 : ℝ) * Real.logb 2 ((6 : ℝ) / (1 : ℝ))) +
          Real.logb 2 ((1 : ℝ) * (2 : ℝ))) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    sparseStatePrep_tradeoff (n := 1) (d := 2) (m := 6) (by omega) (by omega) (by omega) plusState

/-- The `2`-qubit entangled Bell state `|Φ⁺⟩ = (1/√2)(|00⟩ + |11⟩)` (`n = 2, d = 2`). -/
noncomputable def bellState : SparseState 2 2 where
  amp := fun _ => (1 / Real.sqrt 2 : ℝ)
  basis := ⟨fun i _ => i = 1, fun i j hij => by
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp_all⟩
  norm_sq_eq_one := by
    rw [Fin.sum_univ_two]
    have h1 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
    linarith

/-- Non-vacuity witness for **Theorem 1** in the small-ancilla regime (`6 n ≤ m < 128 n`) on the
entangled Bell state `|Φ⁺⟩` (`n = 2, d = 2, m = 12`). -/
theorem witness_tradeoff_bell :
    ∃ C : Circuit (2 + 12),
      IsElementary C ∧
      PreparesWithAncillas C bellState.toQubits ∧
      (circuitSize C : ℝ) ≤
        1000000 * ((2 : ℝ) * (2 : ℝ) / Real.logb 2 ((12 : ℝ) / (2 : ℝ)) +
          (2 : ℝ) * (2 : ℝ) / Real.logb 2 (2 : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        50000000 * ((2 : ℝ) * (2 : ℝ) * Real.logb 2 (12 : ℝ) /
            ((12 : ℝ) * Real.logb 2 ((12 : ℝ) / (2 : ℝ))) +
          Real.logb 2 ((2 : ℝ) * (2 : ℝ))) := by
  simpa only [Nat.cast_ofNat] using
    sparseStatePrep_tradeoff (n := 2) (d := 2) (m := 12) (by omega) (by omega) (by omega) bellState

/-- Concrete `8`-qubit `4`-sparse equal superposition over the four basis strings of Example 1
(`α_i = 1/2`). -/
noncomputable def ex1UniformState : SparseState 8 4 :=
  ex1SparseState (fun _ => (1 / 2 : ℂ)) (by
    rw [Fin.sum_univ_four]
    have h : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    linarith)

/-- Non-vacuity witness for **Theorem 1** in the large-ancilla tradeoff regime (`m ≥ 128 n`) on
the `8`-qubit `4`-sparse Example 1 state with `m = 1024` ancillas. -/
theorem witness_tradeoff_ex1_large_ancilla :
    ∃ C : Circuit (8 + 1024),
      IsElementary C ∧
      PreparesWithAncillas C ex1UniformState.toQubits ∧
      (circuitSize C : ℝ) ≤
        1000000 * ((8 : ℝ) * (4 : ℝ) / Real.logb 2 ((1024 : ℝ) / (8 : ℝ)) +
          (8 : ℝ) * (4 : ℝ) / Real.logb 2 (4 : ℝ)) ∧
      (circuitDepth C : ℝ) ≤
        50000000 * ((8 : ℝ) * (4 : ℝ) * Real.logb 2 (1024 : ℝ) /
            ((1024 : ℝ) * Real.logb 2 ((1024 : ℝ) / (8 : ℝ))) +
          Real.logb 2 ((8 : ℝ) * (4 : ℝ))) := by
  simpa only [Nat.cast_ofNat] using
    sparseStatePrep_tradeoff (n := 8) (d := 4) (m := 1024)
      (by omega) (by omega) (by omega) ex1UniformState

/-- Non-vacuity witness for the `d = 1` companion (`sparseStatePrep_d_eq_one`) on `i |101⟩` with
zero ancillas (`n = 3, d = 1, m = 0`). -/
theorem witness_d_eq_one :
    let ψ : SparseState 3 1 :=
      { amp := fun _ => Complex.I
        basis := ⟨fun _ => ![true, false, true], fun i j _ => Subsingleton.elim i j⟩
        norm_sq_eq_one := by simp }
    ∃ C : Circuit (3 + 0),
      IsElementary C ∧
      PreparesWithAncillas C ψ.toQubits ∧
      circuitSize C ≤ 4 ∧
      circuitDepth C ≤ 2 :=
  sparseStatePrep_d_eq_one (n := 3) (m := 0) (by omega) _

end Papers.arxiv_2506_16964
