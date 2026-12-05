module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.CircuitOps
public import Papers.arxiv_2504_20832.Defs
public import Papers.arxiv_2504_20832.QFS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Linear-Depth 1D Exact QFT and Bit-Reversal Circuits

This module implements linear-depth 1D nearest-neighbor exact QFT and bit-reversal circuits for
Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier Transform in
Logarithmic Depth on a Line"* (`arXiv:2504.20832`), used as parallel `O(k)`-depth building blocks
inside Fourier Phase Estimation (`FPE.lean`).

## Main definitions

* `pipelinedSweepCircuit`: parameterized recursive pipelined sweep on `L` qubits of depth
  `≤ 2 * L`.
* `bitRevLineCircuit`: linear-depth 1D circuit implementing `bitRevUnitary L` in depth `≤ 2 * L`.
* `exactQftLineCircuit`: linear-depth 1D circuit implementing `qftOnQubits L` in depth `≤ 2 * L`.
* `exactQftReversedDaggerLineCircuit`: linear-depth 1D circuit implementing
  `bitRevUnitary L * star (qftOnQubits L)` in depth `≤ 4 * L`.

## Main results

* `pipelinedSweepCircuit_matrix_succ`: recursive wave-0 factoring of the pipelined sweep.
* `bitRevLineCircuit_matrix`, `exactQftLineCircuit_matrix`,
  `exactQftReversedDaggerLineCircuit_matrix`: exact unitary semantics for all `L : ℕ`.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ### Parameterized Pipelined Linear-Depth 1D Sweep (`pipelinedSweepCircuit`) -/

/-- The `t`-th layer of wave 0 on `L + 1` qubits:
- `t = 0`: `singleOp` at qubit `L`
- `1 ≤ t ≤ L`: `adjOp t` at adjacent pair `(L - t, L - t + 1)`
- `t > L`: empty layer. -/
noncomputable def wave0Layer (singleOp : Gate 1) (adjOp : ℕ → Gate 2) (L t : ℕ) :
    LineLayer (L + 1) :=
  if h0 : t = 0 then
    LineLayer.singleton (.single ⟨L, by omega⟩ singleOp)
  else if ht : t ≤ L then
    LineLayer.singleton (.adj ⟨L - t, by omega⟩ (by dsimp only; omega) (adjOp t))
  else
    LineLayer.empty (L + 1)

private theorem wave0Layer_support_le (singleOp : Gate 1) (adjOp : ℕ → Gate 2) (L t : ℕ)
    (ht2 : 2 ≤ t) (q : Fin (L + 1)) (hq : q ∈ (wave0Layer singleOp adjOp L t).support) :
    q.val + t ≤ L + 1 := by
  unfold wave0Layer at hq
  have h0 : t ≠ 0 := by omega
  rw [dite_eq_right h0] at hq
  by_cases ht : t ≤ L
  · rw [dite_eq_left ht, LineLayer.support_singleton] at hq
    simp only [LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> dsimp only <;> omega
  · rw [dite_eq_right ht, LineLayer.support_empty] at hq
    exact absurd hq (Finset.notMem_empty q)

private theorem wave0Layer_support_ge (singleOp : Gate 1) (adjOp : ℕ → Gate 2) (L t : ℕ)
    (q : Fin (L + 1)) (hq : q ∈ (wave0Layer singleOp adjOp L t).support) :
    L ≤ q.val + t := by
  unfold wave0Layer at hq
  by_cases h0 : t = 0
  · rw [dite_eq_left h0, LineLayer.support_singleton] at hq
    simp only [LineGate.support_single, Finset.mem_singleton] at hq
    rw [hq]; dsimp only; omega
  · rw [dite_eq_right h0] at hq
    by_cases ht : t ≤ L
    · rw [dite_eq_left ht, LineLayer.support_singleton] at hq
      simp only [LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> dsimp only <;> omega
    · rw [dite_eq_right ht, LineLayer.support_empty] at hq
      exact absurd hq (Finset.notMem_empty q)

private noncomputable def zipWave0 {W : ℕ} (A : ℕ → LineLayer W) (off : ℕ) :
    (B : LineCircuit W) →
    (∀ (j : ℕ) (hj : j < B.length), Disjoint (A (off + j)).support (B[j]'hj).support) →
    LineCircuit W
  | [], _ => []
  | b :: bs, hdisj =>
      let h0 : Disjoint (A off).support b.support := by
        simpa [Nat.add_zero] using hdisj 0 (Nat.zero_lt_succ _)
      let hrest : ∀ (j : ℕ) (hj : j < bs.length),
          Disjoint (A ((off + 1) + j)).support (bs[j]'hj).support := fun j hj => by
        have h := hdisj (j + 1) (Nat.succ_lt_succ hj)
        have heq : off + (j + 1) = (off + 1) + j := by omega
        simpa [heq] using h
      (A off).merge b h0 :: zipWave0 A (off + 1) bs hrest

private theorem length_zipWave0 {W : ℕ} (A : ℕ → LineLayer W) (off : ℕ) (B : LineCircuit W)
    (hdisj : ∀ (j : ℕ) (hj : j < B.length), Disjoint (A (off + j)).support (B[j]'hj).support) :
    (zipWave0 A off B hdisj).length = B.length := by
  induction B generalizing off with
  | nil => rfl
  | cons b bs ih =>
    simp only [zipWave0, List.length_cons, ih]

private theorem getElem_zipWave0_support {W : ℕ} (A : ℕ → LineLayer W) (off : ℕ)
    (B : LineCircuit W)
    (hdisj : ∀ (j : ℕ) (hj : j < B.length), Disjoint (A (off + j)).support (B[j]'hj).support)
    (j : ℕ) (hj : j < (zipWave0 A off B hdisj).length) :
    ((zipWave0 A off B hdisj)[j]'hj).support =
      (A (off + j)).support ∪ (B[j]'(by rwa [length_zipWave0] at hj)).support := by
  induction B generalizing off j with
  | nil => simp [zipWave0] at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [zipWave0, List.getElem_cons_zero, LineLayer.support_merge, Nat.add_zero]
    | succ j' =>
      simp only [zipWave0, List.getElem_cons_succ]
      rw [ih (off + 1) _ j' (by simpa [zipWave0] using hj)]
      have heq : off + 1 + j' = off + (j' + 1) := by omega
      rw [heq]

private theorem matrix_zipWave0 {W : ℕ} (A : ℕ → LineLayer W) (off : ℕ) (B : LineCircuit W)
    (hdisj : ∀ (j : ℕ) (hj : j < B.length), Disjoint (A (off + j)).support (B[j]'hj).support)
    (hcomm : ∀ (i j : ℕ) (_ : i < j) (hj : j < B.length),
      Disjoint (A (off + j)).support (B[i]'(by omega)).support) :
    (zipWave0 A off B hdisj).matrix =
      B.matrix * LineCircuit.matrix ((List.range B.length).map fun j => A (off + j)) := by
  induction B generalizing off with
  | nil =>
    simp [zipWave0, LineCircuit.matrix_nil]
  | cons b bs ih =>
    have hrest_comm : ∀ (i j : ℕ) (_ : i < j) (hj : j < bs.length),
        Disjoint (A (off + 1 + j)).support (bs[i]'(by omega)).support := fun i j hij hj => by
      have h := hcomm (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)
      have heq : off + (j + 1) = off + 1 + j := by omega
      simpa [heq] using h
    set As : LineCircuit W := (List.range bs.length).map fun j => A (off + 1 + j)
    have hA_bs : Disjoint As.support b.support := by
      rw [Finset.disjoint_left]
      intro q hqA hqb
      rw [LineCircuit.mem_support_iff] at hqA
      obtain ⟨L, hL, hqL⟩ := hqA
      rw [List.mem_map] at hL
      obtain ⟨j, hj, rfl⟩ := hL
      rw [List.mem_range] at hj
      have h := hcomm 0 (j + 1) (Nat.zero_lt_succ j) (Nat.succ_lt_succ hj)
      have heq : off + (j + 1) = off + 1 + j := by omega
      rw [heq] at h
      exact Finset.disjoint_left.mp h hqL hqb
    have hrange : ((List.range (bs.length + 1)).map fun j => A (off + j)) = A off :: As := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      congr 1; omega
    simp only [zipWave0, LineCircuit.matrix_cons, LineLayer.matrix_merge, List.length_cons,
      hrange]
    rw [ih (off + 1) _ hrest_comm]
    calc LineCircuit.matrix bs * As.matrix * (b.matrix * (A off).matrix)
        = LineCircuit.matrix bs * (As.matrix * b.matrix) * (A off).matrix := by
            simp only [mul_assoc]
      _ = LineCircuit.matrix bs * (b.matrix * As.matrix) * (A off).matrix := by
          rw [LineCircuit.matrix_comm_layer_of_disjoint hA_bs]
      _ = (LineCircuit.matrix bs * b.matrix) * (As.matrix * (A off).matrix) := by
          simp only [mul_assoc]

private noncomputable def pipelinedSweepAux (singleOp : Gate 1) (adjOp : ℕ → Gate 2) :
    (L : ℕ) →
    { C : LineCircuit L //
      (L ≥ 1 → C.length = 2 * L - 1) ∧
      (∀ (t : ℕ) (ht : t < C.length) (q : Fin L), q ∈ (C[t]'ht).support → L - 1 ≤ q.val + t) }
  | 0 => ⟨[], fun h => absurd h (by omega), fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | 1 =>
      ⟨[LineLayer.singleton (.single 0 singleOp)], fun _ => rfl, fun t ht q _ => by omega⟩
  | k + 2 =>
      let sub := pipelinedSweepAux singleOp adjOp (k + 1)
      let B : LineCircuit (k + 2) := sub.1.shift 1 (by omega)
      have hBlen : B.length = 2 * k + 1 := by
        have h := sub.2.1 (by omega)
        rw [show B.length = sub.1.length from LineCircuit.length_shift 1 (by omega) sub.1]
        omega
      have hBsupp : ∀ (j : ℕ) (hj : j < B.length) (q : Fin (k + 2)),
          q ∈ (B[j]'hj).support → k + 1 ≤ q.val + j ∧ 1 ≤ q.val := by
        intro j hj q hq
        have hj' : j < sub.1.length := by rwa [LineCircuit.length_shift] at hj
        have hget : B[j]'hj = (sub.1[j]'hj').shift 1 (by omega) :=
          LineCircuit.getElem_shift 1 (by omega) sub.1 j hj
        rw [hget, LineLayer.support_shift, Finset.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        have hsub := sub.2.2 j hj' p hp
        simp only [Cslib.Quantum.blockEmb_apply_val]
        omega
      let A : ℕ → LineLayer (k + 2) := wave0Layer singleOp adjOp (k + 1)
      have hdisj : ∀ (j : ℕ) (hj : j < B.length),
          Disjoint (A (2 + j)).support (B[j]'hj).support := by
        intro j hj
        rw [Finset.disjoint_left]
        intro q hqA hqB
        have h1 := wave0Layer_support_le singleOp adjOp (k + 1) (2 + j) (by omega) q hqA
        have h2 := (hBsupp j hj q hqB).1
        omega
      let C : LineCircuit (k + 2) := A 0 :: A 1 :: zipWave0 A 2 B hdisj
      ⟨C,
        fun _ => by
          simp only [C, List.length_cons, length_zipWave0, hBlen]
          omega,
        fun t ht q hq => by
          cases t with
          | zero =>
            simp only [C, List.getElem_cons_zero] at hq
            have := wave0Layer_support_ge singleOp adjOp (k + 1) 0 q hq
            omega
          | succ t1 =>
            cases t1 with
            | zero =>
              simp only [C, List.getElem_cons_succ, List.getElem_cons_zero] at hq
              have := wave0Layer_support_ge singleOp adjOp (k + 1) 1 q hq
              omega
            | succ j =>
              simp only [C, List.getElem_cons_succ] at hq
              have hj' : j < (zipWave0 A 2 B hdisj).length := by
                simpa [C] using ht
              rw [getElem_zipWave0_support A 2 B hdisj j hj', Finset.mem_union] at hq
              rcases hq with hqA | hqB
              · have := wave0Layer_support_ge singleOp adjOp (k + 1) (2 + j) q hqA
                omega
              · have := (hBsupp j (by rwa [length_zipWave0] at hj') q hqB).1
                omega⟩

/-- Parameterized pipelined 1D nearest-neighbor sweep circuit on `L` qubits (depth `≤ 2 * L`). -/
noncomputable def pipelinedSweepCircuit (singleOp : Gate 1) (adjOp : ℕ → Gate 2) (L : ℕ) :
    LineCircuit L :=
  (pipelinedSweepAux singleOp adjOp L).1

/-- Sequential wave-0 circuit on `L + 1` qubits (`singleOp` on `L`, then `adjOp 1` on `(L-1, L)`,
..., `adjOp L` on `(0, 1)`). -/
noncomputable def wave0Circuit (singleOp : Gate 1) (adjOp : ℕ → Gate 2) (L : ℕ) :
    LineCircuit (L + 1) :=
  (List.range (L + 1)).map (wave0Layer singleOp adjOp L)

theorem depth_pipelinedSweepCircuit_le (singleOp : Gate 1) (adjOp : ℕ → Gate 2) (L : ℕ) :
    (pipelinedSweepCircuit singleOp adjOp L).depth ≤ 2 * L := by
  cases L with
  | zero => simp [pipelinedSweepCircuit, pipelinedSweepAux, LineCircuit.depth_nil]
  | succ k =>
    have h := (pipelinedSweepAux singleOp adjOp (k + 1)).2.1 (Nat.succ_pos k)
    change (pipelinedSweepAux singleOp adjOp (k + 1)).1.length ≤ 2 * (k + 1)
    omega

/-- **Pipelined Wave-0 Factoring Theorem**: for every `L : ℕ`,
`(pipelinedSweepCircuit singleOp adjOp (L + 1)).matrix` factors as
`((pipelinedSweepCircuit singleOp adjOp L).shift 1 _).matrix * (wave0Circuit ...).matrix`. -/
theorem pipelinedSweepCircuit_matrix_succ (singleOp : Gate 1) (adjOp : ℕ → Gate 2) (L : ℕ) :
    (pipelinedSweepCircuit singleOp adjOp (L + 1)).matrix =
      ((pipelinedSweepCircuit singleOp adjOp L).shift 1 (by omega)).matrix *
        (wave0Circuit singleOp adjOp L).matrix := by
  cases L with
  | zero =>
    simp [pipelinedSweepCircuit, pipelinedSweepAux, wave0Circuit, wave0Layer, LineCircuit.shift_nil,
      LineCircuit.matrix_cons, LineCircuit.matrix_nil]
  | succ k =>
    let sub := pipelinedSweepAux singleOp adjOp (k + 1)
    let B : LineCircuit (k + 2) := sub.1.shift 1 (by omega)
    let A : ℕ → LineLayer (k + 2) := wave0Layer singleOp adjOp (k + 1)
    have hBlen : B.length = 2 * k + 1 := by
      have h := sub.2.1 (by omega)
      rw [show B.length = sub.1.length from LineCircuit.length_shift 1 (by omega) sub.1]
      omega
    have hBsupp : ∀ (j : ℕ) (hj : j < B.length) (q : Fin (k + 2)),
        q ∈ (B[j]'hj).support → k + 1 ≤ q.val + j := by
      intro j hj q hq
      have hj' : j < sub.1.length := by rwa [LineCircuit.length_shift] at hj
      have hget : B[j]'hj = (sub.1[j]'hj').shift 1 (by omega) :=
        LineCircuit.getElem_shift 1 (by omega) sub.1 j hj
      rw [hget, LineLayer.support_shift, Finset.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hsub := sub.2.2 j hj' p hp
      simp only [Cslib.Quantum.blockEmb_apply_val]
      omega
    have hcomm : ∀ (i j : ℕ) (_ : i < j) (hj : j < B.length),
        Disjoint (A (2 + j)).support (B[i]'(by omega)).support := by
      intro i j hij hj
      rw [Finset.disjoint_left]
      intro q hqA hqB
      have h1 := wave0Layer_support_le singleOp adjOp (k + 1) (2 + j) (by omega) q hqA
      have h2 := hBsupp i (by omega) q hqB
      omega
    have hCeq : (pipelinedSweepCircuit singleOp adjOp (k + 2)).matrix =
        LineCircuit.matrix (A 0 :: A 1 :: zipWave0 A 2 B (fun j hj => by
          rw [Finset.disjoint_left]
          intro q hqA hqB
          have h1 := wave0Layer_support_le singleOp adjOp (k + 1) (2 + j) (by omega) q hqA
          have h2 := hBsupp j hj q hqB
          omega)) := rfl
    rw [hCeq, LineCircuit.matrix_cons, LineCircuit.matrix_cons, matrix_zipWave0 A 2 B _ hcomm]
    have hwave : LineCircuit.matrix ((List.range B.length).map fun j => A (2 + j)) *
          (A 1).matrix * (A 0).matrix =
        (wave0Circuit singleOp adjOp (k + 1)).matrix := by
      have hsplit : (A 0 :: A 1 :: (List.range (2 * k + 1)).map fun j => A (2 + j)) =
          (List.range (2 * k + 3)).map A := by
        conv_rhs =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_map,
            List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; congr 1
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply]
        congr 1; omega
      have hmat1 : LineCircuit.matrix ((List.range B.length).map fun j => A (2 + j)) *
            (A 1).matrix * (A 0).matrix =
          LineCircuit.matrix ((List.range (2 * k + 3)).map A) := by
        rw [hBlen, ← hsplit, LineCircuit.matrix_cons, LineCircuit.matrix_cons]
      rw [hmat1]
      have htail_empty : ∀ m ≥ k + 2, LineCircuit.matrix ((List.range m).map A) =
          LineCircuit.matrix ((List.range (k + 2)).map A) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ih =>
          by_cases heq : m' = k + 1
          · subst heq; rfl
          · have hm' : m' ≥ k + 2 := by omega
            rw [List.range_succ, List.map_append, List.map_singleton, LineCircuit.matrix_append,
              LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul, ih hm']
            have hAempty : A m' = LineLayer.empty (k + 2) := by
              simp only [A, wave0Layer]
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            rw [hAempty, LineLayer.matrix_empty, one_mul]
      exact htail_empty (2 * k + 3) (by omega)
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (A 1).matrix, hwave]
    rfl

/-! ### Shared Leftward-Sweep Wire Permutation -/

private def sweepPermFwd (L m : ℕ) (_hm : m ≤ L) (q : Fin (L + 1)) : Fin (L + 1) :=
  if h1 : q.val < L - m then q
  else if h2 : q.val = L - m then ⟨L, by omega⟩
  else ⟨q.val - 1, by have := q.isLt; omega⟩

private def sweepPermInv (L m : ℕ) (_hm : m ≤ L) (p : Fin (L + 1)) : Fin (L + 1) :=
  if h1 : p.val < L - m then p
  else if h2 : p.val = L then ⟨L - m, by omega⟩
  else ⟨p.val + 1, by have := p.isLt; omega⟩

/-- Wire permutation produced by sweeping wire `L` left `m` steps across `L - 1, ..., L - m`. -/
private def sweepPerm (L m : ℕ) (hm : m ≤ L) : Equiv.Perm (Fin (L + 1)) where
  toFun := sweepPermFwd L m hm
  invFun := sweepPermInv L m hm
  left_inv q := by
    have hq := q.isLt
    by_cases h1 : q.val < L - m
    · have hf : sweepPermFwd L m hm q = q := by unfold sweepPermFwd; exact dite_eq_left h1
      rw [hf]; unfold sweepPermInv; exact dite_eq_left h1
    · by_cases h2 : q.val = L - m
      · have hf : sweepPermFwd L m hm q = ⟨L, by omega⟩ := by
          unfold sweepPermFwd; rw [dite_eq_right h1, dite_eq_left h2]
        rw [hf]; apply Fin.ext; unfold sweepPermInv; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left rfl]; dsimp only; omega
      · have hf : sweepPermFwd L m hm q = ⟨q.val - 1, by omega⟩ := by
          unfold sweepPermFwd; rw [dite_eq_right h1, dite_eq_right h2]
        rw [hf]; apply Fin.ext; unfold sweepPermInv; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
  right_inv p := by
    have hp := p.isLt
    by_cases h1 : p.val < L - m
    · have hi : sweepPermInv L m hm p = p := by unfold sweepPermInv; exact dite_eq_left h1
      rw [hi]; unfold sweepPermFwd; exact dite_eq_left h1
    · by_cases h2 : p.val = L
      · have hi : sweepPermInv L m hm p = ⟨L - m, by omega⟩ := by
          unfold sweepPermInv; rw [dite_eq_right h1, dite_eq_left h2]
        rw [hi]; apply Fin.ext; unfold sweepPermFwd; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left rfl]; dsimp only; omega
      · have hi : sweepPermInv L m hm p = ⟨p.val + 1, by omega⟩ := by
          unfold sweepPermInv; rw [dite_eq_right h1, dite_eq_right h2]
        rw [hi]; apply Fin.ext; unfold sweepPermFwd; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega

private theorem sweepPerm_zero (L : ℕ) :
    sweepPerm L 0 (Nat.zero_le L) = Equiv.refl (Fin (L + 1)) := by
  ext q
  change (sweepPermFwd L 0 (Nat.zero_le L) q : ℕ) = q.val
  unfold sweepPermFwd
  by_cases hq : q.val < L
  · rw [Nat.sub_zero, dite_eq_left hq]
  · rw [Nat.sub_zero, dite_eq_right hq]
    have hqL : q.val = L := by have := q.isLt; omega
    rw [dite_eq_left hqL]; dsimp only; omega

private theorem swap_trans_sweepPerm (L m : ℕ) (hm : m + 1 ≤ L) :
    (Equiv.swap (⟨L - (m + 1), by omega⟩ : Fin (L + 1)) ⟨L - (m + 1) + 1, by omega⟩).trans
      (sweepPerm L m (by omega)) = sweepPerm L (m + 1) hm := by
  ext q
  change (sweepPermFwd L m (by omega)
      (Equiv.swap (⟨L - (m + 1), by omega⟩ : Fin (L + 1)) ⟨L - (m + 1) + 1, by omega⟩ q) : ℕ) =
    (sweepPermFwd L (m + 1) hm q : ℕ)
  by_cases hlt : q.val < L - (m + 1)
  · have hne0 : q ≠ ⟨L - (m + 1), by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hne1 : q ≠ ⟨L - (m + 1) + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    unfold sweepPermFwd
    rw [dite_eq_left (by omega), dite_eq_left hlt]
  · by_cases heq0 : q.val = L - (m + 1)
    · have hq0 : q = ⟨L - (m + 1), by omega⟩ := Fin.ext heq0
      rw [hq0, Equiv.swap_apply_left]
      unfold sweepPermFwd; dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
    · by_cases heq1 : q.val = L - (m + 1) + 1
      · have hq1 : q = ⟨L - (m + 1) + 1, by omega⟩ := Fin.ext heq1
        rw [hq1, Equiv.swap_apply_right]
        unfold sweepPermFwd; dsimp only
        rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        dsimp only; omega
      · have hne0 : q ≠ ⟨L - (m + 1), by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hne1 : q ≠ ⟨L - (m + 1) + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        unfold sweepPermFwd
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hlt,
          dite_eq_right heq0]

/-! ### Instantiation 1: Linear-Depth 1D Bit-Reversal Circuit (`bitRevLineCircuit`) -/

/-- Linear-depth 1D nearest-neighbor circuit implementing bit reversal `bitRevUnitary L`
in depth `≤ 2 * L`. -/
noncomputable def bitRevLineCircuit (L : ℕ) : LineCircuit L :=
  pipelinedSweepCircuit 1 (fun _ => swapGate) L

theorem depth_bitRevLineCircuit_le (L : ℕ) : (bitRevLineCircuit L).depth ≤ 2 * L :=
  depth_pipelinedSweepCircuit_le 1 (fun _ => swapGate) L

private theorem wave0Circuit_bitRev_matrix (L : ℕ) :
    (wave0Circuit 1 (fun _ => swapGate) L).matrix =
      permUnitary (wirePerm (sweepPerm L L le_rfl)) := by
  have hprefix : ∀ m (hm : m ≤ L),
      LineCircuit.matrix ((List.range (m + 1)).map (wave0Layer 1 (fun _ => swapGate) L)) =
        permUnitary (wirePerm (sweepPerm L m hm)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.zero_add, List.range_one, List.map_singleton, LineCircuit.matrix_cons,
        LineCircuit.matrix_nil, one_mul, wave0Layer, ↓reduceDIte, LineLayer.matrix_singleton,
        LineGate.toPlacedGate_single]
      have h1 : place (LineGate.singleEmb (W := L + 1) ⟨L, by omega⟩) (1 : Gate 1) = 1 :=
        map_one _
      change place (LineGate.singleEmb (W := L + 1) ⟨L, by omega⟩) (1 : Gate 1) = _
      rw [h1, sweepPerm_zero, permUnitary_wirePerm_refl]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, LineCircuit.matrix_append,
        LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul, ih (by omega)]
      have hlayer : (wave0Layer 1 (fun _ => swapGate) L (m + 1)).matrix =
          permUnitary (wirePerm
            (Equiv.swap (⟨L - (m + 1), by omega⟩ : Fin (L + 1)) ⟨L - (m + 1) + 1, by omega⟩)) := by
        simp only [wave0Layer]
        rw [dite_eq_right (Nat.succ_ne_zero m), dite_eq_left hm, LineLayer.matrix_singleton]
        exact placed_swap_matrix ⟨L - (m + 1), by omega⟩ (by dsimp only; omega)
      rw [hlayer, permUnitary_wirePerm_mul, swap_trans_sweepPerm L m hm]
  exact hprefix L le_rfl

/-- `bitRevLineCircuit L` implements `bitRevUnitary L` exactly for every `L : ℕ`. -/
theorem bitRevLineCircuit_matrix (L : ℕ) :
    (bitRevLineCircuit L).matrix = bitRevUnitary L := by
  induction L with
  | zero =>
    apply Subtype.ext
    ext y x
    rw [bitRevLineCircuit, pipelinedSweepCircuit, pipelinedSweepAux]
    simp only [LineCircuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply, bitRevUnitary_apply]
    have hyx : y = x := funext fun i => i.elim0
    have hxb : x = bitRev 0 x := funext fun i => i.elim0
    subst hyx
    simp [← hxb]
  | succ k ih =>
    rw [bitRevLineCircuit, pipelinedSweepCircuit_matrix_succ, ← bitRevLineCircuit,
      wave0Circuit_bitRev_matrix]
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, bitRevUnitary_apply]
    let z₀ : Fin (k + 1) → Bool := wirePerm (sweepPerm k k le_rfl) x
    have hz₀_0 : z₀ 0 = x ⟨k, by omega⟩ := by
      simp only [z₀, wirePerm_apply]
      change x (sweepPermFwd k k le_rfl 0) = _
      unfold sweepPermFwd
      rw [Nat.sub_self, dite_eq_right (Nat.not_lt_zero _), dite_eq_left (Fin.val_zero _)]
    have hz₀_succ : ∀ i : Fin k, z₀ (Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i) =
        x ⟨i.val, by omega⟩ := by
      intro i
      simp only [z₀, wirePerm_apply]
      change x (sweepPermFwd k k le_rfl
        (Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i)) = _
      unfold sweepPermFwd
      have hpos : (Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i : ℕ) =
          i.val + 1 :=
        Cslib.Quantum.blockEmb_apply_val (m := k) (N := k + 1) 1 (by omega) i
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1
    rw [Finset.sum_eq_single z₀]
    · rw [permUnitary_apply, ite_eq_left rfl, mul_one, LineCircuit.matrix_shift_apply, ih,
        bitRevUnitary_apply]
      have hiff : (Cslib.Quantum.AgreeOff
              (Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega)) y z₀ ∧
            y ∘ Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) =
              bitRev k (z₀ ∘ Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega))) ↔
          y = bitRev (k + 1) x := by
        constructor
        · rintro ⟨hoff, hrev⟩
          funext j
          rw [bitRev_apply]
          by_cases hj : j.val = 0
          · have hj0 : j = 0 := Fin.ext hj
            subst hj0
            have hnot : ∀ i : Fin k,
                Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i ≠ 0 := by
              intro i hi
              have hv := congrArg Fin.val hi
              rw [Cslib.Quantum.blockEmb_apply_val, Fin.val_zero] at hv
              omega
            rw [hoff 0 hnot, hz₀_0]
            rfl
          · let i : Fin k := ⟨j.val - 1, by have := j.isLt; omega⟩
            have hi : Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i = j := by
              apply Fin.ext; rw [Cslib.Quantum.blockEmb_apply_val]; dsimp only [i]; omega
            have h1 := congrFun hrev i
            simp only [Function.comp_apply, hi, bitRev_apply] at h1
            rw [h1, hz₀_succ i.rev]
            congr 1; apply Fin.ext; dsimp only [Fin.rev, i]; omega
        · intro hy
          refine ⟨fun j hj => ?_, ?_⟩
          · have hj0 : j = 0 := Fin.ext (by
              by_contra hne
              have hne' : j.val ≠ 0 := by simpa [Fin.val_zero] using hne
              exact hj ⟨j.val - 1, by have := j.isLt; omega⟩ (Fin.ext (by
                rw [Cslib.Quantum.blockEmb_apply_val]; dsimp only; omega)))
            subst hj0
            rw [hy, bitRev_apply, hz₀_0]
            rfl
          · funext i
            simp only [Function.comp_apply, bitRev_apply, hy, hz₀_succ]
            congr 1; apply Fin.ext
            rw [Fin.val_rev, Cslib.Quantum.blockEmb_apply_val]; dsimp only [Fin.rev]; omega
      by_cases hc : y = bitRev (k + 1) x
      · obtain ⟨h1, h2⟩ := hiff.mpr hc
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hc]
      · rw [ite_eq_right hc]
        by_cases h1 : Cslib.Quantum.AgreeOff (Cslib.Quantum.blockEmb (m := k) 1 (by omega)) y z₀
        · rw [ite_eq_left h1]
          have hn2 : y ∘ Cslib.Quantum.blockEmb (m := k) 1 (by omega) ≠
              bitRev k (z₀ ∘ Cslib.Quantum.blockEmb (m := k) 1 (by omega)) :=
            fun h2 => hc (hiff.mp ⟨h1, h2⟩)
          rw [ite_eq_right hn2]
        · rw [ite_eq_right h1]
    · intro z _ hz
      rw [permUnitary_apply, ite_eq_right hz, mul_zero]
    · simp

/-! ### Instantiation 2: Linear-Depth 1D Exact QFT Circuit (`exactQftLineCircuit`) -/

/-- Phase factor matching `ctrlRkGate_apply` for exact QFT sweeps. -/
private noncomputable def qftCrPhase (k : ℕ) (a b : Bool) : ℂ :=
  if a && b then Complex.exp (Complex.I * (2 * Real.pi / (2 ^ k : ℕ))) else 1

private theorem qftCrPhase_mul_star (k : ℕ) (a b : Bool) :
    qftCrPhase k a b * star (qftCrPhase k a b) = 1 := by
  by_cases h : a && b
  · set θ : ℝ := 2 * Real.pi / (2 ^ k : ℕ)
    have hcr : qftCrPhase k a b = Complex.exp (Complex.I * (θ : ℂ)) := by
      simp only [qftCrPhase, h, ↓reduceIte, θ]
      push_cast; rfl
    rw [hcr, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  · simp [qftCrPhase, h]

/-- Combined controlled-phase and SWAP gate `SWAP · CR_k` (a single 2-qubit gate). -/
noncomputable def swapCtrlRkGate (k : ℕ) : Gate 2 :=
  swapGate * ctrlRkGate k

private theorem swapCtrlRkGate_apply (k : ℕ) (y x : Fin 2 → Bool) :
    (swapCtrlRkGate k : Matrix _ _ ℂ) y x =
      if y 0 = x 1 ∧ y 1 = x 0 then qftCrPhase k (x 0) (x 1) else 0 := by
  rw [swapCtrlRkGate, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [swapGate_apply, ctrlRkGate_apply, ite_eq_left rfl]
    by_cases h : y 0 = x 1 ∧ y 1 = x 0
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
      simp only [qftCrPhase]; push_cast; rfl
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  · intro z _ hz
    rw [ctrlRkGate_apply, ite_eq_right hz, mul_zero]
  · simp

private theorem placed_swapCtrlRk_matrix {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) (k : ℕ) :
    (LineGate.adj q hq (swapCtrlRkGate k)).toPlacedGate.matrix =
      permUnitary (wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩)) *
        diagUnitary (fun x => qftCrPhase k (x q) (x ⟨q.val + 1, hq⟩))
          (fun x => qftCrPhase_mul_star k (x q) (x ⟨q.val + 1, hq⟩)) := by
  apply Subtype.ext
  ext y x
  change (place (LineGate.adjEmb q hq) (swapCtrlRkGate k) : Matrix _ _ ℂ) y x = _
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [diagUnitary_apply, ite_eq_left rfl, permUnitary_apply, place_apply, swapCtrlRkGate_apply]
    simp only [Function.comp_apply, LineGate.adjEmb_zero, LineGate.adjEmb_one]
    have hiff : ((∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j) ∧
          (y q = x ⟨q.val + 1, hq⟩ ∧ y ⟨q.val + 1, hq⟩ = x q)) ↔
        y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x := by
      constructor
      · rintro ⟨hoff, h0, h1⟩
        funext j
        rw [wirePerm_apply]
        by_cases hj0 : j = q
        · subst hj0; rw [Equiv.swap_apply_left]; exact h0
        · by_cases hj1 : j = ⟨q.val + 1, hq⟩
          · subst hj1; rw [Equiv.swap_apply_right]; exact h1
          · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
            apply hoff j
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hj0 (by simpa [LineGate.adjEmb_zero] using hi.symm)
            · exact hj1 (by simpa [LineGate.adjEmb_one] using hi.symm)
      · intro h
        refine ⟨fun j hj => ?_, ?_, ?_⟩
        · have hj0 : j ≠ q := fun heq => hj ⟨0, by rw [LineGate.adjEmb_zero, heq]⟩
          have hj1 : j ≠ ⟨q.val + 1, hq⟩ := fun heq => hj ⟨1, by rw [LineGate.adjEmb_one, heq]⟩
          rw [h, wirePerm_apply, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        · rw [h, wirePerm_apply, Equiv.swap_apply_left]
        · rw [h, wirePerm_apply, Equiv.swap_apply_right]
    by_cases h : y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x
    · obtain ⟨hoff, h01⟩ := hiff.mpr h
      rw [ite_eq_left hoff, ite_eq_left h01, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, zero_mul]
      by_cases hoff : ∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j
      · rw [ite_eq_left hoff]
        have hn01 : ¬(y q = x ⟨q.val + 1, hq⟩ ∧ y ⟨q.val + 1, hq⟩ = x q) :=
          fun h01 => h (hiff.mp ⟨hoff, h01⟩)
        rw [ite_eq_right hn01]
      · rw [ite_eq_right hoff]
  · intro z _ hz
    rw [diagUnitary_apply, ite_eq_right hz, mul_zero]
  · simp

/-- Linear-depth 1D nearest-neighbor circuit implementing exact `qftOnQubits L` in depth
`≤ 2 * L`. -/
noncomputable def exactQftLineCircuit (L : ℕ) : LineCircuit L :=
  pipelinedSweepCircuit Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L

theorem depth_exactQftLineCircuit_le (L : ℕ) : (exactQftLineCircuit L).depth ≤ 2 * L :=
  depth_pipelinedSweepCircuit_le Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L

private theorem wave0Circuit_qft_matrix_apply (L : ℕ) (y x : Fin (L + 1) → Bool) :
    ((wave0Circuit Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L).matrix : Matrix _ _ ℂ) y x =
      if ∀ r : Fin L, y ⟨r.val + 1, by omega⟩ = x ⟨r.val, by omega⟩ then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((y 0).toNat : ℂ) *
            ((bitsEquivZMod (L + 1) x).val : ℂ) / (2 ^ (L + 1) : ℕ))
      else 0 := by
  let sweepPhase : (m : ℕ) → (Fin (L + 1) → Bool) → ℂ := fun m z =>
    ∏ r ∈ Finset.Ico (L - m) L,
      if hr : r < L then qftCrPhase (L + 1 - r) (z ⟨r, by omega⟩) (z ⟨L, by omega⟩) else 1
  have hsweepPhase_unit : ∀ m z, sweepPhase m z * star (sweepPhase m z) = 1 := by
    intro m z
    simp only [sweepPhase, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    split_ifs
    · exact qftCrPhase_mul_star _ _ _
    · simp
  have hsweep : ∀ m (hm : m ≤ L),
      LineCircuit.matrix ((List.range m).map fun j =>
          wave0Layer Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L (j + 1)) =
        permUnitary (wirePerm (sweepPerm L m hm)) *
          diagUnitary (sweepPhase m) (hsweepPhase_unit m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.map_nil, LineCircuit.matrix_nil, sweepPerm_zero,
        permUnitary_wirePerm_refl, one_mul]
      apply Subtype.ext
      ext u v
      rw [Submonoid.coe_one, Matrix.one_apply, diagUnitary_apply]
      have hph : sweepPhase 0 v = 1 := by simp [sweepPhase]
      rw [hph]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, LineCircuit.matrix_append,
        LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul, ih (by omega)]
      have hlayer : (wave0Layer Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L (m + 1)).matrix =
          permUnitary (wirePerm (Equiv.swap ⟨L - (m + 1), by omega⟩ ⟨L - (m + 1) + 1, by omega⟩)) *
            diagUnitary
              (fun z : Fin (L + 1) → Bool =>
                qftCrPhase (m + 2) (z ⟨L - (m + 1), by omega⟩) (z ⟨L - (m + 1) + 1, by omega⟩))
              (fun z => qftCrPhase_mul_star _ _ _) := by
        simp only [wave0Layer]
        rw [dite_eq_right (Nat.succ_ne_zero m), dite_eq_left hm, LineLayer.matrix_singleton]
        exact placed_swapCtrlRk_matrix ⟨L - (m + 1), by omega⟩ (by dsimp only; omega) (m + 2)
      rw [hlayer]
      set Sw := permUnitary (wirePerm
        (Equiv.swap (⟨L - (m + 1), by omega⟩ : Fin (L + 1)) ⟨L - (m + 1) + 1, by omega⟩))
      set Pm := permUnitary (wirePerm (sweepPerm L m (by omega)))
      set Dm := diagUnitary (sweepPhase m) (hsweepPhase_unit m)
      set Dstep := diagUnitary
        (fun z : Fin (L + 1) → Bool =>
          qftCrPhase (m + 2) (z ⟨L - (m + 1), by omega⟩) (z ⟨L - (m + 1) + 1, by omega⟩))
        (fun z => qftCrPhase_mul_star _ _ _)
      have hPstarP : Pm * star Pm = 1 := by
        apply Subtype.ext; exact Matrix.mem_unitaryGroup_iff.mp Pm.2
      have hmove : Dstep * Pm = Pm * (star Pm * Dstep * Pm) := by
        calc Dstep * Pm = 1 * (Dstep * Pm) := (one_mul _).symm
          _ = (Pm * star Pm) * (Dstep * Pm) := by rw [hPstarP]
          _ = Pm * (star Pm * Dstep * Pm) := by simp only [mul_assoc]
      calc (Sw * Dstep) * (Pm * Dm)
          = Sw * (Dstep * Pm) * Dm := by simp only [mul_assoc]
        _ = (Sw * Pm) * ((star Pm * Dstep * Pm) * Dm) := by rw [hmove]; simp only [mul_assoc]
        _ = permUnitary (wirePerm (sweepPerm L (m + 1) hm)) *
              diagUnitary (sweepPhase (m + 1)) (hsweepPhase_unit (m + 1)) := by
            congr 1
            · rw [permUnitary_wirePerm_mul, swap_trans_sweepPerm L m hm]
            · rw [conj_permUnitary_diagUnitary, diagUnitary_mul]
              apply Subtype.ext
              ext u v
              rw [diagUnitary_apply, diagUnitary_apply]
              split_ifs with huv
              · subst huv
                have hIco : Finset.Ico (L - (m + 1)) L =
                    insert (L - (m + 1)) (Finset.Ico (L - m) L) := by
                  ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                have hnotmem : L - (m + 1) ∉ Finset.Ico (L - m) L := by
                  simp only [Finset.mem_Ico]; omega
                have hsp : sweepPhase (m + 1) u =
                    (if hr : L - (m + 1) < L then
                      qftCrPhase (L + 1 - (L - (m + 1))) (u ⟨L - (m + 1), by omega⟩)
                        (u ⟨L, by omega⟩)
                    else 1) * sweepPhase m u := by
                  simp only [sweepPhase, hIco, Finset.prod_insert hnotmem]
                rw [hsp]
                congr 1
                have h1 : sweepPerm L m (by omega) ⟨L - (m + 1), by omega⟩ =
                    ⟨L - (m + 1), by omega⟩ := by
                  apply Fin.ext
                  change (sweepPermFwd L m (by omega) ⟨L - (m + 1), by omega⟩ : ℕ) = _
                  unfold sweepPermFwd; dsimp only
                  rw [dite_eq_left (by omega)]
                have h2 : sweepPerm L m (by omega) ⟨L - (m + 1) + 1, by omega⟩ =
                    ⟨L, by omega⟩ := by
                  apply Fin.ext
                  change (sweepPermFwd L m (by omega) ⟨L - (m + 1) + 1, by omega⟩ : ℕ) = _
                  unfold sweepPermFwd; dsimp only
                  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                have hlt : L - (m + 1) < L := by omega
                have hexp : L + 1 - (L - (m + 1)) = m + 2 := by omega
                rw [wirePerm_apply, wirePerm_apply, h1, h2, dite_eq_left hlt, hexp]
              · rfl
  have hsplit : wave0Circuit Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L =
      wave0Layer Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L 0 ::
        (List.range L).map fun j =>
          wave0Layer Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L (j + 1) := by
    rw [wave0Circuit, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [hsplit, LineCircuit.matrix_cons, hsweep L le_rfl]
  have hL0 : (wave0Layer Gate.hadamard (fun d => swapCtrlRkGate (d + 1)) L 0).matrix =
      place (LineGate.singleEmb (W := L + 1) ⟨L, by omega⟩) Gate.hadamard := by
    rw [wave0Layer, dite_eq_left rfl, LineLayer.matrix_singleton]
    rfl
  rw [hL0, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  let z₀ : Fin (L + 1) → Bool := wirePerm (sweepPerm L L le_rfl).symm y
  have hz₀_eq : wirePerm (sweepPerm L L le_rfl) z₀ = y := by
    funext q; simp [z₀, wirePerm_apply]
  rw [Finset.sum_eq_single z₀]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
    · rw [permUnitary_apply, ite_eq_left hz₀_eq.symm, one_mul, diagUnitary_apply, ite_eq_left rfl,
        place_apply, Gate.hadamard_apply]
      simp only [Function.comp_apply, LineGate.singleEmb_apply]
      have hz₀_last : z₀ ⟨L, by omega⟩ = y 0 := by
        simp only [z₀, wirePerm_apply]
        change y (sweepPermInv L L le_rfl ⟨L, by omega⟩) = y 0
        unfold sweepPermInv; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left rfl]
        congr 1; apply Fin.ext; rw [Fin.val_zero]; dsimp only; omega
      have hz₀_init : ∀ r : Fin L, z₀ ⟨r.val, by omega⟩ = y ⟨r.val + 1, by omega⟩ := by
        intro r
        simp only [z₀, wirePerm_apply]
        change y (sweepPermInv L L le_rfl ⟨r.val, by omega⟩) = y ⟨r.val + 1, by omega⟩
        unfold sweepPermInv; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hiff : (∀ j : Fin (L + 1),
            (¬∃ _ : Fin 1, (⟨L, by omega⟩ : Fin (L + 1)) = j) → z₀ j = x j) ↔
          (∀ r : Fin L, y ⟨r.val + 1, by omega⟩ = x ⟨r.val, by omega⟩) := by
        constructor
        · intro h r
          rw [← hz₀_init r]
          exact h ⟨r.val, by omega⟩ fun ⟨_, hi⟩ => by
            have hv := congrArg Fin.val hi; dsimp only at hv; omega
        · intro h j hj
          have hjlt : j.val < L := by
            by_contra hge
            have hEq : (⟨L, by omega⟩ : Fin (L + 1)) = j :=
              Fin.ext (by dsimp only; have := j.isLt; omega)
            exact hj ⟨0, hEq⟩
          have hr := h ⟨j.val, hjlt⟩
          rw [← hz₀_init ⟨j.val, hjlt⟩] at hr
          exact hr
      by_cases hc : ∀ r : Fin L, y ⟨r.val + 1, by omega⟩ = x ⟨r.val, by omega⟩
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, hz₀_last]
        have hph : sweepPhase L z₀ * (if y 0 && x ⟨L, by omega⟩ then (-1 : ℂ) else 1) =
            Complex.exp (2 * Real.pi * Complex.I * ((y 0).toNat : ℂ) *
              ((bitsEquivZMod (L + 1) x).val : ℂ) / (2 ^ (L + 1) : ℕ)) := by
          rw [val_bitsEquivZMod_eq_sum, Fin.sum_univ_castSucc]
          push_cast
          rw [mul_add, add_div, Complex.exp_add]
          congr 1
          · simp only [sweepPhase, Nat.sub_self, Nat.Ico_zero_eq_range]
            rw [Finset.mul_sum, Finset.sum_div, Complex.exp_sum, ← Fin.prod_univ_eq_prod_range
              (fun r => if hr : r < L then
                qftCrPhase (L + 1 - r) (z₀ ⟨r, by omega⟩) (z₀ ⟨L, by omega⟩) else 1)]
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [dite_eq_left r.isLt, hz₀_last, hz₀_init r, hc r, qftCrPhase]
            have hcast : (⟨r.val, by omega⟩ : Fin (L + 1)) = r.castSucc := rfl
            rw [hcast]
            cases hy0 : y 0 <;> cases hxr : x r.castSucc
            · simp
            · simp
            · simp
            · simp only [Bool.and_true, ↓reduceIte, Bool.toNat_true, Nat.cast_one,
                mul_one, Fin.val_castSucc]
              congr 1
              have hexp : r.val + (L + 1 - r.val) = L + 1 := by omega
              have hpow : (2 : ℂ) ^ (L + 1) = (2 : ℂ) ^ r.val * (2 : ℂ) ^ (L + 1 - r.val) := by
                rw [← pow_add, hexp]
              have h2a : (2 : ℂ) ^ r.val ≠ 0 := by positivity
              have h2b : (2 : ℂ) ^ (L + 1 - r.val) ≠ 0 := by positivity
              push_cast
              rw [hpow]
              field_simp [h2a, h2b]
          · have hlast : (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L := rfl
            rw [hlast]
            cases hy0 : y 0 <;> cases hxL : x (Fin.last L)
            · simp
            · simp
            · simp
            · simp only [Bool.and_true, ↓reduceIte, Bool.toNat_true, Nat.cast_one,
                one_mul, mul_one]
              have harg : 2 * Real.pi * Complex.I * (2 : ℂ) ^ L / (2 : ℂ) ^ (L + 1) =
                  Real.pi * Complex.I := by
                rw [pow_succ]
                have h2L : (2 : ℂ) ^ L ≠ 0 := by positivity
                field_simp [h2L]
              rw [harg, Complex.exp_pi_mul_I]
        calc sweepPhase L z₀ *
              ((if y 0 && x ⟨L, by omega⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
            = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (sweepPhase L z₀ * (if y 0 && x ⟨L, by omega⟩ then (-1 : ℂ) else 1)) := by ring
          _ = _ := by rw [hph]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, mul_zero]
    · intro w _ hw
      rw [permUnitary_apply]
      have hne : y ≠ wirePerm (sweepPerm L L le_rfl) w := fun h => hw (by
        have := (wirePerm (sweepPerm L L le_rfl)).injective (h.symm.trans hz₀_eq.symm)
        exact this)
      rw [ite_eq_right hne, zero_mul]
    · simp
  · intro z _ hz
    have hzero : ((permUnitary (wirePerm (sweepPerm L L le_rfl))).val *
        (diagUnitary (sweepPhase L) (hsweepPhase_unit L)).val) y z = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · rw [permUnitary_apply]
        have hne : y ≠ wirePerm (sweepPerm L L le_rfl) z := fun h => hz (by
          have := (wirePerm (sweepPerm L L le_rfl)).injective (h.symm.trans hz₀_eq.symm)
          exact this)
        rw [ite_eq_right hne, zero_mul]
      · intro w _ hw; rw [diagUnitary_apply, ite_eq_right hw, mul_zero]
      · simp
    rw [hzero, zero_mul]
  · simp

/-- `exactQftLineCircuit L` implements `qftOnQubits L` exactly for every `L : ℕ`. -/
theorem exactQftLineCircuit_matrix (L : ℕ) :
    (exactQftLineCircuit L).matrix = qftOnQubits L := by
  induction L with
  | zero =>
    apply Subtype.ext
    ext y x
    rw [exactQftLineCircuit, pipelinedSweepCircuit, pipelinedSweepAux]
    simp only [LineCircuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply, qftOnQubits_apply]
    have hyx : y = x := funext fun i => i.elim0
    subst hyx
    have h0 : bitsEquivZMod 0 y * bitsEquivZMod 0 y = 0 := by
      apply ZMod.val_injective
      have hlt : (bitsEquivZMod 0 y * bitsEquivZMod 0 y).val < 2 ^ 0 := ZMod.val_lt _
      rw [ZMod.val_zero]; omega
    rw [h0, AddChar.map_zero_eq_one]
    simp
  | succ k ih =>
    rw [exactQftLineCircuit, pipelinedSweepCircuit_matrix_succ, ← exactQftLineCircuit]
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    let z₀ : Fin (k + 1) → Bool := fun j =>
      if h : j.val = 0 then y 0 else x ⟨j.val - 1, by have := j.isLt; omega⟩
    have hz₀_agree : Cslib.Quantum.AgreeOff
        (Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega)) y z₀ := by
      intro j hj
      have hj0 : j.val = 0 := by
        by_contra hne
        exact hj ⟨j.val - 1, by have := j.isLt; omega⟩ (Fin.ext (by
          rw [Cslib.Quantum.blockEmb_apply_val]; dsimp only; omega))
      have hjeq : j = 0 := Fin.ext hj0
      subst hjeq
      simp [z₀]
    have hz₀_tail : ∀ r : Fin k, z₀ ⟨r.val + 1, by omega⟩ = x ⟨r.val, by omega⟩ := fun r => by
      simp [z₀]
    rw [Finset.sum_eq_single z₀]
    · rw [LineCircuit.matrix_shift_apply, ih, ite_eq_left hz₀_agree,
        wave0Circuit_qft_matrix_apply, ite_eq_left hz₀_tail]
      have hz₀_0 : z₀ 0 = y 0 := by simp [z₀]
      rw [hz₀_0]
      have hqft_exp : ∀ (m : ℕ) (a b : Fin m → Bool),
          (qftOnQubits m : Matrix _ _ ℂ) a b =
            (((Real.sqrt (2 ^ m : ℕ))⁻¹ : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((bitsEquivZMod m a).val : ℂ) * ((bitsEquivZMod m b).val : ℂ) / (2 ^ m : ℕ)) := by
        intro m a b
        have h :=
          Cslib.Quantum.qft_apply_eq_exp (N := 2 ^ m) (bitsEquivZMod m a) (bitsEquivZMod m b)
        rw [qftOnQubits_apply, ← Cslib.Quantum.qft_apply, h, div_eq_inv_mul, Complex.ofReal_inv]
      rw [hqft_exp k, hqft_exp (k + 1)]
      have hsqrt : (((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (2 ^ (k + 1) : ℕ))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity)]
        congr 2; push_cast; rw [pow_succ]
      have hy_val : (bitsEquivZMod (k + 1) y).val =
          (y 0).toNat +
            2 * (bitsEquivZMod k
              (y ∘ Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega))).val := by
        rw [val_bitsEquivZMod_eq_sum, val_bitsEquivZMod_eq_sum, Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Function.comp_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbi : Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i = i.succ := by
          apply Fin.ext; rw [Cslib.Quantum.blockEmb_apply_val]; dsimp only [Fin.succ]
        rw [hbi, pow_succ]; ring
      have hx_val : (bitsEquivZMod (k + 1) x).val =
          (bitsEquivZMod k
            (z₀ ∘ Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega))).val +
            (x ⟨k, by omega⟩).toNat * 2 ^ k := by
        rw [val_bitsEquivZMod_eq_sum, val_bitsEquivZMod_eq_sum, Fin.sum_univ_castSucc]
        refine congrArg (· + (x ⟨k, by omega⟩).toNat * 2 ^ k) ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbi : z₀ (Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i) =
            x i.castSucc := by
          have h1 : Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i =
              ⟨i.val + 1, by omega⟩ := by
            apply Fin.ext; rw [Cslib.Quantum.blockEmb_apply_val]
          rw [h1, hz₀_tail i]; rfl
        simp only [Function.comp_apply, hbi, Fin.val_castSucc]
      set y' : ℕ :=
        (bitsEquivZMod k (y ∘ Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega))).val
      set x' : ℕ :=
        (bitsEquivZMod k (z₀ ∘ Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega))).val
      have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (y' : ℂ) * (x' : ℂ) / (2 ^ k : ℕ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((y 0).toNat : ℂ) *
              ((bitsEquivZMod (k + 1) x).val : ℂ) / (2 ^ (k + 1) : ℕ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((bitsEquivZMod (k + 1) y).val : ℂ) *
            ((bitsEquivZMod (k + 1) x).val : ℂ) / (2 ^ (k + 1) : ℕ)) := by
        rw [← Complex.exp_add, hy_val]
        let m : ℕ := y' * (x ⟨k, by omega⟩).toNat
        have hdiff : 2 * Real.pi * Complex.I * (((y 0).toNat + 2 * y' : ℕ) : ℂ) *
              ((bitsEquivZMod (k + 1) x).val : ℂ) / (2 ^ (k + 1) : ℕ) =
            (2 * Real.pi * Complex.I * (y' : ℂ) * (x' : ℂ) / (2 ^ k : ℕ) +
              2 * Real.pi * Complex.I * ((y 0).toNat : ℂ) *
                ((bitsEquivZMod (k + 1) x).val : ℂ) / (2 ^ (k + 1) : ℕ)) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          have h2k : (2 : ℂ) ^ k ≠ 0 := by positivity
          have hx' : ((bitsEquivZMod (k + 1) x).val : ℂ) =
              (x' : ℂ) + ((x ⟨k, by omega⟩).toNat : ℂ) * (2 : ℂ) ^ k := by
            exact_mod_cast hx_val
          simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [show (2 : ℂ) ^ (k + 1) = (2 : ℂ) ^ k * 2 from pow_succ 2 k]
          field_simp [h2k]
          rw [hx']
          ring
        conv_rhs =>
          rw [hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
            mul_one]
      calc (((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (y' : ℂ) * (x' : ℂ) / (2 ^ k : ℕ)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((y 0).toNat : ℂ) *
                  ((bitsEquivZMod (k + 1) x).val : ℂ) / (2 ^ (k + 1) : ℕ)))
          = ((((Real.sqrt (2 ^ k : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (y' : ℂ) * (x' : ℂ) / (2 ^ k : ℕ)) *
                Complex.exp (2 * Real.pi * Complex.I * ((y 0).toNat : ℂ) *
                  ((bitsEquivZMod (k + 1) x).val : ℂ) / (2 ^ (k + 1) : ℕ))) := by ring
        _ = _ := by rw [hsqrt, hexp_eq]
    · intro z _ hz
      rw [LineCircuit.matrix_shift_apply, wave0Circuit_qft_matrix_apply]
      by_cases h1 : Cslib.Quantum.AgreeOff
          (Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega)) y z
      · by_cases h2 : ∀ r : Fin k, z ⟨r.val + 1, by omega⟩ = x ⟨r.val, by omega⟩
        · exfalso
          apply hz
          funext j
          by_cases hj : j.val = 0
          · have hj0 : j = 0 := Fin.ext hj
            subst hj0
            have hnot : ∀ i : Fin k,
                Cslib.Quantum.blockEmb (m := k) (N := k + 1) 1 (by omega) i ≠ 0 := by
              intro i hi
              have hv := congrArg Fin.val hi
              rw [Cslib.Quantum.blockEmb_apply_val, Fin.val_zero] at hv
              omega
            have := h1 0 hnot
            simp [z₀, this.symm]
          · have hr := h2 ⟨j.val - 1, by have := j.isLt; omega⟩
            have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin (k + 1)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [hjeq] at hr
            simp only [z₀, dite_eq_right hj, hr]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · simp

/-- Linear-depth 1D nearest-neighbor circuit implementing `bitRevUnitary L * star (qftOnQubits L)`
(inverse QFT followed by bit reversal), used in FPE blocks so output bit `L - 1 - u` lands on wire
`u` directly adjacent to `A_{n - 1 - s - u}`. Depth `≤ 4 * L`. -/
noncomputable def exactQftReversedDaggerLineCircuit (L : ℕ) : LineCircuit L :=
  (exactQftLineCircuit L).adjoint ++ bitRevLineCircuit L

theorem depth_exactQftReversedDaggerLineCircuit_le (L : ℕ) :
    (exactQftReversedDaggerLineCircuit L).depth ≤ 4 * L := by
  rw [exactQftReversedDaggerLineCircuit, LineCircuit.depth_append, LineCircuit.depth_adjoint]
  have h1 := depth_exactQftLineCircuit_le L
  have h2 := depth_bitRevLineCircuit_le L
  omega

theorem exactQftReversedDaggerLineCircuit_matrix (L : ℕ) :
    (exactQftReversedDaggerLineCircuit L).matrix = bitRevUnitary L * star (qftOnQubits L) := by
  rw [exactQftReversedDaggerLineCircuit, LineCircuit.matrix_append, LineCircuit.matrix_adjoint,
    exactQftLineCircuit_matrix, bitRevLineCircuit_matrix]

end Papers.arxiv_2504_20832
