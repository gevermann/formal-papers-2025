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

public import Papers.arxiv_2501_16136.Subquadratic

import Mathlib.Tactic.FinCases

/-!
# Logarithmic-Depth Ancilla-Free CNOT Ladders (Section 4)

This module constructs the logarithmic-depth, ancilla-free pure-CNOT ladder circuits used in
Section 4 of Vivien Vandaele, *"Quantum binary field multiplication with subquadratic Toffoli gate
count and low space-time cost"* (`arXiv:2501.16136`).

Equation `main.tex:482` writes the adjacent-XOR operator
`L_1^{(n)} |x⟩ = |x_0⟩ ⊗_{i=1}^n |x_i ⊕ x_{i-1}⟩`, whereas the Section 4.1–4.2 reduction circuits
also rely on its exact inverse, the prefix-sum CNOT ladder
`|x⟩ ↦ ⊗_{i=0}^n |⨁_{t=0}^i x_t⟩`. We construct `prefixSumLadder m` directly by ancilla-free
even/odd recursion of depth `≤ 2 * Nat.clog 2 m`, define `adjacentXorLadder m` as its exact
reverse `(prefixSumLadder m).reverse` (hence identical depth `≤ 2 * Nat.clog 2 m`), prove both
exact basis semantics and mutual-inverse identities, and record a concrete 3-qubit witness
distinguishing the two operators (`ladder_discrepancy_witness`).

## Main definitions

* `prefixSumVec`, `adjacentXorVec`: prefix-sum and adjacent-XOR boolean register maps.
* `prefixSumLadder`: ancilla-free pure-CNOT circuit of depth `≤ 2 * Nat.clog 2 m` computing
  `prefixSumVec`.
* `adjacentXorLadder`: exact reverse `(prefixSumLadder m).reverse`, computing `adjacentXorVec`
  (Equation `main.tex:482`) in pure-CNOT depth `≤ 2 * Nat.clog 2 m`.

## Main results

* `depth_prefixSumLadder_le`, `depth_adjacentXorLadder_le`: depth `≤ 2 * Nat.clog 2 m`.
* `eval_prefixSumLadder_ket`, `eval_adjacentXorLadder_ket`: exact computational-basis semantics.
* `ladder_discrepancy_witness`: concrete 3-qubit witness distinguishing `adjacentXorVec` and
  `prefixSumVec`.
* `eval_parallelList_disjoint_ket`: exact pointwise semantics for a list of wire-disjoint
  permutation circuits executed in parallel via `LayeredCircuit.parallelList`.

## References

* V. Vandaele, *Quantum binary field multiplication with subquadratic Toffoli gate count and low
  space-time cost*, `arXiv:2501.16136`, Section 4.
-/

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString

public section

/-! ### Prefix-Sum and Adjacent-XOR Register Maps -/

/-- Prefix-sum (cumulative parity) map `i ↦ ⨁_{t ≤ i} x_t` on an `m`-bit register. -/
def prefixSumVec {m : ℕ} (x : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ bitEquiv (∑ t : Fin m, if t ≤ i then bitEquiv.symm (x t) else 0)

theorem prefixSumVec_apply {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    prefixSumVec x i = bitEquiv (∑ t : Fin m, if t ≤ i then bitEquiv.symm (x t) else 0) := by
  rfl

/-- Adjacent-XOR map `|x_0, x_1 ⊕ x_0, ..., x_{m-1} ⊕ x_{m-2}⟩` (Equation `main.tex:482`). -/
def adjacentXorVec {m : ℕ} (x : Fin m → Bool) : Fin m → Bool :=
  fun i ↦ if h : (i : ℕ) = 0 then x i else (x i ^^ x ⟨(i : ℕ) - 1, by omega⟩)

private theorem prefixSum_zmod2_zero {m : ℕ} (hm : 0 < m) (a : Fin m → ZMod 2) :
    (∑ t : Fin m, if t ≤ ⟨0, hm⟩ then a t else 0) = a ⟨0, hm⟩ := by
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro t _ ht
    have hgt : ¬ t ≤ ⟨0, hm⟩ := by
      intro hle
      exact ht (Fin.ext (Nat.eq_zero_of_le_zero hle))
    simp [hgt]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem prefixSum_zmod2_succ {m : ℕ} (a : Fin m → ZMod 2) {k : ℕ} (hk : k + 1 < m) :
    (∑ t : Fin m, if t ≤ ⟨k + 1, hk⟩ then a t else 0) =
      (∑ t : Fin m, if t ≤ ⟨k, by omega⟩ then a t else 0) + a ⟨k + 1, hk⟩ := by
  have hsplit : ∀ t : Fin m,
      (if t ≤ ⟨k + 1, hk⟩ then a t else 0) =
        (if t ≤ ⟨k, by omega⟩ then a t else 0) + (if t = ⟨k + 1, hk⟩ then a t else 0) := by
    intro t
    by_cases h1 : t = ⟨k + 1, hk⟩
    · subst h1
      have hnot : ¬ (⟨k + 1, hk⟩ : Fin m) ≤ ⟨k, by omega⟩ := by
        change ¬ (k + 1 ≤ k); omega
      simp [hnot]
    · have hiff : t ≤ ⟨k + 1, hk⟩ ↔ t ≤ ⟨k, by omega⟩ := by
        change (t : ℕ) ≤ k + 1 ↔ (t : ℕ) ≤ k
        have hne : (t : ℕ) ≠ k + 1 := fun h ↦ h1 (Fin.ext h)
        omega
      simp [h1, hiff]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem prefixSumVec_apply_zero {m : ℕ} (hm : 0 < m) (x : Fin m → Bool) :
    prefixSumVec x ⟨0, hm⟩ = x ⟨0, hm⟩ := by
  unfold prefixSumVec
  rw [prefixSum_zmod2_zero hm]
  exact bitEquiv.apply_symm_apply _

theorem prefixSumVec_apply_succ {m : ℕ} (x : Fin m → Bool) {k : ℕ} (hk : k + 1 < m) :
    prefixSumVec x ⟨k + 1, hk⟩ = (prefixSumVec x ⟨k, by omega⟩ ^^ x ⟨k + 1, hk⟩) := by
  apply bitEquiv.symm.injective
  rw [bitEquiv_symm_xor]
  unfold prefixSumVec
  rw [bitEquiv.symm_apply_apply, bitEquiv.symm_apply_apply]
  exact prefixSum_zmod2_succ (fun t ↦ bitEquiv.symm (x t)) hk

/-- `adjacentXorVec` is a left inverse of `prefixSumVec`. -/
theorem adjacentXorVec_prefixSumVec {m : ℕ} (x : Fin m → Bool) :
    adjacentXorVec (prefixSumVec x) = x := by
  funext i
  unfold adjacentXorVec
  by_cases h0 : (i : ℕ) = 0
  · rw [dite_eq_left h0]
    have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi, prefixSumVec_apply_zero]
  · rw [dite_eq_right h0]
    have hi : i = ⟨(i : ℕ) - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi, prefixSumVec_apply_succ]
    simp only [Nat.add_sub_cancel]
    cases prefixSumVec x ⟨(i : ℕ) - 1, by omega⟩ <;> cases x ⟨(i : ℕ) - 1 + 1, by omega⟩ <;> rfl

/-- `adjacentXorVec` is a right inverse of `prefixSumVec`. -/
theorem prefixSumVec_adjacentXorVec {m : ℕ} (x : Fin m → Bool) :
    prefixSumVec (adjacentXorVec x) = x := by
  suffices h : ∀ k (hk : k < m), prefixSumVec (adjacentXorVec x) ⟨k, hk⟩ = x ⟨k, hk⟩ by
    funext i; exact h i.1 i.2
  intro k
  induction k with
  | zero =>
    intro hk
    rw [prefixSumVec_apply_zero hk]
    simp [adjacentXorVec]
  | succ k ih =>
    intro hk
    rw [prefixSumVec_apply_succ _ hk, ih (by omega)]
    have hadj : adjacentXorVec x ⟨k + 1, hk⟩ = (x ⟨k + 1, hk⟩ ^^ x ⟨k, by omega⟩) := by
      simp [adjacentXorVec]
    rw [hadj]
    cases x ⟨k, by omega⟩ <;> cases x ⟨k + 1, hk⟩ <;> rfl

/-- Exact halving bound for `Nat.clog 2`: `⌈log₂(m / 2)⌉ + 1 ≤ ⌈log₂ m⌉` for all `m ≥ 2`. -/
theorem clog_two_div_two_add_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m := by
  set c := Nat.clog 2 m
  have hc1 : 1 ≤ c := by
    by_contra h
    have hc0 : c = 0 := by omega
    have hle : m ≤ 2 ^ c := Nat.le_pow_clog (by decide) m
    rw [hc0] at hle
    omega
  have hle : m ≤ 2 ^ c := Nat.le_pow_clog (by decide) m
  have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
    have : c = (c - 1) + 1 := by omega
    conv_lhs => rw [this, two_pow_succ]
  have hdiv : m / 2 ≤ 2 ^ (c - 1) := by omega
  have hclog : Nat.clog 2 (m / 2) ≤ c - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hdiv
  omega

/-! ### Ancilla-Free Logarithmic-Depth Prefix-Sum and Adjacent-XOR Ladders -/

private def evenEmb (m : ℕ) : Fin (m / 2) ↪ Fin m :=
  ⟨fun j ↦ ⟨2 * j, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congr_arg Fin.val h; dsimp at this; omega)⟩

private def oddEmb (m : ℕ) : Fin (m / 2) ↪ Fin m :=
  ⟨fun j ↦ ⟨2 * j + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congr_arg Fin.val h; dsimp at this; omega)⟩

private def oddPrevEmb (m : ℕ) : Fin ((m - 1) / 2) ↪ Fin m :=
  ⟨fun j ↦ ⟨2 * j + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congr_arg Fin.val h; dsimp at this; omega)⟩

private def evenNextEmb (m : ℕ) : Fin ((m - 1) / 2) ↪ Fin m :=
  ⟨fun j ↦ ⟨2 * j + 2, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congr_arg Fin.val h; dsimp at this; omega)⟩

private theorem val_evenEmb (m : ℕ) (j : Fin (m / 2)) : ((evenEmb m j : Fin m) : ℕ) = 2 * j := rfl
private theorem val_oddEmb (m : ℕ) (j : Fin (m / 2)) :
    ((oddEmb m j : Fin m) : ℕ) = 2 * j + 1 := rfl
private theorem val_oddPrevEmb (m : ℕ) (j : Fin ((m - 1) / 2)) :
    ((oddPrevEmb m j : Fin m) : ℕ) = 2 * j + 1 := rfl
private theorem val_evenNextEmb (m : ℕ) (j : Fin ((m - 1) / 2)) :
    ((evenNextEmb m j : Fin m) : ℕ) = 2 * j + 2 := rfl

/-- Ancilla-free pure-CNOT prefix-sum ladder on `m` qubits of depth `≤ 2 * Nat.clog 2 m`,
constructed recursively by even/odd pairing without external axioms. -/
def prefixSumLadder : (m : ℕ) → LayeredCircuit m
  | 0 => LayeredCircuit.empty 0
  | 1 => LayeredCircuit.empty 1
  | m + 2 =>
      let l1 := regCnotLayer (evenEmb (m + 2)) (oddEmb (m + 2)) (fun _ _ h ↦ by
        have hv := congr_arg Fin.val h; rw [val_evenEmb, val_oddEmb] at hv; omega)
      let sub := (prefixSumLadder ((m + 2) / 2)).mapWires (oddEmb (m + 2))
      let l2 := regCnotLayer (oddPrevEmb (m + 2)) (evenNextEmb (m + 2)) (fun _ _ h ↦ by
        have hv := congr_arg Fin.val h; rw [val_oddPrevEmb, val_evenNextEmb] at hv; omega)
      (LayeredCircuit.ofLayer l1).append (sub.append (LayeredCircuit.ofLayer l2))
termination_by m => m
decreasing_by omega

theorem isCnotOnly_prefixSumLadder (m : ℕ) : (prefixSumLadder m).IsCnotOnly := by
  match m with
  | 0 => rw [prefixSumLadder]; exact LayeredCircuit.isCnotOnly_empty 0
  | 1 => rw [prefixSumLadder]; exact LayeredCircuit.isCnotOnly_empty 1
  | m + 2 =>
    rw [prefixSumLadder]
    exact LayeredCircuit.isCnotOnly_append
      (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))
      (LayeredCircuit.isCnotOnly_append
        (LayeredCircuit.isCnotOnly_mapWires _ (isCnotOnly_prefixSumLadder ((m + 2) / 2)))
        (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _)))
termination_by m
decreasing_by omega

theorem depth_prefixSumLadder_le (m : ℕ) :
    (prefixSumLadder m).depth ≤ 2 * Nat.clog 2 m := by
  match m with
  | 0 => simp [prefixSumLadder]
  | 1 => simp [prefixSumLadder]
  | m + 2 =>
    rw [prefixSumLadder]
    simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_ofLayer,
      LayeredCircuit.depth_mapWires]
    have ih := depth_prefixSumLadder_le ((m + 2) / 2)
    have hclog := clog_two_div_two_add_one (m := m + 2) (by omega)
    omega
termination_by m
decreasing_by omega

private theorem sum_pairs_eq_prefixSum {N : ℕ} (a : Fin N → ZMod 2) :
    ∀ (j : ℕ) (hj : j < N / 2),
      (∑ s : Fin (N / 2),
        if s ≤ ⟨j, hj⟩ then a ⟨2 * s, by omega⟩ + a ⟨2 * s + 1, by omega⟩ else 0) =
      ∑ t : Fin N, if t ≤ ⟨2 * j + 1, by omega⟩ then a t else 0 := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [prefixSum_zmod2_zero hj (fun s : Fin (N / 2) ↦
          a ⟨2 * s, by omega⟩ + a ⟨2 * s + 1, by omega⟩),
        prefixSum_zmod2_succ a (by omega), prefixSum_zmod2_zero (by omega)]
    rfl
  | succ j ih =>
    intro hj
    rw [prefixSum_zmod2_succ (fun s : Fin (N / 2) ↦
          a ⟨2 * s, by omega⟩ + a ⟨2 * s + 1, by omega⟩) hj,
        ih (by omega)]
    have hr1 : (⟨2 * (j + 1) + 1, by omega⟩ : Fin N) = ⟨(2 * j + 2) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hr2 : (⟨2 * j + 2, by omega⟩ : Fin N) = ⟨(2 * j + 1) + 1, by omega⟩ :=
      Fin.ext rfl
    have ha1 : (⟨2 * (⟨j + 1, hj⟩ : Fin (N / 2)).val, by omega⟩ : Fin N) =
        ⟨2 * j + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have ha2 : (⟨2 * (⟨j + 1, hj⟩ : Fin (N / 2)).val + 1, by omega⟩ : Fin N) =
        ⟨(2 * j + 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_rhs => rw [hr1, prefixSum_zmod2_succ a (by omega), hr2, prefixSum_zmod2_succ a (by omega)]
    rw [ha1, ha2]
    ring

/-- Exact computational-basis semantics of `prefixSumLadder m`: maps `|x⟩` to `|prefixSumVec x⟩`. -/
theorem eval_prefixSumLadder_ket (m : ℕ) (x : Fin m → Bool) :
    (prefixSumLadder m).eval (ket x) = ket (prefixSumVec x) := by
  match m with
  | 0 =>
    simp only [prefixSumLadder, LayeredCircuit.eval_empty]
    congr 1; funext w; exact Fin.elim0 w
  | 1 =>
    simp only [prefixSumLadder, LayeredCircuit.eval_empty]
    congr 1; funext w
    have hw : w = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hw, prefixSumVec_apply_zero]
  | m + 2 =>
    rw [prefixSumLadder]
    simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_ofLayer, eval_regCnotLayer_ket]
    let y : Fin (m + 2) → Bool :=
      glue (oddEmb (m + 2)) (fun j ↦ x (oddEmb (m + 2) j) ^^ x (evenEmb (m + 2) j)) x
    have hy_odd : ∀ j : Fin ((m + 2) / 2),
        y (oddEmb (m + 2) j) = (x (oddEmb (m + 2) j) ^^ x (evenEmb (m + 2) j)) :=
      fun j ↦ glue_apply_emb _ _ _ j
    have hy_even : ∀ w : Fin (m + 2), (w : ℕ) % 2 = 0 → y w = x w := fun w hw ↦
      glue_of_not _ _ _ fun j hj ↦ by
        have hv := congr_arg Fin.val hj; rw [val_oddEmb] at hv; omega
    have hih : ∀ z : Fin ((m + 2) / 2) → Bool,
        (prefixSumLadder ((m + 2) / 2)).eval (ket z) = ket (prefixSumVec z) :=
      eval_prefixSumLadder_ket ((m + 2) / 2)
    rw [LayeredCircuit.eval_mapWires_perm_ket (oddEmb (m + 2))
      (prefixSumLadder ((m + 2) / 2)) hih y]
    let z : Fin (m + 2) → Bool := glue (oddEmb (m + 2)) (prefixSumVec (y ∘ oddEmb (m + 2))) y
    have hz_odd : ∀ j : Fin ((m + 2) / 2),
        z (oddEmb (m + 2) j) = prefixSumVec x (oddEmb (m + 2) j) := by
      intro j
      change glue (oddEmb (m + 2)) (prefixSumVec (y ∘ oddEmb (m + 2))) y (oddEmb (m + 2) j) = _
      rw [glue_apply_emb]
      unfold prefixSumVec
      congr 1
      have hcomp : ∀ s : Fin ((m + 2) / 2),
          bitEquiv.symm ((y ∘ oddEmb (m + 2)) s) =
            bitEquiv.symm (x ⟨2 * s, by omega⟩) + bitEquiv.symm (x ⟨2 * s + 1, by omega⟩) := by
        intro s
        simp only [Function.comp_apply, hy_odd, bitEquiv_symm_xor]
        rw [add_comm]
        rfl
      simp_rw [hcomp]
      exact sum_pairs_eq_prefixSum (fun t ↦ bitEquiv.symm (x t)) j.1 j.2
    have hz_even : ∀ w : Fin (m + 2), (w : ℕ) % 2 = 0 → z w = x w := fun w hw ↦ by
      have hnot : ∀ j : Fin ((m + 2) / 2), oddEmb (m + 2) j ≠ w := fun j hj ↦ by
        have hv := congr_arg Fin.val hj; rw [val_oddEmb] at hv; omega
      exact (glue_of_not _ _ _ hnot).trans (hy_even w hw)
    rw [eval_regCnotLayer_ket]
    congr 1
    funext w
    by_cases hpar : (w : ℕ) % 2 = 1
    · have hnot : ∀ j : Fin (((m + 2) - 1) / 2), evenNextEmb (m + 2) j ≠ w := fun j hj ↦ by
        have hv := congr_arg Fin.val hj; rw [val_evenNextEmb] at hv; omega
      rw [glue_of_not _ _ _ hnot]
      have hw : w = oddEmb (m + 2) ⟨(w : ℕ) / 2, by omega⟩ :=
        Fin.ext (by rw [val_oddEmb]; dsimp; omega)
      change z w = _
      rw [hw, hz_odd]
    · by_cases h0 : (w : ℕ) = 0
      · have hnot : ∀ j : Fin (((m + 2) - 1) / 2), evenNextEmb (m + 2) j ≠ w := fun j hj ↦ by
          have hv := congr_arg Fin.val hj; rw [val_evenNextEmb] at hv; omega
        rw [glue_of_not _ _ _ hnot]
        change z w = _
        rw [hz_even w (by omega)]
        have hw : w = ⟨0, by omega⟩ := Fin.ext h0
        rw [hw, prefixSumVec_apply_zero]
      · let j : Fin (((m + 2) - 1) / 2) := ⟨((w : ℕ) - 2) / 2, by omega⟩
        have hw : w = evenNextEmb (m + 2) j :=
          Fin.ext (by rw [val_evenNextEmb]; dsimp [j]; omega)
        rw [hw, glue_apply_emb]
        change (z (evenNextEmb (m + 2) j) ^^ z (oddPrevEmb (m + 2) j)) = _
        have hev : z (evenNextEmb (m + 2) j) = x (evenNextEmb (m + 2) j) :=
          hz_even _ (by rw [val_evenNextEmb]; omega)
        have hodd_eq : oddPrevEmb (m + 2) j = oddEmb (m + 2) ⟨j.1, by omega⟩ :=
          Fin.ext (by rw [val_oddPrevEmb, val_oddEmb])
        rw [hev, hodd_eq, hz_odd]
        have hsucc : evenNextEmb (m + 2) j = ⟨(2 * j.1 + 1) + 1, by omega⟩ :=
          Fin.ext (by rw [val_evenNextEmb])
        rw [hsucc, prefixSumVec_apply_succ, Bool.xor_comm]
        rfl
termination_by m
decreasing_by omega

/-- Ancilla-free pure-CNOT adjacent-XOR ladder `L_1^{(m-1)}` (Equation `main.tex:482`), realized
as the exact reverse of `prefixSumLadder m` in depth `≤ 2 * Nat.clog 2 m`. -/
def adjacentXorLadder (m : ℕ) : LayeredCircuit m :=
  (prefixSumLadder m).reverse

theorem isCnotOnly_adjacentXorLadder (m : ℕ) : (adjacentXorLadder m).IsCnotOnly :=
  LayeredCircuit.isCnotOnly_reverse (isCnotOnly_prefixSumLadder m)

theorem depth_adjacentXorLadder_le (m : ℕ) :
    (adjacentXorLadder m).depth ≤ 2 * Nat.clog 2 m := by
  simpa [adjacentXorLadder] using depth_prefixSumLadder_le m

/-- Exact computational-basis semantics of `adjacentXorLadder m`: maps `|x⟩` to
`|x_0, x_1 ⊕ x_0, ..., x_{m-1} ⊕ x_{m-2}⟩` (Equation `main.tex:482`). -/
theorem eval_adjacentXorLadder_ket {m : ℕ} (x : Fin m → Bool) :
    (adjacentXorLadder m).eval (ket x) = ket (adjacentXorVec x) := by
  unfold adjacentXorLadder
  have h := eval_prefixSumLadder_ket m (adjacentXorVec x)
  rw [prefixSumVec_adjacentXorVec] at h
  rw [← h, LayeredCircuit.eval_reverse_eval]

/-- Concrete 3-qubit witness distinguishing the printed adjacent-XOR operator `L_1^{(2)}`
(`main.tex:482`, mapping `|100⟩ ↦ |110⟩`) from its inverse prefix-sum ladder
(`|100⟩ ↦ |111⟩`) used in Sections 4.1–4.2. -/
theorem ladder_discrepancy_witness :
    (adjacentXorLadder 3).eval (ket ![true, false, false]) = ket ![true, true, false] ∧
    (prefixSumLadder 3).eval (ket ![true, false, false]) = ket ![true, true, true] ∧
    adjacentXorVec ![true, false, false] ≠ prefixSumVec ![true, false, false] := by
  have hadj : adjacentXorVec ![true, false, false] = ![true, true, false] := by
    funext i; fin_cases i <;> decide
  have hpre : prefixSumVec ![true, false, false] = ![true, true, true] := by
    funext i
    fin_cases i <;>
      simp [prefixSumVec, Fin.sum_univ_three, bitEquiv_one,
        bitEquiv_symm_false, bitEquiv_symm_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_adjacentXorLadder_ket, hadj]
  · rw [eval_prefixSumLadder_ket, hpre]
  · rw [hadj, hpre]
    intro h
    have h2 := congr_fun h ⟨2, by decide⟩
    simp at h2

/-! ### Parallel Disjoint Mapped-Circuit Evaluation -/

/-- Fold of `glue` updates across a list of mapped permutation circuits with disjoint ranges. -/
noncomputable def applyDisjointList {W : ℕ} :
    List (Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)) →
    (Fin W → Bool) → Fin W → Bool
  | [], x => x
  | ⟨_, e, f⟩ :: rest, x => applyDisjointList rest (glue e (f (x ∘ e)) x)

/-- Exact evaluation of `LayeredCircuit.parallelList` on a list of pairwise wire-disjoint
mapped permutation circuits. -/
theorem eval_parallelList_mapWires_ket {W : ℕ}
    (items : List (Σ m : ℕ, (Fin m ↪ Fin W) × LayeredCircuit m × ((Fin m → Bool) → Fin m → Bool)))
    (hsem : ∀ it ∈ items, ∀ z, it.2.2.1.eval (ket z) = ket (it.2.2.2 z))
    (hpw : (items.map fun it ↦ it.2.2.1.mapWires it.2.1).Pairwise
      (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires))
    (x : Fin W → Bool) :
    (LayeredCircuit.parallelList (items.map fun it ↦ it.2.2.1.mapWires it.2.1) hpw).eval (ket x) =
      ket (applyDisjointList (items.map fun it ↦ ⟨it.1, it.2.1, it.2.2.2⟩) x) := by
  rw [LayeredCircuit.eval_parallelList]
  induction items generalizing x with
  | nil => rfl
  | cons it rest ih =>
    simp only [List.map_cons, List.foldl_cons, applyDisjointList]
    have hhead := hsem it List.mem_cons_self
    rw [LayeredCircuit.eval_mapWires_perm_ket it.2.1 it.2.2.1 hhead x]
    exact ih (fun a ha ↦ hsem a (List.mem_cons_of_mem _ ha)) (List.pairwise_cons.mp hpw).2 _

/-- Pointwise evaluation of `applyDisjointList` when the embeddings have pairwise disjoint ranges:
a wire in the range of `e_k` receives `f_k (x ∘ e_k)` evaluated on the *original* input `x`, while
any wire outside every range stays equal to `x w`. -/
theorem applyDisjointList_apply_mem {W : ℕ}
    (items : List (Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)))
    (hdisj : items.Pairwise (fun a b ↦ ∀ i j, a.2.1 i ≠ b.2.1 j))
    (x : Fin W → Bool) {it : Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)}
    (hit : it ∈ items) (i : Fin it.1) :
    applyDisjointList items x (it.2.1 i) = it.2.2 (x ∘ it.2.1) i := by
  induction items generalizing x with
  | nil => cases hit
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hhd, htl⟩
    simp only [applyDisjointList]
    rcases List.mem_cons.mp hit with rfl | hmem
    · have hnot : ∀ b ∈ tl, ∀ j, b.2.1 j ≠ it.2.1 i :=
        fun b hb j h ↦ hhd b hb i j h.symm
      clear ih htl hhd
      have hpres : ∀ (ls : List (Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)))
          (y : Fin W → Bool), (∀ b ∈ ls, ∀ j, b.2.1 j ≠ it.2.1 i) →
          applyDisjointList ls y (it.2.1 i) = y (it.2.1 i) := by
        intro ls
        induction ls with
        | nil => intro y _; rfl
        | cons b bs ihb =>
          intro y hnb
          simp only [applyDisjointList]
          rw [ihb _ (fun c hc ↦ hnb c (List.mem_cons_of_mem _ hc)),
            glue_of_not _ _ _ (hnb b List.mem_cons_self)]
      rw [hpres tl _ hnot, glue_apply_emb]
    · rw [ih htl _ hmem]
      have hcomp : glue hd.2.1 (hd.2.2 (x ∘ hd.2.1)) x ∘ it.2.1 = x ∘ it.2.1 := by
        funext j
        exact glue_of_not _ _ _ fun r h ↦ hhd it hmem r j h
      rw [hcomp]

theorem applyDisjointList_apply_not_mem {W : ℕ}
    (items : List (Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)))
    (x : Fin W → Bool) {w : Fin W}
    (hnot : ∀ it ∈ items, ∀ i, it.2.1 i ≠ w) :
    applyDisjointList items x w = x w := by
  induction items generalizing x with
  | nil => rfl
  | cons hd tl ih =>
    simp only [applyDisjointList]
    rw [ih _ (fun a ha ↦ hnot a (List.mem_cons_of_mem _ ha)),
      glue_of_not _ _ _ (hnot hd List.mem_cons_self)]

end

end Papers.arxiv_2501_16136
