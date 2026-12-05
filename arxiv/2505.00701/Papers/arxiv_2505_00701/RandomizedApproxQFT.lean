module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.OptimisticQFT
public import Papers.arxiv_2505_00701.ClassicalQuantumAdder
public import Papers.arxiv_2505_00701.WeylHeisenberg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Approximate QFT Circuit (Theorem 4)

This module formalizes **Theorem 4** (`cor:rand-qft`, Section 4 & Appendix D of
`arXiv:2505.00701`), combining the optimistic QFT (`OptimisticQFT`), the blocked log-depth
classical-quantum adder (`ClassicalQuantumAdder`), and the Weyl-Heisenberg 1-design
(`WeylHeisenberg`):

* **Theorem 4 (`cor:rand-qft`, The Randomized Approximate QFT)**: for all `n : ℕ` and `ε > 0`,
  randomizing over `(r₁, r₂) ∈ ZMod(2^n)²` yields a 2-qubit-gate circuit family on
  `n + O(n / log(n / ε))` qubits with depth `O(log(n / ε))`, gate count `O(n log(n / ε))`, and
  expected squared error at most `ε` on every unit state `ψ : Qubits n`.

## Main definitions

* `Papers.arxiv_2505_00701.padZeroState`: embeds `ψ : Qubits n` as `|ψ⟩ ⊗ |0^A⟩`.
* `Papers.arxiv_2505_00701.randomizedApproxQftCircuit`: 5-stage randomized approximate QFT
  circuit for Theorem 4.

## Main results

* `Papers.arxiv_2505_00701.randomizedApproxQft_expected_error_le` and
  `Papers.arxiv_2505_00701.exists_randomized_approx_qft`: **Theorem 4** (`cor:rand-qft`).
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Ancilla Padding and Subregister Operator-Norm Helpers -/

section PaddingHelpers

/-- Pads an `n`-qubit state `ψ` with `A` clean `|0⟩` ancillas (`|ψ⟩ ⊗ |0^A⟩ : Qubits (n + A)`). -/
noncomputable def padZeroState (n A : ℕ) (ψ : Qubits n) : Qubits (n + A) :=
  WithLp.toLp 2 fun x : Fin (n + A) → Bool =>
    if ∀ j : Fin A, x (Fin.natAdd n j) = false then
      ψ.ofLp (fun i : Fin n => x (Fin.castAdd A i))
    else 0

/-- Coordinate formula for `padZeroState`. -/
theorem padZeroState_apply (n A : ℕ) (ψ : Qubits n) (x : Fin (n + A) → Bool) :
    (padZeroState n A ψ).ofLp x =
      if ∀ j : Fin A, x (Fin.natAdd n j) = false then
        ψ.ofLp (fun i : Fin n => x (Fin.castAdd A i))
      else 0 := by rfl

/-- `padZeroState` on a computational basis state `ket x`. -/
theorem padZeroState_ket (n A : ℕ) (x : Fin n → Bool) :
    padZeroState n A (ket x) =
      ket (fun i : Fin (n + A) => if h : i.val < n then x ⟨i.val, h⟩ else false) := by
  ext y
  rw [padZeroState_apply, ket_apply]
  by_cases hanc : ∀ j : Fin A, y (Fin.natAdd n j) = false
  · rw [ite_eq_left hanc, ket_apply]
    have hiff : (fun i : Fin n => y (Fin.castAdd A i)) = x ↔
        y = fun i : Fin (n + A) => if h : i.val < n then x ⟨i.val, h⟩ else false := by
      constructor
      · intro h; funext i
        by_cases hi : i.val < n
        · rw [dite_eq_left hi]
          have := congrFun h ⟨i.val, hi⟩
          simpa [Fin.castAdd] using this
        · rw [dite_eq_right hi]
          have := hanc ⟨i.val - n, by have := i.isLt; omega⟩
          have hidx : Fin.natAdd n ⟨i.val - n, by have := i.isLt; omega⟩ = i :=
            Fin.ext (by simp; omega)
          rwa [hidx] at this
      · intro h; funext i
        have := congrFun h (Fin.castAdd A i)
        simpa [i.isLt] using this
    by_cases h1 : (fun i : Fin n => y (Fin.castAdd A i)) = x
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun hy => h1 (hiff.mpr hy))]
  · rw [ite_eq_right hanc]
    have hne : y ≠ fun i : Fin (n + A) => if h : i.val < n then x ⟨i.val, h⟩ else false := by
      intro h; apply hanc; intro j
      have := congrFun h (Fin.natAdd n j)
      simpa using this
    simp [hne]

/-- Linearity of `padZeroState` with respect to subtraction. -/
theorem padZeroState_sub (n A : ℕ) (ψ φ : Qubits n) :
    padZeroState n A (ψ - φ) = padZeroState n A ψ - padZeroState n A φ := by
  ext x
  simp only [padZeroState_apply, WithLp.ofLp_sub, Pi.sub_apply]
  split_ifs <;> simp

/-- Linearity of `padZeroState` with respect to scalar multiplication. -/
theorem padZeroState_smul (n A : ℕ) (c : ℂ) (ψ : Qubits n) :
    padZeroState n A (c • ψ) = c • padZeroState n A ψ := by
  ext x
  simp only [padZeroState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Linearity of `padZeroState` with respect to finite sums. -/
theorem padZeroState_sum {ι : Type*} (s : Finset ι) (n A : ℕ) (f : ι → Qubits n) :
    padZeroState n A (∑ i ∈ s, f i) = ∑ i ∈ s, padZeroState n A (f i) := by
  ext x
  simp only [padZeroState_apply, WithLp.ofLp_sum, Finset.sum_apply]
  split_ifs <;> simp

/-- `padZeroState` is an isometry: `‖padZeroState n A ψ‖ = ‖ψ‖`. -/
theorem norm_padZeroState (n A : ℕ) (ψ : Qubits n) :
    ‖padZeroState n A ψ‖ = ‖ψ‖ := by
  have hsq : ‖padZeroState n A ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hfilt : (∑ x : Fin (n + A) → Bool, ‖(padZeroState n A ψ).ofLp x‖ ^ 2) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (n + A) → Bool =>
            ∀ j : Fin A, x (Fin.natAdd n j) = false),
          ‖ψ.ofLp (fun i : Fin n => x (Fin.castAdd A i))‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [padZeroState_apply]
      split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun x _ => fun i : Fin n => x (Fin.castAdd A i)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext k
      by_cases hk : k.val < n
      · have hk' : k = Fin.castAdd A ⟨k.val, hk⟩ := Fin.ext rfl
        rw [hk']; exact congrFun h ⟨k.val, hk⟩
      · have hk' : k = Fin.natAdd n ⟨k.val - n, by have := k.isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hk', hx₁, hx₂]
    · intro u _
      refine ⟨fun k => if h : k.val < n then u ⟨k.val, h⟩ else false, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; simp
      · funext i; simp [i.isLt]
    · intro _ _; rfl
  nlinarith [norm_nonneg (padZeroState n A ψ), norm_nonneg ψ]

/-- Any `n`-qubit gate placed on the first `n` wires via `leftBlockEmb n A` preserves the
`padZeroState` subspace and acts on the data register as `U`. -/
theorem unitaryEquiv_place_leftBlockEmb_padZeroState (n A : ℕ) (U : Gate n) (ψ : Qubits n) :
    unitaryEquiv (place (leftBlockEmb n A) U) (padZeroState n A ψ) =
      padZeroState n A (unitaryEquiv U ψ) := by
  have hcomp : ∀ (x : Fin (n + A) → Bool),
      x ∘ leftBlockEmb n A = fun i : Fin n => x (Fin.castAdd A i) := fun _ => by
    funext i; simp [leftBlockEmb_apply]
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, padZeroState_apply]
  by_cases hanc : ∀ j : Fin A, y (Fin.natAdd n j) = false
  · rw [ite_eq_left hanc, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hfilt : (∑ z : Fin (n + A) → Bool,
          (place (leftBlockEmb n A) U : Matrix _ _ ℂ) y z * (padZeroState n A ψ).ofLp z) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin (n + A) → Bool =>
            ∀ j : Fin A, z (Fin.natAdd n j) = false),
          (U : Matrix _ _ ℂ) (fun i : Fin n => y (Fin.castAdd A i))
            (fun i : Fin n => z (Fin.castAdd A i)) *
            ψ.ofLp (fun i : Fin n => z (Fin.castAdd A i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [padZeroState_apply]
      by_cases hz : ∀ j : Fin A, z (Fin.natAdd n j) = false
      · rw [ite_eq_left hz, ite_eq_left hz, place_apply]
        have hrest : ∀ k : Fin (n + A), (¬∃ i : Fin n, leftBlockEmb n A i = k) → y k = z k := by
          intro k hk
          have hkge : ¬k.val < n := fun hlt =>
            hk ⟨⟨k.val, hlt⟩, by rw [leftBlockEmb_apply]; exact Fin.ext rfl⟩
          have hk' : k = Fin.natAdd n ⟨k.val - n, by have := k.isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hk', hanc, hz]
        rw [ite_eq_left hrest, hcomp y, hcomp z]
      · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun z _ => fun i : Fin n => z (Fin.castAdd A i)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      funext k
      by_cases hk : k.val < n
      · have hk' : k = Fin.castAdd A ⟨k.val, hk⟩ := Fin.ext rfl
        rw [hk']; exact congrFun h ⟨k.val, hk⟩
      · have hk' : k = Fin.natAdd n ⟨k.val - n, by have := k.isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hk', hz₁, hz₂]
    · intro u _
      refine ⟨fun k => if h : k.val < n then u ⟨k.val, h⟩ else false, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; simp
      · funext i; simp [i.isLt]
    · intro _ _; rfl
  · rw [ite_eq_right hanc]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [padZeroState_apply]
    by_cases hz : ∀ j : Fin A, z (Fin.natAdd n j) = false
    · rw [ite_eq_left hz, place_apply]
      have hnot : ¬∀ k : Fin (n + A), (¬∃ i : Fin n, leftBlockEmb n A i = k) → y k = z k := by
        intro hrest
        apply hanc; intro j
        have hno : ¬∃ i : Fin n, leftBlockEmb n A i = Fin.natAdd n j := by
          rintro ⟨i, hi⟩
          have := congrArg Fin.val hi
          simp [leftBlockEmb_apply] at this
          omega
        rw [hrest _ hno, hz j]
      rw [ite_eq_right hnot, zero_mul]
    · rw [ite_eq_right hz, mul_zero]

/-- Operator-norm transfer through `place e`: if `‖(U - V) φ‖ ≤ δ * ‖φ‖` for all `φ : Qubits m`,
then `‖(place e U - place e V) Φ‖ ≤ δ * ‖Φ‖` for all `Φ : Qubits total`. -/
theorem norm_place_sub_le {m total : ℕ} (e : Fin m ↪ Fin total) {U V : Gate m} {δ : ℝ}
    (hδ : 0 ≤ δ) (hUV : ∀ φ : Qubits m, ‖unitaryEquiv U φ - unitaryEquiv V φ‖ ≤ δ * ‖φ‖)
    (Φ : Qubits total) :
    ‖unitaryEquiv (place e U) Φ - unitaryEquiv (place e V) Φ‖ ≤ δ * ‖Φ‖ := by
  classical
  let Comp := {j : Fin total // ¬∃ i : Fin m, e i = j}
  let splitEquiv : (Fin total → Bool) ≃ (Comp → Bool) × (Fin m → Bool) :=
    { toFun := fun x => (fun j => x j.1, fun i => x (e i))
      invFun := fun p k =>
        if h : ∃ i : Fin m, e i = k then p.2 (Classical.choose h) else p.1 ⟨k, h⟩
      left_inv := fun x => by
        funext k; dsimp only
        by_cases h : ∃ i : Fin m, e i = k
        · rw [dite_eq_left h, Classical.choose_spec h]
        · rw [dite_eq_right h]
      right_inv := fun ⟨r, u⟩ => by
        ext
        · rename_i j; dsimp only; simp [j.2]
        · rename_i i; dsimp only
          have hex : ∃ i' : Fin m, e i' = e i := ⟨i, rfl⟩
          rw [dite_eq_left hex]
          exact congrArg u (e.injective (Classical.choose_spec hex)) }
  let fiber (r : Comp → Bool) : Qubits m :=
    WithLp.toLp 2 fun u : Fin m → Bool => Φ.ofLp (splitEquiv.symm (r, u))
  have hfiber_coord : ∀ (r : Comp → Bool) (u : Fin m → Bool),
      (unitaryEquiv (place e U) Φ - unitaryEquiv (place e V) Φ).ofLp (splitEquiv.symm (r, u)) =
        (unitaryEquiv U (fiber r) - unitaryEquiv V (fiber r)).ofLp u := by
    intro r u
    set y := splitEquiv.symm (r, u)
    have hy_comp : ∀ j : Comp, y j.1 = r j := fun j => by
      have := congrArg (fun p => p.1 j) (splitEquiv.apply_symm_apply (r, u)); exact this
    have hy_e : y ∘ e = u := by
      funext i
      have := congrArg (fun p => p.2 i) (splitEquiv.apply_symm_apply (r, u)); exact this
    simp only [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ← Finset.sum_sub_distrib, ← sub_mul]
    rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun v _ => ?_
      set z := splitEquiv.symm (r, v)
      have hz_comp : ∀ j : Comp, z j.1 = r j := fun j => by
        have := congrArg (fun p => p.1 j) (splitEquiv.apply_symm_apply (r, v)); exact this
      have hz_e : z ∘ e = v := by
        funext i
        have := congrArg (fun p => p.2 i) (splitEquiv.apply_symm_apply (r, v)); exact this
      have hrest : ∀ k : Fin total, (¬∃ i : Fin m, e i = k) → y k = z k := fun k hk => by
        rw [hy_comp ⟨k, hk⟩, hz_comp ⟨k, hk⟩]
      rw [place_apply, place_apply, ite_eq_left hrest, ite_eq_left hrest, hy_e, hz_e]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun v _ => ?_
      set z := splitEquiv.symm (r', v)
      have hz_comp : ∀ j : Comp, z j.1 = r' j := fun j => by
        have := congrArg (fun p => p.1 j) (splitEquiv.apply_symm_apply (r', v)); exact this
      have hnot : ¬∀ k : Fin total, (¬∃ i : Fin m, e i = k) → y k = z k := by
        intro hrest
        apply hr'
        funext j
        rw [← hz_comp j, ← hrest j.1 j.2, hy_comp j]
      rw [place_apply, place_apply, ite_eq_right hnot, ite_eq_right hnot, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hsq : ‖unitaryEquiv (place e U) Φ - unitaryEquiv (place e V) Φ‖ ^ 2 ≤ (δ * ‖Φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,
      ← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [hfiber_coord, ← EuclideanSpace.norm_sq_eq]
    calc ∑ r : Comp → Bool, ‖unitaryEquiv U (fiber r) - unitaryEquiv V (fiber r)‖ ^ 2
        ≤ ∑ r : Comp → Bool, (δ * ‖fiber r‖) ^ 2 :=
          Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hUV (fiber r)) 2
      _ = δ ^ 2 * ∑ r : Comp → Bool, ‖fiber r‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (δ * ‖Φ‖) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq,
            ← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg (unitaryEquiv (place e U) Φ - unitaryEquiv (place e V) Φ),
    mul_nonneg hδ (norm_nonneg Φ)]

/-- Placing the identity gate yields the identity gate. -/
theorem place_one {m total : ℕ} (e : Fin m ↪ Fin total) :
    place e (1 : Gate m) = 1 := by
  apply Subtype.ext; ext y x
  rw [place_apply, Submonoid.coe_one, Matrix.one_apply, Submonoid.coe_one, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    split_ifs with h1 h2
    · exfalso; apply hyx; funext k
      by_cases hk : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := hk; exact congrFun h2 i
      · exact h1 k hk
    · rfl
    · rfl

/-- Application rule for `unitaryEquiv (A * B)`. -/
private theorem unitaryEquiv_mul_apply_gate {m : ℕ} (A B : Gate m) (φ : Qubits m) :
    unitaryEquiv (A * B) φ = unitaryEquiv A (unitaryEquiv B φ) := by
  rw [unitaryEquiv_mul]; rfl

/-- Operator-norm bound transfers to inverses of unitaries. -/
theorem norm_inv_sub_le {m : ℕ} {U V : Gate m} {δ : ℝ}
    (hUV : ∀ φ : Qubits m, ‖unitaryEquiv U φ - unitaryEquiv V φ‖ ≤ δ * ‖φ‖) (φ : Qubits m) :
    ‖unitaryEquiv U⁻¹ φ - unitaryEquiv V⁻¹ φ‖ ≤ δ * ‖φ‖ := by
  have h1 : unitaryEquiv U⁻¹ φ - unitaryEquiv V⁻¹ φ =
      unitaryEquiv U⁻¹ (unitaryEquiv V (unitaryEquiv V⁻¹ φ) -
        unitaryEquiv U (unitaryEquiv V⁻¹ φ)) := by
    rw [map_sub, ← unitaryEquiv_mul_apply_gate V V⁻¹, mul_inv_cancel, unitaryEquiv_one,
      ← unitaryEquiv_mul_apply_gate U⁻¹ U, inv_mul_cancel, unitaryEquiv_one]
  rw [h1, (unitaryEquiv U⁻¹).norm_map, norm_sub_rev]
  calc ‖unitaryEquiv U (unitaryEquiv V⁻¹ φ) - unitaryEquiv V (unitaryEquiv V⁻¹ φ)‖
      ≤ δ * ‖unitaryEquiv V⁻¹ φ‖ := hUV _
    _ = δ * ‖φ‖ := by rw [(unitaryEquiv V⁻¹).norm_map]

/-- Helper: expanding a state in computational basis states `ket x`. -/
theorem eq_sum_ket {m : ℕ} (ψ : Qubits m) :
    ψ = ∑ x : Fin m → Bool, ψ.ofLp x • ket x := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
  · simp [ket_apply]
  · intro x _ hxy; simp [ket_apply, Ne.symm hxy]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- Helper: logarithmic block size `L = max 1 ⌈log₂ ⌈max 1 (n / ε)⌉⌉` for the blocked adders in
Theorems 4 and 5. -/
noncomputable def randQftAdderBlockSize (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.clog 2 (Nat.ceil (max 1 ((n : ℝ) / ε))))

theorem randQftAdderBlockSize_pos (n : ℕ) (ε : ℝ) : 1 ≤ randQftAdderBlockSize n ε :=
  le_max_left 1 _

/-- Lower bound: `1 + log₂(max 1 (n / ε)) ≤ 2 * randQftAdderBlockSize n ε`. -/
theorem one_add_log_le_two_mul_randQftAdderBlockSize (n : ℕ) (ε : ℝ) :
    1 + Real.logb 2 (max 1 ((n : ℝ) / ε)) ≤ 2 * (randQftAdderBlockSize n ε : ℝ) := by
  set M := max 1 ((n : ℝ) / ε)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hL1 : (1 : ℝ) ≤ (randQftAdderBlockSize n ε : ℝ) :=
    Nat.one_le_cast.mpr (randQftAdderBlockSize_pos n ε)
  have hlog_le : Real.logb 2 M ≤ (randQftAdderBlockSize n ε : ℝ) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : Nat.ceil M ≤ 2 ^ Nat.clog 2 (Nat.ceil M) := Nat.le_pow_clog (by norm_num : 1 < 2) _
    have h3 : 2 ^ Nat.clog 2 (Nat.ceil M) ≤ 2 ^ randQftAdderBlockSize n ε :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
    have h23 : (Nat.ceil M : ℝ) ≤ (2 : ℝ) ^ randQftAdderBlockSize n ε := by
      exact_mod_cast h2.trans h3
    have hMle : M ≤ (2 : ℝ) ^ randQftAdderBlockSize n ε := h1.trans h23
    calc Real.logb 2 M ≤ Real.logb 2 ((2 : ℝ) ^ randQftAdderBlockSize n ε) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hMle
      _ = (randQftAdderBlockSize n ε : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

/-- Upper bound: `randQftAdderBlockSize n ε ≤ 2 + log₂(max 1 (n / ε))`. -/
theorem randQftAdderBlockSize_le_log (n : ℕ) (ε : ℝ) :
    (randQftAdderBlockSize n ε : ℝ) ≤ 2 + Real.logb 2 (max 1 ((n : ℝ) / ε)) := by
  unfold randQftAdderBlockSize
  set M := max 1 ((n : ℝ) / ε)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  set c := Nat.ceil M
  by_cases hc : c ≤ 1
  · have h0 : Nat.clog 2 c = 0 := Nat.clog_of_right_le_one hc 2
    rw [h0]; norm_num; linarith
  · push Not at hc
    have hclog_pos : 1 ≤ Nat.clog 2 c := Nat.clog_pos (by norm_num : 1 < 2) hc
    rw [max_eq_right hclog_pos]
    have hpow_lt : 2 ^ (Nat.clog 2 c - 1) < c := Nat.pow_pred_clog_lt_self 2 hc
    have hc_lt : (c : ℝ) < 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 c - 1) < (2 : ℝ) ^ (1 : ℕ) * M := by
      have h1 : ((2 ^ (Nat.clog 2 c - 1) : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hpow_lt
      have h2 : ((2 ^ (Nat.clog 2 c - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (Nat.clog 2 c - 1) := by
        push_cast; rfl
      rw [h2] at h1
      linarith [pow_one (2 : ℝ)]
    have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by linarith), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lt
    have hsub : ((Nat.clog 2 c - 1 : ℕ) : ℝ) = (Nat.clog 2 c : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    rw [hsub] at hlog_lt
    norm_num at hlog_lt
    linarith

/-- Ancilla bound: `blockedAdderAncillas n (randQftAdderBlockSize n ε) ≤ 48 * n / (1 + log₂ M)`. -/
theorem blockedAdderAncillas_randQft_le (n : ℕ) (ε : ℝ) :
    (blockedAdderAncillas n (randQftAdderBlockSize n ε) : ℝ) ≤
      48 * (n : ℝ) / (1 + Real.logb 2 (max 1 ((n : ℝ) / ε))) := by
  set L := randQftAdderBlockSize n ε
  set M := max 1 ((n : ℝ) / ε)
  have hL1 : 1 ≤ L := randQftAdderBlockSize_pos n ε
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  have hden_pos : 0 < 1 + Real.logb 2 M := by linarith
  by_cases hle : n ≤ L
  · have h0 : blockedAdderAncillas n L = 0 := by simp [blockedAdderAncillas_eq_ite, hle]
    rw [h0]; simp only [Nat.cast_zero]; positivity
  · push Not at hle
    have hA_le : blockedAdderAncillas n L ≤ 12 * numBlocks n L := blockedAdderAncillas_le n L
    have hB_le : (numBlocks n L : ℝ) ≤ 2 * (n : ℝ) / (L : ℝ) := by
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hL_posR]
      have hnat : numBlocks n L * L ≤ 2 * n := by
        rw [numBlocks_eq_div]
        have h1 : (n + L - 1) / L * L ≤ n + L - 1 := Nat.div_mul_le_self _ _
        omega
      exact_mod_cast hnat
    have hlow := one_add_log_le_two_mul_randQftAdderBlockSize n ε
    have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv : (2 : ℝ) / (L : ℝ) ≤ 4 / (1 + Real.logb 2 M) := by
      rw [div_le_div_iff₀ hL_posR hden_pos]; linarith
    have hAR : (blockedAdderAncillas n L : ℝ) ≤ 12 * (numBlocks n L : ℝ) := by
      exact_mod_cast hA_le
    calc (blockedAdderAncillas n L : ℝ)
        ≤ 12 * (numBlocks n L : ℝ) := hAR
      _ ≤ 12 * (2 * (n : ℝ) / (L : ℝ)) := by gcongr
      _ = 12 * (n : ℝ) * (2 / (L : ℝ)) := by ring
      _ ≤ 12 * (n : ℝ) * (4 / (1 + Real.logb 2 M)) := by gcongr
      _ = 48 * (n : ℝ) / (1 + Real.logb 2 M) := by ring

/-- When `0 < ε < 4`, `Nat.clog 2 (numBlocks n L) ≤ 3 + log₂(max 1 (n / ε))` for all `L ≥ 1`. -/
theorem clog_numBlocks_le_log {n L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) (h4 : ε < 4) :
    (Nat.clog 2 (numBlocks n L) : ℝ) ≤ 3 + Real.logb 2 (max 1 ((n : ℝ) / ε)) := by
  set M := max 1 ((n : ℝ) / ε)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  set B := numBlocks n L
  by_cases hB : B ≤ 1
  · have h0 : Nat.clog 2 B = 0 := Nat.clog_of_right_le_one hB 2
    rw [h0]; norm_num; linarith
  · push Not at hB
    have hclog_pos : 1 ≤ Nat.clog 2 B := Nat.clog_pos (by norm_num : 1 < 2) hB
    have hpow_lt : 2 ^ (Nat.clog 2 B - 1) < B := Nat.pow_pred_clog_lt_self 2 hB
    have hB_le_n : B ≤ n := by
      change (n + L - 1) / L ≤ n
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have : n * L ≥ n := Nat.le_mul_of_pos_right n (by omega)
      have hcomm : L * n = n * L := mul_comm _ _
      omega
    have hn_lt : (n : ℝ) < 4 * M := by
      have h1 : (n : ℝ) / ε ≤ M := le_max_right 1 _
      have h2 : (n : ℝ) = ε * ((n : ℝ) / ε) := by field_simp [hε.ne']
      rw [h2]
      by_cases hn0 : n = 0
      · subst hn0; simp; linarith
      · have hpos : 0 < (n : ℝ) / ε := by positivity
        nlinarith
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 B - 1) < (2 : ℝ) ^ (2 : ℕ) * M := by
      have h1 : ((2 ^ (Nat.clog 2 B - 1) : ℕ) : ℝ) < (B : ℝ) := by exact_mod_cast hpow_lt
      have h2 : ((2 ^ (Nat.clog 2 B - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (Nat.clog 2 B - 1) := by
        push_cast; rfl
      have h3 : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hB_le_n
      rw [h2] at h1
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      linarith [h4eq]
    have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by linarith), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lt
    have hsub : ((Nat.clog 2 B - 1 : ℕ) : ℝ) = (Nat.clog 2 B : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    rw [hsub] at hlog_lt
    norm_num at hlog_lt
    linarith

end PaddingHelpers

/-! ### Theorem 4: The Randomized Approximate QFT (`cor:rand-qft`) -/

section RandomizedApproxQFT

/-- Embedding of `Fin (n + A)` into itself that reverses the `n`-qubit data register `[0, n)`
and leaves the `A` ancilla wires `[n, n + A)` unchanged. -/
def revDataEmb (n A : ℕ) : Fin (n + A) ↪ Fin (n + A) where
  toFun i :=
    ⟨if i.val < n then n - 1 - i.val else i.val, by have := i.isLt; split_ifs <;> omega⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

private theorem revDataEmb_val (n A : ℕ) (i : Fin (n + A)) :
    (revDataEmb n A i : ℕ) = if i.val < n then n - 1 - i.val else i.val := by rfl

/-- The 5-stage randomized approximate QFT circuit of **Theorem 4** (`cor:rand-qft`, Section 4 of
`arXiv:2505.00701`) for shift/phase pair `(r₁, r₂) ∈ ZMod(2^n)²`, optimistic QFT block size `m`,
and blocked classical-quantum adder block size `L`. -/
noncomputable def randomizedApproxQftCircuit (n m L : ℕ) (r₁ r₂ : ZMod (2 ^ n)) :
    LayeredCircuit (n + blockedAdderAncillas n L) :=
  let A := blockedAdderAncillas n L
  LayeredCircuit.concat
    [ (draperConstPhaseLayer n r₂.val).mapWires (leftBlockEmb n A),
      (classicalQuantumAdderCircuit n L r₁.val).mapWires (revDataEmb n A),
      (optimisticQftNN1DCircuit n m).mapWires (leftBlockEmb n A),
      ((draperConstPhaseLayer n (-r₁).val).mapWires Fin.revPerm.toEmbedding).mapWires
        (leftBlockEmb n A),
      classicalQuantumAdderCircuit n L r₂.val ]

private theorem fin_append_false_eq (n A : ℕ) (b : Fin n → Bool) :
    Fin.append b (fun _ : Fin A => false) =
      fun i : Fin (n + A) => if h : i.val < n then b ⟨i.val, h⟩ else false := by
  funext i
  by_cases h : i.val < n
  · rw [dite_eq_left h]
    have hi : i = Fin.castAdd A ⟨i.val, h⟩ := Fin.ext rfl
    conv_lhs => rw [hi]
    rw [Fin.append_left]
  · rw [dite_eq_right h]
    have hi : i = Fin.natAdd n ⟨i.val - n, by have := i.isLt; omega⟩ :=
      Fin.ext (by simp; omega)
    conv_lhs => rw [hi]
    rw [Fin.append_right]

private theorem eval_cqAdder_revData_padZeroState (n L : ℕ) (r₁ : ZMod (2 ^ n)) (ψ : Qubits n) :
    ((classicalQuantumAdderCircuit n L r₁.val).mapWires
        (revDataEmb n (blockedAdderAncillas n L))).eval
        (padZeroState n (blockedAdderAncillas n L) ψ) =
      padZeroState n (blockedAdderAncillas n L) (unitaryEquiv (weylXBig n r₁) ψ) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  set A := blockedAdderAncillas n L
  suffices hket : ∀ x : Fin n → Bool,
      ((classicalQuantumAdderCircuit n L r₁.val).mapWires (revDataEmb n A)).eval
          (padZeroState n A (ket x)) =
        padZeroState n A (unitaryEquiv (weylXBig n r₁) (ket x)) by
    rw [eq_sum_ket ψ, padZeroState_sum, map_sum, map_sum, padZeroState_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [padZeroState_smul, map_smul, map_smul, padZeroState_smul, hket x]
  intro x
  rw [padZeroState_ket]
  let st : Fin (n + A) → Bool := fun i => if h : i.val < n then x ⟨i.val, h⟩ else false
  let xRev : Fin n → Bool := fun i => x i.rev
  let x' : Fin n → Bool := (bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁)
  have hcomp : st ∘ revDataEmb n A = Fin.append xRev (fun _ : Fin A => false) := by
    rw [fin_append_false_eq]
    funext i
    simp only [Function.comp_apply, st]
    by_cases h : i.val < n
    · have hv : (revDataEmb n A i : ℕ) = n - 1 - i.val := by rw [revDataEmb_val, ite_eq_left h]
      rw [dite_eq_left (by omega : (revDataEmb n A i : ℕ) < n), dite_eq_left h]
      dsimp only [xRev]
      congr 1; exact Fin.ext (by simp [Fin.rev, hv]; omega)
    · have hv : (revDataEmb n A i : ℕ) = i.val := by rw [revDataEmb_val, ite_eq_right h]
      rw [dite_eq_right (by omega : ¬(revDataEmb n A i : ℕ) < n), dite_eq_right h]
  have hweyl : unitaryEquiv (weylXBig n r₁) (ket x) = ket x' := by
    ext y
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, weylXBig_apply]
    have hiff : bitsEquivZModBig n y = bitsEquivZModBig n x + r₁ ↔ y = x' :=
      (bitsEquivZModBig n).eq_symm_apply.symm
    by_cases hy : y = x'
    · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
    · rw [ite_eq_right (fun h => hy (hiff.mp h)), ite_eq_right hy]
  rw [hweyl, padZeroState_ket]
  have hx'_rev : natToBitsLittle n ((bitsToNatLittle xRev + r₁.val) % 2 ^ n) =
      fun i => x' i.rev := by
    have hbig : bitsToNatLittle xRev = bitsToNatBig x := bitsToNatLittle_comp_rev x
    rw [hbig]
    apply (bitsEquivZModLittle n).injective
    have h1 : bitsToNatLittle (natToBitsLittle n ((bitsToNatBig x + r₁.val) % 2 ^ n)) =
        (bitsToNatBig x + r₁.val) % 2 ^ n :=
      bitsToNatLittle_natToBitsLittle n (Nat.mod_lt _ (by positivity))
    have h2 : bitsToNatLittle (fun i => x' i.rev) = bitsToNatBig x' :=
      bitsToNatLittle_comp_rev x'
    apply ZMod.val_injective
    rw [bitsEquivZModLittle_val, bitsEquivZModLittle_val, h1, h2, ← bitsEquivZModBig_val x']
    have hx'e : bitsEquivZModBig n x' = bitsEquivZModBig n x + r₁ :=
      (bitsEquivZModBig n).apply_symm_apply _
    rw [hx'e, ZMod.val_add, bitsEquivZModBig_val]
  refine eval_mapWires_ket_single _ _ (by
    rw [hcomp]; exact eval_classicalQuantumAdderCircuit_ket n L r₁.val xRev) ?_ ?_
  · intro i hi
    exfalso; apply hi
    refine ⟨revDataEmb n A i, ?_⟩
    apply Fin.ext
    rw [revDataEmb_val, revDataEmb_val]
    by_cases h : i.val < n
    · rw [ite_eq_left h, ite_eq_left (by omega : n - 1 - i.val < n)]; omega
    · rw [ite_eq_right h, ite_eq_right h]
  · rw [fin_append_false_eq]
    funext i
    simp only [Function.comp_apply, hx'_rev]
    by_cases h : i.val < n
    · have hv : (revDataEmb n A i : ℕ) = n - 1 - i.val := by rw [revDataEmb_val, ite_eq_left h]
      rw [dite_eq_left (by omega : (revDataEmb n A i : ℕ) < n), dite_eq_left h]
      congr 1; exact Fin.ext (by simp [Fin.rev, hv]; omega)
    · have hv : (revDataEmb n A i : ℕ) = i.val := by rw [revDataEmb_val, ite_eq_right h]
      rw [dite_eq_right (by omega : ¬(revDataEmb n A i : ℕ) < n), dite_eq_right h]

private theorem eval_cqAdder_padZeroState (n L : ℕ) (r₂ : ZMod (2 ^ n)) (ψ : Qubits n) :
    (classicalQuantumAdderCircuit n L r₂.val).eval
        (padZeroState n (blockedAdderAncillas n L) ψ) =
      padZeroState n (blockedAdderAncillas n L) (unitaryEquiv (weylXLittle n r₂) ψ) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  set A := blockedAdderAncillas n L
  suffices hket : ∀ x : Fin n → Bool,
      (classicalQuantumAdderCircuit n L r₂.val).eval (padZeroState n A (ket x)) =
        padZeroState n A (unitaryEquiv (weylXLittle n r₂) (ket x)) by
    rw [eq_sum_ket ψ, padZeroState_sum, map_sum, map_sum, padZeroState_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [padZeroState_smul, map_smul, map_smul, padZeroState_smul, hket x]
  intro x
  let x' : Fin n → Bool := (bitsEquivZModLittle n).symm (bitsEquivZModLittle n x + r₂)
  have hweyl : unitaryEquiv (weylXLittle n r₂) (ket x) = ket x' := by
    ext y
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, weylXLittle_apply]
    have hiff : bitsEquivZModLittle n y = bitsEquivZModLittle n x + r₂ ↔ y = x' :=
      (bitsEquivZModLittle n).eq_symm_apply.symm
    by_cases hy : y = x'
    · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
    · rw [ite_eq_right (fun h => hy (hiff.mp h)), ite_eq_right hy]
  have hx'_eq : natToBitsLittle n ((bitsToNatLittle x + r₂.val) % 2 ^ n) = x' := by
    apply (bitsEquivZModLittle n).injective
    apply ZMod.val_injective
    rw [bitsEquivZModLittle_val, bitsToNatLittle_natToBitsLittle n (Nat.mod_lt _ (by positivity)),
      (bitsEquivZModLittle n).apply_symm_apply, ZMod.val_add, bitsEquivZModLittle_val]
  rw [hweyl, padZeroState_ket, padZeroState_ket, ← fin_append_false_eq, ← fin_append_false_eq,
    eval_classicalQuantumAdderCircuit_ket, hx'_eq]

/-- Exact action of `randomizedApproxQftCircuit n m L r₁ r₂` on `|ψ⟩ ⊗ |0^A⟩`:
it produces `|V̂(r₁, r₂)† Ũ V(r₁, r₂) ψ⟩ ⊗ |0^A⟩`, with ancillas cleanly restored to `|0^A⟩`. -/
theorem eval_randomizedApproxQftCircuit_padZeroState (n m L : ℕ) (r₁ r₂ : ZMod (2 ^ n))
    (ψ : Qubits n) :
    (randomizedApproxQftCircuit n m L r₁ r₂).eval
        (padZeroState n (blockedAdderAncillas n L) ψ) =
      padZeroState n (blockedAdderAncillas n L)
        ((conjugateUnitary (unitaryEquiv (qftBitRev n))
            (unitaryEquiv (weylOpBig n r₁ r₂))).symm
          (unitaryEquiv (optimisticQftNN1DCircuit n m).matrix
            (unitaryEquiv (weylOpBig n r₁ r₂) ψ))) := by
  have hmat_zBig : (draperConstPhaseLayer n r₂.val).matrix = weylZBig n r₂ := by
    apply Subtype.ext; ext y x
    rw [matrix_draperConstPhaseLayer_apply, weylZBig_apply]
  have hmat_zLit :
      ((draperConstPhaseLayer n (-r₁).val).mapWires Fin.revPerm.toEmbedding).matrix =
        weylZLittle n (-r₁) := by
    apply Subtype.ext; ext y x
    rw [LayeredCircuit.matrix_mapWires, place_apply, matrix_draperConstPhaseLayer_apply,
      weylZLittle_apply]
    have hall : ∀ j : Fin n, (¬∃ i : Fin n, Fin.revPerm.toEmbedding i = j) → y j = x j :=
      fun j hj => absurd ⟨j.rev, by simp⟩ hj
    rw [ite_eq_left hall]
    have hiff : y ∘ Fin.revPerm.toEmbedding = x ∘ Fin.revPerm.toEmbedding ↔ y = x := by
      constructor
      · intro h; funext i
        have := congrFun h i.rev; simpa using this
      · intro h; rw [h]
    by_cases hyx : y = x
    · rw [ite_eq_left (hiff.mpr hyx), ite_eq_left hyx]
      have hrev : bitsToNatBig (x ∘ Fin.revPerm.toEmbedding) = bitsToNatLittle x :=
        bitsToNatBig_comp_rev x
      rw [hrev]
    · rw [ite_eq_right (fun h => hyx (hiff.mp h)), ite_eq_right hyx]
  have hweylBig : weylXBig n r₁ * weylZBig n r₂ = weylOpBig n r₁ r₂ := by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [weylXBig_apply, weylZBig_apply, weylOpBig_apply, ite_eq_left rfl]
      split_ifs <;> simp
    · intro z _ hzx; rw [weylZBig_apply, ite_eq_right hzx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hweylLit : weylXLittle n r₂ * weylZLittle n (-r₁) = weylOpLittle n r₂ (-r₁) := by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [weylXLittle_apply, weylZLittle_apply, weylOpLittle_apply, ite_eq_left rfl]
      split_ifs <;> simp
    · intro z _ hzx; rw [weylZLittle_apply, ite_eq_right hzx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  unfold randomizedApproxQftCircuit
  simp only [eval_concat_cons, eval_concat_nil]
  have h1 : ((draperConstPhaseLayer n r₂.val).mapWires
        (leftBlockEmb n (blockedAdderAncillas n L))).eval
        (padZeroState n (blockedAdderAncillas n L) ψ) =
      padZeroState n (blockedAdderAncillas n L) (unitaryEquiv (weylZBig n r₂) ψ) := by
    change unitaryEquiv ((draperConstPhaseLayer n r₂.val).mapWires _).matrix _ = _
    rw [LayeredCircuit.matrix_mapWires, hmat_zBig]
    exact unitaryEquiv_place_leftBlockEmb_padZeroState n _ (weylZBig n r₂) ψ
  have h2 := eval_cqAdder_revData_padZeroState n L r₁ (unitaryEquiv (weylZBig n r₂) ψ)
  have h3 : ((optimisticQftNN1DCircuit n m).mapWires
        (leftBlockEmb n (blockedAdderAncillas n L))).eval
        (padZeroState n (blockedAdderAncillas n L)
          (unitaryEquiv (weylXBig n r₁) (unitaryEquiv (weylZBig n r₂) ψ))) =
      padZeroState n (blockedAdderAncillas n L)
        (unitaryEquiv (optimisticQftNN1DCircuit n m).matrix
          (unitaryEquiv (weylXBig n r₁) (unitaryEquiv (weylZBig n r₂) ψ))) := by
    change unitaryEquiv ((optimisticQftNN1DCircuit n m).mapWires _).matrix _ = _
    rw [LayeredCircuit.matrix_mapWires]
    exact unitaryEquiv_place_leftBlockEmb_padZeroState n _ _ _
  have h4 : (((draperConstPhaseLayer n (-r₁).val).mapWires Fin.revPerm.toEmbedding).mapWires
        (leftBlockEmb n (blockedAdderAncillas n L))).eval
        (padZeroState n (blockedAdderAncillas n L)
          (unitaryEquiv (optimisticQftNN1DCircuit n m).matrix
            (unitaryEquiv (weylXBig n r₁) (unitaryEquiv (weylZBig n r₂) ψ)))) =
      padZeroState n (blockedAdderAncillas n L)
        (unitaryEquiv (weylZLittle n (-r₁))
          (unitaryEquiv (optimisticQftNN1DCircuit n m).matrix
            (unitaryEquiv (weylXBig n r₁) (unitaryEquiv (weylZBig n r₂) ψ)))) := by
    change unitaryEquiv (((draperConstPhaseLayer n (-r₁).val).mapWires _).mapWires _).matrix _ = _
    rw [LayeredCircuit.matrix_mapWires, hmat_zLit]
    exact unitaryEquiv_place_leftBlockEmb_padZeroState n _ (weylZLittle n (-r₁)) _
  have h5 := eval_cqAdder_padZeroState n L r₂
    (unitaryEquiv (weylZLittle n (-r₁))
      (unitaryEquiv (optimisticQftNN1DCircuit n m).matrix
        (unitaryEquiv (weylXBig n r₁) (unitaryEquiv (weylZBig n r₂) ψ))))
  rw [h1, h2, h3, h4, h5]
  congr 1
  have hinv : ∀ W : Gate n, unitaryEquiv W⁻¹ = (unitaryEquiv W).symm := fun W => by
    apply LinearIsometryEquiv.ext; intro φ
    apply (unitaryEquiv W).injective
    rw [← unitaryEquiv_mul_apply_gate, mul_inv_cancel, unitaryEquiv_one,
      LinearIsometryEquiv.apply_symm_apply]
  have hconj := qftBitRev_conj_weylOpBig_inv n r₁ r₂
  rw [← unitaryEquiv_mul_apply_gate (weylXBig n r₁), hweylBig,
    ← unitaryEquiv_mul_apply_gate (weylXLittle n r₂), hweylLit, ← hconj]
  simp only [unitaryEquiv_mul_apply_gate, hinv, conjugateUnitary_symm_apply]

/-- Depth bound for `randomizedApproxQftCircuit`. -/
theorem depth_randomizedApproxQftCircuit_le {n m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (r₁ r₂ : ZMod (2 ^ n)) :
    (randomizedApproxQftCircuit n m L r₁ r₂).depth ≤
      20 * m + 276 * L + 136 * Nat.clog 2 (numBlocks n L) + 202 := by
  unfold randomizedApproxQftCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.depth_mapWires, depth_draperConstPhaseLayer]
  have h1 := depth_classicalQuantumAdderCircuit_le n L r₁.val hL
  have h2 := depth_classicalQuantumAdderCircuit_le n L r₂.val hL
  have h3 := depth_optimisticQftNN1DCircuit_le (n := n) hm
  omega

/-- Gate-count bound for `randomizedApproxQftCircuit`. -/
theorem gateCount_randomizedApproxQftCircuit_le {n m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (r₁ r₂ : ZMod (2 ^ n)) :
    (randomizedApproxQftCircuit n m L r₁ r₂).gateCount ≤
      20 * n * m + 560 * n * L + 652 * n := by
  unfold randomizedApproxQftCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_mapWires, gateCount_draperConstPhaseLayer]
  have h1 := gateCount_classicalQuantumAdderCircuit_le n L r₁.val hL
  have h2 := gateCount_classicalQuantumAdderCircuit_le n L r₂.val hL
  have h3 := gateCount_optimisticQftNN1DCircuit_le (n := n) hm
  nlinarith

/-- All gates in `randomizedApproxQftCircuit` have arity at most `2`. -/
theorem arityBounded_randomizedApproxQftCircuit (n m L : ℕ) (r₁ r₂ : ZMod (2 ^ n)) :
    (randomizedApproxQftCircuit n m L r₁ r₂).ArityBounded 2 := by
  unfold randomizedApproxQftCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperConstPhaseLayer _ _)
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_classicalQuantumAdderCircuit _ _ _)
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_optimisticQftNN1DCircuit _ _)
  · exact LayeredCircuit.arityBounded_mapWires _
      (LayeredCircuit.arityBounded_mapWires _ (arityBounded_draperConstPhaseLayer _ _))
  · exact arityBounded_classicalQuantumAdderCircuit _ _ _

/-- **Theorem 4 (`cor:rand-qft`, explicit circuit form)**:
For any `n, L : ℕ`, `ε > 0`, and unit state `ψ : Qubits n`, setting `m = oqftBlockSize n ε`, the
expected squared error of `randomizedApproxQftCircuit n m L p.1 p.2` over uniform
`p : ZMod(2^n) × ZMod(2^n)` is at most `ε`. -/
theorem randomizedApproxQft_expected_error_le {n L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    (∑ p : ZMod (2 ^ n) × ZMod (2 ^ n),
        ‖(randomizedApproxQftCircuit n (oqftBlockSize n ε) L p.1 p.2).eval
            (padZeroState n (blockedAdderAncillas n L) ψ) -
          padZeroState n (blockedAdderAncillas n L) (unitaryEquiv (qftBitRev n) ψ)‖ ^ 2) /
      (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℝ) ≤ ε := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have hterm : ∀ p : ZMod (2 ^ n) × ZMod (2 ^ n),
      ‖(randomizedApproxQftCircuit n (oqftBlockSize n ε) L p.1 p.2).eval
          (padZeroState n (blockedAdderAncillas n L) ψ) -
        padZeroState n (blockedAdderAncillas n L) (unitaryEquiv (qftBitRev n) ψ)‖ ^ 2 =
      ‖(conjugateUnitary (unitaryEquiv (qftBitRev n))
          (unitaryEquiv (weylOpBig n p.1 p.2))).symm
        (unitaryEquiv (optimisticQftNN1DCircuit n (oqftBlockSize n ε)).matrix
          (unitaryEquiv (weylOpBig n p.1 p.2) ψ)) -
        unitaryEquiv (qftBitRev n) ψ‖ ^ 2 := fun p => by
    rw [eval_randomizedApproxQftCircuit_padZeroState, ← padZeroState_sub, norm_padZeroState]
  simp_rw [hterm]
  exact randomized_reduction_uniform (weylOpBig_isUniformUnitaryOneDesign n)
    (optimisticQftNN1D_isOptimistic hε) hψ

/-- **Bundled Theorem 4 (`cor:rand-qft`, The Randomized Approximate QFT)**:
For every `n : ℕ` and `ε > 0`, there exists an ancilla count `A = O(n / log(n / ε))` and a
randomized 2-qubit-gate circuit family `C : ZMod(2^n) × ZMod(2^n) → LayeredCircuit (n + A)` with
depth `O(log(n / ε))`, gate count `O(n log(n / ε))`, and expected squared error at most `ε` on
every unit state `ψ : Qubits n`. -/
theorem exists_randomized_approx_qft {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    ∃ (A : ℕ) (C : ZMod (2 ^ n) × ZMod (2 ^ n) → LayeredCircuit (n + A)),
      (A : ℝ) ≤ 48 * (n : ℝ) / (1 + Real.logb 2 (max 1 ((n : ℝ) / ε))) ∧
      (∀ p, (C p).ArityBounded 2) ∧
      (∀ p, ((C p).depth : ℝ) ≤ 1800 + 800 * Real.logb 2 (max 1 ((n : ℝ) / ε))) ∧
      (∀ p, ((C p).gateCount : ℝ) ≤
        (n : ℝ) * (3000 + 1300 * Real.logb 2 (max 1 ((n : ℝ) / ε)))) ∧
      (∀ ψ : Qubits n, ‖ψ‖ = 1 →
        (∑ p : ZMod (2 ^ n) × ZMod (2 ^ n),
            ‖(C p).eval (padZeroState n A ψ) -
              padZeroState n A (unitaryEquiv (qftBitRev n) ψ)‖ ^ 2) /
          (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℝ) ≤ ε) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  set M := max 1 ((n : ℝ) / ε)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  by_cases h4 : 4 ≤ ε
  · -- Trivial regime `ε ≥ 4`: the 0-gate, 0-depth, 0-ancilla empty circuit has error ≤ 4 ≤ ε.
    refine ⟨0, fun _ => (LayeredCircuit.empty : LayeredCircuit (n + 0)), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.cast_zero]; positivity
    · intro _; exact LayeredCircuit.arityBounded_empty _
    · intro _; simp only [LayeredCircuit.depth_empty, Nat.cast_zero]; linarith
    · intro _; simp only [LayeredCircuit.gateCount_empty, Nat.cast_zero]; positivity
    · intro ψ hψ
      have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hpt : ∀ p : ZMod (2 ^ n) × ZMod (2 ^ n),
          ‖(LayeredCircuit.empty : LayeredCircuit (n + 0)).eval (padZeroState n 0 ψ) -
              padZeroState n 0 (unitaryEquiv (qftBitRev n) ψ)‖ ^ 2 ≤ 4 := fun _ => by
        have heval : (LayeredCircuit.empty : LayeredCircuit (n + 0)).eval (padZeroState n 0 ψ) =
            padZeroState n 0 ψ := by
          change unitaryEquiv (LayeredCircuit.empty : LayeredCircuit (n + 0)).matrix _ = _
          rw [LayeredCircuit.matrix_empty, unitaryEquiv_one]
        rw [heval, ← padZeroState_sub, norm_padZeroState]
        have htri : ‖ψ - unitaryEquiv (qftBitRev n) ψ‖ ≤ 2 := by
          calc ‖ψ - unitaryEquiv (qftBitRev n) ψ‖
              ≤ ‖ψ‖ + ‖unitaryEquiv (qftBitRev n) ψ‖ := norm_sub_le _ _
            _ = ‖ψ‖ + ‖ψ‖ := by rw [(unitaryEquiv (qftBitRev n)).norm_map]
            _ = 2 := by rw [hψ]; norm_num
        nlinarith [norm_nonneg (ψ - unitaryEquiv (qftBitRev n) ψ)]
      have hsum : (∑ p : ZMod (2 ^ n) × ZMod (2 ^ n),
            ‖(LayeredCircuit.empty : LayeredCircuit (n + 0)).eval (padZeroState n 0 ψ) -
              padZeroState n 0 (unitaryEquiv (qftBitRev n) ψ)‖ ^ 2) ≤
          (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℝ) * 4 := by
        calc _ ≤ ∑ _p : ZMod (2 ^ n) × ZMod (2 ^ n), (4 : ℝ) := Finset.sum_le_sum fun p _ => hpt p
          _ = (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℝ) * 4 := by simp
      rw [div_le_iff₀ hcard_pos]
      nlinarith
  · push Not at h4
    set m := oqftBlockSize n ε
    set L := randQftAdderBlockSize n ε
    have hm1 : 1 ≤ m := oqftBlockSize_pos n ε
    have hL1 : 1 ≤ L := randQftAdderBlockSize_pos n ε
    have hm_log : (m : ℝ) ≤ 28 + 4 * Real.logb 2 M := oqftBlockSize_le_log hε
    have hL_log : (L : ℝ) ≤ 2 + Real.logb 2 M := randQftAdderBlockSize_le_log n ε
    have hclog : (Nat.clog 2 (numBlocks n L) : ℝ) ≤ 3 + Real.logb 2 M :=
      clog_numBlocks_le_log hL1 hε h4
    refine ⟨blockedAdderAncillas n L, fun p => randomizedApproxQftCircuit n m L p.1 p.2,
      blockedAdderAncillas_randQft_le n ε,
      fun p => arityBounded_randomizedApproxQftCircuit n m L p.1 p.2,
      fun p => ?_, fun p => ?_, fun ψ hψ => randomizedApproxQft_expected_error_le hε hψ⟩
    · have hd : ((randomizedApproxQftCircuit n m L p.1 p.2).depth : ℝ) ≤
          20 * (m : ℝ) + 276 * (L : ℝ) + 136 * (Nat.clog 2 (numBlocks n L) : ℝ) + 202 := by
        exact_mod_cast depth_randomizedApproxQftCircuit_le hm1 hL1 p.1 p.2
      linarith
    · have hg : ((randomizedApproxQftCircuit n m L p.1 p.2).gateCount : ℝ) ≤
          20 * (n : ℝ) * (m : ℝ) + 560 * (n : ℝ) * (L : ℝ) + 652 * (n : ℝ) := by
        exact_mod_cast gateCount_randomizedApproxQftCircuit_le hm1 hL1 p.1 p.2
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith

end RandomizedApproxQFT

end Papers.arxiv_2505_00701
