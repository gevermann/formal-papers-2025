module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sowmitra Das, "Measurement-Assisted
   Clifford Synthesis", arXiv:2511.19732, https://arxiv.org/abs/2511.19732. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19732.ParallelDepth

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Depth Lower-Bound Counterexample Family and Joint Non-Vacuity Witnesses

Formalizes the dense-wire `n`-qubit Clifford family `denseWireClifford` (`C_n = U_fanIn · H_0 ·
U_fanOut`) establishing that the synthesis circuit `CP_n ++ CP_1` forces depth `≥ 2n + 2 > n + 2`
for every `n ≥ 1` (refuting the prose depth bound `n + 2` at `main.tex:56`, `main.tex:438`),
together with concrete non-degenerate 1-qubit (`H`, `S`) and 2-qubit (`C_Bell`) Clifford witnesses
and an unconditional joint non-vacuity theorem for Sowmitra Das, *"Measurement-Assisted Clifford
Synthesis"* (`arXiv:2511.19732`).

## Main definitions

* `Papers.arxiv_2511_19732.denseWireClifford`: explicit `n`-qubit Clifford family (`n ≥ 1`)
  whose inverse stabilizer tableau has a non-identity Pauli on data qubit `0` in all `2n` rows.
* `Papers.arxiv_2511_19732.hadamardClifford1`, `Papers.arxiv_2511_19732.phaseSClifford1`,
  `Papers.arxiv_2511_19732.bellClifford2`: concrete non-trivial 1- and 2-qubit Clifford unitaries.

## Main results

* `Papers.arxiv_2511_19732.isClifford_of_conj_generators`: a unitary conjugating every `siteZ i`
  and `siteX i` into the Pauli group is Clifford.
* `Papers.arxiv_2511_19732.exists_clifford_twoQubit_depth_gt_n_add_two`: for every `n ≥ 1`,
  `denseWireClifford` forces `2n + 2 > n + 2` two-qubit gates on data qubit `0`.
* `Papers.arxiv_2511_19732.joint_nonvacuity_witness`: unconditional joint non-vacuity witness
  instantiating all main theorems on concrete non-trivial Clifford unitaries and quantum states.
-/

public section

namespace Papers.arxiv_2511_19732

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

private theorem unitary_conjTranspose_mul {α : Type*} [Fintype α] [DecidableEq α]
    (C : unitaryGroup α ℂ) : (C : Matrix α α ℂ)ᴴ * (C : Matrix α α ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2

private theorem unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (C : unitaryGroup α ℂ) : (C : Matrix α α ℂ) * (C : Matrix α α ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2

/-! ### Dense-wire `n`-qubit Clifford family and depth `> n + 2` counterexample -/

/-- Fan-out permutation `x ↦ (j ↦ if j = 0 then x 0 else x j + x 0)` on `n` qubits (`n ≥ 1`):
CNOT from qubit `0` to every qubit `j ≠ 0`. -/
def fanOutPerm {n : ℕ} (hn : 1 ≤ n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun x j => if j = ⟨0, hn⟩ then x j else x j + x ⟨0, hn⟩) fun x => by
    funext j
    by_cases hj : j = ⟨0, hn⟩
    · simp [hj]
    · simp only [hj, ↓reduceIte]; cases x j <;> cases x ⟨0, hn⟩ <;> rfl

/-- Fan-in permutation `x ↦ (j ↦ if j = 0 then ∑ k, x k else x j)` on `n` qubits (`n ≥ 1`):
CNOT from every qubit `k ≠ 0` to qubit `0`. -/
def fanInPerm {n : ℕ} (hn : 1 ≤ n) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm
    (fun x j => if j = ⟨0, hn⟩ then ∑ k : Fin n, x k else x j) fun x => by
    funext j
    by_cases hj : j = ⟨0, hn⟩
    · subst hj
      simp only [↓reduceIte]
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k : Fin n => if k = ⟨0, hn⟩ then ∑ l : Fin n, x l else x k)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      have h2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      simp only [↓reduceIte] at h1
      have hrest : (∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          if k = ⟨0, hn⟩ then ∑ l : Fin n, x l else x k) =
          ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, x k :=
        Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [← h1, hrest, ← h2, add_assoc, BooleanRing.add_self, add_zero]
    · simp [hj]

private theorem fanOutPerm_invol {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    fanOutPerm hn (fanOutPerm hn x) = x :=
  (fanOutPerm hn).apply_symm_apply x

private theorem fanInPerm_invol {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    fanInPerm hn (fanInPerm hn x) = x :=
  (fanInPerm hn).apply_symm_apply x

/-- Single-qubit Hadamard gate placed on qubit `0` of an `n`-qubit register (`n ≥ 1`). -/
noncomputable def hadamardOnZero {n : ℕ} (hn : 1 ≤ n) : unitaryGroup (Fin n → Bool) ℂ :=
  place (wireEmb1 ⟨0, hn⟩) Gate.hadamard

/-- Explicit `n`-qubit Clifford unitary `C_n = U_fanIn · H_0 · U_fanOut` (`n ≥ 1`) whose inverse
stabilizer tableau has a non-identity Pauli on qubit `0` in **every** one of its `2n` rows. -/
noncomputable def denseWireClifford {n : ℕ} (hn : 1 ≤ n) : unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofPerm (fanInPerm hn) * hadamardOnZero hn * Gate.ofPerm (fanOutPerm hn)

private theorem ofPerm_inv_eq_self {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)}
    (hσ : ∀ x, σ (σ x) = x) :
    ((Gate.ofPerm σ : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (Gate.ofPerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [conjTranspose_apply, Gate.ofPerm_apply, Gate.ofPerm_apply]
  have hiff : (x = σ y) ↔ y = σ x := by
    constructor <;> rintro rfl <;> exact (hσ _).symm
  by_cases h : x = σ y
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte, star_one]
  · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte, star_zero]

private theorem ofPerm_conj_apply {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)}
    (hσ : ∀ x, σ (σ x) = x) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y w : Fin n → Bool) :
    ((Gate.ofPerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * M *
        (Gate.ofPerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) y w =
      M (σ y) (σ w) := by
  rw [ofPerm_inv_eq_self hσ, Matrix.mul_apply,
    Finset.sum_eq_single (σ w) (fun z _ hz => by
      simp [Gate.ofPerm_apply, hz]) (by simp),
    Gate.ofPerm_apply, Matrix.mul_apply,
    Finset.sum_eq_single (σ y) (fun z _ hz => by
      have hne : y ≠ σ z := fun h => hz (by rw [h, hσ])
      simp [Gate.ofPerm_apply, hne])
      (by simp),
    Gate.ofPerm_apply]
  simp [hσ y]

private theorem hadamardOnZero_conj_siteZ {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * siteZ i *
        (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) =
      if i = ⟨0, hn⟩ then siteX ⟨0, hn⟩ else siteZ i := by
  have hH_self : (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    ext y x
    rw [conjTranspose_apply, hadamardOnZero, place_apply, place_apply]
    have hiff : (∀ j, (¬∃ a : Fin 1, wireEmb1 ⟨0, hn⟩ a = j) → x j = y j) ↔
        ∀ j, (¬∃ a : Fin 1, wireEmb1 ⟨0, hn⟩ a = j) → y j = x j :=
      ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · simp only [Gate.hadamard_apply, Function.comp_apply, wireEmb1_apply,
        star_mul', RCLike.star_def, Complex.conj_ofReal, Bool.and_comm]
      split_ifs <;> simp
    · simp
  have hH_entry : ∀ y x : Fin n → Bool,
      (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        if ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = x j then
          (if y ⟨0, hn⟩ && x ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
        else 0 := fun y x => by
    rw [hadamardOnZero, place_apply]
    have hiff : (∀ j : Fin n, (¬∃ a : Fin 1, wireEmb1 ⟨0, hn⟩ a = j) → y j = x j) ↔
        ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = x j := by
      constructor
      · intro h j hj; exact h j fun ⟨a, ha⟩ => hj (by rw [wireEmb1_apply] at ha; exact ha.symm)
      · intro h j hj; exact h j fun ha => hj ⟨0, by rw [wireEmb1_apply]; exact ha.symm⟩
    rw [if_congr hiff rfl rfl]
    simp only [Gate.hadamard_apply, Function.comp_apply, wireEmb1_apply]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hH_self]
  ext y w
  rw [Matrix.mul_apply]
  have hdiag : ∀ z : Fin n → Bool,
      ((hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * siteZ i) y z =
        (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y z *
          (signVal (z i) : ℂ) := fun z => by
    rw [Matrix.mul_apply, siteZ_eq_pauliZPow,
      Finset.sum_eq_single z (fun t _ ht => by simp [pauliZPow_apply, ht]) (by simp),
      pauliZPow_apply]
    simp only [↓reduceIte]
    have hd : (Pi.single i true : Fin n → Bool) ⬝ᵥ z = z i := by
      rw [dotProduct,
        Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp only [Pi.single_eq_same]; cases z i <;> rfl
    rw [hd]
  simp_rw [hdiag, hH_entry]
  by_cases hoff : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = w j
  · let z₀ : Fin n → Bool := Function.update y ⟨0, hn⟩ false
    let z₁ : Fin n → Bool := Function.update y ⟨0, hn⟩ true
    have hsum2 :
        (∑ z : Fin n → Bool,
            (if ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = z j then
                (if y ⟨0, hn⟩ && z ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
              else 0) * (signVal (z i) : ℂ) *
            (if ∀ j : Fin n, j ≠ ⟨0, hn⟩ → z j = w j then
                (if z ⟨0, hn⟩ && w ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
              else 0)) =
          (1 / 2 : ℂ) *
            ((signVal (z₀ i) : ℂ) +
              (if y ⟨0, hn⟩ then -1 else 1) * (signVal (z₁ i) : ℂ) *
                (if w ⟨0, hn⟩ then -1 else 1)) := by
      have hz01 : z₀ ≠ z₁ := fun h => by
        have := congrFun h ⟨0, hn⟩; simp [z₀, z₁] at this
      rw [← Finset.sum_subset (Finset.subset_univ {z₀, z₁})]
      · rw [Finset.sum_pair hz01]
        have hy0 : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = z₀ j := fun j hj => by simp [z₀, hj]
        have hw0 : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → z₀ j = w j := fun j hj => by simp [z₀, hj, hoff j hj]
        have hy1 : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = z₁ j := fun j hj => by simp [z₁, hj]
        have hw1 : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → z₁ j = w j := fun j hj => by simp [z₁, hj, hoff j hj]
        simp only [eq_true hy0, eq_true hw0, eq_true hy1, eq_true hw1, ↓reduceIte, z₀, z₁,
          Function.update_self, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
          Bool.false_eq_true, one_mul]
        linear_combination
          ((signVal (Function.update y ⟨0, hn⟩ false i) : ℂ) +
            (if y ⟨0, hn⟩ then (-1 : ℂ) else 1) *
              (signVal (Function.update y ⟨0, hn⟩ true i) : ℂ) *
              (if w ⟨0, hn⟩ then (-1 : ℂ) else 1)) * h2
      · intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hnot : ¬ ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = z j := by
          intro h
          cases hzb : z ⟨0, hn⟩
          · apply hz.1; funext j
            by_cases hj : j = ⟨0, hn⟩
            · subst hj; simp [z₀, hzb]
            · simp [z₀, hj, h j hj]
          · apply hz.2; funext j
            by_cases hj : j = ⟨0, hn⟩
            · subst hj; simp [z₁, hzb]
            · simp [z₁, hj, h j hj]
        simp [hnot]
    rw [hsum2]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp only [↓reduceIte, z₀, z₁, Function.update_self, signVal_false, signVal_true,
        siteX_eq_pauliXPow, pauliXPow_apply]
      have hw_iff : (w = y + Pi.single ⟨0, hn⟩ true) ↔ w ⟨0, hn⟩ = !(y ⟨0, hn⟩) := by
        constructor
        · intro h
          have h0 := congrFun h ⟨0, hn⟩
          simp only [Pi.add_apply, Pi.single_eq_same] at h0
          revert h0; cases y ⟨0, hn⟩ <;> cases w ⟨0, hn⟩ <;> decide
        · intro h; funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj
            simp only [Pi.add_apply, Pi.single_eq_same]
            revert h; cases y ⟨0, hn⟩ <;> cases w ⟨0, hn⟩ <;> decide
          · simp [Pi.single_eq_of_ne hj, (hoff j hj).symm]
      rw [if_congr hw_iff rfl rfl]
      cases y ⟨0, hn⟩ <;> cases w ⟨0, hn⟩ <;> norm_num
    · simp only [hi, ↓reduceIte, z₀, z₁, Function.update_of_ne hi, siteZ_eq_pauliZPow,
        pauliZPow_apply]
      have hyw_iff : (y = w) ↔ y ⟨0, hn⟩ = w ⟨0, hn⟩ := by
        constructor
        · intro h; exact congrFun h ⟨0, hn⟩
        · intro h; funext j
          by_cases hj : j = ⟨0, hn⟩
          · exact hj ▸ h
          · exact hoff j hj
      have hd : (Pi.single i true : Fin n → Bool) ⬝ᵥ w = w i := by
        rw [dotProduct,
          Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
        simp only [Pi.single_eq_same]; cases w i <;> rfl
      rw [if_congr hyw_iff rfl rfl, hd, ← hoff i hi]
      cases y ⟨0, hn⟩ <;> cases w ⟨0, hn⟩ <;> simp <;> ring
  · have hzero :
        (∑ z : Fin n → Bool,
            (if ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = z j then
                (if y ⟨0, hn⟩ && z ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
              else 0) * (signVal (z i) : ℂ) *
            (if ∀ j : Fin n, j ≠ ⟨0, hn⟩ → z j = w j then
                (if z ⟨0, hn⟩ && w ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
              else 0)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → y j = z j
      · have hzw : ¬ ∀ j : Fin n, j ≠ ⟨0, hn⟩ → z j = w j :=
          fun h => hoff fun j hj => (hyz j hj).trans (h j hj)
        simp [hzw]
      · simp [hyz]
    rw [hzero]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hne : w ≠ y + Pi.single ⟨0, hn⟩ true := by
        intro h; apply hoff; intro j hj
        have := congrFun h j; simp [Pi.single_eq_of_ne hj] at this; exact this.symm
      simp [siteX_eq_pauliXPow, pauliXPow_apply, hne]
    · have hne : y ≠ w := fun h => hoff fun j _ => congrFun h j
      simp [hi, siteZ_eq_pauliZPow, pauliZPow_apply, hne]

private theorem hadamardOnZero_conj_siteX {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ((hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * siteX i *
        (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) =
      if i = ⟨0, hn⟩ then siteZ ⟨0, hn⟩ else siteX i := by
  let Hm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hadamardOnZero hn
  have hH_sq : Hm * Hm = 1 := by
    have h1 : hadamardOnZero hn * hadamardOnZero hn = 1 := by
      rw [hadamardOnZero, ← map_mul, Gate.hadamard_mul_self, map_one]
    exact congrArg Subtype.val h1
  have hH_self : Hmᴴ = Hm := by
    have hmul : Hmᴴ * Hm = 1 := unitary_conjTranspose_mul (hadamardOnZero hn)
    calc
      Hmᴴ = Hmᴴ * (Hm * Hm) := by rw [hH_sq, Matrix.mul_one]
      _ = (Hmᴴ * Hm) * Hm := by rw [Matrix.mul_assoc]
      _ = Hm := by rw [hmul, Matrix.one_mul]
  change Hm * siteX i * Hmᴴ = _
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp only [↓reduceIte]
    have hZ : Hm * siteZ (⟨0, hn⟩ : Fin n) * Hm = siteX (⟨0, hn⟩ : Fin n) := by
      simpa [Hm, hH_self] using hadamardOnZero_conj_siteZ hn ⟨0, hn⟩
    rw [hH_self, ← hZ]
    calc
      Hm * (Hm * siteZ (⟨0, hn⟩ : Fin n) * Hm) * Hm
          = (Hm * Hm) * siteZ (⟨0, hn⟩ : Fin n) * (Hm * Hm) := by simp [Matrix.mul_assoc]
      _ = siteZ (⟨0, hn⟩ : Fin n) := by rw [hH_sq, Matrix.one_mul, Matrix.mul_one]
  · simp only [hi, ↓reduceIte, hH_self]
    have hcomm : Hm * siteX i = siteX i * Hm := by
      ext y w
      rw [Matrix.mul_apply, Matrix.mul_apply, siteX_eq_pauliXPow]
      rw [Finset.sum_eq_single (w + Pi.single i true)
        (fun z _ hz => by
          have hne : w ≠ z + (Pi.single i true : Fin n → Bool) := fun h =>
            hz (by simp [h])
          simp [pauliXPow_apply, hne])
        (by simp)]
      rw [Finset.sum_eq_single (y + Pi.single i true)
        (fun z _ hz => by simp [pauliXPow_apply, hz]) (by simp)]
      simp only [pauliXPow_apply, Cslib.BitString.add_cancel_right, ↓reduceIte, mul_one, one_mul,
        Hm, hadamardOnZero, place_apply]
      have hbool : ∀ a b c : Bool, a = b + c ↔ a + c = b := by decide
      have hiff :
          (∀ j : Fin n, (¬∃ a : Fin 1, wireEmb1 ⟨0, hn⟩ a = j) →
              y j = (w + (Pi.single i true : Fin n → Bool)) j) ↔
            ∀ j : Fin n, (¬∃ a : Fin 1, wireEmb1 ⟨0, hn⟩ a = j) →
              (y + (Pi.single i true : Fin n → Bool)) j = w j := by
        constructor <;> intro h j hj
        · exact (hbool (y j) (w j) ((Pi.single i true : Fin n → Bool) j)).mp (h j hj)
        · exact (hbool (y j) (w j) ((Pi.single i true : Fin n → Bool) j)).mpr (h j hj)
      rw [if_congr hiff rfl rfl]
      split_ifs
      · simp [Gate.hadamard_apply, wireEmb1_apply, Pi.single_eq_of_ne (Ne.symm hi)]
      · rfl
    rw [hcomm, Matrix.mul_assoc, hH_sq, Matrix.mul_one]

/-- If a unitary conjugates every `siteZ i` and `siteX i` into `𝒫_n`, then it is Clifford. -/
theorem isClifford_of_conj_generators {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : unitaryGroup (ι → Bool) ℂ)
    (hZ : ∀ i : ι, IsPauliOp ((C : Matrix _ _ ℂ) * siteZ i * (C : Matrix _ _ ℂ)ᴴ))
    (hX : ∀ i : ι, IsPauliOp ((C : Matrix _ _ ℂ) * siteX i * (C : Matrix _ _ ℂ)ᴴ)) :
    IsClifford C := by
  let Cm : Matrix (ι → Bool) (ι → Bool) ℂ := C
  have hprod : ∀ (s : Finset ι) (f : ι → Matrix (ι → Bool) (ι → Bool) ℂ)
      (hcomm : (s : Set ι).Pairwise fun i j => Commute (f i) (f j)),
      (∀ i ∈ s, IsPauliOp (Cm * f i * Cmᴴ)) →
      IsPauliOp (Cm * s.noncommProd f hcomm * Cmᴴ) := by
    intro s f
    induction s using Finset.induction with
    | empty =>
      intro hcomm _
      simp [Cm, unitary_mul_conjTranspose, isPauliOp_one]
    | insert a t hat ih =>
      intro hcomm hf
      rw [Finset.noncommProd_insert_of_notMem t a f hcomm hat]
      have hmul :
          Cm * (f a * t.noncommProd f (hcomm.mono (by simp))) * Cmᴴ =
            (Cm * f a * Cmᴴ) * (Cm * t.noncommProd f (hcomm.mono (by simp)) * Cmᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Cmᴴ Cm, unitary_conjTranspose_mul, Matrix.one_mul]
      rw [hmul]
      exact isPauliOp_mul (hf a (Finset.mem_insert_self a t))
        (ih (hcomm.mono (by simp)) fun i hi => hf i (Finset.mem_insert_of_mem hi))
  rw [isClifford_iff]
  intro P hP
  rw [isPauliOp_iff] at hP
  rcases hP with ⟨k, x, z, rfl⟩
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine isPauliOp_smul_I_pow ?_ k
  rw [hermPauliString_eq_smul_pauliString, Matrix.mul_smul, Matrix.smul_mul]
  have hpow_cast : Complex.I ^ yCount x z = Complex.I ^ ((yCount x z : ZMod 4).val) := by
    rw [ZMod.val_natCast]
    conv_lhs => rw [← Nat.div_add_mod (yCount x z) 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [hpow_cast]
  refine isPauliOp_smul_I_pow ?_ (yCount x z : ZMod 4)
  have hmul :
      Cm * pauliString x z * Cmᴴ =
        (Cm * pauliXPow x * Cmᴴ) * (Cm * pauliZPow z * Cmᴴ) := by
    rw [pauliString]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cmᴴ Cm, unitary_conjTranspose_mul, Matrix.one_mul]
  change IsPauliOp (Cm * pauliString x z * Cmᴴ)
  rw [hmul, pauliXPow_eq_prod_siteX, pauliZPow_eq_prod_siteZ]
  refine isPauliOp_mul
    (hprod Finset.univ _ (siteX_ite_commute x Finset.univ) fun i _ => ?_)
    (hprod Finset.univ _ (siteZ_ite_commute z Finset.univ) fun i _ => ?_)
  · by_cases hxi : x i
    · simp [Cm, hxi, hX i]
    · simp [Cm, hxi, unitary_mul_conjTranspose, isPauliOp_one]
  · by_cases hzi : z i
    · simp [Cm, hzi, hZ i]
    · simp [Cm, hzi, unitary_mul_conjTranspose, isPauliOp_one]

private theorem fanOut_conj_pauliXPow {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    ((Gate.ofPerm (fanOutPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXPow x *
        (Gate.ofPerm (fanOutPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) =
      pauliXPow (fun j => if j = ⟨0, hn⟩ then x j else x j + x ⟨0, hn⟩) := by
  ext y w
  rw [ofPerm_conj_apply (fanOutPerm_invol hn), pauliXPow_apply, pauliXPow_apply]
  change (if (fun j => if j = ⟨0, hn⟩ then w j else w j + w ⟨0, hn⟩) =
        (fun j => if j = ⟨0, hn⟩ then y j else y j + y ⟨0, hn⟩) + x then (1 : ℂ) else 0) = _
  have hiff :
      ((fun j => if j = ⟨0, hn⟩ then w j else w j + w ⟨0, hn⟩) =
        (fun j => if j = ⟨0, hn⟩ then y j else y j + y ⟨0, hn⟩) + x) ↔
      w = y + (fun j => if j = ⟨0, hn⟩ then x j else x j + x ⟨0, hn⟩) := by
    constructor
    · intro h
      have h0 : w ⟨0, hn⟩ = y ⟨0, hn⟩ + x ⟨0, hn⟩ := by simpa using congrFun h ⟨0, hn⟩
      funext j
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simpa using h0
      · have hj' := congrFun h j
        simp only [hj, ↓reduceIte, Pi.add_apply] at hj' ⊢
        rw [h0] at hj'
        have hbool' : ∀ a b c d e : Bool, a + (d + e) = (b + d) + c → a = b + (c + e) := by
          decide
        exact hbool' (w j) (y j) (x j) (y ⟨0, hn⟩) (x ⟨0, hn⟩) hj'
    · intro h
      have h0 : w ⟨0, hn⟩ = y ⟨0, hn⟩ + x ⟨0, hn⟩ := by simpa using congrFun h ⟨0, hn⟩
      funext j
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simpa using h0
      · have hj' := congrFun h j
        simp only [hj, ↓reduceIte, Pi.add_apply] at hj' ⊢
        rw [hj', h0]
        have hbool' : ∀ b c d e : Bool, b + (c + e) + (d + e) = b + d + c := by decide
        exact hbool' (y j) (x j) (y ⟨0, hn⟩) (x ⟨0, hn⟩)
  exact if_congr hiff rfl rfl

private theorem fanOut_conj_pauliZPow {n : ℕ} (hn : 1 ≤ n) (z : Fin n → Bool) :
    ((Gate.ofPerm (fanOutPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZPow z *
        (Gate.ofPerm (fanOutPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) =
      pauliZPow (fun j => if j = ⟨0, hn⟩ then ∑ k : Fin n, z k else z j) := by
  ext y w
  rw [ofPerm_conj_apply (fanOutPerm_invol hn), pauliZPow_apply, pauliZPow_apply]
  have hiff : fanOutPerm hn y = fanOutPerm hn w ↔ y = w :=
    (fanOutPerm hn).injective.eq_iff
  rw [if_congr hiff rfl rfl]
  by_cases hyw : y = w
  · subst hyw
    simp only [↓reduceIte]
    congr 2
    change z ⬝ᵥ (fun j => if j = ⟨0, hn⟩ then y j else y j + y ⟨0, hn⟩) = _
    simp only [dotProduct]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun k : Fin n => z k * (if k = ⟨0, hn⟩ then y k else y k + y ⟨0, hn⟩))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    simp only [↓reduceIte] at h1
    have h1rest :
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          z k * (if k = ⟨0, hn⟩ then y k else y k + y ⟨0, hn⟩)) =
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, z k * y k) +
          (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, z k * y ⟨0, hn⟩) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [(Finset.mem_erase.mp hk).1, mul_add]
    have h2 := Finset.add_sum_erase Finset.univ
      (fun k : Fin n => (if k = ⟨0, hn⟩ then ∑ l : Fin n, z l else z k) * y k)
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    simp only [↓reduceIte] at h2
    have h2rest :
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          (if k = ⟨0, hn⟩ then ∑ l : Fin n, z l else z k) * y k) =
        ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, z k * y k :=
      Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have hzsum := Finset.add_sum_erase Finset.univ
      (fun k : Fin n => z k * y ⟨0, hn⟩) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    rw [← h1, h1rest, ← h2, h2rest, Finset.sum_mul, ← hzsum]
    ring
  · simp [hyw]

private theorem fanIn_conj_pauliXPow {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    ((Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXPow x *
        (Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) =
      pauliXPow (fun j => if j = ⟨0, hn⟩ then ∑ k : Fin n, x k else x j) := by
  ext y w
  rw [ofPerm_conj_apply (fanInPerm_invol hn), pauliXPow_apply, pauliXPow_apply]
  have hiff :
      (fanInPerm hn w = fanInPerm hn y + x) ↔
      w = y + (fun j => if j = ⟨0, hn⟩ then ∑ k : Fin n, x k else x j) := by
    have hlin : ∀ u v : Fin n → Bool, fanInPerm hn (u + v) = fanInPerm hn u + fanInPerm hn v := by
      intro u v; funext j
      change (if j = ⟨0, hn⟩ then ∑ k : Fin n, (u k + v k) else u j + v j) =
        (if j = ⟨0, hn⟩ then ∑ k : Fin n, u k else u j) +
          (if j = ⟨0, hn⟩ then ∑ k : Fin n, v k else v j)
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp [Finset.sum_add_distrib]
      · simp [hj]
    constructor
    · intro h
      have h'' := congrArg (fanInPerm hn) h
      rw [hlin, fanInPerm_invol hn, fanInPerm_invol hn] at h''
      exact h''
    · intro h
      have h' := congrArg (fanInPerm hn) h
      rw [hlin] at h'
      change fanInPerm hn w = fanInPerm hn y + fanInPerm hn (fanInPerm hn x) at h'
      rw [fanInPerm_invol hn] at h'
      exact h'
  exact if_congr hiff rfl rfl

private theorem fanIn_conj_pauliZPow {n : ℕ} (hn : 1 ≤ n) (z : Fin n → Bool) :
    ((Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZPow z *
        (Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) =
      pauliZPow (fun j => if j = ⟨0, hn⟩ then z j else z j + z ⟨0, hn⟩) := by
  ext y w
  rw [ofPerm_conj_apply (fanInPerm_invol hn), pauliZPow_apply, pauliZPow_apply]
  have hiff : fanInPerm hn y = fanInPerm hn w ↔ y = w :=
    (fanInPerm hn).injective.eq_iff
  rw [if_congr hiff rfl rfl]
  by_cases hyw : y = w
  · subst hyw
    simp only [↓reduceIte]
    congr 2
    change z ⬝ᵥ (fun j => if j = ⟨0, hn⟩ then ∑ k : Fin n, y k else y j) = _
    simp only [dotProduct]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun k : Fin n => z k * (if k = ⟨0, hn⟩ then ∑ l : Fin n, y l else y k))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    simp only [↓reduceIte] at h1
    have h1rest :
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          z k * (if k = ⟨0, hn⟩ then ∑ l : Fin n, y l else y k)) =
        ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, z k * y k :=
      Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have h2 := Finset.add_sum_erase Finset.univ
      (fun k : Fin n => (if k = ⟨0, hn⟩ then z k else z k + z ⟨0, hn⟩) * y k)
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    simp only [↓reduceIte] at h2
    have h2rest :
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩,
          (if k = ⟨0, hn⟩ then z k else z k + z ⟨0, hn⟩) * y k) =
        (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, z k * y k) +
          (∑ k ∈ Finset.univ.erase ⟨0, hn⟩, z ⟨0, hn⟩ * y k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [(Finset.mem_erase.mp hk).1, add_mul]
    have hysum := Finset.add_sum_erase Finset.univ
      (fun k : Fin n => z ⟨0, hn⟩ * y k) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    rw [← h1, h1rest, ← h2, h2rest, Finset.mul_sum, ← hysum]
    ring
  · simp [hyw]

/-- `denseWireClifford hn` is a valid `n`-qubit Clifford unitary for every `n ≥ 1`. -/
theorem isClifford_denseWireClifford {n : ℕ} (hn : 1 ≤ n) :
    IsClifford (denseWireClifford hn) := by
  have h1 : IsClifford (Gate.ofPerm (fanInPerm hn)) := by
    refine isClifford_of_conj_generators _ (fun i => ?_) (fun i => ?_)
    · rw [siteZ_eq_pauliZPow, fanIn_conj_pauliZPow, ← hermPauliString_zero_left]
      exact isPauliOp_hermPauliString _ _
    · rw [siteX_eq_pauliXPow, fanIn_conj_pauliXPow, ← hermPauliString_zero_right]
      exact isPauliOp_hermPauliString _ _
  have h2 : IsClifford (hadamardOnZero hn) := by
    refine isClifford_of_conj_generators _ (fun i => ?_) (fun i => ?_)
    · rw [hadamardOnZero_conj_siteZ]
      split_ifs
      · exact isPauliOp_siteX _
      · exact isPauliOp_siteZ _
    · rw [hadamardOnZero_conj_siteX]
      split_ifs
      · exact isPauliOp_siteZ _
      · exact isPauliOp_siteX _
  have h3 : IsClifford (Gate.ofPerm (fanOutPerm hn)) := by
    refine isClifford_of_conj_generators _ (fun i => ?_) (fun i => ?_)
    · rw [siteZ_eq_pauliZPow, fanOut_conj_pauliZPow, ← hermPauliString_zero_left]
      exact isPauliOp_hermPauliString _ _
    · rw [siteX_eq_pauliXPow, fanOut_conj_pauliXPow, ← hermPauliString_zero_right]
      exact isPauliOp_hermPauliString _ _
  exact isClifford_mul (isClifford_mul h1 h2) h3

/-- Every one of the `2n` rows of the inverse stabilizer tableau of `denseWireClifford hn` acts
nontrivially on data qubit `0`. -/
theorem denseWireClifford_invTableau_nontrivial_on_zero {n : ℕ} (hn : 1 ≤ n) (r : Fin (2 * n)) :
    (tableauEntry (tableauOfClifford (denseWireClifford hn)⁻¹
        (isClifford_inv (isClifford_denseWireClifford hn))) r ⟨0, hn⟩).1 ||
      (tableauEntry (tableauOfClifford (denseWireClifford hn)⁻¹
        (isClifford_inv (isClifford_denseWireClifford hn))) r ⟨0, hn⟩).2 = true := by
  set C := denseWireClifford hn
  set hC := isClifford_denseWireClifford hn
  set T_inv := tableauOfClifford C⁻¹ (isClifford_inv hC)
  have hU_self : (Gate.ofPerm (fanOutPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (Gate.ofPerm (fanOutPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    ofPerm_inv_eq_self (fanOutPerm_invol hn)
  have hV_self : (Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    ofPerm_inv_eq_self (fanInPerm_invol hn)
  have hH_self : (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      (hadamardOnZero hn : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    let Hm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hadamardOnZero hn
    have h1 : hadamardOnZero hn * hadamardOnZero hn = 1 := by
      rw [hadamardOnZero, ← map_mul, Gate.hadamard_mul_self, map_one]
    have hH_sq : Hm * Hm = 1 := congrArg Subtype.val h1
    change Hmᴴ = Hm
    calc
      Hmᴴ = Hmᴴ * (Hm * Hm) := by rw [hH_sq, Matrix.mul_one]
      _ = (Hmᴴ * Hm) * Hm := by rw [Matrix.mul_assoc]
      _ = Hm := by rw [unitary_conjTranspose_mul, Matrix.one_mul]
  have hconj_step : ∀ M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) * M *
          ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ)ᴴ =
        (Gate.ofPerm (fanOutPerm hn) : Matrix _ _ ℂ) *
          ((hadamardOnZero hn : Matrix _ _ ℂ) *
            ((Gate.ofPerm (fanInPerm hn) : Matrix _ _ ℂ) * M *
              (Gate.ofPerm (fanInPerm hn) : Matrix _ _ ℂ)ᴴ) *
            (hadamardOnZero hn : Matrix _ _ ℂ)ᴴ) *
          (Gate.ofPerm (fanOutPerm hn) : Matrix _ _ ℂ)ᴴ := by
    intro M
    have hcoe : ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := rfl
    rw [hcoe, conjTranspose_conjTranspose]
    simp only [C, denseWireClifford, Submonoid.coe_mul, Matrix.conjTranspose_mul, hU_self,
      hV_self, hH_self, Matrix.mul_assoc]
  -- Evaluate `Cᴴ Z_i C` and `Cᴴ X_i C` explicitly for every `i : Fin n`:
  have hZ_row : ∀ i : Fin n, T_inv.zRowX i ⟨0, hn⟩ || T_inv.zRowZ i ⟨0, hn⟩ = true := by
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      -- `Cᴴ Z_0 C` has `X`-vector `fun _ => true` (so `X`-bit at `0` is `true`!)
      let x₀ : Fin n → Bool := fun _ => true
      let z₀ : Fin n → Bool :=
        fun j => if j = ⟨0, hn⟩ then
          ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (true : Bool) else true
      have hcalc :
          ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) * siteZ ⟨0, hn⟩ *
              ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ)ᴴ =
            (Complex.I ^ (pauliMulPhase x₀ 0 0 z₀).val) • hermPauliString x₀ z₀ := by
        have hstep1 :
            (Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
                siteZ (⟨0, hn⟩ : Fin n) *
                (Gate.ofPerm (fanInPerm hn) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
              siteZ (⟨0, hn⟩ : Fin n) *
                pauliZPow (fun j => if j = ⟨0, hn⟩ then false else true) := by
          rw [siteZ_eq_pauliZPow, fanIn_conj_pauliZPow, pauliZPow_mul]
          congr 1; funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj; simp [Pi.single_eq_same]; rfl
          · simp [hj, Pi.single_eq_same]
        let Hm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hadamardOnZero hn
        have hstep2 :
            Hm *
                (siteZ ⟨0, hn⟩ * pauliZPow (fun j => if j = ⟨0, hn⟩ then false else true)) *
                Hmᴴ =
              siteX ⟨0, hn⟩ * pauliZPow (fun j => if j = ⟨0, hn⟩ then false else true) := by
          have hsplit :
              Hm *
                  (siteZ ⟨0, hn⟩ * pauliZPow (fun j => if j = ⟨0, hn⟩ then false else true)) *
                  Hmᴴ =
                (Hm * siteZ ⟨0, hn⟩ * Hmᴴ) *
                  (Hm * pauliZPow (fun j => if j = ⟨0, hn⟩ then false else true) * Hmᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Hmᴴ Hm, unitary_conjTranspose_mul, Matrix.one_mul]
          rw [hsplit, hadamardOnZero_conj_siteZ]
          simp only [↓reduceIte]
          congr 1
          rw [pauliZPow_eq_prod_siteZ]
          have hconj_prod : ∀ s : Finset (Fin n),
              Hm *
                  s.noncommProd
                    (fun j => if (if j = ⟨0, hn⟩ then false else true) then siteZ j else 1)
                    (siteZ_ite_commute (fun j => if j = ⟨0, hn⟩ then false else true) s) *
                  Hmᴴ =
                s.noncommProd
                  (fun j => if (if j = ⟨0, hn⟩ then false else true) then siteZ j else 1)
                  (siteZ_ite_commute (fun j => if j = ⟨0, hn⟩ then false else true) s) := by
            intro s
            induction s using Finset.induction with
            | empty => rw [Finset.noncommProd_empty, Matrix.mul_one, unitary_mul_conjTranspose]
            | insert a t hat ih =>
              rw [Finset.noncommProd_insert_of_notMem t a _ _ hat]
              have hmul :
                  Hm *
                      ((if (if a = ⟨0, hn⟩ then false else true) then siteZ a else 1) *
                        t.noncommProd
                          (fun j => if (if j = ⟨0, hn⟩ then false else true) then siteZ j else 1)
                          (siteZ_ite_commute (fun j => if j = ⟨0, hn⟩ then false else true) t)) *
                      Hmᴴ =
                    (Hm *
                        (if (if a = ⟨0, hn⟩ then false else true) then siteZ a else 1) * Hmᴴ) *
                      (Hm *
                        t.noncommProd
                          (fun j => if (if j = ⟨0, hn⟩ then false else true) then siteZ j else 1)
                          (siteZ_ite_commute (fun j => if j = ⟨0, hn⟩ then false else true) t) *
                        Hmᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc Hmᴴ Hm, unitary_conjTranspose_mul, Matrix.one_mul]
              rw [hmul, ih]
              congr 1
              by_cases ha : a = ⟨0, hn⟩
              · simp [Hm, ha, unitary_mul_conjTranspose]
              · simp [Hm, ha, hadamardOnZero_conj_siteZ]
          exact hconj_prod Finset.univ
        rw [hconj_step, hstep1, hstep2]
        let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Gate.ofPerm (fanOutPerm hn)
        have hsplit3 :
            Um * (siteX ⟨0, hn⟩ * pauliZPow (fun j => if j = ⟨0, hn⟩ then false else true)) * Umᴴ =
              (Um * siteX ⟨0, hn⟩ * Umᴴ) *
                (Um * pauliZPow (fun j => if j = ⟨0, hn⟩ then false else true) * Umᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Umᴴ Um, unitary_conjTranspose_mul, Matrix.one_mul]
        rw [hsplit3, siteX_eq_pauliXPow, fanOut_conj_pauliXPow, fanOut_conj_pauliZPow]
        have hx0_eq : (fun j : Fin n => if j = ⟨0, hn⟩ then
            (Pi.single (⟨0, hn⟩ : Fin n) true : Fin n → Bool) j
            else (Pi.single (⟨0, hn⟩ : Fin n) true : Fin n → Bool) j +
              (Pi.single (⟨0, hn⟩ : Fin n) true : Fin n → Bool) ⟨0, hn⟩) = x₀ := by
          funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj; simp [x₀, Pi.single_eq_same]
          · simp [x₀, hj, Pi.single_eq_same]
        have hz0_eq : (fun j : Fin n => if j = ⟨0, hn⟩ then
            ∑ k : Fin n, (if k = ⟨0, hn⟩ then false else true)
            else if j = ⟨0, hn⟩ then false else true) = z₀ := by
          funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj
            simp only [z₀, ↓reduceIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
            simp only [↓reduceIte, show (false : Bool) = 0 from rfl, zero_add]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [(Finset.mem_erase.mp hk).1]
          · simp [z₀, hj]
        rw [hx0_eq, hz0_eq, ← hermPauliString_zero_right x₀, ← hermPauliString_zero_left z₀,
          hermPauliString_mul, add_zero, zero_add]
      -- Extract `T_inv.zRowX 0 = x₀` from trace orthogonality
      have hrow_eq := tableauOfClifford_zRowOp C⁻¹ (isClifford_inv hC) ⟨0, hn⟩
      rw [hcalc] at hrow_eq
      have htr := congrArg (fun M => (hermPauliString x₀ z₀ * M).trace) hrow_eq
      simp only [StabilizerTableau.zRowOp_eq_smul, Matrix.mul_smul,
        trace_smul, trace_hermPauliString_mul_hermPauliString, smul_eq_mul] at htr
      have hrhs_ne : Complex.I ^ (pauliMulPhase x₀ 0 0 z₀).val * (2 ^ Fintype.card (Fin n) : ℂ) ≠
        0 :=
        mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (by norm_num))
      have hx_eq : x₀ = T_inv.zRowX ⟨0, hn⟩ := by
        by_contra hne
        have hne' : ¬ (x₀ = (tableauOfClifford C⁻¹ (isClifford_inv hC)).zRowX ⟨0, hn⟩ ∧
            z₀ = (tableauOfClifford C⁻¹ (isClifford_inv hC)).zRowZ ⟨0, hn⟩) := fun h => hne h.1
        simp only [eq_false hne', ↓reduceIte, mul_zero] at htr
        exact hrhs_ne htr.symm
      rw [← hx_eq]
      simp [x₀]
    · -- `i ≠ 0`: `Cᴴ Z_i C = Z_0 Z_i`, which has `Z`-bit `true` at `0`!
      let z_img : Fin n → Bool :=
        fun j => if j = ⟨0, hn⟩ then true else (Pi.single i true : Fin n → Bool) j
      have hcalc :
          ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              hermPauliString 0 (Pi.single i true) *
              ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
            (signVal false : ℂ) • hermPauliString 0 z_img := by
        rw [← siteZ_eq_hermPauliString, hconj_step, siteZ_eq_pauliZPow, fanIn_conj_pauliZPow]
        have h1 : (fun j : Fin n => if j = ⟨0, hn⟩ then (Pi.single i true : Fin n → Bool) j
            else (Pi.single i true : Fin n → Bool) j +
              (Pi.single i true : Fin n → Bool) ⟨0, hn⟩) =
            (Pi.single i true : Fin n → Bool) := by
          funext j
          by_cases hj : j = ⟨0, hn⟩
          · simp [hj]
          · simp [hj, Pi.single_eq_of_ne (Ne.symm hi)]
        rw [h1, ← siteZ_eq_pauliZPow, hadamardOnZero_conj_siteZ]
        simp only [hi, ↓reduceIte, siteZ_eq_pauliZPow, fanOut_conj_pauliZPow, signVal_false,
          Complex.ofReal_one, one_smul, hermPauliString_zero_left]
        congr 1; funext j
        by_cases hj : j = ⟨0, hn⟩
        · subst hj
          simp only [z_img, ↓reduceIte]
          rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp),
            Pi.single_eq_same]
        · simp [z_img, hj]
      have huniq := cliffordConjData_unique (isClifford_inv hC) (x := 0) (z := Pi.single i true)
        (p := (false, 0, z_img)) hcalc
      have hz0 : T_inv.zRowZ i ⟨0, hn⟩ = true := by
        have h := congrFun (tableauOfClifford_zRowZ C⁻¹ (isClifford_inv hC) i) ⟨0, hn⟩
        rw [← huniq] at h
        simpa [T_inv, z_img] using h
      simp [hz0]
  have hX_row : ∀ i : Fin n, T_inv.xRowX i ⟨0, hn⟩ || T_inv.xRowZ i ⟨0, hn⟩ = true := by
    intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      -- `Cᴴ X_0 C = Z_0`!
      have hcalc :
          ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              hermPauliString (Pi.single (⟨0, hn⟩ : Fin n) true) 0 *
              ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
            (signVal false : ℂ) • hermPauliString 0 (Pi.single (⟨0, hn⟩ : Fin n) true) := by
        rw [← siteX_eq_hermPauliString, hconj_step, siteX_eq_pauliXPow, fanIn_conj_pauliXPow]
        have h1 : (fun j : Fin n => if j = ⟨0, hn⟩ then
              ∑ k : Fin n, (Pi.single (⟨0, hn⟩ : Fin n) true : Fin n → Bool) k
            else (Pi.single (⟨0, hn⟩ : Fin n) true : Fin n → Bool) j) =
            (Pi.single (⟨0, hn⟩ : Fin n) true : Fin n → Bool) := by
          funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj
            simp only [↓reduceIte, Pi.single_eq_same]
            rw [Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
              (by simp), Pi.single_eq_same]
          · simp [hj]
        rw [h1, ← siteX_eq_pauliXPow, hadamardOnZero_conj_siteX]
        simp only [↓reduceIte, siteZ_eq_pauliZPow, fanOut_conj_pauliZPow, signVal_false,
          Complex.ofReal_one, one_smul, hermPauliString_zero_left]
        exact congrArg pauliZPow h1
      have huniq := cliffordConjData_unique (isClifford_inv hC)
        (x := Pi.single (⟨0, hn⟩ : Fin n) true) (z := 0)
        (p := (false, 0, Pi.single (⟨0, hn⟩ : Fin n) true)) hcalc
      have hz0 : T_inv.xRowZ ⟨0, hn⟩ ⟨0, hn⟩ = true := by
        have h := congrFun (tableauOfClifford_xRowZ C⁻¹ (isClifford_inv hC) ⟨0, hn⟩) ⟨0, hn⟩
        rw [← huniq] at h
        simpa [T_inv, Pi.single_eq_same] using h
      simp [hz0]
    · -- `i ≠ 0`: `Cᴴ X_i C = Z_0 X_i` (has `Z`-bit `true` at `0`!)
      have hcalc :
          ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
              hermPauliString (Pi.single i true) 0 *
              ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
            (signVal false : ℂ) •
              hermPauliString (Pi.single i true) (Pi.single (⟨0, hn⟩ : Fin n) true) := by
        rw [← siteX_eq_hermPauliString, hconj_step, siteX_eq_pauliXPow, fanIn_conj_pauliXPow]
        have h1 : (fun j : Fin n => if j = ⟨0, hn⟩ then
              ∑ k : Fin n, (Pi.single i true : Fin n → Bool) k
            else (Pi.single i true : Fin n → Bool) j) =
            (Pi.single (⟨0, hn⟩ : Fin n) true : Fin n → Bool) +
              (Pi.single i true : Fin n → Bool) := by
          funext j
          by_cases hj : j = ⟨0, hn⟩
          · subst hj
            simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi)]
            rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp),
              Pi.single_eq_same]
            rfl
          · simp [hj]
        rw [h1, ← pauliXPow_mul, ← siteX_eq_pauliXPow, ← siteX_eq_pauliXPow]
        let Hm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hadamardOnZero hn
        have hsplit2 :
            Hm * (siteX ⟨0, hn⟩ * siteX i) * Hmᴴ = siteZ ⟨0, hn⟩ * siteX i := by
          have hs :
              Hm * (siteX ⟨0, hn⟩ * siteX i) * Hmᴴ =
                (Hm * siteX ⟨0, hn⟩ * Hmᴴ) * (Hm * siteX i * Hmᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Hmᴴ Hm, unitary_conjTranspose_mul, Matrix.one_mul]
          rw [hs, hadamardOnZero_conj_siteX, hadamardOnZero_conj_siteX]
          simp only [hi, ↓reduceIte]
        rw [hsplit2]
        let Um : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Gate.ofPerm (fanOutPerm hn)
        have hsplit3 :
            Um * (siteZ ⟨0, hn⟩ * siteX i) * Umᴴ = siteZ ⟨0, hn⟩ * siteX i := by
          have hs :
              Um * (siteZ ⟨0, hn⟩ * siteX i) * Umᴴ =
                (Um * siteZ ⟨0, hn⟩ * Umᴴ) * (Um * siteX i * Umᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Umᴴ Um, unitary_conjTranspose_mul, Matrix.one_mul]
          rw [hs, siteZ_eq_pauliZPow, siteX_eq_pauliXPow, fanOut_conj_pauliZPow,
            fanOut_conj_pauliXPow]
          congr 1
          · congr 1; funext j
            by_cases hj : j = ⟨0, hn⟩
            · subst hj
              simp only [↓reduceIte, Pi.single_eq_same]
              rw [Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
                (by simp), Pi.single_eq_same]
            · simp [hj]
          · congr 1; funext j
            by_cases hj : j = ⟨0, hn⟩
            · simp [hj]
            · simp [hj, Pi.single_eq_of_ne (Ne.symm hi)]
        rw [hsplit3, signVal_false, Complex.ofReal_one, one_smul,
          hermPauliString_eq_smul_pauliString]
        have hyc : yCount (Pi.single i true) (Pi.single ⟨0, hn⟩ true) = 0 := by
          refine yCount_eq_zero_of_disjoint fun q => ?_
          by_cases hq : q = i
          · subst hq; right; simp [Pi.single_eq_of_ne hi]; rfl
          · left; simp [Pi.single_eq_of_ne hq]; rfl
        rw [hyc, pow_zero, one_smul, pauliString, ← siteX_eq_pauliXPow, ← siteZ_eq_pauliZPow]
        exact (siteX_mul_siteZ_comm hi).symm
      have huniq := cliffordConjData_unique (isClifford_inv hC) (x := Pi.single i true) (z := 0)
        (p := (false, Pi.single i true, Pi.single (⟨0, hn⟩ : Fin n) true)) hcalc
      have hz0 : T_inv.xRowZ i ⟨0, hn⟩ = true := by
        have h := congrFun (tableauOfClifford_xRowZ C⁻¹ (isClifford_inv hC) i) ⟨0, hn⟩
        rw [← huniq] at h
        simpa [T_inv, Pi.single_eq_same] using h
      simp [hz0]
  rw [tableauEntry_eq_ite]
  by_cases he : r.1 % 2 = 0
  · simp only [he, ↓reduceIte]; exact hZ_row ⟨r.1 / 2, by omega⟩
  · simp only [he, ↓reduceIte]; exact hX_row ⟨r.1 / 2, by omega⟩

/-- **Formalization-note counterexample to depth `n + 2`** (Introduction `main.tex:56`,
Outlook `main.tex:438`): for every `n ≥ 1`, there exists an `n`-qubit Clifford unitary `C`
(namely `denseWireClifford hn`) whose synthesis circuit `CP_n ++ CP_1` places `2 * n + 2`
two-qubit gates on data qubit `0`, so **every** valid parallel layering of its gates has depth
at least `2 * n + 2 > n + 2`. -/
theorem exists_clifford_twoQubit_depth_gt_n_add_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ (C : unitaryGroup (Fin n → Bool) ℂ) (hC : IsClifford C),
      let T_inv := tableauOfClifford C⁻¹ (isClifford_inv hC)
      wireGateCount (dataWire ⟨0, hn⟩) (cpnCircuit T_inv ++ cp1Circuit n) = 2 * n + 2 ∧
        ∀ LC : List (Circuit (2 * n + n)),
          IsValidLayeredCircuit LC →
          wireGateCount (dataWire ⟨0, hn⟩) LC.flatten =
            wireGateCount (dataWire ⟨0, hn⟩) (cpnCircuit T_inv ++ cp1Circuit n) →
          n + 2 < LC.length := by
  refine ⟨denseWireClifford hn, isClifford_denseWireClifford hn, ?_⟩
  dsimp only
  set T_inv := tableauOfClifford (denseWireClifford hn)⁻¹
    (isClifford_inv (isClifford_denseWireClifford hn))
  have htot : wireGateCount (dataWire ⟨0, hn⟩) (cpnCircuit T_inv ++ cp1Circuit n) = 2 * n + 2 :=
    wireGateCount_cpnCircuit_add_cp1Circuit_of_all_active T_inv ⟨0, hn⟩
      (denseWireClifford_invTableau_nontrivial_on_zero hn)
  refine ⟨htot, fun LC hvalid hcount => ?_⟩
  have hle := wireGateCount_le_depth hvalid (dataWire ⟨0, hn⟩)
  omega

/-! ### Concrete non-degenerate witnesses (`H`, `S`, and 2-qubit Bell Clifford) -/

/-- The 1-qubit Hadamard Clifford unitary `H` (`n = 1`). -/
noncomputable def hadamardClifford1 : unitaryGroup (Fin 1 → Bool) ℂ := Gate.hadamard

theorem isClifford_hadamardClifford1 : IsClifford hadamardClifford1 := by
  have heq : hadamardClifford1 = denseWireClifford (n := 1) le_rfl := by
    have hfo : fanOutPerm (n := 1) le_rfl = 1 := by
      ext x j; fin_cases j; simp [fanOutPerm]
    have hfi : fanInPerm (n := 1) le_rfl = 1 := by
      ext x j; fin_cases j; simp [fanInPerm]
    have hof1 : Gate.ofPerm (1 : Equiv.Perm (Fin 1 → Bool)) = 1 := by
      apply Subtype.ext; ext y x
      simp only [Gate.ofPerm_apply, Equiv.Perm.one_apply, Submonoid.coe_one, Matrix.one_apply]
      by_cases h : y = x <;> simp [h]
    have hH : hadamardOnZero (n := 1) le_rfl = Gate.hadamard := by
      apply Subtype.ext; ext y x
      rw [hadamardOnZero, place_apply]
      have h1 : ∀ j : Fin 1,
          (¬∃ a : Fin 1, wireEmb1 (⟨0, Nat.zero_lt_one⟩ : Fin 1) a = j) → y j = x j :=
        fun j hj => (hj ⟨0, by fin_cases j; simp [wireEmb1_apply]⟩).elim
      simp only [eq_true h1, ↓reduceIte]
      have hy : y ∘ wireEmb1 (⟨0, Nat.zero_lt_one⟩ : Fin 1) = y :=
        funext fun i => by fin_cases i; simp [wireEmb1_apply]
      have hx : x ∘ wireEmb1 (⟨0, Nat.zero_lt_one⟩ : Fin 1) = x :=
        funext fun i => by fin_cases i; simp [wireEmb1_apply]
      rw [hy, hx]
    simp [denseWireClifford, hfo, hfi, hof1, hH, hadamardClifford1]
  rw [heq]
  exact isClifford_denseWireClifford le_rfl

/-- The 1-qubit phase gate `S = diag(1, i)` (`n = 1`), a non-Hermitian Clifford unitary with
`S Z Sᴴ = Z`, `S X Sᴴ = Y`, and `S Y Sᴴ = -X`. -/
noncomputable def phaseSClifford1 : unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨Matrix.diagonal fun x => if x 0 then Complex.I else 1, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases hyx : y = x
    · subst hyx
      cases h : y 0 <;> simp [h]
    · simp [hyx]⟩

theorem isClifford_phaseSClifford1 : IsClifford phaseSClifford1 := by
  refine isClifford_of_conj_generators _ (fun i => ?_) (fun i => ?_)
  · have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    subst hi
    have hZ : (phaseSClifford1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * siteZ (0 : Fin 1) *
        (phaseSClifford1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ = siteZ (0 : Fin 1) := by
      ext y w
      simp only [phaseSClifford1, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, siteZ_eq_pauliZPow, pauliZPow_apply]
      by_cases hyw : y = w
      · subst hyw
        cases hy : y 0
        · simp [hy]
        · simp [hy]; ring_nf; rw [Complex.I_sq]; ring
      · simp [hyw]
    rw [hZ]; exact isPauliOp_siteZ (0 : Fin 1)
  · have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    subst hi
    have hX : (phaseSClifford1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * siteX (0 : Fin 1) *
        (phaseSClifford1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ =
        hermPauliString (Pi.single (0 : Fin 1) true) (Pi.single (0 : Fin 1) true) := by
      ext y w
      simp only [phaseSClifford1, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, siteX_eq_pauliXPow, pauliXPow_apply, hermPauliString_apply_eq_prod,
        Fin.prod_univ_one, Pi.single_eq_same, singlePauli_true_true, pauliY_apply]
      have hnot : y 0 + true = !(y 0) := by cases y 0 <;> rfl
      have hw_iff : (w = y + Pi.single (0 : Fin 1) true) ↔ w 0 = !(y 0) := by
        constructor
        · intro h; rw [← hnot]; simpa [Pi.single_eq_same] using congrFun h 0
        · intro h; funext k; fin_cases k; rw [← hnot] at h; simpa [Pi.single_eq_same] using h
      rw [if_congr hw_iff rfl rfl]
      by_cases hy : y 0 <;> by_cases hw : w 0 <;> simp [hy, hw]
    rw [hX]; exact isPauliOp_hermPauliString _ _

/-- The 2-qubit entangling Bell Clifford unitary `C_Bell = CNOT_{0 → 1} · (H ⊗ I)` (`n = 2`),
whose stabilizer tableau is non-symmetric and non-involutive (`C_Bell ≠ C_Bellᴴ`). -/
noncomputable def bellClifford2 : unitaryGroup (Fin 2 → Bool) ℂ :=
  Gate.ofPerm (fanOutPerm (n := 2) (by decide)) * hadamardOnZero (n := 2) (by decide)

theorem isClifford_bellClifford2 : IsClifford bellClifford2 := by
  have h1 : IsClifford (Gate.ofPerm (fanOutPerm (n := 2) (by decide))) := by
    refine isClifford_of_conj_generators _ (fun i => ?_) (fun i => ?_)
    · rw [siteZ_eq_pauliZPow, fanOut_conj_pauliZPow, ← hermPauliString_zero_left]
      exact isPauliOp_hermPauliString _ _
    · rw [siteX_eq_pauliXPow, fanOut_conj_pauliXPow, ← hermPauliString_zero_right]
      exact isPauliOp_hermPauliString _ _
  have h2 : IsClifford (hadamardOnZero (n := 2) (by decide)) := by
    refine isClifford_of_conj_generators _ (fun i => ?_) (fun i => ?_)
    · rw [hadamardOnZero_conj_siteZ]; split_ifs
      · exact isPauliOp_siteX _
      · exact isPauliOp_siteZ _
    · rw [hadamardOnZero_conj_siteX]; split_ifs
      · exact isPauliOp_siteZ _
      · exact isPauliOp_siteX _
  exact isClifford_mul h1 h2

/-- **Unconditional joint non-vacuity witness**: simultaneously verifies all main theorems of
the formalization on concrete non-trivial 1-qubit (`H`, `S`) and 2-qubit (`C_Bell`) Clifford
unitaries and non-trivial density matrices and unit pure states, with exact tableau inversion,
quantum filter identity, exact synthesis, bipartite gate connectivity, linear-depth pipelined
realization, and the quantitative resource counterexamples. -/
theorem joint_nonvacuity_witness :
    let ψ₂ : Qubits 2 := ket (fun _ => false)
    let ρ₂ := pureState ψ₂
    IsClifford hadamardClifford1 ∧
      IsClifford phaseSClifford1 ∧
      IsClifford bellClifford2 ∧
      IsDensityMatrix ρ₂ ∧
      (tableauOfClifford bellClifford2 isClifford_bellClifford2).binaryMatrix ∈
        Matrix.symplecticGroup (Fin 2) (ZMod 2) ∧
      (tableauOfClifford bellClifford2⁻¹ (isClifford_inv isClifford_bellClifford2)).binaryMatrix =
        symplecticInvBlocks
          (tableauOfClifford bellClifford2 isClifford_bellClifford2).zZ
          (tableauOfClifford bellClifford2 isClifford_bellClifford2).xZ
          (tableauOfClifford bellClifford2 isClifford_bellClifford2).zX
          (tableauOfClifford bellClifford2 isClifford_bellClifford2).xX ∧
      synthesisChannel bellClifford2 ρ₂ =
        (bellClifford2 : Matrix _ _ ℂ) * ρ₂ * (bellClifford2 : Matrix _ _ ℂ)ᴴ ∧
      IsValidLayeredCircuit
        (pipelinedCPnCP1Layers
          (tableauOfClifford bellClifford2⁻¹ (isClifford_inv isClifford_bellClifford2))) ∧
      reindexCircuitMatrix
          (pipelinedCPnCP1Layers
            (tableauOfClifford bellClifford2⁻¹ (isClifford_inv isClifford_bellClifford2))).flatten =
        stageCP1 2 * stageCPn bellClifford2 := by
  intro ψ₂ ρ₂
  have hCPn := stageCPnOfTableau_invTableau bellClifford2 isClifford_bellClifford2
  refine ⟨isClifford_hadamardClifford1, isClifford_phaseSClifford1, isClifford_bellClifford2,
    isDensityMatrix_pureState (norm_ket _),
    tableauOfClifford_binaryMatrix_mem_symplecticGroup bellClifford2 isClifford_bellClifford2,
    tableauOfClifford_inv_binaryMatrix bellClifford2 isClifford_bellClifford2,
    synthesisChannel_eq_conj bellClifford2 ρ₂,
    pipelinedCPnCP1Layers_valid _, ?_⟩
  rw [pipelinedCPnCP1Layers_matrix_eq, hCPn]

end Papers.arxiv_2511_19732
