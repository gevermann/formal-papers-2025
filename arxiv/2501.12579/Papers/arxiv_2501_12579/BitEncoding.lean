module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Fixed-Width Qubit Encodings and Elementary Rotation Gates

This module provides the fixed-width binary encodings and elementary 1- and 2-qubit rotation gates
shared by `UniformSuperposition.lean` and `SubsetState.lean` for Lemma 3 (`lemma:subset_state`,
`main.tex:652-659, 754-900`) of Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`).

## Main definitions

* `elemBits`, `permBits`: qubit counts `⌊log₂ n⌋ + 1` and `n * (⌊log₂ n⌋ + 1)`.
* `encodeNat`, `decodeNat`, `encodeTuple`, `encodePerm`, `lehmerCodes`: fixed-width little-endian
  binary encodings of natural numbers, `n`-tuples, Lehmer codes, and permutations `g ∈ Sₙ`.
* `ryMatrix`, `ryGate`, `hadamardRY`, `ctrlGate`, `place1`, `placeCtrl`: elementary real 1- and
  2-qubit rotation gates on `Cslib.Quantum.Circuit`.

## Main results

* `decodeNat_encodeNat`, `encodeNat_decodeNat`, `encodePerm_injective`.
* `eval_place1_ry_ket_false`, `eval_placeCtrl_ry_ket_off`, `eval_placeCtrl_ry_ket_on`,
  `eval_mapWires_ket`.
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators Matrix
open Cslib.Quantum

/-! ### Part 1: Fixed-width binary encoding of naturals, tuples, and permutations -/

/-- Number of qubits per element of `Fin n`: `⌊log₂ n⌋ + 1`. -/
def elemBits (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- Number of qubits to encode a permutation `g ∈ Sₙ` as `n` little-endian `elemBits n`-bit
integers. -/
def permBits (n : ℕ) : ℕ :=
  n * elemBits n

theorem elemBits_eq (n : ℕ) : elemBits n = Nat.log 2 n + 1 := by rfl

theorem permBits_eq (n : ℕ) : permBits n = n * elemBits n := by rfl

theorem elemBits_pos (n : ℕ) : 0 < elemBits n := by
  rw [elemBits]; omega

theorem lt_two_pow_elemBits (n : ℕ) : n < 2 ^ elemBits n := by
  rw [elemBits]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem elemBits_le_succ (n : ℕ) : elemBits n ≤ n + 1 := by
  rw [elemBits]
  exact Nat.add_le_add_right (Nat.log_le_self 2 n) 1

theorem permBits_le (n : ℕ) : permBits n ≤ n * (n + 1) := by
  rw [permBits]
  exact Nat.mul_le_mul_left n (elemBits_le_succ n)

theorem two_pow_elemBits_le (n : ℕ) : 2 ^ elemBits n ≤ 2 * n + 2 := by
  rw [elemBits, pow_succ]
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  · have h := Nat.pow_log_le_self 2 hn.ne'
    omega

/-- Little-endian `b`-bit binary encoding of a natural number `m`. -/
def encodeNat (b m : ℕ) : Fin b → Bool :=
  fun k => m.testBit k.val

/-- Little-endian decoding of a `b`-bit string to a natural number `< 2 ^ b`. -/
def decodeNat {b : ℕ} (bits : Fin b → Bool) : ℕ :=
  ∑ k : Fin b, if bits k then 2 ^ k.val else 0

theorem encodeNat_apply (b m : ℕ) (k : Fin b) : encodeNat b m k = m.testBit k.val := by rfl

theorem decodeNat_eq_sum {b : ℕ} (bits : Fin b → Bool) :
    decodeNat bits = ∑ k : Fin b, if bits k then 2 ^ k.val else 0 := by rfl

theorem decodeNat_lt {b : ℕ} (bits : Fin b → Bool) : decodeNat bits < 2 ^ b := by
  induction b with
  | zero => simp [decodeNat]
  | succ b ih =>
    rw [decodeNat, Fin.sum_univ_castSucc, pow_succ]
    have h1 : decodeNat (fun k : Fin b => bits k.castSucc) < 2 ^ b := ih _
    dsimp only [decodeNat] at h1
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_last] at * <;> omega

theorem decodeNat_encodeNat {b m : ℕ} (hm : m < 2 ^ b) : decodeNat (encodeNat b m) = m := by
  induction b generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [decodeNat, show m = 0 by omega]
  | succ b ih =>
    rw [decodeNat, Fin.sum_univ_succ]
    have hdiv : m / 2 < 2 ^ b := by
      rw [pow_succ'] at hm; omega
    have hlow :
        (∑ k : Fin b, if encodeNat (b + 1) m k.succ then 2 ^ k.succ.val else 0) =
          2 * decodeNat (encodeNat b (m / 2)) := by
      rw [decodeNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [encodeNat, Fin.val_succ, Nat.testBit_succ, pow_succ']
      by_cases h : (m / 2).testBit k.val = true <;> simp [h]
    rw [hlow, ih hdiv]
    simp only [encodeNat, Fin.val_zero, Nat.testBit_zero, pow_zero]
    by_cases hmod : m % 2 = 1
    · simp [hmod]; omega
    · have h0 : m % 2 = 0 := by omega
      simp [h0]; omega

theorem testBit_decodeNat {b : ℕ} (bits : Fin b → Bool) (j : ℕ) :
    (decodeNat bits).testBit j = if h : j < b then bits ⟨j, h⟩ else false := by
  induction b generalizing j with
  | zero =>
    simp [decodeNat]
  | succ b ih =>
    have hsplit : decodeNat bits = (if bits 0 then 1 else 0) +
        2 * decodeNat (fun k : Fin b => bits k.succ) := by
      rw [decodeNat, Fin.sum_univ_succ, decodeNat, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [mul_comm]
    rw [hsplit]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceDIte]
      cases h0 : bits 0 <;> simp [Fin.zero_eta, h0]
    | succ j' =>
      rw [Nat.testBit_succ]
      have hdiv : ((if bits 0 then 1 else 0) + 2 * decodeNat (fun k : Fin b => bits k.succ)) / 2 =
          decodeNat (fun k : Fin b => bits k.succ) := by
        split_ifs <;> omega
      rw [hdiv, ih]
      by_cases hj : j' < b
      · have hj' : j' + 1 < b + 1 := by omega
        simp [hj, hj']
      · have hj' : ¬(j' + 1 < b + 1) := by omega
        simp [hj, hj']

theorem encodeNat_decodeNat {b : ℕ} (bits : Fin b → Bool) :
    encodeNat b (decodeNat bits) = bits := by
  funext k
  rw [encodeNat, testBit_decodeNat, dite_eq_left k.isLt]

theorem encodeNat_zero (b : ℕ) : encodeNat b 0 = fun _ => false := by
  funext k; simp [encodeNat]

theorem decodeNat_zero (b : ℕ) : decodeNat (fun _ : Fin b => false) = 0 := by
  simp [decodeNat]

/-- Canonical `permBits n`-qubit little-endian encoding of a tuple `f : Fin n → ℕ`. -/
def encodeTuple (n : ℕ) (f : Fin n → ℕ) : Fin (permBits n) → Bool :=
  fun p =>
    let b := elemBits n
    have hb : 0 < b := elemBits_pos n
    have hi : p.val / b < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact p.isLt)
    (f ⟨p.val / b, hi⟩).testBit (p.val % b)

/-- Canonical `permBits n`-qubit encoding of a permutation `g ∈ Sₙ`: the `i`-th block of
`elemBits n` qubits stores `(g i).val` in little-endian binary. -/
def encodePerm {n : ℕ} (g : Equiv.Perm (Fin n)) : Fin (permBits n) → Bool :=
  encodeTuple n (fun i => (g i).val)

theorem encodeTuple_apply_block (n : ℕ) (f : Fin n → ℕ) (i : Fin n) (k : Fin (elemBits n)) :
    encodeTuple n f ⟨i.val * elemBits n + k.val, by
      have hk := k.isLt; have hi := i.isLt
      have : (i.val + 1) * elemBits n ≤ n * elemBits n := Nat.mul_le_mul_right _ hi
      rw [permBits]; nlinarith⟩ = (f i).testBit k.val := by
  simp only [encodeTuple]
  have hb : 0 < elemBits n := elemBits_pos n
  have hdiv : (i.val * elemBits n + k.val) / elemBits n = i.val := by
    rw [mul_comm i.val (elemBits n), Nat.mul_add_div hb, Nat.div_eq_of_lt k.isLt, add_zero]
  have hmod : (i.val * elemBits n + k.val) % elemBits n = k.val := by
    rw [mul_comm i.val (elemBits n), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  have hfin : (⟨(i.val * elemBits n + k.val) / elemBits n,
      Nat.div_lt_of_lt_mul (by
        have hk := k.isLt; have hi := i.isLt
        have : (i.val + 1) * elemBits n ≤ n * elemBits n := Nat.mul_le_mul_right _ hi
        nlinarith)⟩ : Fin n) = i := Fin.ext hdiv
  rw [hfin, hmod]

theorem encodePerm_apply_block {n : ℕ} (g : Equiv.Perm (Fin n)) (i : Fin n)
    (k : Fin (elemBits n)) :
    encodePerm g ⟨i.val * elemBits n + k.val, by
      have hk := k.isLt; have hi := i.isLt
      have : (i.val + 1) * elemBits n ≤ n * elemBits n := Nat.mul_le_mul_right _ hi
      rw [permBits]; nlinarith⟩ = (g i).val.testBit k.val :=
  encodeTuple_apply_block n (fun j => (g j).val) i k

theorem encodePerm_injective (n : ℕ) : Function.Injective (encodePerm (n := n)) := by
  intro g₁ g₂ hEq
  ext i
  have hbits : encodeNat (elemBits n) (g₁ i).val = encodeNat (elemBits n) (g₂ i).val := by
    funext k
    have h1 := congrFun hEq ⟨i.val * elemBits n + k.val, by
      have hk := k.isLt; have hi := i.isLt
      have : (i.val + 1) * elemBits n ≤ n * elemBits n := Nat.mul_le_mul_right _ hi
      rw [permBits]; nlinarith⟩
    rw [encodePerm_apply_block, encodePerm_apply_block] at h1
    exact h1
  have hlt1 : (g₁ i).val < 2 ^ elemBits n := lt_trans (g₁ i).isLt (lt_two_pow_elemBits n)
  have hlt2 : (g₂ i).val < 2 ^ elemBits n := lt_trans (g₂ i).isLt (lt_two_pow_elemBits n)
  have hdec := congrArg decodeNat hbits
  rw [decodeNat_encodeNat hlt1, decodeNat_encodeNat hlt2] at hdec
  exact hdec

/-- The finite set of Lehmer codes `c : Fin n → ℕ` with `c i < n - i.val`
(`|lehmerCodes n| = n!`). -/
def lehmerCodes (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => Finset.range (n - i.val)

theorem encodeTuple_apply (n : ℕ) (f : Fin n → ℕ) (p : Fin (permBits n)) :
    encodeTuple n f p =
      (f ⟨p.val / elemBits n,
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact p.isLt)⟩).testBit (p.val % elemBits n) := by
  rfl

theorem encodeTuple_zero (n : ℕ) : encodeTuple n (fun _ => 0) = fun _ => false := by
  funext p; simp [encodeTuple]

theorem mem_lehmerCodes_iff {n : ℕ} {c : Fin n → ℕ} :
    c ∈ lehmerCodes n ↔ ∀ i : Fin n, c i < n - i.val := by
  simp [lehmerCodes]

/-! ### Part 2: Elementary 1- and 2-qubit rotation gates -/

/-- Real 1-qubit rotation gate mapping `|0⟩ ↦ a|0⟩ + b|1⟩` and `|1⟩ ↦ -b|0⟩ + a|1⟩`. -/
noncomputable def ryMatrix (a b : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun y x =>
    match y 0, x 0 with
    | false, false => (a : ℂ)
    | true, false => (b : ℂ)
    | false, true => -(b : ℂ)
    | true, true => (a : ℂ)

private theorem ryMatrix_mem_unitaryGroup {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ryMatrix a b ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ z : Fin 1 → Bool, f z = f (fun _ => false) + f (fun _ => true) := by
    intro f
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hz : z 0
      · exact Or.inl (funext fun i => by rw [Fin.eq_zero i]; exact hz)
      · exact Or.inr (funext fun i => by rw [Fin.eq_zero i]; exact hz)
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
      have := congrFun h 0; simp at this
    rw [huniv, Finset.sum_pair hne]
  rw [hsum]
  have hcs : ((a : ℂ) * (a : ℂ) + (b : ℂ) * (b : ℂ)) = 1 := by
    have : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
    linear_combination this
  have hy_eq : y = fun _ => y 0 := funext fun i => by rw [Fin.eq_zero i]
  have hx_eq : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
  cases hy : y 0 <;> cases hx : x 0
  · have hxy : y = x := by rw [hy_eq, hx_eq, hy, hx]
    simp [ryMatrix, hx, hxy, hcs]
  · have hxy : y ≠ x := fun heq => by have := congrFun heq 0; simp [hy, hx] at this
    simp [ryMatrix, hy, hx, hxy]
    ring
  · have hxy : y ≠ x := fun heq => by have := congrFun heq 0; simp [hy, hx] at this
    simp [ryMatrix, hy, hx, hxy]
    ring
  · have hxy : y = x := by rw [hy_eq, hx_eq, hy, hx]
    simp [ryMatrix, hx, hxy]
    linear_combination hcs

/-- Unitary 1-qubit rotation gate `R_y` with amplitudes `(a, b)` satisfying `a^2 + b^2 = 1`. -/
noncomputable def ryGate (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Gate 1 :=
  ⟨ryMatrix a b, ryMatrix_mem_unitaryGroup h⟩

/-- 1-qubit gate `R_y(π/2)` mapping `|0⟩ ↦ (|0⟩ + |1⟩) / √2`. -/
noncomputable def hadamardRY : Gate 1 :=
  ryGate (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ (by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)

/-- Controlled 2-qubit gate applying `U` on wire 1 when wire 0 equals `ctrlVal`. -/
noncomputable def ctrlGate (ctrlVal : Bool) (U : Gate 1) : Gate 2 :=
  ⟨Matrix.of fun y x =>
    if y 0 = x 0 then
      if x 0 = ctrlVal then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 1) (fun _ => x 1)
      else if y 1 = x 1 then 1 else 0
    else 0,
  by
    rw [Matrix.mem_unitaryGroup_iff']
    have hU : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ *
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : (Fin 2 → Bool) ≃ Bool × (Fin 1 → Bool) :=
      { toFun := fun z => (z 0, fun _ => z 1)
        invFun := fun p i => if i = 0 then p.1 else p.2 0
        left_inv := fun z => funext fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨b, v⟩ => Prod.ext rfl (funext fun i => by rw [Fin.eq_zero i]; rfl) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ b : Bool,
        (∑ v : Fin 1 → Bool,
          (star (Matrix.of fun y x =>
            if y 0 = x 0 then
              if x 0 = ctrlVal then
                (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 1) (fun _ => x 1)
              else if y 1 = x 1 then 1 else 0
            else 0)) y (e.symm (b, v)) *
          (Matrix.of fun y x =>
            if y 0 = x 0 then
              if x 0 = ctrlVal then
                (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 1) (fun _ => x 1)
              else if y 1 = x 1 then 1 else 0
            else 0) (e.symm (b, v)) x) =
        if b = y 0 ∧ b = x 0 then (if y 1 = x 1 then 1 else 0) else 0 := by
      intro b
      by_cases hb : b = y 0 ∧ b = x 0
      · rcases hb with ⟨hby, hbx⟩
        rw [ite_eq_left ⟨hby, hbx⟩]
        by_cases hcv : b = ctrlVal
        · have h1 := congrFun (congrFun hU (fun _ => y 1)) (fun _ => x 1)
          rw [Matrix.mul_apply, Matrix.one_apply] at h1
          have heq1 : ((fun _ : Fin 1 => y 1) = (fun _ : Fin 1 => x 1)) ↔ y 1 = x 1 :=
            ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
          simp only [heq1] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Fin.eq_zero i]
          simp [e, Matrix.conjTranspose_apply, ← hby, ← hbx, hcv, hv]
        · rw [Finset.sum_eq_single (fun _ => y 1)]
          · simp [e, ← hby, ← hbx, hcv]
          · intro v _ hne
            have hv0 : v 0 ≠ y 1 := fun h => hne (funext fun i => by rw [Fin.eq_zero i]; exact h)
            simp [e, ← hby, ← hbx, hcv, hv0]
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hb]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hby : b = y 0
        · have hbx : b ≠ x 0 := fun h => hb ⟨hby, h⟩
          simp [e, hbx]
        · simp [e, hby]
    simp_rw [hinner]
    by_cases h0 : y 0 = x 0
    · rw [Finset.sum_eq_single (y 0)]
      · simp only [h0, and_self, ↓reduceIte]
        have heq : y = x ↔ y 1 = x 1 :=
          ⟨fun h => congrFun h 1, fun h1 => funext fun i => by fin_cases i <;> [exact h0; exact h1]⟩
        simp [heq]
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : y ≠ x := fun h => h0 (congrFun h 0)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ¬(b = y 0 ∧ b = x 0) := fun ⟨h1, h2⟩ => h0 (h1.symm.trans h2)
      simp [this]⟩

private def wire1 {m : ℕ} (t : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ => t, fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]⟩

private def wire2 {m : ℕ} (c t : Fin m) (hne : c ≠ t) : Fin 2 ↪ Fin m :=
  ⟨fun i => if i = 0 then c else t, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem wire1_apply {m : ℕ} (t : Fin m) (i : Fin 1) : wire1 t i = t := rfl

private theorem wire2_apply {m : ℕ} (c t : Fin m) (hne : c ≠ t) (i : Fin 2) :
    wire2 c t hne i = if i = 0 then c else t := rfl

private theorem wire2_zero {m : ℕ} (c t : Fin m) (hne : c ≠ t) : wire2 c t hne 0 = c := rfl

private theorem wire2_one {m : ℕ} (c t : Fin m) (hne : c ≠ t) : wire2 c t hne 1 = t := rfl

/-- Place a 1-qubit gate `U` on wire `t : Fin m`. -/
noncomputable def place1 {m : ℕ} (t : Fin m) (U : Gate 1) : PlacedGate m :=
  ⟨1, U, wire1 t⟩

/-- Place a 2-qubit controlled gate (`ctrlVal`, `U`) on distinct wires `c, t : Fin m`. -/
noncomputable def placeCtrl {m : ℕ} (c t : Fin m) (hne : c ≠ t) (ctrlVal : Bool) (U : Gate 1) :
    PlacedGate m :=
  ⟨2, ctrlGate ctrlVal U, wire2 c t hne⟩

theorem place1_arity {m : ℕ} (t : Fin m) (U : Gate 1) : (place1 t U).arity = 1 := by rfl

theorem placeCtrl_arity {m : ℕ} (c t : Fin m) (hne : c ≠ t) (ctrlVal : Bool) (U : Gate 1) :
    (placeCtrl c t hne ctrlVal U).arity = 2 := by rfl

theorem eval_place1_ry_ket_false {m : ℕ} (t : Fin m) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1)
    (x : Fin m → Bool) (hx : x t = false) :
    (place1 t (ryGate a b h)).eval (ket x) =
      (a : ℂ) • ket (Function.update x t false) + (b : ℂ) • ket (Function.update x t true) := by
  ext y
  dsimp only [place1]
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [wire1_apply, Function.comp_apply, ryGate, ryMatrix, Matrix.of_apply,
    WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket,
    EuclideanSpace.single, PiLp.single_apply]
  have hagree : (∀ j, (¬∃ _ : Fin 1, t = j) → y j = x j) ↔ ∀ j, j ≠ t → y j = x j := by
    constructor
    · intro hf j hj; exact hf j (fun ⟨_, h⟩ => hj h.symm)
    · intro hf j hj; exact hf j (fun h => hj ⟨0, h.symm⟩)
  simp only [hagree]
  by_cases ha : ∀ j, j ≠ t → y j = x j
  · rw [ite_eq_left ha, hx]
    cases hy : y t
    · have hy0 : y = Function.update x t false := funext fun j => by
        by_cases hj : j = t
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]; exact ha j hj
      have hy1 : y ≠ Function.update x t true := fun heq => by
        have := congrFun heq t; simp [hy] at this
      rw [ite_eq_left hy0, ite_eq_right hy1]; ring
    · have hy1 : y = Function.update x t true := funext fun j => by
        by_cases hj : j = t
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]; exact ha j hj
      have hy0 : y ≠ Function.update x t false := fun heq => by
        have := congrFun heq t; simp [hy] at this
      rw [ite_eq_right hy0, ite_eq_left hy1]; ring
  · rw [ite_eq_right ha]
    have hne0 : y ≠ Function.update x t false := fun heq => ha fun j hj => by
      rw [heq, Function.update_of_ne hj]
    have hne1 : y ≠ Function.update x t true := fun heq => ha fun j hj => by
      rw [heq, Function.update_of_ne hj]
    simp [hne0, hne1]

theorem eval_placeCtrl_ry_ket_off {m : ℕ} (c t : Fin m) (hne : c ≠ t) (ctrlVal : Bool)
    (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (x : Fin m → Bool) (hc : x c ≠ ctrlVal) :
    (placeCtrl c t hne ctrlVal (ryGate a b h)).eval (ket x) = ket x := by
  ext y
  dsimp only [placeCtrl]
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [Function.comp_apply, ctrlGate, Matrix.of_apply, Fin.isValue, wire2_zero, wire2_one,
    ket, EuclideanSpace.single, PiLp.single_apply]
  by_cases hxy : y = x
  · subst hxy
    simp [hc]
  · simp only [hxy, ↓reduceIte, hc]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, wire2 c t hne i = j) → y j = x j
    · rw [ite_eq_left h1]
      by_cases h2 : y c = x c
      · by_cases h4 : y t = x t
        · exfalso; apply hxy; funext j
          by_cases hjc : j = c
          · subst hjc; exact h2
          · by_cases hjt : j = t
            · subst hjt; exact h4
            · exact h1 j (fun ⟨i, hi⟩ => by rw [wire2_apply] at hi; fin_cases i <;> simp_all)
        · simp [h2, h4]
      · simp [h2]
    · rw [ite_eq_right h1]

theorem eval_placeCtrl_ry_ket_on {m : ℕ} (c t : Fin m) (hne : c ≠ t) (ctrlVal : Bool)
    (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (x : Fin m → Bool) (hc : x c = ctrlVal) (ht : x t = false) :
    (placeCtrl c t hne ctrlVal (ryGate a b h)).eval (ket x) =
      (a : ℂ) • ket (Function.update x t false) + (b : ℂ) • ket (Function.update x t true) := by
  ext y
  dsimp only [placeCtrl]
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [Function.comp_apply, ctrlGate, ryGate, ryMatrix, Matrix.of_apply, Fin.isValue,
    wire2_zero, wire2_one, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket, EuclideanSpace.single, PiLp.single_apply]
  have hcond :
      (∀ j, (¬∃ i : Fin 2, wire2 c t hne i = j) → y j = x j) ∧ y c = x c ↔
        ∀ j, j ≠ t → y j = x j := by
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjc : j = c
      · subst hjc; exact h2
      · exact h1 j (fun ⟨i, hi⟩ => by rw [wire2_apply] at hi; fin_cases i <;> simp_all)
    · intro h1
      exact ⟨fun j hj => h1 j (fun hjt => hj ⟨1, by rw [wire2_one]; exact hjt.symm⟩), h1 c hne⟩
  by_cases ha : ∀ j, j ≠ t → y j = x j
  · have ⟨h1, h2⟩ := hcond.mpr ha
    rw [ite_eq_left h1]
    simp only [h2, hc, ↓reduceIte, ht]
    cases hy : y t
    · have hy0 : y = Function.update x t false := funext fun j => by
        by_cases hj : j = t
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]; exact ha j hj
      have hy1 : y ≠ Function.update x t true := fun heq => by
        have := congrFun heq t; simp [hy] at this
      rw [ite_eq_left hy0, ite_eq_right hy1]; ring
    · have hy1 : y = Function.update x t true := funext fun j => by
        by_cases hj : j = t
        · subst hj; simp [hy]
        · rw [Function.update_of_ne hj]; exact ha j hj
      have hy0 : y ≠ Function.update x t false := fun heq => by
        have := congrFun heq t; simp [hy] at this
      rw [ite_eq_right hy0, ite_eq_left hy1]; ring
  · have hne0 : y ≠ Function.update x t false := fun heq => ha fun j hj => by
      rw [heq, Function.update_of_ne hj]
    have hne1 : y ≠ Function.update x t true := fun heq => ha fun j hj => by
      rw [heq, Function.update_of_ne hj]
    simp only [hne0, hne1, ↓reduceIte, mul_zero, add_zero]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, wire2 c t hne i = j) → y j = x j
    · rw [ite_eq_left h1]
      have h2 : y c ≠ x c := fun h2 => ha (hcond.mp ⟨h1, h2⟩)
      simp [h2]
    · rw [ite_eq_right h1]

theorem eval_place1_hadamardRY_ket_false {m : ℕ} (t : Fin m) (x : Fin m → Bool) (hx : x t = false) :
    (place1 t hadamardRY).eval (ket x) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (ket (Function.update x t false) + ket (Function.update x t true)) := by
  rw [hadamardRY, eval_place1_ry_ket_false t _ _ _ x hx, Complex.ofReal_inv, smul_add]

theorem eval_placeCtrl_hadamardRY_ket_off {m : ℕ} (c t : Fin m) (hne : c ≠ t) (ctrlVal : Bool)
    (x : Fin m → Bool) (hc : x c ≠ ctrlVal) :
    (placeCtrl c t hne ctrlVal hadamardRY).eval (ket x) = ket x := by
  rw [hadamardRY, eval_placeCtrl_ry_ket_off c t hne ctrlVal _ _ _ x hc]

theorem eval_placeCtrl_hadamardRY_ket_on {m : ℕ} (c t : Fin m) (hne : c ≠ t) (ctrlVal : Bool)
    (x : Fin m → Bool) (hc : x c = ctrlVal) (ht : x t = false) :
    (placeCtrl c t hne ctrlVal hadamardRY).eval (ket x) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (ket (Function.update x t false) + ket (Function.update x t true)) := by
  rw [hadamardRY, eval_placeCtrl_ry_ket_on c t hne ctrlVal _ _ _ x hc ht,
    Complex.ofReal_inv, smul_add]

/-- Action of a wire-mapped circuit `Circuit.mapWires e C` on any computational basis state
`ket x`. -/
theorem eval_mapWires_ket {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) (x : Fin N → Bool) :
    Circuit.eval (Circuit.mapWires e C) (ket x) =
      ∑ z : Fin m → Bool, (Circuit.eval C (ket (x ∘ e))).ofLp z • ket (glue e z x) := by
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hket : ∀ z : Fin m → Bool, (ket (glue e z x)).ofLp y = if y = glue e z x then 1 else 0 :=
    fun z => by simp [ket, EuclideanSpace.single, PiLp.single_apply]
  simp_rw [hket, mul_ite, mul_one, mul_zero]
  split_ifs with hagree
  · rw [Finset.sum_eq_single (y ∘ e)]
    · rw [ite_eq_left (glue_comp_of_agreeOff hagree).symm, Circuit.eval_ket_apply]
    · intro z _ hzne
      exact ite_eq_right fun hy => hzne (by rw [hy, glue_comp])
    · intro h; exact absurd (Finset.mem_univ _) h
  · symm
    refine Finset.sum_eq_zero fun z _ => ite_eq_right fun hy => hagree ?_
    rw [hy]; exact agreeOff_glue e z x

end Papers.arxiv_2501_12579
