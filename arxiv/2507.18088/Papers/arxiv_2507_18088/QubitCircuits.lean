module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekang Kwon, Jeong San Kim, "An
   Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem",
   arXiv:2507.18088, https://arxiv.org/abs/2507.18088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2507_18088.InitFreeAHSP
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete 1- and 2-Qubit Quantum Circuits for `F_G` and `S_z`

This module constructs explicit 1- and 2-qubit quantum circuits in `Cslib.Quantum.Circuit`
(`CslibFrontier.Computability.Circuit.Quantum.Basic`) realizing:

1. The `n`-qubit Quantum Fourier Transform `qftCircuit n` over `ℤ_{2^n}` (Nielsen–Chuang §5.1)
   using only 1-qubit Hadamard gates, 2-qubit controlled-phase gates (`Gate.controlled`), and
   2-qubit SWAP gates, proving exact unitary equality to `Cslib.Quantum.qft (2 ^ n)`
   (`qftCircuit_matrix_eq`) and gate count `(qftCircuit n).length ≤ n ^ 2 + n`.
2. The `n`-qubit diagonal character-phase circuit `phaseDiagCircuit n z` (`n` single-qubit phase
   gates) and the `n`-qubit initialization-free operator `unitarySCircuit n z`
   (`phaseDiagCircuit n z ++ qftCircuit n ++ qftCircuit n`, realizing `S_z = F_{2^n}^2 D_z`),
   proving exact unitary equality to `unitaryS` (`unitarySCircuit_matrix_eq`) and gate count
   `(unitarySCircuit n z).length ≤ 2 * n ^ 2 + 3 * n`.
3. Product-group circuits `abelianQftCircuit ns` and `abelianUnitarySCircuit ms z` for any finite
   abelian 2-group `G = ⨁_{j=1}^k ℤ_{2^{n_j}}`, proving exact unitary equality to `abelianQFT` and
   `unitaryS` with total 1- and 2-qubit gate counts `≤ (Nat.log 2 |G|) ^ 2 + Nat.log 2 |G|` and
   `≤ 2 * (Nat.log 2 |Y|) ^ 2 + 3 * Nat.log 2 |Y|`.
-/

public section

namespace Papers.arxiv_2507_18088

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Binary Encoding `(Fin n → Bool) ≃ ZMod (2 ^ n)` -/

/-- MSB-first binary value of an `n`-bit string `x : Fin n → Bool`:
`bitVal n x = ∑_{i=0}^{n-1} x_i · 2^{n - 1 - i}`. -/
def bitVal (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0

/-- Every `n`-bit string encodes a natural number `< 2 ^ n`. -/
theorem bitVal_lt (n : ℕ) (x : Fin n → Bool) : bitVal n x < 2 ^ n := by
  have hsum : (∑ i : Fin n, 2 ^ (n - 1 - i.val)) = 2 ^ n - 1 := by
    clear x
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast :
          (∑ i : Fin m, 2 ^ (m + 1 - 1 - (i.castSucc : Fin (m + 1)).val)) =
            2 * ∑ i : Fin m, 2 ^ (m - 1 - i.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
        rw [Fin.val_castSucc, hidx, pow_succ']
      rw [hcast, ih]
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      omega
  have hle : bitVal n x ≤ ∑ i : Fin n, 2 ^ (n - 1 - i.val) := by
    unfold bitVal
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact le_refl _
    · exact Nat.zero_le _
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  omega

/-- MSB-first `n`-bit binary representation of `m : ℕ`. -/
def bitsOfNat (n m : ℕ) : Fin n → Bool :=
  fun i ↦ Nat.testBit m (n - 1 - i.val)

/-- `bitVal` is a left inverse to `bitsOfNat` on `{m | m < 2 ^ n}`. -/
theorem bitVal_bitsOfNat (n m : ℕ) (hm : m < 2 ^ n) : bitVal n (bitsOfNat n m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [bitVal]
    omega
  | succ k ih =>
    unfold bitVal bitsOfNat
    rw [Fin.sum_univ_castSucc]
    have hdiv : m / 2 < 2 ^ k := by
      rw [pow_succ'] at hm
      omega
    have hprefix :
        (∑ i : Fin k,
          if Nat.testBit m (k + 1 - 1 - (i.castSucc : Fin (k + 1)).val) then
            2 ^ (k + 1 - 1 - (i.castSucc : Fin (k + 1)).val)
          else 0) =
        2 * bitVal k (bitsOfNat k (m / 2)) := by
      unfold bitVal bitsOfNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by omega
      rw [Fin.val_castSucc, hidx, Nat.testBit_succ, pow_succ']
      split_ifs <;> simp
    rw [hprefix, ih (m / 2) hdiv]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.testBit_zero]
    by_cases hodd : m % 2 = 1
    · have hmod : decide (m % 2 = 1) = true := decide_eq_true hodd
      simp only [hmod, ite_true]
      omega
    · have heven : m % 2 = 0 := by omega
      have hmod : decide (m % 2 = 1) = false := decide_eq_false hodd
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega

/-- `bitsOfNat` is a left inverse to `bitVal`. -/
theorem bitsOfNat_bitVal (n : ℕ) (x : Fin n → Bool) : bitsOfNat n (bitVal n x) = x := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ k ih =>
    let x' : Fin k → Bool := fun i ↦ x i.castSucc
    have hsplit : bitVal (k + 1) x = 2 * bitVal k x' + if x (Fin.last k) then 1 else 0 := by
      unfold bitVal
      rw [Fin.sum_univ_castSucc]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx : k + 1 - 1 - i.val = (k - 1 - i.val) + 1 := by omega
        rw [Fin.val_castSucc, hidx, pow_succ']
        split_ifs <;> simp
      · simp
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · unfold bitsOfNat
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero, hsplit]
      cases hlast : x (Fin.last k) <;> simp
    · unfold bitsOfNat
      have hidx : k + 1 - 1 - (j.castSucc : Fin (k + 1)).val = (k - 1 - j.val) + 1 := by
        rw [Fin.val_castSucc]; omega
      rw [hidx, Nat.testBit_succ, hsplit]
      have hdiv : (2 * bitVal k x' + if x (Fin.last k) then 1 else 0) / 2 = bitVal k x' := by
        cases x (Fin.last k) <;> dsimp <;> omega
      rw [hdiv]
      exact congrFun (ih x') j

/-- Canonical bijection `(Fin n → Bool) ≃ ZMod (2 ^ n)` via MSB-first binary encoding. -/
def bitEquivZMod (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) where
  toFun x := (bitVal n x : ZMod (2 ^ n))
  invFun a := bitsOfNat n a.val
  left_inv x := by
    dsimp only
    have hlt : bitVal n x < 2 ^ n := bitVal_lt n x
    rw [ZMod.val_natCast_of_lt hlt, bitsOfNat_bitVal]
  right_inv a := by
    dsimp only
    rw [bitVal_bitsOfNat n a.val (ZMod.val_lt a), ZMod.natCast_zmod_val]

/-- The canonical representative `(bitEquivZMod n x).val` equals `bitVal n x`. -/
@[simp]
theorem val_bitEquivZMod (n : ℕ) (x : Fin n → Bool) :
    (bitEquivZMod n x).val = bitVal n x :=
  ZMod.val_natCast_of_lt (bitVal_lt n x)

/-! ### Elementary 1- and 2-Qubit Gates -/

/-- Single-qubit phase gate `R(θ) = diag(1, e^{iθ})`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0, by
    have hnorm : Complex.exp (Complex.I * θ) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.exp (Complex.I * θ) else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.exp (Complex.I * θ) else 1) else 0) *
            star (if x 0 = b then
              (if b then Complex.exp (Complex.I * θ) else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [hnorm]⟩

/-- Entries of `phaseGate θ`. -/
@[simp]
theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  rfl

/-- Two-qubit controlled phase gate `c-R_d` applying `exp(2πi / 2^d)` to `|1, 1⟩`. -/
noncomputable def ctrlPhaseGate (d : ℕ) : Gate 2 :=
  Gate.controlled (phaseGate (2 * π / (2 ^ d : ℝ)))

/-- Two-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ if i = 0 then x 1 else x 0) fun x ↦ by
    funext i
    fin_cases i <;> rfl

/-- Single-wire embedding `Fin 1 ↪ Fin n`. -/
def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Application lemma for `wire1`. -/
@[simp]
theorem wire1_apply {n : ℕ} (i : Fin n) (a : Fin 1) : wire1 i a = i := by
  rfl

/-- Two-wire embedding `Fin 2 ↪ Fin n` for distinct wires `i ≠ j`. -/
def wire2 {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun a ↦ if a = 0 then i else j, fun a b h ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hij
    · exact absurd h.symm hij
    · rfl⟩

/-- First wire of `wire2`. -/
@[simp]
theorem wire2_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : wire2 hij 0 = i := by
  rfl

/-- Second wire of `wire2`. -/
@[simp]
theorem wire2_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) : wire2 hij 1 = j := by
  rfl

/-- Action of a placed `phaseGate θ` on any `n`-qubit state `ψ`. -/
theorem eval_phaseGate {n : ℕ} (i : Fin n) (θ : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk 1 (phaseGate θ) (wire1 i)).eval ψ).ofLp y =
      (if y i then Complex.exp (Complex.I * θ) else 1) * ψ.ofLp y := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [PlacedGate.matrix_apply, ite_eq_left (fun _ _ ↦ rfl), phaseGate_apply]
    simp only [Function.comp_apply, wire1_apply, ite_true]
  · intro x _ hxy
    rw [PlacedGate.matrix_apply]
    split_ifs with hoff
    · rw [phaseGate_apply]
      have hne : y i ≠ x i := by
        intro heq
        apply hxy
        funext j
        by_cases hj : j = i
        · subst hj; exact heq.symm
        · exact (hoff j fun ⟨a, ha⟩ ↦ hj ha.symm).symm
      simp only [Function.comp_apply, wire1_apply, ite_eq_right hne, zero_mul]
    · exact zero_mul _
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Action of a placed `ctrlPhaseGate d` on any `n`-qubit state `ψ`. -/
theorem eval_ctrlPhaseGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) (d : ℕ) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((PlacedGate.mk 2 (ctrlPhaseGate d) (wire2 hij)).eval ψ).ofLp y =
      (if y i && y j then Complex.exp (Complex.I * (2 * π / (2 ^ d : ℝ))) else 1) * ψ.ofLp y := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [PlacedGate.matrix_apply, ite_eq_left (fun _ _ ↦ rfl), ctrlPhaseGate, Gate.controlled_apply,
      phaseGate_apply]
    simp only [Function.comp_apply, wire2_zero, wire2_one, ite_true]
    cases y i <;> cases y j <;> simp
  · intro x _ hxy
    rw [PlacedGate.matrix_apply]
    split_ifs with hoff
    · rw [ctrlPhaseGate, Gate.controlled_apply, phaseGate_apply]
      simp only [Function.comp_apply, wire2_zero, wire2_one]
      have hdiff : y i ≠ x i ∨ y j ≠ x j := by
        by_contra hboth
        push Not at hboth
        apply hxy
        funext w
        by_cases hwi : w = i
        · subst hwi; exact hboth.1.symm
        · by_cases hwj : w = j
          · subst hwj; exact hboth.2.symm
          · exact (hoff w fun ⟨a, ha⟩ ↦ by
              fin_cases a
              · exact hwi (by simpa using ha.symm)
              · exact hwj (by simpa using ha.symm)).symm
      rcases hdiff with hi | hj
      · rw [ite_eq_right hi, zero_mul]
      · cases hx : x i
        · simp [hj]
        · simp [hj]
    · exact zero_mul _
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Action of a placed `Gate.hadamard` on wire `i` of any `n`-qubit state `ψ`. -/
theorem eval_hadamard {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y i true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hsupp : ∀ x : Fin n → Bool,
      x ≠ Function.update y i false → x ≠ Function.update y i true →
        ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x = 0 := by
    intro x hxf hxt
    rw [PlacedGate.matrix_apply]
    have hnotoff : ¬∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = x j := by
      intro hoff
      cases hx : x i
      · apply hxf
        funext j
        by_cases hj : j = i
        · subst hj; simp [hx]
        · rw [Function.update_of_ne hj]
          exact (hoff j fun ⟨a, ha⟩ ↦ hj ha.symm).symm
      · apply hxt
        funext j
        by_cases hj : j = i
        · subst hj; simp [hx]
        · rw [Function.update_of_ne hj]
          exact (hoff j fun ⟨a, ha⟩ ↦ hj ha.symm).symm
    rw [ite_eq_right hnotoff, zero_mul]
  have hne_ft : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congrFun h i
    simp at this
  have hsum :
      (∑ x : Fin n → Bool,
        ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x) =
      ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y
          (Function.update y i false) * ψ.ofLp (Function.update y i false) +
      ((PlacedGate.mk 1 Gate.hadamard (wire1 i)).matrix : Matrix _ _ ℂ) y
          (Function.update y i true) * ψ.ofLp (Function.update y i true) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      ({Function.update y i false, Function.update y i true} : Finset (Fin n → Bool)))]
    · rw [Finset.sum_pair hne_ft]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hsupp x hx.1 hx.2
  rw [hsum, PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  have hoff_f : ∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = Function.update y i false j := by
    intro j hj
    have hji : j ≠ i := fun heq ↦ hj ⟨0, heq.symm⟩
    rw [Function.update_of_ne hji]
  have hoff_t : ∀ j, (¬∃ a : Fin 1, wire1 i a = j) → y j = Function.update y i true j := by
    intro j hj
    have hji : j ≠ i := fun heq ↦ hj ⟨0, heq.symm⟩
    rw [Function.update_of_ne hji]
  rw [ite_eq_left hoff_f, ite_eq_left hoff_t, Gate.hadamard_apply, Gate.hadamard_apply]
  simp only [Function.comp_apply, wire1_apply, Function.update_self, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, ite_false]
  ring

/-- Action of a placed `swapGate` on wires `i ≠ j` of any `n`-qubit state `ψ`. -/
theorem eval_swapGate {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk 2 swapGate (wire2 hij)).eval ψ).ofLp y = ψ.ofLp (y ∘ Equiv.swap i j) := by
  have hinv : Function.Involutive (fun z : Fin n → Bool ↦ z ∘ Equiv.swap i j) := fun z ↦ by
    funext w
    simp
  refine PlacedGate.eval_apply_of_involutive _ hinv (fun x ↦ ?_) ψ y
  let f2 : (Fin 2 → Bool) → (Fin 2 → Bool) := fun z a ↦ if a = 0 then z 1 else z 0
  have hf2 : Function.Involutive f2 := fun z ↦ by funext a; fin_cases a <;> rfl
  change (PlacedGate.mk 2 (Gate.ofPerm (hf2.toPerm f2)) (wire2 hij)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  ext w
  by_cases hwi : w = i
  · have h0 := splitEquiv_symm_apply_wire (wire2 hij)
      ((hf2.toPerm f2) (x ∘ wire2 hij)) ((splitEquiv (wire2 hij) x).2) 0
    rw [wire2_zero] at h0
    rw [hwi, h0]
    simp [f2]
  · by_cases hwj : w = j
    · have h1 := splitEquiv_symm_apply_wire (wire2 hij)
        ((hf2.toPerm f2) (x ∘ wire2 hij)) ((splitEquiv (wire2 hij) x).2) 1
      rw [wire2_one] at h1
      rw [hwj, h1]
      simp [f2]
    · have hnot : ¬∃ a : Fin 2, wire2 hij a = w := fun ⟨a, ha⟩ ↦ by
        fin_cases a
        · exact hwi (by simpa using ha.symm)
        · exact hwj (by simpa using ha.symm)
      rw [splitEquiv_symm_apply_of_not _ _ _ w hnot, splitEquiv_apply_snd]
      simp [Equiv.swap_apply_of_ne_of_ne hwi hwj]

/-! ### Exact `n`-Qubit QFT Circuit (Nielsen–Chuang §5.1) -/

/-- Controlled-phase subcircuit for QFT stage `r` with control wires `r < s' < s`. -/
noncomputable def qftStagePhases (n : ℕ) (r : Fin n) : (s : ℕ) → s ≤ n → Circuit n
  | 0, _ => []
  | s + 1, hs =>
      if h : r.val < s then
        qftStagePhases n r s (Nat.le_of_succ_le hs) ++
          [PlacedGate.mk 2 (ctrlPhaseGate (s - r.val + 1))
            (wire2 (i := ⟨s, hs⟩) (j := r) (fun heq ↦ by
              have hval := congrArg Fin.val heq
              dsimp only at hval
              omega))]
      else
        qftStagePhases n r s (Nat.le_of_succ_le hs)

/-- Stage `r` of the `n`-qubit QFT: Hadamard on wire `r` followed by controlled phases from all
wires `s > r`. -/
noncomputable def qftStage (n : ℕ) (r : Fin n) : Circuit n :=
  [PlacedGate.mk 1 Gate.hadamard (wire1 r)] ++ qftStagePhases n r n le_rfl

/-- Prefix of the first `m` stages (`0, ..., m - 1`) of the `n`-qubit QFT before bit-reversal. -/
noncomputable def qftCorePrefix (n : ℕ) : (m : ℕ) → m ≤ n → Circuit n
  | 0, _ => []
  | m + 1, hm =>
      qftCorePrefix n m (Nat.le_of_succ_le hm) ++ qftStage n ⟨m, hm⟩

/-- Prefix of the first `m` bit-reversal SWAP gates (`0 ↔ n-1`, ..., `m-1 ↔ n-m`). -/
noncomputable def bitRevSwapsPrefix (n : ℕ) : (m : ℕ) → m ≤ n / 2 → Circuit n
  | 0, _ => []
  | m + 1, hm =>
      bitRevSwapsPrefix n m (Nat.le_of_succ_le hm) ++
        [PlacedGate.mk 2 swapGate
          (wire2 (i := ⟨m, by omega⟩) (j := ⟨n - 1 - m, by omega⟩) (fun heq ↦ by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega))]

/-- **Exact `n`-qubit Quantum Fourier Transform circuit** in `Cslib.Quantum.Circuit n`
(Nielsen–Chuang §5.1): uses only 1-qubit Hadamard gates, 2-qubit controlled-phase gates, and
2-qubit SWAP gates. -/
noncomputable def qftCircuit (n : ℕ) : Circuit n :=
  qftCorePrefix n n le_rfl ++ bitRevSwapsPrefix n (n / 2) le_rfl

private theorem qftStagePhases_length_le_sub (n : ℕ) (r : Fin n) (s : ℕ) (hs : s ≤ n) :
    (qftStagePhases n r s hs).length ≤ s - (r.val + 1) := by
  induction s with
  | zero => simp [qftStagePhases]
  | succ s ih =>
    unfold qftStagePhases
    split_ifs with h
    · rw [List.length_append, List.length_singleton]
      have := ih (Nat.le_of_succ_le hs)
      omega
    · have := ih (Nat.le_of_succ_le hs)
      omega

private theorem qftCorePrefix_length_le (n m : ℕ) (hm : m ≤ n) :
    (qftCorePrefix n m hm).length ≤ m * n := by
  induction m with
  | zero => simp [qftCorePrefix]
  | succ m ih =>
    rw [qftCorePrefix, List.length_append, qftStage, List.length_append, List.length_singleton]
    have h1 := ih (Nat.le_of_succ_le hm)
    have h2 := qftStagePhases_length_le_sub n ⟨m, hm⟩ n le_rfl
    have hstep : 1 + (n - (m + 1)) ≤ n := by omega
    calc (qftCorePrefix n m _).length + (1 + (qftStagePhases n ⟨m, hm⟩ n le_rfl).length)
        ≤ m * n + n := by omega
      _ = (m + 1) * n := by ring

private theorem bitRevSwapsPrefix_length (n m : ℕ) (hm : m ≤ n / 2) :
    (bitRevSwapsPrefix n m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bitRevSwapsPrefix, List.length_append, List.length_singleton, ih (Nat.le_of_succ_le hm)]

/-- **Gate count of `qftCircuit n`**: at most `n^2 + n` elementary 1- and 2-qubit gates. -/
theorem qftCircuit_length_le (n : ℕ) : (qftCircuit n).length ≤ n ^ 2 + n := by
  rw [qftCircuit, List.length_append, bitRevSwapsPrefix_length]
  have h1 := qftCorePrefix_length_le n n le_rfl
  have h2 : n / 2 ≤ n := Nat.div_le_self n 2
  nlinarith

/-- Every gate in `qftCircuit n` has arity at most `2` (1- and 2-qubit gates only). -/
theorem qftCircuit_arity_le_two (n : ℕ) : ∀ g ∈ qftCircuit n, g.arity ≤ 2 := by
  have hph : ∀ (r : Fin n) (s : ℕ) (hs : s ≤ n) g, g ∈ qftStagePhases n r s hs → g.arity ≤ 2 := by
    intro r s hs
    induction s with
    | zero => intro _ hg; simp [qftStagePhases] at hg
    | succ s ih =>
      intro g hg
      unfold qftStagePhases at hg
      split_ifs at hg
      · rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with h1 | rfl
        · exact ih (Nat.le_of_succ_le hs) g h1
        · norm_num
      · exact ih (Nat.le_of_succ_le hs) g hg
  have hcore : ∀ (m : ℕ) (hm : m ≤ n) g, g ∈ qftCorePrefix n m hm → g.arity ≤ 2 := by
    intro m hm
    induction m with
    | zero => intro _ hg; simp [qftCorePrefix] at hg
    | succ m ih =>
      intro g hg
      rw [qftCorePrefix, List.mem_append, qftStage, List.mem_append, List.mem_singleton] at hg
      rcases hg with h1 | rfl | h2
      · exact ih (Nat.le_of_succ_le hm) g h1
      · norm_num
      · exact hph ⟨m, hm⟩ n le_rfl g h2
  have hsw : ∀ (m : ℕ) (hm : m ≤ n / 2) g, g ∈ bitRevSwapsPrefix n m hm → g.arity ≤ 2 := by
    intro m hm
    induction m with
    | zero => intro _ hg; simp [bitRevSwapsPrefix] at hg
    | succ m ih =>
      intro g hg
      rw [bitRevSwapsPrefix, List.mem_append, List.mem_singleton] at hg
      rcases hg with h1 | rfl
      · exact ih (Nat.le_of_succ_le hm) g h1
      · norm_num
  intro g hg
  rw [qftCircuit, List.mem_append] at hg
  rcases hg with h1 | h2
  · exact hcore n le_rfl g h1
  · exact hsw (n / 2) le_rfl g h2

/-! #### Exact Unitary Verification of `qftCircuit n` -/

private theorem eval_qftStagePhases (n : ℕ) (r : Fin n) (s : ℕ) (hs : s ≤ n) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((qftStagePhases n r s hs).eval ψ).ofLp y =
      (∏ j : Fin n,
        if r.val < j.val ∧ j.val < s ∧ y j ∧ y r then
          Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
        else 1) * ψ.ofLp y := by
  induction s with
  | zero =>
    simp [qftStagePhases]
  | succ s ih =>
    unfold qftStagePhases
    split_ifs with hr
    · rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, eval_ctrlPhaseGate,
        ih (Nat.le_of_succ_le hs), ← mul_assoc]
      congr 1
      have hsplit :
          (∏ j : Fin n,
            if r.val < j.val ∧ j.val < s + 1 ∧ y j ∧ y r then
              Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
            else 1) =
          (if y ⟨s, hs⟩ && y r then
              Complex.exp (Complex.I * (2 * π / (2 ^ (s - r.val + 1) : ℝ)))
            else 1) *
          (∏ j : Fin n,
            if r.val < j.val ∧ j.val < s ∧ y j ∧ y r then
              Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
            else 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin n)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s, hs⟩ : Fin n))]
        have hself0 :
            (if r.val < s ∧ s < s ∧ y ⟨s, hs⟩ ∧ y r then
              Complex.exp (Complex.I * (2 * π / (2 ^ (s - r.val + 1) : ℝ))) else 1) = 1 := by
          simp
        rw [hself0, one_mul]
        congr 1
        · have hiff : (r.val < s ∧ s < s + 1 ∧ y ⟨s, hs⟩ = true ∧ y r = true) ↔
              (y ⟨s, hs⟩ && y r) = true := by
            simp [hr]
          exact if_congr hiff rfl rfl
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j.val ≠ s := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
          have hlt_iff : j.val < s + 1 ↔ j.val < s := by omega
          simp only [hlt_iff]
      exact hsplit.symm
    · rw [ih (Nat.le_of_succ_le hs)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h1 : ¬ (r.val < j.val ∧ j.val < s) := by omega
      have h2 : ¬ (r.val < j.val ∧ j.val < s + 1) := by omega
      have hf1 : ¬ (r.val < j.val ∧ j.val < s ∧ y j = true ∧ y r = true) := fun h ↦ h1 ⟨h.1, h.2.1⟩
      have hf2 : ¬ (r.val < j.val ∧ j.val < s + 1 ∧ y j = true ∧ y r = true) :=
        fun h ↦ h2 ⟨h.1, h.2.1⟩
      rw [ite_eq_right hf1, ite_eq_right hf2]

private theorem eval_qftCorePrefix_ket (n m : ℕ) (hm : m ≤ n) (x y : Fin n → Bool) :
    ((qftCorePrefix n m hm).eval (ket x)).ofLp y =
      if ∀ j : Fin n, m ≤ j.val → y j = x j then
        (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
          ∏ r : Fin n,
            if r.val < m then
              ∏ j : Fin n,
                if r.val ≤ j.val ∧ x j ∧ y r then
                  Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
                else 1
            else 1
      else 0 := by
  induction m generalizing y with
  | zero =>
    rw [qftCorePrefix, Circuit.eval_nil, ket_apply]
    simp only [pow_zero, Real.sqrt_one, inv_one, Complex.ofReal_one, Nat.not_lt_zero, ite_false,
      Finset.prod_const_one, mul_one]
    have hiff : (y = x) ↔ ∀ j : Fin n, 0 ≤ j.val → y j = x j :=
      ⟨fun h j _ ↦ congrFun h j, fun h ↦ funext fun j ↦ h j (Nat.zero_le _)⟩
    exact if_congr hiff rfl rfl
  | succ m ih =>
    rw [qftCorePrefix, Circuit.eval_append, qftStage, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil, eval_qftStagePhases, eval_hadamard, ih (Nat.le_of_succ_le hm),
      ih (Nat.le_of_succ_le hm)]
    set r0 : Fin n := ⟨m, hm⟩
    have hcond_f : (∀ j : Fin n, m ≤ j.val → Function.update y r0 false j = x j) ↔
        (x r0 = false ∧ ∀ j : Fin n, m + 1 ≤ j.val → y j = x j) := by
      constructor
      · intro h
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have := h r0 (le_refl m)
          simpa [r0] using this.symm
        · have hne : j ≠ r0 := fun heq ↦ by
            have := congrArg Fin.val heq; dsimp [r0] at this; omega
          have := h j (by omega)
          rwa [Function.update_of_ne hne] at this
      · rintro ⟨hx0, htail⟩ j hj
        by_cases hjeq : j = r0
        · subst hjeq; simp [hx0]
        · rw [Function.update_of_ne hjeq]
          exact htail j (by
            have hne : j.val ≠ m := fun hval ↦ hjeq (Fin.ext hval)
            omega)
    have hcond_t : (∀ j : Fin n, m ≤ j.val → Function.update y r0 true j = x j) ↔
        (x r0 = true ∧ ∀ j : Fin n, m + 1 ≤ j.val → y j = x j) := by
      constructor
      · intro h
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have := h r0 (le_refl m)
          simpa [r0] using this.symm
        · have hne : j ≠ r0 := fun heq ↦ by
            have := congrArg Fin.val heq; dsimp [r0] at this; omega
          have := h j (by omega)
          rwa [Function.update_of_ne hne] at this
      · rintro ⟨hx0, htail⟩ j hj
        by_cases hjeq : j = r0
        · subst hjeq; simp [hx0]
        · rw [Function.update_of_ne hjeq]
          exact htail j (by
            have hne : j.val ≠ m := fun hval ↦ hjeq (Fin.ext hval)
            omega)
    have hprod_upd (b : Bool) :
        (∏ r : Fin n,
          if r.val < m then
            ∏ j : Fin n,
              if r.val ≤ j.val ∧ x j ∧ Function.update y r0 b r then
                Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
              else 1
          else 1) =
        ∏ r : Fin n,
          if r.val < m then
            ∏ j : Fin n,
              if r.val ≤ j.val ∧ x j ∧ y r then
                Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
              else 1
          else 1 := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · have hne : r ≠ r0 := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp [r0] at this; omega
        simp [Function.update_of_ne hne]
      · rfl
    rw [if_congr hcond_f rfl rfl, if_congr hcond_t rfl rfl, hprod_upd false, hprod_upd true]
    by_cases htail : ∀ j : Fin n, m + 1 ≤ j.val → y j = x j
    · rw [ite_eq_left htail]
      have hsqrt :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt (2 ^ (m + 1)))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num), ← pow_succ']
      have hself_phase :
          (if x r0 ∧ y r0 then (-1 : ℂ) else 1) =
            if r0.val ≤ r0.val ∧ x r0 ∧ y r0 then
              Complex.exp (Complex.I * (2 * π / (2 ^ (r0.val - r0.val + 1) : ℝ)))
            else 1 := by
        have hexp :
            Complex.exp (Complex.I * (2 * π / (2 ^ (r0.val - r0.val + 1) : ℝ))) = -1 := by
          have harg : Complex.I * (2 * (π : ℂ) / ((2 ^ (r0.val - r0.val + 1) : ℝ) : ℂ)) =
              (π : ℂ) * Complex.I := by
            simp only [Nat.sub_self, zero_add, pow_one, Complex.ofReal_ofNat]
            ring
          rw [show (2 * π / (2 ^ (r0.val - r0.val + 1) : ℝ) : ℂ) =
              2 * (π : ℂ) / ((2 ^ (r0.val - r0.val + 1) : ℝ) : ℂ) by push_cast; rfl,
            harg, Complex.exp_pi_mul_I]
        simp only [le_refl, true_and, hexp]
      have hhad_part :
          ((if x r0 = false ∧ ∀ j : Fin n, m + 1 ≤ j.val → y j = x j then
              (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
                ∏ r : Fin n, if r.val < m then
                  ∏ j : Fin n, if r.val ≤ j.val ∧ x j ∧ y r then
                    Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ))) else 1
                else 1
            else 0) +
            (if y r0 then (-1 : ℂ) else 1) *
              (if x r0 = true ∧ ∀ j : Fin n, m + 1 ≤ j.val → y j = x j then
                (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
                  ∏ r : Fin n, if r.val < m then
                    ∏ j : Fin n, if r.val ≤ j.val ∧ x j ∧ y r then
                      Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ))) else 1
                  else 1
              else 0)) =
          (if x r0 ∧ y r0 then (-1 : ℂ) else 1) *
            ((((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
              ∏ r : Fin n, if r.val < m then
                ∏ j : Fin n, if r.val ≤ j.val ∧ x j ∧ y r then
                  Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ))) else 1
              else 1) := by
        rw [if_congr (and_iff_left htail) rfl rfl, if_congr (and_iff_left htail) rfl rfl]
        cases x r0 <;> cases y r0 <;> simp
      rw [hhad_part, hself_phase]
      have hr0_prod :
          (∏ j : Fin n,
            if r0.val < j.val ∧ j.val < n ∧ y j ∧ y r0 then
              Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r0.val + 1) : ℝ)))
            else 1) *
          (if r0.val ≤ r0.val ∧ x r0 ∧ y r0 then
            Complex.exp (Complex.I * (2 * π / (2 ^ (r0.val - r0.val + 1) : ℝ)))
          else 1) =
          ∏ j : Fin n,
            if r0.val ≤ j.val ∧ x j ∧ y r0 then
              Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r0.val + 1) : ℝ)))
            else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
        have hself0 :
            (if r0.val < r0.val ∧ r0.val < n ∧ y r0 ∧ y r0 then
              Complex.exp (Complex.I * (2 * π / (2 ^ (r0.val - r0.val + 1) : ℝ))) else 1) = 1 := by
          simp
        rw [hself0, one_mul, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j.val ≠ r0.val := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        by_cases hgt : r0.val < j.val
        · have hyx : y j = x j := htail j (by dsimp [r0] at hgt; omega)
          have hiff : (r0.val < j.val ∧ j.val < n ∧ y j = true ∧ y r0 = true) ↔
              (r0.val ≤ j.val ∧ x j = true ∧ y r0 = true) := by
            rw [hyx]; exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1.le, h3, h4⟩,
              fun ⟨_, h3, h4⟩ ↦ ⟨hgt, j.2, h3, h4⟩⟩
          exact if_congr hiff rfl rfl
        · have hnotle : ¬ r0.val ≤ j.val := by omega
          simp [hgt, hnotle]
      have houter :
          (∏ r : Fin n,
            if r.val < m + 1 then
              ∏ j : Fin n,
                if r.val ≤ j.val ∧ x j ∧ y r then
                  Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
                else 1
            else 1) =
          (∏ j : Fin n,
            if r0.val ≤ j.val ∧ x j ∧ y r0 then
              Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r0.val + 1) : ℝ)))
            else 1) *
          (∏ r : Fin n,
            if r.val < m then
              ∏ j : Fin n,
                if r.val ≤ j.val ∧ x j ∧ y r then
                  Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
                else 1
            else 1) := by
        conv_lhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
        conv_rhs =>
          arg 2
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
        have hr0_lt : r0.val < m + 1 := Nat.lt_succ_self m
        have hr0_not : ¬ r0.val < m := Nat.lt_irrefl m
        rw [ite_eq_left hr0_lt, ite_eq_right hr0_not, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hne : r.val ≠ m := fun heq ↦ (Finset.mem_erase.mp hr).1 (Fin.ext heq)
        have hiff : r.val < m + 1 ↔ r.val < m := by omega
        exact if_congr hiff rfl rfl
      rw [houter, ← hr0_prod, ← hsqrt]
      ring
    · rw [ite_eq_right htail, ite_eq_right (fun h ↦ htail h.2),
        ite_eq_right (show ¬(x r0 = true ∧ ∀ j : Fin n, m + 1 ≤ j.val → y j = x j) from
          fun h ↦ htail h.2)]
      ring

/-- Bit-reversal involution on `Fin n → Bool`. -/
def bitRev {n : ℕ} (y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ y ⟨n - 1 - i.val, by omega⟩

private theorem eval_bitRevSwapsPrefix (n m : ℕ) (hm : m ≤ n / 2) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((bitRevSwapsPrefix n m hm).eval ψ).ofLp y =
      ψ.ofLp (fun i ↦ if i.val < m ∨ n - m ≤ i.val then y ⟨n - 1 - i.val, by omega⟩ else y i) := by
  induction m generalizing y with
  | zero =>
    rw [bitRevSwapsPrefix, Circuit.eval_nil]
    refine congrArg ψ.ofLp (funext fun i ↦ ?_)
    have h1 : ¬ (i.val < 0 ∨ n - 0 ≤ i.val) := by omega
    rw [ite_eq_right h1]
  | succ m ih =>
    rw [bitRevSwapsPrefix, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      eval_swapGate, ih (Nat.le_of_succ_le hm)]
    refine congrArg ψ.ofLp (funext fun i ↦ ?_)
    simp only [Function.comp_apply]
    set a : Fin n := ⟨m, by omega⟩
    set b : Fin n := ⟨n - 1 - m, by omega⟩
    by_cases hia : i = a
    · subst hia
      have h1 : ¬ (a.val < m ∨ n - m ≤ a.val) := by dsimp [a]; omega
      have h2 : a.val < m + 1 ∨ n - (m + 1) ≤ a.val := Or.inl (by dsimp [a]; omega)
      rw [ite_eq_right h1, ite_eq_left h2, Equiv.swap_apply_left]
    · by_cases hib : i = b
      · subst hib
        have h1 : ¬ (b.val < m ∨ n - m ≤ b.val) := by dsimp [b]; omega
        have h2 : b.val < m + 1 ∨ n - (m + 1) ≤ b.val := Or.inr (by dsimp [b]; omega)
        rw [ite_eq_right h1, ite_eq_left h2, Equiv.swap_apply_right]
        congr 1
        apply Fin.ext
        dsimp [a, b]
        omega
      · have hne1 : i.val ≠ m := fun h ↦ hia (Fin.ext h)
        have hne2 : i.val ≠ n - 1 - m := fun h ↦ hib (Fin.ext h)
        have hiff : (i.val < m ∨ n - m ≤ i.val) ↔ (i.val < m + 1 ∨ n - (m + 1) ≤ i.val) := by
          omega
        by_cases hcond : i.val < m ∨ n - m ≤ i.val
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
          have hne_rev_a : (⟨n - 1 - i.val, by omega⟩ : Fin n) ≠ a := fun h ↦ by
            have := congrArg Fin.val h; dsimp [a] at this; omega
          have hne_rev_b : (⟨n - 1 - i.val, by omega⟩ : Fin n) ≠ b := fun h ↦ by
            have := congrArg Fin.val h; dsimp [b] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne_rev_a hne_rev_b]
        · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond),
            Equiv.swap_apply_of_ne_of_ne hia hib]

/-- **Exact unitary correctness of `qftCircuit n`**: under the binary encoding `bitEquivZMod n`,
`qftCircuit n` implements `Cslib.Quantum.qft (2 ^ n)` with zero error. -/
theorem qftCircuit_eval_ket (n : ℕ) (x y : Fin n → Bool) :
    ((qftCircuit n).eval (ket x)).ofLp y =
      (qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ)
        (bitEquivZMod n y) (bitEquivZMod n x) := by
  rw [qftCircuit, Circuit.eval_append, eval_bitRevSwapsPrefix]
  have hrev :
      (fun i : Fin n ↦
        if i.val < n / 2 ∨ n - n / 2 ≤ i.val then y ⟨n - 1 - i.val, by omega⟩ else y i) =
      bitRev y := by
    funext i
    unfold bitRev
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp only
      omega
  rw [hrev, eval_qftCorePrefix_ket]
  have hall : ∀ j : Fin n, n ≤ j.val → bitRev y j = x j := fun j hj ↦ absurd j.2 (not_lt.mpr hj)
  rw [ite_eq_left hall, qft_apply_eq_exp, val_bitEquivZMod, val_bitEquivZMod, div_eq_mul_inv,
    mul_comm _ ((Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)⁻¹), Complex.ofReal_inv]
  have hsqrt_eq : ((Real.sqrt (2 ^ n : ℝ) : ℂ)⁻¹) = ((Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)⁻¹) := by
    push_cast; rfl
  rw [hsqrt_eq]
  congr 1
  have hprod_inner : ∀ r : Fin n,
      (if r.val < n then
        ∏ j : Fin n,
          if r.val ≤ j.val ∧ x j ∧ bitRev y r then
            Complex.exp (Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ)))
          else 1
      else 1) =
      Complex.exp (∑ j : Fin n,
        if r.val ≤ j.val ∧ x j ∧ bitRev y r then
          Complex.I * (2 * π / (2 ^ (j.val - r.val + 1) : ℝ))
        else 0) := fun r ↦ by
    rw [ite_eq_left r.2, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun r _ ↦ hprod_inner r, ← Complex.exp_sum]
  let hrev_equiv : Fin n ≃ Fin n :=
    { toFun := fun r ↦ ⟨n - 1 - r.val, by omega⟩
      invFun := fun r ↦ ⟨n - 1 - r.val, by omega⟩
      left_inv := fun r ↦ Fin.ext (by dsimp; omega)
      right_inv := fun r ↦ Fin.ext (by dsimp; omega) }
  have hbitVal_y : bitVal n y = ∑ r : Fin n, if bitRev y r then 2 ^ r.val else 0 := by
    unfold bitVal
    rw [← Fintype.sum_equiv hrev_equiv (fun r ↦ if bitRev y r then 2 ^ r.val else 0)
      (fun i ↦ if y i then 2 ^ (n - 1 - i.val) else 0)]
    intro r
    have hidx : n - 1 - (n - 1 - r.val) = r.val := by omega
    change (if y ⟨n - 1 - r.val, by omega⟩ = true then 2 ^ r.val else 0) =
      if y ⟨n - 1 - r.val, by omega⟩ = true then 2 ^ (n - 1 - (n - 1 - r.val)) else 0
    rw [hidx]
  have hexpand :
      (2 * (π : ℂ) * Complex.I * (bitVal n y : ℂ) * (bitVal n x : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
      (∑ r : Fin n, ∑ j : Fin n,
        if r.val ≤ j.val ∧ x j ∧ bitRev y r then
          Complex.I * (2 * (π : ℂ) / (2 ^ (j.val - r.val + 1) : ℂ))
        else 0) +
      ((∑ r : Fin n, ∑ j : Fin n,
        if j.val < r.val ∧ x j ∧ bitRev y r then
          2 ^ (r.val - 1 - j.val)
        else 0 : ℕ) : ℂ) * (2 * π * Complex.I) := by
    rw [hbitVal_y, bitVal]
    push_cast
    conv_lhs =>
      rw [mul_assoc (2 * (π : ℂ) * Complex.I), Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    conv_rhs => rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    conv_rhs => rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hxr : x j <;> cases hyr : bitRev y r
    · simp
    · simp
    · simp
    · simp only [↓reduceIte, and_true, ite_mul, zero_mul]
      by_cases hle : r.val ≤ j.val
      · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle), add_zero]
        have hpow_eq : (2 : ℂ) ^ n =
            (2 : ℂ) ^ r.val * (2 : ℂ) ^ (n - 1 - j.val) * (2 : ℂ) ^ (j.val - r.val + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow_eq]; field_simp
      · rw [ite_eq_right hle, ite_eq_left (Nat.lt_of_not_ge hle), zero_add]
        have hpow_eq : (2 : ℂ) ^ r.val * (2 : ℂ) ^ (n - 1 - j.val) =
            (2 : ℂ) ^ n * (2 : ℂ) ^ (r.val - 1 - j.val) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow_eq]; field_simp
  rw [hexpand, Complex.exp_add]
  have hint_one :
      Complex.exp (((∑ r : Fin n, ∑ j : Fin n,
        if j.val < r.val ∧ x j ∧ bitRev y r then
          2 ^ (r.val - 1 - j.val)
        else 0 : ℕ) : ℂ) * (2 * π * Complex.I)) = 1 :=
    Complex.exp_nat_mul_two_pi_mul_I _
  rw [hint_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · push_cast; rfl
  · rfl

/-- Matrix-level equality for `qftCircuit n`:
`((qftCircuit n).matrix) y x = (qft (2 ^ n)) (bitEquivZMod n y) (bitEquivZMod n x)`. -/
theorem qftCircuit_matrix_eq (n : ℕ) (y x : Fin n → Bool) :
    ((qftCircuit n).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      (qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ)
        (bitEquivZMod n y) (bitEquivZMod n x) := by
  have h := qftCircuit_eval_ket n x y
  rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct] at h
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

/-! ### Exact `n`-Qubit Circuits for `D_z` and `S_z = F_{2^n}^2 D_z` -/

/-- Prefix of `m` single-qubit phase gates implementing the diagonal character phase
`y ↦ exp(2πi · z · y / 2^n)`. -/
noncomputable def phaseDiagPrefix (n : ℕ) (z : ZMod (2 ^ n)) : (m : ℕ) → m ≤ n → Circuit n
  | 0, _ => []
  | m + 1, hm =>
      phaseDiagPrefix n z m (Nat.le_of_succ_le hm) ++
        [PlacedGate.mk 1
          (phaseGate (2 * π * (z.val : ℝ) * (2 ^ (n - 1 - m) : ℝ) / (2 ^ n : ℝ)))
          (wire1 ⟨m, hm⟩)]

/-- **Exact `n`-qubit diagonal phase circuit `D_z`** using `n` single-qubit phase gates. -/
noncomputable def phaseDiagCircuit (n : ℕ) (z : ZMod (2 ^ n)) : Circuit n :=
  phaseDiagPrefix n z n le_rfl

/-- `phaseDiagCircuit n z` uses exactly `n` single-qubit gates. -/
theorem phaseDiagCircuit_length (n : ℕ) (z : ZMod (2 ^ n)) :
    (phaseDiagCircuit n z).length = n := by
  suffices h : ∀ m (hm : m ≤ n), (phaseDiagPrefix n z m hm).length = m from h n le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [phaseDiagPrefix, List.length_append, List.length_singleton, ih (Nat.le_of_succ_le hm)]

/-- Every gate in `phaseDiagCircuit n z` is a 1-qubit gate (`arity ≤ 1`). -/
theorem phaseDiagCircuit_arity_le_one (n : ℕ) (z : ZMod (2 ^ n)) :
    ∀ g ∈ phaseDiagCircuit n z, g.arity ≤ 1 := by
  suffices h : ∀ m (hm : m ≤ n) g, g ∈ phaseDiagPrefix n z m hm → g.arity ≤ 1 from h n le_rfl
  intro m hm
  induction m with
  | zero => intro _ hg; simp [phaseDiagPrefix] at hg
  | succ m ih =>
    intro g hg
    rw [phaseDiagPrefix, List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact ih (Nat.le_of_succ_le hm) g h1
    · exact le_refl 1

private theorem eval_phaseDiagPrefix (n : ℕ) (z : ZMod (2 ^ n)) (m : ℕ) (hm : m ≤ n)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((phaseDiagPrefix n z m hm).eval ψ).ofLp y =
      (∏ i : Fin n,
        if i.val < m ∧ y i then
          Complex.exp (Complex.I *
            (2 * π * (z.val : ℝ) * (2 ^ (n - 1 - i.val) : ℝ) / (2 ^ n : ℝ)))
        else 1) * ψ.ofLp y := by
  induction m with
  | zero =>
    simp [phaseDiagPrefix]
  | succ m ih =>
    rw [phaseDiagPrefix, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, eval_phaseGate,
      ih (Nat.le_of_succ_le hm), ← mul_assoc]
    congr 1
    set i0 : Fin n := ⟨m, hm⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 : (if i0.val < m ∧ y i0 then
        Complex.exp (Complex.I *
          (2 * π * (z.val : ℝ) * (2 ^ (n - 1 - i0.val) : ℝ) / (2 ^ n : ℝ))) else 1) = 1 := by
      simp [i0]
    rw [h0, one_mul]
    congr 1
    · simp [i0]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ m := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
      have hlt_iff : i.val < m ↔ i.val < m + 1 := by omega
      simp only [hlt_iff]

/-- Exact matrix correctness of `phaseDiagCircuit n z`: it implements `y ↦ ω_{2^n}^{z · y} |y⟩`. -/
theorem phaseDiagCircuit_matrix_eq (n : ℕ) (z : ZMod (2 ^ n)) (y' y : Fin n → Bool) :
    ((phaseDiagCircuit n z).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y' y =
      if y' = y then ZMod.stdAddChar (z * bitEquivZMod n y) else 0 := by
  have heval : ((phaseDiagCircuit n z).eval (ket y)).ofLp y' =
      ((phaseDiagCircuit n z).matrix : Matrix _ _ ℂ) y' y := by
    rw [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← heval, phaseDiagCircuit, eval_phaseDiagPrefix, ket_apply]
  by_cases hy : y' = y
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    have hprod :
        (∏ i : Fin n,
          if i.val < n ∧ y' i then
            Complex.exp (Complex.I *
              (2 * π * (z.val : ℝ) * (2 ^ (n - 1 - i.val) : ℝ) / (2 ^ n : ℝ)))
          else 1) =
        Complex.exp (∑ i : Fin n,
          if y' i then
            Complex.I * (2 * (π : ℂ) * (z.val : ℂ) * (2 ^ (n - 1 - i.val) : ℂ) / (2 ^ n : ℂ))
          else 0) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [i.2, true_and]
      split_ifs
      · push_cast; rfl
      · exact Complex.exp_zero.symm
    rw [hprod]
    have hmul : z * bitEquivZMod n y' = ((z.val * bitVal n y' : ℕ) : ZMod (2 ^ n)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← val_bitEquivZMod, ZMod.natCast_zmod_val]
    rw [hmul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    congr 1
    rw [bitVal]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · ring
    · simp
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

/-- **Exact `n`-qubit circuit for `S_z` on `ℤ_{2^n}`**:
`S_z = F_{2^n}^2 D_z`, using only 1- and 2-qubit gates. -/
noncomputable def unitarySCircuit (n : ℕ) (z : ZMod (2 ^ n)) : Circuit n :=
  phaseDiagCircuit n z ++ qftCircuit n ++ qftCircuit n

/-- **Gate count of `unitarySCircuit n z`**: at most `2 n^2 + 3 n` 1- and 2-qubit gates. -/
theorem unitarySCircuit_length_le (n : ℕ) (z : ZMod (2 ^ n)) :
    (unitarySCircuit n z).length ≤ 2 * n ^ 2 + 3 * n := by
  rw [unitarySCircuit, List.length_append, List.length_append, phaseDiagCircuit_length]
  have hq := qftCircuit_length_le n
  omega

/-- Every gate in `unitarySCircuit n z` has arity at most `2`. -/
theorem unitarySCircuit_arity_le_two (n : ℕ) (z : ZMod (2 ^ n)) :
    ∀ g ∈ unitarySCircuit n z, g.arity ≤ 2 := by
  intro g hg
  rw [unitarySCircuit, List.mem_append, List.mem_append] at hg
  rcases hg with (h1 | h2) | h3
  · exact le_trans (phaseDiagCircuit_arity_le_one n z g h1) (by norm_num)
  · exact qftCircuit_arity_le_two n g h2
  · exact qftCircuit_arity_le_two n g h3

/-- **Exact matrix correctness of `unitarySCircuit n z`**: it implements
`y ↦ ω_{2^n}^{z · y} |-y⟩` on `ℤ_{2^n}` under `bitEquivZMod n`. -/
theorem unitarySCircuit_matrix_eq (n : ℕ) (z : ZMod (2 ^ n)) (y' y : Fin n → Bool) :
    ((unitarySCircuit n z).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y' y =
      if bitEquivZMod n y' = -(bitEquivZMod n y) then
        ZMod.stdAddChar (z * bitEquivZMod n y)
      else 0 := by
  rw [unitarySCircuit, Circuit.matrix_append, Circuit.matrix_append, Submonoid.coe_mul,
    Submonoid.coe_mul, ← Matrix.mul_assoc, Matrix.mul_apply]
  have hq2 : ∀ a b : Fin n → Bool,
      ((qftCircuit n).matrix * (qftCircuit n).matrix :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) a b =
      if bitEquivZMod n a = -(bitEquivZMod n b) then 1 else 0 := fun a b ↦ by
    rw [Matrix.mul_apply]
    have hsum :
        (∑ c : Fin n → Bool,
          ((qftCircuit n).matrix : Matrix _ _ ℂ) a c *
            ((qftCircuit n).matrix : Matrix _ _ ℂ) c b) =
        ((abelianQFT (fun _ : Fin 1 ↦ 2 ^ n) :
            Matrix (CyclicProd 1 (fun _ : Fin 1 ↦ 2 ^ n))
              (CyclicProd 1 (fun _ : Fin 1 ↦ 2 ^ n)) ℂ) *
          (abelianQFT (fun _ : Fin 1 ↦ 2 ^ n) :
            Matrix (CyclicProd 1 (fun _ : Fin 1 ↦ 2 ^ n))
              (CyclicProd 1 (fun _ : Fin 1 ↦ 2 ^ n)) ℂ))
          (fun _ ↦ bitEquivZMod n a) (fun _ ↦ bitEquivZMod n b) := by
      rw [Matrix.mul_apply]
      let e1 : (Fin n → Bool) ≃ CyclicProd 1 (fun _ : Fin 1 ↦ 2 ^ n) :=
        (bitEquivZMod n).trans (Equiv.funUnique (Fin 1) (ZMod (2 ^ n))).symm
      refine Fintype.sum_equiv e1 _ _ fun c ↦ ?_
      rw [qftCircuit_matrix_eq, qftCircuit_matrix_eq, abelianQFT_apply, abelianQFT_apply,
        Fin.prod_univ_one, Fin.prod_univ_one]
      rfl
    rw [hsum, abelianQFT_mul_self_apply]
    have hiff : ((fun _ : Fin 1 ↦ bitEquivZMod n a) = -(fun _ : Fin 1 ↦ bitEquivZMod n b)) ↔
        bitEquivZMod n a = -(bitEquivZMod n b) :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
    exact if_congr hiff rfl rfl
  rw [Finset.sum_eq_single y]
  · rw [phaseDiagCircuit_matrix_eq, ite_eq_left rfl]
    have hq' := hq2 y' y
    rw [hq']
    split_ifs <;> simp
  · intro w _ hw
    rw [phaseDiagCircuit_matrix_eq, ite_eq_right hw, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### Multi-Factor Product Circuits for Finite Abelian 2-Groups `G = ⨁ ℤ_{2^{n_j}}` -/

/-- Wire embedding for the `j`-th cyclic factor of `G = ⨁_{j=1}^k ℤ_{2^{ns j}}` into the
combined `∑ j, ns j`-qubit register. -/
def factorWire {k : ℕ} (ns : Fin k → ℕ) (j : Fin k) : Fin (ns j) ↪ Fin (∑ i, ns i) where
  toFun a := finSigmaFinEquiv ⟨j, a⟩
  inj' a b h := by
    have h' := finSigmaFinEquiv.injective h
    exact eq_of_heq (Sigma.ext_iff.mp h').2

/-- Application lemma for `factorWire`. -/
@[simp]
theorem factorWire_apply {k : ℕ} (ns : Fin k → ℕ) (j : Fin k) (a : Fin (ns j)) :
    factorWire ns j a = finSigmaFinEquiv ⟨j, a⟩ := by
  rfl

/-- Canonical equivalence between `(∑ i, ns i)`-qubit bit strings and
`CyclicProd k (fun j ↦ 2 ^ ns j)`. -/
def multiBitEquiv {k : ℕ} (ns : Fin k → ℕ) :
    (Fin (∑ i, ns i) → Bool) ≃ CyclicProd k (fun j ↦ 2 ^ ns j) where
  toFun x j := bitEquivZMod (ns j) (x ∘ factorWire ns j)
  invFun g w := (bitEquivZMod (ns (finSigmaFinEquiv.symm w).1)).symm
    (g (finSigmaFinEquiv.symm w).1) (finSigmaFinEquiv.symm w).2
  left_inv x := by
    funext w
    dsimp only
    rcases hw : finSigmaFinEquiv.symm w with ⟨j, a⟩
    have hw' : factorWire ns j a = w := by
      rw [factorWire_apply, ← hw, Equiv.apply_symm_apply]
    simp only [Equiv.symm_apply_apply, Function.comp_apply, hw']
  right_inv g := by
    funext j
    dsimp only
    have hcomp :
        ((fun w ↦ (bitEquivZMod (ns (finSigmaFinEquiv.symm w).1)).symm
            (g (finSigmaFinEquiv.symm w).1) (finSigmaFinEquiv.symm w).2) ∘
          factorWire ns j) =
        (bitEquivZMod (ns j)).symm (g j) := by
      funext a
      have hpair : finSigmaFinEquiv.symm (factorWire ns j a) = ⟨j, a⟩ :=
        finSigmaFinEquiv.symm_apply_apply ⟨j, a⟩
      change (bitEquivZMod (ns (finSigmaFinEquiv.symm (factorWire ns j a)).1)).symm
        (g (finSigmaFinEquiv.symm (factorWire ns j a)).1)
        (finSigmaFinEquiv.symm (factorWire ns j a)).2 = _
      generalize finSigmaFinEquiv.symm (factorWire ns j a) = p at hpair ⊢
      subst hpair
      rfl
    rw [hcomp, Equiv.apply_symm_apply]

/-- Embed an `m`-qubit circuit into an `n`-qubit register along `e : Fin m ↪ Fin n`. -/
def embedCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) : Circuit n :=
  C.map fun g ↦ ⟨g.arity, g.gate, g.wires.trans e⟩

/-- Length preservation for `embedCircuit`. -/
@[simp]
theorem embedCircuit_length {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    (embedCircuit e C).length = C.length :=
  List.length_map _

/-- Arity preservation for `embedCircuit`. -/
theorem embedCircuit_arity_le {m n b : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m)
    (hC : ∀ g ∈ C, g.arity ≤ b) : ∀ g ∈ embedCircuit e C, g.arity ≤ b := by
  intro g hg
  rw [embedCircuit, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact hC g' hg'

private theorem place_trans_eq {k m n : ℕ} (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n)
    (U : unitaryGroup (Fin k → Bool) ℂ) :
    place (w.trans e) U = place e (place w U) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply]
  by_cases hoff_e : ∀ j, (¬∃ a, e a = j) → y j = x j
  · rw [ite_eq_left hoff_e, place_apply]
    have hiff :
        (∀ j, (¬∃ i, (w.trans e) i = j) → y j = x j) ↔
        (∀ a, (¬∃ i, w i = a) → (y ∘ e) a = (x ∘ e) a) := by
      constructor
      · intro h a ha
        exact h (e a) fun ⟨i, hi⟩ ↦ ha ⟨i, e.injective hi⟩
      · intro h j hj
        by_cases hmem : ∃ a, e a = j
        · obtain ⟨a, rfl⟩ := hmem
          exact h a fun ⟨i, hi⟩ ↦ hj ⟨i, congrArg e hi⟩
        · exact hoff_e j hmem
    rw [if_congr hiff rfl rfl]
    rfl
  · rw [ite_eq_right hoff_e]
    have hnot : ¬∀ j, (¬∃ i, (w.trans e) i = j) → y j = x j := by
      intro h
      apply hoff_e
      intro j hj
      exact h j fun ⟨i, hi⟩ ↦ hj ⟨w i, hi⟩
    rw [ite_eq_right hnot]

/-- Matrix of `embedCircuit e C` equals `place e C.matrix`. -/
theorem embedCircuit_matrix {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    (embedCircuit e C).matrix = place e C.matrix := by
  induction C with
  | nil => simp [embedCircuit]
  | cons g C ih =>
    rw [embedCircuit, List.map_cons, Circuit.matrix_cons, PlacedGate.matrix, place_trans_eq,
      ← embedCircuit, ih, ← map_mul, Circuit.matrix_cons, PlacedGate.matrix]

/-- Tensor product of `k` disjoint factor circuits on `G = ⨁_{j=1}^k ℤ_{2^{ns j}}`. -/
def tensorCircuits {k : ℕ} (ns : Fin k → ℕ) (C : ∀ j : Fin k, Circuit (ns j)) :
    Circuit (∑ i, ns i) :=
  (List.finRange k).flatMap fun j ↦ embedCircuit (factorWire ns j) (C j)

/-- Length of `tensorCircuits ns C` is `∑ j, (C j).length`. -/
theorem tensorCircuits_length {k : ℕ} (ns : Fin k → ℕ) (C : ∀ j : Fin k, Circuit (ns j)) :
    (tensorCircuits ns C).length = ∑ j : Fin k, (C j).length := by
  rw [tensorCircuits, List.length_flatMap]
  simp only [embedCircuit_length]
  rw [← Fin.sum_univ_def]

/-- Arity bound for `tensorCircuits`. -/
theorem tensorCircuits_arity_le {k b : ℕ} (ns : Fin k → ℕ) (C : ∀ j : Fin k, Circuit (ns j))
    (hC : ∀ j g, g ∈ C j → g.arity ≤ b) :
    ∀ g ∈ tensorCircuits ns C, g.arity ≤ b := by
  intro g hg
  rw [tensorCircuits, List.mem_flatMap] at hg
  obtain ⟨j, _, hg'⟩ := hg
  exact embedCircuit_arity_le (factorWire ns j) (C j) (hC j) g hg'

private theorem tensorCircuits_list_matrix {k : ℕ} (ns : Fin k → ℕ)
    (C : ∀ j : Fin k, Circuit (ns j)) (l : List (Fin k)) (hl : l.Nodup)
    (y x : Fin (∑ i, ns i) → Bool) :
    (Circuit.matrix (l.flatMap fun j ↦ embedCircuit (factorWire ns j) (C j)) : Matrix _ _ ℂ) y x =
      if ∀ j : Fin k, j ∉ l → y ∘ factorWire ns j = x ∘ factorWire ns j then
        (l.map fun j ↦ ((C j).matrix : Matrix _ _ ℂ)
          (y ∘ factorWire ns j) (x ∘ factorWire ns j)).prod
      else 0 := by
  induction l generalizing y x with
  | nil =>
    simp only [List.flatMap_nil, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
      List.not_mem_nil, not_false_eq_true, forall_true_left, List.map_nil, List.prod_nil]
    have hiff : (y = x) ↔ ∀ j : Fin k, y ∘ factorWire ns j = x ∘ factorWire ns j := by
      constructor
      · intro h j; rw [h]
      · intro h
        funext w
        rcases hw : finSigmaFinEquiv.symm w with ⟨j, a⟩
        have hw' : w = factorWire ns j a := by
          rw [factorWire_apply, ← hw, Equiv.apply_symm_apply]
        rw [hw']
        exact congrFun (h j) a
    exact if_congr hiff rfl rfl
  | cons j₀ js ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, embedCircuit_matrix,
      Matrix.mul_apply]
    let z0 : Fin (∑ i, ns i) → Bool :=
      fun w ↦ if (finSigmaFinEquiv.symm w).1 = j₀ then y w else x w
    have hz0_on : z0 ∘ factorWire ns j₀ = y ∘ factorWire ns j₀ := by
      funext a; simp [z0, factorWire_apply]
    have hz0_off : ∀ j : Fin k, j ≠ j₀ → z0 ∘ factorWire ns j = x ∘ factorWire ns j := by
      intro j hj
      funext a
      simp [z0, factorWire_apply, hj]
    have hplace_z : ∀ z : Fin (∑ i, ns i) → Bool,
        (place (factorWire ns j₀) (C j₀).matrix : Matrix _ _ ℂ) z x =
        if ∀ j : Fin k, j ≠ j₀ → z ∘ factorWire ns j = x ∘ factorWire ns j then
          ((C j₀).matrix : Matrix _ _ ℂ) (z ∘ factorWire ns j₀) (x ∘ factorWire ns j₀)
        else 0 := fun z ↦ by
      rw [place_apply]
      have hiff :
          (∀ w, (¬∃ a, factorWire ns j₀ a = w) → z w = x w) ↔
          (∀ j : Fin k, j ≠ j₀ → z ∘ factorWire ns j = x ∘ factorWire ns j) := by
        constructor
        · intro h j hj
          funext a
          exact h (factorWire ns j a) fun ⟨a', ha'⟩ ↦
            hj (congrArg Sigma.fst (finSigmaFinEquiv.injective ha')).symm
        · intro h w hw
          rcases hsw : finSigmaFinEquiv.symm w with ⟨j, a⟩
          have hw' : w = factorWire ns j a := by
            rw [factorWire_apply, ← hsw, Equiv.apply_symm_apply]
          have hne : j ≠ j₀ := fun heq ↦ by subst heq; exact hw ⟨a, hw'.symm⟩
          rw [hw']
          exact congrFun (h j hne) a
      exact if_congr hiff rfl rfl
    rw [Finset.sum_eq_single z0]
    · rw [ih hl.2 y z0, hplace_z z0, ite_eq_left hz0_off, hz0_on]
      have hcond_iff :
          (∀ j : Fin k, j ∉ js → y ∘ factorWire ns j = z0 ∘ factorWire ns j) ↔
          (∀ j : Fin k, j ∉ j₀ :: js → y ∘ factorWire ns j = x ∘ factorWire ns j) := by
        constructor
        · intro h j hj
          rw [List.mem_cons, not_or] at hj
          rw [h j hj.2, hz0_off j hj.1]
        · intro h j hj
          by_cases hjj0 : j = j₀
          · subst hjj0; exact hz0_on.symm
          · rw [hz0_off j hjj0]
            exact h j (by simp [hjj0, hj])
      rw [if_congr hcond_iff rfl rfl]
      split_ifs with hcond
      · rw [List.map_cons, List.prod_cons, mul_comm]
        congr 1
        congr 1
        refine List.map_congr_left fun j hj ↦ ?_
        have hne : j ≠ j₀ := fun heq ↦ hl.1 (heq ▸ hj)
        rw [hz0_off j hne]
      · exact zero_mul _
    · intro z _ hz
      rw [ih hl.2 y z, hplace_z z]
      split_ifs with h1 h2
      · exfalso
        apply hz
        funext w
        rcases hsw : finSigmaFinEquiv.symm w with ⟨j, a⟩
        have hw' : w = factorWire ns j a := by
          rw [factorWire_apply, ← hsw, Equiv.apply_symm_apply]
        rw [hw']
        by_cases hjj0 : j = j₀
        · subst hjj0
          have hyz := congrFun (h1 j hl.1) a
          simpa [z0, factorWire_apply] using hyz.symm
        · have hzx := congrFun (h2 j hjj0) a
          simpa [z0, factorWire_apply, hjj0] using hzx
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- **Exact tensor-product matrix identity for `tensorCircuits`**. -/
theorem tensorCircuits_matrix {k : ℕ} (ns : Fin k → ℕ) (C : ∀ j : Fin k, Circuit (ns j))
    (y x : Fin (∑ i, ns i) → Bool) :
    ((tensorCircuits ns C).matrix : Matrix _ _ ℂ) y x =
      ∏ j : Fin k, ((C j).matrix : Matrix _ _ ℂ) (y ∘ factorWire ns j) (x ∘ factorWire ns j) := by
  rw [tensorCircuits, tensorCircuits_list_matrix ns C (List.finRange k) (List.nodup_finRange k),
    ite_eq_left (fun j hj ↦ absurd (List.mem_finRange j) hj)]
  rw [← Fin.prod_univ_def]

/-- **Concrete 1- and 2-qubit circuit for `abelianQFT (fun j ↦ 2 ^ ns j)`** on any finite abelian
2-group `G = ⨁_{j=1}^k ℤ_{2^{ns j}}`. -/
noncomputable def abelianQftCircuit {k : ℕ} (ns : Fin k → ℕ) : Circuit (∑ i, ns i) :=
  tensorCircuits ns (fun j ↦ qftCircuit (ns j))

/-- Exact unitary equality of `abelianQftCircuit ns` with `abelianQFT (fun j ↦ 2 ^ ns j)` under
`multiBitEquiv ns`. -/
theorem abelianQftCircuit_matrix_eq {k : ℕ} (ns : Fin k → ℕ)
    (y x : Fin (∑ i, ns i) → Bool) :
    ((abelianQftCircuit ns).matrix : Matrix _ _ ℂ) y x =
      (abelianQFT (fun j ↦ 2 ^ ns j) : Matrix _ _ ℂ)
        (multiBitEquiv ns y) (multiBitEquiv ns x) := by
  rw [abelianQftCircuit, tensorCircuits_matrix, abelianQFT_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact qftCircuit_matrix_eq (ns j) (y ∘ factorWire ns j) (x ∘ factorWire ns j)

/-- Every gate in `abelianQftCircuit ns` has arity at most `2`. -/
theorem abelianQftCircuit_arity_le_two {k : ℕ} (ns : Fin k → ℕ) :
    ∀ g ∈ abelianQftCircuit ns, g.arity ≤ 2 :=
  tensorCircuits_arity_le ns (fun j ↦ qftCircuit (ns j)) fun j ↦ qftCircuit_arity_le_two (ns j)

private theorem sum_sq_le_sq_sum {k : ℕ} (ns : Fin k → ℕ) :
    (∑ j : Fin k, ns j ^ 2) ≤ (∑ j : Fin k, ns j) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sq]
  exact Nat.mul_le_mul_left (ns j)
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (ns i)) (Finset.mem_univ j))

/-- **Gate count of `abelianQftCircuit ns`**: at most `(Nat.log 2 |G|)^2 + Nat.log 2 |G|`
elementary 1- and 2-qubit gates! -/
theorem abelianQftCircuit_length_le {k : ℕ} (ns : Fin k → ℕ) :
    (abelianQftCircuit ns).length ≤
      Nat.log 2 (Fintype.card (CyclicProd k (fun j ↦ 2 ^ ns j))) ^ 2 +
        Nat.log 2 (Fintype.card (CyclicProd k (fun j ↦ 2 ^ ns j))) := by
  have hcard : Fintype.card (CyclicProd k (fun j ↦ 2 ^ ns j)) = 2 ^ ∑ j : Fin k, ns j := by
    rw [card_cyclicProd, Finset.prod_pow_eq_pow_sum]
  rw [hcard, Nat.log_pow (by norm_num), abelianQftCircuit, tensorCircuits_length]
  calc ∑ j : Fin k, (qftCircuit (ns j)).length
      ≤ ∑ j : Fin k, (ns j ^ 2 + ns j) :=
        Finset.sum_le_sum fun j _ ↦ qftCircuit_length_le (ns j)
    _ = (∑ j : Fin k, ns j ^ 2) + ∑ j : Fin k, ns j := Finset.sum_add_distrib
    _ ≤ (∑ j : Fin k, ns j) ^ 2 + ∑ j : Fin k, ns j := Nat.add_le_add_right (sum_sq_le_sq_sum ns) _

/-- **Concrete 1- and 2-qubit circuit for `unitaryS (fun j ↦ 2 ^ ms j) z`** on any finite abelian
2-group `Y = ⨁_{j=1}^m ℤ_{2^{ms j}}`. -/
noncomputable def abelianUnitarySCircuit {m : ℕ} (ms : Fin m → ℕ)
    (z : CyclicProd m (fun j ↦ 2 ^ ms j)) : Circuit (∑ i, ms i) :=
  tensorCircuits ms (fun j ↦ unitarySCircuit (ms j) (z j))

/-- Exact unitary equality of `abelianUnitarySCircuit ms z` with `unitaryS (fun j ↦ 2 ^ ms j) z`
under `multiBitEquiv ms`. -/
theorem abelianUnitarySCircuit_matrix_eq {m : ℕ} (ms : Fin m → ℕ)
    (z : CyclicProd m (fun j ↦ 2 ^ ms j)) (y' y : Fin (∑ i, ms i) → Bool) :
    ((abelianUnitarySCircuit ms z).matrix : Matrix _ _ ℂ) y' y =
      (unitaryS (fun j ↦ 2 ^ ms j) z : Matrix _ _ ℂ)
        (multiBitEquiv ms y') (multiBitEquiv ms y) := by
  rw [abelianUnitarySCircuit, tensorCircuits_matrix, unitaryS_apply,
    stdAddChar_genInnerProd_eq_prod]
  have hfac : ∀ j : Fin m,
      ((unitarySCircuit (ms j) (z j)).matrix : Matrix _ _ ℂ)
        (y' ∘ factorWire ms j) (y ∘ factorWire ms j) =
      if multiBitEquiv ms y' j = -(multiBitEquiv ms y j) then
        ZMod.stdAddChar (z j * multiBitEquiv ms y j)
      else 0 := fun j ↦ unitarySCircuit_matrix_eq (ms j) (z j) _ _
  rw [Finset.prod_congr rfl fun j _ ↦ hfac j]
  by_cases heq : multiBitEquiv ms y' = -(multiBitEquiv ms y)
  · rw [ite_eq_left heq]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : multiBitEquiv ms y' j = -(multiBitEquiv ms y j) := congrFun heq j
    rw [ite_eq_left hj]
  · rw [ite_eq_right heq]
    have hex : ∃ j : Fin m, multiBitEquiv ms y' j ≠ -(multiBitEquiv ms y j) := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- Every gate in `abelianUnitarySCircuit ms z` has arity at most `2`. -/
theorem abelianUnitarySCircuit_arity_le_two {m : ℕ} (ms : Fin m → ℕ)
    (z : CyclicProd m (fun j ↦ 2 ^ ms j)) :
    ∀ g ∈ abelianUnitarySCircuit ms z, g.arity ≤ 2 :=
  tensorCircuits_arity_le ms (fun j ↦ unitarySCircuit (ms j) (z j))
    fun j ↦ unitarySCircuit_arity_le_two (ms j) (z j)

/-- **Gate count of `abelianUnitarySCircuit ms z`**: at most
`2 * (Nat.log 2 |Y|)^2 + 3 * Nat.log 2 |Y|` elementary 1- and 2-qubit gates! -/
theorem abelianUnitarySCircuit_length_le {m : ℕ} (ms : Fin m → ℕ)
    (z : CyclicProd m (fun j ↦ 2 ^ ms j)) :
    (abelianUnitarySCircuit ms z).length ≤
      2 * Nat.log 2 (Fintype.card (CyclicProd m (fun j ↦ 2 ^ ms j))) ^ 2 +
        3 * Nat.log 2 (Fintype.card (CyclicProd m (fun j ↦ 2 ^ ms j))) := by
  have hcard : Fintype.card (CyclicProd m (fun j ↦ 2 ^ ms j)) = 2 ^ ∑ j : Fin m, ms j := by
    rw [card_cyclicProd, Finset.prod_pow_eq_pow_sum]
  rw [hcard, Nat.log_pow (by norm_num), abelianUnitarySCircuit, tensorCircuits_length]
  have hsum_sq := sum_sq_le_sq_sum ms
  calc ∑ j : Fin m, (unitarySCircuit (ms j) (z j)).length
      ≤ ∑ j : Fin m, (2 * ms j ^ 2 + 3 * ms j) :=
        Finset.sum_le_sum fun j _ ↦ unitarySCircuit_length_le (ms j) (z j)
    _ = 2 * (∑ j : Fin m, ms j ^ 2) + 3 * (∑ j : Fin m, ms j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (∑ j : Fin m, ms j) ^ 2 + 3 * (∑ j : Fin m, ms j) := by omega

end Papers.arxiv_2507_18088
