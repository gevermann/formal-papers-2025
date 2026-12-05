module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Agerskov, K. Splittorff, "Quantum
   Determinant Estimation", arXiv:2504.07497, https://arxiv.org/abs/2504.07497. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2504_07497.AntisymmetricState
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Determinant Estimation Algorithm and QPE Reduction

This module formalizes the Quantum Determinant Estimation (QDE) algorithm of
`arXiv:2504.07497` (Sections 2 and 4, Table 1 `Tab:QDE`, Figure 1 `Fig:QDE`, `main.tex`
lines 116–184 and 220–229):

1. Every unitary matrix $U \in U(N)$ has unit-modulus determinant $\det(U) = e^{i \phi_U}$
   with canonical phase $\phi_U \in [0, 2\pi)$ (Eq. `(detU)`, `main.tex:123`).
2. The controlled-power unitary $|j\rangle|\psi\rangle \mapsto |j\rangle W^j |\psi\rangle$
   decomposes into $t$ single-qubit controlled-$W^{2^m}$ gates
   (`controlledPow_eq_list_prod_singleBitControlled`), and for $W = U^{\otimes N}$ each
   controlled-$(U^{2^m})^{\otimes N}$ decomposes into $N$ qudit-local controlled-$U^{2^m}$ gates
   (`controlledPow_tensorPower_eq_prod_qudit`), giving the exact $tN$ controlled-$U^{2^m}$
   structure of Figure 1 (`Fig:QDE`).
3. Every intermediate state of Table 1 (`Tab:QDE`, `main.tex:146–154`) is verified step by step,
   together with the Section 4 equivalence showing QDE is QPE for $U^{\otimes N}$ applied to
   $|\mathrm{ASYM}\rangle$ (`qdeFinalState_eq_qpeUnitary`), requiring no eigenstate of $U$.
4. The measurement distribution and post-measurement Register-2 state are characterized by
   `measure_map_fst_qdeFinalState` and `postMeasure_qdeFinalState` (the exact and general $t$-bit
   accuracy bounds are proved in `Papers.arxiv_2504_07497.QDEAccuracy`).

## Main definitions

* `Papers.arxiv_2504_07497.detPhase`: canonical phase $\phi_U \in [0, 2\pi)$ with
  $\det(U) = e^{i\phi_U}$.
* `Papers.arxiv_2504_07497.bitStringEquivZMod`: binary encoding `(Fin t → Bool) ≃ ZMod (2 ^ t)`.
* `Papers.arxiv_2504_07497.controlledPow`, `Papers.arxiv_2504_07497.singleBitControlled`,
  `Papers.arxiv_2504_07497.quditGate`: controlled unitary powers and their gate decompositions.
* `Papers.arxiv_2504_07497.qpeUnitary`, `Papers.arxiv_2504_07497.qpeRegisterState`: general
  Quantum Phase Estimation unitary and output phase register.
* `Papers.arxiv_2504_07497.qdeAfterOrthonorm`, `qdeAfterQFT`, `qdeAfterAsym`, `qdeAfterCtrlU`,
  `qdeFinalState`, `qdeMeasureProb`: the states of Table 1 and Register-1 measurement distribution.

## Main results

* `Papers.arxiv_2504_07497.det_eq_exp_I_mul_detPhase`: Eq. `(detU)` (`main.tex:123`).
* `Papers.arxiv_2504_07497.qft_ket_zero_eq_hadamardTransform`: `QFT |0⟩ = H^{⊗ t} |0⟩`
  (`main.tex:148,199`).
* `Papers.arxiv_2504_07497.controlledPow_tensorPower_eq_prod_qudit`: `t * N` controlled-`U^{2^m}`
  decomposition (`Fig:QDE`, `main.tex:151,212`).
* `Papers.arxiv_2504_07497.qdeFinalState_eq` and `qdeFinalState_eq_qpeUnitary`: Table 1 final
  state and Section 4 reduction to QPE (`main.tex:153,223–229`).
* `Papers.arxiv_2504_07497.measure_map_fst_qdeFinalState` and
  `Papers.arxiv_2504_07497.postMeasure_qdeFinalState`: Register-1 measurement probabilities and
  post-measurement Register-2 state (`main.tex:154`).
-/

public section

namespace Papers.arxiv_2504_07497

open Matrix Finset
open scoped BigOperators Real

/-! ### Unitary determinant phase (Eq. `(detU)`) -/

/-- The determinant of a unitary matrix `U ∈ U(N)` has modulus `1`. -/
theorem norm_det_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(U : Matrix (Fin N) (Fin N) ℂ).det‖ = 1 := by
  have h := Matrix.det_of_mem_unitary U.2
  have hsq : ‖(U : Matrix (Fin N) (Fin N) ℂ).det‖ ^ 2 = 1 := by
    have hmul : (U : Matrix (Fin N) (Fin N) ℂ).det *
        star (U : Matrix (Fin N) (Fin N) ℂ).det = 1 := h.2
    have hnorm := congrArg (‖·‖) hmul
    rw [norm_mul, norm_star, norm_one, ← sq] at hnorm
    exact hnorm
  have hnonneg : 0 ≤ ‖(U : Matrix (Fin N) (Fin N) ℂ).det‖ := norm_nonneg _
  nlinarith

/-- The canonical determinant phase `φ_U ∈ [0, 2π)` of a unitary matrix `U ∈ U(N)`, defined so
that `det(U) = exp(i · φ_U)` (`main.tex` Eq. `(detU)`, line 123). -/
noncomputable def detPhase {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) : ℝ :=
  if 0 ≤ Complex.arg (U : Matrix (Fin N) (Fin N) ℂ).det then
    Complex.arg (U : Matrix (Fin N) (Fin N) ℂ).det
  else
    Complex.arg (U : Matrix (Fin N) (Fin N) ℂ).det + 2 * π

/-- `0 ≤ detPhase U`. -/
theorem detPhase_nonneg {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    0 ≤ detPhase U := by
  rw [detPhase]
  split_ifs with h
  · exact h
  · have hlb := Complex.neg_pi_lt_arg (U : Matrix (Fin N) (Fin N) ℂ).det
    linarith [Real.pi_pos]

/-- `detPhase U < 2 * π`. -/
theorem detPhase_lt_two_pi {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    detPhase U < 2 * π := by
  rw [detPhase]
  split_ifs with h
  · have hub := Complex.arg_le_pi (U : Matrix (Fin N) (Fin N) ℂ).det
    linarith [Real.pi_pos]
  · linarith

/-- **Section 2, Eq. `(detU)` (`main.tex:123`)**: `det(U) = exp(i · φ_U)` for every `U ∈ U(N)`. -/
theorem det_eq_exp_I_mul_detPhase {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ).det = Complex.exp (Complex.I * detPhase U) := by
  have hnorm : ‖(U : Matrix (Fin N) (Fin N) ℂ).det‖ = 1 := norm_det_unitary U
  have hpolar := Complex.norm_mul_exp_arg_mul_I (U : Matrix (Fin N) (Fin N) ℂ).det
  rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
  rw [detPhase]
  split_ifs with h
  · rw [mul_comm, hpolar]
  · push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (Complex.arg _ : ℂ), hpolar]
    have h2pi : Complex.exp (Complex.I * (2 * ↑π)) = 1 := by
      rw [show Complex.I * (2 * (π : ℂ)) = 2 * π * Complex.I by ring,
        Complex.exp_two_pi_mul_I]
    rw [h2pi, mul_one]

/-! ### Binary encoding `(Fin t → Bool) ≃ ZMod (2 ^ t)` and `QFT |0⟩ = H^{⊗ t} |0⟩` -/

/-- Binary-to-natural decoding `x ↦ ∑_{m < t} x(m) · 2^m`. -/
def bitStringToNat {t : ℕ} (x : Fin t → Bool) : ℕ :=
  ∑ m : Fin t, if x m then 2 ^ (m : ℕ) else 0

/-- Expansion of `bitStringToNat x` as a finite binary sum. -/
theorem bitStringToNat_eq_sum {t : ℕ} (x : Fin t → Bool) :
    bitStringToNat x = ∑ m : Fin t, if x m then 2 ^ (m : ℕ) else 0 := by
  rfl

/-- `bitStringToNat x < 2 ^ t`. -/
theorem bitStringToNat_lt {t : ℕ} (x : Fin t → Bool) : bitStringToNat x < 2 ^ t := by
  induction t with
  | zero => simp [bitStringToNat]
  | succ t ih =>
    rw [bitStringToNat, Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin t, if x i.castSucc then 2 ^ (i.castSucc : ℕ) else 0) < 2 ^ t := by
      simpa [bitStringToNat] using ih (fun i ↦ x i.castSucc)
    have h2 : (if x (Fin.last t) then 2 ^ (Fin.last t : ℕ) else 0) ≤ 2 ^ t := by
      simp only [Fin.val_last]
      split_ifs <;> omega
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    omega

/-- Testing bit `m` of `bitStringToNat x` recovers `x m`. -/
theorem testBit_bitStringToNat {t : ℕ} (x : Fin t → Bool) (m : Fin t) :
    (bitStringToNat x).testBit (m : ℕ) = x m := by
  induction t with
  | zero => exact m.elim0
  | succ t ih =>
    have hsplit : bitStringToNat x =
        bitStringToNat (fun i : Fin t ↦ x i.castSucc) +
          if x (Fin.last t) then 2 ^ t else 0 := by
      rw [bitStringToNat, Fin.sum_univ_castSucc, bitStringToNat]
      simp [Fin.val_last]
    have hlt : bitStringToNat (fun i : Fin t ↦ x i.castSucc) < 2 ^ t := bitStringToNat_lt _
    rw [hsplit]
    refine Fin.lastCases ?_ (fun i ↦ ?_) m
    · simp only [Fin.val_last]
      cases hx : x (Fin.last t)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (bitStringToNat (fun i : Fin t ↦ x i.castSucc) + 2 ^ t) / 2 ^ t = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv]
        decide
    · simp only [Fin.val_castSucc]
      cases hx : x (Fin.last t)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (fun j ↦ x j.castSucc) i
      · simp only [↓reduceIte]
        have hlt_i : (i : ℕ) < t := i.isLt
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow_split : 2 ^ t = 2 ^ (t - (i : ℕ)) * 2 ^ (i : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt_i)]
        have hdiv : (bitStringToNat (fun j : Fin t ↦ x j.castSucc) + 2 ^ t) / 2 ^ (i : ℕ) =
            bitStringToNat (fun j : Fin t ↦ x j.castSucc) / 2 ^ (i : ℕ) + 2 ^ (t - (i : ℕ)) := by
          rw [hpow_split, Nat.add_mul_div_right _ _ (by positivity)]
        have heven : 2 ^ (t - (i : ℕ)) % 2 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, t - (i : ℕ) = k + 1 := ⟨t - (i : ℕ) - 1, by omega⟩
          rw [hk, pow_succ, Nat.mul_mod_left]
        rw [hdiv, Nat.add_mod, heven, add_zero, Nat.mod_mod]
        simpa [Nat.testBit_eq_decide_div_mod_eq] using ih (fun j ↦ x j.castSucc) i

/-- Reconstructing a natural number `n < 2 ^ t` from its lowest `t` bits. -/
theorem bitStringToNat_testBit {t n : ℕ} (hn : n < 2 ^ t) :
    bitStringToNat (fun m : Fin t ↦ n.testBit (m : ℕ)) = n := by
  induction t generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this
    simp [bitStringToNat]
  | succ t ih =>
    have hsplit : bitStringToNat (fun m : Fin (t + 1) ↦ n.testBit (m : ℕ)) =
        bitStringToNat (fun m : Fin t ↦ (n % 2 ^ t).testBit (m : ℕ)) +
          if n.testBit t then 2 ^ t else 0 := by
      rw [bitStringToNat, Fin.sum_univ_castSucc, bitStringToNat]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Nat.testBit_mod_two_pow]
      simp [i.isLt]
    rw [hsplit, ih (Nat.mod_lt n (by positivity))]
    have hq : n / 2 ^ t < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hn
    have hbit : n.testBit t = decide (n / 2 ^ t = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod : (n / 2 ^ t) % 2 = n / 2 ^ t := Nat.mod_eq_of_lt hq
      rw [hmod]
    rw [hbit]
    have hdivmod := Nat.mod_add_div n (2 ^ t)
    have hq_cases : n / 2 ^ t = 0 ∨ n / 2 ^ t = 1 := by
      generalize n / 2 ^ t = q at hq
      omega
    rcases hq_cases with h0 | h1
    · rw [h0] at hdivmod ⊢
      rw [show decide (0 = 1) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith
    · rw [h1] at hdivmod ⊢
      rw [show decide (1 = 1) = true by decide]
      simp only [↓reduceIte]
      linarith

/-- Canonical binary encoding `(Fin t → Bool) ≃ ZMod (2 ^ t)` matching a `t`-qubit register. -/
def bitStringEquivZMod (t : ℕ) : (Fin t → Bool) ≃ ZMod (2 ^ t) where
  toFun x := (bitStringToNat x : ZMod (2 ^ t))
  invFun j := fun m ↦ j.val.testBit (m : ℕ)
  left_inv x := by
    funext m
    dsimp only
    have hval : ((bitStringToNat x : ZMod (2 ^ t))).val = bitStringToNat x :=
      ZMod.val_natCast_of_lt (bitStringToNat_lt x)
    rw [hval, testBit_bitStringToNat]
  right_inv j := by
    dsimp only
    have : NeZero (2 ^ t) := ⟨by positivity⟩
    rw [bitStringToNat_testBit (ZMod.val_lt j), ZMod.natCast_zmod_val]

/-- The `ZMod (2^t)` value of `bitStringEquivZMod t x` equals `bitStringToNat x`. -/
theorem val_bitStringEquivZMod (t : ℕ) (x : Fin t → Bool) :
    (bitStringEquivZMod t x).val = bitStringToNat x :=
  ZMod.val_natCast_of_lt (bitStringToNat_lt x)

/-- Applying `Cslib.Quantum.qft (2 ^ t)` to `|0⟩` produces the uniform superposition over
`ZMod (2 ^ t)` (Table 1 row 3, `main.tex:148`). -/
theorem qft_ket_zero_apply (t : ℕ) (j : ZMod (2 ^ t)) :
    (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0)).ofLp j =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  simp only [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, Cslib.Quantum.ket_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, Cslib.Quantum.qft_apply,
    AddChar.map_zero_eq_one]
  norm_cast

/-- **Section 3, QFT on `|0⟩` (`main.tex:148,199`)**: applying `QFT` to `|0⟩` agrees amplitude by
amplitude with applying `H^{⊗ t}` (`Cslib.Quantum.hadamardTransform`) to `|0, ..., 0⟩`. -/
theorem qft_ket_zero_eq_hadamardTransform (t : ℕ) (j : ZMod (2 ^ t)) :
    (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0)).ofLp j =
      (Cslib.Quantum.hadamardTransform (Equiv.prodPUnit (Fin t → Bool)).symm
        (Cslib.Quantum.ket (fun _ : Fin t ↦ false))).ofLp ((bitStringEquivZMod t).symm j) := by
  rw [qft_ket_zero_apply, Cslib.Quantum.hadamardTransform_ket]
  simp only [Equiv.prodPUnit_symm_apply, ↓reduceIte, Fintype.card_fin]
  have hdot : (fun _ : Fin t ↦ false) ⬝ᵥ (bitStringEquivZMod t).symm j = false := by
    unfold dotProduct
    exact Finset.sum_eq_zero fun _ _ ↦ by
      change (0 : Bool) * _ = (0 : Bool)
      exact zero_mul _
  rw [hdot, Cslib.BitString.signVal_false]
  simp

/-! ### Controlled unitary powers and `t * N` gate decomposition (`Fig:QDE`) -/

section ControlledUnitaries

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The controlled-power unitary `|j⟩|ψ⟩ ↦ |j⟩ (W^{j}) |ψ⟩` on `ZMod (2 ^ t) × κ`. -/
noncomputable def controlledPow (W : Matrix.unitaryGroup κ ℂ) (t : ℕ) :
    Matrix.unitaryGroup (ZMod (2 ^ t) × κ) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1 = q.1 then ((W ^ p.1.val : Matrix.unitaryGroup κ ℂ) : Matrix κ κ ℂ) p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨j, y⟩ ⟨j', x⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hjj : j = j'
    · subst hjj
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (W ^ j.val).2) y) x
        simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hunit
      · intro l _ hl
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        simp [Ne.symm hl]
      · intro hnot
        exact (hnot (Finset.mem_univ j)).elim
    · have hneq : (j, y) ≠ (j', x) := fun h ↦ hjj (congrArg Prod.fst h)
      simp only [hneq, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hjl : j = l
      · subst hjl
        simp [Ne.symm hjj]
      · simp [hjl]⟩

/-- Entrywise formula for `controlledPow W t`. -/
theorem controlledPow_apply (W : Matrix.unitaryGroup κ ℂ) (t : ℕ) (p q : ZMod (2 ^ t) × κ) :
    (controlledPow W t : Matrix (ZMod (2 ^ t) × κ) (ZMod (2 ^ t) × κ) ℂ) p q =
      if p.1 = q.1 then ((W ^ p.1.val : Matrix.unitaryGroup κ ℂ) : Matrix κ κ ℂ) p.2 q.2
      else 0 := by
  rfl

/-- Single-bit controlled unitary: controlled on bit `m` of Register 1 (`j.val.testBit m`),
apply `V` to Register 2. -/
noncomputable def singleBitControlled (t : ℕ) (m : Fin t) (V : Matrix.unitaryGroup κ ℂ) :
    Matrix.unitaryGroup (ZMod (2 ^ t) × κ) ℂ :=
  ⟨Matrix.of fun p q ↦
      if p.1 = q.1 then
        if p.1.val.testBit (m : ℕ) then (V : Matrix κ κ ℂ) p.2 q.2
        else if p.2 = q.2 then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨j, y⟩ ⟨j', x⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hjj : j = j'
    · subst hjj
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        cases hbit : j.val.testBit (m : ℕ)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_eq_single y]
          · by_cases hyx : y = x <;> simp [hyx, eq_comm]
          · intro z _ hz
            simp [Ne.symm hz]
          · intro hnot
            exact (hnot (Finset.mem_univ y)).elim
        · simp only [↓reduceIte]
          have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) y) x
          simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hunit
      · intro l _ hl
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        simp [Ne.symm hl]
      · intro hnot
        exact (hnot (Finset.mem_univ j)).elim
    · have hneq : (j, y) ≠ (j', x) := fun h ↦ hjj (congrArg Prod.fst h)
      simp only [hneq, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hjl : j = l
      · subst hjl
        simp [Ne.symm hjj]
      · simp [hjl]⟩

/-- Entrywise formula for `singleBitControlled t m V`. -/
theorem singleBitControlled_apply (t : ℕ) (m : Fin t) (V : Matrix.unitaryGroup κ ℂ)
    (p q : ZMod (2 ^ t) × κ) :
    (singleBitControlled t m V : Matrix (ZMod (2 ^ t) × κ) (ZMod (2 ^ t) × κ) ℂ) p q =
      if p.1 = q.1 then
        if p.1.val.testBit (m : ℕ) then (V : Matrix κ κ ℂ) p.2 q.2
        else if p.2 = q.2 then 1 else 0
      else 0 := by
  rfl

/-- Block-diagonal unitary constructor on `ZMod (2 ^ t) × κ`: applies `F j` to Register 2
conditioned on Register 1 being `|j⟩`. -/
noncomputable def blockDiagUnitary (t : ℕ) (F : ZMod (2 ^ t) → Matrix.unitaryGroup κ ℂ) :
    Matrix.unitaryGroup (ZMod (2 ^ t) × κ) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1 = q.1 then (F p.1 : Matrix κ κ ℂ) p.2 q.2 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨j, y⟩ ⟨j', x⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hjj : j = j'
    · subst hjj
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (F j).2) y) x
        simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hunit
      · intro l _ hl
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        simp [Ne.symm hl]
      · intro hnot
        exact (hnot (Finset.mem_univ j)).elim
    · have hneq : (j, y) ≠ (j', x) := fun h ↦ hjj (congrArg Prod.fst h)
      simp only [hneq, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hjl : j = l
      · subst hjl
        simp [Ne.symm hjj]
      · simp [hjl]⟩

/-- Multiplication of block-diagonal unitaries acts pointwise on blocks. -/
theorem blockDiagUnitary_mul (t : ℕ) (F G : ZMod (2 ^ t) → Matrix.unitaryGroup κ ℂ) :
    blockDiagUnitary t F * blockDiagUnitary t G = blockDiagUnitary t (fun j ↦ F j * G j) := by
  apply Subtype.ext
  ext ⟨j, y⟩ ⟨j', x⟩
  change ((blockDiagUnitary t F : Matrix (ZMod (2 ^ t) × κ) (ZMod (2 ^ t) × κ) ℂ) *
      (blockDiagUnitary t G : Matrix (ZMod (2 ^ t) × κ) (ZMod (2 ^ t) × κ) ℂ)) (j, y) (j', x) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ l : ZMod (2 ^ t), ∑ z : κ,
      (if j = l then (F j : Matrix κ κ ℂ) y z else 0) *
      (if l = j' then (G l : Matrix κ κ ℂ) z x else 0)) =
    if j = j' then ((F j * G j : Matrix.unitaryGroup κ ℂ) : Matrix κ κ ℂ) y x else 0
  rw [Finset.sum_eq_single j]
  · by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte, UnitaryGroup.mul_val, Matrix.mul_apply]
    · simp only [hjj, ↓reduceIte, mul_zero, sum_const_zero]
  · intro l _ hl
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp [Ne.symm hl]
  · intro hnot
    exact (hnot (Finset.mem_univ j)).elim

/-- `blockDiagUnitary` of the constant identity block is `1`. -/
theorem blockDiagUnitary_one (t : ℕ) :
    blockDiagUnitary t (fun _ : ZMod (2 ^ t) ↦ (1 : Matrix.unitaryGroup κ ℂ)) = 1 := by
  apply Subtype.ext
  ext ⟨j, y⟩ ⟨j', x⟩
  change (if j = j' then (1 : Matrix κ κ ℂ) y x else 0) =
    (1 : Matrix (ZMod (2 ^ t) × κ) (ZMod (2 ^ t) × κ) ℂ) (j, y) (j', x)
  by_cases hjj : j = j'
  · subst hjj
    simp [Matrix.one_apply]
  · have hneq : (j, y) ≠ (j', x) := fun h ↦ hjj (congrArg Prod.fst h)
    simp [hjj, hneq]

/-- `blockDiagUnitary` as a monoid homomorphism from `ZMod (2 ^ t) → unitaryGroup κ ℂ`. -/
noncomputable def blockDiagUnitaryHom (t : ℕ) :
    (ZMod (2 ^ t) → Matrix.unitaryGroup κ ℂ) →* Matrix.unitaryGroup (ZMod (2 ^ t) × κ) ℂ where
  toFun := blockDiagUnitary t
  map_one' := blockDiagUnitary_one t
  map_mul' F G := (blockDiagUnitary_mul t F G).symm

/-- `singleBitControlled t m V` is a block-diagonal unitary applying `V` iff bit `m` is set. -/
theorem singleBitControlled_eq_blockDiag (t : ℕ) (m : Fin t) (V : Matrix.unitaryGroup κ ℂ) :
    singleBitControlled t m V =
      blockDiagUnitary t (fun j ↦ if j.val.testBit (m : ℕ) then V else 1) := by
  apply Subtype.ext
  ext ⟨j, y⟩ ⟨j', x⟩
  change (if j = j' then
      if j.val.testBit (m : ℕ) then (V : Matrix κ κ ℂ) y x
      else if y = x then 1 else 0 else 0) =
    if j = j' then ((if j.val.testBit (m : ℕ) then V else 1 : Matrix.unitaryGroup κ ℂ) :
      Matrix κ κ ℂ) y x else 0
  by_cases hjj : j = j'
  · subst hjj
    cases j.val.testBit (m : ℕ) <;> simp [Matrix.one_apply]
  · simp [hjj]

/-- **Binary gate factorization (`Fig:QDE`, `main.tex:168-179`)**:
`controlledPow W t` equals the ordered product of the `t` single-qubit controlled-`W^{2^m}`
unitaries for `m = 0, ..., t - 1`. -/
theorem controlledPow_eq_list_prod_singleBitControlled (W : Matrix.unitaryGroup κ ℂ) (t : ℕ) :
    controlledPow W t =
      ((List.finRange t).map fun m ↦ singleBitControlled t m (W ^ (2 ^ (m : ℕ)))).prod := by
  have h1 : ((List.finRange t).map fun m : Fin t ↦ singleBitControlled t m (W ^ (2 ^ m.val))).prod =
      blockDiagUnitaryHom t
        ((List.finRange t).map fun (m : Fin t) ↦
          fun j : ZMod (2 ^ t) ↦ if j.val.testBit m.val then W ^ (2 ^ m.val) else 1).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun m _ ↦ ?_
    exact singleBitControlled_eq_blockDiag t m (W ^ (2 ^ m.val))
  rw [h1]
  have hctrl : controlledPow W t = blockDiagUnitaryHom t (fun j ↦ W ^ j.val) := by
    apply Subtype.ext
    ext ⟨j, y⟩ ⟨j', x⟩
    simp only [blockDiagUnitaryHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rfl
  rw [hctrl]
  congr 1
  funext j
  have hprod : (((List.finRange t).map fun (m : Fin t) ↦
      fun j' : ZMod (2 ^ t) ↦ if j'.val.testBit m.val then W ^ (2 ^ m.val) else 1).prod) j =
      ((List.finRange t).map fun (m : Fin t) ↦
        if j.val.testBit m.val then W ^ (2 ^ m.val) else 1).prod := by
    have hev := map_list_prod (Pi.evalMonoidHom (fun _ : ZMod (2 ^ t) ↦ Matrix.unitaryGroup κ ℂ) j)
      ((List.finRange t).map fun (m : Fin t) ↦
        fun j' : ZMod (2 ^ t) ↦ if j'.val.testBit m.val then W ^ (2 ^ m.val) else 1)
    rw [List.map_map] at hev
    exact hev
  rw [hprod]
  have hpow_list : ∀ l : List (Fin t),
      (l.map fun m : Fin t ↦ if j.val.testBit m.val then W ^ (2 ^ m.val) else 1).prod =
        W ^ (l.map fun m : Fin t ↦ if j.val.testBit m.val then 2 ^ m.val else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
      cases j.val.testBit a.val
      · simp
      · simp
  rw [hpow_list]
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hsum : ((List.finRange t).map fun m : Fin t ↦
      if j.val.testBit m.val then 2 ^ m.val else 0).sum = j.val := by
    have hfin : ((List.finRange t).map fun m : Fin t ↦
        if j.val.testBit m.val then 2 ^ m.val else 0).sum =
        bitStringToNat (fun m : Fin t ↦ j.val.testBit m.val) := by
      rw [bitStringToNat, ← Fin.sum_univ_def]
    rw [hfin, bitStringToNat_testBit (ZMod.val_lt j)]
  rw [hsum]

/-- Action of `controlledPow W t` on a product state `|j⟩ ⊗ |ψ⟩`. -/
theorem controlledPow_prodState_ket (W : Matrix.unitaryGroup κ ℂ) (t : ℕ)
    (j : ZMod (2 ^ t)) (ψ : EuclideanSpace ℂ κ) :
    Cslib.Quantum.unitaryEquiv (controlledPow W t)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket j) ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket j)
        (Cslib.Quantum.unitaryEquiv (W ^ j.val) ψ) := by
  ext ⟨j', y⟩
  simp only [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, controlledPow_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · by_cases hjj : j' = j
    · subst hjj
      simp only [↓reduceIte, one_mul]
    · simp only [hjj, ↓reduceIte, zero_mul, sum_const_zero]
  · intro l _ hl
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [hl]
  · intro hnot
    exact (hnot (Finset.mem_univ j)).elim

/-- Action of `controlledPow W t` on a superposition `(∑ j, c j |j⟩) ⊗ |ψ⟩` where `ψ` is an
eigenstate of `W` with eigenvalue `λ`. -/
theorem controlledPow_prodState_eigenstate (W : Matrix.unitaryGroup κ ℂ) (t : ℕ)
    (φVec : EuclideanSpace ℂ (ZMod (2 ^ t))) (ψ : EuclideanSpace ℂ κ) (lam : ℂ)
    (heig : Cslib.Quantum.unitaryEquiv W ψ = lam • ψ) :
    Cslib.Quantum.unitaryEquiv (controlledPow W t) (Cslib.Quantum.prodState φVec ψ) =
      Cslib.Quantum.prodState
        (WithLp.toLp 2 fun j : ZMod (2 ^ t) ↦ lam ^ j.val * φVec.ofLp j) ψ := by
  have heig_pow : ∀ m : ℕ, Cslib.Quantum.unitaryEquiv (W ^ m) ψ = (lam ^ m) • ψ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Cslib.Quantum.unitaryEquiv_mul, heig, map_smul, ih, smul_smul, mul_comm,
        pow_succ]
  have hdecomp : φVec = ∑ j : ZMod (2 ^ t), φVec.ofLp j • Cslib.Quantum.ket j :=
    (Cslib.Quantum.sum_smul_ket φVec).symm
  ext ⟨j', y⟩
  conv_lhs => rw [hdecomp]
  have hprod_sum : Cslib.Quantum.prodState
      (∑ j : ZMod (2 ^ t), φVec.ofLp j • Cslib.Quantum.ket j) ψ =
      ∑ j : ZMod (2 ^ t), φVec.ofLp j • Cslib.Quantum.prodState (Cslib.Quantum.ket j) ψ := by
    ext ⟨a, b⟩
    simp [Cslib.Quantum.prodState_apply]
  rw [hprod_sum, map_sum]
  simp only [map_smul, controlledPow_prodState_ket, heig_pow, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single j']
  · simp only [↓reduceIte, one_mul]
    ring
  · intro j _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_univ j')).elim

end ControlledUnitaries

/-! ### Qudit-local factorization of `U^{⊗ N}` into `N` individual `U` gates (`main.tex:212`) -/

/-- A single-qudit unitary gate acting as `V ∈ U(N)` on qudit `r : Fin N` and as the identity on
all other `N - 1` qudits of Register 2. -/
noncomputable def quditGate {N : ℕ} (r : Fin N) (V : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.unitaryGroup (Fin N → Fin N) ℂ :=
  ⟨Matrix.of fun u w ↦
      if ∀ k : Fin N, k ≠ r → u k = w k then (V : Matrix (Fin N) (Fin N) ℂ) (u r) (w r)
      else 0, by
    classical
    rw [Matrix.mem_unitaryGroup_iff]
    ext u w
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hoff : ∀ k : Fin N, k ≠ r → u k = w k
    · have hsum : (∑ z : Fin N → Fin N,
          (if ∀ k : Fin N, k ≠ r → u k = z k then (V : Matrix _ _ ℂ) (u r) (z r) else 0) *
          star (if ∀ k : Fin N, k ≠ r → w k = z k then (V : Matrix _ _ ℂ) (w r) (z r) else 0)) =
          ∑ a : Fin N, (V : Matrix _ _ ℂ) (u r) a * star ((V : Matrix _ _ ℂ) (w r) a) := by
        have hsub : (∑ z : Fin N → Fin N,
            (if ∀ k : Fin N, k ≠ r → u k = z k then (V : Matrix _ _ ℂ) (u r) (z r) else 0) *
            star (if ∀ k : Fin N, k ≠ r → w k = z k then (V : Matrix _ _ ℂ) (w r) (z r) else 0)) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin N → Fin N ↦ ∀ k, k ≠ r → u k = z k),
              (V : Matrix _ _ ℂ) (u r) (z r) * star ((V : Matrix _ _ ℂ) (w r) (z r)) := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun z _ ↦ ?_
          by_cases hz : ∀ k, k ≠ r → u k = z k
          · have hzw : ∀ k, k ≠ r → w k = z k := fun k hk ↦ (hoff k hk).symm.trans (hz k hk)
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hzw).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), zero_mul,
              ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
        rw [hsub]
        refine Finset.sum_bij (fun z _ ↦ z r) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro z₁ hz₁ z₂ hz₂ hzr
          funext k
          by_cases hkr : k = r
          · subst hkr; exact hzr
          · exact ((Finset.mem_filter.mp hz₁).2 k hkr).symm.trans
              ((Finset.mem_filter.mp hz₂).2 k hkr)
        · intro a _
          refine ⟨Function.update u r a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          intro k hk
          simp [Function.update_of_ne hk]
        · intro _ _
          rfl
      rw [hsum]
      have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) (u r)) (w r)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hunit
      rw [hunit]
      by_cases hur : u r = w r
      · have huw : u = w := funext fun k ↦ if hkr : k = r then hkr ▸ hur else hoff k hkr
        simp [huw]
      · have huw : u ≠ w := fun h ↦ hur (congrFun h r)
        simp [hur, huw]
    · have huw : u ≠ w := fun h ↦ hoff fun k _ ↦ congrFun h k
      simp only [huw, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzu : ∀ k, k ≠ r → u k = z k
      · have hzw : ¬ ∀ k, k ≠ r → w k = z k := fun h ↦
          hoff fun k hk ↦ (hzu k hk).trans (h k hk).symm
        simp only [hzw, ↓reduceIte, star_zero, mul_zero]
      · simp only [hzu, ↓reduceIte, zero_mul]⟩

/-- Entrywise formula for `quditGate r V`. -/
theorem quditGate_apply {N : ℕ} (r : Fin N) (V : Matrix.unitaryGroup (Fin N) ℂ)
    (u w : Fin N → Fin N) :
    (quditGate r V : Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ) u w =
      if ∀ k : Fin N, k ≠ r → u k = w k then (V : Matrix (Fin N) (Fin N) ℂ) (u r) (w r)
      else 0 := by
  rfl

/-- `tensorPowerUnitary V` equals the product of the `N` single-qudit gates `quditGate r V`
acting on qudits `r = 0, ..., N - 1` (`main.tex:212`). -/
theorem tensorPowerUnitary_eq_list_prod_quditGate {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ) :
    tensorPowerUnitary V = ((List.finRange N).map fun r ↦ quditGate r V).prod := by
  classical
  have hprefix : ∀ (k : ℕ) (hk : k ≤ N) (u w : Fin N → Fin N),
      ((((List.finRange N).take k).map fun r ↦ quditGate r V).prod :
          Matrix (Fin N → Fin N) (Fin N → Fin N) ℂ) u w =
        if ∀ i : Fin N, k ≤ (i : ℕ) → u i = w i then
          ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
            (V : Matrix (Fin N) (Fin N) ℂ) (u i) (w i)
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ u w
      simp only [List.take_zero, List.map_nil, List.prod_nil, UnitaryGroup.one_val,
        Matrix.one_apply, Nat.zero_le, forall_true_left, Nat.not_lt_zero, Finset.filter_false,
        Finset.prod_empty]
      by_cases h : u = w
      · subst h; simp
      · have hne : ¬ ∀ i : Fin N, u i = w i := fun hall ↦ h (funext hall)
        simp [h, hne]
    | succ k ih =>
      intro hk u w
      let r : Fin N := ⟨k, hk⟩
      have htake : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [r] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [r, List.getElem_finRange]
      rw [htake, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        UnitaryGroup.mul_val, Matrix.mul_apply]
      have hstep := fun z ↦ ih (Nat.le_of_lt hk) u z
      simp_rw [hstep, quditGate_apply]
      by_cases htail : ∀ i : Fin N, k + 1 ≤ (i : ℕ) → u i = w i
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h htail).elim)]
        let z₀ : Fin N → Fin N := Function.update w r (u r)
        rw [Finset.sum_eq_single z₀]
        · have hz1 : ∀ i : Fin N, k ≤ (i : ℕ) → u i = z₀ i := by
            intro i hi
            by_cases hir : i = r
            · subst hir; simp [z₀]
            · have hi' : k + 1 ≤ (i : ℕ) := by
                have : (i : ℕ) ≠ k := fun h ↦ hir (Fin.ext h)
                omega
              simp [z₀, Function.update_of_ne hir, htail i hi']
          have hz2 : ∀ i : Fin N, i ≠ r → z₀ i = w i := by
            intro i hi
            simp [z₀, Function.update_of_ne hi]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hz1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hz2).elim)]
          have hz0r : z₀ r = u r := Function.update_self r (u r) w
          rw [hz0r]
          have hfilt : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k + 1) =
              insert r (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
              r]
            omega
          have hr_not : r ∉ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k) := by
            simp [r]
          rw [hfilt, Finset.prod_insert hr_not, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hir : i ≠ r := by
            intro h
            exact hr_not (h ▸ hi)
          have hz0i : z₀ i = w i := Function.update_of_ne hir (u r) w
          rw [hz0i]
        · intro z _ hzne
          by_cases hz1 : ∀ i : Fin N, k ≤ (i : ℕ) → u i = z i
          · by_cases hz2 : ∀ i : Fin N, i ≠ r → z i = w i
            · exfalso
              apply hzne
              funext i
              by_cases hir : i = r
              · subst hir
                simp [z₀, (hz1 r (le_refl k)).symm]
              · simp [z₀, Function.update_of_ne hir, hz2 i hir]
            · simp only [hz2, ↓reduceIte, mul_zero]
          · simp only [hz1, ↓reduceIte, zero_mul]
        · intro hnot
          exact (hnot (Finset.mem_univ z₀)).elim
      · simp only [htail, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hz1 : ∀ i : Fin N, k ≤ (i : ℕ) → u i = z i
        · have hz2 : ¬ ∀ i : Fin N, i ≠ r → z i = w i := by
            intro h2
            apply htail
            intro i hi
            have hir : i ≠ r := fun h ↦ by
              have : (i : ℕ) = k := congrArg Fin.val h
              omega
            exact (hz1 i (by omega)).trans (h2 i hir)
          simp only [hz2, ↓reduceIte, mul_zero]
        · simp only [hz1, ↓reduceIte, zero_mul]
  apply Subtype.ext
  ext u w
  have hfull := hprefix N (le_refl N) u w
  have htakeN : (List.finRange N).take N = List.finRange N :=
    List.take_of_length_le (by simp)
  rw [htakeN] at hfull
  rw [coe_tensorPowerUnitary, tensorPowerMatrix_apply, hfull]
  have hvac : ∀ i : Fin N, N ≤ (i : ℕ) → u i = w i := fun i hi ↦ (Nat.not_lt_of_ge hi i.isLt).elim
  have hall : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < N) = Finset.univ := by
    ext i
    simp
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hvac).elim), hall]

/-- **Section 2 & 3 (`Tab:QDE`, `Fig:QDE`, `main.tex:151,212`)**:
The controlled-`U^{⊗ N}` block of QDE decomposes into `t * N` single-qubit controlled-`U^{2^m}`
gates acting on one control qubit `m : Fin t` and one target qudit `r : Fin N`. -/
theorem controlledPow_tensorPower_eq_prod_qudit {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (t : ℕ) :
    controlledPow (tensorPowerUnitary U) t =
      ((List.finRange t).map fun m ↦
        ((List.finRange N).map fun r ↦
          singleBitControlled t m (quditGate r (U ^ (2 ^ (m : ℕ))))).prod).prod := by
  rw [controlledPow_eq_list_prod_singleBitControlled]
  congr 1
  refine List.map_congr_left fun m _ ↦ ?_
  rw [← tensorPowerUnitary_pow, tensorPowerUnitary_eq_list_prod_quditGate,
    singleBitControlled_eq_blockDiag]
  have hfactor : ∀ l : List (Matrix.unitaryGroup (Fin N → Fin N) ℂ),
      blockDiagUnitary t (fun j ↦ if j.val.testBit (m : ℕ) then l.prod else 1) =
        (l.map fun V ↦ singleBitControlled t m V).prod := by
    intro l
    induction l with
    | nil =>
      simp only [List.prod_nil, ite_self, List.map_nil]
      exact blockDiagUnitary_one t
    | cons V l ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, singleBitControlled_eq_blockDiag,
        blockDiagUnitary_mul]
      congr 1
      funext j
      cases j.val.testBit (m : ℕ) <;> simp
  rw [hfactor, List.map_map]
  rfl

/-! ### General Quantum Phase Estimation (`sec:QDEasQPE`) -/

/-- The general `t`-qubit Quantum Phase Estimation unitary on `ZMod (2 ^ t) × κ`:
`(QFT⁻¹ ⊗ I) · cW · (QFT ⊗ I)`. -/
noncomputable def qpeUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Matrix.unitaryGroup κ ℂ) (t : ℕ) : Matrix.unitaryGroup (ZMod (2 ^ t) × κ) ℂ :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ t))⁻¹ *
    controlledPow W t *
    Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ t))

/-- The output amplitude vector of Register 1 after `t`-qubit QPE on an eigenstate with phase
`φ`: amplitude at `|k⟩` is `(1 / 2^t) ∑_{j = 0}^{2^t - 1} exp(i (φ - 2π k / 2^t) j)`
(Table 1 row 6, `main.tex:153`). -/
noncomputable def qpeRegisterState (t : ℕ) (φ : ℝ) : EuclideanSpace ℂ (ZMod (2 ^ t)) :=
  WithLp.toLp 2 fun k ↦
    (1 / (2 ^ t : ℂ)) *
      ∑ j : ZMod (2 ^ t),
        Complex.exp (Complex.I * ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (j.val : ℂ))

/-- Amplitude formula for `qpeRegisterState t φ`. -/
theorem qpeRegisterState_apply (t : ℕ) (φ : ℝ) (k : ZMod (2 ^ t)) :
    (qpeRegisterState t φ).ofLp k =
      (1 / (2 ^ t : ℂ)) *
        ∑ j : ZMod (2 ^ t),
          Complex.exp (Complex.I * ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (j.val : ℂ)) :=
  by rfl

/-- Applying `onFirst V` to a product state `φ ⊗ ψ` gives `(V φ) ⊗ ψ`. -/
theorem onFirst_prodState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix.unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ κ) :
    Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst (κ := κ) V)
        (Cslib.Quantum.prodState φ ψ) =
      Cslib.Quantum.prodState (Cslib.Quantum.unitaryEquiv V φ) ψ := by
  ext ⟨i, k⟩
  have h := congrFun (Cslib.Quantum.kronecker_mulVec_prodState (V : Matrix ι ι ℂ)
    (1 : Matrix κ κ ℂ) φ ψ) (i, k)
  simpa only [Cslib.Quantum.unitaryEquiv_apply, Cslib.Quantum.coe_onFirst,
    Cslib.Quantum.prodState_apply, Matrix.one_mulVec] using h

/-- Entrywise formula for the inverse QFT `(qft N)⁻¹`. -/
theorem qft_inv_apply (N : ℕ) [NeZero N] (k j : ZMod N) :
    (((Cslib.Quantum.qft N)⁻¹ : Matrix.unitaryGroup (ZMod N) ℂ) :
        Matrix (ZMod N) (ZMod N) ℂ) k j =
      Complex.exp (-(2 * π * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ))) /
        (Real.sqrt N : ℂ) := by
  have hstar : (((Cslib.Quantum.qft N)⁻¹ : Matrix.unitaryGroup (ZMod N) ℂ) :
      Matrix (ZMod N) (ZMod N) ℂ) k j =
      star ((Cslib.Quantum.qft N : Matrix (ZMod N) (ZMod N) ℂ) j k) := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_apply]
  rw [hstar, Cslib.Quantum.qft_apply_eq_exp, Complex.star_def, map_div₀, ← Complex.exp_conj,
    Complex.conj_ofReal]
  congr 2
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- **General QPE Eigenstate Theorem (`sec:QDEasQPE`)**: applying `qpeUnitary W t` to
`|0⟩ ⊗ |ψ⟩` where `W |ψ⟩ = exp(i φ) |ψ⟩` leaves Register 2 in `|ψ⟩` and Register 1 in
`qpeRegisterState t φ`. -/
theorem qpeUnitary_apply_eigenstate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Matrix.unitaryGroup κ ℂ) (t : ℕ) (ψ : EuclideanSpace ℂ κ) (φ : ℝ)
    (heig : Cslib.Quantum.unitaryEquiv W ψ = Complex.exp (Complex.I * φ) • ψ) :
    Cslib.Quantum.unitaryEquiv (qpeUnitary W t)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket 0) ψ) =
      Cslib.Quantum.prodState (qpeRegisterState t φ) ψ := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [qpeUnitary, Cslib.Quantum.unitaryEquiv_mul, Cslib.Quantum.unitaryEquiv_mul,
    onFirst_prodState, controlledPow_prodState_eigenstate W t _ ψ (Complex.exp (Complex.I * φ))
      heig, onFirst_prodState]
  congr 1
  ext k
  rw [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, qpeRegisterState_apply,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [qft_inv_apply, qft_ket_zero_apply]
  have hpow : Complex.exp (Complex.I * (φ : ℂ)) ^ j.val =
      Complex.exp (Complex.I * (φ : ℂ) * (j.val : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hsqrt : ((Real.sqrt (2 ^ t : ℕ) : ℝ) : ℂ)⁻¹ * (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) =
      1 / (2 ^ t : ℂ) := by
    have h1 : (Real.sqrt (2 ^ t : ℕ) : ℝ) = Real.sqrt (2 ^ t) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity), one_div]
    push_cast
    rfl
  rw [hpow, div_eq_mul_inv]
  calc Complex.exp (-(2 * π * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ t : ℕ))) *
        (Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (φ : ℂ) * (j.val : ℂ)) * (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ))
      = ((Real.sqrt (2 ^ t : ℕ) : ℂ)⁻¹ * (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (φ : ℂ) * (j.val : ℂ)) *
            Complex.exp (-(2 * π * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (2 ^ t : ℕ)))) := by
        ring
    _ = (1 / (2 ^ t : ℂ)) *
          Complex.exp (Complex.I * ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) *
            (j.val : ℂ)) := by
        rw [hsqrt, ← Complex.exp_add]
        congr 2
        push_cast
        ring

/-! ### Step-by-step QDE states (Table 1 `Tab:QDE`, `main.tex:146-154`) & QPE Equivalence -/

/-- Table 1, Row 2 (`Orh.n.`): Register 1 in `|0⟩`, Register 2 in `|0, 1, ..., N - 1⟩`
(written `|0⟩ |1, ..., N⟩` in 1-indexed paper notation, `main.tex:147`). -/
noncomputable def qdeAfterOrthonorm (N t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N)) :=
  Cslib.Quantum.prodState (Cslib.Quantum.ket 0) (Cslib.Quantum.ket id)

/-- Table 1, Row 3 (`QFT`): applying `QFT` (equivalently `H^{⊗ t}`) to Register 1
(`main.tex:148`). -/
noncomputable def qdeAfterQFT (N t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N)) :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ t)))
    (qdeAfterOrthonorm N t)

/-- Table 1, Row 4 (`Asym`): Register 2 antisymmetrized to `|ASYM⟩` (`main.tex:149`). -/
noncomputable def qdeAfterAsym (N t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N)) :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  Cslib.Quantum.prodState
    (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0))
    (asymState N)

/-- Table 1, Row 5 (`cU^{⊗ N}`): controlled applications of `(U^{2^m})^{⊗ N}` (`main.tex:151`). -/
noncomputable def qdeAfterCtrlU {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N)) :=
  Cslib.Quantum.unitaryEquiv (controlledPow (tensorPowerUnitary U) t) (qdeAfterAsym N t)

/-- Table 1, Row 6 (`QFT⁻¹`): final state of the QDE algorithm before measuring Register 1
(`main.tex:153`). -/
noncomputable def qdeFinalState {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ) :
    EuclideanSpace ℂ (ZMod (2 ^ t) × (Fin N → Fin N)) :=
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ t))⁻¹)
    (qdeAfterCtrlU U t)

/-- **Table 1, Row 3 (`main.tex:148`)**:
`qdeAfterQFT N t = (1 / √(2^t)) ∑_j |j⟩ ⊗ |1, ..., N⟩`. -/
theorem qdeAfterQFT_eq (N t : ℕ) :
    qdeAfterQFT N t =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
        ∑ j : ZMod (2 ^ t), Cslib.Quantum.prodState (Cslib.Quantum.ket j) (Cslib.Quantum.ket id) :=
  by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [qdeAfterQFT, qdeAfterOrthonorm, onFirst_prodState]
  ext ⟨j', w⟩
  simp only [Cslib.Quantum.prodState_apply, qft_ket_zero_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single j']
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_univ j')).elim

/-- **Table 1, Row 4 (`main.tex:149`)**:
`qdeAfterAsym N t = (1 / √(2^t)) ∑_j |j⟩ ⊗ |ASYM⟩`. -/
theorem qdeAfterAsym_eq (N t : ℕ) :
    qdeAfterAsym N t =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
        ∑ j : ZMod (2 ^ t), Cslib.Quantum.prodState (Cslib.Quantum.ket j) (asymState N) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [qdeAfterAsym]
  ext ⟨j', w⟩
  simp only [Cslib.Quantum.prodState_apply, qft_ket_zero_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single j']
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_univ j')).elim

/-- **Table 1, Row 5 (`main.tex:151-152`)**:
`qdeAfterCtrlU U t = (1 / √(2^t)) ∑_j exp(i φ_U j) |j⟩ ⊗ |ASYM⟩`. -/
theorem qdeAfterCtrlU_eq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ) :
    qdeAfterCtrlU U t =
      (((Real.sqrt (2 ^ t))⁻¹ : ℝ) : ℂ) •
        ∑ j : ZMod (2 ^ t),
          Complex.exp (Complex.I * (detPhase U : ℂ) * (j.val : ℂ)) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket j) (asymState N) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have heig : Cslib.Quantum.unitaryEquiv (tensorPowerUnitary U) (asymState N) =
      Complex.exp (Complex.I * detPhase U) • asymState N := by
    rw [tensorPowerUnitary_asymState, det_eq_exp_I_mul_detPhase]
  rw [qdeAfterCtrlU, qdeAfterAsym,
    controlledPow_prodState_eigenstate (tensorPowerUnitary U) t _ (asymState N) _ heig]
  ext ⟨j', w⟩
  simp only [Cslib.Quantum.prodState_apply, qft_ket_zero_apply, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single j']
  · simp only [↓reduceIte, one_mul, ← Complex.exp_nat_mul]
    have hmul : (j'.val : ℂ) * (Complex.I * (detPhase U : ℂ)) =
        Complex.I * (detPhase U : ℂ) * (j'.val : ℂ) := by ring
    rw [hmul]
    ring
  · intro j _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_univ j')).elim

/-- **Section 4 (`sec:QDEasQPE`, `main.tex:223-229`)**: QDE is a special case of QPE for
`U^{⊗ N}` applied to the `U`-independent eigenstate `|ASYM⟩`. -/
theorem qdeFinalState_eq_qpeUnitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ) :
    qdeFinalState U t =
      Cslib.Quantum.unitaryEquiv (qpeUnitary (tensorPowerUnitary U) t)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket 0) (asymState N)) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [qdeFinalState, qdeAfterCtrlU, qdeAfterAsym, qpeUnitary,
    Cslib.Quantum.unitaryEquiv_mul, Cslib.Quantum.unitaryEquiv_mul, onFirst_prodState]

/-- **Table 1, Row 6 (`main.tex:153`)**:
`qdeFinalState U t = ((1 / 2^t) ∑_{j,k} exp(i (φ_U - 2π k / 2^t) j) |k⟩) ⊗ |ASYM⟩`. -/
theorem qdeFinalState_eq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ) :
    qdeFinalState U t =
      Cslib.Quantum.prodState (qpeRegisterState t (detPhase U)) (asymState N) := by
  rw [qdeFinalState_eq_qpeUnitary]
  refine qpeUnitary_apply_eigenstate (tensorPowerUnitary U) t (asymState N) (detPhase U) ?_
  rw [tensorPowerUnitary_asymState, det_eq_exp_I_mul_detPhase]

/-- The final QDE state has unit norm. -/
theorem norm_qdeFinalState {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ) :
    ‖qdeFinalState U t‖ = 1 := by
  rw [qdeFinalState_eq_qpeUnitary, (Cslib.Quantum.unitaryEquiv _).norm_map,
    Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, norm_asymState, mul_one]

/-- The marginal probability of measuring outcome `k : ZMod (2 ^ t)` on Register 1 in the QDE
algorithm (Table 1, Row 7, `main.tex:154`). -/
noncomputable def qdeMeasureProb {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ)
    (k : ZMod (2 ^ t)) : ℝ :=
  ‖(qpeRegisterState t (detPhase U)).ofLp k‖ ^ 2

/-- `qdeMeasureProb U t k` coincides with the Register-1 marginal of `Cslib.Quantum.measure`
applied to `qdeFinalState U t`. -/
theorem measure_map_fst_qdeFinalState {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ)
    (k : ZMod (2 ^ t)) :
    (Cslib.Quantum.measure (qdeFinalState U t) (norm_qdeFinalState U t)).map Prod.fst k =
      ENNReal.ofReal (qdeMeasureProb U t k) := by
  rw [Cslib.Quantum.measure_map_fst_apply, qdeFinalState_eq, Cslib.Quantum.condState_prodState,
    norm_smul, norm_asymState, mul_one, qdeMeasureProb]

/-- **Table 1, Row 7 (`main.tex:154`)**: conditioned on any measurement outcome `k` with nonzero
probability on Register 1, Register 2 remains in `|ASYM⟩` (up to global phase). -/
theorem postMeasure_qdeFinalState {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ)
    (k : ZMod (2 ^ t)) :
    Cslib.Quantum.postMeasure k (qdeFinalState U t) =
      (((‖(qpeRegisterState t (detPhase U)).ofLp k‖⁻¹ : ℝ) : ℂ) *
        (qpeRegisterState t (detPhase U)).ofLp k) • asymState N := by
  rw [Cslib.Quantum.postMeasure_def, qdeFinalState_eq, Cslib.Quantum.condState_prodState,
    norm_smul, norm_asymState, mul_one, smul_smul]

/-- `qdeAfterAsym N t` is the product of the uniform Register-1 state and `|ASYM⟩`. -/
theorem qdeAfterAsym_eq_prodState (N t : ℕ) :
    have : NeZero (2 ^ t) := ⟨by positivity⟩
    qdeAfterAsym N t =
      Cslib.Quantum.prodState
        (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.qft (2 ^ t)) (Cslib.Quantum.ket 0))
        (asymState N) := by
  rfl

/-- `qdeFinalState U t` applies `QFT⁻¹ ⊗ I` to `qdeAfterCtrlU U t`. -/
theorem qdeFinalState_eq_qftInv_afterCtrlU {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ) :
    have : NeZero (2 ^ t) := ⟨by positivity⟩
    qdeFinalState U t =
      Cslib.Quantum.unitaryEquiv (Cslib.Quantum.onFirst (Cslib.Quantum.qft (2 ^ t))⁻¹)
        (qdeAfterCtrlU U t) := by
  rfl

/-- Squared-modulus formula for `qdeMeasureProb U t k`. -/
theorem qdeMeasureProb_eq_norm_sq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ)
    (k : ZMod (2 ^ t)) :
    qdeMeasureProb U t k = ‖(qpeRegisterState t (detPhase U)).ofLp k‖ ^ 2 := by
  rfl

end Papers.arxiv_2504_07497
