module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Qudit Spaces and Elementary Gates (`arXiv:2504.12710`)

Foundational qudit Hilbert spaces, ancilla zero-padding embeddings, diagonal and permutation
unitary matrices, and elementary single- and two-qudit gates (`R_{d,z}`, `Z_d`, `X_d`, `N_d`,
`M_c`, two-level Hadamard and phase gates, and `SUM_d`) for `arXiv:2504.12710` (Section 2).

## Main definitions
* `QuditState`: the `n`-qudit complex Hilbert space `EuclideanSpace ℂ (Fin n → ZMod d)`.
* `zeroPad`, `embedState`: ancilla zero-padding embeddings `ψ ↦ ψ ⊗ |0^m⟩`.
* `diagUnitary`, `IsDiagonalMatrix`: diagonal unitary matrices `diag(e^{i φ(x)})`.
* `permUnitary`, `phaseGate`, `rzGate`, `globalPhaseGate`, `quditZ`, `quditX`, `quditNeg`,
  `quditMul`, `twoLevelHadamard`, `twoLevelPhase`, `sumGateMat`, `placeSingle`: elementary
  qudit gates and single-wire lifting.
-/

public section

namespace Papers.arxiv_2504_12710

open scoped Matrix ComplexOrder
open Matrix

/-! ### 1. Qudit Hilbert space, zero-padding, and diagonal unitaries -/

/-- The `n`-qudit complex Hilbert space `ℂ^{d^n}` on computational basis `Fin n → ZMod d`. -/
abbrev QuditState (d n : ℕ) : Type := EuclideanSpace ℂ (Fin n → ZMod d)

/-- Pad an `n`-qudit basis string `x` with `m` zero ancillas. -/
def zeroPad {d n m : ℕ} (x : Fin n → ZMod d) : Fin (n + m) → ZMod d :=
  fun i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else 0

theorem zeroPad_apply {d n m : ℕ} (x : Fin n → ZMod d) (i : Fin (n + m)) :
    zeroPad (m := m) x i = if h : i.1 < n then x ⟨i.1, h⟩ else 0 := by rfl

@[simp]
theorem zeroPad_castAdd {d n m : ℕ} (x : Fin n → ZMod d) (i : Fin n) :
    zeroPad (m := m) x (Fin.castAdd m i) = x i := by
  simp [zeroPad, i.2]

@[simp]
theorem zeroPad_natAdd {d n m : ℕ} (x : Fin n → ZMod d) (j : Fin m) :
    zeroPad (m := m) x (Fin.natAdd n j) = 0 := by
  simp [zeroPad]

@[simp]
theorem zeroPad_zero {d n m : ℕ} : zeroPad (d := d) (n := n) (m := m) 0 = 0 := by
  ext i
  simp [zeroPad]

theorem zeroPad_injective {d n m : ℕ} : Function.Injective (@zeroPad d n m) := by
  intro x y h
  ext i
  have hi := congr_fun h (Fin.castAdd m i)
  simpa using hi

/-- Embed an `n`-qudit state `ψ` into `(n + m)` qudits as `ψ ⊗ |0^m⟩`. -/
noncomputable def embedState {d n m : ℕ} (ψ : QuditState d n) :
    QuditState d (n + m) :=
  WithLp.toLp 2 fun y ↦
    if ∀ j : Fin m, y (Fin.natAdd n j) = 0 then ψ.ofLp (fun i ↦ y (Fin.castAdd m i)) else 0

theorem embedState_apply {d n m : ℕ} (ψ : QuditState d n) (y : Fin (n + m) → ZMod d) :
    (embedState (m := m) ψ).ofLp y =
      if ∀ j : Fin m, y (Fin.natAdd n j) = 0 then ψ.ofLp (fun i ↦ y (Fin.castAdd m i)) else 0 := by
  rfl

@[simp]
theorem embedState_apply_zeroPad {d n m : ℕ} (ψ : QuditState d n)
    (x : Fin n → ZMod d) :
    (embedState (m := m) ψ).ofLp (zeroPad x) = ψ.ofLp x := by
  rw [embedState_apply]
  have h0 : ∀ j : Fin m, zeroPad (m := m) x (Fin.natAdd n j) = 0 := fun j ↦ zeroPad_natAdd x j
  rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
  have hx : (fun i : Fin n ↦ zeroPad (m := m) x (Fin.castAdd m i)) = x := by
    ext i; exact zeroPad_castAdd x i
  rw [hx]

theorem embedState_add {d n m : ℕ} (ψ φ : QuditState d n) :
    embedState (m := m) (ψ + φ) = embedState ψ + embedState φ := by
  ext y
  simp only [embedState_apply, PiLp.add_apply]
  split_ifs <;> simp

theorem embedState_smul {d n m : ℕ} (c : ℂ) (ψ : QuditState d n) :
    embedState (m := m) (c • ψ) = c • embedState ψ := by
  ext y
  simp only [embedState_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem embedState_sum {d n m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → QuditState d n) :
    embedState (m := m) (∑ i ∈ s, f i) = ∑ i ∈ s, embedState (m := m) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y
    simp [embedState_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, embedState_add, ih, Finset.sum_insert ha]

theorem embedState_ket {d n m : ℕ} (x : Fin n → ZMod d) :
    embedState (m := m) (Cslib.Quantum.ket x) = Cslib.Quantum.ket (zeroPad (m := m) x) := by
  ext y
  rw [embedState_apply, Cslib.Quantum.ket_apply]
  by_cases h0 : ∀ j : Fin m, y (Fin.natAdd n j) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), Cslib.Quantum.ket_apply]
    have hiff : (fun i : Fin n ↦ y (Fin.castAdd m i)) = x ↔ y = zeroPad (m := m) x := by
      constructor
      · intro h
        ext k
        by_cases hk : k.1 < n
        · have h1 := congr_fun h ⟨k.1, hk⟩
          simpa [zeroPad, hk] using h1
        · have hk' : k.1 - n < m := by omega
          have h2 := h0 ⟨k.1 - n, hk'⟩
          have hkeq : Fin.natAdd n ⟨k.1 - n, hk'⟩ = k := by
            ext
            simp only [Fin.val_natAdd]
            omega
          rw [hkeq] at h2
          simp [zeroPad, hk, h2]
      · rintro rfl
        ext i
        exact zeroPad_castAdd x i
    by_cases h : (fun i : Fin n ↦ y (Fin.castAdd m i)) = x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), Cslib.Quantum.ket_apply]
    have hne : y ≠ zeroPad (m := m) x := by
      rintro rfl
      exact h0 fun j ↦ zeroPad_natAdd x j
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

theorem embedState_injective {d n m : ℕ} :
    Function.Injective (@embedState d n m) := by
  intro ψ φ h
  ext x
  have hx := congr_arg (fun v : QuditState d (n + m) ↦ v.ofLp (zeroPad (m := m) x)) h
  simpa only [embedState_apply_zeroPad] using hx

/-- Diagonal unitary matrix `diag(e^{i φ(x)})` on a finite basis `ι`. -/
noncomputable def diagUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x ↦ Complex.exp (Complex.I * φ x), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, RCLike.star_def]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, ← Complex.exp_conj]
        simp [← Complex.exp_add]
      · simp [hxy, Ne.symm hxy]
    · intro b _ hbx
      simp [Ne.symm hbx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx⟩

@[simp]
theorem diagUnitary_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ) :
    (diagUnitary φ : Matrix ι ι ℂ) = Matrix.diagonal fun x ↦ Complex.exp (Complex.I * φ x) := by
  rfl

theorem diagUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ) (x y : ι) :
    (diagUnitary φ : Matrix ι ι ℂ) x y = if x = y then Complex.exp (Complex.I * φ x) else 0 := by
  simp [Matrix.diagonal_apply]

theorem diagUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (φ ψ : ι → ℝ) :
    diagUnitary φ * diagUnitary ψ = diagUnitary (φ + ψ) := by
  ext x y
  simp only [Submonoid.coe_mul, diagUnitary_coe, Matrix.diagonal_mul_diagonal, Pi.add_apply,
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem diagUnitary_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    diagUnitary (0 : ι → ℝ) = 1 := by
  ext x y
  simp [diagUnitary_apply, Matrix.one_apply]

theorem diagUnitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ) :
    (diagUnitary φ)⁻¹ = diagUnitary (-φ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [diagUnitary_mul, add_neg_cancel, diagUnitary_zero]

theorem diagUnitary_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (φ ψ : ι → ℝ) :
    diagUnitary φ * diagUnitary ψ = diagUnitary ψ * diagUnitary φ := by
  rw [diagUnitary_mul, diagUnitary_mul, add_comm]

theorem unitaryEquiv_diagUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℝ) (x : ι) :
    Cslib.Quantum.unitaryEquiv (diagUnitary φ) (Cslib.Quantum.ket x) =
      Complex.exp (Complex.I * φ x) • Cslib.Quantum.ket x := by
  ext y
  rw [Cslib.Quantum.unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
  simp only [diagUnitary_coe, Matrix.mulVec_diagonal, Cslib.Quantum.ket_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Predicate asserting that a matrix is diagonal. -/
def IsDiagonalMatrix {ι : Type*} (M : Matrix ι ι ℂ) : Prop :=
  ∀ x y : ι, x ≠ y → M x y = 0

theorem isDiagonalMatrix_iff {ι : Type*} (M : Matrix ι ι ℂ) :
    IsDiagonalMatrix M ↔ ∀ x y : ι, x ≠ y → M x y = 0 := by
  simp only [IsDiagonalMatrix]

theorem isDiagonalMatrix_diagUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ) :
    IsDiagonalMatrix (diagUnitary φ : Matrix ι ι ℂ) := by
  rw [isDiagonalMatrix_iff]
  intro x y hxy
  simp [diagUnitary_apply, hxy]

/-- Every diagonal unitary matrix has the form `diagUnitary φ` for real phases `φ`. -/
theorem exists_diagUnitary_of_isDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (hU : IsDiagonalMatrix (U : Matrix ι ι ℂ)) :
    ∃ φ : ι → ℝ, U = diagUnitary φ := by
  refine ⟨fun x ↦ Complex.arg ((U : Matrix ι ι ℂ) x x), ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hmul : ((U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ)) x x = 1 := by
      have h := congr_fun (congr_fun U.2.2 x) x
      rw [h]
      simp
    rw [Matrix.mul_apply, Finset.sum_eq_single x] at hmul
    · simp only [Matrix.star_apply, RCLike.star_def] at hmul
      have hnorm : ‖(U : Matrix ι ι ℂ) x x‖ = 1 := by
        have hsq : ‖(U : Matrix ι ι ℂ) x x‖ ^ 2 = 1 := by
          have h1 : ((U : Matrix ι ι ℂ) x x) * starRingEnd ℂ ((U : Matrix ι ι ℂ) x x) =
              ((‖(U : Matrix ι ι ℂ) x x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h1] at hmul
          exact_mod_cast hmul
        nlinarith [norm_nonneg ((U : Matrix ι ι ℂ) x x)]
      rw [diagUnitary_apply]
      simp only [↓reduceIte]
      have hpolar := Complex.norm_mul_exp_arg_mul_I ((U : Matrix ι ι ℂ) x x)
      rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at hpolar
      exact hpolar.symm
    · intro b _ hbx
      rw [hU x b (Ne.symm hbx), zero_mul]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  · rw [hU x y hxy, diagUnitary_apply]
    simp [hxy]

/-! ### 2. Permutation unitaries and elementary qudit gates -/

/-- Unitary permutation matrix mapping computational basis state `|x⟩` to `|σ x⟩`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun y x ↦ if y = σ x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
      RCLike.star_def]
    rw [Finset.sum_eq_single (σ.symm a)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro c _ hc
      have hne : a ≠ σ c := by
        intro h
        apply hc
        rw [h, Equiv.symm_apply_apply]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h⟩

@[simp]
theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (y x : ι) :
    (permUnitary σ : Matrix ι ι ℂ) y x = if y = σ x then 1 else 0 := by
  rfl

theorem permUnitary_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    permUnitary (1 : Equiv.Perm ι) = 1 := by
  ext y x
  by_cases h : y = x <;> simp [h]

theorem permUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    permUnitary (σ * τ) = permUnitary σ * permUnitary τ := by
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, permUnitary_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ x)]
  · by_cases h : y = σ (τ x) <;> simp [h]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permUnitary_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (permUnitary σ)⁻¹ = permUnitary σ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← permUnitary_mul, mul_inv_cancel, permUnitary_one]

theorem unitaryEquiv_permUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    Cslib.Quantum.unitaryEquiv (permUnitary σ) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (σ x) := by
  ext y
  rw [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [Cslib.Quantum.ket_apply]
  · intro b _ hbx
    simp [Cslib.Quantum.ket_apply, hbx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Single-qudit general diagonal phase gate `diag(e^{i θ(a)})`. -/
noncomputable def phaseGate {d : ℕ} [NeZero d] (θ : ZMod d → ℝ) :
    Matrix.unitaryGroup (ZMod d) ℂ :=
  diagUnitary θ

/-- Single-qudit `R_{d,z}(θ)` gate `diag(1, e^{i θ(1)}, ..., e^{i θ(d-1)})` fixing `|0⟩`. -/
noncomputable def rzGate {d : ℕ} [NeZero d] (θ : ZMod d → ℝ) :
    Matrix.unitaryGroup (ZMod d) ℂ :=
  diagUnitary fun a ↦ if a = 0 then 0 else θ a

theorem rzGate_eq_phaseGate {d : ℕ} [NeZero d] {θ : ZMod d → ℝ} (h0 : θ 0 = 0) :
    rzGate θ = phaseGate θ := by
  ext a b
  simp only [rzGate, phaseGate, diagUnitary_apply]
  split_ifs with h1 h2
  · subst h2; rw [h0]
  · rfl
  · rfl

/-- Single-qudit global phase gate `e^{i α} I_d`. -/
noncomputable def globalPhaseGate {d : ℕ} [NeZero d] (α : ℝ) :
    Matrix.unitaryGroup (ZMod d) ℂ :=
  diagUnitary fun _ ↦ α

/-- Single-qudit Weyl phase gate `Z_d = diag(1, ω, ..., ω^{d-1})` with `ω = e^{2πi/d}`. -/
noncomputable def quditZ (d : ℕ) [NeZero d] : Matrix.unitaryGroup (ZMod d) ℂ :=
  diagUnitary fun a ↦ 2 * Real.pi * (a.val : ℝ) / d

/-- Single-qudit Weyl shift gate `X_d |j⟩ = |j + 1⟩`. -/
noncomputable def quditX (d : ℕ) [NeZero d] : Matrix.unitaryGroup (ZMod d) ℂ :=
  permUnitary (Equiv.addRight (1 : ZMod d))

/-- Single-qudit negation gate `N_d |j⟩ = |-j⟩`. -/
noncomputable def quditNeg (d : ℕ) [NeZero d] : Matrix.unitaryGroup (ZMod d) ℂ :=
  permUnitary (Equiv.neg (ZMod d))

theorem quditNeg_mul_self (d : ℕ) [NeZero d] : quditNeg d * quditNeg d = 1 := by
  rw [quditNeg, ← permUnitary_mul]
  convert permUnitary_one
  ext a
  simp

/-- Permutation `j ↦ c * j` on `ZMod d` for a unit `c : (ZMod d)ˣ`. -/
def mulUnitPerm {d : ℕ} (c : (ZMod d)ˣ) : Equiv.Perm (ZMod d) where
  toFun a := (c : ZMod d) * a
  invFun a := (c⁻¹ : ZMod d) * a
  left_inv a := by simp [← mul_assoc]
  right_inv a := by simp [← mul_assoc]

@[simp]
theorem mulUnitPerm_apply {d : ℕ} (c : (ZMod d)ˣ) (a : ZMod d) :
    mulUnitPerm c a = (c : ZMod d) * a := by
  rfl

/-- Single-qudit invertible scalar multiplication gate `M_c |j⟩ = |c * j⟩`. -/
noncomputable def quditMul {d : ℕ} [NeZero d] (c : (ZMod d)ˣ) :
    Matrix.unitaryGroup (ZMod d) ℂ :=
  permUnitary (mulUnitPerm c)

/-- Two-level Hadamard gate `H_{d,a,b}` acting as `(1/√2)[[1,1],[1,-1]]` on `{|a⟩, |b⟩}`
and as the identity on all other levels. -/
noncomputable def twoLevelHadamard {d : ℕ} [NeZero d] (a b : ZMod d) (hab : a ≠ b) :
    Matrix.unitaryGroup (ZMod d) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  ⟨Matrix.of fun i j ↦
    if i = a ∧ j = a then s
    else if i = a ∧ j = b then s
    else if i = b ∧ j = a then s
    else if i = b ∧ j = b then -s
    else if i = j then 1
    else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : s * starRingEnd ℂ s = (1 / 2 : ℂ) := by
      simp only [s, Complex.conj_ofReal, ← Complex.ofReal_mul]
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      rw [h2]
      push_cast
      rfl
    have hs_add : s * starRingEnd ℂ s + s * starRingEnd ℂ s = 1 := by
      rw [hs]; ring
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
      RCLike.star_def]
    by_cases hia : i = a
    · rw [Finset.sum_eq_add a b hab]
      · by_cases hja : j = a
        · simp [hia, hja, hab.symm, hs_add]
        · by_cases hjb : j = b
          · simp [hia, hjb, hab, hab.symm]
          · simp [hia, hab, hab.symm, hja, hjb, Ne.symm hja]
      · intro k _ hk
        simp [hia, hk.1, hk.2, Ne.symm hk.1]
      · intro ha; exact absurd (Finset.mem_univ _) ha
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · by_cases hib : i = b
      · rw [Finset.sum_eq_add a b hab]
        · by_cases hja : j = a
          · simp [hib, hja, hab, hab.symm]
          · by_cases hjb : j = b
            · simp [hib, hjb, hab, hab.symm, hs_add]
            · simp [hib, hab, hab.symm, hja, hjb, Ne.symm hjb]
        · intro k _ hk
          simp [hib, hk.1, hk.2, Ne.symm hk.2]
        · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro hb; exact absurd (Finset.mem_univ _) hb
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [hia, hib]
          · simp [hia, hib, hij, Ne.symm hij]
        · intro k _ hki
          simp [hia, hib, Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ _) hi⟩

/-- Two-level phase gate `S_{d,b}` multiplying `|b⟩` by `i` and fixing all other levels. -/
noncomputable def twoLevelPhase {d : ℕ} [NeZero d] (b : ZMod d) :
    Matrix.unitaryGroup (ZMod d) ℂ :=
  diagUnitary fun x ↦ if x = b then Real.pi / 2 else 0

/-- Basis permutation of the two-qudit `SUM_{d,ctrl,tgt}` gate `|x_c, x_t⟩ ↦ |x_c, x_t + x_c⟩`. -/
def sumPerm {d N : ℕ} (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    Equiv.Perm (Fin N → ZMod d) where
  toFun x := Function.update x tgt (x tgt + x ctrl)
  invFun x := Function.update x tgt (x tgt - x ctrl)
  left_inv x := by
    ext i
    by_cases hi : i = tgt
    · subst hi
      simp [hne]
    · simp [hi]
  right_inv x := by
    ext i
    by_cases hi : i = tgt
    · subst hi
      simp [hne]
    · simp [hi]

@[simp]
theorem sumPerm_apply {d N : ℕ} (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) (x : Fin N → ZMod d) :
    sumPerm ctrl tgt hne x = Function.update x tgt (x tgt + x ctrl) := by
  rfl

@[simp]
theorem sumPerm_symm_apply {d N : ℕ} (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) (x : Fin N → ZMod d) :
    (sumPerm ctrl tgt hne).symm x = Function.update x tgt (x tgt - x ctrl) := by
  rfl

/-- Two-qudit `SUM_{d,ctrl,tgt}` unitary matrix on `N` qudits. -/
noncomputable def sumGateMat {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    Matrix.unitaryGroup (Fin N → ZMod d) ℂ :=
  permUnitary (sumPerm ctrl tgt hne)

private theorem sum_update_filter {d N : ℕ} [NeZero d] (w : Fin N) (y : Fin N → ZMod d)
    (f : (Fin N → ZMod d) → ℂ) (hf : ∀ x, ¬ (∀ i, i ≠ w → y i = x i) → f x = 0) :
    ∑ x : Fin N → ZMod d, f x = ∑ a : ZMod d, f (Function.update y w a) := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun a : ZMod d ↦ Function.update y w a))
    (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    intro a₁ _ a₂ _ h
    have hw := congr_fun h w
    simpa using hw
  · intro x _ hx
    apply hf x
    intro hyx
    apply hx
    rw [Finset.mem_image]
    refine ⟨x w, Finset.mem_univ _, ?_⟩
    ext i
    by_cases hi : i = w
    · subst hi; simp
    · simp [hi, hyx i hi]

/-- Lift a single-qudit unitary `U` on wire `w` to an `N`-qudit unitary matrix. -/
noncomputable def placeSingle {d N : ℕ} [NeZero d] (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) : Matrix.unitaryGroup (Fin N → ZMod d) ℂ :=
  ⟨Matrix.of fun y x ↦
    if ∀ i, i ≠ w → y i = x i then (U : Matrix (ZMod d) (ZMod d) ℂ) (y w) (x w) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y z
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
      RCLike.star_def]
    by_cases hyz : ∀ i, i ≠ w → y i = z i
    · rw [sum_update_filter w y _ (fun x hx ↦ by simp [hx])]
      have hterm : ∀ a : ZMod d,
          (if ∀ i, i ≠ w → y i = Function.update y w a i then
              (U : Matrix _ _ ℂ) (y w) (Function.update y w a w) else 0) *
            starRingEnd ℂ (if ∀ i, i ≠ w → z i = Function.update y w a i then
              (U : Matrix _ _ ℂ) (z w) (Function.update y w a w) else 0) =
          (U : Matrix _ _ ℂ) (y w) a * starRingEnd ℂ ((U : Matrix _ _ ℂ) (z w) a) := by
        intro a
        have h1 : ∀ i, i ≠ w → y i = Function.update y w a i := fun i hi ↦ by simp [hi]
        have h2 : ∀ i, i ≠ w → z i = Function.update y w a i := fun i hi ↦ by
          simp [hi, hyz i hi]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        simp
      simp_rw [hterm]
      have hU : ((U : Matrix (ZMod d) (ZMod d) ℂ) * star (U : Matrix (ZMod d) (ZMod d) ℂ))
          (y w) (z w) = (1 : Matrix (ZMod d) (ZMod d) ℂ) (y w) (z w) :=
        congr_fun (congr_fun U.2.2 (y w)) (z w)
      simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply] at hU
      rw [hU]
      have heq : y w = z w ↔ y = z := by
        constructor
        · intro hw
          ext i
          by_cases hi : i = w
          · subst hi; exact hw
          · exact hyz i hi
        · rintro rfl; rfl
      by_cases hw : y w = z w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw),
          ite_eq_left_of_eq_true _ _ (eq_true (heq.mp hw))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw),
          ite_eq_right_of_eq_false _ _ (eq_false (mt heq.mpr hw))]
    · have hne : y ≠ z := by
        rintro rfl
        exact hyz fun _ _ ↦ rfl
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h1 : ∀ i, i ≠ w → y i = x i
      · have h2 : ¬ ∀ i, i ≠ w → z i = x i := fun h2 ↦
          hyz fun i hi ↦ (h1 i hi).trans (h2 i hi).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), map_zero, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]⟩

@[simp]
theorem placeSingle_apply {d N : ℕ} [NeZero d] (w : Fin N) (U : Matrix.unitaryGroup (ZMod d) ℂ)
    (y x : Fin N → ZMod d) :
    (placeSingle w U : Matrix _ _ ℂ) y x =
      if ∀ i, i ≠ w → y i = x i then (U : Matrix (ZMod d) (ZMod d) ℂ) (y w) (x w) else 0 := by
  rfl

theorem placeSingle_one {d N : ℕ} [NeZero d] (w : Fin N) :
    placeSingle (d := d) (N := N) w 1 = 1 := by
  ext y x
  simp only [placeSingle_apply, Submonoid.coe_one, Matrix.one_apply]
  by_cases h1 : ∀ i, i ≠ w → y i = x i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have heq : y w = x w ↔ y = x := by
      constructor
      · intro hw; ext i; by_cases hi : i = w
        · subst hi; exact hw
        · exact h1 i hi
      · rintro rfl; rfl
    by_cases hw : y w = x w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_left_of_eq_true _ _ (eq_true (heq.mp hw))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw),
        ite_eq_right_of_eq_false _ _ (eq_false (mt heq.mpr hw))]
  · have hne : y ≠ x := by rintro rfl; exact h1 fun _ _ ↦ rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hne)]

theorem placeSingle_mul {d N : ℕ} [NeZero d] (w : Fin N)
    (U V : Matrix.unitaryGroup (ZMod d) ℂ) :
    placeSingle w (U * V) = placeSingle w U * placeSingle w V := by
  ext y x
  simp only [placeSingle_apply, Submonoid.coe_mul, Matrix.mul_apply]
  by_cases hyx : ∀ i, i ≠ w → y i = x i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hyx)]
    rw [sum_update_filter w x _ (fun z hz ↦ by
      have h1 : ¬ ∀ i, i ≠ w → z i = x i := fun hzx ↦ hz fun i hi ↦ (hzx i hi).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), mul_zero])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : ∀ i, i ≠ w → y i = Function.update x w a i := fun i hi ↦ by
      simp [hi, hyx i hi]
    have h2 : ∀ i, i ≠ w → Function.update x w a i = x i := fun i hi ↦ by simp [hi]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    symm
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : ∀ i, i ≠ w → y i = z i
    · have h2 : ¬ ∀ i, i ≠ w → z i = x i := fun h2 ↦
        hyx fun i hi ↦ (h1 i hi).trans (h2 i hi)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]

theorem placeSingle_inv {d N : ℕ} [NeZero d] (w : Fin N) (U : Matrix.unitaryGroup (ZMod d) ℂ) :
    (placeSingle w U)⁻¹ = placeSingle w U⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← placeSingle_mul, mul_inv_cancel, placeSingle_one]

theorem placeSingle_phaseGate {d N : ℕ} [NeZero d] (w : Fin N) (θ : ZMod d → ℝ) :
    placeSingle w (phaseGate θ) = diagUnitary (fun x : Fin N → ZMod d ↦ θ (x w)) := by
  ext y x
  simp only [placeSingle_apply, phaseGate, diagUnitary_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    split_ifs with h1 h2
    · exfalso; apply hyx; ext i; by_cases hi : i = w
      · subst hi; exact h2
      · exact h1 i hi
    · rfl
    · rfl

theorem placeSingle_rzGate {d N : ℕ} [NeZero d] (w : Fin N) (θ : ZMod d → ℝ) :
    placeSingle w (rzGate θ) =
      diagUnitary (fun x : Fin N → ZMod d ↦ if x w = 0 then 0 else θ (x w)) :=
  placeSingle_phaseGate w (fun a ↦ if a = 0 then 0 else θ a)

theorem placeSingle_permUnitary {d N : ℕ} [NeZero d] (w : Fin N) (σ : Equiv.Perm (ZMod d)) :
    placeSingle w (permUnitary σ) =
      permUnitary
        { toFun := fun x ↦ Function.update x w (σ (x w))
          invFun := fun x ↦ Function.update x w (σ.symm (x w))
          left_inv := fun x ↦ by
            ext i; by_cases hi : i = w <;> simp [hi]
          right_inv := fun x ↦ by
            ext i; by_cases hi : i = w <;> simp [hi] } := by
  ext y x
  simp only [placeSingle_apply, permUnitary_apply, Equiv.coe_fn_mk]
  by_cases hyx : ∀ i, i ≠ w → y i = x i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hyx)]
    have hiff : y w = σ (x w) ↔ y = Function.update x w (σ (x w)) := by
      constructor
      · intro h
        ext i
        by_cases hi : i = w
        · subst hi; simpa using h
        · simp [hi, hyx i hi]
      · intro h
        have hw := congr_fun h w; simpa using hw
    by_cases h : y w = σ (x w)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    have hne : y ≠ Function.update x w (σ (x w)) := by
      intro h
      apply hyx
      intro i hi
      have h1 := congr_fun h i
      simpa [hi] using h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

theorem unitaryEquiv_placeSingle_ket {d N : ℕ} [NeZero d] (w : Fin N)
    (U : Matrix.unitaryGroup (ZMod d) ℂ) (x : Fin N → ZMod d) :
    Cslib.Quantum.unitaryEquiv (placeSingle w U) (Cslib.Quantum.ket x) =
      ∑ a : ZMod d, (U : Matrix (ZMod d) (ZMod d) ℂ) a (x w) •
        Cslib.Quantum.ket (Function.update x w a) := by
  ext y
  rw [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp only [placeSingle_apply, Cslib.Quantum.ket_apply, ↓reduceIte, mul_one]
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply]
    by_cases hyx : ∀ i, i ≠ w → y i = x i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hyx)]
      rw [Finset.sum_eq_single (y w)]
      · have hy : y = Function.update x w (y w) := by
          ext i; by_cases hi : i = w
          · subst hi; simp
          · simp [hi, hyx i hi]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hy), mul_one]
      · intro a _ hay
        have hne : y ≠ Function.update x w a := by
          intro heq
          have hw := congr_fun heq w
          simp only [Function.update_self] at hw
          exact hay hw.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hne : y ≠ Function.update x w a := by
        intro heq
        apply hyx
        intro i hi
        have h1 := congr_fun heq i
        simpa [hi] using h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
  · intro b _ hbx
    simp [Cslib.Quantum.ket_apply, hbx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- `N_d(c) · SUM_{c,t} · N_d(c) = SUM_{c,t}⁻¹` (depth-3 adjoint of `SUM_d` using only `SUM_d`
and single-qudit `N_d`). -/
theorem placeSingle_quditNeg_mul_sum_mul_quditNeg {d N : ℕ} [NeZero d]
    (ctrl tgt : Fin N) (hne : ctrl ≠ tgt) :
    placeSingle ctrl (quditNeg d) * sumGateMat ctrl tgt hne * placeSingle ctrl (quditNeg d) =
      (sumGateMat ctrl tgt hne)⁻¹ := by
  rw [quditNeg, placeSingle_permUnitary, sumGateMat, permUnitary_inv, ← permUnitary_mul,
    ← permUnitary_mul]
  congr 1
  ext x i
  simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Equiv.neg_apply, sumPerm_apply,
    Equiv.Perm.inv_def, sumPerm_symm_apply]
  by_cases hit : i = tgt
  · subst hit
    simp [hne.symm, sub_eq_add_neg]
  · by_cases hic : i = ctrl
    · subst hic
      simp [hit]
    · simp [hit, hic]

theorem unitaryEquiv_sumGateMat_ket {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt)
    (x : Fin N → ZMod d) :
    Cslib.Quantum.unitaryEquiv (sumGateMat ctrl tgt hne) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x tgt (x tgt + x ctrl)) :=
  unitaryEquiv_permUnitary_ket (sumPerm ctrl tgt hne) x

theorem unitaryEquiv_sumGateMat_inv_ket {d N : ℕ} [NeZero d] (ctrl tgt : Fin N) (hne : ctrl ≠ tgt)
    (x : Fin N → ZMod d) :
    Cslib.Quantum.unitaryEquiv (sumGateMat ctrl tgt hne)⁻¹ (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x tgt (x tgt - x ctrl)) := by
  rw [sumGateMat, permUnitary_inv, unitaryEquiv_permUnitary_ket]
  rfl

theorem unitaryEquiv_placeSingle_quditMul_ket {d N : ℕ} [NeZero d] (w : Fin N)
    (c : (ZMod d)ˣ) (x : Fin N → ZMod d) :
    Cslib.Quantum.unitaryEquiv (placeSingle w (quditMul c)) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x w ((c : ZMod d) * x w)) := by
  rw [quditMul, placeSingle_permUnitary, unitaryEquiv_permUnitary_ket]
  rfl

theorem unitaryEquiv_placeSingle_quditNeg_ket {d N : ℕ} [NeZero d] (w : Fin N)
    (x : Fin N → ZMod d) :
    Cslib.Quantum.unitaryEquiv (placeSingle w (quditNeg d)) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x w (-x w)) := by
  rw [quditNeg, placeSingle_permUnitary, unitaryEquiv_permUnitary_ket]
  rfl

theorem unitaryEquiv_placeSingle_quditX_ket {d N : ℕ} [NeZero d] (w : Fin N)
    (x : Fin N → ZMod d) :
    Cslib.Quantum.unitaryEquiv (placeSingle w (quditX d)) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x w (x w + 1)) := by
  rw [quditX, placeSingle_permUnitary, unitaryEquiv_permUnitary_ket]
  rfl

end Papers.arxiv_2504_12710
