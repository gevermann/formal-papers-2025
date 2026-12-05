module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.PauliTwirl
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the $n$-Qubit Clifford Hierarchy

This module defines the $n$-qubit unitary group (`QubitUnitary`), permutation and diagonal
unitaries, the $n$-qubit Pauli group $\mathcal{P}_n$ (`pauliGroup`), the Clifford hierarchy
$\mathcal{CH}_k$ (`cliffordHierarchy`, Eq. `CHdef` of `arXiv:2507.14370`), the Clifford group
$\mathcal{CH}_2$ (`cliffordGroup`), controlled unitaries (`controlledUnitary`), and the diagonal
root-of-unity groups $Diag_k^n$ and $\mathcal{D}_k^n$.

## Main results

* `cliffordGroup`: $\mathcal{CH}_2$ forms a subgroup of $U(2^n)$.
* `mul_clifford_mem_cliffordHierarchy_iff` & `mul_clifford_inCliffordHierarchy_iff`
  (Lemma `LRcliff`, main.tex:701–703): left and right multiplication by Clifford gates
  preserves $\mathcal{CH}_k$ ($k \ge 2$) and $\mathcal{CH}$.
* `perm_mul_diag_mem_cliffordHierarchy_iff_inv` (Lemma, main.tex:317–319):
  $\pi d \in \mathcal{CH}_k \iff \pi d^{-1} \in \mathcal{CH}_k$.
* Boolean ring bridge lemmas `bool_add_eq_xor` and `bool_mul_eq_and` connecting
  `Cslib.BitString` arithmetic with `Bool.xor` and `Bool.and`.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.Quantum Cslib.BitString

/-- An $n$-qubit unitary operator, reusing `Cslib.Quantum.Gate n`
(`Matrix.unitaryGroup (Fin n → Bool) ℂ`). -/
public abbrev QubitUnitary (n : ℕ) : Type :=
  Cslib.Quantum.Gate n

/-- Underlying matrix of `U⁻¹` in `QubitUnitary n` is the conjugate transpose `U.1ᴴ`. -/
theorem unitary_inv_val {n : ℕ} (U : QubitUnitary n) : (U⁻¹).1 = U.1ᴴ :=
  rfl

/-- Underlying matrix of `U * V` in `QubitUnitary n` is `U.1 * V.1`. -/
theorem unitary_mul_val {n : ℕ} (U V : QubitUnitary n) : (U * V).1 = U.1 * V.1 :=
  rfl

/-- Underlying matrix of `1` in `QubitUnitary n` is `1`. -/
theorem unitary_one_val {n : ℕ} : (1 : QubitUnitary n).1 = 1 :=
  rfl

/-- Helper: Boolean ring addition on `Bool` is `xor`. -/
theorem bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) :=
  rfl

/-- Helper: Boolean ring multiplication on `Bool` is `and`. -/
theorem bool_mul_eq_and (a b : Bool) : a * b = (a && b) :=
  rfl

/-- Helper: `b ⬝ᵥ (u + v) = (b ⬝ᵥ u) ^^ (b ⬝ᵥ v)` over `Bool`. -/
theorem dotProduct_add_bool {n : ℕ} (b u v : Fin n → Bool) :
    b ⬝ᵥ (u + v) = (b ⬝ᵥ u ^^ b ⬝ᵥ v) :=
  dotProduct_add b u v

/-- Helper: conjugate transpose of a diagonal complex matrix. -/
theorem conjTranspose_diagonal_eq {ι : Type*} [DecidableEq ι] (f : ι → ℂ) :
    (Matrix.diagonal f)ᴴ = Matrix.diagonal (fun i => star (f i)) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

/-! ### Permutation and diagonal unitaries -/

/-- The unitary matrix of a permutation `σ` of `Fin n → Bool`, sending `|x⟩ ↦ |σ x⟩`. -/
noncomputable def permUnitaryHom (n : ℕ) :
    Equiv.Perm (Fin n → Bool) →* QubitUnitary n where
  toFun σ := ⟨Matrix.permMatrixHom (R := ℂ) σ, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.permMatrixHom (R := ℂ) σ)ᴴ * Matrix.permMatrixHom (R := ℂ) σ = 1
    simp only [Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix, inv_inv,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩
  map_one' := Subtype.ext (Matrix.permMatrixHom (R := ℂ)).map_one
  map_mul' σ τ := Subtype.ext ((Matrix.permMatrixHom (R := ℂ)).map_mul σ τ)

/-- Entrywise formula for `permUnitaryHom n σ`: `(y, x)` entry is `1` iff `y = σ x`. -/
@[simp] theorem permUnitaryHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (y x : Fin n → Bool) :
    (permUnitaryHom n σ).1 y x = if y = σ x then 1 else 0 := by
  change (σ⁻¹.permMatrix ℂ) y x = if y = σ x then 1 else 0
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases h : y = σ x
  · subst h; simp
  · have h' : ¬ (σ.symm y = x) := fun hx => h (by rw [← hx, Equiv.apply_symm_apply])
    simp [h, h']

/-- `permUnitaryHom n` is injective. -/
theorem permUnitaryHom_injective (n : ℕ) : Function.Injective (permUnitaryHom n) := by
  intro σ τ h
  refine Equiv.ext fun x => ?_
  have h1 := congr_arg (fun U : QubitUnitary n => U.1 (σ x) x) h
  simp only [permUnitaryHom_apply, ↓reduceIte] at h1
  by_contra hne
  simp [hne] at h1

/-- Left multiplication by a permutation matrix permutes rows. -/
theorem permUnitaryHom_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y x : Fin n → Bool) :
    ((permUnitaryHom n σ).1 * A) y x = A (σ⁻¹ y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ y)]
  · simp [permUnitaryHom_apply]
  · intro z _ hz
    have hne : y ≠ σ z := fun h => hz (by rw [h]; exact (Equiv.symm_apply_apply σ z).symm)
    simp [permUnitaryHom_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right multiplication by a permutation matrix permutes columns. -/
theorem mul_permUnitaryHom_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (σ : Equiv.Perm (Fin n → Bool)) (y x : Fin n → Bool) :
    (A * (permUnitaryHom n σ).1) y x = A y (σ x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
  · simp [permUnitaryHom_apply]
  · intro z _ hz
    simp [permUnitaryHom_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Predicate that a unitary gate is a permutation matrix. -/
def IsPermutation {n : ℕ} (U : QubitUnitary n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n → Bool), U = permUnitaryHom n σ

/-- Characterization of `IsPermutation`. -/
theorem isPermutation_iff {n : ℕ} (U : QubitUnitary n) :
    IsPermutation U ↔ ∃ σ : Equiv.Perm (Fin n → Bool), U = permUnitaryHom n σ :=
  Iff.rfl

/-- The subgroup of all $n$-qubit permutation matrices. -/
noncomputable def permGroup (n : ℕ) : Subgroup (QubitUnitary n) :=
  (permUnitaryHom n).range

/-- Characterization of `permGroup n` membership. -/
theorem mem_permGroup_iff {n : ℕ} (U : QubitUnitary n) :
    U ∈ permGroup n ↔ IsPermutation U := by
  simp only [permGroup, MonoidHom.mem_range, IsPermutation, eq_comm]

/-- Predicate that a unitary gate is diagonal in the computational basis. -/
def IsDiagonal {n : ℕ} (U : QubitUnitary n) : Prop :=
  ∀ x y : Fin n → Bool, x ≠ y → U.1 x y = 0

/-- The diagonal entry of a unitary gate at basis state `x`. -/
def diagEntry {n : ℕ} (U : QubitUnitary n) (x : Fin n → Bool) : ℂ :=
  U.1 x x

/-- Construct a diagonal unitary from unit-modulus complex entries. -/
noncomputable def diagUnitary {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, star (f x) * f x = 1) : QubitUnitary n :=
  ⟨Matrix.diagonal f, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.diagonal f)ᴴ * Matrix.diagonal f = 1
    rw [conjTranspose_diagonal_eq, Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases h : y = x
    · subst h; simpa using hf y
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]⟩

/-- Underlying matrix of `diagUnitary f hf`. -/
@[simp] theorem diagUnitary_val {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, star (f x) * f x = 1) :
    (diagUnitary f hf).1 = Matrix.diagonal f := by
  rfl

/-- `diagUnitary f hf` is diagonal. -/
theorem diagUnitary_isDiagonal {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, star (f x) * f x = 1) : IsDiagonal (diagUnitary f hf) := by
  intro x y hxy
  simp [diagUnitary_val, Matrix.diagonal_apply_ne _ hxy]

/-- Diagonal entry of `diagUnitary f hf`. -/
@[simp] theorem diagEntry_diagUnitary {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, star (f x) * f x = 1) (x : Fin n → Bool) :
    diagEntry (diagUnitary f hf) x = f x := by
  simp [diagEntry, diagUnitary_val]

/-- A diagonal unitary matrix equals `Matrix.diagonal (diagEntry U)`. -/
theorem IsDiagonal.val_eq_diagonal {n : ℕ} {U : QubitUnitary n} (hU : IsDiagonal U) :
    U.1 = Matrix.diagonal (diagEntry U) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [diagEntry]
  · simp [Matrix.diagonal_apply_ne _ h, hU x y h]

/-- Each diagonal entry of a diagonal unitary has unit modulus (`star c * c = 1`). -/
theorem IsDiagonal.star_mul_diagEntry {n : ℕ} {U : QubitUnitary n} (hU : IsDiagonal U)
    (x : Fin n → Bool) : star (diagEntry U x) * diagEntry U x = 1 := by
  have h1 : (U⁻¹ * U).1 x x = 1 := by simp
  rw [unitary_mul_val, unitary_inv_val, hU.val_eq_diagonal, conjTranspose_diagonal_eq,
    Matrix.diagonal_mul_diagonal] at h1
  simpa using h1

/-- Each diagonal entry of a diagonal unitary satisfies `c * star c = 1`. -/
theorem IsDiagonal.diagEntry_mul_star {n : ℕ} {U : QubitUnitary n} (hU : IsDiagonal U)
    (x : Fin n → Bool) : diagEntry U x * star (diagEntry U x) = 1 := by
  rw [mul_comm]; exact hU.star_mul_diagEntry x

/-- Each diagonal entry of a diagonal unitary is nonzero. -/
theorem IsDiagonal.diagEntry_ne_zero {n : ℕ} {U : QubitUnitary n} (hU : IsDiagonal U)
    (x : Fin n → Bool) : diagEntry U x ≠ 0 := by
  intro h0
  have h1 := hU.diagEntry_mul_star x
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Two diagonal unitaries are equal iff their diagonal entries agree. -/
theorem IsDiagonal.ext {n : ℕ} {U V : QubitUnitary n} (hU : IsDiagonal U) (hV : IsDiagonal V)
    (h : ∀ x, diagEntry U x = diagEntry V x) : U = V := by
  apply Subtype.ext
  rw [hU.val_eq_diagonal, hV.val_eq_diagonal]
  congr 1; ext x; exact h x

/-- The identity gate is diagonal. -/
theorem isDiagonal_one (n : ℕ) : IsDiagonal (1 : QubitUnitary n) := by
  intro x y hxy; simp [Matrix.one_apply_ne hxy]

/-- Product of diagonal unitaries is diagonal. -/
theorem IsDiagonal.mul {n : ℕ} {U V : QubitUnitary n} (hU : IsDiagonal U) (hV : IsDiagonal V) :
    IsDiagonal (U * V) := by
  intro x y hxy
  rw [unitary_mul_val, hU.val_eq_diagonal, hV.val_eq_diagonal, Matrix.diagonal_mul_diagonal]
  simp [Matrix.diagonal_apply_ne _ hxy]

/-- Inverse of a diagonal unitary is diagonal. -/
theorem IsDiagonal.inv {n : ℕ} {U : QubitUnitary n} (hU : IsDiagonal U) :
    IsDiagonal U⁻¹ := by
  intro x y hxy
  rw [unitary_inv_val, hU.val_eq_diagonal, conjTranspose_diagonal_eq]
  simp [Matrix.diagonal_apply_ne _ hxy]

/-- Diagonal entries multiply pointwise. -/
theorem IsDiagonal.diagEntry_mul {n : ℕ} {U V : QubitUnitary n} (hU : IsDiagonal U)
    (hV : IsDiagonal V) (x : Fin n → Bool) :
    diagEntry (U * V) x = diagEntry U x * diagEntry V x := by
  rw [diagEntry, unitary_mul_val, hU.val_eq_diagonal, hV.val_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]

/-- Diagonal entries invert pointwise. -/
theorem IsDiagonal.diagEntry_inv {n : ℕ} {U : QubitUnitary n} (hU : IsDiagonal U)
    (x : Fin n → Bool) : diagEntry U⁻¹ x = (diagEntry U x)⁻¹ := by
  have hstar : diagEntry U⁻¹ x = star (diagEntry U x) := by
    rw [diagEntry, unitary_inv_val, hU.val_eq_diagonal, conjTranspose_diagonal_eq,
      Matrix.diagonal_apply_eq]
  rw [hstar]
  exact (inv_eq_of_mul_eq_one_left (hU.star_mul_diagEntry x)).symm

/-- Diagonal unitaries commute. -/
theorem IsDiagonal.mul_comm {n : ℕ} {U V : QubitUnitary n} (hU : IsDiagonal U)
    (hV : IsDiagonal V) : U * V = V * U := by
  apply IsDiagonal.ext (hU.mul hV) (hV.mul hU)
  intro x; rw [hU.diagEntry_mul hV, hV.diagEntry_mul hU, _root_.mul_comm]

/-- The subgroup of all diagonal $n$-qubit unitary gates. -/
def diagSubgroup (n : ℕ) : Subgroup (QubitUnitary n) where
  carrier := { U | IsDiagonal U }
  mul_mem' hU hV := hU.mul hV
  one_mem' := isDiagonal_one n
  inv_mem' hU := hU.inv

/-- Membership in `diagSubgroup n` is equivalent to `IsDiagonal`. -/
theorem mem_diagSubgroup_iff {n : ℕ} (U : QubitUnitary n) :
    U ∈ diagSubgroup n ↔ IsDiagonal U :=
  Iff.rfl

/-- Conjugating a diagonal unitary by a permutation matrix produces a diagonal unitary. -/
theorem IsDiagonal.conj_perm {n : ℕ} {D : QubitUnitary n} (hD : IsDiagonal D)
    (σ : Equiv.Perm (Fin n → Bool)) :
    IsDiagonal (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) := by
  intro y x hyx
  rw [unitary_mul_val, unitary_mul_val, ← map_inv, mul_permUnitaryHom_apply,
    permUnitaryHom_mul_apply]
  exact hD (σ⁻¹ y) (σ⁻¹ x) (fun h => hyx (σ⁻¹.injective h))

/-- Diagonal entries of a permutation-conjugated gate. -/
theorem diagEntry_conj_perm {n : ℕ} (D : QubitUnitary n)
    (σ : Equiv.Perm (Fin n → Bool)) (y : Fin n → Bool) :
    diagEntry (permUnitaryHom n σ * D * (permUnitaryHom n σ)⁻¹) y = diagEntry D (σ⁻¹ y) := by
  simp only [diagEntry, unitary_mul_val, ← map_inv, mul_permUnitaryHom_apply,
    permUnitaryHom_mul_apply]

/-- The only unitary matrix that is both a permutation matrix and diagonal is the identity. -/
theorem perm_eq_diag_imp_one {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)} {D : QubitUnitary n}
    (hD : IsDiagonal D) (heq : permUnitaryHom n σ = D) : σ = 1 ∧ D = 1 := by
  have hσ : σ = 1 := by
    refine Equiv.ext fun x => ?_
    by_contra hne
    have h0 := hD (σ x) x hne
    rw [← heq, permUnitaryHom_apply] at h0
    simp at h0
  refine ⟨hσ, ?_⟩
  rw [← heq, hσ, map_one]

/-- Scalar phase unitary `c • 1` for unit-modulus `c : ℂ`. -/
noncomputable def phaseUnitary (n : ℕ) (c : ℂ) (hc : star c * c = 1) : QubitUnitary n :=
  diagUnitary (fun _ => c) (fun _ => hc)

/-- Underlying matrix of `phaseUnitary n c hc`. -/
@[simp] theorem phaseUnitary_val {n : ℕ} (c : ℂ) (hc : star c * c = 1) :
    (phaseUnitary n c hc).1 = c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  simp only [phaseUnitary, diagUnitary_val, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `phaseUnitary n c hc` is diagonal. -/
theorem phaseUnitary_isDiagonal {n : ℕ} (c : ℂ) (hc : star c * c = 1) :
    IsDiagonal (phaseUnitary n c hc) :=
  diagUnitary_isDiagonal _ _

/-- `phaseUnitary` lies in the center of `QubitUnitary n`. -/
theorem phaseUnitary_mul_comm {n : ℕ} (c : ℂ) (hc : star c * c = 1) (U : QubitUnitary n) :
    phaseUnitary n c hc * U = U * phaseUnitary n c hc := by
  apply Subtype.ext
  simp [phaseUnitary_val]

/-- Product of two scalar phase unitaries. -/
theorem phaseUnitary_mul {n : ℕ} (c₁ c₂ : ℂ) (h₁ : star c₁ * c₁ = 1)
    (h₂ : star c₂ * c₂ = 1) :
    phaseUnitary n c₁ h₁ * phaseUnitary n c₂ h₂ =
      phaseUnitary n (c₁ * c₂) (by
        rw [star_mul']
        calc star c₁ * star c₂ * (c₁ * c₂) = (star c₁ * c₁) * (star c₂ * c₂) := by ring
          _ = 1 := by rw [h₁, h₂, mul_one]) := by
  apply Subtype.ext
  simp [phaseUnitary_val, smul_smul, mul_comm]

/-- Inverse of a scalar phase unitary. -/
theorem phaseUnitary_inv {n : ℕ} (c : ℂ) (hc : star c * c = 1) :
    (phaseUnitary n c hc)⁻¹ = phaseUnitary n (star c) (by rw [star_star, mul_comm, hc]) := by
  apply Subtype.ext
  simp [phaseUnitary_val]

/-- `phaseUnitary n 1 _ = 1`. -/
theorem phaseUnitary_one (n : ℕ) :
    phaseUnitary n 1 (by simp) = 1 := by
  apply Subtype.ext; simp [phaseUnitary_val]

/-- Scalar phase `i^r • 1` for `r : ZMod 4`. -/
noncomputable def pauliPhaseUnitary (n : ℕ) (r : ZMod 4) : QubitUnitary n :=
  phaseUnitary n (Complex.I ^ r.val) (by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
    simp)

/-- Diagonal entry of `phaseUnitary n c hc`. -/
@[simp] theorem diagEntry_phaseUnitary {n : ℕ} (c : ℂ) (hc : star c * c = 1) (x : Fin n → Bool) :
    diagEntry (phaseUnitary n c hc) x = c :=
  diagEntry_diagUnitary _ _ x

/-- Underlying matrix of `pauliPhaseUnitary n r`. -/
@[simp] theorem pauliPhaseUnitary_val (n : ℕ) (r : ZMod 4) :
    (pauliPhaseUnitary n r).1 =
      (Complex.I ^ r.val) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  phaseUnitary_val _ _

/-- Diagonal entry of `pauliPhaseUnitary n r`. -/
@[simp] theorem diagEntry_pauliPhaseUnitary (n : ℕ) (r : ZMod 4) (x : Fin n → Bool) :
    diagEntry (pauliPhaseUnitary n r) x = Complex.I ^ r.val :=
  diagEntry_phaseUnitary _ _ x

/-- `pauliPhaseUnitary n r` is diagonal. -/
theorem pauliPhaseUnitary_isDiagonal (n : ℕ) (r : ZMod 4) :
    IsDiagonal (pauliPhaseUnitary n r) :=
  phaseUnitary_isDiagonal _ _

/-- `pauliPhaseUnitary` lies in the center of `QubitUnitary n`. -/
theorem pauliPhaseUnitary_mul_comm (n : ℕ) (r : ZMod 4) (U : QubitUnitary n) :
    pauliPhaseUnitary n r * U = U * pauliPhaseUnitary n r :=
  phaseUnitary_mul_comm _ _ U

/-- Multiplication law for `pauliPhaseUnitary`. -/
theorem pauliPhaseUnitary_mul (n : ℕ) (r s : ZMod 4) :
    pauliPhaseUnitary n r * pauliPhaseUnitary n s = pauliPhaseUnitary n (r + s) := by
  apply Subtype.ext
  simp only [pauliPhaseUnitary, unitary_mul_val, phaseUnitary_val, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, ← pow_add]
  congr 1
  have hval : (r + s).val = (r.val + s.val) % 4 := ZMod.val_add r s
  have hpow : Complex.I ^ (r.val + s.val) = Complex.I ^ ((r.val + s.val) % 4) := by
    have hdiv := Nat.div_add_mod (r.val + s.val) 4
    conv_lhs => rw [← hdiv]
    rw [pow_add, pow_mul, show Complex.I ^ 4 = 1 by norm_num, one_pow, one_mul]
  rw [hval, hpow]

/-- `pauliPhaseUnitary n 0 = 1`. -/
theorem pauliPhaseUnitary_zero (n : ℕ) : pauliPhaseUnitary n 0 = 1 := by
  apply Subtype.ext; simp [pauliPhaseUnitary, phaseUnitary_val]

/-- Inverse of `pauliPhaseUnitary n r`. -/
theorem pauliPhaseUnitary_inv (n : ℕ) (r : ZMod 4) :
    (pauliPhaseUnitary n r)⁻¹ = pauliPhaseUnitary n (-r) := by
  exact inv_eq_of_mul_eq_one_right (by
    rw [pauliPhaseUnitary_mul, add_neg_cancel, pauliPhaseUnitary_zero])

/-! ### The $n$-qubit Pauli group $\mathcal{P}_n$ -/

/-- The Pauli $X$ string unitary `X^a` reusing `Cslib.Quantum.pauliXPow`. -/
noncomputable def pauliXUnitary {n : ℕ} (a : Fin n → Bool) : QubitUnitary n :=
  ⟨Cslib.Quantum.pauliXPow a, Cslib.Quantum.pauliXPow_mem_unitaryGroup a⟩

/-- The Pauli $Z$ string unitary `Z^b` reusing `Cslib.Quantum.pauliZPow`. -/
noncomputable def pauliZUnitary {n : ℕ} (b : Fin n → Bool) : QubitUnitary n :=
  ⟨Cslib.Quantum.pauliZPow b, Cslib.Quantum.pauliZPow_mem_unitaryGroup b⟩

/-- The Pauli string unitary `X^a Z^b`. -/
noncomputable def pauliStringUnitary {n : ℕ} (a b : Fin n → Bool) : QubitUnitary n :=
  pauliXUnitary a * pauliZUnitary b

/-- Factoring `pauliStringUnitary a b` as `pauliXUnitary a * pauliZUnitary b`. -/
theorem pauliStringUnitary_eq_mul {n : ℕ} (a b : Fin n → Bool) :
    pauliStringUnitary a b = pauliXUnitary a * pauliZUnitary b := by
  rfl

/-- Underlying matrix of `pauliStringUnitary a b` is `Cslib.Quantum.pauliString a b`. -/
@[simp] theorem pauliStringUnitary_val {n : ℕ} (a b : Fin n → Bool) :
    (pauliStringUnitary a b).1 = Cslib.Quantum.pauliString a b := by
  rfl

/-- `pauliXUnitary a` is the permutation unitary of bitstring translation `x ↦ x + a`. -/
theorem pauliXUnitary_eq_permUnitaryHom {n : ℕ} (a : Fin n → Bool) :
    pauliXUnitary a = permUnitaryHom n (Equiv.addRight a) := by
  apply Subtype.ext
  ext y x
  change Cslib.Quantum.pauliXPow a y x = (permUnitaryHom n (Equiv.addRight a)).1 y x
  rw [Cslib.Quantum.pauliXPow_apply, permUnitaryHom_apply]
  simp only [Equiv.coe_addRight]
  have hiff : x = y + a ↔ y = x + a := by
    constructor <;> (intro h; subst h; rw [Cslib.BitString.add_cancel_right])
  exact if_congr hiff rfl rfl

/-- Every Pauli $X$ string is a permutation gate. -/
theorem pauliXUnitary_isPermutation {n : ℕ} (a : Fin n → Bool) :
    IsPermutation (pauliXUnitary a) :=
  ⟨Equiv.addRight a, pauliXUnitary_eq_permUnitaryHom a⟩

/-- Every Pauli $Z$ string is a diagonal gate. -/
theorem pauliZUnitary_isDiagonal {n : ℕ} (b : Fin n → Bool) :
    IsDiagonal (pauliZUnitary b) := by
  intro y x hyx
  change Cslib.Quantum.pauliZPow b y x = 0
  rw [Cslib.Quantum.pauliZPow_apply]
  simp [hyx]

/-- Diagonal entry of `pauliZUnitary b`. -/
@[simp] theorem diagEntry_pauliZUnitary {n : ℕ} (b x : Fin n → Bool) :
    diagEntry (pauliZUnitary b) x = (signVal (b ⬝ᵥ x) : ℂ) := by
  change Cslib.Quantum.pauliZPow b x x = _
  rw [Cslib.Quantum.pauliZPow_apply]
  simp

@[simp] theorem pauliXUnitary_mul {n : ℕ} (a a' : Fin n → Bool) :
    pauliXUnitary a * pauliXUnitary a' = pauliXUnitary (a + a') :=
  Subtype.ext (Cslib.Quantum.pauliXPow_mul a a')

@[simp] theorem pauliZUnitary_mul {n : ℕ} (b b' : Fin n → Bool) :
    pauliZUnitary b * pauliZUnitary b' = pauliZUnitary (b + b') :=
  Subtype.ext (Cslib.Quantum.pauliZPow_mul b b')

@[simp] theorem pauliXUnitary_zero (n : ℕ) :
    pauliXUnitary (0 : Fin n → Bool) = 1 :=
  Subtype.ext Cslib.Quantum.pauliXPow_zero

@[simp] theorem pauliZUnitary_zero (n : ℕ) :
    pauliZUnitary (0 : Fin n → Bool) = 1 :=
  Subtype.ext Cslib.Quantum.pauliZPow_zero

theorem pauliXUnitary_mul_self {n : ℕ} (a : Fin n → Bool) :
    pauliXUnitary a * pauliXUnitary a = 1 :=
  Subtype.ext (Cslib.Quantum.pauliXPow_mul_self a)

theorem pauliZUnitary_mul_self {n : ℕ} (b : Fin n → Bool) :
    pauliZUnitary b * pauliZUnitary b = 1 :=
  Subtype.ext (Cslib.Quantum.pauliZPow_mul_self b)

@[simp] theorem pauliXUnitary_inv {n : ℕ} (a : Fin n → Bool) :
    (pauliXUnitary a)⁻¹ = pauliXUnitary a :=
  inv_eq_of_mul_eq_one_right (pauliXUnitary_mul_self a)

@[simp] theorem pauliZUnitary_inv {n : ℕ} (b : Fin n → Bool) :
    (pauliZUnitary b)⁻¹ = pauliZUnitary b :=
  inv_eq_of_mul_eq_one_right (pauliZUnitary_mul_self b)

/-- Sign phase as a `pauliPhaseUnitary`: `signVal false = 1`, `signVal true = -1 = i^2`. -/
theorem phaseUnitary_signVal (n : ℕ) (b : Bool) :
    pauliPhaseUnitary n (if b then 2 else 0) =
      phaseUnitary n (signVal b : ℂ) (by cases b <;> simp [signVal]) := by
  cases b
  · apply Subtype.ext; simp [pauliPhaseUnitary, phaseUnitary_val, signVal]
  · apply Subtype.ext
    simp only [↓reduceIte, pauliPhaseUnitary, phaseUnitary_val, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one]
    congr 1
    change Complex.I ^ 2 = -1
    exact Complex.I_sq

/-- Fundamental Pauli commutation: `Z^b * X^a = (-1)^{a · b} X^a Z^b`. -/
theorem pauliZUnitary_mul_pauliXUnitary {n : ℕ} (a b : Fin n → Bool) :
    pauliZUnitary b * pauliXUnitary a =
      pauliPhaseUnitary n (if a ⬝ᵥ b then 2 else 0) * (pauliXUnitary a * pauliZUnitary b) := by
  rw [phaseUnitary_signVal]
  apply Subtype.ext
  rw [unitary_mul_val, unitary_mul_val, unitary_mul_val, phaseUnitary_val,
    Matrix.smul_mul, Matrix.one_mul]
  exact Cslib.Quantum.pauliZPow_mul_pauliXPow a b

/-- Product of two Pauli strings `X^a Z^b` and `X^{a'} Z^{b'}`. -/
theorem pauliStringUnitary_mul {n : ℕ} (a b a' b' : Fin n → Bool) :
    pauliStringUnitary a b * pauliStringUnitary a' b' =
      pauliPhaseUnitary n (if a' ⬝ᵥ b then 2 else 0) *
        pauliStringUnitary (a + a') (b + b') := by
  simp only [pauliStringUnitary]
  calc pauliXUnitary a * pauliZUnitary b * (pauliXUnitary a' * pauliZUnitary b')
      = pauliXUnitary a * (pauliZUnitary b * pauliXUnitary a') * pauliZUnitary b' := by
        simp [mul_assoc]
    _ = pauliXUnitary a * (pauliPhaseUnitary n (if a' ⬝ᵥ b then 2 else 0) *
          (pauliXUnitary a' * pauliZUnitary b)) * pauliZUnitary b' := by
        rw [pauliZUnitary_mul_pauliXUnitary]
    _ = pauliPhaseUnitary n (if a' ⬝ᵥ b then 2 else 0) *
          ((pauliXUnitary a * pauliXUnitary a') * (pauliZUnitary b * pauliZUnitary b')) := by
        rw [← mul_assoc (pauliXUnitary a), ← pauliPhaseUnitary_mul_comm]
        group
    _ = pauliPhaseUnitary n (if a' ⬝ᵥ b then 2 else 0) *
          (pauliXUnitary (a + a') * pauliZUnitary (b + b')) := by
        rw [pauliXUnitary_mul, pauliZUnitary_mul]

/-- Inverse of a Pauli string `X^a Z^b`. -/
theorem pauliStringUnitary_inv {n : ℕ} (a b : Fin n → Bool) :
    (pauliStringUnitary a b)⁻¹ =
      pauliPhaseUnitary n (if a ⬝ᵥ b then 2 else 0) * pauliStringUnitary a b := by
  simp only [pauliStringUnitary, _root_.mul_inv_rev, pauliXUnitary_inv, pauliZUnitary_inv]
  exact pauliZUnitary_mul_pauliXUnitary a b

/-- The square of `X^a Z^b` is `±1`. -/
theorem pauliStringUnitary_sq {n : ℕ} (a b : Fin n → Bool) :
    pauliStringUnitary a b * pauliStringUnitary a b =
      pauliPhaseUnitary n (if a ⬝ᵥ b then 2 else 0) := by
  rw [pauliStringUnitary_mul, Cslib.BitString.add_self, Cslib.BitString.add_self]
  simp [pauliStringUnitary]

/-- The $n$-qubit Pauli group $\mathcal{P}_n = \{ i^r X^a Z^b \}$. -/
noncomputable def pauliGroup (n : ℕ) : Subgroup (QubitUnitary n) where
  carrier := { U | ∃ (r : ZMod 4) (a b : Fin n → Bool),
    U = pauliPhaseUnitary n r * pauliStringUnitary a b }
  one_mem' := ⟨0, 0, 0, by simp [pauliPhaseUnitary_zero, pauliStringUnitary]⟩
  mul_mem' := by
    rintro _ _ ⟨r₁, a₁, b₁, rfl⟩ ⟨r₂, a₂, b₂, rfl⟩
    refine ⟨r₁ + r₂ + (if a₂ ⬝ᵥ b₁ then 2 else 0), a₁ + a₂, b₁ + b₂, ?_⟩
    calc (pauliPhaseUnitary n r₁ * pauliStringUnitary a₁ b₁) *
          (pauliPhaseUnitary n r₂ * pauliStringUnitary a₂ b₂)
        = pauliPhaseUnitary n r₁ * pauliPhaseUnitary n r₂ *
            (pauliStringUnitary a₁ b₁ * pauliStringUnitary a₂ b₂) := by
          rw [mul_assoc, ← mul_assoc (pauliStringUnitary a₁ b₁),
            ← pauliPhaseUnitary_mul_comm, mul_assoc, mul_assoc]
      _ = pauliPhaseUnitary n (r₁ + r₂) *
            (pauliPhaseUnitary n (if a₂ ⬝ᵥ b₁ then 2 else 0) *
              pauliStringUnitary (a₁ + a₂) (b₁ + b₂)) := by
          rw [pauliPhaseUnitary_mul, pauliStringUnitary_mul]
      _ = _ := by rw [← mul_assoc, pauliPhaseUnitary_mul]
  inv_mem' := by
    rintro _ ⟨r, a, b, rfl⟩
    refine ⟨-r + (if a ⬝ᵥ b then 2 else 0), a, b, ?_⟩
    rw [_root_.mul_inv_rev, pauliPhaseUnitary_inv, pauliStringUnitary_inv]
    calc (pauliPhaseUnitary n (if a ⬝ᵥ b then 2 else 0) * pauliStringUnitary a b) *
          pauliPhaseUnitary n (-r)
        = pauliPhaseUnitary n (if a ⬝ᵥ b then 2 else 0) *
            (pauliPhaseUnitary n (-r) * pauliStringUnitary a b) := by
          rw [mul_assoc, ← pauliPhaseUnitary_mul_comm]
      _ = pauliPhaseUnitary n (-r + if a ⬝ᵥ b then 2 else 0) * pauliStringUnitary a b := by
          rw [← mul_assoc, pauliPhaseUnitary_mul, add_comm]

/-- Membership characterization for `pauliGroup n`. -/
theorem mem_pauliGroup_iff {n : ℕ} (U : QubitUnitary n) :
    U ∈ pauliGroup n ↔ ∃ (r : ZMod 4) (a b : Fin n → Bool),
      U = pauliPhaseUnitary n r * pauliStringUnitary a b :=
  Iff.rfl

theorem pauliPhaseUnitary_mem_pauliGroup (n : ℕ) (r : ZMod 4) :
    pauliPhaseUnitary n r ∈ pauliGroup n :=
  ⟨r, 0, 0, by simp [pauliStringUnitary]⟩

theorem pauliXUnitary_mem_pauliGroup {n : ℕ} (a : Fin n → Bool) :
    pauliXUnitary a ∈ pauliGroup n :=
  ⟨0, a, 0, by simp [pauliPhaseUnitary_zero, pauliStringUnitary]⟩

theorem pauliZUnitary_mem_pauliGroup {n : ℕ} (b : Fin n → Bool) :
    pauliZUnitary b ∈ pauliGroup n :=
  ⟨0, 0, b, by simp [pauliPhaseUnitary_zero, pauliStringUnitary]⟩

theorem pauliStringUnitary_mem_pauliGroup {n : ℕ} (a b : Fin n → Bool) :
    pauliStringUnitary a b ∈ pauliGroup n :=
  ⟨0, a, b, by simp [pauliPhaseUnitary_zero]⟩

/-- The $n$-qubit Pauli group is finite. -/
noncomputable instance pauliGroup_finite (n : ℕ) : Finite (pauliGroup n) := by
  let f : ZMod 4 × (Fin n → Bool) × (Fin n → Bool) → pauliGroup n := fun t =>
    ⟨pauliPhaseUnitary n t.1 * pauliStringUnitary t.2.1 t.2.2, ⟨t.1, t.2.1, t.2.2, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨U, r, a, b, rfl⟩
    exact ⟨(r, a, b), rfl⟩
  exact Finite.of_surjective f hf

/-- Every element of `pauliGroup n` satisfies `P^4 = 1`. -/
theorem pauliGroup_pow_four {n : ℕ} {P : QubitUnitary n} (hP : P ∈ pauliGroup n) :
    P ^ 4 = 1 := by
  rcases hP with ⟨r, a, b, rfl⟩
  have hsq : (pauliPhaseUnitary n r * pauliStringUnitary a b) ^ 2 =
      pauliPhaseUnitary n (r + r + if a ⬝ᵥ b then 2 else 0) := by
    calc (pauliPhaseUnitary n r * pauliStringUnitary a b) ^ 2
        = (pauliPhaseUnitary n r * pauliPhaseUnitary n r) *
            (pauliStringUnitary a b * pauliStringUnitary a b) := by
          rw [sq, mul_assoc, ← mul_assoc (pauliStringUnitary a b), ← pauliPhaseUnitary_mul_comm]
          group
      _ = pauliPhaseUnitary n (r + r) * pauliPhaseUnitary n (if a ⬝ᵥ b then 2 else 0) := by
          rw [pauliPhaseUnitary_mul, pauliStringUnitary_sq]
      _ = _ := pauliPhaseUnitary_mul n _ _
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, sq, pauliPhaseUnitary_mul]
  have h0 : (r + r + if a ⬝ᵥ b then 2 else 0) + (r + r + if a ⬝ᵥ b then 2 else 0) = 0 := by
    cases a ⬝ᵥ b <;> fin_cases r <;> decide
  rw [h0, pauliPhaseUnitary_zero]

/-- If `c^2 = ±1`, then `c = i^r` for some `r : ZMod 4`. -/
theorem phase_eq_pauliPhase_of_sq_eq_sign {c : ℂ}
    {s : Bool} (hsq : c ^ 2 = (signVal s : ℂ)) :
    ∃ r : ZMod 4, c = Complex.I ^ r.val := by
  cases s
  · simp only [signVal_false, Complex.ofReal_one] at hsq
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨2, by change (-1 : ℂ) = Complex.I ^ 2; exact Complex.I_sq.symm⟩
  · simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one] at hsq
    have h1 : (c - Complex.I) * (c + Complex.I) = 0 := by
      calc (c - Complex.I) * (c + Complex.I) = c ^ 2 - Complex.I ^ 2 := by ring
        _ = -1 - (-1) := by rw [hsq, Complex.I_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h1 with h | h
    · exact ⟨1, by rw [sub_eq_zero.mp h]; change Complex.I = Complex.I ^ 1; simp⟩
    · refine ⟨3, ?_⟩
      have hc : c = -Complex.I := eq_neg_of_add_eq_zero_left h
      rw [hc]
      change -Complex.I = Complex.I ^ 3
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq, pow_one]; ring

/-- Helper: `star (signVal s : ℂ) * (signVal s : ℂ) = 1`. -/
theorem signVal_star_mul (s : Bool) : star (signVal s : ℂ) * (signVal s : ℂ) = 1 := by
  cases s <;> simp [signVal]

/-- Entrywise characterization of `pauliStringUnitary`: a unitary that conjugates every
`X^a` and `Z^b` to itself up to `±1` is a phased Pauli string. -/
theorem exists_phase_pauliString_of_conj_pauli_sign {n : ℕ} (U : QubitUnitary n)
    (hZ : ∀ b : Fin n → Bool, ∃ s : Bool,
      pauliZUnitary b * U * pauliZUnitary b =
        phaseUnitary n (signVal s : ℂ) (signVal_star_mul s) * U)
    (hX : ∀ a : Fin n → Bool, ∃ s : Bool,
      pauliXUnitary a * U * pauliXUnitary a =
        phaseUnitary n (signVal s : ℂ) (signVal_star_mul s) * U) :
    ∃ (c : ℂ) (hc : star c * c = 1) (a b : Fin n → Bool),
      U = phaseUnitary n c hc * pauliStringUnitary a b := by
  have hex : ∃ y₀ x₀ : Fin n → Bool, U.1 y₀ x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hU0 : U.1 = 0 := by ext y x; exact hall y x
    have h1 : (U⁻¹ * U).1 0 0 = 1 := by simp
    rw [unitary_mul_val, hU0, Matrix.mul_zero, Matrix.zero_apply] at h1
    exact zero_ne_one h1
  rcases hex with ⟨y₀, x₀, hne₀⟩
  let a₀ : Fin n → Bool := y₀ + x₀
  have hsupp : ∀ y x : Fin n → Bool, y + x ≠ a₀ → U.1 y x = 0 := by
    intro y x hne
    have hex_i : ∃ i : Fin n, (y + x) i ≠ a₀ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex_i with ⟨i, hi⟩
    let b : Fin n → Bool := fun j => decide (j = i)
    rcases hZ b with ⟨s, hs⟩
    have hentry : ∀ u v : Fin n → Bool,
        (signVal (b ⬝ᵥ (u + v)) : ℂ) * U.1 u v = (signVal s : ℂ) * U.1 u v := by
      intro u v
      have h := congr_arg (fun M : QubitUnitary n => M.1 u v) hs
      rw [unitary_mul_val, unitary_mul_val, unitary_mul_val, phaseUnitary_val,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul] at h
      have hL : ((pauliZUnitary b).1 * U.1 * (pauliZUnitary b).1) u v =
          (signVal (b ⬝ᵥ (u + v)) : ℂ) * U.1 u v := by
        rw [(pauliZUnitary_isDiagonal b).val_eq_diagonal]
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, diagEntry_pauliZUnitary]
        rw [dotProduct_add_bool, signVal_xor, Complex.ofReal_mul]
        ring
      rw [hL] at h
      exact h
    have h0 := hentry y₀ x₀
    have h1 := hentry y x
    have hs_eq : (signVal (b ⬝ᵥ a₀) : ℂ) = (signVal s : ℂ) :=
      mul_right_cancel₀ hne₀ h0
    have hdot_eval : ∀ v : Fin n → Bool, b ⬝ᵥ v = v i := by
      intro v
      simp only [dotProduct]
      rw [Finset.sum_eq_single i]
      · simp only [b, decide_true, bool_mul_eq_and, Bool.true_and]
      · intro j _ hji
        simp only [b, decide_eq_false hji, bool_mul_eq_and, Bool.false_and]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hs_eq, hdot_eval (y + x), hdot_eval a₀] at h1
    by_contra hUyx
    have heq_sign : (signVal ((y + x) i) : ℂ) = (signVal (a₀ i) : ℂ) :=
      mul_right_cancel₀ hUyx h1
    have hreal : signVal ((y + x) i) = signVal (a₀ i) := Complex.ofReal_injective heq_sign
    cases hA : (y + x) i <;> cases hB : a₀ i <;>
      simp [hA, hB, signVal] at hi hreal <;> norm_num at hreal
  let D : QubitUnitary n := pauliXUnitary a₀ * U
  have hD : IsDiagonal D := by
    intro y x hyx
    rw [unitary_mul_val, pauliXUnitary_eq_permUnitaryHom, permUnitaryHom_mul_apply]
    apply hsupp
    intro heq
    apply hyx
    have h1 : (Equiv.addRight a₀)⁻¹ y = y + a₀ := by
      change (Equiv.addRight a₀).symm y = y + a₀
      apply (Equiv.addRight a₀).injective
      simp [Cslib.BitString.add_cancel_right]
    rw [h1] at heq
    have h2 : y + a₀ + x + a₀ = a₀ + a₀ := congrArg (· + a₀) heq
    rw [Cslib.BitString.add_self] at h2
    have h3 : y + x = 0 := by
      calc y + x = y + x + (a₀ + a₀) := by rw [Cslib.BitString.add_self, add_zero]
        _ = y + a₀ + x + a₀ := by abel
        _ = 0 := h2
    calc y = y + (y + x) := by rw [h3, add_zero]
      _ = x := Cslib.BitString.add_cancel_left y x
  have hDX : ∀ a : Fin n → Bool, ∃ s : Bool,
      ∀ z : Fin n → Bool, diagEntry D (z + a) = (signVal s : ℂ) * diagEntry D z := by
    intro a
    rcases hX a with ⟨s, hs⟩
    refine ⟨s, fun z => ?_⟩
    have hcomm : pauliXUnitary a * D * pauliXUnitary a =
        phaseUnitary n (signVal s : ℂ) (signVal_star_mul s) * D := by
      simp only [D]
      have hpa : pauliXUnitary a * (pauliXUnitary a₀ * U) * pauliXUnitary a =
          pauliXUnitary a₀ * (pauliXUnitary a * U * pauliXUnitary a) := by
        calc pauliXUnitary a * (pauliXUnitary a₀ * U) * pauliXUnitary a
            = (pauliXUnitary a * pauliXUnitary a₀) * (U * pauliXUnitary a) := by group
          _ = (pauliXUnitary a₀ * pauliXUnitary a) * (U * pauliXUnitary a) := by
              rw [pauliXUnitary_mul, pauliXUnitary_mul, add_comm]
          _ = pauliXUnitary a₀ * (pauliXUnitary a * U * pauliXUnitary a) := by group
      rw [hpa, hs, ← mul_assoc, ← phaseUnitary_mul_comm, mul_assoc]
    have h := congr_arg (fun M : QubitUnitary n => diagEntry M z) hcomm
    have hL : diagEntry (pauliXUnitary a * D * pauliXUnitary a) z = diagEntry D (z + a) := by
      have hinv : pauliXUnitary a * D * pauliXUnitary a =
          permUnitaryHom n (Equiv.addRight a) * D * (permUnitaryHom n (Equiv.addRight a))⁻¹ := by
        rw [← pauliXUnitary_eq_permUnitaryHom, pauliXUnitary_inv]
      rw [hinv, diagEntry_conj_perm]
      have hsymm : (Equiv.addRight a)⁻¹ z = z + a := by
        apply (Equiv.addRight a).injective
        change (Equiv.addRight a) ((Equiv.addRight a).symm z) = z + a + a
        rw [Equiv.apply_symm_apply, Cslib.BitString.add_cancel_right]
      rw [hsymm]
    have hR : diagEntry (phaseUnitary n (signVal s : ℂ) (signVal_star_mul s) * D) z =
        (signVal s : ℂ) * diagEntry D z := by
      rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hD]
      simp [phaseUnitary]
    rw [hL, hR] at h
    exact h
  let c : ℂ := diagEntry D 0
  have hc : star c * c = 1 := hD.star_mul_diagEntry 0
  have hc_ne : c ≠ 0 := hD.diagEntry_ne_zero 0
  let s_fn : (Fin n → Bool) → Bool := fun a => Classical.choose (hDX a)
  have hs_spec : ∀ a z : Fin n → Bool,
      diagEntry D (z + a) = (signVal (s_fn a) : ℂ) * diagEntry D z :=
    fun a => Classical.choose_spec (hDX a)
  have hs_add : ∀ a a' : Fin n → Bool, s_fn (a + a') = (s_fn a ^^ s_fn a') := by
    intro a a'
    have h1 := hs_spec (a + a') 0
    have h2 : diagEntry D (0 + (a + a')) =
        (signVal (s_fn a) : ℂ) * ((signVal (s_fn a') : ℂ) * diagEntry D 0) := by
      rw [zero_add, ← hs_spec a' 0, zero_add, add_comm, ← hs_spec a a']
    rw [h1, ← mul_assoc, ← Complex.ofReal_mul, ← signVal_xor] at h2
    have hreal : signVal (s_fn (a + a')) = signVal (s_fn a ^^ s_fn a') :=
      Complex.ofReal_injective (mul_right_cancel₀ hc_ne h2)
    cases hA : s_fn (a + a') <;> cases hB : (s_fn a ^^ s_fn a') <;>
      simp [hA, hB, signVal] at hreal ⊢ <;> norm_num at hreal
  let b₀ : Fin n → Bool := fun i => s_fn (fun j => decide (j = i))
  have hs_eq_dot : ∀ a : Fin n → Bool, s_fn a = b₀ ⬝ᵥ a := by
    intro a
    have ha_sum : a = ∑ i : Fin n, (fun j => if j = i then a i else false) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs_zero : s_fn 0 = false := by
      have h0 := hs_add 0 0
      rw [add_zero] at h0
      cases hs0 : s_fn 0 <;> simp [hs0] at h0 ⊢
    have hs_finset : ∀ (t : Finset (Fin n)) (g : Fin n → (Fin n → Bool)),
        s_fn (∑ i ∈ t, g i) = ∑ i ∈ t, s_fn (g i) := by
      classical
      intro t g
      induction t using Finset.induction with
      | empty => simp [hs_zero]; rfl
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, hs_add, ih]
        rfl
    conv_lhs => rw [ha_sum]
    rw [hs_finset]
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    cases hai : a i
    · have h0 : (fun j : Fin n => if j = i then false else false) = 0 := by
        ext j; simp only [ite_self]; rfl
      rw [h0, hs_zero]; cases b₀ i <;> rfl
    · have h1 : (fun j : Fin n => if j = i then true else false) =
          (fun j => decide (j = i)) := by ext j; by_cases h : j = i <;> simp [h]
      rw [h1]; change b₀ i = b₀ i * true; cases b₀ i <;> rfl
  have hD_eq : D = phaseUnitary n c hc * pauliZUnitary b₀ := by
    apply IsDiagonal.ext hD ((phaseUnitary_isDiagonal c hc).mul (pauliZUnitary_isDiagonal b₀))
    intro x
    rw [(phaseUnitary_isDiagonal c hc).diagEntry_mul (pauliZUnitary_isDiagonal b₀),
      diagEntry_pauliZUnitary]
    have h := hs_spec x 0
    rw [zero_add, hs_eq_dot x] at h
    simp only [phaseUnitary, diagEntry_diagUnitary, c]
    rw [h, mul_comm]
  refine ⟨c, hc, a₀, b₀, ?_⟩
  calc U = pauliXUnitary a₀ * D := by
        simp [D, ← mul_assoc]
    _ = pauliXUnitary a₀ * (phaseUnitary n c hc * pauliZUnitary b₀) := by rw [hD_eq]
    _ = phaseUnitary n c hc * pauliStringUnitary a₀ b₀ := by
        rw [← mul_assoc, ← phaseUnitary_mul_comm, mul_assoc, pauliStringUnitary]

/-! ### The Clifford Hierarchy $\mathcal{CH}_k$ -/

/-- The $k$-th level $\mathcal{CH}_k$ of the $n$-qubit Clifford hierarchy (Eq. `CHdef`, L69–72).
Level 0 consists of Pauli phases $\{i^r I\}$, level 1 is the $n$-qubit Pauli group
$\mathcal{P}_n$, and for $k \ge 2$, $U \in \mathcal{CH}_k \iff \forall P \in \mathcal{P}_n,
U P U^\dagger \in \mathcal{CH}_{k-1}$. -/
noncomputable def cliffordHierarchy (n : ℕ) : ℕ → Set (QubitUnitary n)
  | 0 => { U | ∃ r : ZMod 4, U = pauliPhaseUnitary n r }
  | 1 => (pauliGroup n : Set (QubitUnitary n))
  | k + 2 => { U | ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ cliffordHierarchy n (k + 1) }

/-- Membership in the full $n$-qubit Clifford hierarchy
$\mathcal{CH} = \bigcup_{k \ge 1} \mathcal{CH}_k$. -/
def inCliffordHierarchy (n : ℕ) (U : QubitUnitary n) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ U ∈ cliffordHierarchy n k

theorem mem_cliffordHierarchy_one_iff {n : ℕ} (U : QubitUnitary n) :
    U ∈ cliffordHierarchy n 1 ↔ U ∈ pauliGroup n :=
  Iff.rfl

theorem mem_cliffordHierarchy_succ_iff {n k : ℕ} (hk : 1 ≤ k) (U : QubitUnitary n) :
    U ∈ cliffordHierarchy n (k + 1) ↔
      ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ cliffordHierarchy n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- `cliffordHierarchy n 1 ⊆ cliffordHierarchy n 2`: every Pauli gate is Clifford. -/
theorem cliffordHierarchy_one_subset_two (n : ℕ) :
    cliffordHierarchy n 1 ⊆ cliffordHierarchy n 2 := by
  intro U hU P hP
  exact (pauliGroup n).mul_mem ((pauliGroup n).mul_mem hU hP) ((pauliGroup n).inv_mem hU)

/-- `cliffordHierarchy n 0 ⊆ cliffordHierarchy n 1`. -/
theorem cliffordHierarchy_zero_subset_one (n : ℕ) :
    cliffordHierarchy n 0 ⊆ cliffordHierarchy n 1 := by
  rintro U ⟨r, rfl⟩
  exact pauliPhaseUnitary_mem_pauliGroup n r

/-- Monotonicity of the Clifford hierarchy: $\mathcal{CH}_k \subseteq \mathcal{CH}_{k+1}$. -/
theorem cliffordHierarchy_subset_succ (n k : ℕ) :
    cliffordHierarchy n k ⊆ cliffordHierarchy n (k + 1) := by
  induction k with
  | zero => exact cliffordHierarchy_zero_subset_one n
  | succ k ih =>
    cases k with
    | zero => exact cliffordHierarchy_one_subset_two n
    | succ m =>
      intro U hU P hP
      exact ih (hU P hP)

/-- Monotonicity of the Clifford hierarchy:
$k \le l \implies \mathcal{CH}_k \subseteq \mathcal{CH}_l$. -/
theorem cliffordHierarchy_mono {n k l : ℕ} (hkl : k ≤ l) :
    cliffordHierarchy n k ⊆ cliffordHierarchy n l := by
  induction hkl with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (cliffordHierarchy_subset_succ n _)

/-- `1 ∈ cliffordHierarchy n k` for every `k`. -/
theorem one_mem_cliffordHierarchy (n k : ℕ) : (1 : QubitUnitary n) ∈ cliffordHierarchy n k :=
  cliffordHierarchy_mono (Nat.zero_le k) ⟨0, (pauliPhaseUnitary_zero n).symm⟩

/-- Every global phase `c • 1` lies in $\mathcal{CH}_k$ for all $k \ge 2$. -/
theorem phaseUnitary_mem_cliffordHierarchy {n k : ℕ} (hk : 2 ≤ k) (c : ℂ)
    (hc : star c * c = 1) : phaseUnitary n c hc ∈ cliffordHierarchy n k := by
  apply cliffordHierarchy_mono hk
  intro P hP
  rw [phaseUnitary_mul_comm, mul_assoc, mul_inv_cancel, mul_one]
  exact hP

/-- The $n$-qubit Clifford group $\mathcal{CH}_2$ forms a subgroup of $U(2^n)$. -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (QubitUnitary n) where
  carrier := cliffordHierarchy n 2
  one_mem' := one_mem_cliffordHierarchy n 2
  mul_mem' := by
    intro U V hU hV P hP
    have h1 : (U * V) * P * (U * V)⁻¹ = U * (V * P * V⁻¹) * U⁻¹ := by group
    rw [h1]
    exact hU _ (hV P hP)
  inv_mem' := by
    intro U hU
    let f : pauliGroup n → pauliGroup n := fun P => ⟨U * P.1 * U⁻¹, hU P.1 P.2⟩
    have hf_inj : Function.Injective f := by
      intro P Q hPQ
      apply Subtype.ext
      have h : U * P.1 * U⁻¹ = U * Q.1 * U⁻¹ := congr_arg Subtype.val hPQ
      exact mul_left_cancel (mul_right_cancel h)
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    intro Q hQ
    rcases hf_surj ⟨Q, hQ⟩ with ⟨P, hP⟩
    have hPQ : U * P.1 * U⁻¹ = Q := congr_arg Subtype.val hP
    have hinv : U⁻¹ * Q * U⁻¹⁻¹ = P.1 := by rw [← hPQ]; group
    rw [hinv]
    exact P.2

theorem mem_cliffordGroup_iff {n : ℕ} (U : QubitUnitary n) :
    U ∈ cliffordGroup n ↔ U ∈ cliffordHierarchy n 2 :=
  Iff.rfl

/-- Direct conjugation characterization of `cliffordGroup n`. -/
theorem mem_cliffordGroup_iff_forall_pauli {n : ℕ} (U : QubitUnitary n) :
    U ∈ cliffordGroup n ↔ ∀ P ∈ pauliGroup n, U * P * U⁻¹ ∈ pauliGroup n :=
  Iff.rfl

theorem pauliGroup_le_cliffordGroup (n : ℕ) : pauliGroup n ≤ cliffordGroup n :=
  cliffordHierarchy_one_subset_two n

theorem phaseUnitary_mem_cliffordGroup (n : ℕ) (c : ℂ) (hc : star c * c = 1) :
    phaseUnitary n c hc ∈ cliffordGroup n :=
  phaseUnitary_mem_cliffordHierarchy le_rfl c hc

/-- A unitary $U$ lies in $\mathcal{CH}_{k+1}$ ($k \ge 1$) iff its conjugates of all
Pauli strings $X^a Z^b$ lie in $\mathcal{CH}_k$. -/
theorem mem_cliffordHierarchy_succ_iff_pauliString {n k : ℕ} (hk : 1 ≤ k) (U : QubitUnitary n) :
    U ∈ cliffordHierarchy n (k + 1) ↔
      ∀ a b : Fin n → Bool, U * pauliStringUnitary a b * U⁻¹ ∈ cliffordHierarchy n k := by
  rw [mem_cliffordHierarchy_succ_iff hk]
  constructor
  · intro h a b
    exact h _ (pauliStringUnitary_mem_pauliGroup a b)
  · intro h P hP
    rcases hP with ⟨r, a, b, rfl⟩
    have hconj : U * (pauliPhaseUnitary n r * pauliStringUnitary a b) * U⁻¹ =
        pauliPhaseUnitary n r * (U * pauliStringUnitary a b * U⁻¹) := by
      calc U * (pauliPhaseUnitary n r * pauliStringUnitary a b) * U⁻¹
          = (U * pauliPhaseUnitary n r) * pauliStringUnitary a b * U⁻¹ := by simp [mul_assoc]
        _ = (pauliPhaseUnitary n r * U) * pauliStringUnitary a b * U⁻¹ := by
            rw [pauliPhaseUnitary_mul_comm]
        _ = pauliPhaseUnitary n r * (U * pauliStringUnitary a b * U⁻¹) := by simp [mul_assoc]
    rw [hconj]
    have hph : ∀ m : ℕ, 1 ≤ m → ∀ V ∈ cliffordHierarchy n m,
        pauliPhaseUnitary n r * V ∈ cliffordHierarchy n m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m _ =>
        cases m with
        | zero =>
          intro V hV
          exact (pauliGroup n).mul_mem (pauliPhaseUnitary_mem_pauliGroup n r) hV
        | succ m' =>
          intro V hV Q hQ
          have hcancel : (pauliPhaseUnitary n r * V) * Q * (pauliPhaseUnitary n r * V)⁻¹ =
              V * Q * V⁻¹ := by
            rw [_root_.mul_inv_rev]
            calc pauliPhaseUnitary n r * V * Q * (V⁻¹ * (pauliPhaseUnitary n r)⁻¹)
                = pauliPhaseUnitary n r * (V * Q * V⁻¹) * (pauliPhaseUnitary n r)⁻¹ := by group
              _ = (V * Q * V⁻¹) * pauliPhaseUnitary n r * (pauliPhaseUnitary n r)⁻¹ := by
                  rw [pauliPhaseUnitary_mul_comm]
              _ = V * Q * V⁻¹ := by group
          rw [hcancel]
          exact hV Q hQ
    exact hph k hk _ (h a b)

/-- Left and right multiplication by Clifford gates preserves $\mathcal{CH}_k$ for all $k \ge 2$
(Zeng–Chen–Chuang 2008; used throughout `arXiv:2507.14370` and Lemma `LRcliff`). -/
theorem mul_clifford_mem_cliffordHierarchy_iff {n k : ℕ} (hk : 2 ≤ k)
    {C_L C_R : QubitUnitary n} (hL : C_L ∈ cliffordGroup n) (hR : C_R ∈ cliffordGroup n)
    (U : QubitUnitary n) :
    C_L * U * C_R ∈ cliffordHierarchy n k ↔ U ∈ cliffordHierarchy n k := by
  have fwd : ∀ (d : ℕ) (A B : QubitUnitary n),
      A ∈ cliffordGroup n → B ∈ cliffordGroup n → ∀ (V : QubitUnitary n),
      V ∈ cliffordHierarchy n (d + 2) → A * V * B ∈ cliffordHierarchy n (d + 2) := by
    intro d
    induction d with
    | zero =>
      intro A B hA hB V hV
      exact (cliffordGroup n).mul_mem ((cliffordGroup n).mul_mem hA hV) hB
    | succ d ih =>
      intro A B hA hB V hV P hP
      have hconj : (A * V * B) * P * (A * V * B)⁻¹ =
          A * (V * (B * P * B⁻¹) * V⁻¹) * A⁻¹ := by group
      rw [hconj]
      have hBP : B * P * B⁻¹ ∈ pauliGroup n := hB P hP
      have hVBP : V * (B * P * B⁻¹) * V⁻¹ ∈ cliffordHierarchy n (d + 2) := hV _ hBP
      exact ih A A⁻¹ hA ((cliffordGroup n).inv_mem hA) _ hVBP
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  constructor
  · intro h
    have h' := fwd d C_L⁻¹ C_R⁻¹ ((cliffordGroup n).inv_mem hL)
      ((cliffordGroup n).inv_mem hR) (C_L * U * C_R) h
    have heq : C_L⁻¹ * (C_L * U * C_R) * C_R⁻¹ = U := by group
    rwa [heq] at h'
  · exact fwd d C_L C_R hL hR U

/-- **Lemma `LRcliff`** (main.tex:701–703): A unitary gate $U$ is in $\mathcal{CH}$ if and only
if $C_L U C_R$ is in $\mathcal{CH}$ for all Clifford gates $C_L, C_R$. -/
theorem mul_clifford_inCliffordHierarchy_iff {n : ℕ}
    {C_L C_R : QubitUnitary n} (hL : C_L ∈ cliffordGroup n) (hR : C_R ∈ cliffordGroup n)
    (U : QubitUnitary n) :
    inCliffordHierarchy n (C_L * U * C_R) ↔ inCliffordHierarchy n U := by
  constructor
  · rintro ⟨k, _, hU⟩
    refine ⟨max k 2, by omega, ?_⟩
    exact (mul_clifford_mem_cliffordHierarchy_iff (le_max_right k 2) hL hR U).mp
      (cliffordHierarchy_mono (le_max_left k 2) hU)
  · rintro ⟨k, _, hU⟩
    refine ⟨max k 2, by omega, ?_⟩
    exact (mul_clifford_mem_cliffordHierarchy_iff (le_max_right k 2) hL hR U).mpr
      (cliffordHierarchy_mono (le_max_left k 2) hU)

/-- Multiplication by any global phase $c \cdot I$ ($|c|=1$) preserves $\mathcal{CH}_k$
for all $k \ge 2$. -/
theorem phaseUnitary_mul_mem_cliffordHierarchy_iff {n k : ℕ} (hk : 2 ≤ k)
    (c : ℂ) (hc : star c * c = 1) (U : QubitUnitary n) :
    phaseUnitary n c hc * U ∈ cliffordHierarchy n k ↔ U ∈ cliffordHierarchy n k := by
  simpa using mul_clifford_mem_cliffordHierarchy_iff hk
    (phaseUnitary_mem_cliffordGroup n c hc) (cliffordGroup n).one_mem U

/-- Multiplication by a Pauli gate on the left preserves $\mathcal{CH}_k$ for all $k \ge 1$. -/
theorem pauli_mul_mem_cliffordHierarchy_iff {n k : ℕ} (hk : 1 ≤ k)
    {P : QubitUnitary n} (hP : P ∈ pauliGroup n) (U : QubitUnitary n) :
    P * U ∈ cliffordHierarchy n k ↔ U ∈ cliffordHierarchy n k := by
  by_cases h2 : 2 ≤ k
  · simpa using mul_clifford_mem_cliffordHierarchy_iff h2
      (pauliGroup_le_cliffordGroup n hP) (cliffordGroup n).one_mem U
  · have hk1 : k = 1 := by omega
    subst hk1
    exact (pauliGroup n).mul_mem_cancel_left hP

/-- Multiplication by a Pauli gate on the right preserves $\mathcal{CH}_k$ for all $k \ge 1$. -/
theorem mul_pauli_mem_cliffordHierarchy_iff {n k : ℕ} (hk : 1 ≤ k)
    {P : QubitUnitary n} (hP : P ∈ pauliGroup n) (U : QubitUnitary n) :
    U * P ∈ cliffordHierarchy n k ↔ U ∈ cliffordHierarchy n k := by
  by_cases h2 : 2 ≤ k
  · simpa using mul_clifford_mem_cliffordHierarchy_iff h2
      (cliffordGroup n).one_mem (pauliGroup_le_cliffordGroup n hP) U
  · have hk1 : k = 1 := by omega
    subst hk1
    exact (pauliGroup n).mul_mem_cancel_right hP

/-- A unitary $U$ lies in $\mathcal{CH}$ iff $U P U^{-1} \in \mathcal{CH}$ for all
$P \in \mathcal{P}_n$. -/
theorem inCliffordHierarchy_iff_forall_conj {n : ℕ} (U : QubitUnitary n) :
    inCliffordHierarchy n U ↔ ∀ P ∈ pauliGroup n, inCliffordHierarchy n (U * P * U⁻¹) := by
  constructor
  · rintro ⟨k, hk, hU⟩ P hP
    by_cases h2 : 2 ≤ k
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
      exact ⟨m + 1, by omega, hU P hP⟩
    · have hk1 : k = 1 := by omega
      subst hk1
      exact ⟨1, le_rfl, cliffordHierarchy_one_subset_two n hU P hP⟩
  · intro h
    have hfin : ∀ ab : (Fin n → Bool) × (Fin n → Bool),
        ∃ k : ℕ, 1 ≤ k ∧ U * pauliStringUnitary ab.1 ab.2 * U⁻¹ ∈ cliffordHierarchy n k :=
      fun ab => h _ (pauliStringUnitary_mem_pauliGroup ab.1 ab.2)
    choose k hk hmem using hfin
    let M : ℕ := max 1 (Finset.univ.sup k)
    refine ⟨M + 1, by omega, ?_⟩
    rw [mem_cliffordHierarchy_succ_iff_pauliString (by omega : 1 ≤ M)]
    intro a b
    have hle : k (a, b) ≤ M :=
      (Finset.le_sup (f := k) (Finset.mem_univ (a, b))).trans (le_max_right _ _)
    exact cliffordHierarchy_mono hle (hmem (a, b))

/-- Equivalence with the $U(1)$-phased Pauli group at level 2: conjugating every Pauli string
to a $U(1)$-phased Pauli string forces the phase to lie in $\{\pm 1, \pm i\}$, so the gate
lies in `cliffordGroup n`. -/
theorem mem_cliffordGroup_iff_phased_pauli {n : ℕ} (U : QubitUnitary n) :
    U ∈ cliffordGroup n ↔
      ∀ a b : Fin n → Bool, ∃ (c : ℂ) (hc : star c * c = 1) (a' b' : Fin n → Bool),
        U * pauliStringUnitary a b * U⁻¹ = phaseUnitary n c hc * pauliStringUnitary a' b' := by
  rw [mem_cliffordGroup_iff, mem_cliffordHierarchy_succ_iff_pauliString le_rfl]
  constructor
  · intro h a b
    rcases h a b with ⟨r, a', b', hr⟩
    exact ⟨Complex.I ^ r.val, by
      rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]; simp, a', b', hr⟩
  · intro h a b
    rcases h a b with ⟨c, hc, a', b', hU⟩
    have hsq1 : (U * pauliStringUnitary a b * U⁻¹) * (U * pauliStringUnitary a b * U⁻¹) =
        pauliPhaseUnitary n (if a ⬝ᵥ b then 2 else 0) := by
      have h1 : (U * pauliStringUnitary a b * U⁻¹) * (U * pauliStringUnitary a b * U⁻¹) =
          U * (pauliStringUnitary a b * pauliStringUnitary a b) * U⁻¹ := by group
      rw [h1, pauliStringUnitary_sq, ← pauliPhaseUnitary_mul_comm, mul_assoc, mul_inv_cancel,
        mul_one]
    have hsq2 : (phaseUnitary n c hc * pauliStringUnitary a' b') *
        (phaseUnitary n c hc * pauliStringUnitary a' b') =
        phaseUnitary n (c ^ 2 * (signVal (a' ⬝ᵥ b') : ℂ)) (by
          rw [star_mul', star_pow]
          have h1 : star c ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, hc, one_pow]
          have h2 : star (signVal (a' ⬝ᵥ b') : ℂ) * (signVal (a' ⬝ᵥ b') : ℂ) = 1 := by
            cases (a' ⬝ᵥ b') <;> simp [signVal]
          calc star c ^ 2 * star (signVal (a' ⬝ᵥ b') : ℂ) * (c ^ 2 * (signVal (a' ⬝ᵥ b') : ℂ))
              = (star c ^ 2 * c ^ 2) *
                  (star (signVal (a' ⬝ᵥ b') : ℂ) * (signVal (a' ⬝ᵥ b') : ℂ)) := by ring
            _ = 1 := by rw [h1, h2, mul_one]) := by
      calc (phaseUnitary n c hc * pauliStringUnitary a' b') *
            (phaseUnitary n c hc * pauliStringUnitary a' b')
          = (phaseUnitary n c hc * phaseUnitary n c hc) *
              (pauliStringUnitary a' b' * pauliStringUnitary a' b') := by
            rw [mul_assoc, ← mul_assoc (pauliStringUnitary a' b'), ← phaseUnitary_mul_comm,
              mul_assoc, mul_assoc]
        _ = phaseUnitary n (c * c) _ * phaseUnitary n (signVal (a' ⬝ᵥ b') : ℂ) _ := by
            rw [phaseUnitary_mul, pauliStringUnitary_sq, phaseUnitary_signVal]
        _ = _ := by
            rw [phaseUnitary_mul]
            apply Subtype.ext; simp [phaseUnitary_val, sq]
    rw [hU] at hsq1
    rw [hsq2, phaseUnitary_signVal] at hsq1
    have h00 := congr_arg (fun M : QubitUnitary n => M.1 0 0) hsq1
    simp only [phaseUnitary_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    have hcsq : c ^ 2 = (signVal ((a ⬝ᵥ b) ^^ (a' ⬝ᵥ b')) : ℂ) := by
      have hmul := congr_arg (· * (signVal (a' ⬝ᵥ b') : ℂ)) h00
      simp only [mul_assoc, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one,
        mul_one] at hmul
      rw [hmul, signVal_xor, Complex.ofReal_mul]
    rcases phase_eq_pauliPhase_of_sq_eq_sign hcsq with ⟨r, rfl⟩
    refine ⟨r, a', b', ?_⟩
    rw [hU]; rfl

/-! ### Complex conjugation invariance and Lemma L317 -/

/-- Entrywise complex conjugation as a group automorphism of `QubitUnitary n`. -/
noncomputable def conjUnitary (n : ℕ) : QubitUnitary n →* QubitUnitary n where
  toFun U := ⟨(starRingEnd ℂ).mapMatrix U.1, by
    rw [Matrix.mem_unitaryGroup_iff']
    change ((starRingEnd ℂ).mapMatrix U.1)ᴴ * (starRingEnd ℂ).mapMatrix U.1 = 1
    have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hmap := congr_arg ((starRingEnd ℂ).mapMatrix) hU
    rw [map_mul, map_one] at hmap
    convert hmap using 2
    ext y x
    simp [Matrix.conjTranspose_apply]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' U V := Subtype.ext (map_mul _ U.1 V.1)

theorem conjUnitary_involutive (n : ℕ) (U : QubitUnitary n) :
    conjUnitary n (conjUnitary n U) = U := by
  apply Subtype.ext; ext y x
  simp [conjUnitary]

theorem conjUnitary_permUnitaryHom {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    conjUnitary n (permUnitaryHom n σ) = permUnitaryHom n σ := by
  apply Subtype.ext; ext y x
  simp only [conjUnitary, MonoidHom.coe_mk, OneHom.coe_mk, RingHom.mapMatrix_apply,
    Matrix.map_apply, permUnitaryHom_apply]
  split_ifs <;> simp

theorem conjUnitary_diag {n : ℕ} {D : QubitUnitary n} (hD : IsDiagonal D) :
    conjUnitary n D = D⁻¹ := by
  apply Subtype.ext; ext y x
  rw [unitary_inv_val, hD.val_eq_diagonal, conjTranspose_diagonal_eq]
  simp only [conjUnitary, MonoidHom.coe_mk, OneHom.coe_mk, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; simp [diagEntry]
  · simp [hD y x h]

theorem conjUnitary_pauliPhaseUnitary (n : ℕ) (r : ZMod 4) :
    conjUnitary n (pauliPhaseUnitary n r) = pauliPhaseUnitary n (-r) := by
  rw [← pauliPhaseUnitary_inv]
  exact conjUnitary_diag (phaseUnitary_isDiagonal _ _)

theorem conjUnitary_pauliStringUnitary {n : ℕ} (a b : Fin n → Bool) :
    conjUnitary n (pauliStringUnitary a b) = pauliStringUnitary a b := by
  rw [pauliStringUnitary, map_mul, pauliXUnitary_eq_permUnitaryHom, conjUnitary_permUnitaryHom,
    ← pauliXUnitary_eq_permUnitaryHom, conjUnitary_diag (pauliZUnitary_isDiagonal b),
    pauliZUnitary_inv]

theorem conjUnitary_mem_pauliGroup {n : ℕ} {P : QubitUnitary n} (hP : P ∈ pauliGroup n) :
    conjUnitary n P ∈ pauliGroup n := by
  rcases hP with ⟨r, a, b, rfl⟩
  rw [map_mul, conjUnitary_pauliPhaseUnitary, conjUnitary_pauliStringUnitary]
  exact ⟨-r, a, b, rfl⟩

/-- Entrywise complex conjugation preserves every level $\mathcal{CH}_k$ of the Clifford
hierarchy (cited at main.tex:321). -/
theorem conjUnitary_mem_cliffordHierarchy_iff {n k : ℕ} (U : QubitUnitary n) :
    conjUnitary n U ∈ cliffordHierarchy n k ↔ U ∈ cliffordHierarchy n k := by
  have fwd : ∀ m (V : QubitUnitary n),
      V ∈ cliffordHierarchy n m → conjUnitary n V ∈ cliffordHierarchy n m := by
    intro m
    induction m with
    | zero =>
      rintro _ ⟨r, rfl⟩
      rw [conjUnitary_pauliPhaseUnitary]
      exact ⟨-r, rfl⟩
    | succ m ih =>
      cases m with
      | zero => exact fun V hV => conjUnitary_mem_pauliGroup hV
      | succ m' =>
        intro V hV P hP
        have hP' : conjUnitary n P ∈ pauliGroup n := conjUnitary_mem_pauliGroup hP
        have h1 : conjUnitary n V * P * (conjUnitary n V)⁻¹ =
            conjUnitary n (V * conjUnitary n P * V⁻¹) := by
          rw [map_mul, map_mul, map_inv, conjUnitary_involutive]
        rw [h1]
        exact ih _ (hV _ hP')
  constructor
  · intro h
    have h' := fwd k _ h
    rwa [conjUnitary_involutive] at h'
  · exact fwd k U

/-- **Lemma (main.tex:317–319)**: For a permutation $\pi$ and diagonal gate $d$,
$\pi d \in \mathcal{CH}_k \iff \pi d^{-1} \in \mathcal{CH}_k$. -/
theorem perm_mul_diag_mem_cliffordHierarchy_iff_inv {n k : ℕ}
    (σ : Equiv.Perm (Fin n → Bool)) {D : QubitUnitary n} (hD : IsDiagonal D) :
    permUnitaryHom n σ * D ∈ cliffordHierarchy n k ↔
      permUnitaryHom n σ * D⁻¹ ∈ cliffordHierarchy n k := by
  rw [← conjUnitary_mem_cliffordHierarchy_iff (permUnitaryHom n σ * D), map_mul,
    conjUnitary_permUnitaryHom, conjUnitary_diag hD]

/-! ### Controlled Gates and Diagonal Hierarchy Subgroups -/

/-- The controlled unitary $C(U) = |0\rangle\langle 0| \otimes I + |1\rangle\langle 1| \otimes U$
with control on wire `0` and action `U` on the remaining $n$ wires (`Fin.tail`). -/
noncomputable def controlledUnitary {n : ℕ} (U : QubitUnitary n) : QubitUnitary (n + 1) :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then
        if x 0 then U.1 (Fin.tail y) (Fin.tail x)
        else if Fin.tail y = Fin.tail x then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    let M : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ :=
      Matrix.of fun y x =>
        if y 0 = x 0 then
          if x 0 then U.1 (Fin.tail y) (Fin.tail x)
          else if Fin.tail y = Fin.tail x then 1 else 0
        else 0
    change Mᴴ * M = 1
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h0 : y 0 = x 0
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Fin (n + 1) → Bool => z 0 = x 0)]
      have hzero : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) → Bool => ¬ z 0 = x 0),
          Mᴴ y z * M z x = 0 := by
        apply Finset.sum_eq_zero; intro z hz
        have hne : z 0 ≠ x 0 := (Finset.mem_filter.mp hz).2
        simp [M, hne]
      rw [hzero, add_zero]
      have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) → Bool => z 0 = x 0),
          Mᴴ y z * M z x =
          ∑ v : Fin n → Bool,
            (if x 0 then U.1ᴴ (Fin.tail y) v * U.1 v (Fin.tail x)
             else (if v = Fin.tail y then (1 : ℂ) else 0) *
                  (if v = Fin.tail x then 1 else 0)) := by
        refine Finset.sum_bij (fun z _ => Fin.tail z) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro z₁ hz₁ z₂ hz₂ htail
          have h1 := (Finset.mem_filter.mp hz₁).2
          have h2 := (Finset.mem_filter.mp hz₂).2
          rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, h1, h2, htail]
        · intro v _
          exact ⟨Fin.cons (x 0) v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Fin.tail_cons _ _⟩
        · intro z hz
          have hzx : z 0 = x 0 := (Finset.mem_filter.mp hz).2
          have hzy : z 0 = y 0 := hzx.trans h0.symm
          simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, hzy, ↓reduceIte]
          cases hx0 : x 0 <;> simp [hx0, h0]
      rw [hbij]
      have hyx_iff : y = x ↔ Fin.tail y = Fin.tail x := by
        constructor
        · intro h; rw [h]
        · intro ht; rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail x, h0, ht]
      rw [if_congr hyx_iff rfl rfl]
      cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single (Fin.tail y)]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [↓reduceIte]
        have hU : (U.1ᴴ * U.1) (Fin.tail y) (Fin.tail x) =
            (1 : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x) := by
          change (star U.1 * U.1) (Fin.tail y) (Fin.tail x) = _
          rw [Matrix.mem_unitaryGroup_iff'.mp U.2]
        rw [Matrix.mul_apply, Matrix.one_apply] at hU
        exact hU
    · have hyx : y ≠ x := fun h => h0 (congr_fun h 0)
      simp only [hyx, ↓reduceIte]
      apply Finset.sum_eq_zero; intro z _
      by_cases hzx : z 0 = x 0
      · have hzy : z 0 ≠ y 0 := fun h => h0 (h.symm.trans hzx)
        simp [M, hzy]
      · simp [M, hzx]⟩

theorem controlledUnitary_apply {n : ℕ} (U : QubitUnitary n) (y x : Fin (n + 1) → Bool) :
    (controlledUnitary U).1 y x =
      if y 0 = x 0 then
        if x 0 then U.1 (Fin.tail y) (Fin.tail x)
        else if Fin.tail y = Fin.tail x then 1 else 0
      else 0 := by
  rfl

/-- Controlled permutation on $n+1$ qubits (control on wire `0`, active when `x 0 = true`). -/
def controlledPerm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : Equiv.Perm (Fin (n + 1) → Bool) where
  toFun x := Fin.cons (x 0) (if x 0 then σ (Fin.tail x) else Fin.tail x)
  invFun x := Fin.cons (x 0) (if x 0 then σ⁻¹ (Fin.tail x) else Fin.tail x)
  left_inv x := by
    ext i; refine Fin.cases ?_ ?_ i
    · simp
    · intro j; cases hx0 : x 0 <;> simp [hx0, Fin.tail]
  right_inv x := by
    ext i; refine Fin.cases ?_ ?_ i
    · simp
    · intro j; cases hx0 : x 0 <;> simp [hx0, Fin.tail]

theorem controlledPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (x : Fin (n + 1) → Bool) :
    controlledPerm σ x = Fin.cons (x 0) (if x 0 then σ (Fin.tail x) else Fin.tail x) := by
  rfl

theorem controlledPerm_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (x : Fin (n + 1) → Bool) : (controlledPerm σ x) 0 = x 0 := by
  rw [controlledPerm_apply]; simp

theorem controlledPerm_apply_succ {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    (x : Fin (n + 1) → Bool) (j : Fin n) :
    (controlledPerm σ x) j.succ = if x 0 then σ (Fin.tail x) j else x j.succ := by
  rw [controlledPerm_apply]; cases x 0 <;> simp [Fin.tail]

theorem controlledPerm_one (n : ℕ) :
    controlledPerm (1 : Equiv.Perm (Fin n → Bool)) = 1 := by
  ext x i
  refine Fin.cases ?_ ?_ i
  · exact controlledPerm_apply_zero 1 x
  · intro j; rw [controlledPerm_apply_succ]; cases x 0 <;> simp [Fin.tail]

theorem controlledUnitary_permUnitaryHom {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    controlledUnitary (permUnitaryHom n σ) = permUnitaryHom (n + 1) (controlledPerm σ) := by
  apply Subtype.ext; ext y x
  rw [controlledUnitary_apply, permUnitaryHom_apply (controlledPerm σ)]
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte]
    have hiff : y = controlledPerm σ x ↔
        Fin.tail y = (if x 0 then σ (Fin.tail x) else Fin.tail x) := by
      constructor
      · intro h; rw [h]; simp [controlledPerm]
      · intro ht
        rw [← Fin.cons_self_tail y, h0, ht]; rfl
    rw [if_congr hiff rfl rfl]
    cases hx0 : x 0 <;> simp [permUnitaryHom_apply]
  · have hne : y ≠ controlledPerm σ x := fun h => h0 (by rw [h]; rfl)
    simp [h0, hne]

/-- The diagonal root-of-unity group $Diag_k^n$ (main.tex:220, 869): diagonal $n$-qubit
unitaries with upper-left entry `1` and all diagonal entries $2^k$-th roots of unity. -/
def diagRootGroup (n k : ℕ) : Subgroup (QubitUnitary n) where
  carrier := { D | IsDiagonal D ∧ diagEntry D 0 = 1 ∧ ∀ x, (diagEntry D x) ^ (2 ^ k) = 1 }
  one_mem' := ⟨isDiagonal_one n, by simp [diagEntry], fun x => by simp [diagEntry]⟩
  mul_mem' := by
    rintro D₁ D₂ ⟨hD₁, h0₁, hr₁⟩ ⟨hD₂, h0₂, hr₂⟩
    refine ⟨hD₁.mul hD₂, ?_, ?_⟩
    · rw [hD₁.diagEntry_mul hD₂, h0₁, h0₂, mul_one]
    · intro x; rw [hD₁.diagEntry_mul hD₂, mul_pow, hr₁ x, hr₂ x, mul_one]
  inv_mem' := by
    rintro D ⟨hD, h0, hr⟩
    refine ⟨hD.inv, ?_, ?_⟩
    · rw [hD.diagEntry_inv, h0, inv_one]
    · intro x; rw [hD.diagEntry_inv, inv_pow, hr x, inv_one]

/-- The gauge-fixed diagonal Clifford hierarchy set $\mathcal{D}_k^n$ (main.tex:222, 826, 869):
diagonal unitaries in $\mathcal{CH}_k$ with upper-left entry `1`. -/
def diagHierarchySet (n k : ℕ) : Set (QubitUnitary n) :=
  { D | IsDiagonal D ∧ diagEntry D 0 = 1 ∧ D ∈ cliffordHierarchy n k }

/-- Diagonal entry of the identity gate is `1`. -/
@[simp] theorem diagEntry_one {n : ℕ} (x : Fin n → Bool) :
    diagEntry (1 : QubitUnitary n) x = 1 := by
  simp [diagEntry]

/-- Membership characterization for `diagRootGroup n k`. -/
theorem mem_diagRootGroup_iff_entries {n k : ℕ} (D : QubitUnitary n) :
    D ∈ diagRootGroup n k ↔
      IsDiagonal D ∧ diagEntry D 0 = 1 ∧ ∀ x, (diagEntry D x) ^ (2 ^ k) = 1 :=
  Iff.rfl

/-- Membership characterization for `diagHierarchySet n k`. -/
theorem mem_diagHierarchySet_iff {n k : ℕ} (D : QubitUnitary n) :
    D ∈ diagHierarchySet n k ↔
      IsDiagonal D ∧ diagEntry D 0 = 1 ∧ D ∈ cliffordHierarchy n k :=
  Iff.rfl

/-- Characterization of `inCliffordHierarchy n U`. -/
theorem inCliffordHierarchy_iff {n : ℕ} (U : QubitUnitary n) :
    inCliffordHierarchy n U ↔ ∃ k : ℕ, 1 ≤ k ∧ U ∈ cliffordHierarchy n k :=
  Iff.rfl

/-- The identity gate lies in the Clifford hierarchy $\mathcal{CH}$. -/
theorem one_inCliffordHierarchy (n : ℕ) : inCliffordHierarchy n 1 :=
  ⟨1, le_rfl, one_mem_cliffordHierarchy n 1⟩

end Papers.arxiv_2507_14370
