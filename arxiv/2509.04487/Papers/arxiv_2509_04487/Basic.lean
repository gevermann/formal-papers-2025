module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Kolderup, "A symmetry approach to
   number tricks", arXiv:2509.04487 (v4), https://arxiv.org/abs/2509.04487v4, DOI:
   https://doi.org/10.4171/EM/573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.CarryNormalization
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Linarith

/-!
# Symmetry Approach to Number Tricks: Core Formalism and Main Theorem

This module formalizes the core algebraic and arithmetic framework of Håkon Kolderup's
*"A symmetry approach to number tricks"* (`arXiv:2509.04487v4`), establishing the normalization
commutativity lemma and the main partition, constancy, and number-trick theorem in Lean with
standard axioms:

- **Digit vectors and $n$-digit numbers**: `digitVectors`, `digitVectorsFinset`, `digitNumbers`,
  positional evaluation `digitEval`, and bijections `digitVectorsEquivDigitNumbers` and
  `digitVectorsEquivIco`.
- **Symmetric group algebra action and carry normalization**: `permActHom` and `permAct` for the
  action of $\mathbb{Z}[\mathfrak{S}_n]$ on $\mathbb{Z}^n$, right-to-left decimal normalization
  `normalize`, outgoing carry sequence `carrySeq`, carry difference vector `carryVec`, and
  number-trick evaluation `trickEval`, together with `IsFormalNumberTrick`,
  `IsFormalNumberTrickOnDigits`, `IsSpectatorFriendly`, and `IsSpectatorFriendlyOnDigits`.
- **Normalization commutativity (`lem:normalization`) and spectator-friendly carries**:
  `normalization_diagram_comm`, `digitEval_normalize_sub`, `digitEval_normalize_eq_emod`,
  `digitEval_normalize_unique`, `normalize_eq_inv_digitEval_mod`,
  `digitEval_mem_digitNumbers_iff_carrySeq_zero`, and `isSpectatorFriendly_iff_carrySeq_zero`.
- **Main theorem (`thm:main`)**: finite partition into carry cells (`carryCell`,
  `carryCellFinset`, `carryCells`, `main_partition`), linear-inequality characterization of carry
  cells (`carrySeq_eq_of_linear_ineq`, `mem_carryCell_iff_linear_ineq`), constancy of the carry
  vector on each cell (`main_constancy_on_cell`), cancellation of zero-divisor actions
  (`main_permAct_normalize_eq`, `main_number_trick`), and constancy of `trickEval` on each carry
  cell (`main_trickEval_eq_on_cell`, `main_isFormalNumberTrick`,
  `main_isFormalNumberTrickOnDigits`).

## Main declarations

- `Papers.arxiv_2509_04487.digitVectors`, `Papers.arxiv_2509_04487.digitVectors_def`,
  `Papers.arxiv_2509_04487.mem_digitVectors_iff`
- `Papers.arxiv_2509_04487.digitVectorsFinset`,
  `Papers.arxiv_2509_04487.digitVectorsFinset_def`,
  `Papers.arxiv_2509_04487.mem_digitVectorsFinset_iff`,
  `Papers.arxiv_2509_04487.coe_digitVectorsFinset`,
  `Papers.arxiv_2509_04487.card_digitVectorsFinset`
- `Papers.arxiv_2509_04487.digitNumbers`, `Papers.arxiv_2509_04487.digitNumbers_def`,
  `Papers.arxiv_2509_04487.mem_digitNumbers_iff`
- `Papers.arxiv_2509_04487.digitVectorsEquivDigitNumbers`,
  `Papers.arxiv_2509_04487.digitVectorsEquivDigitNumbers_apply`,
  `Papers.arxiv_2509_04487.digitEval_digitVectorsEquivDigitNumbers_symm`,
  `Papers.arxiv_2509_04487.mem_digitNumbers_iff_exists_digitVectors`,
  `Papers.arxiv_2509_04487.digitVectorsEquivIco`,
  `Papers.arxiv_2509_04487.digitVectorsEquivIco_apply`,
  `Papers.arxiv_2509_04487.digitEval_digitVectorsEquivIco_symm`
- `Papers.arxiv_2509_04487.digitEval`, `Papers.arxiv_2509_04487.digitEval_def`,
  `Papers.arxiv_2509_04487.digitEval_apply`,
  `Papers.arxiv_2509_04487.digitEval_nonneg_of_mem_digitVectors`,
  `Papers.arxiv_2509_04487.digitEval_lt_of_mem_digitVectors`,
  `Papers.arxiv_2509_04487.digitEval_injOn_digitVectors`
- `Papers.arxiv_2509_04487.permActHom`,
  `Papers.arxiv_2509_04487.permAct`, `Papers.arxiv_2509_04487.permAct_def`,
  `Papers.arxiv_2509_04487.permAct_apply`, `Papers.arxiv_2509_04487.permAct_single`,
  `Papers.arxiv_2509_04487.permAct_one`, `Papers.arxiv_2509_04487.permAct_zero`,
  `Papers.arxiv_2509_04487.permAct_mul`, `Papers.arxiv_2509_04487.permAct_add`,
  `Papers.arxiv_2509_04487.permAct_sub`, `Papers.arxiv_2509_04487.permAct_smul`
- `Papers.arxiv_2509_04487.normalize`, `Papers.arxiv_2509_04487.normalize_def`,
  `Papers.arxiv_2509_04487.normalize_apply`,
  `Papers.arxiv_2509_04487.normalize_apply_eq_sub`,
  `Papers.arxiv_2509_04487.normalize_mem_digitVectors`,
  `Papers.arxiv_2509_04487.normalize_eq_self_of_mem_digitVectors`,
  `Papers.arxiv_2509_04487.normalize_not_additive`
- `Papers.arxiv_2509_04487.carrySeq`, `Papers.arxiv_2509_04487.carrySeq_def`,
  `Papers.arxiv_2509_04487.carrySeq_apply`,
  `Papers.arxiv_2509_04487.carrySeq_eq_fdiv`
- `Papers.arxiv_2509_04487.carryVec`, `Papers.arxiv_2509_04487.carryVec_def`,
  `Papers.arxiv_2509_04487.carryVec_apply`,
  `Papers.arxiv_2509_04487.normalize_eq_add_carryVec`,
  `Papers.arxiv_2509_04487.carryVec_apply_eq`
- `Papers.arxiv_2509_04487.trickEval`, `Papers.arxiv_2509_04487.trickEval_def`,
  `Papers.arxiv_2509_04487.trickEval_zero_left`,
  `Papers.arxiv_2509_04487.trickEval_zero_right`,
  `Papers.arxiv_2509_04487.IsFormalNumberTrick`,
  `Papers.arxiv_2509_04487.isFormalNumberTrick_def`,
  `Papers.arxiv_2509_04487.isFormalNumberTrick_iff`,
  `Papers.arxiv_2509_04487.IsFormalNumberTrickOnDigits`,
  `Papers.arxiv_2509_04487.isFormalNumberTrickOnDigits_iff`,
  `Papers.arxiv_2509_04487.isFormalNumberTrickOnDigits_iff_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.IsSpectatorFriendly`,
  `Papers.arxiv_2509_04487.isSpectatorFriendly_iff`,
  `Papers.arxiv_2509_04487.IsSpectatorFriendlyOnDigits`,
  `Papers.arxiv_2509_04487.isSpectatorFriendlyOnDigits_iff_isSpectatorFriendly`
- `Papers.arxiv_2509_04487.normalization_diagram_comm`,
  `Papers.arxiv_2509_04487.digitEval_normalize_sub`,
  `Papers.arxiv_2509_04487.digitEval_normalize_eq_emod`,
  `Papers.arxiv_2509_04487.digitEval_normalize_unique`,
  `Papers.arxiv_2509_04487.normalize_eq_inv_digitEval_mod`,
  `Papers.arxiv_2509_04487.digitEval_mem_digitNumbers_iff_carrySeq_zero`,
  `Papers.arxiv_2509_04487.isSpectatorFriendly_iff_carrySeq_zero`
- `Papers.arxiv_2509_04487.carryCell`, `Papers.arxiv_2509_04487.carryCell_def`,
  `Papers.arxiv_2509_04487.mem_carryCell_iff`,
  `Papers.arxiv_2509_04487.carryCellFinset`, `Papers.arxiv_2509_04487.coe_carryCellFinset`,
  `Papers.arxiv_2509_04487.carryCells`, `Papers.arxiv_2509_04487.mem_carryCells_iff`,
  `Papers.arxiv_2509_04487.main_partition`,
  `Papers.arxiv_2509_04487.carrySeq_eq_of_linear_ineq`,
  `Papers.arxiv_2509_04487.mem_carryCell_iff_linear_ineq`,
  `Papers.arxiv_2509_04487.mem_carryCell_iff_unique_linear_ineq`,
  `Papers.arxiv_2509_04487.main_constancy_on_cell`,
  `Papers.arxiv_2509_04487.main_permAct_normalize_eq`,
  `Papers.arxiv_2509_04487.main_number_trick`,
  `Papers.arxiv_2509_04487.main_trickEval_eq_on_cell`,
  `Papers.arxiv_2509_04487.main_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.main_isFormalNumberTrickOnDigits`,
  `Papers.arxiv_2509_04487.thm_main`,
  `Papers.arxiv_2509_04487.main_theorem_witness`

## Source correspondence

- `number_tricks.tex`:
  - Section 1 (`Notation`) & Section 3: `digitVectors`,
    `digitVectorsFinset`, `digitNumbers`, `digitVectorsEquivDigitNumbers`,
    `digitVectorsEquivIco`, `digitEval`, `permActHom`, `permAct`.
  - Section 2: `trickEval`,
    `IsFormalNumberTrick`, `IsFormalNumberTrickOnDigits`, `IsSpectatorFriendly`,
    `IsSpectatorFriendlyOnDigits`.
  - Section 3 (`\label{def:N}` and remarks): `normalize`, `carrySeq`, `carryVec`,
    `normalize_eq_add_carryVec`, `carryVec_apply_eq`,
    `digitEval_mem_digitNumbers_iff_carrySeq_zero`, `isSpectatorFriendly_iff_carrySeq_zero`.
  - Section 3: `normalization_diagram_comm`,
    `digitEval_normalize_sub`, `digitEval_normalize_eq_emod`, `digitEval_normalize_unique`,
    `normalize_eq_inv_digitEval_mod`.
  - Section 3: `carryCell`, `carryCellFinset`, `carryCells`,
    `main_partition`, `carrySeq_eq_of_linear_ineq`, `mem_carryCell_iff_linear_ineq`,
    `main_constancy_on_cell`, `main_permAct_normalize_eq`, `main_number_trick`,
    `main_trickEval_eq_on_cell`, `main_isFormalNumberTrick`,
    `main_isFormalNumberTrickOnDigits`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_04487

open PaperLib

/-! ### 1. Digit Vectors, Digit Numbers, and Positional Evaluation -/

/-- The set of length-`n` decimal digit vectors `{0, 1, ..., 9}^n ⊆ ℤ^n`. -/
@[expose] def digitVectors (n : ℕ) : Set (Fin n → ℤ) :=
  Int.digitCube 10 n

/-- Definitional equality for `digitVectors`. -/
theorem digitVectors_def (n : ℕ) : digitVectors n = Int.digitCube 10 n :=
  rfl

/-- Membership characterization for `digitVectors`. -/
@[simp, grind =]
theorem mem_digitVectors_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ digitVectors n ↔ ∀ i, 0 ≤ v i ∧ v i < 10 :=
  Int.mem_digitCube_iff

/-- Finite enumeration of `digitVectors n` as a `Finset (Fin n → ℤ)`. -/
@[expose] def digitVectorsFinset (n : ℕ) : Finset (Fin n → ℤ) :=
  Int.digitCubeFinset 10 n

/-- Definitional equality for `digitVectorsFinset`. -/
theorem digitVectorsFinset_def (n : ℕ) :
    digitVectorsFinset n = Int.digitCubeFinset 10 n :=
  rfl

/-- Membership characterization for `digitVectorsFinset`. -/
@[simp, grind =]
theorem mem_digitVectorsFinset_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ digitVectorsFinset n ↔ ∀ i, 0 ≤ v i ∧ v i < 10 :=
  Int.mem_digitCubeFinset_iff

/-- Coercion of `digitVectorsFinset n` to `Set (Fin n → ℤ)` equals `digitVectors n`. -/
@[simp]
theorem coe_digitVectorsFinset (n : ℕ) :
    (digitVectorsFinset n : Set (Fin n → ℤ)) = digitVectors n :=
  Int.coe_digitCubeFinset 10 n

/-- Cardinality of `digitVectorsFinset n` equals `10 ^ n`. -/
@[simp]
theorem card_digitVectorsFinset (n : ℕ) : (digitVectorsFinset n).card = 10 ^ n :=
  Int.card_digitCubeFinset 10 n

/-- The set of `n`-digit natural numbers (allowing leading zeros), `{m : ℕ | m < 10 ^ n}`. -/
@[expose] def digitNumbers (n : ℕ) : Set ℕ :=
  {m : ℕ | m < 10 ^ n}

/-- Definitional equality for `digitNumbers`. -/
theorem digitNumbers_def (n : ℕ) : digitNumbers n = {m : ℕ | m < 10 ^ n} :=
  rfl

/-- Membership characterization for `digitNumbers`. -/
@[simp, grind =]
theorem mem_digitNumbers_iff {n m : ℕ} : m ∈ digitNumbers n ↔ m < 10 ^ n :=
  Iff.rfl

/-- Big-endian decimal positional evaluation `x ↦ ∑ i : Fin n, x i * 10 ^ (n - 1 - i.val)` as a
`ℤ`-linear map `(Fin n → ℤ) →ₗ[ℤ] ℤ`. -/
@[expose] def digitEval (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] ℤ :=
  Int.positionalEval 10 n

/-- Definitional equality for `digitEval`. -/
theorem digitEval_def (n : ℕ) : digitEval n = Int.positionalEval 10 n :=
  rfl

/-- Evaluation formula for `digitEval`. -/
@[simp, grind =]
theorem digitEval_apply (n : ℕ) (x : Fin n → ℤ) :
    digitEval n x = ∑ i : Fin n, x i * 10 ^ (n - 1 - i.val) :=
  rfl

/-- Positional evaluation of any vector in `digitVectors n` is nonnegative. -/
theorem digitEval_nonneg_of_mem_digitVectors {n : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ digitVectors n) : 0 ≤ digitEval n v :=
  Int.positionalEval_nonneg_of_mem_digitCube hv

/-- Positional evaluation of any vector in `digitVectors n` is strictly less than `10 ^ n`. -/
theorem digitEval_lt_of_mem_digitVectors {n : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ digitVectors n) : digitEval n v < 10 ^ n :=
  Int.positionalEval_lt_pow_of_mem_digitCube hv

/-- Decimal positional evaluation is injective on `digitVectors n`. -/
theorem digitEval_injOn_digitVectors (n : ℕ) :
    Set.InjOn (digitEval n) (digitVectors n) :=
  Int.positionalEval_injOn_digitCube 10 n

/-- Bijection between `digitVectors n` and `{m : ℤ // 0 ≤ m ∧ m < 10 ^ n}`. -/
noncomputable def digitVectorsEquivIco (n : ℕ) :
    digitVectors n ≃ {m : ℤ // 0 ≤ m ∧ m < 10 ^ n} :=
  Int.digitCubeEquivIco 10 (by decide) n

/-- Bijection between `digitVectors n` and `digitNumbers n`. -/
noncomputable def digitVectorsEquivDigitNumbers (n : ℕ) : digitVectors n ≃ digitNumbers n :=
  (digitVectorsEquivIco n).trans
    { toFun := fun m ↦ ⟨m.1.toNat, by
        rw [mem_digitNumbers_iff]
        have hlt : ((m.1.toNat : ℕ) : ℤ) < ((10 ^ n : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg m.2.1]
          push_cast
          exact m.2.2
        exact Nat.cast_lt.mp hlt⟩
      invFun := fun m ↦ ⟨(m.1 : ℤ), Nat.cast_nonneg m.1, by
        have hlt : (m.1 : ℤ) < ((10 ^ n : ℕ) : ℤ) := Nat.cast_lt.mpr m.2
        push_cast at hlt
        exact hlt⟩
      left_inv := fun m ↦ Subtype.ext (Int.toNat_of_nonneg m.2.1)
      right_inv := fun m ↦ Subtype.ext (by simp) }

/-- Coercion to `ℤ` of `digitVectorsEquivIco n v` equals `digitEval n v.1`. -/
@[simp]
theorem digitVectorsEquivIco_apply (n : ℕ) (v : digitVectors n) :
    (digitVectorsEquivIco n v : ℤ) = digitEval n v.1 := by
  exact Int.digitCubeEquivIco_apply 10 (by decide) n v

/-- Applying `digitEval n` to `(digitVectorsEquivIco n).symm m` recovers `m.1`. -/
theorem digitEval_digitVectorsEquivIco_symm (n : ℕ)
    (m : {m : ℤ // 0 ≤ m ∧ m < 10 ^ n}) :
    digitEval n ((digitVectorsEquivIco n).symm m).1 = m.1 := by
  exact Int.positionalEval_digitCubeEquivIco_symm 10 (by decide) n m

/-- Coercion to `ℤ` of `digitVectorsEquivDigitNumbers n v` equals `digitEval n v.1`. -/
@[simp]
theorem digitVectorsEquivDigitNumbers_apply (n : ℕ) (v : digitVectors n) :
    ((digitVectorsEquivDigitNumbers n v : ℕ) : ℤ) = digitEval n v.1 := by
  change (((digitVectorsEquivIco n v : ℤ).toNat : ℕ) : ℤ) = digitEval n v.1
  rw [Int.toNat_of_nonneg (digitVectorsEquivIco n v).2.1, digitVectorsEquivIco_apply]

/-- Applying `digitEval n` to `(digitVectorsEquivDigitNumbers n).symm m` recovers `(m.1 : ℤ)`. -/
theorem digitEval_digitVectorsEquivDigitNumbers_symm (n : ℕ) (m : digitNumbers n) :
    digitEval n ((digitVectorsEquivDigitNumbers n).symm m).1 = (m.1 : ℤ) := by
  simpa only [digitVectorsEquivDigitNumbers_apply] using
    congrArg (fun x : digitNumbers n ↦ (x.1 : ℤ))
      ((digitVectorsEquivDigitNumbers n).apply_symm_apply m)

/-- A natural number `m` lies in `digitNumbers n` if and only if `(m : ℤ)` is the positional
evaluation of some vector in `digitVectors n`. -/
theorem mem_digitNumbers_iff_exists_digitVectors {n m : ℕ} :
    m ∈ digitNumbers n ↔ ∃ v ∈ digitVectors n, digitEval n v = (m : ℤ) := by
  constructor
  · intro hm
    exact ⟨((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩).1,
      ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩).2,
      digitEval_digitVectorsEquivDigitNumbers_symm n ⟨m, hm⟩⟩
  · rintro ⟨v, hv, hev⟩
    rw [mem_digitNumbers_iff]
    have hlt : (m : ℤ) < ((10 ^ n : ℕ) : ℤ) := by
      push_cast
      rw [← hev]
      exact digitEval_lt_of_mem_digitVectors hv
    exact Nat.cast_lt.mp hlt

/-! ### 2. Symmetric Group Algebra Action, Normalization, and Number Tricks -/

/-- Canonical `ℤ`-algebra homomorphism
`MonoidAlgebra ℤ (Equiv.Perm (Fin n)) →ₐ[ℤ] Module.End ℤ (Fin n → ℤ)` lifting the left
coordinate-permutation action `(σ, v) ↦ fun i ↦ v (σ.symm i)`. -/
@[expose] noncomputable def permActHom (n : ℕ) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin n)) →ₐ[ℤ] Module.End ℤ (Fin n → ℤ) :=
  MonoidAlgebra.lift ℤ (Module.End ℤ (Fin n → ℤ)) (Equiv.Perm (Fin n))
    { toFun := fun σ ↦ (LinearEquiv.funCongrLeft ℤ ℤ σ.symm).toLinearMap
      map_one' := by ext v i; rfl
      map_mul' := fun _ _ ↦ by ext v i; rfl }

/-- Left action of the symmetric group ring `MonoidAlgebra ℤ (Equiv.Perm (Fin n))` on
`Fin n → ℤ`, extending `(σ • v) i = v (σ⁻¹ i)` `ℤ`-linearly. -/
@[expose] noncomputable def permAct (n : ℕ) (h : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) : Fin n → ℤ :=
  permActHom n h v

/-- Definitional equality for `permAct`. -/
theorem permAct_def (n : ℕ) (h : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    permAct n h v = permActHom n h v :=
  rfl

/-- Action of a singleton `MonoidAlgebra.single σ r` under `permAct`. -/
@[simp]
theorem permAct_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (r : ℤ) (v : Fin n → ℤ) :
    permAct n (MonoidAlgebra.single σ r) v = fun i ↦ r * v (σ.symm i) := by
  ext i
  rw [permAct_def, permActHom, MonoidAlgebra.lift_single]
  simp [LinearEquiv.funCongrLeft_apply]

/-- Action of `1` under `permAct` is the identity. -/
@[simp]
theorem permAct_one (n : ℕ) (v : Fin n → ℤ) : permAct n 1 v = v := by
  simp [permAct_def]

/-- Action of `0` under `permAct` is `0`. -/
@[simp]
theorem permAct_zero (n : ℕ) (v : Fin n → ℤ) : permAct n 0 v = 0 := by
  simp [permAct_def]

/-- Compatibility of `permAct` with multiplication in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`. -/
theorem permAct_mul (n : ℕ) (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    permAct n (f * g) v = permAct n f (permAct n g v) := by
  simp [permAct_def]

/-- Additivity of `permAct` in the group ring element. -/
theorem permAct_add (n : ℕ) (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    permAct n (f + g) v = permAct n f v + permAct n g v := by
  simp [permAct_def]

/-- Subtractivity of `permAct` in the group ring element. -/
theorem permAct_sub (n : ℕ) (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    permAct n (f - g) v = permAct n f v - permAct n g v := by
  simp [permAct_def]

/-- Scalar compatibility of `permAct` in the group ring element. -/
theorem permAct_smul (n : ℕ) (c : ℤ) (h : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    permAct n (c • h) v = c • permAct n h v := by
  simp [permAct_def]

/-- Coordinatewise evaluation of `permAct`. -/
@[simp, grind =]
theorem permAct_apply (n : ℕ) (h : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) (i : Fin n) :
    permAct n h v i = ∑ σ : Equiv.Perm (Fin n), h.coeff σ * v (σ.symm i) := by
  classical
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [permAct_add, Pi.add_apply, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      add_mul, Finset.sum_add_distrib]
  | single σ r =>
    rw [permAct_single, Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ
      simp [MonoidAlgebra.coeff_single, hτ]
    · simp

/-- Right-to-left decimal carry normalization map `normalize n : (Fin n → ℤ) → (Fin n → ℤ)`. -/
@[expose] def normalize (n : ℕ) : (Fin n → ℤ) → (Fin n → ℤ) :=
  Int.carryNormalize 10

/-- Definitional equality for `normalize`. -/
theorem normalize_def (n : ℕ) : normalize n = Int.carryNormalize 10 :=
  rfl

/-- Coordinatewise evaluation of `normalize`. -/
@[simp, grind =]
theorem normalize_apply (n : ℕ) (u : Fin n → ℤ) (i : Fin n) :
    normalize n u i = (u i + Int.carryIn 10 u i) % 10 :=
  rfl

/-- Carry normalization always lands in `digitVectors n`. -/
theorem normalize_mem_digitVectors (n : ℕ) (u : Fin n → ℤ) :
    normalize n u ∈ digitVectors n :=
  Int.carryNormalize_mem_digitCube (by decide) u

/-- Carry normalization fixes every vector already in `digitVectors n`. -/
theorem normalize_eq_self_of_mem_digitVectors {n : ℕ} {u : Fin n → ℤ}
    (hu : u ∈ digitVectors n) : normalize n u = u :=
  Int.carryNormalize_eq_self_of_mem_digitCube hu

/-- Decimal carry normalization is not additive when `1 ≤ n`. -/
theorem normalize_not_additive {n : ℕ} (hn : 1 ≤ n) :
    ∃ u v : Fin n → ℤ, normalize n (u + v) ≠ normalize n u + normalize n v := by
  refine ⟨fun _ ↦ 5, fun _ ↦ 5, fun h ↦ ?_⟩
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hi₀ := congr_fun h i₀
  have hsub : n - 1 - i₀.val = 0 := by dsimp [i₀]; omega
  simp only [normalize_apply, Pi.add_apply, Int.carryIn_def, hsub, Int.rightCarry_zero] at hi₀
  omega

/-- Sequence of outgoing carries `c_i = ⌊(u_i + c_{i+1}) / 10⌋` produced during decimal
normalization. -/
@[expose] def carrySeq (n : ℕ) : (Fin n → ℤ) → (Fin n → ℤ) :=
  Int.carryOut 10

/-- Definitional equality for `carrySeq`. -/
theorem carrySeq_def (n : ℕ) : carrySeq n = Int.carryOut 10 :=
  rfl

/-- Coordinatewise evaluation of `carrySeq`. -/
@[simp, grind =]
theorem carrySeq_apply (n : ℕ) (u : Fin n → ℤ) (i : Fin n) :
    carrySeq n u i = Int.rightCarry 10 u (n - i.val) :=
  rfl

/-- Floor-division recurrence
`carrySeq n u i = Int.fdiv (u i + Int.nextCarry (carrySeq n u) i) 10`. -/
theorem carrySeq_eq_fdiv (n : ℕ) (u : Fin n → ℤ) (i : Fin n) :
    carrySeq n u i = Int.fdiv (u i + Int.nextCarry (carrySeq n u) i) 10 := by
  rw [carrySeq_def, Int.carryOut_eq_ediv_nextCarry, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]

/-- Expresses the `i`-th coordinate of `normalize n u` as
`u i + Int.nextCarry (carrySeq n u) i - 10 * carrySeq n u i`. -/
theorem normalize_apply_eq_sub (n : ℕ) (u : Fin n → ℤ) (i : Fin n) :
    normalize n u i = u i + Int.nextCarry (carrySeq n u) i - 10 * carrySeq n u i :=
  Int.carryNormalize_apply_eq_sub 10 u i

/-- Carry vector `carryVec n u = normalize n u - u`. -/
@[expose] def carryVec (n : ℕ) : (Fin n → ℤ) → (Fin n → ℤ) :=
  Int.carryDiff 10

/-- Definitional equality for `carryVec`. -/
theorem carryVec_def (n : ℕ) : carryVec n = Int.carryDiff 10 :=
  rfl

/-- Coordinatewise evaluation of `carryVec`. -/
@[simp, grind =]
theorem carryVec_apply (n : ℕ) (u : Fin n → ℤ) (i : Fin n) :
    carryVec n u i = normalize n u i - u i :=
  rfl

/-- Decomposition `normalize n u = u + carryVec n u`. -/
theorem normalize_eq_add_carryVec (n : ℕ) (u : Fin n → ℤ) :
    normalize n u = u + carryVec n u := by
  ext i
  simp

/-- Expresses the `i`-th coordinate of `carryVec n u` as `c_{i+1} - 10 * c_i` in terms of
`carrySeq n u`. -/
theorem carryVec_apply_eq (n : ℕ) (u : Fin n → ℤ) (i : Fin n) :
    carryVec n u i = Int.nextCarry (carrySeq n u) i - 10 * carrySeq n u i :=
  Int.carryDiff_apply_eq 10 u i

/-- Number-trick evaluation `digitEval n (permAct n f (normalize n (permAct n g v)))`. -/
@[expose] noncomputable def trickEval (n : ℕ) (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) : ℤ :=
  digitEval n (permAct n f (normalize n (permAct n g v)))

/-- Definitional equality for `trickEval`. -/
theorem trickEval_def (n : ℕ) (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    trickEval n f g v = digitEval n (permAct n f (normalize n (permAct n g v))) :=
  rfl

/-- A triple `(f, g, U)` is a formal number trick if `f * g = 0` in
`MonoidAlgebra ℤ (Equiv.Perm (Fin n))`, `U ⊆ digitVectors n`, and `trickEval n f g` is constant on
`U`. -/
@[expose] noncomputable def IsFormalNumberTrick {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (U : Set (Fin n → ℤ)) : Prop :=
  f * g = 0 ∧ U ⊆ digitVectors n ∧ ∃ c : ℤ, ∀ v ∈ U, trickEval n f g v = c

/-- Definitional equality for `IsFormalNumberTrick`. -/
theorem isFormalNumberTrick_def {n : ℕ} (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (U : Set (Fin n → ℤ)) :
    IsFormalNumberTrick f g U =
      (f * g = 0 ∧ U ⊆ digitVectors n ∧ ∃ c : ℤ, ∀ v ∈ U, trickEval n f g v = c) :=
  rfl

/-- Logical characterization of `IsFormalNumberTrick`. -/
@[simp, grind =]
theorem isFormalNumberTrick_iff {n : ℕ} (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (U : Set (Fin n → ℤ)) :
    IsFormalNumberTrick f g U ↔
      f * g = 0 ∧ U ⊆ digitVectors n ∧ ∃ c : ℤ, ∀ v ∈ U, trickEval n f g v = c :=
  Iff.rfl

/-- A triple `(f, g, S)` with `S : Set ℕ` is a formal number trick on `n`-digit numbers if
`f * g = 0`, `S ⊆ digitNumbers n`, and `trickEval n f g` is constant on the digit vectors
corresponding to elements of `S`. -/
@[expose] noncomputable def IsFormalNumberTrickOnDigits {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (S : Set ℕ) : Prop :=
  f * g = 0 ∧ S ⊆ digitNumbers n ∧
    ∃ c : ℤ, ∀ (m : ℕ), m ∈ S → ∀ (hm : m ∈ digitNumbers n),
      trickEval n f g ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩ : Fin n → ℤ) = c

/-- Logical characterization of `IsFormalNumberTrickOnDigits`. -/
@[simp, grind =]
theorem isFormalNumberTrickOnDigits_iff {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (S : Set ℕ) :
    IsFormalNumberTrickOnDigits f g S ↔
      f * g = 0 ∧ S ⊆ digitNumbers n ∧
        ∃ c : ℤ, ∀ (m : ℕ), m ∈ S → ∀ (hm : m ∈ digitNumbers n),
          trickEval n f g
            ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩ : Fin n → ℤ) = c :=
  Iff.rfl

/-- Equivalence between `IsFormalNumberTrickOnDigits` and `IsFormalNumberTrick` on the
corresponding set of digit vectors. -/
theorem isFormalNumberTrickOnDigits_iff_isFormalNumberTrick {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (S : Set ℕ) :
    IsFormalNumberTrickOnDigits f g S ↔
      S ⊆ digitNumbers n ∧
        IsFormalNumberTrick f g
          {v : Fin n → ℤ | ∃ (m : ℕ) (hm : m ∈ digitNumbers n), m ∈ S ∧
            ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩ : Fin n → ℤ) = v} := by
  rw [isFormalNumberTrickOnDigits_iff, isFormalNumberTrick_iff]
  constructor
  · rintro ⟨hfg, hS, c, hc⟩
    refine ⟨hS, hfg, ?_, c, ?_⟩
    · rintro v ⟨m, hm, _, rfl⟩
      exact ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩).2
    · rintro v ⟨m, hm, hmS, rfl⟩
      exact hc m hmS hm
  · rintro ⟨hS, hfg, _, c, hc⟩
    exact ⟨hfg, hS, c, fun m hmS hm ↦ hc _ ⟨m, hm, hmS, rfl⟩⟩

private lemma exists_mem_digitNumbers_iff {n : ℕ} {x : ℤ} :
    (∃ m ∈ digitNumbers n, x = (m : ℤ)) ↔ 0 ≤ x ∧ x < 10 ^ n := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [mem_digitNumbers_iff] at hm
    have hlt : (m : ℤ) < ((10 ^ n : ℕ) : ℤ) := Nat.cast_lt.mpr hm
    push_cast at hlt
    exact ⟨Nat.cast_nonneg m, hlt⟩
  · rintro ⟨hx0, hxlt⟩
    refine ⟨x.toNat, ?_, (Int.toNat_of_nonneg hx0).symm⟩
    rw [mem_digitNumbers_iff]
    have hlt : ((x.toNat : ℕ) : ℤ) < ((10 ^ n : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0]
      push_cast
      exact hxlt
    exact Nat.cast_lt.mp hlt

/-- A formal number trick `(f, g, U)` is spectator friendly if `digitEval n (permAct n g v)`
represents an `n`-digit number in `digitNumbers n` for every `v ∈ U` and the trick has a nonzero
output on `U`. -/
@[expose] noncomputable def IsSpectatorFriendly {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (U : Set (Fin n → ℤ)) : Prop :=
  IsFormalNumberTrick f g U ∧
    (∀ v ∈ U, ∃ m ∈ digitNumbers n, digitEval n (permAct n g v) = (m : ℤ)) ∧
    ∃ v ∈ U, trickEval n f g v ≠ 0

/-- Range-based characterization of `IsSpectatorFriendly`, replacing `m ∈ digitNumbers n` with
`0 ≤ digitEval n (permAct n g v) ∧ digitEval n (permAct n g v) < 10 ^ n`. -/
theorem isSpectatorFriendly_iff {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (U : Set (Fin n → ℤ)) :
    IsSpectatorFriendly f g U ↔
      IsFormalNumberTrick f g U ∧
        (∀ v ∈ U,
          0 ≤ digitEval n (permAct n g v) ∧ digitEval n (permAct n g v) < 10 ^ n) ∧
        ∃ v ∈ U, trickEval n f g v ≠ 0 := by
  rw [IsSpectatorFriendly]
  constructor
  · rintro ⟨hf, hdeg, hne⟩
    exact ⟨hf, fun v hv ↦ exists_mem_digitNumbers_iff.mp (hdeg v hv), hne⟩
  · rintro ⟨hf, hdeg, hne⟩
    exact ⟨hf, fun v hv ↦ exists_mem_digitNumbers_iff.mpr (hdeg v hv), hne⟩

/-- A formal number trick `(f, g, S)` on `n`-digit numbers is spectator friendly if `permAct n g`
maps every `m ∈ S` (via its digit vector) into `digitNumbers n` and `trickEval n f g` is nonzero
at some `m ∈ S`. -/
@[expose] noncomputable def IsSpectatorFriendlyOnDigits {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (S : Set ℕ) : Prop :=
  IsFormalNumberTrickOnDigits f g S ∧
    (∀ (m : ℕ), m ∈ S → ∀ (hm : m ∈ digitNumbers n),
      ∃ k ∈ digitNumbers n,
        digitEval n (permAct n g
          ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩ : Fin n → ℤ)) = (k : ℤ)) ∧
    ∃ (m : ℕ) (hm : m ∈ digitNumbers n), m ∈ S ∧
      trickEval n f g ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩ : Fin n → ℤ) ≠ 0

/-- Equivalence between `IsSpectatorFriendlyOnDigits` and `IsSpectatorFriendly` on the
corresponding set of digit vectors. -/
theorem isSpectatorFriendlyOnDigits_iff_isSpectatorFriendly {n : ℕ}
    (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (S : Set ℕ) :
    IsSpectatorFriendlyOnDigits f g S ↔
      S ⊆ digitNumbers n ∧
        IsSpectatorFriendly f g
          {v : Fin n → ℤ | ∃ (m : ℕ) (hm : m ∈ digitNumbers n), m ∈ S ∧
            ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩ : Fin n → ℤ) = v} := by
  rw [IsSpectatorFriendlyOnDigits, IsSpectatorFriendly,
    isFormalNumberTrickOnDigits_iff_isFormalNumberTrick]
  constructor
  · rintro ⟨⟨hS, hf⟩, hdeg, m₀, hm₀, hm₀S, hne⟩
    refine ⟨hS, hf, ?_, ?_⟩
    · rintro v ⟨m, hm, hmS, rfl⟩
      exact hdeg m hmS hm
    · exact ⟨_, ⟨m₀, hm₀, hm₀S, rfl⟩, hne⟩
  · rintro ⟨hS, hf, hdeg, v, ⟨m₀, hm₀, hm₀S, rfl⟩, hne⟩
    refine ⟨⟨hS, hf⟩, ?_, m₀, hm₀, hm₀S, hne⟩
    intro m hmS hm
    exact hdeg _ ⟨m, hm, hmS, rfl⟩

/-! ### 3. Normalization Commutativity Lemma -/

/-- Commutativity of decimal normalization with positional evaluation modulo `10 ^ n` in
`ZMod (10 ^ n)`. -/
theorem normalization_diagram_comm (n : ℕ) (u : Fin n → ℤ) :
    ((digitEval n (normalize n u) : ℤ) : ZMod (10 ^ n)) =
      ((digitEval n u : ℤ) : ZMod (10 ^ n)) :=
  Int.zmod_positionalEval_carryNormalize 10 u

/-- Exact telescoping difference `digitEval n (normalize n u) - digitEval n u`. -/
theorem digitEval_normalize_sub (n : ℕ) (u : Fin n → ℤ) :
    digitEval n (normalize n u) - digitEval n u = - Int.rightCarry 10 u n * 10 ^ n :=
  Int.positionalEval_carryNormalize_sub 10 u

/-- Positional evaluation of `normalize n u` equals `digitEval n u % 10 ^ n`. -/
theorem digitEval_normalize_eq_emod (n : ℕ) (u : Fin n → ℤ) :
    digitEval n (normalize n u) = digitEval n u % 10 ^ n :=
  Int.positionalEval_carryNormalize_eq_emod (by decide) u

/-- Uniqueness characterization: `digitEval n (normalize n u)` is the unique integer in
`Set.Ico (0 : ℤ) (10 ^ n)` congruent to `digitEval n u` modulo `10 ^ n`. -/
theorem digitEval_normalize_unique (n : ℕ) (u : Fin n → ℤ) :
    digitEval n (normalize n u) ∈ Set.Ico (0 : ℤ) (10 ^ n) ∧
      ∀ m : ℤ, m ∈ Set.Ico (0 : ℤ) (10 ^ n) →
        (m : ZMod (10 ^ n)) = (digitEval n u : ZMod (10 ^ n)) →
        m = digitEval n (normalize n u) := by
  refine ⟨⟨digitEval_nonneg_of_mem_digitVectors (normalize_mem_digitVectors n u),
    digitEval_lt_of_mem_digitVectors (normalize_mem_digitVectors n u)⟩, ?_⟩
  intro m hm hz
  rw [ZMod.intCast_eq_intCast_iff'] at hz
  have hcast : ((10 ^ n : ℕ) : ℤ) = 10 ^ n := by push_cast; rfl
  rw [hcast, Int.emod_eq_of_lt hm.1 hm.2, ← digitEval_normalize_eq_emod n u] at hz
  exact hz

/-- Identifies `normalize n u` with the inverse image of `digitEval n u % 10 ^ n` under
`digitVectorsEquivIco n`. -/
theorem normalize_eq_inv_digitEval_mod (n : ℕ) (u : Fin n → ℤ) :
    normalize n u =
      ((digitVectorsEquivIco n).symm
        ⟨digitEval n u % 10 ^ n,
          Int.emod_nonneg _ (pow_pos (by decide) n).ne',
          Int.emod_lt_of_pos _ (pow_pos (by decide) n)⟩ : Fin n → ℤ) := by
  exact Int.carryNormalize_eq_digitCubeEquivIco_symm (by decide) u

/-- For `1 ≤ n` and `u : Fin n → ℤ`, `digitEval n u` represents an `n`-digit number in
`digitNumbers n` if and only if the final algorithmic carry `carrySeq n u ⟨0, hn⟩` vanishes. -/
theorem digitEval_mem_digitNumbers_iff_carrySeq_zero {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℤ) :
    (∃ m ∈ digitNumbers n, digitEval n u = (m : ℤ)) ↔ carrySeq n u ⟨0, hn⟩ = 0 := by
  have hsub : digitEval n (normalize n u) - digitEval n u = -carrySeq n u ⟨0, hn⟩ * 10 ^ n := by
    rw [carrySeq_apply, show n - (⟨0, hn⟩ : Fin n).val = n from rfl, digitEval_normalize_sub]
  have hnorm0 : 0 ≤ digitEval n (normalize n u) :=
    digitEval_nonneg_of_mem_digitVectors (normalize_mem_digitVectors n u)
  have hnorm_lt : digitEval n (normalize n u) < 10 ^ n :=
    digitEval_lt_of_mem_digitVectors (normalize_mem_digitVectors n u)
  rw [exists_mem_digitNumbers_iff]
  constructor
  · rintro ⟨hu0, hult⟩
    by_contra hc
    have hpow : (0 : ℤ) < 10 ^ n := pow_pos (by decide) n
    have hcases : carrySeq n u ⟨0, hn⟩ ≤ -1 ∨ 1 ≤ carrySeq n u ⟨0, hn⟩ := by omega
    rcases hcases with hle | hge
    · have hmul : (10 : ℤ) ^ n ≤ -carrySeq n u ⟨0, hn⟩ * 10 ^ n := by
        calc
          (10 : ℤ) ^ n = 1 * 10 ^ n := (one_mul _).symm
          _ ≤ -carrySeq n u ⟨0, hn⟩ * 10 ^ n := mul_le_mul_of_nonneg_right (by omega) hpow.le
      linarith
    · have hmul : -carrySeq n u ⟨0, hn⟩ * 10 ^ n ≤ -(10 : ℤ) ^ n := by
        calc
          -carrySeq n u ⟨0, hn⟩ * 10 ^ n ≤ (-1) * 10 ^ n :=
            mul_le_mul_of_nonneg_right (by omega) hpow.le
          _ = -(10 : ℤ) ^ n := neg_one_mul _
      linarith
  · intro hc
    have heq : digitEval n u = digitEval n (normalize n u) := by
      rw [hc] at hsub
      linarith
    rw [heq]
    exact ⟨hnorm0, hnorm_lt⟩

/-- For `1 ≤ n`, a formal number trick `(f, g, U)` with a nonzero output on `U` is spectator
friendly if and only if the final algorithmic carry `carrySeq n (permAct n g v) ⟨0, hn⟩`
vanishes for every `v ∈ U`. -/
theorem isSpectatorFriendly_iff_carrySeq_zero {n : ℕ} (hn : 1 ≤ n)
    {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))} {U : Set (Fin n → ℤ)}
    (hf : IsFormalNumberTrick f g U) (hne : ∃ v ∈ U, trickEval n f g v ≠ 0) :
    IsSpectatorFriendly f g U ↔ ∀ v ∈ U, carrySeq n (permAct n g v) ⟨0, hn⟩ = 0 := by
  rw [IsSpectatorFriendly]
  constructor
  · rintro ⟨_, hdeg, _⟩ v hv
    exact (digitEval_mem_digitNumbers_iff_carrySeq_zero hn (permAct n g v)).mp (hdeg v hv)
  · intro hc
    refine ⟨hf, fun v hv ↦ ?_, hne⟩
    exact (digitEval_mem_digitNumbers_iff_carrySeq_zero hn (permAct n g v)).mpr (hc v hv)

/-! ### 4. Main Partition, Constancy, and Number-Trick Theorem -/

/-- Carry cell `carryCell n g c = {v ∈ digitVectors n | carryVec n (permAct n g v) = c}`
associated with `g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))` and carry vector `c : Fin n → ℤ`. -/
@[expose] noncomputable def carryCell (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (c : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {v ∈ digitVectors n | carryVec n (permAct n g v) = c}

/-- Definitional equality for `carryCell`. -/
theorem carryCell_def (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (c : Fin n → ℤ) :
    carryCell n g c = {v ∈ digitVectors n | carryVec n (permAct n g v) = c} :=
  rfl

/-- Membership characterization for `carryCell`. -/
@[simp, grind =]
theorem mem_carryCell_iff {n : ℕ} {g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))}
    {c v : Fin n → ℤ} :
    v ∈ carryCell n g c ↔ v ∈ digitVectors n ∧ carryVec n (permAct n g v) = c :=
  Iff.rfl

/-- Finite enumeration of `carryCell n g c` as a `Finset (Fin n → ℤ)`. -/
@[expose] noncomputable def carryCellFinset (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (c : Fin n → ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact (digitVectorsFinset n).filter (fun v ↦ carryVec n (permAct n g v) = c)

/-- Coercion of `carryCellFinset n g c` to `Set (Fin n → ℤ)` equals `carryCell n g c`. -/
@[simp]
theorem coe_carryCellFinset (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (c : Fin n → ℤ) :
    (carryCellFinset n g c : Set (Fin n → ℤ)) = carryCell n g c := by
  classical
  ext v
  simp [carryCellFinset]

/-- Finite set of all carry vectors realized on `digitVectors n` under `g`. -/
@[expose] noncomputable def carryCells (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) :
    Finset (Fin n → ℤ) :=
  (digitVectorsFinset n).image (fun v ↦ carryVec n (permAct n g v))

/-- Membership characterization for `carryCells`. -/
@[simp, grind =]
theorem mem_carryCells_iff {n : ℕ} {g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))}
    {c : Fin n → ℤ} :
    c ∈ carryCells n g ↔ ∃ v ∈ digitVectors n, carryVec n (permAct n g v) = c := by
  simp [carryCells]

/-- Partition of `digitVectors n` into nonempty pairwise disjoint carry cells indexed by the
finite set `carryCells n g`. -/
theorem main_partition (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) :
    digitVectors n = (⋃ c ∈ carryCells n g, carryCell n g c) ∧
      Set.PairwiseDisjoint (carryCells n g : Set (Fin n → ℤ)) (carryCell n g) ∧
      ∀ c ∈ carryCells n g, (carryCell n g c).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, mem_carryCells_iff, mem_carryCell_iff, exists_prop]
    constructor
    · intro hv
      exact ⟨carryVec n (permAct n g v), ⟨v, hv, rfl⟩, hv, rfl⟩
    · rintro ⟨_, _, hv, _⟩
      exact hv
  · intro c₁ _ c₂ _ hne
    change Disjoint (carryCell n g c₁) (carryCell n g c₂)
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((mem_carryCell_iff.mp hv₁).2.symm.trans (mem_carryCell_iff.mp hv₂).2)
  · intro c hc
    obtain ⟨v, hv, hcv⟩ := mem_carryCells_iff.mp hc
    exact ⟨v, mem_carryCell_iff.mpr ⟨hv, hcv⟩⟩

private lemma add_mem_digitVectors_of_linear_ineq {n : ℕ}
    {u c k : Fin n → ℤ} (hc : ∀ i, c i = Int.nextCarry k i - 10 * k i)
    (hineq : ∀ i, 10 * k i ≤ u i + Int.nextCarry k i ∧
      u i + Int.nextCarry k i ≤ 10 * k i + 9) :
    u + c ∈ digitVectors n := by
  rw [mem_digitVectors_iff]
  intro i
  obtain ⟨hlo, hhi⟩ := hineq i
  have hci := hc i
  simp only [Pi.add_apply]
  omega

/-- Uniqueness of the carry sequence `carrySeq n (permAct n g v)` from the system of linear
inequalities `10 * k i ≤ permAct n g v i + Int.nextCarry k i ≤ 10 * k i + 9`. -/
theorem carrySeq_eq_of_linear_ineq (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (c v k : Fin n → ℤ) (hc : ∀ i, c i = Int.nextCarry k i - 10 * k i)
    (hineq : ∀ i, 10 * k i ≤ permAct n g v i + Int.nextCarry k i ∧
      permAct n g v i + Int.nextCarry k i ≤ 10 * k i + 9) :
    carrySeq n (permAct n g v) = k := by
  have hud : permAct n g v + c ∈ digitVectors n :=
    add_mem_digitVectors_of_linear_ineq hc hineq
  rw [carrySeq_def, Int.carryOut_eq_iff (by decide)]
  intro i
  obtain ⟨h0, hlt⟩ := mem_digitVectors_iff.mp hud i
  rw [Pi.add_apply, hc i] at h0 hlt
  exact ⟨by omega, by omega⟩

/-- Characterization of `carryCell n g c` as the set of digit vectors `v ∈ digitVectors n`
satisfying the linear inequalities `10 * k i ≤ permAct n g v i + Int.nextCarry k i ≤ 10 * k i + 9`
for a carry sequence `k` with `c i = Int.nextCarry k i - 10 * k i`. -/
theorem mem_carryCell_iff_linear_ineq (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (c v : Fin n → ℤ) :
    v ∈ carryCell n g c ↔
      v ∈ digitVectors n ∧ ∃ k : Fin n → ℤ,
        (∀ i, c i = Int.nextCarry k i - 10 * k i) ∧
        (∀ i, 10 * k i ≤ permAct n g v i + Int.nextCarry k i ∧
          permAct n g v i + Int.nextCarry k i ≤ 10 * k i + 9) := by
  rw [mem_carryCell_iff, carryVec_def, Int.carryDiff_eq_iff (by decide)]
  constructor
  · rintro ⟨hv, hud, k, hk⟩
    refine ⟨hv, k, hk, fun i ↦ ?_⟩
    obtain ⟨h0, hlt⟩ := mem_digitVectors_iff.mp hud i
    simp only [Pi.add_apply, hk i] at h0 hlt
    exact ⟨by omega, by omega⟩
  · rintro ⟨hv, k, hk, hineq⟩
    exact ⟨hv, add_mem_digitVectors_of_linear_ineq hk hineq, k, hk⟩

/-- Unique-carry-sequence characterization of `carryCell n g c`: `v ∈ carryCell n g c` if and
only if `v ∈ digitVectors n` and there exists a unique carry sequence `k : Fin n → ℤ` satisfying
`c i = Int.nextCarry k i - 10 * k i` and the linear inequalities
`10 * k i ≤ permAct n g v i + Int.nextCarry k i ≤ 10 * k i + 9`. -/
theorem mem_carryCell_iff_unique_linear_ineq (n : ℕ)
    (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (c v : Fin n → ℤ) :
    v ∈ carryCell n g c ↔
      v ∈ digitVectors n ∧ ∃! k : Fin n → ℤ,
        (∀ i, c i = Int.nextCarry k i - 10 * k i) ∧
        (∀ i, 10 * k i ≤ permAct n g v i + Int.nextCarry k i ∧
          permAct n g v i + Int.nextCarry k i ≤ 10 * k i + 9) := by
  rw [mem_carryCell_iff_linear_ineq]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩⟩
  rintro ⟨k, hk⟩
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  exact (carrySeq_eq_of_linear_ineq n g c v k' hk'.1 hk'.2).symm.trans
    (carrySeq_eq_of_linear_ineq n g c v k hk.1 hk.2)

/-- Constancy of `carryVec n (permAct n g v)` and affine formula
`normalize n (permAct n g v) = permAct n g v + c` on each carry cell `carryCell n g c`. -/
theorem main_constancy_on_cell {n : ℕ} {g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))}
    {c v : Fin n → ℤ} (hv : v ∈ carryCell n g c) :
    carryVec n (permAct n g v) = c ∧ normalize n (permAct n g v) = permAct n g v + c := by
  have hcv : carryVec n (permAct n g v) = c := (mem_carryCell_iff.mp hv).2
  refine ⟨hcv, ?_⟩
  rw [normalize_eq_add_carryVec, hcv]

/-- When `f * g = 0` in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`, the action of `f` on
`normalize n (permAct n g v)` depends only on the carry vector `carryVec n (permAct n g v)`. -/
theorem main_permAct_normalize_eq {n : ℕ}
    {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))} (hfg : f * g = 0) (v : Fin n → ℤ) :
    permAct n f (normalize n (permAct n g v)) = permAct n f (carryVec n (permAct n g v)) := by
  rw [normalize_eq_add_carryVec]
  have hadd : permAct n f (permAct n g v + carryVec n (permAct n g v)) =
      permAct n f (permAct n g v) + permAct n f (carryVec n (permAct n g v)) :=
    (permActHom n f).map_add _ _
  have hzero : permAct n f (permAct n g v) = 0 := by
    rw [← permAct_mul, hfg, permAct_zero]
  rw [hadd, hzero, zero_add]

/-- When `f * g = 0` in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`, `trickEval n f g v` equals
`digitEval n (permAct n f (carryVec n (permAct n g v)))` for every `v : Fin n → ℤ`. -/
theorem main_number_trick {n : ℕ} {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))}
    (hfg : f * g = 0) (v : Fin n → ℤ) :
    trickEval n f g v = digitEval n (permAct n f (carryVec n (permAct n g v))) := by
  rw [trickEval_def, main_permAct_normalize_eq hfg v]

/-- Constancy of `trickEval n f g` on each carry cell `carryCell n g c`: for `f * g = 0` and
`v ∈ carryCell n g c`, `trickEval n f g v = digitEval n (permAct n f c)`. -/
theorem main_trickEval_eq_on_cell {n : ℕ}
    {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))} (hfg : f * g = 0) {c v : Fin n → ℤ}
    (hv : v ∈ carryCell n g c) :
    trickEval n f g v = digitEval n (permAct n f c) := by
  rw [main_number_trick hfg v, (main_constancy_on_cell hv).1]

/-- Main theorem: for any zero-divisor pair `f * g = 0` in
`MonoidAlgebra ℤ (Equiv.Perm (Fin n))` and any carry vector `c : Fin n → ℤ`, the triple
`(f, g, carryCell n g c)` is a formal number trick. -/
theorem main_isFormalNumberTrick {n : ℕ} {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))}
    (hfg : f * g = 0) (c : Fin n → ℤ) :
    IsFormalNumberTrick f g (carryCell n g c) := by
  rw [isFormalNumberTrick_iff]
  exact ⟨hfg, fun v hv ↦ (mem_carryCell_iff.mp hv).1,
    digitEval n (permAct n f c), fun v hv ↦ main_trickEval_eq_on_cell hfg hv⟩

/-- Main theorem on `n`-digit numbers: for any zero-divisor pair `f * g = 0` and carry vector
`c : Fin n → ℤ`, the set of `n`-digit numbers whose digit vectors lie in `carryCell n g c` forms a
formal number trick on digits. -/
theorem main_isFormalNumberTrickOnDigits {n : ℕ}
    {f g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))} (hfg : f * g = 0) (c : Fin n → ℤ) :
    IsFormalNumberTrickOnDigits f g
      {m : ℕ | ∃ hm : m ∈ digitNumbers n,
        ((digitVectorsEquivDigitNumbers n).symm ⟨m, hm⟩ : Fin n → ℤ) ∈ carryCell n g c} := by
  rw [isFormalNumberTrickOnDigits_iff]
  refine ⟨hfg, fun m ⟨hm, _⟩ ↦ hm, digitEval n (permAct n f c), ?_⟩
  rintro m ⟨hm, hcell⟩ _
  exact main_trickEval_eq_on_cell hfg hcell

/-- Left-zero evaluation of `trickEval`: when `f = 0`, `trickEval n 0 g v = 0`. -/
theorem trickEval_zero_left (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    trickEval n 0 g v = 0 := by
  rw [trickEval_def, permAct_zero, map_zero]

/-- Right-zero evaluation of `trickEval`: when `g = 0`, `trickEval n f 0 v = 0`. -/
theorem trickEval_zero_right (n : ℕ) (f : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : Fin n → ℤ) :
    trickEval n f 0 v = 0 := by
  have hzero : (0 : Fin n → ℤ) ∈ digitVectors n :=
    mem_digitVectors_iff.mpr fun _ ↦ ⟨le_rfl, (by decide : (0 : ℤ) < 10)⟩
  rw [trickEval_def, permAct_zero, normalize_eq_self_of_mem_digitVectors hzero, permAct_def,
    (permActHom n f).map_zero, (digitEval n).map_zero]

/-- Combined statement of the main theorem (`thm:main`): finite partition into nonempty pairwise
disjoint carry cells characterized by unique carry-sequence linear inequalities, constancy of the
carry vector and affine formula for normalization on each cell, and cancellation of zero-divisor
actions producing formal number tricks on every carry cell. -/
theorem thm_main (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) :
    ((digitVectors n = (⋃ c ∈ carryCells n g, carryCell n g c) ∧
        Set.PairwiseDisjoint (carryCells n g : Set (Fin n → ℤ)) (carryCell n g) ∧
        ∀ c ∈ carryCells n g, (carryCell n g c).Nonempty) ∧
        ∀ c v : Fin n → ℤ, v ∈ carryCell n g c ↔
          v ∈ digitVectors n ∧ ∃! k : Fin n → ℤ,
            (∀ i, c i = Int.nextCarry k i - 10 * k i) ∧
            (∀ i, 10 * k i ≤ permAct n g v i + Int.nextCarry k i ∧
              permAct n g v i + Int.nextCarry k i ≤ 10 * k i + 9)) ∧
      (∀ c v : Fin n → ℤ, v ∈ carryCell n g c →
        carryVec n (permAct n g v) = c ∧ normalize n (permAct n g v) = permAct n g v + c) ∧
      (∀ f : MonoidAlgebra ℤ (Equiv.Perm (Fin n)), f * g = 0 →
        (∀ v : Fin n → ℤ,
          trickEval n f g v = digitEval n (permAct n f (carryVec n (permAct n g v)))) ∧
        ∀ c : Fin n → ℤ, IsFormalNumberTrick f g (carryCell n g c)) :=
  ⟨⟨main_partition n g, mem_carryCell_iff_unique_linear_ineq n g⟩,
    fun _ _ hv ↦ main_constancy_on_cell hv,
    fun _ hfg ↦ ⟨main_number_trick hfg, main_isFormalNumberTrick hfg⟩⟩

/-- Concrete witness for the 1089 trick (`n = 3`) realizing `f * g = 0`, `v ∈ carryCell 3 g c`,
`trickEval 3 f g v = 1089`, and `IsSpectatorFriendly f g (carryCell 3 g c)`. -/
theorem main_theorem_witness :
    ∃ (f g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) (c v : Fin 3 → ℤ),
      f * g = 0 ∧ v ∈ carryCell 3 g c ∧ trickEval 3 f g v = 1089 ∧
        IsSpectatorFriendly f g (carryCell 3 g c) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := MonoidAlgebra.single σ 1
  let f : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := 1 + s
  let g : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) := 1 - s
  let c : Fin 3 → ℤ := fun i ↦ if i.val = 0 then -1 else if i.val = 1 then 9 else 10
  let v : Fin 3 → ℤ := fun i ↦ if i.val = 0 then 7 else if i.val = 1 then 4 else 1
  let k : Fin 3 → ℤ := fun i ↦ if i.val = 0 then 0 else -1
  have hs2 : s * s = 1 := by
    change MonoidAlgebra.single σ (1 : ℤ) * MonoidAlgebra.single σ (1 : ℤ) = 1
    rw [MonoidAlgebra.single_mul_single, Equiv.swap_mul_self, mul_one, ← MonoidAlgebra.one_def]
  have hfg : f * g = 0 := by
    dsimp [f, g]
    calc
      (1 + s) * (1 - s) = 1 - s * s := by
        rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, sub_add_sub_cancel]
      _ = 0 := by rw [hs2, sub_self]
  have hv : v ∈ digitVectors 3 := by
    rw [mem_digitVectors_iff]
    intro i
    fin_cases i <;> simp [v]
  have hgv : ∀ i : Fin 3,
      permAct 3 g v i = if i.val = 0 then 6 else if i.val = 1 then 0 else -6 := by
    intro i
    dsimp [g, s]
    rw [permAct_sub, permAct_one, permAct_single]
    fin_cases i <;> simp [σ, v, Equiv.swap_apply_def]
  have hkc : ∀ i : Fin 3, c i = Int.nextCarry k i - 10 * k i := by
    intro i
    fin_cases i <;> simp [c, k]
  have hkineq : ∀ i : Fin 3,
      10 * k i ≤ permAct 3 g v i + Int.nextCarry k i ∧
        permAct 3 g v i + Int.nextCarry k i ≤ 10 * k i + 9 := by
    intro i
    rw [hgv i]
    fin_cases i <;> simp [k]
  have hseq : carrySeq 3 (permAct 3 g v) = k :=
    carrySeq_eq_of_linear_ineq 3 g c v k hkc hkineq
  have hvcell : v ∈ carryCell 3 g c := by
    refine mem_carryCell_iff.mpr ⟨hv, ?_⟩
    ext i
    rw [carryVec_apply_eq, hseq, hkc i]
  have htrick : trickEval 3 f g v = 1089 := by
    rw [main_trickEval_eq_on_cell hfg hvcell, digitEval_apply, Fin.sum_univ_three]
    have hfc : ∀ i : Fin 3, permAct 3 f c i = c i + c (σ.symm i) := by
      intro i
      dsimp [f, s]
      rw [permAct_add, permAct_one, permAct_single]
      simp
    simp only [hfc, Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : σ.symm 0 = 2 := by decide
    have h1 : σ.symm 1 = 1 := by decide
    have h2 : σ.symm 2 = 0 := by decide
    rw [h0, h1, h2]
    simp [c]
  have hspec : IsSpectatorFriendly f g (carryCell 3 g c) := by
    let hn : 1 ≤ 3 := by decide
    rw [isSpectatorFriendly_iff_carrySeq_zero hn (main_isFormalNumberTrick hfg c)
      ⟨v, hvcell, by rw [htrick]; decide⟩]
    intro w hw
    have hcw : carryVec 3 (permAct 3 g w) = c := (main_constancy_on_cell hw).1
    have h2 : carrySeq 3 (permAct 3 g w) 2 = -1 := by
      have hc2 := congr_fun hcw 2
      have h2_ge : 3 ≤ (2 : Fin 3).val + 1 := by decide
      rw [carryVec_apply_eq, Int.nextCarry_of_ge h2_ge] at hc2
      have hc2v : c 2 = 10 := by decide
      omega
    have h1 : carrySeq 3 (permAct 3 g w) 1 = -1 := by
      have hc1 := congr_fun hcw 1
      have h1_lt : (1 : Fin 3).val + 1 < 3 := by decide
      rw [carryVec_apply_eq, Int.nextCarry_of_lt h1_lt] at hc1
      have hidx1 : (⟨(1 : Fin 3).val + 1, h1_lt⟩ : Fin 3) = 2 := Fin.ext rfl
      rw [hidx1, h2] at hc1
      have hc1v : c 1 = 9 := by decide
      omega
    have hc0 := congr_fun hcw 0
    have h0_lt : (0 : Fin 3).val + 1 < 3 := by decide
    rw [carryVec_apply_eq, Int.nextCarry_of_lt h0_lt] at hc0
    have hidx0 : (⟨(0 : Fin 3).val + 1, h0_lt⟩ : Fin 3) = 1 := Fin.ext rfl
    rw [hidx0, h1] at hc0
    have hc0v : c 0 = -1 := by decide
    have h0_eq : (⟨0, hn⟩ : Fin 3) = 0 := Fin.ext rfl
    rw [h0_eq]
    omega
  exact ⟨f, g, c, v, hfg, hvcell, htrick, hspec⟩

end Papers.arxiv_2509_04487
