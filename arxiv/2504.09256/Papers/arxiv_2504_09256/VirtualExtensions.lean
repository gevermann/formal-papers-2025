module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad N. Nasser, "On extensions of the standard representation of the braid group to the Singular
Braid group", arXiv:2504.09256, https://arxiv.org/abs/2504.09256v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09256.Presentations
public import Papers.arxiv_2504_09256.Representations

/-!
# Extensions of the Standard Representation of `B_2` to `VSB_2`

This module formalizes Section 5 of Mohamad N. Nasser, *On extensions of the standard representation
of the braid group to the Singular Braid group* (`arXiv:2504.09256v1`), classifying all
two-dimensional representations `ρ'' : VSB_2 →* GL_2(R)` of the virtual singular braid group on two
strands that extend the standard representation `standardBraidRep 2 t : B_2 →* GL_2(R)`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_09256.virtualSingularTauBlock`,
  `Papers.arxiv_2504_09256.virtualNuBlockType1`–`Papers.arxiv_2504_09256.virtualNuBlockType5`:
  the `2 × 2` matrix blocks for the singular generator `τ_0` and the five families of involutive
  virtual generator matrices `ν_0`.
* `Papers.arxiv_2504_09256.virtualSingularStandardRepTwoType1`–
  `Papers.arxiv_2504_09256.virtualSingularStandardRepTwoType5`: the five families of group
  homomorphisms `VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R` extending
  `standardBraidRep 2 t`.
* `Papers.arxiv_2504_09256.virtualSingularBraidExtension_two_classification` and
  `Papers.arxiv_2504_09256.virtualSingularBraidExtensionLaurent_two_classification`: complete
  five-family classification of extensions of the standard representation of `B_2` to `VSB_2` over
  any integral domain of characteristic zero and over `ℤ[t^{± 1}]`.

## Source correspondence

* Section 5, `\label{Theexttt}` (lines 650–749 of `arXiv:2504.09256v1`):
  `virtualSingularBraidExtension_two_classification` and
  `virtualSingularBraidExtensionLaurent_two_classification`.

## Formalization Notes

None. (In the first family of `\label{Theexttt}`, the fractional entry `(1 - p^2) / q` implicitly
requires `q ≠ 0`; here this condition is expressed cleanly over an arbitrary commutative ring via
`q * r = 1 - p ^ 2` with `q ≠ 0`.)
-/

public section

open Matrix

namespace Papers.arxiv_2504_09256

/-! ### Matrix Blocks for Singular and Virtual Generators on Two Strands -/

/-- The `2 × 2` singular crossing matrix block `[[a, c * t], [c, a]]` commuting with
`standardBlock t`. -/
def virtualSingularTauBlock {R : Type*} [Ring R] (t a c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else c * t) else (if j = 0 then c else a)

@[simp] theorem virtualSingularTauBlock_apply_zero_zero {R : Type*} [Ring R] (t a c : R) :
    virtualSingularTauBlock t a c 0 0 = a := by rfl

@[simp] theorem virtualSingularTauBlock_apply_zero_one {R : Type*} [Ring R] (t a c : R) :
    virtualSingularTauBlock t a c 0 1 = c * t := by rfl

@[simp] theorem virtualSingularTauBlock_apply_one_zero {R : Type*} [Ring R] (t a c : R) :
    virtualSingularTauBlock t a c 1 0 = c := by rfl

@[simp] theorem virtualSingularTauBlock_apply_one_one {R : Type*} [Ring R] (t a c : R) :
    virtualSingularTauBlock t a c 1 1 = a := by rfl

/-- First family of `2 × 2` involutive virtual crossing blocks `[[p, q], [r, -p]]` (subject to
`q * r = 1 - p ^ 2`). -/
def virtualNuBlockType1 {R : Type*} [Ring R] (p q r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then p else q) else (if j = 0 then r else -p)

@[simp] theorem virtualNuBlockType1_apply_zero_zero {R : Type*} [Ring R] (p q r : R) :
    virtualNuBlockType1 p q r 0 0 = p := by rfl

@[simp] theorem virtualNuBlockType1_apply_zero_one {R : Type*} [Ring R] (p q r : R) :
    virtualNuBlockType1 p q r 0 1 = q := by rfl

@[simp] theorem virtualNuBlockType1_apply_one_zero {R : Type*} [Ring R] (p q r : R) :
    virtualNuBlockType1 p q r 1 0 = r := by rfl

@[simp] theorem virtualNuBlockType1_apply_one_one {R : Type*} [Ring R] (p q r : R) :
    virtualNuBlockType1 p q r 1 1 = -p := by rfl

/-- Second family of `2 × 2` involutive virtual crossing blocks `[[-1, 0], [r, 1]]`. -/
def virtualNuBlockType2 {R : Type*} [Ring R] (r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then r else 1)

@[simp] theorem virtualNuBlockType2_apply_zero_zero {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType2 r 0 0 = -1 := by rfl

@[simp] theorem virtualNuBlockType2_apply_zero_one {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType2 r 0 1 = 0 := by rfl

@[simp] theorem virtualNuBlockType2_apply_one_zero {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType2 r 1 0 = r := by rfl

@[simp] theorem virtualNuBlockType2_apply_one_one {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType2 r 1 1 = 1 := by rfl

/-- Third family of `2 × 2` involutive virtual crossing blocks `[[1, 0], [r, -1]]`. -/
def virtualNuBlockType3 {R : Type*} [Ring R] (r : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then r else -1)

@[simp] theorem virtualNuBlockType3_apply_zero_zero {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType3 r 0 0 = 1 := by rfl

@[simp] theorem virtualNuBlockType3_apply_zero_one {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType3 r 0 1 = 0 := by rfl

@[simp] theorem virtualNuBlockType3_apply_one_zero {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType3 r 1 0 = r := by rfl

@[simp] theorem virtualNuBlockType3_apply_one_one {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType3 r 1 1 = -1 := by rfl

/-- Fourth `2 × 2` involutive virtual crossing block `[[-1, 0], [0, -1]]`. -/
def virtualNuBlockType4 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 0) else (if j = 0 then 0 else -1)

@[simp] theorem virtualNuBlockType4_apply_zero_zero (R : Type*) [Ring R] :
    virtualNuBlockType4 R 0 0 = -1 := by rfl

@[simp] theorem virtualNuBlockType4_apply_zero_one (R : Type*) [Ring R] :
    virtualNuBlockType4 R 0 1 = 0 := by rfl

@[simp] theorem virtualNuBlockType4_apply_one_zero (R : Type*) [Ring R] :
    virtualNuBlockType4 R 1 0 = 0 := by rfl

@[simp] theorem virtualNuBlockType4_apply_one_one (R : Type*) [Ring R] :
    virtualNuBlockType4 R 1 1 = -1 := by rfl

/-- Fifth `2 × 2` involutive virtual crossing block `[[1, 0], [0, 1]]`. -/
def virtualNuBlockType5 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1)

@[simp] theorem virtualNuBlockType5_apply_zero_zero (R : Type*) [Ring R] :
    virtualNuBlockType5 R 0 0 = 1 := by rfl

@[simp] theorem virtualNuBlockType5_apply_zero_one (R : Type*) [Ring R] :
    virtualNuBlockType5 R 0 1 = 0 := by rfl

@[simp] theorem virtualNuBlockType5_apply_one_zero (R : Type*) [Ring R] :
    virtualNuBlockType5 R 1 0 = 0 := by rfl

@[simp] theorem virtualNuBlockType5_apply_one_one (R : Type*) [Ring R] :
    virtualNuBlockType5 R 1 1 = 1 := by rfl

/-! ### Matrix Identities and General Linear Group Elements -/

private theorem localBlockMatrix_two {R : Type*} [Zero R] [One R] (i : Fin 1)
    (M : Matrix (Fin 2) (Fin 2) R) :
    localBlockMatrix 2 i (by omega) M = M := by
  fin_cases i
  ext a b
  fin_cases a <;> fin_cases b
  · exact localBlockMatrix_apply_self 2 0 (by omega) M
  · exact localBlockMatrix_apply_self_succ 2 0 (by omega) M
  · exact localBlockMatrix_apply_succ_self 2 0 (by omega) M
  · exact localBlockMatrix_apply_succ_succ 2 0 (by omega) M

private theorem coe_standardBraidRep_two_sigma {R : Type*} [CommRing R] (t : Rˣ) (i : Fin 1) :
    (standardBraidRep 2 t (TauCeti.BraidGroup.sigma i) : Matrix (Fin 2) (Fin 2) R) =
      standardBlock (t : R) := by
  rw [coe_standardBraidRep_sigma, standardGenMatrix_def, localBlockMatrix_two]

private noncomputable def virtualSingularTauInvBlock {R : Type*} [CommRing R] (t a c : R)
    (hdet : IsUnit (a ^ 2 - t * c ^ 2)) : Matrix (Fin 2) (Fin 2) R :=
  ((hdet.unit⁻¹ : Rˣ) : R) •
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a else -(c * t)) else (if j = 0 then -c else a)

private noncomputable def virtualSingularTauGL {R : Type*} [CommRing R] (t : Rˣ) (a c : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := virtualSingularTauBlock (t : R) a c
  inv := virtualSingularTauInvBlock (t : R) a c hdet
  val_inv := by
    have hinv : ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2) = 1 := by
      calc ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2)
          = ((hdet.unit⁻¹ : Rˣ) : R) * (hdet.unit : R) := by rw [hdet.unit_spec]
        _ = ((hdet.unit⁻¹ * hdet.unit : Rˣ) : R) := (Units.val_mul _ _).symm
        _ = 1 := by simp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, virtualSingularTauBlock,
        virtualSingularTauInvBlock, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · calc a * (((hdet.unit⁻¹ : Rˣ) : R) * a) + c * (t : R) * (((hdet.unit⁻¹ : Rˣ) : R) * -c)
          = ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2) := by ring
        _ = 1 := hinv
    · ring
    · ring
    · calc c * (((hdet.unit⁻¹ : Rˣ) : R) * -(c * (t : R))) + a * (((hdet.unit⁻¹ : Rˣ) : R) * a)
          = ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2) := by ring
        _ = 1 := hinv
  inv_val := by
    have hinv : ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2) = 1 := by
      calc ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2)
          = ((hdet.unit⁻¹ : Rˣ) : R) * (hdet.unit : R) := by rw [hdet.unit_spec]
        _ = ((hdet.unit⁻¹ * hdet.unit : Rˣ) : R) := (Units.val_mul _ _).symm
        _ = 1 := by simp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, virtualSingularTauBlock,
        virtualSingularTauInvBlock, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
    · calc ((hdet.unit⁻¹ : Rˣ) : R) * a * a + ((hdet.unit⁻¹ : Rˣ) : R) * -(c * (t : R)) * c
          = ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2) := by ring
        _ = 1 := hinv
    · ring
    · ring
    · calc ((hdet.unit⁻¹ : Rˣ) : R) * -c * (c * (t : R)) + ((hdet.unit⁻¹ : Rˣ) : R) * a * a
          = ((hdet.unit⁻¹ : Rˣ) : R) * (a ^ 2 - (t : R) * c ^ 2) := by ring
        _ = 1 := hinv

private theorem standardBlock_mul_tauBlock_comm {R : Type*} [CommRing R] (t a c : R) :
    virtualSingularTauBlock t a c * standardBlock t =
      standardBlock t * virtualSingularTauBlock t a c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, virtualSingularTauBlock] <;> ring

private theorem virtualNuBlockType1_mul_self {R : Type*} [CommRing R] (p q r : R)
    (hnu : q * r = 1 - p ^ 2) :
    virtualNuBlockType1 p q r * virtualNuBlockType1 p q r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, virtualNuBlockType1]
  · linear_combination hnu
  · ring
  · ring
  · linear_combination hnu

private theorem virtualNuBlockType2_mul_self {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType2 r * virtualNuBlockType2 r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, virtualNuBlockType2]

private theorem virtualNuBlockType3_mul_self {R : Type*} [Ring R] (r : R) :
    virtualNuBlockType3 r * virtualNuBlockType3 r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, virtualNuBlockType3]

private theorem virtualNuBlockType4_mul_self (R : Type*) [Ring R] :
    virtualNuBlockType4 R * virtualNuBlockType4 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, virtualNuBlockType4]

private theorem virtualNuBlockType5_mul_self (R : Type*) [Ring R] :
    virtualNuBlockType5 R * virtualNuBlockType5 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, virtualNuBlockType5]

private def involutiveGL {R : Type*} [Ring R] (N : Matrix (Fin 2) (Fin 2) R) (hN : N * N = 1) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := N
  inv := N
  val_inv := hN
  inv_val := hN

/-! ### The Five Extension Families of `standardBraidRep 2 t` to `VSB_2` -/

private noncomputable def mkVirtualSingularRepTwo {R : Type*} [CommRing R] (t : Rˣ) (a c : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (N : Matrix (Fin 2) (Fin 2) R) (hN : N * N = 1) :
    VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  VirtualSingularBraidGroup.lift
    (fun _ ↦ standardBraidRep 2 t (TauCeti.BraidGroup.sigma 0))
    (fun _ ↦ virtualSingularTauGL t a c hdet)
    (fun _ ↦ involutiveGL N hN)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; rcases h with h | h <;> omega)
    (fun i ↦ by
      apply Units.ext
      simp only [Units.val_mul, virtualSingularTauGL, coe_standardBraidRep_two_sigma]
      exact standardBlock_mul_tauBlock_comm (t : R) a c)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; omega)
    (fun _ ↦ Units.ext hN)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; rcases h with h | h <;> omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; rcases h with h | h <;> omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; rcases h with h | h <;> omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; rcases h with h | h <;> omega)
    (fun {i j} h ↦ by have := i.isLt; have := j.isLt; rcases h with h | h <;> omega)

private theorem isVirtualSingularBraidExtension_mkVirtualSingularRepTwo {R : Type*} [CommRing R]
    (t : Rˣ) (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2))
    (N : Matrix (Fin 2) (Fin 2) R) (hN : N * N = 1) :
    IsVirtualSingularBraidExtension (standardBraidRep 2 t)
      (mkVirtualSingularRepTwo t a c hdet N hN) := by
  rw [isVirtualSingularBraidExtension_iff_sigma]
  intro i
  fin_cases i
  simp [mkVirtualSingularRepTwo]

/-- First family of extensions `VSB_2 →* GL_2(R)` of `standardBraidRep 2 t`, sending `τ_0` to
`[[a, c * t], [c, a]]` and `ν_0` to `[[p, q], [r, -p]]` with `q * r = 1 - p ^ 2`. -/
noncomputable def virtualSingularStandardRepTwoType1 {R : Type*} [CommRing R] (t : Rˣ)
    (a c p q r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (hnu : q * r = 1 - p ^ 2) :
    VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  mkVirtualSingularRepTwo t a c hdet (virtualNuBlockType1 p q r)
    (virtualNuBlockType1_mul_self p q r hnu)

@[simp]
theorem coe_virtualSingularStandardRepTwoType1_sigma {R : Type*} [CommRing R] (t : Rˣ)
    (a c p q r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (hnu : q * r = 1 - p ^ 2) :
    (virtualSingularStandardRepTwoType1 t a c p q r hdet hnu
        (VirtualSingularBraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
      standardBlock (t : R) := by
  rw [virtualSingularStandardRepTwoType1, mkVirtualSingularRepTwo,
    VirtualSingularBraidGroup.lift_sigma, coe_standardBraidRep_two_sigma]

@[simp]
theorem coe_virtualSingularStandardRepTwoType1_tau {R : Type*} [CommRing R] (t : Rˣ)
    (a c p q r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (hnu : q * r = 1 - p ^ 2) :
    (virtualSingularStandardRepTwoType1 t a c p q r hdet hnu
        (VirtualSingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualSingularTauBlock (t : R) a c := by
  simp [virtualSingularStandardRepTwoType1, mkVirtualSingularRepTwo, virtualSingularTauGL]

@[simp]
theorem coe_virtualSingularStandardRepTwoType1_nu {R : Type*} [CommRing R] (t : Rˣ)
    (a c p q r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) (hnu : q * r = 1 - p ^ 2) :
    (virtualSingularStandardRepTwoType1 t a c p q r hdet hnu
        (VirtualSingularBraidGroup.nu 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualNuBlockType1 p q r := by
  simp [virtualSingularStandardRepTwoType1, mkVirtualSingularRepTwo, involutiveGL]

theorem isVirtualSingularBraidExtension_virtualSingularStandardRepTwoType1 {R : Type*}
    [CommRing R] (t : Rˣ) (a c p q r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2))
    (hnu : q * r = 1 - p ^ 2) :
    IsVirtualSingularBraidExtension (standardBraidRep 2 t)
      (virtualSingularStandardRepTwoType1 t a c p q r hdet hnu) :=
  isVirtualSingularBraidExtension_mkVirtualSingularRepTwo t a c hdet _ _

/-- Second family of extensions `VSB_2 →* GL_2(R)` of `standardBraidRep 2 t`, sending `τ_0` to
`[[a, c * t], [c, a]]` and `ν_0` to `[[-1, 0], [r, 1]]`. -/
noncomputable def virtualSingularStandardRepTwoType2 {R : Type*} [CommRing R] (t : Rˣ) (a c r : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  mkVirtualSingularRepTwo t a c hdet (virtualNuBlockType2 r) (virtualNuBlockType2_mul_self r)

@[simp]
theorem coe_virtualSingularStandardRepTwoType2_sigma {R : Type*} [CommRing R] (t : Rˣ)
    (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType2 t a c r hdet
        (VirtualSingularBraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
      standardBlock (t : R) := by
  rw [virtualSingularStandardRepTwoType2, mkVirtualSingularRepTwo,
    VirtualSingularBraidGroup.lift_sigma, coe_standardBraidRep_two_sigma]

@[simp]
theorem coe_virtualSingularStandardRepTwoType2_tau {R : Type*} [CommRing R] (t : Rˣ)
    (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType2 t a c r hdet
        (VirtualSingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualSingularTauBlock (t : R) a c := by
  simp [virtualSingularStandardRepTwoType2, mkVirtualSingularRepTwo, virtualSingularTauGL]

@[simp]
theorem coe_virtualSingularStandardRepTwoType2_nu {R : Type*} [CommRing R] (t : Rˣ)
    (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType2 t a c r hdet
        (VirtualSingularBraidGroup.nu 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualNuBlockType2 r := by
  simp [virtualSingularStandardRepTwoType2, mkVirtualSingularRepTwo, involutiveGL]

theorem isVirtualSingularBraidExtension_virtualSingularStandardRepTwoType2 {R : Type*}
    [CommRing R] (t : Rˣ) (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    IsVirtualSingularBraidExtension (standardBraidRep 2 t)
      (virtualSingularStandardRepTwoType2 t a c r hdet) :=
  isVirtualSingularBraidExtension_mkVirtualSingularRepTwo t a c hdet _ _

/-- Third family of extensions `VSB_2 →* GL_2(R)` of `standardBraidRep 2 t`, sending `τ_0` to
`[[a, c * t], [c, a]]` and `ν_0` to `[[1, 0], [r, -1]]`. -/
noncomputable def virtualSingularStandardRepTwoType3 {R : Type*} [CommRing R] (t : Rˣ) (a c r : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  mkVirtualSingularRepTwo t a c hdet (virtualNuBlockType3 r) (virtualNuBlockType3_mul_self r)

@[simp]
theorem coe_virtualSingularStandardRepTwoType3_sigma {R : Type*} [CommRing R] (t : Rˣ)
    (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType3 t a c r hdet
        (VirtualSingularBraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
      standardBlock (t : R) := by
  rw [virtualSingularStandardRepTwoType3, mkVirtualSingularRepTwo,
    VirtualSingularBraidGroup.lift_sigma, coe_standardBraidRep_two_sigma]

@[simp]
theorem coe_virtualSingularStandardRepTwoType3_tau {R : Type*} [CommRing R] (t : Rˣ)
    (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType3 t a c r hdet
        (VirtualSingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualSingularTauBlock (t : R) a c := by
  simp [virtualSingularStandardRepTwoType3, mkVirtualSingularRepTwo, virtualSingularTauGL]

@[simp]
theorem coe_virtualSingularStandardRepTwoType3_nu {R : Type*} [CommRing R] (t : Rˣ)
    (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType3 t a c r hdet
        (VirtualSingularBraidGroup.nu 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualNuBlockType3 r := by
  simp [virtualSingularStandardRepTwoType3, mkVirtualSingularRepTwo, involutiveGL]

theorem isVirtualSingularBraidExtension_virtualSingularStandardRepTwoType3 {R : Type*}
    [CommRing R] (t : Rˣ) (a c r : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    IsVirtualSingularBraidExtension (standardBraidRep 2 t)
      (virtualSingularStandardRepTwoType3 t a c r hdet) :=
  isVirtualSingularBraidExtension_mkVirtualSingularRepTwo t a c hdet _ _

/-- Fourth family of extensions `VSB_2 →* GL_2(R)` of `standardBraidRep 2 t`, sending `τ_0` to
`[[a, c * t], [c, a]]` and `ν_0` to `[[-1, 0], [0, -1]]`. -/
noncomputable def virtualSingularStandardRepTwoType4 {R : Type*} [CommRing R] (t : Rˣ) (a c : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  mkVirtualSingularRepTwo t a c hdet (virtualNuBlockType4 R) (virtualNuBlockType4_mul_self R)

@[simp]
theorem coe_virtualSingularStandardRepTwoType4_sigma {R : Type*} [CommRing R] (t : Rˣ)
    (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType4 t a c hdet
        (VirtualSingularBraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
      standardBlock (t : R) := by
  rw [virtualSingularStandardRepTwoType4, mkVirtualSingularRepTwo,
    VirtualSingularBraidGroup.lift_sigma, coe_standardBraidRep_two_sigma]

@[simp]
theorem coe_virtualSingularStandardRepTwoType4_tau {R : Type*} [CommRing R] (t : Rˣ)
    (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType4 t a c hdet
        (VirtualSingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualSingularTauBlock (t : R) a c := by
  simp [virtualSingularStandardRepTwoType4, mkVirtualSingularRepTwo, virtualSingularTauGL]

@[simp]
theorem coe_virtualSingularStandardRepTwoType4_nu {R : Type*} [CommRing R] (t : Rˣ)
    (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType4 t a c hdet
        (VirtualSingularBraidGroup.nu 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualNuBlockType4 R := by
  simp [virtualSingularStandardRepTwoType4, mkVirtualSingularRepTwo, involutiveGL]

theorem isVirtualSingularBraidExtension_virtualSingularStandardRepTwoType4 {R : Type*}
    [CommRing R] (t : Rˣ) (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    IsVirtualSingularBraidExtension (standardBraidRep 2 t)
      (virtualSingularStandardRepTwoType4 t a c hdet) :=
  isVirtualSingularBraidExtension_mkVirtualSingularRepTwo t a c hdet _ _

/-- Fifth family of extensions `VSB_2 →* GL_2(R)` of `standardBraidRep 2 t`, sending `τ_0` to
`[[a, c * t], [c, a]]` and `ν_0` to `[[1, 0], [0, 1]]`. -/
noncomputable def virtualSingularStandardRepTwoType5 {R : Type*} [CommRing R] (t : Rˣ) (a c : R)
    (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  mkVirtualSingularRepTwo t a c hdet (virtualNuBlockType5 R) (virtualNuBlockType5_mul_self R)

@[simp]
theorem coe_virtualSingularStandardRepTwoType5_sigma {R : Type*} [CommRing R] (t : Rˣ)
    (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType5 t a c hdet
        (VirtualSingularBraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
      standardBlock (t : R) := by
  rw [virtualSingularStandardRepTwoType5, mkVirtualSingularRepTwo,
    VirtualSingularBraidGroup.lift_sigma, coe_standardBraidRep_two_sigma]

@[simp]
theorem coe_virtualSingularStandardRepTwoType5_tau {R : Type*} [CommRing R] (t : Rˣ)
    (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType5 t a c hdet
        (VirtualSingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualSingularTauBlock (t : R) a c := by
  simp [virtualSingularStandardRepTwoType5, mkVirtualSingularRepTwo, virtualSingularTauGL]

@[simp]
theorem coe_virtualSingularStandardRepTwoType5_nu {R : Type*} [CommRing R] (t : Rˣ)
    (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    (virtualSingularStandardRepTwoType5 t a c hdet
        (VirtualSingularBraidGroup.nu 0) : Matrix (Fin 2) (Fin 2) R) =
      virtualNuBlockType5 R := by
  simp [virtualSingularStandardRepTwoType5, mkVirtualSingularRepTwo, involutiveGL]

theorem isVirtualSingularBraidExtension_virtualSingularStandardRepTwoType5 {R : Type*}
    [CommRing R] (t : Rˣ) (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)) :
    IsVirtualSingularBraidExtension (standardBraidRep 2 t)
      (virtualSingularStandardRepTwoType5 t a c hdet) :=
  isVirtualSingularBraidExtension_mkVirtualSingularRepTwo t a c hdet _ _

/-! ### Classification of Extensions from `B_2` to `VSB_2` -/

private theorem tau_block_of_isVirtualSingularBraidExtension {R : Type*} [CommRing R] (t : Rˣ)
    {ρ'' : VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R}
    (hext : IsVirtualSingularBraidExtension (standardBraidRep 2 t) ρ'') :
    let T : Matrix (Fin 2) (Fin 2) R :=
      (ρ'' (VirtualSingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R)
    T = virtualSingularTauBlock (t : R) (T 0 0) (T 1 0) ∧
      IsUnit ((T 0 0) ^ 2 - (t : R) * (T 1 0) ^ 2) := by
  intro T
  have hsigma :
      (ρ'' (VirtualSingularBraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
        standardBlock (t : R) := by
    rw [hext.apply_sigma 0, coe_standardBraidRep_two_sigma]
  have hcomm_grp :
      VirtualSingularBraidGroup.tau (n := 2) 0 * VirtualSingularBraidGroup.sigma (n := 2) 0 =
        VirtualSingularBraidGroup.sigma (n := 2) 0 * VirtualSingularBraidGroup.tau (n := 2) 0 :=
    VirtualSingularBraidGroup.tau_mul_sigma_self (n := 2) 0
  have hcomm : T * standardBlock (t : R) = standardBlock (t : R) * T := by
    have hmap := congrArg
      (fun g : Matrix.GeneralLinearGroup (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R))
      (congrArg ρ'' hcomm_grp)
    simpa only [map_mul, Units.val_mul, hsigma] using hmap
  have h00 := congrFun₂ hcomm 0 0
  have h10 := congrFun₂ hcomm 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, standardBlock_apply_zero_zero,
    standardBlock_apply_zero_one, standardBlock_apply_one_zero, standardBlock_apply_one_one,
    mul_zero, mul_one, zero_mul, one_mul, zero_add, add_zero] at h00 h10
  have hT_eq : T = virtualSingularTauBlock (t : R) (T 0 0) (T 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [virtualSingularTauBlock, h00, h10, mul_comm]
  refine ⟨hT_eq, ?_⟩
  let V : Matrix (Fin 2) (Fin 2) R :=
    (((ρ'' (VirtualSingularBraidGroup.tau 0))⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R)
  have hTV : T * V = 1 := by
    dsimp only [T, V]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hVT : V * T = 1 := by
    dsimp only [T, V]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hTV00 := congrFun₂ hTV 0 0
  have hVT00 := congrFun₂ hVT 0 0
  have hVT01 := congrFun₂ hVT 0 1
  have hVT10 := congrFun₂ hVT 1 0
  have hVT11 := congrFun₂ hVT 1 1
  rw [hT_eq] at hTV00 hVT00 hVT01 hVT10 hVT11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, virtualSingularTauBlock_apply_zero_zero,
    virtualSingularTauBlock_apply_zero_one, virtualSingularTauBlock_apply_one_zero,
    virtualSingularTauBlock_apply_one_one, Matrix.one_apply, zero_ne_one, one_ne_zero,
    ↓reduceIte] at hTV00 hVT00 hVT01 hVT10 hVT11
  have ha_mul : ((T 0 0) ^ 2 - (t : R) * (T 1 0) ^ 2) * V 0 0 = T 0 0 := by
    linear_combination T 0 0 * hVT00 - T 1 0 * hVT01
  have hc_mul : ((T 0 0) ^ 2 - (t : R) * (T 1 0) ^ 2) * V 1 0 = -(T 1 0) := by
    linear_combination T 0 0 * hVT10 - T 1 0 * hVT11
  refine isUnit_iff_exists_inv.mpr ⟨V 0 0 ^ 2 - (t : R) * V 1 0 ^ 2, ?_⟩
  calc ((T 0 0) ^ 2 - (t : R) * (T 1 0) ^ 2) * (V 0 0 ^ 2 - (t : R) * V 1 0 ^ 2)
      = (((T 0 0) ^ 2 - (t : R) * (T 1 0) ^ 2) * V 0 0) * V 0 0 -
          (t : R) * (((T 0 0) ^ 2 - (t : R) * (T 1 0) ^ 2) * V 1 0) * V 1 0 := by ring
    _ = T 0 0 * V 0 0 + T 1 0 * (t : R) * V 1 0 := by rw [ha_mul, hc_mul]; ring
    _ = 1 := hTV00

private theorem nu_block_cases_of_involutive {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (N : Matrix (Fin 2) (Fin 2) R) (hN : N * N = 1) :
    (∃ p q r : R, q * r = 1 - p ^ 2 ∧ q ≠ 0 ∧ N = virtualNuBlockType1 p q r) ∨
      (∃ r : R, N = virtualNuBlockType2 r) ∨
      (∃ r : R, N = virtualNuBlockType3 r) ∨
      (N = virtualNuBlockType4 R) ∨
      (N = virtualNuBlockType5 R) := by
  have h00 := congrFun₂ hN 0 0
  have h01 := congrFun₂ hN 0 1
  have h10 := congrFun₂ hN 1 0
  have h11 := congrFun₂ hN 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, zero_ne_one, one_ne_zero,
    ↓reduceIte] at h00 h01 h10 h11
  by_cases hq : N 0 1 = 0
  · have hp2 : N 0 0 ^ 2 = 1 := by linear_combination h00 - N 1 0 * hq
    have hs2 : N 1 1 ^ 2 = 1 := by linear_combination h11 - N 1 0 * hq
    have hrps : N 1 0 * (N 0 0 + N 1 1) = 0 := by linear_combination h10
    rcases sq_eq_one_iff.mp hp2 with hp1 | hp_neg1
    · rcases sq_eq_one_iff.mp hs2 with hs1 | hs_neg1
      · have h2 : (2 : R) ≠ 0 := two_ne_zero
        have hr0 : N 1 0 = 0 := by
          have hr2 : N 1 0 * 2 = 0 := by linear_combination hrps - N 1 0 * hp1 - N 1 0 * hs1
          exact (mul_eq_zero.mp hr2).resolve_right h2
        right; right; right; right
        ext i j
        fin_cases i <;> fin_cases j <;> simp [virtualNuBlockType5, hp1, hs1, hq, hr0]
      · right; right; left
        refine ⟨N 1 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [virtualNuBlockType3, hp1, hs_neg1, hq]
    · rcases sq_eq_one_iff.mp hs2 with hs1 | hs_neg1
      · right; left
        refine ⟨N 1 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [virtualNuBlockType2, hp_neg1, hs1, hq]
      · have hneg2 : (-2 : R) ≠ 0 := neg_ne_zero.mpr two_ne_zero
        have hr0 : N 1 0 = 0 := by
          have hr2 : N 1 0 * (-2) = 0 := by
            linear_combination hrps - N 1 0 * hp_neg1 - N 1 0 * hs_neg1
          exact (mul_eq_zero.mp hr2).resolve_right hneg2
        right; right; right; left
        ext i j
        fin_cases i <;> fin_cases j <;> simp [virtualNuBlockType4, hp_neg1, hs_neg1, hq, hr0]
  · have hqps : N 0 1 * (N 0 0 + N 1 1) = 0 := by linear_combination h01
    have hs : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hqps).resolve_left hq)
    have hnu : N 0 1 * N 1 0 = 1 - N 0 0 ^ 2 := by linear_combination h00
    left
    refine ⟨N 0 0, N 0 1, N 1 0, hnu, hq, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [virtualNuBlockType1, hs]

/-- **Classification of Extensions of `standardBraidRep 2 t` to `VSB_2`**: over any integral
domain `R` of characteristic zero and unit `t : Rˣ`, every homomorphism
`ρ'' : VSB_2 →* GL_2(R)` extending `standardBraidRep 2 t` belongs to one of the five explicit
families `virtualSingularStandardRepTwoType1` through `virtualSingularStandardRepTwoType5`. -/
theorem virtualSingularBraidExtension_two_classification
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (t : Rˣ)
    {ρ'' : VirtualSingularBraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) R}
    (hext : IsVirtualSingularBraidExtension (standardBraidRep 2 t) ρ'') :
    ∃ (a c : R) (hdet : IsUnit (a ^ 2 - (t : R) * c ^ 2)),
      (∃ p q r : R, ∃ hnu : q * r = 1 - p ^ 2, q ≠ 0 ∧
        ρ'' = virtualSingularStandardRepTwoType1 t a c p q r hdet hnu) ∨
      (∃ r : R, ρ'' = virtualSingularStandardRepTwoType2 t a c r hdet) ∨
      (∃ r : R, ρ'' = virtualSingularStandardRepTwoType3 t a c r hdet) ∨
      (ρ'' = virtualSingularStandardRepTwoType4 t a c hdet) ∨
      (ρ'' = virtualSingularStandardRepTwoType5 t a c hdet) := by
  let T : Matrix (Fin 2) (Fin 2) R :=
    (ρ'' (VirtualSingularBraidGroup.tau 0) : Matrix (Fin 2) (Fin 2) R)
  obtain ⟨hT, hdet⟩ := tau_block_of_isVirtualSingularBraidExtension t hext
  let N : Matrix (Fin 2) (Fin 2) R :=
    (ρ'' (VirtualSingularBraidGroup.nu 0) : Matrix (Fin 2) (Fin 2) R)
  have hN : N * N = 1 := by
    have hsq := congrArg
      (fun g : Matrix.GeneralLinearGroup (Fin 2) R ↦ (g : Matrix (Fin 2) (Fin 2) R))
      (congrArg ρ'' (VirtualSingularBraidGroup.nu_mul_nu (n := 2) 0))
    simpa only [map_mul, Units.val_mul, map_one, Units.val_one] using hsq
  have hsigma :
      (ρ'' (VirtualSingularBraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
        standardBlock (t : R) := by
    rw [hext.apply_sigma 0, coe_standardBraidRep_two_sigma]
  refine ⟨T 0 0, T 1 0, hdet, ?_⟩
  rcases nu_block_cases_of_involutive N hN with
    ⟨p, q, r, hnu, hq, hN_eq⟩ | ⟨r, hN_eq⟩ | ⟨r, hN_eq⟩ | hN_eq | hN_eq
  · left
    refine ⟨p, q, r, hnu, hq, VirtualSingularBraidGroup.hom_ext
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hsigma.trans (coe_virtualSingularStandardRepTwoType1_sigma t _ _ p q r hdet hnu).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hT.trans (coe_virtualSingularStandardRepTwoType1_tau t _ _ p q r hdet hnu).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hN_eq.trans (coe_virtualSingularStandardRepTwoType1_nu t _ _ p q r hdet hnu).symm))⟩
  · right; left
    refine ⟨r, VirtualSingularBraidGroup.hom_ext
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hsigma.trans (coe_virtualSingularStandardRepTwoType2_sigma t _ _ r hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hT.trans (coe_virtualSingularStandardRepTwoType2_tau t _ _ r hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hN_eq.trans (coe_virtualSingularStandardRepTwoType2_nu t _ _ r hdet).symm))⟩
  · right; right; left
    refine ⟨r, VirtualSingularBraidGroup.hom_ext
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hsigma.trans (coe_virtualSingularStandardRepTwoType3_sigma t _ _ r hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hT.trans (coe_virtualSingularStandardRepTwoType3_tau t _ _ r hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hN_eq.trans (coe_virtualSingularStandardRepTwoType3_nu t _ _ r hdet).symm))⟩
  · right; right; right; left
    exact VirtualSingularBraidGroup.hom_ext
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hsigma.trans (coe_virtualSingularStandardRepTwoType4_sigma t _ _ hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hT.trans (coe_virtualSingularStandardRepTwoType4_tau t _ _ hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hN_eq.trans (coe_virtualSingularStandardRepTwoType4_nu t _ _ hdet).symm))
  · right; right; right; right
    exact VirtualSingularBraidGroup.hom_ext
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hsigma.trans (coe_virtualSingularStandardRepTwoType5_sigma t _ _ hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hT.trans (coe_virtualSingularStandardRepTwoType5_tau t _ _ hdet).symm))
      (fun i ↦ by
        fin_cases i
        exact Units.ext
          (hN_eq.trans (coe_virtualSingularStandardRepTwoType5_nu t _ _ hdet).symm))

/-- Specialization of `virtualSingularBraidExtension_two_classification` to the Laurent polynomial
ring `ℤ[t^{± 1}]` and `standardBraidRepLaurent 2`. -/
theorem virtualSingularBraidExtensionLaurent_two_classification
    {ρ'' : VirtualSingularBraidGroup 2 →*
      Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ)}
    (hext : IsVirtualSingularBraidExtension (standardBraidRepLaurent 2) ρ'') :
    ∃ (a c : LaurentPolynomial ℤ)
      (hdet : IsUnit (a ^ 2 - (laurentTUnit : LaurentPolynomial ℤ) * c ^ 2)),
      (∃ p q r : LaurentPolynomial ℤ, ∃ hnu : q * r = 1 - p ^ 2, q ≠ 0 ∧
        ρ'' = virtualSingularStandardRepTwoType1 laurentTUnit a c p q r hdet hnu) ∨
      (∃ r : LaurentPolynomial ℤ,
        ρ'' = virtualSingularStandardRepTwoType2 laurentTUnit a c r hdet) ∨
      (∃ r : LaurentPolynomial ℤ,
        ρ'' = virtualSingularStandardRepTwoType3 laurentTUnit a c r hdet) ∨
      (ρ'' = virtualSingularStandardRepTwoType4 laurentTUnit a c hdet) ∨
      (ρ'' = virtualSingularStandardRepTwoType5 laurentTUnit a c hdet) := by
  rw [standardBraidRepLaurent_def] at hext
  let instCharZero : CharZero (LaurentPolynomial ℤ) :=
    ⟨fun m n h ↦ by
      have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 0) h
      simp only [← map_natCast LaurentPolynomial.C, LaurentPolynomial.C_apply, ↓reduceIte] at hc
      exact Nat.cast_injective hc⟩
  exact @virtualSingularBraidExtension_two_classification
    (LaurentPolynomial ℤ) _ _ instCharZero laurentTUnit ρ'' hext

end Papers.arxiv_2504_09256
