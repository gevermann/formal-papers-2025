module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Associator
public import TauCeti.Algebra.CayleyDickson.Quaternion
public import TauCeti.Algebra.CayleyDickson.Imaginary
public import TauCeti.Analysis.CayleyDickson.Quaternion
public import PaperLib.Algebra.NonAssociative.Alternative
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Octonionic Algebra and Bimodule Foundations

This module formalizes Sections 2.1 and 2.2 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
on top of the canonical real division octonion carrier `TauCeti.DivisionOctonionReal`.

## Main declarations

- `Papers.«arxiv-2512.04707».octBasis`: the standard orthonormal basis `{e_0 = 1, e_1, ..., e_7}`
  of `DivisionOctonionReal` satisfying the oriented Fano plane multiplication rules.
- `Papers.«arxiv-2512.04707».octRe`: the real-part linear functional `DivisionOctonionReal →ₗ[ℝ] ℝ`.
- `Papers.«arxiv-2512.04707».RightOctModule`, `LeftOctModule`, `OctBimodule`: right `𝕆`-modules,
  left `𝕆`-modules, and `𝕆`-bimodules over `ℝ`.

## Source correspondence

- Section 2.1 (`251103Oselfadjoint.tex:271-310`, `\label{eq:five_term}`): Fano plane multiplication
  (`octBasis_mul_fano`), conjugation and norm (`octBasis_decomp_conj`, `octNorm_eq_sqrt_mul_star`),
  associator full antisymmetry (`oct_associator_antisymm`), Moufang identities
  (`oct_moufang_identities`), and the Five-Terms identity (`oct_five_term`).
- Section 2.2 (`251103Oselfadjoint.tex:312-330`): `RightOctModule`, `LeftOctModule`,
  `OctBimodule`, and Kleinfeld Theorem 2.1 (`kleinfeld_octBimodule`); the real-part operator and
  tensor decomposition (`251103Oselfadjoint.tex:332-348`) are formalized in `RealPart.lean`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_04707

open scoped TensorProduct InnerProductSpace
open TauCeti

/-! ### Section 2.1: Octonionic Algebra -/

/-- The real-part `ℝ`-linear functional `Re : 𝕆 →ₗ[ℝ] ℝ` on `DivisionOctonionReal`. -/
noncomputable def octRe : DivisionOctonionReal →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • CayleyDickson.trace

theorem octRe_def (x : DivisionOctonionReal) : octRe x = (1 / 2 : ℝ) * CayleyDickson.trace x := by
  rfl

theorem octRe_eq_fst_re (x : DivisionOctonionReal) : octRe x = x.fst.re := by
  simp [octRe, CayleyDickson.trace_apply]

@[simp]
theorem octRe_one : octRe 1 = 1 := by
  rw [octRe_eq_fst_re]; simp

@[simp]
theorem octRe_star (x : DivisionOctonionReal) : octRe (star x) = octRe x := by
  simp [octRe_eq_fst_re]

theorem octRe_smul_one (r : ℝ) : octRe (r • (1 : DivisionOctonionReal)) = r := by
  rw [map_smul, octRe_one, smul_eq_mul, mul_one]

theorem octRe_mul_comm (x y : DivisionOctonionReal) : octRe (x * y) = octRe (y * x) := by
  simpa [octRe_eq_fst_re] using CayleyDickson.re_mul_comm (x := x) (y := y)

theorem octRe_mul_assoc (x y z : DivisionOctonionReal) :
    octRe (x * y * z) = octRe (x * (y * z)) := by
  simpa [octRe_eq_fst_re] using CayleyDickson.re_mul_mul (x := x) (y := y) (z := z)

@[simp]
theorem octRe_associator (x y z : DivisionOctonionReal) : octRe (associator x y z) = 0 := by
  rw [associator_apply, map_sub, octRe_mul_assoc, sub_self]

theorem add_star_eq_two_octRe (x : DivisionOctonionReal) :
    x + star x = (2 * octRe x) • (1 : DivisionOctonionReal) := by
  simpa [octRe_eq_fst_re, CayleyDickson.trace_apply] using CayleyDickson.self_add_star (x := x)

theorem star_eq_two_octRe_sub (x : DivisionOctonionReal) :
    star x = (2 * octRe x) • (1 : DivisionOctonionReal) - x :=
  eq_sub_of_add_eq' (add_star_eq_two_octRe x)

theorem real_inner_oct_eq (x y : DivisionOctonionReal) : ⟪x, y⟫_ℝ = octRe (x * star y) := by
  simpa [octRe_eq_fst_re] using CayleyDickson.real_inner_eq_re_mul_star (x := x) (y := y)

theorem real_inner_oct_eq_star_mul (x y : DivisionOctonionReal) :
    ⟪x, y⟫_ℝ = octRe (star x * y) := by
  rw [real_inner_oct_eq, ← octRe_star, star_mul, star_star, octRe_mul_comm]

/-- The canonical orthonormal basis `{e_0 = 1, e_1, ..., e_7}` of `DivisionOctonionReal`. -/
noncomputable def octOrthonormalBasis : OrthonormalBasis (Fin 8) ℝ DivisionOctonionReal :=
  (EuclideanSpace.basisFun (Fin 8) ℝ).map DivisionOctonionReal.linearIsometryEquivTuple.symm

/-- Standard octonionic basis elements `e_0, e_1, ..., e_7 ∈ 𝕆`. -/
noncomputable def octBasis (i : Fin 8) : DivisionOctonionReal :=
  octOrthonormalBasis i

theorem octBasis_def (i : Fin 8) : octBasis i = octOrthonormalBasis i := by rfl

private theorem octBasis_eq_symm_single (i : Fin 8) :
    octBasis i =
      DivisionOctonionReal.linearIsometryEquivTuple.symm (EuclideanSpace.single i 1) := by
  simp [octBasis, octOrthonormalBasis, EuclideanSpace.basisFun_apply]

@[simp]
theorem octBasis_zero : octBasis 0 = 1 := by
  rw [octBasis_eq_symm_single, DivisionOctonionReal.linearIsometryEquivTuple_symm_apply]
  ext <;> simp

@[simp]
theorem octRe_octBasis (i : Fin 8) : octRe (octBasis i) = if i = 0 then 1 else 0 := by
  rw [octRe_eq_fst_re, octBasis_eq_symm_single,
    DivisionOctonionReal.linearIsometryEquivTuple_symm_apply]
  simp [PiLp.single_apply, eq_comm]

theorem octRe_octBasis_succ (i : Fin 7) : octRe (octBasis i.succ) = 0 := by
  simp

theorem octBasis_succ_mem_imaginary (i : Fin 7) :
    octBasis i.succ ∈ CayleyDickson.imaginary ℝ := by
  rw [CayleyDickson.mem_imaginary_iff_re, ← octRe_eq_fst_re]
  exact octRe_octBasis_succ i

@[simp]
theorem star_octBasis_succ (i : Fin 7) : star (octBasis i.succ) = -octBasis i.succ :=
  (CayleyDickson.mem_imaginary_iff_star_eq_neg).mp (octBasis_succ_mem_imaginary i)

@[simp]
theorem norm_octBasis (i : Fin 8) : ‖octBasis i‖ = 1 :=
  octOrthonormalBasis.orthonormal.1 i

theorem inner_octBasis (i j : Fin 8) :
    ⟪octBasis i, octBasis j⟫_ℝ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [real_inner_self_eq_norm_sq, norm_octBasis, one_pow]
  · exact octOrthonormalBasis.orthonormal.2 h

theorem octRe_mul_star_octBasis (i j : Fin 8) :
    octRe (octBasis i * star (octBasis j)) = if i = j then 1 else 0 := by
  rw [← real_inner_oct_eq, inner_octBasis]

@[simp]
theorem octBasis_succ_sq (i : Fin 7) : octBasis i.succ * octBasis i.succ = -1 := by
  have h := CayleyDickson.self_mul_star (x := octBasis i.succ)
  rw [star_octBasis_succ, mul_neg, ← CayleyDickson.norm_sq_eq_normSq, norm_octBasis, one_pow,
    one_smul] at h
  exact neg_eq_iff_eq_neg.mp h

theorem octBasis_succ_anticomm {i j : Fin 7} (hij : i ≠ j) :
    octBasis i.succ * octBasis j.succ = -(octBasis j.succ * octBasis i.succ) := by
  have hne : i.succ ≠ j.succ := (Fin.succ_injective _).ne hij
  have horth : CayleyDickson.imaginaryForm (octBasis i.succ) (octBasis j.succ) = 0 := by
    rw [CayleyDickson.imaginaryForm_eq_re_mul_star _ (octBasis_succ_mem_imaginary j),
      ← octRe_eq_fst_re, ← real_inner_oct_eq, inner_octBasis,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  have h := CayleyDickson.mul_add_mul_swap_of_mem
    (octBasis_succ_mem_imaginary i) (octBasis_succ_mem_imaginary j)
  rw [horth, mul_zero, neg_zero, zero_smul] at h
  exact add_eq_zero_iff_eq_neg.mp h

private theorem octBasis_mul_check (i j k : Fin 8)
    (h : DivisionOctonionReal.linearIsometryEquivTuple.symm (EuclideanSpace.single i 1) *
         DivisionOctonionReal.linearIsometryEquivTuple.symm (EuclideanSpace.single j 1) =
         DivisionOctonionReal.linearIsometryEquivTuple.symm (EuclideanSpace.single k 1)) :
    octBasis i * octBasis j = octBasis k := by
  simpa only [octBasis_eq_symm_single] using h

/-- Oriented Fano plane multiplication table (`251103Oselfadjoint.tex:275-277`) for the seven
triples `(123)`, `(145)`, `(176)`, `(246)`, `(257)`, `(347)`, `(365)`. -/
theorem octBasis_mul_fano :
    octBasis 1 * octBasis 2 = octBasis 3 ∧
    octBasis 1 * octBasis 4 = octBasis 5 ∧
    octBasis 1 * octBasis 7 = octBasis 6 ∧
    octBasis 2 * octBasis 4 = octBasis 6 ∧
    octBasis 2 * octBasis 5 = octBasis 7 ∧
    octBasis 3 * octBasis 4 = octBasis 7 ∧
    octBasis 3 * octBasis 6 = octBasis 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply octBasis_mul_check <;>
    simp only [DivisionOctonionReal.linearIsometryEquivTuple_symm_apply] <;>
    ext <;> simp [CayleyDickson.mul_fst, CayleyDickson.mul_snd]

/-- Cyclic and anticommutative multiplication relations along any oriented Fano line. -/
theorem octBasis_fano_line_rels {i j k : Fin 7}
    (h : octBasis i.succ * octBasis j.succ = octBasis k.succ) :
    octBasis j.succ * octBasis i.succ = -octBasis k.succ ∧
    octBasis i.succ * octBasis k.succ = -octBasis j.succ ∧
    octBasis k.succ * octBasis i.succ = octBasis j.succ ∧
    octBasis k.succ * octBasis j.succ = -octBasis i.succ ∧
    octBasis j.succ * octBasis k.succ = octBasis i.succ := by
  have hij : i ≠ j := by
    rintro rfl
    have hre := congr_arg octRe (h.symm.trans (octBasis_succ_sq i))
    simp at hre
  have hji : octBasis j.succ * octBasis i.succ = -octBasis k.succ := by
    rw [octBasis_succ_anticomm hij.symm, h]
  have hik_prod : octBasis i.succ * octBasis k.succ = -octBasis j.succ := by
    rw [← h, ← CayleyDickson.left_alternative, octBasis_succ_sq, neg_mul, one_mul]
  have hik : i ≠ k := by
    rintro rfl
    have hre := congr_arg octRe (hik_prod.symm.trans (octBasis_succ_sq i))
    simp at hre
  have hki : octBasis k.succ * octBasis i.succ = octBasis j.succ := by
    rw [octBasis_succ_anticomm hik.symm, hik_prod, neg_neg]
  have hkj : octBasis k.succ * octBasis j.succ = -octBasis i.succ := by
    rw [← h, CayleyDickson.right_alternative, octBasis_succ_sq, mul_neg, mul_one]
  have hjk_ne : j ≠ k := by
    rintro rfl
    have hre := congr_arg octRe (hkj.symm.trans (octBasis_succ_sq j))
    simp at hre
  have hjk : octBasis j.succ * octBasis k.succ = octBasis i.succ := by
    rw [octBasis_succ_anticomm hjk_ne, hkj, neg_neg]
  exact ⟨hji, hik_prod, hki, hkj, hjk⟩

/-- Every octonion decomposes uniquely in the standard basis `{1, e_1, ..., e_7}`. -/
theorem oct_eq_sum_octBasis (x : DivisionOctonionReal) :
    x = ∑ i : Fin 8, octRe (x * star (octBasis i)) • octBasis i := by
  have h := (octOrthonormalBasis.sum_repr x).symm
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [octOrthonormalBasis.repr_apply_apply, real_inner_comm, real_inner_oct_eq, octBasis_def]

/-- Conjugation formula `\overline{x} = x_0 - ∑_{i=1}^7 x_i e_i` (`251103Oselfadjoint.tex:291`). -/
theorem octBasis_decomp_conj (x : DivisionOctonionReal) :
    star x = octRe x • (1 : DivisionOctonionReal) -
      ∑ i : Fin 7, octRe (x * star (octBasis i.succ)) • octBasis i.succ := by
  conv_lhs => rw [oct_eq_sum_octBasis x]
  rw [Fin.sum_univ_succ, star_add, star_sum, CayleyDickson.star_smul, octBasis_zero, star_one,
    mul_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [CayleyDickson.star_smul, star_octBasis_succ, smul_neg]

/-- Norm identity `‖x‖ = √(Re (x * star x))` (`251103Oselfadjoint.tex:291`). -/
theorem octNorm_eq_sqrt_mul_star (x : DivisionOctonionReal) :
    ‖x‖ = √(octRe (x * star x)) := by
  rw [CayleyDickson.self_mul_star, octRe_smul_one, CayleyDickson.norm_eq_sqrt_normSq]

/-- Full antisymmetry of the octonionic associator (`251103Oselfadjoint.tex:294`). -/
theorem oct_associator_antisymm (x y z : DivisionOctonionReal) :
    associator y x z = -associator x y z ∧
    associator x z y = -associator x y z ∧
    associator z y x = -associator x y z :=
  ⟨associator_swap_left x y z, associator_swap_right x y z, associator_swap_outer x y z⟩

/-- The three Moufang identities in `DivisionOctonionReal` (`251103Oselfadjoint.tex:296-301`). -/
theorem oct_moufang_identities (x y z : DivisionOctonionReal) :
    (x * y * x) * z = x * (y * (x * z)) ∧
    z * (x * y * x) = ((z * x) * y) * x ∧
    x * (y * z) * x = (x * y) * (z * x) :=
  ⟨moufang_left x y z,
   CayleyDickson.moufang_right (x := z) (y := y) (z := x),
   (moufang_middle x y z).symm⟩

/-- Five-Terms identity (`251103Oselfadjoint.tex:305-306`, `\label{eq:five_term}`). -/
theorem oct_five_term (x y z w : DivisionOctonionReal) :
    x * associator y z w + associator x y z * w =
      associator (x * y) z w - associator x (y * z) w + associator x y (z * w) := by
  have h := associator_cocycle x y z w
  exact sub_eq_zero.mp (by convert h using 1; abel)

/-! ### Section 2.2: Octonionic Module Theory -/

/-- A right `𝕆`-module (`251103Oselfadjoint.tex:315-321`): an `ℝ`-vector space equipped with an
`ℝ`-bilinear unital right octonion multiplication satisfying right-associator alternativity
`[x, p, q] = -[x, q, p]`. -/
class RightOctModule (M : Type*) [AddCommGroup M] [Module ℝ M] where
  /-- The `ℝ`-bilinear right scalar multiplication `M →ₗ[ℝ] 𝕆 →ₗ[ℝ] M`. -/
  octSMulRight : M →ₗ[ℝ] DivisionOctonionReal →ₗ[ℝ] M
  /-- Unitality `x ◃ 1 = x`. -/
  octSMulRight_one (x : M) : octSMulRight x 1 = x
  /-- Right-associator alternativity `[x, p, q] = -[x, q, p]`. -/
  rightAssoc_swap (x : M) (p q : DivisionOctonionReal) :
    octSMulRight (octSMulRight x p) q - octSMulRight x (p * q) =
      -(octSMulRight (octSMulRight x q) p - octSMulRight x (q * p))

/-- A left `𝕆`-module (`251103Oselfadjoint.tex:320`): an `ℝ`-vector space equipped with an
`ℝ`-bilinear unital left octonion multiplication satisfying left-associator alternativity
`[p, q, x] = -[q, p, x]`. -/
class LeftOctModule (M : Type*) [AddCommGroup M] [Module ℝ M] where
  /-- The `ℝ`-bilinear left scalar multiplication `𝕆 →ₗ[ℝ] M →ₗ[ℝ] M`. -/
  octSMulLeft : DivisionOctonionReal →ₗ[ℝ] M →ₗ[ℝ] M
  /-- Unitality `1 ▹ x = x`. -/
  octSMulLeft_one (x : M) : octSMulLeft 1 x = x
  /-- Left-associator alternativity `[p, q, x] = -[q, p, x]`. -/
  leftAssoc_swap (p q : DivisionOctonionReal) (x : M) :
    octSMulLeft (p * q) x - octSMulLeft p (octSMulLeft q x) =
      -(octSMulLeft (q * p) x - octSMulLeft q (octSMulLeft p x))

/-- Scoped right octonionic scalar multiplication `x ◃ p`. -/
scoped infixl:70 " ◃ " => RightOctModule.octSMulRight
/-- Scoped left octonionic scalar multiplication `p ▹ x`. -/
scoped infixr:70 " ▹ " => LeftOctModule.octSMulLeft

/-- The right module associator `[x, p, q] := (x ◃ p) ◃ q - x ◃ (p * q)`. -/
@[expose]
def rightAssoc {M : Type*} [AddCommGroup M] [Module ℝ M] [RightOctModule M]
    (x : M) (p q : DivisionOctonionReal) : M :=
  (x ◃ p) ◃ q - x ◃ (p * q)

/-- The left module associator `[p, q, x] := (p * q) ▹ x - p ▹ (q ▹ x)`. -/
@[expose]
def leftAssoc {M : Type*} [AddCommGroup M] [Module ℝ M] [LeftOctModule M]
    (p q : DivisionOctonionReal) (x : M) : M :=
  (p * q) ▹ x - p ▹ (q ▹ x)

/-- The middle bimodule associator `[p, x, q] := (p ▹ x) ◃ q - p ▹ (x ◃ q)`. -/
@[expose]
def midAssoc {M : Type*} [AddCommGroup M] [Module ℝ M] [RightOctModule M] [LeftOctModule M]
    (p : DivisionOctonionReal) (x : M) (q : DivisionOctonionReal) : M :=
  (p ▹ x) ◃ q - p ▹ (x ◃ q)

/-- An `𝕆`-bimodule (`251103Oselfadjoint.tex:323-329`): a right and left `𝕆`-module satisfying
`[p, q, x] = [q, x, p] = [x, p, q] = -[q, p, x]`. -/
class OctBimodule (M : Type*) [AddCommGroup M] [Module ℝ M]
    extends RightOctModule M, LeftOctModule M where
  /-- Compatibility `[p, q, x] = [q, x, p]`. -/
  leftAssoc_eq_midAssoc (p q : DivisionOctonionReal) (x : M) :
    leftAssoc p q x = midAssoc q x p
  /-- Compatibility `[q, x, p] = [x, p, q]`. -/
  midAssoc_eq_rightAssoc (q : DivisionOctonionReal) (x : M) (p : DivisionOctonionReal) :
    midAssoc q x p = rightAssoc x p q

/-- The regular `𝕆`-bimodule `Reg 𝕆` on `DivisionOctonionReal` (`251103Oselfadjoint.tex:331`). -/
noncomputable instance instOctBimoduleDivisionOctonionReal :
    OctBimodule DivisionOctonionReal where
  octSMulRight := LinearMap.mul ℝ DivisionOctonionReal
  octSMulRight_one := mul_one
  rightAssoc_swap x p q := by simpa [associator_apply] using associator_swap_right x q p
  octSMulLeft := LinearMap.mul ℝ DivisionOctonionReal
  octSMulLeft_one := one_mul
  leftAssoc_swap p q x := by simpa [associator_apply] using associator_swap_left q p x
  leftAssoc_eq_midAssoc p q x := by
    change p * q * x - p * (q * x) = q * x * p - q * (x * p)
    exact (associator_cycle_left p q x).symm
  midAssoc_eq_rightAssoc q x p := by
    change q * x * p - q * (x * p) = x * p * q - x * (p * q)
    exact (associator_cycle_left q x p).symm

@[simp]
theorem octSMulRight_oct_apply (x p : DivisionOctonionReal) : x ◃ p = x * p := by rfl

@[simp]
theorem octSMulLeft_oct_apply (p x : DivisionOctonionReal) : p ▹ x = p * x := by rfl

@[simp]
theorem rightAssoc_oct_apply (x p q : DivisionOctonionReal) :
    rightAssoc x p q = associator x p q := by rfl

@[simp]
theorem leftAssoc_oct_apply (p q x : DivisionOctonionReal) :
    leftAssoc p q x = associator p q x := by rfl

@[simp]
theorem midAssoc_oct_apply (p x q : DivisionOctonionReal) :
    midAssoc p x q = associator p x q := by rfl

section ModuleBasic

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

section RightOnly
variable [RightOctModule M]

@[simp]
theorem octSMulRight_one (x : M) : x ◃ (1 : DivisionOctonionReal) = x :=
  RightOctModule.octSMulRight_one x

theorem octSMulRight_zero_left (p : DivisionOctonionReal) : (0 : M) ◃ p = 0 := by simp

@[simp]
theorem octSMulRight_zero_right (x : M) : x ◃ (0 : DivisionOctonionReal) = 0 := by simp

theorem octSMulRight_add_left (x y : M) (p : DivisionOctonionReal) :
    (x + y) ◃ p = x ◃ p + y ◃ p := by simp

theorem octSMulRight_add_right (x : M) (p q : DivisionOctonionReal) :
    x ◃ (p + q) = x ◃ p + x ◃ q := by simp

theorem octSMulRight_sub_left (x y : M) (p : DivisionOctonionReal) :
    (x - y) ◃ p = x ◃ p - y ◃ p := by simp

theorem octSMulRight_sub_right (x : M) (p q : DivisionOctonionReal) :
    x ◃ (p - q) = x ◃ p - x ◃ q := by simp

theorem octSMulRight_neg_left (x : M) (p : DivisionOctonionReal) : (-x) ◃ p = -(x ◃ p) := by simp

@[simp]
theorem octSMulRight_neg_right (x : M) (p : DivisionOctonionReal) : x ◃ (-p) = -(x ◃ p) := by simp

theorem octSMulRight_smul_left (r : ℝ) (x : M) (p : DivisionOctonionReal) :
    (r • x) ◃ p = r • (x ◃ p) := by simp

theorem octSMulRight_smul_right (r : ℝ) (x : M) (p : DivisionOctonionReal) :
    x ◃ (r • p) = r • (x ◃ p) := by simp

theorem octSMulRight_smul_one (r : ℝ) (x : M) : x ◃ (r • (1 : DivisionOctonionReal)) = r • x := by
  rw [octSMulRight_smul_right, octSMulRight_one]

theorem rightAssoc_def (x : M) (p q : DivisionOctonionReal) :
    rightAssoc x p q = (x ◃ p) ◃ q - x ◃ (p * q) := by rfl

theorem rightAssoc_swap (x : M) (p q : DivisionOctonionReal) :
    rightAssoc x p q = -rightAssoc x q p :=
  RightOctModule.rightAssoc_swap x p q

@[simp]
theorem rightAssoc_self (x : M) (p : DivisionOctonionReal) : rightAssoc x p p = 0 := by
  have h := rightAssoc_swap x p p
  have h2 : (2 : ℝ) • rightAssoc x p p = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem octSMulRight_self (x : M) (p : DivisionOctonionReal) :
    (x ◃ p) ◃ p = x ◃ (p * p) :=
  sub_eq_zero.mp (rightAssoc_self x p)

@[simp]
theorem rightAssoc_one_left (x : M) (q : DivisionOctonionReal) : rightAssoc x 1 q = 0 := by
  simp [rightAssoc]

@[simp]
theorem rightAssoc_one_right (x : M) (p : DivisionOctonionReal) : rightAssoc x p 1 = 0 := by
  simp [rightAssoc]

@[simp]
theorem rightAssoc_star_right (x : M) (p : DivisionOctonionReal) :
    rightAssoc x p (star p) = 0 := by
  rw [star_eq_two_octRe_sub p, rightAssoc, octSMulRight_sub_right, mul_sub, octSMulRight_sub_right]
  simp [octSMulRight_self]

theorem octSMulRight_mul_star (x : M) (p : DivisionOctonionReal) :
    (x ◃ p) ◃ star p = ‖p‖ ^ 2 • x := by
  have h := sub_eq_zero.mp (rightAssoc_star_right x p)
  rw [h, CayleyDickson.self_mul_star, ← CayleyDickson.norm_sq_eq_normSq, octSMulRight_smul_one]

theorem octSMulRight_star_mul (x : M) (p : DivisionOctonionReal) :
    (x ◃ star p) ◃ p = ‖p‖ ^ 2 • x := by
  simpa using octSMulRight_mul_star x (star p)

theorem octSMulRight_inv_cancel (x : M) {p : DivisionOctonionReal} (hp : p ≠ 0) :
    (x ◃ p) ◃ p⁻¹ = x := by
  rw [CayleyDickson.inv_def, octSMulRight_smul_right, octSMulRight_mul_star,
    CayleyDickson.norm_sq_eq_normSq, inv_smul_smul₀ (CayleyDickson.normSq_ne_zero.mpr hp)]

theorem octSMulRight_inv_cancel' (x : M) {p : DivisionOctonionReal} (hp : p ≠ 0) :
    (x ◃ p⁻¹) ◃ p = x := by
  rw [CayleyDickson.inv_def, octSMulRight_smul_right, octSMulRight_smul_left,
    octSMulRight_star_mul, CayleyDickson.norm_sq_eq_normSq,
    inv_smul_smul₀ (CayleyDickson.normSq_ne_zero.mpr hp)]

end RightOnly

section LeftOnly
variable [LeftOctModule M]

@[simp]
theorem octSMulLeft_one (x : M) : (1 : DivisionOctonionReal) ▹ x = x :=
  LeftOctModule.octSMulLeft_one x

theorem octSMulLeft_zero_left (x : M) : (0 : DivisionOctonionReal) ▹ x = 0 := by simp

@[simp]
theorem octSMulLeft_zero_right (p : DivisionOctonionReal) : p ▹ (0 : M) = 0 := by simp

theorem octSMulLeft_add_left (p q : DivisionOctonionReal) (x : M) :
    (p + q) ▹ x = p ▹ x + q ▹ x := by simp

theorem octSMulLeft_add_right (p : DivisionOctonionReal) (x y : M) :
    p ▹ (x + y) = p ▹ x + p ▹ y := by simp

theorem octSMulLeft_sub_left (p q : DivisionOctonionReal) (x : M) :
    (p - q) ▹ x = p ▹ x - q ▹ x := by simp

theorem octSMulLeft_sub_right (p : DivisionOctonionReal) (x y : M) :
    p ▹ (x - y) = p ▹ x - p ▹ y := by simp

theorem octSMulLeft_neg_left (p : DivisionOctonionReal) (x : M) : (-p) ▹ x = -(p ▹ x) := by simp

@[simp]
theorem octSMulLeft_neg_right (p : DivisionOctonionReal) (x : M) : p ▹ (-x) = -(p ▹ x) := by simp

theorem octSMulLeft_smul_left (r : ℝ) (p : DivisionOctonionReal) (x : M) :
    (r • p) ▹ x = r • (p ▹ x) := by simp

theorem octSMulLeft_smul_right (r : ℝ) (p : DivisionOctonionReal) (x : M) :
    p ▹ (r • x) = r • (p ▹ x) := by simp

theorem octSMulLeft_smul_one (r : ℝ) (x : M) : (r • (1 : DivisionOctonionReal)) ▹ x = r • x := by
  rw [octSMulLeft_smul_left, octSMulLeft_one]

theorem leftAssoc_def (p q : DivisionOctonionReal) (x : M) :
    leftAssoc p q x = (p * q) ▹ x - p ▹ (q ▹ x) := by rfl

theorem leftAssoc_swap (p q : DivisionOctonionReal) (x : M) :
    leftAssoc p q x = -leftAssoc q p x :=
  LeftOctModule.leftAssoc_swap p q x

@[simp]
theorem leftAssoc_self (p : DivisionOctonionReal) (x : M) : leftAssoc p p x = 0 := by
  have h := leftAssoc_swap p p x
  have h2 : (2 : ℝ) • leftAssoc p p x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem octSMulLeft_self (p : DivisionOctonionReal) (x : M) :
    p ▹ (p ▹ x) = (p * p) ▹ x :=
  (sub_eq_zero.mp (leftAssoc_self p x)).symm

@[simp]
theorem leftAssoc_one_left (q : DivisionOctonionReal) (x : M) : leftAssoc 1 q x = 0 := by
  simp [leftAssoc]

@[simp]
theorem leftAssoc_one_right (p : DivisionOctonionReal) (x : M) : leftAssoc p 1 x = 0 := by
  simp [leftAssoc]

@[simp]
theorem leftAssoc_star_left (p : DivisionOctonionReal) (x : M) :
    leftAssoc (star p) p x = 0 := by
  rw [star_eq_two_octRe_sub p, leftAssoc, sub_mul, octSMulLeft_sub_left, octSMulLeft_sub_left]
  simp [octSMulLeft_self]

theorem octSMulLeft_star_mul (p : DivisionOctonionReal) (x : M) :
    star p ▹ (p ▹ x) = ‖p‖ ^ 2 • x := by
  have h := (sub_eq_zero.mp (leftAssoc_star_left p x)).symm
  rwa [CayleyDickson.star_mul_self, ← CayleyDickson.norm_sq_eq_normSq, octSMulLeft_smul_one] at h

theorem octSMulLeft_mul_star (p : DivisionOctonionReal) (x : M) :
    p ▹ (star p ▹ x) = ‖p‖ ^ 2 • x := by
  simpa using octSMulLeft_star_mul (star p) x

theorem octSMulLeft_inv_cancel {p : DivisionOctonionReal} (hp : p ≠ 0) (x : M) :
    p⁻¹ ▹ (p ▹ x) = x := by
  rw [CayleyDickson.inv_def, octSMulLeft_smul_left, octSMulLeft_star_mul,
    CayleyDickson.norm_sq_eq_normSq, inv_smul_smul₀ (CayleyDickson.normSq_ne_zero.mpr hp)]

theorem octSMulLeft_inv_cancel' {p : DivisionOctonionReal} (hp : p ≠ 0) (x : M) :
    p ▹ (p⁻¹ ▹ x) = x := by
  rw [CayleyDickson.inv_def, octSMulLeft_smul_left, octSMulLeft_smul_right, octSMulLeft_mul_star,
    CayleyDickson.norm_sq_eq_normSq, inv_smul_smul₀ (CayleyDickson.normSq_ne_zero.mpr hp)]

end LeftOnly

section BimoduleBasic
variable [OctBimodule M]

theorem midAssoc_def (p : DivisionOctonionReal) (x : M) (q : DivisionOctonionReal) :
    midAssoc p x q = (p ▹ x) ◃ q - p ▹ (x ◃ q) := by rfl

theorem leftAssoc_eq_rightAssoc (p q : DivisionOctonionReal) (x : M) :
    leftAssoc p q x = rightAssoc x p q :=
  (OctBimodule.leftAssoc_eq_midAssoc p q x).trans (OctBimodule.midAssoc_eq_rightAssoc q x p)

theorem midAssoc_eq_neg_leftAssoc (p : DivisionOctonionReal) (x : M) (q : DivisionOctonionReal) :
    midAssoc p x q = -leftAssoc p q x := by
  rw [← OctBimodule.leftAssoc_eq_midAssoc q p x, leftAssoc_swap]

@[simp]
theorem midAssoc_self (p : DivisionOctonionReal) (x : M) : midAssoc p x p = 0 := by
  rw [midAssoc_eq_neg_leftAssoc, leftAssoc_self, neg_zero]

theorem octBimodule_flex (p : DivisionOctonionReal) (x : M) : (p ▹ x) ◃ p = p ▹ (x ◃ p) :=
  sub_eq_zero.mp (midAssoc_self p x)

private theorem cocycle_lllm (a b c : DivisionOctonionReal) (x : M) :
    a ▹ leftAssoc b c x - leftAssoc (a * b) c x + leftAssoc a (b * c) x -
      leftAssoc a b (c ▹ x) + associator a b c ▹ x = 0 := by
  simp only [leftAssoc, associator_apply, octSMulLeft_sub_left, octSMulLeft_sub_right]
  abel

private theorem cocycle_llml (a b : DivisionOctonionReal) (x : M) (c : DivisionOctonionReal) :
    a ▹ midAssoc b x c - midAssoc (a * b) x c + midAssoc a (b ▹ x) c -
      leftAssoc a b (x ◃ c) + leftAssoc a b x ◃ c = 0 := by
  simp only [leftAssoc, midAssoc, octSMulLeft_sub_right, octSMulRight_sub_left]
  abel

private theorem cocycle_lmll (a : DivisionOctonionReal) (x : M) (b c : DivisionOctonionReal) :
    a ▹ rightAssoc x b c - rightAssoc (a ▹ x) b c + midAssoc a (x ◃ b) c -
      midAssoc a x (b * c) + midAssoc a x b ◃ c = 0 := by
  simp only [rightAssoc, midAssoc, octSMulLeft_sub_right, octSMulRight_sub_left]
  abel

private theorem cocycle_mlll (x : M) (a b c : DivisionOctonionReal) :
    rightAssoc (x ◃ a) b c - rightAssoc x (a * b) c + rightAssoc x a (b * c) -
      rightAssoc x a b ◃ c - x ◃ associator a b c = 0 := by
  simp only [rightAssoc, associator_apply, octSMulRight_sub_left, octSMulRight_sub_right]
  abel

private theorem kleinfeld_step (u v w : DivisionOctonionReal) (x : M) :
    (2 : ℝ) • leftAssoc u (v * w) x + leftAssoc w (u * v) x -
      leftAssoc u v (w ▹ x) + leftAssoc w u (v ▹ x) +
      leftAssoc v w (x ◃ u) - leftAssoc u v (x ◃ w) +
      (associator u v w ▹ x - x ◃ associator u v w) = 0 := by
  have h1 := cocycle_lllm u v w x
  have h2 := cocycle_llml u v x w
  have h3 := cocycle_mlll x u v w
  simp only [midAssoc_eq_neg_leftAssoc, ← leftAssoc_eq_rightAssoc] at h2 h3
  rw [leftAssoc_swap u w (v ▹ x)] at h2
  rw [leftAssoc_swap (u * v) w x] at h3
  have hc := congr_arg₂ (· + ·) (congr_arg₂ (· + ·) h1 h2) h3
  rw [add_zero, add_zero] at hc
  refine Eq.trans ?_ hc
  simp only [octSMulLeft_neg_right, two_smul]
  abel

/-- Kleinfeld cyclic associator-commutator identity in any `𝕆`-bimodule `M`:
`[a, b * c, x] + [b, c * a, x] + [c, a * b, x] = x ◃ [a, b, c] - [a, b, c] ▹ x`. -/
theorem kleinfeld_octBimodule (a b c : DivisionOctonionReal) (x : M) :
    leftAssoc a (b * c) x + leftAssoc b (c * a) x + leftAssoc c (a * b) x =
      x ◃ associator a b c - associator a b c ▹ x := by
  have s1 := kleinfeld_step a b c x
  have s2 := kleinfeld_step b c a x
  have s3 := kleinfeld_step c a b x
  rw [associator_cycle_left a b c] at s2
  rw [associator_cycle_right a b c] at s3
  have h3 : (3 : ℝ) • (leftAssoc a (b * c) x + leftAssoc b (c * a) x + leftAssoc c (a * b) x -
      (x ◃ associator a b c - associator a b c ▹ x)) = 0 := by
    have hc := congr_arg₂ (· + ·) (congr_arg₂ (· + ·) s1 s2) s3
    rw [add_zero, add_zero] at hc
    refine Eq.trans ?_ hc
    have h3s : (3 : ℝ) = (2 : ℝ) + 1 := by norm_num
    rw [h3s, add_smul, one_smul]
    simp only [two_smul]
    abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num))

end BimoduleBasic

end ModuleBasic

end Papers.arxiv_2512_04707
