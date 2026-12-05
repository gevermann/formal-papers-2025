module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Anand, Dinesh Valluri, Jack Davis,
   Shohini Ghose, "Quantum recurrences and the arithmetic of Floquet dynamics", arXiv:2508.09933
   (v3), https://arxiv.org/abs/2508.09933, DOI: https://doi.org/10.22331/q-2026-04-20-2074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.FieldTheory.GaloisGroups.Degree

/-!
# Core Definitions for Arithmetic of Floquet Recurrences

Core definitions and foundational API for the formalization of *Quantum recurrences and the
arithmetic of Floquet dynamics* (`arXiv:2508.09933v3`).

## Main declarations

* `IsQuasiPeriodicWith`, `IsQuasiPeriodic`, `HasQuasiPeriod`, `quasiPeriod`: exact matrix
  quasi-periodicity (`U ^ n = τ • 1` with `0 < n` and `τ ∈ unitary ℂ`) and minimal period.
* `HasEntriesIn`, `toSubfieldMatrix`, `charPolyOver`, `splittingFieldOver`: entrywise
  containment of a complex matrix in a subfield `K : IntermediateField ℚ ℂ`, its characteristic
  polynomial over `K`, and its splitting field inside `ℂ`.
* `splittingFieldOver_finrank_dvd_factorial`: `[L : K] ∣ d!` for the splitting field `L` of the
  characteristic polynomial of a `d × d` matrix over `K`.
* `totientDivisorSet`: finite candidate set `{n ∈ [1, 2 * B ^ 2] | n.totient ∣ B}`.

## Source correspondence

* `main.tex` lines 166–176, 232–259, and 300–302 (Section 2 and Subsection 3.1).
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2508_09933

/-! ### Matrix Quasi-Periodicity -/

section QuasiPeriodic

/-- A `d × d` complex matrix `U` is *quasi-periodic with period candidate `n` and global phase `τ`*
when `0 < n`, `τ` lies in the unit circle `unitary ℂ`, and `U ^ n = τ • 1`. -/
def IsQuasiPeriodicWith {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (τ : ℂ) : Prop :=
  0 < n ∧ τ ∈ unitary ℂ ∧ U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ)

theorem isQuasiPeriodicWith_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (τ : ℂ) :
    IsQuasiPeriodicWith U n τ =
      (0 < n ∧ τ ∈ unitary ℂ ∧ U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rfl

@[simp]
theorem isQuasiPeriodicWith_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} {n : ℕ} {τ : ℂ} :
    IsQuasiPeriodicWith U n τ ↔
      0 < n ∧ τ ∈ unitary ℂ ∧ U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rfl

/-- A complex scalar `τ` lies in `unitary ℂ` if and only if `‖τ‖ = 1`. -/
theorem mem_unitary_complex_iff_norm {τ : ℂ} : τ ∈ unitary ℂ ↔ ‖τ‖ = 1 := by
  rw [Unitary.mem_iff, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_eq_one, sq_eq_one_iff]
  exact ⟨fun h ↦ h.1.resolve_right (by linarith [norm_nonneg τ]), fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩

/-- A complex scalar `τ` lies in `unitary ℂ` if and only if `τ = Complex.exp (θ * Complex.I)` for
some real phase `θ`. -/
theorem mem_unitary_complex_iff_exists_exp {τ : ℂ} :
    τ ∈ unitary ℂ ↔ ∃ θ : ℝ, τ = Complex.exp (θ * Complex.I) := by
  rw [mem_unitary_complex_iff_norm]
  constructor
  · intro h
    refine ⟨Complex.arg τ, ?_⟩
    have hnorm : ((‖τ‖ : ℝ) : ℂ) = 1 := by simp [h]
    calc τ = ‖τ‖ * Complex.exp (Complex.arg τ * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I τ).symm
      _ = Complex.exp (Complex.arg τ * Complex.I) := by rw [hnorm, one_mul]
  · rintro ⟨θ, rfl⟩
    exact Complex.norm_exp_ofReal_mul_I θ

/-- A `d × d` complex matrix `U` is *quasi-periodic* (referred to simply as *periodic* in the
source paper) if `U ^ n = τ • 1` for some `0 < n` and unit-modulus phase `τ`. -/
def IsQuasiPeriodic {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ n τ, IsQuasiPeriodicWith U n τ

theorem isQuasiPeriodic_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    IsQuasiPeriodic U = (∃ n τ, IsQuasiPeriodicWith U n τ) := by
  rfl

theorem isQuasiPeriodic_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} :
    IsQuasiPeriodic U ↔ ∃ n τ, IsQuasiPeriodicWith U n τ := by
  rfl

/-- `HasQuasiPeriod U n` holds when `n` is the smallest positive integer for which `U ^ n = τ • 1`
for some unit-modulus scalar `τ`. -/
def HasQuasiPeriod {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : Prop :=
  (∃ τ, IsQuasiPeriodicWith U n τ) ∧ ∀ m, 0 < m → m < n → ¬ ∃ τ, IsQuasiPeriodicWith U m τ

theorem hasQuasiPeriod_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    HasQuasiPeriod U n =
      ((∃ τ, IsQuasiPeriodicWith U n τ) ∧
        ∀ m, 0 < m → m < n → ¬ ∃ τ, IsQuasiPeriodicWith U m τ) := by
  rfl

theorem hasQuasiPeriod_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} {n : ℕ} :
    HasQuasiPeriod U n ↔
      (∃ τ, IsQuasiPeriodicWith U n τ) ∧
        ∀ m, 0 < m → m < n → ¬ ∃ τ, IsQuasiPeriodicWith U m τ := by
  rfl

theorem HasQuasiPeriod.pos {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} {n : ℕ}
    (h : HasQuasiPeriod U n) : 0 < n :=
  let ⟨_, hτ⟩ := h.1
  hτ.1

theorem HasQuasiPeriod.isQuasiPeriodic {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} {n : ℕ}
    (h : HasQuasiPeriod U n) : IsQuasiPeriodic U :=
  ⟨n, h.1⟩

theorem HasQuasiPeriod.unique {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} {n m : ℕ}
    (hn : HasQuasiPeriod U n) (hm : HasQuasiPeriod U m) : n = m := by
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · exact absurd hn.1 (hm.2 n hn.pos hnm)
  · rfl
  · exact absurd hm.1 (hn.2 m hm.pos hmn)

/-- The minimal quasi-period of `U`, returning `0` when `U` is not quasi-periodic. -/
def quasiPeriod {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : ℕ := by
  classical
  exact if h : ∃ n, ∃ τ, IsQuasiPeriodicWith U n τ then Nat.find h else 0

theorem quasiPeriod_eq_zero_of_not_isQuasiPeriodic {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (h : ¬ IsQuasiPeriodic U) : quasiPeriod U = 0 := by
  classical
  have hnot : ¬ ∃ n, ∃ τ, IsQuasiPeriodicWith U n τ := h
  unfold quasiPeriod
  exact dite_eq_right_of_eq_false (eq_false hnot)

theorem hasQuasiPeriod_quasiPeriod {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (h : IsQuasiPeriodic U) : HasQuasiPeriod U (quasiPeriod U) := by
  classical
  have hex : ∃ n, ∃ τ, IsQuasiPeriodicWith U n τ := h
  unfold quasiPeriod
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact ⟨Nat.find_spec hex, fun m _ hlt ↦ Nat.find_min hex hlt⟩

theorem HasQuasiPeriod.eq_quasiPeriod {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} {n : ℕ}
    (h : HasQuasiPeriod U n) : n = quasiPeriod U :=
  h.unique (hasQuasiPeriod_quasiPeriod h.isQuasiPeriodic)

/-- For a unitary matrix in positive dimension, `U ^ n = τ • 1` forces `τ ∈ unitary ℂ`. -/
theorem mem_unitary_of_unitaryGroup_pow_eq_smul {d : ℕ} [NeZero d]
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {n : ℕ} {τ : ℂ} (hpow : U ^ n = τ • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    τ ∈ unitary ℂ := by
  have hUn : U ^ n ∈ Matrix.unitaryGroup (Fin d) ℂ := Submonoid.pow_mem _ hU n
  rw [hpow, Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, smul_smul] at hUn
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M 0 0) hUn
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  rw [Unitary.mem_iff, mul_comm, hentry, and_self]

end QuasiPeriodic

/-! ### Matrices Over Subfields of `ℂ` and Splitting Fields -/

section SubfieldMatrices

/-- A complex matrix `U` *has entries in* an intermediate field `K : IntermediateField ℚ ℂ`
if `U i j ∈ K` for all indices `i, j`. -/
def HasEntriesIn {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j, U i j ∈ K

theorem hasEntriesIn_def {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    HasEntriesIn K U = (∀ i j, U i j ∈ K) := by
  rfl

@[simp]
theorem hasEntriesIn_iff {d : ℕ} {K : IntermediateField ℚ ℂ} {U : Matrix (Fin d) (Fin d) ℂ} :
    HasEntriesIn K U ↔ ∀ i j, U i j ∈ K := by
  rfl

/-- View a complex matrix `U` with entries in `K : IntermediateField ℚ ℂ` as a `K`-matrix. -/
def toSubfieldMatrix {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ ⟨U i j, hasEntriesIn_iff.mp hU i j⟩

theorem toSubfieldMatrix_def {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) :
    toSubfieldMatrix K U hU = Matrix.of fun i j ↦ ⟨U i j, hasEntriesIn_iff.mp hU i j⟩ := by
  rfl

@[simp]
theorem toSubfieldMatrix_apply {d : ℕ} (K : IntermediateField ℚ ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : HasEntriesIn K U) (i j : Fin d) :
    ((toSubfieldMatrix K U hU i j : K) : ℂ) = U i j := by
  rfl

@[simp]
theorem map_toSubfieldMatrix {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) :
    (toSubfieldMatrix K U hU).map (algebraMap K ℂ) = U := by
  ext i j
  simp

/-- The characteristic polynomial of `U` viewed over `K : IntermediateField ℚ ℂ`. -/
def charPolyOver {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) : K[X] :=
  (toSubfieldMatrix K U hU).charpoly

theorem charPolyOver_def {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) :
    charPolyOver K U hU = (toSubfieldMatrix K U hU).charpoly := by
  rfl

@[simp]
theorem map_charPolyOver {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) :
    (charPolyOver K U hU).map (algebraMap K ℂ) = U.charpoly := by
  rw [charPolyOver_def, ← Matrix.charpoly_map, map_toSubfieldMatrix]

theorem charPolyOver_monic {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) : (charPolyOver K U hU).Monic :=
  Matrix.charpoly_monic _

theorem charPolyOver_ne_zero {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) : charPolyOver K U hU ≠ 0 :=
  (charPolyOver_monic K U hU).ne_zero

theorem charPolyOver_natDegree {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) : (charPolyOver K U hU).natDegree = d := by
  simp [charPolyOver_def]

/-- The splitting field of the characteristic polynomial of `U` over `K` inside `ℂ`. -/
def splittingFieldOver {d : ℕ} (K : IntermediateField ℚ ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : HasEntriesIn K U) : IntermediateField K ℂ :=
  IntermediateField.adjoin K ((charPolyOver K U hU).rootSet ℂ)

theorem splittingFieldOver_def {d : ℕ} (K : IntermediateField ℚ ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : HasEntriesIn K U) :
    splittingFieldOver K U hU = IntermediateField.adjoin K ((charPolyOver K U hU).rootSet ℂ) := by
  rfl

theorem isSplittingField_splittingFieldOver {d : ℕ} (K : IntermediateField ℚ ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : HasEntriesIn K U) :
    Polynomial.IsSplittingField K (splittingFieldOver K U hU) (charPolyOver K U hU) := by
  rw [splittingFieldOver_def]
  exact IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((charPolyOver K U hU).map (algebraMap K ℂ)))

/-- Over a characteristic-zero field `K`, the degree `[L : K]` of any splitting field `L` of
`p : K[X]` divides `(p.natDegree)!`. -/
theorem isSplittingField_finrank_dvd_factorial {K L : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] (p : K[X]) [hp : Polynomial.IsSplittingField K L p] :
    Module.finrank K L ∣ p.natDegree.factorial := by
  have : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L p
  have : Normal K L := Normal.of_isSplittingField p
  have : IsGalois K L := ⟨⟩
  let e : L ≃ₐ[K] p.SplittingField := Polynomial.IsSplittingField.algEquiv L p
  have : Normal K p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois K p.SplittingField := ⟨⟩
  have hcard : Module.finrank K p.SplittingField = Nat.card p.Gal :=
    (IsGalois.card_aut_eq_finrank K p.SplittingField).symm
  rw [e.toLinearEquiv.finrank_eq, hcard]
  exact Polynomial.natCard_gal_dvd_factorial_natDegree p

/-- The degree `[L : K]` of the splitting field `L` of `charPolyOver K U hU` divides `d!`. -/
theorem splittingFieldOver_finrank_dvd_factorial {d : ℕ} (K : IntermediateField ℚ ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : HasEntriesIn K U) :
    Module.finrank K (splittingFieldOver K U hU) ∣ d.factorial := by
  have : Polynomial.IsSplittingField K (splittingFieldOver K U hU) (charPolyOver K U hU) :=
    isSplittingField_splittingFieldOver K U hU
  simpa [charPolyOver_natDegree K U hU] using
    isSplittingField_finrank_dvd_factorial (K := K) (L := splittingFieldOver K U hU)
      (charPolyOver K U hU)

end SubfieldMatrices

/-! ### Candidate Period Set -/

section CandidateSet

/-- Finite candidate set `{n ∈ [1, 2 * B ^ 2] | n.totient ∣ B}` for `B : ℕ`. -/
def totientDivisorSet (B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * B ^ 2)).filter (fun n ↦ n.totient ∣ B)

theorem totientDivisorSet_def (B : ℕ) :
    totientDivisorSet B = (Finset.Icc 1 (2 * B ^ 2)).filter (fun n ↦ n.totient ∣ B) := by
  rfl

@[simp]
theorem mem_totientDivisorSet_iff_le {B n : ℕ} :
    n ∈ totientDivisorSet B ↔ 1 ≤ n ∧ n ≤ 2 * B ^ 2 ∧ n.totient ∣ B := by
  simp [totientDivisorSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

end CandidateSet

end Papers.arxiv_2508_09933

end
