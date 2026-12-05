module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhigang Jia, Meiyue Shao, Yanjun Shao, "On
   Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
   Problem", arXiv:2511.02232, https://arxiv.org/abs/2511.02232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs

import PaperLib.RingTheory.Nilpotent.UpperTriangular
import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Quaternion Schur Decomposition, Right Spectrum of Triangular Matrices, and QR Sweep Foundations

This module formalizes the foundational quaternion right eigenvalue and Schur decomposition theory
reviewed in Section 2 of Jia, Shao, and Shao (`arXiv:2511.02232`) under standard Lean axioms.

Over Hamilton's division ring $\mathbb{H}$ (`ℍ[ℝ]`), right eigenvalues are closed under
unit-quaternion similarity $\eta = \overline{\omega}\,\xi\,\omega$ ($\|\omega\| = 1$), and each
similarity class $\llbracket \xi \rrbracket$ intersects the closed upper half-plane
$\mathbb{C}_+ = \{z \in \mathbb{C} \mid \mathrm{Im}(z) \ge 0\}$ in a unique standardized
representative $\xi_c$. Every square quaternion matrix $A \in \mathbb{H}^{n \times n}$ admits a
unitary **quaternion Schur decomposition** $A = U T U^{\mathsf{H}}$ where $U$ is quaternionic
unitary and $T$ is upper triangular with diagonal entries in $\mathbb{C}_+$; moreover, the diagonal
entries of $T$ can take any prescribed permutation ordering, and the right spectrum of any
upper-triangular quaternion matrix consists precisely of the quaternion similarity classes of its
diagonal entries. Finally, we establish the structural algebraic steps underlying the quaternion QR
algorithm: unitary reduction to upper Hessenberg form (preserving the first standard basis vector),
diagonal unitary standardization of upper-triangular matrices, real-shift polynomial commutation and
unitary equivariance, QR sweep unitary similarity updates, and upper Hessenberg preservation under
invertible single real-shift QR steps.

## Main declarations

* `Papers.arxiv_2511_02232.IsUnitQuatSimilar`,
  `Papers.arxiv_2511_02232.isUnitQuatSimilar_iff_isQuatSimilar`,
  `Papers.arxiv_2511_02232.IsStandardComplex`,
  `Papers.arxiv_2511_02232.isStandardComplex_iff_coords`,
  `Papers.arxiv_2511_02232.existsUnique_isStandardComplex_of_isUnitQuatSimilar`,
  `Papers.arxiv_2511_02232.existsUnique_isStandardComplex_mem_rightEigenvalues_of_mem`:
  unit-quaternion similarity, standard upper-half-plane complex scalars in $\mathbb{C}_+$, unique
  standardization of similarity classes, and right-eigenvalue standardization.
* `Papers.arxiv_2511_02232.IsQuatSchurForm`,
  `Papers.arxiv_2511_02232.exists_diag_unitary_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.charpoly_quatToComplex_of_isQuatSchurForm`,
  `Papers.arxiv_2511_02232.mem_rightEigenvalues_of_isQuatSchurForm_iff`,
  `Papers.arxiv_2511_02232.mem_rightEigenvalues_of_isUpperTriangular_iff`:
  the quaternion Schur form predicate, principal submatrix closures, diagonal unitary
  standardization, complex-adjoint characteristic polynomial factorization, and right-spectrum
  characterizations for Schur and general upper-triangular quaternion matrices.
* `Papers.arxiv_2511_02232.exists_quatSchurForm`,
  `Papers.arxiv_2511_02232.exists_quatSchurForm_conjTranspose_mul`,
  `Papers.arxiv_2511_02232.isRightEigenpair_unitary_conj_iff`,
  `Papers.arxiv_2511_02232.exists_quatSchurForm_perm_diag`:
  Brenner's quaternion Schur decomposition theorem, unitary eigenpair transfer between $T$ and
  $A = U T U^{\mathsf{H}}$, and existence of a quaternion Schur form with arbitrarily permuted
  diagonal entries.
* `Papers.arxiv_2511_02232.exists_quatUpperHessenberg_fixing_zero`,
  `Papers.arxiv_2511_02232.exists_quatUpperHessenberg`,
  `Papers.arxiv_2511_02232.aeval_mul_comm`,
  `Papers.arxiv_2511_02232.conjTranspose_mul_aeval_mul`,
  `Papers.arxiv_2511_02232.qrSweep_similarity_invariants`,
  `Papers.arxiv_2511_02232.isUpperHessenberg_qrSweep_of_real_shift`:
  unitary upper Hessenberg reduction and implicit real-shift QR sweep algebraic invariants, plus
  `Papers.arxiv_2511_02232.exists_nonHermitian_fin_two_isQuatSchurForm` witnessing non-vacuity on
  a concrete non-Hermitian $2 \times 2$ quaternion matrix.

## Source correspondence

* `allinone.tex`, Section 2 (`\label{sec:preliminary}`,
  lines 231–309):
  - Lines 237–256 (unit-quaternion similarity $\eta = \overline{\omega}\xi\omega$, unique
    representative $\xi_c \in \llbracket \xi \rrbracket \cap \mathbb{C}_+$ citing Zhang 1997,
    Lemma 2.1, and right-eigenvalue standardization):
    `IsUnitQuatSimilar`, `isUnitQuatSimilar_iff_isQuatSimilar`, `IsStandardComplex`,
    `isStandardComplex_iff_coords`, `existsUnique_isStandardComplex_of_isUnitQuatSimilar`,
    `mem_rightEigenvalues_of_isUnitQuatSimilar`, `stdUpperHalfRep_mem_rightEigenvalues`,
    `existsUnique_isStandardComplex_mem_rightEigenvalues_of_mem`.
  - Lines 258–266, `\label{eq:schur_form}` (quaternion Schur decomposition $A = U T U^{\mathsf{H}}$
    with diagonal in $\mathbb{C}_+$ citing Brenner 1951, and upper-triangular right spectrum):
    `IsQuatSchurForm`, `mem_rightEigenvalues_of_isUpperTriangular_iff`,
    `mem_rightEigenvalues_of_isQuatSchurForm_iff`, `exists_quatSchurForm`,
    `exists_quatSchurForm_conjTranspose_mul`.
  - Lines 271–292, `\label{alg:quaternion_schur}` (Algorithm 1: Step 1 unitary Hessenberg reduction,
    Steps 3–5 real-shift polynomial QR sweep updates and Hessenberg preservation, Step 7 diagonal
    standardization):
    `exists_quatUpperHessenberg_fixing_zero`, `exists_quatUpperHessenberg`,
    `aeval_mul_comm`, `conjTranspose_mul_aeval_mul`, `aeval_qrSweep_eq_mul_swap`,
    `qrSweep_similarity_invariants`, `isUpperHessenberg_qrSweep_of_real_shift`,
    `exists_diag_unitary_isQuatSchurForm`.
  - Lines 294–309 (eigenvector transfer from Schur form and arbitrary diagonal ordering by
    induction):
    `isRightEigenpair_unitary_conj_iff`, `exists_quatSchurForm_of_charpoly_eq`,
    `exists_quatSchurForm_perm_diag`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix Polynomial

namespace Papers.arxiv_2511_02232

/-! ### 1. Unit-quaternion similarity and standardized complex representatives -/

/-- Unit-quaternion similarity on `ℍ[ℝ]`: two quaternions `ξ` and `η` are similar via a unit
quaternion if `η = star ω * ξ * ω` for some `ω : ℍ[ℝ]` with `‖ω‖ = 1`. -/
def IsUnitQuatSimilar (ξ η : ℍ[ℝ]) : Prop :=
  ∃ ω : ℍ[ℝ], ‖ω‖ = 1 ∧ η = star ω * ξ * ω

/-- Defining formula for `IsUnitQuatSimilar`. -/
theorem isUnitQuatSimilar_def (ξ η : ℍ[ℝ]) :
    IsUnitQuatSimilar ξ η = (∃ ω : ℍ[ℝ], ‖ω‖ = 1 ∧ η = star ω * ξ * ω) := by
  rfl

/-- Unfolding equivalence for `IsUnitQuatSimilar`. -/
@[simp, grind =]
theorem isUnitQuatSimilar_iff (ξ η : ℍ[ℝ]) :
    IsUnitQuatSimilar ξ η ↔ ∃ ω : ℍ[ℝ], ‖ω‖ = 1 ∧ η = star ω * ξ * ω := by
  rfl

private theorem star_mul_self_of_norm_eq_one {ω : ℍ[ℝ]} (hω : ‖ω‖ = 1) : star ω * ω = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hω, mul_one,
    Quaternion.coe_one]

private theorem self_mul_star_of_norm_eq_one {ω : ℍ[ℝ]} (hω : ‖ω‖ = 1) : ω * star ω = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hω, mul_one,
    Quaternion.coe_one]

private theorem inv_eq_star_of_norm_eq_one {ω : ℍ[ℝ]} (hω : ‖ω‖ = 1) : ω⁻¹ = star ω :=
  inv_eq_of_mul_eq_one_left (star_mul_self_of_norm_eq_one hω)

/-- Unit-quaternion similarity `η = star ω * ξ * ω` (`‖ω‖ = 1`) coincides with general nonzero
quaternion similarity `Quaternion.IsQuatSimilar ξ η` (`η = u⁻¹ * ξ * u`, `u ≠ 0`). -/
theorem isUnitQuatSimilar_iff_isQuatSimilar (ξ η : ℍ[ℝ]) :
    IsUnitQuatSimilar ξ η ↔ Quaternion.IsQuatSimilar ξ η := by
  rw [isUnitQuatSimilar_iff, Quaternion.isQuatSimilar_iff]
  refine ⟨fun ⟨ω, hω, hη⟩ ↦ ?_, fun ⟨u, hu, hη⟩ ↦ ?_⟩
  · have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    exact ⟨ω, hω0, by rwa [inv_eq_star_of_norm_eq_one hω]⟩
  · have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnu : ‖u‖ ≠ 0 := hnu_pos.ne'
    let ω : ℍ[ℝ] := (‖u‖⁻¹ : ℝ) • u
    have hω_norm : ‖ω‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnu_pos, inv_mul_cancel₀ hnu]
    refine ⟨ω, hω_norm, ?_⟩
    have hstar : star ω = (‖u‖⁻¹ : ℝ) • star u := by
      simp [ω]
    have hinv : u⁻¹ = (‖u‖⁻¹ * ‖u‖⁻¹ : ℝ) • star u := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, mul_inv]
    rw [hη, hinv, hstar]
    simp only [ω, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Unit-quaternion similarity is reflexive. -/
@[refl]
theorem IsUnitQuatSimilar.refl (ξ : ℍ[ℝ]) : IsUnitQuatSimilar ξ ξ :=
  ⟨1, norm_one, by simp⟩

/-- Unit-quaternion similarity is symmetric. -/
@[symm]
theorem IsUnitQuatSimilar.symm {ξ η : ℍ[ℝ]} (h : IsUnitQuatSimilar ξ η) :
    IsUnitQuatSimilar η ξ := by
  obtain ⟨ω, hω, rfl⟩ := h
  refine ⟨star ω, by simpa using hω, ?_⟩
  calc
    ξ = (ω * star ω) * ξ * (ω * star ω) := by
      rw [self_mul_star_of_norm_eq_one hω, one_mul, mul_one]
    _ = star (star ω) * (star ω * ξ * ω) * star ω := by simp [mul_assoc]

/-- Unit-quaternion similarity is transitive. -/
@[trans]
theorem IsUnitQuatSimilar.trans {ξ η ζ : ℍ[ℝ]}
    (h₁ : IsUnitQuatSimilar ξ η) (h₂ : IsUnitQuatSimilar η ζ) : IsUnitQuatSimilar ξ ζ := by
  obtain ⟨ω₁, hω₁, rfl⟩ := h₁
  obtain ⟨ω₂, hω₂, rfl⟩ := h₂
  refine ⟨ω₁ * ω₂, by rw [norm_mul, hω₁, hω₂, mul_one], ?_⟩
  simp [star_mul, mul_assoc]

/-- `IsUnitQuatSimilar` is an equivalence relation on `ℍ[ℝ]`. -/
theorem isUnitQuatSimilar_equivalence : Equivalence IsUnitQuatSimilar :=
  ⟨IsUnitQuatSimilar.refl, IsUnitQuatSimilar.symm, IsUnitQuatSimilar.trans⟩

/-- Equivalence relation typeclass instance for `IsUnitQuatSimilar`. -/
instance instIsEquivIsUnitQuatSimilar : IsEquiv ℍ[ℝ] IsUnitQuatSimilar where
  refl := IsUnitQuatSimilar.refl
  trans _ _ _ := IsUnitQuatSimilar.trans
  symm _ _ := IsUnitQuatSimilar.symm

/-- A quaternion `q : ℍ[ℝ]` lies in the standard closed upper half-plane `ℂ₊` if `q = (z : ℍ[ℝ])`
for some complex number `z : ℂ` with `0 ≤ z.im`. -/
def IsStandardComplex (q : ℍ[ℝ]) : Prop :=
  ∃ z : ℂ, 0 ≤ z.im ∧ q = (z : ℍ[ℝ])

/-- Defining formula for `IsStandardComplex`. -/
theorem isStandardComplex_def (q : ℍ[ℝ]) :
    IsStandardComplex q = (∃ z : ℂ, 0 ≤ z.im ∧ q = (z : ℍ[ℝ])) := by
  rfl

/-- Unfolding equivalence for `IsStandardComplex`. -/
@[simp, grind =]
theorem isStandardComplex_iff (q : ℍ[ℝ]) :
    IsStandardComplex q ↔ ∃ z : ℂ, 0 ≤ z.im ∧ q = (z : ℍ[ℝ]) := by
  rfl

/-- Coordinate characterization of `IsStandardComplex`: a quaternion lies in `ℂ₊` if and only if
`0 ≤ q.imI`, `q.imJ = 0`, and `q.imK = 0`. -/
theorem isStandardComplex_iff_coords (q : ℍ[ℝ]) :
    IsStandardComplex q ↔ 0 ≤ q.imI ∧ q.imJ = 0 ∧ q.imK = 0 := by
  refine ⟨fun ⟨z, hz, hq⟩ ↦ ?_, fun ⟨hi, hj, hk⟩ ↦ ?_⟩
  · subst hq
    exact ⟨hz, rfl, rfl⟩
  · refine ⟨⟨q.re, q.imI⟩, hi, ?_⟩
    ext <;> simp [hj, hk]

/-- An embedded complex number `(z : ℍ[ℝ])` satisfies `IsStandardComplex` if and only if
`0 ≤ z.im`. -/
theorem isStandardComplex_coeComplex_iff {z : ℂ} :
    IsStandardComplex (z : ℍ[ℝ]) ↔ 0 ≤ z.im := by
  rw [isStandardComplex_iff_coords]
  simp

/-- Every embedded real scalar `(r : ℍ[ℝ])` satisfies `IsStandardComplex`. -/
theorem isStandardComplex_coeReal (r : ℝ) : IsStandardComplex (r : ℍ[ℝ]) := by
  rw [isStandardComplex_iff_coords]
  simp

/-- `0 : ℍ[ℝ]` lies in the standard upper half-plane `ℂ₊`. -/
theorem isStandardComplex_zero : IsStandardComplex (0 : ℍ[ℝ]) := by
  simpa using isStandardComplex_coeReal 0

/-- `1 : ℍ[ℝ]` lies in the standard upper half-plane `ℂ₊`. -/
theorem isStandardComplex_one : IsStandardComplex (1 : ℍ[ℝ]) := by
  simpa using isStandardComplex_coeReal 1

/-- If `IsStandardComplex q`, the imaginary part of `Quaternion.cFst q` is nonnegative. -/
theorem im_cFst_nonneg_of_isStandardComplex {q : ℍ[ℝ]} (hq : IsStandardComplex q) :
    0 ≤ (Quaternion.cFst q).im := by
  rw [Quaternion.cFst_im]
  exact ((isStandardComplex_iff_coords q).mp hq).1

/-- If `IsStandardComplex q`, the second right complex component `Quaternion.cSnd q` vanishes. -/
theorem cSnd_of_isStandardComplex {q : ℍ[ℝ]} (hq : IsStandardComplex q) :
    Quaternion.cSnd q = 0 := by
  obtain ⟨_, hj, hk⟩ := (isStandardComplex_iff_coords q).mp hq
  apply Complex.ext <;> simp [hj, hk]

/-- If `IsStandardComplex q`, `q` is recovered by coercing `Quaternion.cFst q` to `ℍ[ℝ]`. -/
theorem coeComplex_cFst_of_isStandardComplex {q : ℍ[ℝ]} (hq : IsStandardComplex q) :
    ((Quaternion.cFst q : ℂ) : ℍ[ℝ]) = q := by
  obtain ⟨_, hj, hk⟩ := (isStandardComplex_iff_coords q).mp hq
  ext <;> simp [hj, hk]

/-- If `IsStandardComplex q`, its first right complex component `Quaternion.cFst q` agrees with
its canonical upper-half-plane representative `Quaternion.stdUpperHalfRep q`. -/
theorem cFst_of_isStandardComplex {q : ℍ[ℝ]} (hq : IsStandardComplex q) :
    Quaternion.cFst q = Quaternion.stdUpperHalfRep q := by
  obtain ⟨hi, hj, hk⟩ := (isStandardComplex_iff_coords q).mp hq
  apply Complex.ext
  · simp
  · simp [Quaternion.im_stdUpperHalfRep, hj, hk, Real.sqrt_sq hi]

/-- If `IsStandardComplex q`, its standardized representative
`(Quaternion.stdUpperHalfRep q : ℍ[ℝ])` equals `q` itself. -/
theorem stdUpperHalfRep_of_isStandardComplex {q : ℍ[ℝ]} (hq : IsStandardComplex q) :
    (Quaternion.stdUpperHalfRep q : ℍ[ℝ]) = q := by
  rw [← cFst_of_isStandardComplex hq, coeComplex_cFst_of_isStandardComplex hq]

/-- For every quaternion `q : ℍ[ℝ]`, `(Quaternion.stdUpperHalfRep q : ℍ[ℝ])` satisfies
`IsStandardComplex`. -/
theorem isStandardComplex_stdUpperHalfRep (q : ℍ[ℝ]) :
    IsStandardComplex (Quaternion.stdUpperHalfRep q : ℍ[ℝ]) :=
  ⟨Quaternion.stdUpperHalfRep q, Quaternion.im_stdUpperHalfRep_nonneg q, rfl⟩

/-- Every quaternion `ξ : ℍ[ℝ]` is unit-quaternion similar to its standardized representative
`(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ])`. -/
theorem isUnitQuatSimilar_stdUpperHalfRep (ξ : ℍ[ℝ]) :
    IsUnitQuatSimilar ξ (Quaternion.stdUpperHalfRep ξ : ℍ[ℝ]) :=
  (isUnitQuatSimilar_iff_isQuatSimilar ξ _).mpr
    (Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep ξ)

/-- Any element `η` in the unit-quaternion similarity class of `ξ` that lies in `ℂ₊` equals
`(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ])`. -/
theorem eq_stdUpperHalfRep_of_isUnitQuatSimilar_of_isStandardComplex {ξ η : ℍ[ℝ]}
    (hsim : IsUnitQuatSimilar ξ η) (hstd : IsStandardComplex η) :
    η = (Quaternion.stdUpperHalfRep ξ : ℍ[ℝ]) := by
  obtain ⟨z, hz, rfl⟩ := hstd
  have hsim' : Quaternion.IsQuatSimilar (z : ℍ[ℝ]) ξ :=
    ((isUnitQuatSimilar_iff_isQuatSimilar ξ (z : ℍ[ℝ])).mp hsim).symm
  exact congrArg (fun w : ℂ ↦ (w : ℍ[ℝ])) (Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar hz hsim')

/-- **Unique standardization of unit-quaternion similarity classes**: for every `ξ : ℍ[ℝ]`, there
exists a unique `η : ℍ[ℝ]` such that `IsUnitQuatSimilar ξ η` and `IsStandardComplex η`, namely
`(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ])`. -/
theorem existsUnique_isStandardComplex_of_isUnitQuatSimilar (ξ : ℍ[ℝ]) :
    ∃! η : ℍ[ℝ], IsUnitQuatSimilar ξ η ∧ IsStandardComplex η :=
  ⟨(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ]),
    ⟨isUnitQuatSimilar_stdUpperHalfRep ξ, isStandardComplex_stdUpperHalfRep ξ⟩,
    fun _ ⟨hsim, hstd⟩ ↦ eq_stdUpperHalfRep_of_isUnitQuatSimilar_of_isStandardComplex hsim hstd⟩

/-- Two quaternions are unit-quaternion similar if and only if they share the same standardized
upper-half-plane representative. -/
theorem isUnitQuatSimilar_iff_stdUpperHalfRep_eq (ξ η : ℍ[ℝ]) :
    IsUnitQuatSimilar ξ η ↔ Quaternion.stdUpperHalfRep ξ = Quaternion.stdUpperHalfRep η := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsim : IsUnitQuatSimilar ξ (Quaternion.stdUpperHalfRep η : ℍ[ℝ]) :=
      h.trans (isUnitQuatSimilar_stdUpperHalfRep η)
    have heq := (eq_stdUpperHalfRep_of_isUnitQuatSimilar_of_isStandardComplex hsim
      (isStandardComplex_stdUpperHalfRep η)).symm
    exact Complex.ext (by simpa using congrArg QuaternionAlgebra.re heq)
      (by simpa using congrArg QuaternionAlgebra.imI heq)
  · exact (isUnitQuatSimilar_stdUpperHalfRep ξ).trans
      (by simpa [h] using (isUnitQuatSimilar_stdUpperHalfRep η).symm)

/-- Two standardized complex quaternions in `ℂ₊` are unit-quaternion similar if and only if they
are equal. -/
theorem isUnitQuatSimilar_iff_eq_of_isStandardComplex {ξ η : ℍ[ℝ]}
    (hξ : IsStandardComplex ξ) (hη : IsStandardComplex η) :
    IsUnitQuatSimilar ξ η ↔ ξ = η := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsUnitQuatSimilar.refl ξ⟩
  rw [eq_stdUpperHalfRep_of_isUnitQuatSimilar_of_isStandardComplex h hη,
    stdUpperHalfRep_of_isStandardComplex hξ]

/-- Right-multiplying a right eigenvector `x` of `A` by a unit quaternion `ω` conjugates the right
eigenvalue `ξ` to `star ω * ξ * ω`. -/
theorem isRightEigenpair_mul_of_norm_eq_one {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℍ[ℝ]} {x : ι → ℍ[ℝ]} {ξ ω : ℍ[ℝ]}
    (hx : A.IsRightEigenpair x ξ) (hω : ‖ω‖ = 1) :
    A.IsRightEigenpair (fun i ↦ x i * ω) (star ω * ξ * ω) := by
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  rw [← inv_eq_star_of_norm_eq_one hω]
  exact hx.smul_right hω0

/-- Unit-quaternion similarity preserves membership in `A.rightEigenvalues`. -/
theorem mem_rightEigenvalues_of_isUnitQuatSimilar {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℍ[ℝ]} {ξ η : ℍ[ℝ]}
    (hξ : ξ ∈ A.rightEigenvalues) (hsim : IsUnitQuatSimilar ξ η) :
    η ∈ A.rightEigenvalues :=
  (Matrix.mem_rightEigenvalues_iff_of_isQuatSimilar A
    ((isUnitQuatSimilar_iff_isQuatSimilar ξ η).mp hsim)).mp hξ

/-- Unit-quaternion similar scalars have identical right-eigenvalue membership for `A`. -/
theorem mem_rightEigenvalues_iff_of_isUnitQuatSimilar {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℍ[ℝ]) {ξ η : ℍ[ℝ]} (hsim : IsUnitQuatSimilar ξ η) :
    ξ ∈ A.rightEigenvalues ↔ η ∈ A.rightEigenvalues :=
  ⟨fun h ↦ mem_rightEigenvalues_of_isUnitQuatSimilar h hsim,
   fun h ↦ mem_rightEigenvalues_of_isUnitQuatSimilar h hsim.symm⟩

/-- Every right eigenvalue `ξ` of `A` standardizes to `(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ])` in
`A.rightEigenvalues`. -/
theorem stdUpperHalfRep_mem_rightEigenvalues {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℍ[ℝ]} {ξ : ℍ[ℝ]} (hξ : ξ ∈ A.rightEigenvalues) :
    (Quaternion.stdUpperHalfRep ξ : ℍ[ℝ]) ∈ A.rightEigenvalues :=
  mem_rightEigenvalues_of_isUnitQuatSimilar hξ (isUnitQuatSimilar_stdUpperHalfRep ξ)

/-- Membership of `ξ` in `A.rightEigenvalues` is equivalent to membership of its standardized
representative `(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ])`. -/
theorem stdUpperHalfRep_mem_rightEigenvalues_iff {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℍ[ℝ]) (ξ : ℍ[ℝ]) :
    (Quaternion.stdUpperHalfRep ξ : ℍ[ℝ]) ∈ A.rightEigenvalues ↔ ξ ∈ A.rightEigenvalues :=
  (mem_rightEigenvalues_iff_of_isUnitQuatSimilar A (isUnitQuatSimilar_stdUpperHalfRep ξ)).symm

/-- If `ξ ∈ A.rightEigenvalues`, then `(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ])` is the unique
standardized right eigenvalue of `A` in the unit-quaternion similarity class of `ξ`. -/
theorem existsUnique_isStandardComplex_mem_rightEigenvalues_of_mem {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℍ[ℝ]} {ξ : ℍ[ℝ]} (hξ : ξ ∈ A.rightEigenvalues) :
    ∃! η : ℍ[ℝ], IsUnitQuatSimilar ξ η ∧ IsStandardComplex η ∧ η ∈ A.rightEigenvalues :=
  ⟨(Quaternion.stdUpperHalfRep ξ : ℍ[ℝ]),
    ⟨isUnitQuatSimilar_stdUpperHalfRep ξ, isStandardComplex_stdUpperHalfRep ξ,
      stdUpperHalfRep_mem_rightEigenvalues hξ⟩,
    fun _ ⟨hsim, hstd, _⟩ ↦ eq_stdUpperHalfRep_of_isUnitQuatSimilar_of_isStandardComplex hsim hstd⟩

/-! ### 2. Quaternion Schur form, diagonal standardization, and upper-triangular right spectrum -/

/-- A square quaternion matrix `T : Matrix (Fin n) (Fin n) ℍ[ℝ]` is in **quaternion Schur form** if
it is upper triangular and every diagonal entry lies in the standard upper half-plane `ℂ₊`. -/
def IsQuatSchurForm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) : Prop :=
  T.IsUpperTriangular ∧ ∀ i : Fin n, IsStandardComplex (T i i)

/-- Defining formula for `IsQuatSchurForm`. -/
theorem isQuatSchurForm_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsQuatSchurForm T = (T.IsUpperTriangular ∧ ∀ i : Fin n, IsStandardComplex (T i i)) := by
  rfl

/-- Unfolding equivalence for `IsQuatSchurForm`. -/
@[simp, grind =]
theorem isQuatSchurForm_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsQuatSchurForm T ↔ T.IsUpperTriangular ∧ ∀ i : Fin n, IsStandardComplex (T i i) := by
  rfl

/-- Every matrix in quaternion Schur form is upper triangular. -/
theorem IsQuatSchurForm.isUpperTriangular {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) : T.IsUpperTriangular :=
  hT.1

/-- Every diagonal entry of a matrix in quaternion Schur form lies in `ℂ₊`. -/
theorem IsQuatSchurForm.isStandardComplex_diag {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) (i : Fin n) : IsStandardComplex (T i i) :=
  hT.2 i

/-- The zero matrix on `Fin n` is in quaternion Schur form. -/
theorem isQuatSchurForm_zero (n : ℕ) :
    IsQuatSchurForm (0 : Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ isStandardComplex_zero⟩

/-- The identity matrix on `Fin n` is in quaternion Schur form. -/
theorem isQuatSchurForm_one (n : ℕ) :
    IsQuatSchurForm (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  ⟨Matrix.blockTriangular_one, fun _ ↦ by simpa using isStandardComplex_one⟩

/-- Selecting rows and columns by a strictly monotone map preserves `IsQuatSchurForm`. -/
theorem IsQuatSchurForm.submatrix_of_strictMono {k n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) {f : Fin k → Fin n} (hf : StrictMono f) :
    IsQuatSchurForm (T.submatrix f f) :=
  ⟨hT.isUpperTriangular.submatrix_of_strictMono hf, fun i ↦ hT.isStandardComplex_diag (f i)⟩

/-- Leading `n × n` principal submatrix closure of `IsQuatSchurForm` via `Fin.castSucc`. -/
theorem IsQuatSchurForm.submatrix_castSucc {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) : IsQuatSchurForm (T.submatrix Fin.castSucc Fin.castSucc) :=
  hT.submatrix_of_strictMono Fin.strictMono_castSucc

/-- Trailing `n × n` principal submatrix closure of `IsQuatSchurForm` via `Fin.succ`. -/
theorem IsQuatSchurForm.submatrix_succ {n : ℕ} {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) : IsQuatSchurForm (T.submatrix Fin.succ Fin.succ) :=
  hT.submatrix_of_strictMono Fin.strictMono_succ

/-- Leading `m × m` principal submatrix closure of `IsQuatSchurForm` on `Fin (m + n)` via
`Fin.castAdd`. -/
theorem IsQuatSchurForm.submatrix_castAdd {m n : ℕ} {T : Matrix (Fin (m + n)) (Fin (m + n)) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) : IsQuatSchurForm (T.submatrix (Fin.castAdd n) (Fin.castAdd n)) :=
  hT.submatrix_of_strictMono fun _ _ h ↦ h

/-- Trailing `n × n` principal submatrix closure of `IsQuatSchurForm` on `Fin (m + n)` via
`Fin.natAdd`. -/
theorem IsQuatSchurForm.submatrix_natAdd {m n : ℕ} {T : Matrix (Fin (m + n)) (Fin (m + n)) ℍ[ℝ]}
    (hT : IsQuatSchurForm T) : IsQuatSchurForm (T.submatrix (Fin.natAdd m) (Fin.natAdd m)) :=
  hT.submatrix_of_strictMono fun _ _ h ↦ by simp only [Fin.lt_def, Fin.val_natAdd] at h ⊢; omega

/-- Leading `k × k` principal submatrix closure of `IsQuatSchurForm` via `Fin.castLE`. -/
theorem IsQuatSchurForm.submatrix_castLE {k n : ℕ} (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T) :
    IsQuatSchurForm (T.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) :=
  hT.submatrix_of_strictMono (Fin.strictMono_castLE hkn)

/-- **Diagonal unitary standardization**: for any upper-triangular quaternion matrix
`H : Matrix (Fin n) (Fin n) ℍ[ℝ]`, there exists a diagonal unitary matrix
`D ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])` built from unit quaternions `d : Fin n → ℍ[ℝ]` such
that `Dᴴ * H * D` is in quaternion Schur form with diagonal entries
`(Quaternion.stdUpperHalfRep (H i i) : ℍ[ℝ])`. -/
theorem exists_diag_unitary_isQuatSchurForm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hH : H.IsUpperTriangular) :
    ∃ D : Matrix (Fin n) (Fin n) ℍ[ℝ],
      D ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      (∃ d : Fin n → ℍ[ℝ], (∀ i : Fin n, ‖d i‖ = 1) ∧ D = Matrix.diagonal d) ∧
      IsQuatSchurForm (Dᴴ * H * D) ∧
      ∀ i : Fin n, (Dᴴ * H * D) i i = (Quaternion.stdUpperHalfRep (H i i) : ℍ[ℝ]) := by
  classical
  choose d hd_norm hd_eq using fun i : Fin n ↦ isUnitQuatSimilar_stdUpperHalfRep (H i i)
  let D : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal d
  have hDH : Dᴴ = Matrix.diagonal (star d) :=
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j <;> simp [D, Matrix.conjTranspose_apply, hij, eq_comm]
  have hDU : D ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hDH]
    refine ⟨?_, ?_⟩
    · rw [Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [star_mul_self_of_norm_eq_one (hd_norm i)]
      · simp [hij]
    · rw [Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [self_mul_star_of_norm_eq_one (hd_norm i)]
      · simp [hij]
  have htri : (Dᴴ * H * D).IsUpperTriangular := by
    rw [hDH]
    exact ((Matrix.blockTriangular_diagonal (star d)).mul hH).mul
      (Matrix.blockTriangular_diagonal d)
  have hdiag : ∀ i : Fin n, (Dᴴ * H * D) i i = (Quaternion.stdUpperHalfRep (H i i) : ℍ[ℝ]) := by
    intro i
    change (Dᴴ * H * Matrix.diagonal d) i i = _
    rw [hDH]
    simp [(hd_eq i).symm]
  refine ⟨D, hDU, ⟨d, hd_norm, rfl⟩, ⟨htri, fun i ↦ ?_⟩, hdiag⟩
  rw [hdiag i]
  exact isStandardComplex_stdUpperHalfRep (H i i)

/-! ### 3. Block decomposition on `Fin (n + 1)`, charpoly factorization, and right spectrum -/

private def finOneSumEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | j
    · fin_cases i
      rfl
    · simp
  right_inv k := by
    refine Fin.cases ?_ ?_ k <;> simp

private theorem charpoly_quatToComplex_of_first_col_zero {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) {z₀ : ℂ}
    (hB00 : B 0 0 = (z₀ : ℍ[ℝ])) (hBcol : ∀ j : Fin n, B j.succ 0 = 0) :
    B.quatToComplex.charpoly =
      ((Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C (star z₀))) *
        (B.submatrix Fin.succ Fin.succ).quatToComplex.charpoly := by
  let e := finOneSumEquiv n
  let B₁₁ : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ (z₀ : ℍ[ℝ])
  let B₁₂ : Matrix (Fin 1) (Fin n) ℍ[ℝ] := Matrix.of fun _ j ↦ B 0 j.succ
  let B₂₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := B.submatrix Fin.succ Fin.succ
  have hBre : Matrix.reindex e.symm e.symm B = Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ := by
    refine Matrix.ext fun r s ↦ ?_
    rcases r with i | i <;> rcases s with j | j
    · fin_cases i; fin_cases j; simp [e, finOneSumEquiv, B₁₁, hB00]
    · fin_cases i; simp [e, finOneSumEquiv, B₁₂]
    · fin_cases j; simp [e, finOneSumEquiv, hBcol i]
    · simp [e, finOneSumEquiv, B₂₂]
  have hchar_re :
      B.quatToComplex.charpoly = (Matrix.reindex e.symm e.symm B).quatToComplex.charpoly := by
    rw [Matrix.quatToComplex_reindex, Matrix.charpoly_reindex]
  rw [hchar_re, hBre]
  have hcomm := Matrix.reindex_sumSumSumComm_quatToComplex_fromBlocks B₁₁ B₁₂ 0 B₂₂
  rw [← Matrix.charpoly_reindex (Equiv.sumSumSumComm (Fin 1) (Fin n) (Fin 1) (Fin n)), hcomm,
    Matrix.quatToComplex_zero, Matrix.charpoly_fromBlocks_zero₂₁]
  congr 1
  rw [← Matrix.charpoly_reindex (finSumFinEquiv (m := 1) (n := 1)),
    Matrix.reindex_finSumFinEquiv_quatToComplex]
  have htri : (Quaternion.toComplexMatrix (z₀ : ℍ[ℝ])).IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j
    · exact absurd hji (lt_irrefl _)
    · exact absurd hji (by decide)
    · simp [Quaternion.toComplexMatrix_apply]
    · exact absurd hji (lt_irrefl _)
  rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two]
  have h00 : Quaternion.toComplexMatrix (z₀ : ℍ[ℝ]) 0 0 = z₀ := by
    apply Complex.ext <;> simp [Quaternion.toComplexMatrix_apply]
  have h11 : Quaternion.toComplexMatrix (z₀ : ℍ[ℝ]) 1 1 = star z₀ := by
    apply Complex.ext <;> simp [Quaternion.toComplexMatrix_apply]
  rw [h00, h11]

/-- For any `S : Matrix (Fin n) (Fin n) ℍ[ℝ]` in quaternion Schur form, the characteristic
polynomial of its complex adjoint matrix `S.quatToComplex` factors into conjugate linear pairs over
the complex diagonal `cFst (S i i)`. -/
theorem charpoly_quatToComplex_of_isQuatSchurForm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hS : IsQuatSchurForm S) :
    S.quatToComplex.charpoly =
      ∏ i : Fin n,
        (Polynomial.X - Polynomial.C (Quaternion.cFst (S i i))) *
          (Polynomial.X - Polynomial.C (star (Quaternion.cFst (S i i)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h00 : S 0 0 = ((Quaternion.cFst (S 0 0) : ℂ) : ℍ[ℝ]) :=
      (coeComplex_cFst_of_isStandardComplex (hS.isStandardComplex_diag 0)).symm
    have hcol : ∀ j : Fin n, S j.succ 0 = 0 := fun j ↦
      hS.isUpperTriangular (Fin.succ_pos j)
    rw [charpoly_quatToComplex_of_first_col_zero S h00 hcol, ih hS.submatrix_succ,
      Fin.prod_univ_succ]
    rfl

/-- For `T` in quaternion Schur form and a standardized scalar `η` (`IsStandardComplex η`),
`η` is a right eigenvalue of `T` if and only if `η` appears on the diagonal of `T`. -/
theorem mem_rightEigenvalues_of_isQuatSchurForm_iff {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : IsQuatSchurForm T)
    {η : ℍ[ℝ]} (hη : IsStandardComplex η) :
    η ∈ T.rightEigenvalues ↔ ∃ i : Fin n, T i i = η := by
  obtain ⟨z, hz, rfl⟩ := hη
  rw [Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly,
    charpoly_quatToComplex_of_isQuatSchurForm hT, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hi
    have hTi := hT.isStandardComplex_diag i
    rcases hi with h1 | h2
    · rw [h1, coeComplex_cFst_of_isStandardComplex hTi]
    · have him_nonneg : 0 ≤ (Quaternion.cFst (T i i)).im := im_cFst_nonneg_of_isStandardComplex hTi
      have him_eq : (Quaternion.cFst (T i i)).im = 0 := by
        have him_z : z.im = -(Quaternion.cFst (T i i)).im := by
          simpa using congrArg Complex.im h2
        linarith
      have hstar_self : star (Quaternion.cFst (T i i)) = Quaternion.cFst (T i i) :=
        Complex.ext (by simp) (by rw [Complex.star_def, Complex.conj_im, him_eq, neg_zero])
      rw [h2, hstar_self, coeComplex_cFst_of_isStandardComplex hTi]
  · have hcfst : Quaternion.cFst (T i i) = z := by
      rw [hi, Quaternion.cFst_coeComplex]
    simp [hcfst]

/-- **Right spectrum of upper-triangular quaternion matrices**: a quaternion `μ` is a right
eigenvalue of an upper-triangular matrix `T : Matrix (Fin n) (Fin n) ℍ[ℝ]` if and only if `μ` is
quaternion-similar to some diagonal entry `T i i`. -/
theorem mem_rightEigenvalues_of_isUpperTriangular_iff {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hT : T.IsUpperTriangular) (μ : ℍ[ℝ]) :
    μ ∈ T.rightEigenvalues ↔ ∃ i : Fin n, Quaternion.IsQuatSimilar μ (T i i) := by
  obtain ⟨D, hDU, -, hS, hS_diag⟩ := exists_diag_unitary_isQuatSchurForm hT
  obtain ⟨hD₁, hD₂⟩ := Unitary.mem_iff.mp hDU
  rw [Matrix.star_eq_conjTranspose] at hD₁ hD₂
  let S : Matrix (Fin n) (Fin n) ℍ[ℝ] := Dᴴ * T * D
  have hspec : T.rightEigenvalues = S.rightEigenvalues :=
    (Matrix.rightEigenvalues_conj_of_mul_eq_one T hD₁ hD₂).symm
  let η : ℍ[ℝ] := (Quaternion.stdUpperHalfRep μ : ℍ[ℝ])
  have hsim_μ : Quaternion.IsQuatSimilar μ η :=
    Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep μ
  rw [Matrix.mem_rightEigenvalues_iff_of_isQuatSimilar T hsim_μ, hspec,
    mem_rightEigenvalues_of_isQuatSchurForm_iff hS (isStandardComplex_stdUpperHalfRep μ)]
  refine exists_congr fun i ↦ ?_
  rw [hS_diag i, ← isUnitQuatSimilar_iff_isQuatSimilar, isUnitQuatSimilar_iff_stdUpperHalfRep_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (fun w : ℂ ↦ (w : ℍ[ℝ])) h.symm⟩
  exact Complex.ext (by simpa using congrArg QuaternionAlgebra.re h.symm)
    (by simpa using congrArg QuaternionAlgebra.imI h.symm)

/-! ### 3. Block lifting on `Fin (n + 1)` and Brenner's quaternion Schur decomposition -/

private def liftSucc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ Q i' j') j) i

@[simp]
private theorem liftSucc_zero_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    liftSucc Q 0 0 = 1 :=
  rfl

@[simp]
private theorem liftSucc_zero_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (j : Fin n) :
    liftSucc Q 0 j.succ = 0 :=
  rfl

@[simp]
private theorem liftSucc_succ_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i : Fin n) :
    liftSucc Q i.succ 0 = 0 :=
  rfl

@[simp]
private theorem liftSucc_succ_succ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i j : Fin n) :
    liftSucc Q i.succ j.succ = Q i j :=
  rfl

private theorem liftSucc_one (n : ℕ) :
    liftSucc (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [Matrix.one_apply, eq_comm]

private theorem liftSucc_conjTranspose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (liftSucc Q)ᴴ = liftSucc Qᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [Matrix.conjTranspose_apply]

private theorem liftSucc_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    liftSucc P * liftSucc Q = liftSucc (P * Q) := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem liftSucc_mem_unitary {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    liftSucc Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hQ ⊢
  rw [liftSucc_conjTranspose, liftSucc_mul, liftSucc_mul, hQ.1, hQ.2, liftSucc_one]
  exact ⟨rfl, rfl⟩

private theorem liftSucc_mulVec_single_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    liftSucc Q *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem conj_liftSucc_zero_zero {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ((liftSucc Q)ᴴ * B * liftSucc Q) 0 0 = B 0 0 := by
  rw [liftSucc_conjTranspose, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem conj_liftSucc_succ_zero {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) (i : Fin n) :
    ((liftSucc Q)ᴴ * B * liftSucc Q) i.succ 0 = (Qᴴ *ᵥ fun k ↦ B k.succ 0) i := by
  rw [liftSucc_conjTranspose, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem conj_liftSucc_submatrix_succ {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (Q : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ((liftSucc Q)ᴴ * B * liftSucc Q).submatrix Fin.succ Fin.succ =
      Qᴴ * B.submatrix Fin.succ Fin.succ * Q := by
  rw [liftSucc_conjTranspose]
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem mulVec_mul_scalar_right {m n : Type*} [Fintype n]
    (M : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    M *ᵥ (fun j ↦ x j * q) = fun i ↦ (M *ᵥ x) i * q := by
  funext i
  simp only [Matrix.mulVec, dotProduct, ← mul_assoc, Finset.sum_mul]

private theorem deflate_first_col_of_rightEigenvalue {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) {μ : ℍ[ℝ]}
    (hμ : μ ∈ A.rightEigenvalues) :
    ∃ U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ],
      U₁ ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) ∧
      (U₁ᴴ * A * U₁) 0 0 = μ ∧
      ∀ j : Fin n, (U₁ᴴ * A * U₁) j.succ 0 = 0 := by
  obtain ⟨x, hx⟩ := (Matrix.mem_rightEigenvalues_iff A μ).mp hμ
  obtain ⟨hx0, hAx⟩ := (Matrix.isRightEigenpair_iff A x μ).mp hx
  let r : ℝ := ‖WithLp.toLp 2 x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦
    hx0 (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
  have hr0 : r ≠ 0 := hr_pos.ne'
  let v : Fin (n + 1) → ℍ[ℝ] := (r⁻¹ : ℝ) • x
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    change ‖(r⁻¹ : ℝ) • WithLp.toLp 2 x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr0]
  have hAv : A *ᵥ v = fun i ↦ v i * μ := by
    change A *ᵥ ((r⁻¹ : ℝ) • x) = fun i ↦ ((r⁻¹ : ℝ) • x i) * μ
    rw [Matrix.mulVec_smul, hAx]
    funext i
    exact (smul_mul_assoc r⁻¹ (x i) μ).symm
  obtain ⟨U₁_sub, hU₁_apply⟩ :=
    TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (n + 1)) hv_norm
  let U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := U₁_sub.1
  have hU₁ : U₁ ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := U₁_sub.2
  obtain ⟨hU₁_left, _⟩ := Unitary.mem_iff.mp hU₁
  rw [Matrix.star_eq_conjTranspose] at hU₁_left
  have hU₁_e0 : U₁ *ᵥ Pi.single 0 1 = v := by
    have h := congrArg WithLp.ofLp hU₁_apply
    simpa [TauCeti.quaternionUnitaryIsometry_apply, U₁] using h
  have hU₁H_v : U₁ᴴ *ᵥ v = Pi.single 0 1 := by
    rw [← hU₁_e0, Matrix.mulVec_mulVec, hU₁_left, Matrix.one_mulVec]
  have hcol0 :
      (U₁ᴴ * A * U₁) *ᵥ Pi.single 0 1 =
        fun i ↦ (Pi.single 0 1 : Fin (n + 1) → ℍ[ℝ]) i * μ := by
    calc
      (U₁ᴴ * A * U₁) *ᵥ Pi.single 0 1 = U₁ᴴ *ᵥ (A *ᵥ (U₁ *ᵥ Pi.single 0 1)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U₁ᴴ *ᵥ (fun i ↦ v i * μ) := by rw [hU₁_e0, hAv]
      _ = fun i ↦ (Pi.single 0 1 : Fin (n + 1) → ℍ[ℝ]) i * μ := by
        rw [mulVec_mul_scalar_right, hU₁H_v]
  have hentry : ∀ i : Fin (n + 1),
      (U₁ᴴ * A * U₁) i 0 = (Pi.single 0 1 : Fin (n + 1) → ℍ[ℝ]) i * μ := by
    intro i
    rw [Matrix.mulVec_single_one] at hcol0
    exact congr_fun hcol0 i
  exact ⟨U₁, hU₁, by simpa using hentry 0, fun j ↦ by simpa using hentry j.succ⟩

private theorem lift_schur_step {n : ℕ}
    {A U₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]} {z₀ : ℂ}
    {U₂ T₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]))
    (hz₀ : 0 ≤ z₀.im)
    (hB00 : (U₁ᴴ * A * U₁) 0 0 = (z₀ : ℍ[ℝ]))
    (hBcol : ∀ j : Fin n, (U₁ᴴ * A * U₁) j.succ 0 = 0)
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT₂ : IsQuatSchurForm T₂)
    (hB₂₂ : (U₁ᴴ * A * U₁).submatrix Fin.succ Fin.succ = U₂ * T₂ * U₂ᴴ) :
    ∃ (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])
      (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]),
      U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) ∧
      IsQuatSchurForm T ∧
      A = U * T * Uᴴ ∧
      T 0 0 = (z₀ : ℍ[ℝ]) ∧
      ∀ j : Fin n, T j.succ j.succ = T₂ j j := by
  obtain ⟨_, hU₁_r⟩ := Unitary.mem_iff.mp hU₁
  obtain ⟨hU₂_l, _⟩ := Unitary.mem_iff.mp hU₂
  rw [Matrix.star_eq_conjTranspose] at hU₁_r hU₂_l
  have hT₂_eq : U₂ᴴ * (U₁ᴴ * A * U₁).submatrix Fin.succ Fin.succ * U₂ = T₂ := by
    calc
      U₂ᴴ * (U₁ᴴ * A * U₁).submatrix Fin.succ Fin.succ * U₂ =
          (U₂ᴴ * U₂) * T₂ * (U₂ᴴ * U₂) := by rw [hB₂₂]; simp only [Matrix.mul_assoc]
      _ = T₂ := by rw [hU₂_l, Matrix.one_mul, Matrix.mul_one]
  have hW : liftSucc U₂ ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :=
    liftSucc_mem_unitary hU₂
  obtain ⟨_, hW_r⟩ := Unitary.mem_iff.mp hW
  rw [Matrix.star_eq_conjTranspose] at hW_r
  have hT_sub : ((liftSucc U₂)ᴴ * (U₁ᴴ * A * U₁) * liftSucc U₂).submatrix Fin.succ Fin.succ = T₂ :=
    (conj_liftSucc_submatrix_succ (U₁ᴴ * A * U₁) U₂).trans hT₂_eq
  have hT00 : ((liftSucc U₂)ᴴ * (U₁ᴴ * A * U₁) * liftSucc U₂) 0 0 = (z₀ : ℍ[ℝ]) :=
    (conj_liftSucc_zero_zero (U₁ᴴ * A * U₁) U₂).trans hB00
  have hTcol : ∀ i : Fin n, ((liftSucc U₂)ᴴ * (U₁ᴴ * A * U₁) * liftSucc U₂) i.succ 0 = 0 := by
    intro i
    rw [conj_liftSucc_succ_zero (U₁ᴴ * A * U₁) U₂ i]
    have hzero : (fun k : Fin n ↦ (U₁ᴴ * A * U₁) k.succ 0) = 0 := funext hBcol
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
  have hT_succ_diag : ∀ j : Fin n,
      ((liftSucc U₂)ᴴ * (U₁ᴴ * A * U₁) * liftSucc U₂) j.succ j.succ = T₂ j j := by
    intro j
    have hsub := congr_fun₂ hT_sub j j
    simpa [Matrix.submatrix_apply] using hsub
  have hT_schur : IsQuatSchurForm ((liftSucc U₂)ᴴ * (U₁ᴴ * A * U₁) * liftSucc U₂) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j (hji : j < 0)
        exact absurd hji (Fin.not_lt_zero j)
      · intro i' j
        refine Fin.cases ?_ ?_ j
        · intro _
          exact hTcol i'
        · intro j' (hji : j'.succ < i'.succ)
          have hlt : j' < i' := Fin.succ_lt_succ_iff.mp hji
          have hsub := congr_fun₂ hT_sub i' j'
          simpa [Matrix.submatrix_apply, hT₂.isUpperTriangular hlt] using hsub
    · refine Fin.cases ?_ ?_ i
      · rw [hT00]
        exact ⟨z₀, hz₀, rfl⟩
      · intro j
        rw [hT_succ_diag j]
        exact hT₂.isStandardComplex_diag j
  refine ⟨U₁ * liftSucc U₂, (liftSucc U₂)ᴴ * (U₁ᴴ * A * U₁) * liftSucc U₂,
    mul_mem hU₁ hW, hT_schur, ?_, hT00, hT_succ_diag⟩
  calc
    A = (U₁ * U₁ᴴ) * A * (U₁ * U₁ᴴ) := by rw [hU₁_r, Matrix.one_mul, Matrix.mul_one]
    _ = U₁ * (liftSucc U₂ * (liftSucc U₂)ᴴ) * (U₁ᴴ * A * U₁) *
          (liftSucc U₂ * (liftSucc U₂)ᴴ) * U₁ᴴ := by
      rw [hW_r, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U₁ * liftSucc U₂) * ((liftSucc U₂)ᴴ * (U₁ᴴ * A * U₁) * liftSucc U₂) *
          (U₁ * liftSucc U₂)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Brenner's quaternion Schur decomposition**: every square quaternion matrix
`A : Matrix (Fin n) (Fin n) ℍ[ℝ]` admits a unitary matrix `U` and a quaternion Schur matrix `T`
(upper triangular with diagonal entries in `ℂ₊`) such that `A = U * T * Uᴴ`. -/
theorem exists_quatSchurForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧ IsQuatSchurForm T ∧ A = U * T * Uᴴ := by
  induction n with
  | zero =>
    exact ⟨1, A, one_mem _, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, Matrix.ext fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨z₀, hz₀_im, hz₀_mem⟩ := Matrix.exists_coeComplex_mem_rightEigenvalues A
    obtain ⟨U₁, hU₁, hB00, hBcol⟩ := deflate_first_col_of_rightEigenvalue A hz₀_mem
    obtain ⟨U₂, T₂, hU₂, hT₂, hB₂₂⟩ := ih ((U₁ᴴ * A * U₁).submatrix Fin.succ Fin.succ)
    obtain ⟨U, T, hU, hT, hA, -, -⟩ := lift_schur_step hU₁ hz₀_im hB00 hBcol hU₂ hT₂ hB₂₂
    exact ⟨U, T, hU, hT, hA⟩

/-- Conjugate-transpose similarity form of Brenner's quaternion Schur decomposition: for every
`A : Matrix (Fin n) (Fin n) ℍ[ℝ]`, there exist `U ∈ unitary _` and `T` with `IsQuatSchurForm T`
satisfying `Uᴴ * A * U = T`. -/
theorem exists_quatSchurForm_conjTranspose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧ IsQuatSchurForm T ∧ Uᴴ * A * U = T := by
  obtain ⟨U, T, hU, hT, hA⟩ := exists_quatSchurForm A
  obtain ⟨hU_l, _⟩ := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU_l
  refine ⟨U, T, hU, hT, ?_⟩
  calc
    Uᴴ * A * U = (Uᴴ * U) * T * (Uᴴ * U) := by rw [hA]; simp only [Matrix.mul_assoc]
    _ = T := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]

/-- Right-eigenpair correspondence across unitary similarity `A = U * T * Uᴴ`: `(y, μ)` is a right
eigenpair of `T` if and only if `(U *ᵥ y, μ)` is a right eigenpair of `A`. -/
theorem isRightEigenpair_unitary_conj_iff {n : ℕ}
    {A U T : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (hA : A = U * T * Uᴴ)
    (y : Fin n → ℍ[ℝ]) (μ : ℍ[ℝ]) :
    A.IsRightEigenpair (U *ᵥ y) μ ↔ T.IsRightEigenpair y μ := by
  obtain ⟨hU_l, _⟩ := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU_l
  rw [Matrix.isRightEigenpair_iff, Matrix.isRightEigenpair_iff]
  have hne : U *ᵥ y ≠ 0 ↔ y ≠ 0 := by
    refine ⟨fun h hy ↦ h (by simp [hy]), fun hy h0 ↦ hy ?_⟩
    calc
      y = (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) *ᵥ y := (Matrix.one_mulVec y).symm
      _ = (Uᴴ * U) *ᵥ y := by rw [hU_l]
      _ = Uᴴ *ᵥ (U *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  refine and_congr hne ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hL : Uᴴ *ᵥ (A *ᵥ (U *ᵥ y)) = T *ᵥ y := by
      calc
        Uᴴ *ᵥ (A *ᵥ (U *ᵥ y)) = (Uᴴ * A * U) *ᵥ y := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((Uᴴ * U) * T * (Uᴴ * U)) *ᵥ y := by rw [hA]; simp only [Matrix.mul_assoc]
        _ = T *ᵥ y := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
    have hR : Uᴴ *ᵥ (fun i ↦ (U *ᵥ y) i * μ) = fun i ↦ y i * μ := by
      rw [mulVec_mul_scalar_right, Matrix.mulVec_mulVec, hU_l, Matrix.one_mulVec]
    rw [← hL, h, hR]
  · calc
      A *ᵥ (U *ᵥ y) = (U * T * (Uᴴ * U)) *ᵥ y := by
        rw [hA, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = U *ᵥ (T *ᵥ y) := by rw [hU_l, Matrix.mul_one, Matrix.mulVec_mulVec]
      _ = fun i ↦ (U *ᵥ y) i * μ := by rw [h, mulVec_mul_scalar_right]

/-- Given any ordering `d : Fin n → ℂ` in `ℂ₊` matching the conjugate-pair factorization of
`A.quatToComplex.charpoly`, there exists a quaternion Schur decomposition `A = U * T * Uᴴ` with
exact diagonal `T i i = (d i : ℍ[ℝ])`. -/
theorem exists_quatSchurForm_of_charpoly_eq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℂ)
    (hd : ∀ i : Fin n, 0 ≤ (d i).im)
    (hchar : A.quatToComplex.charpoly =
      ∏ i : Fin n,
        (Polynomial.X - Polynomial.C (d i)) * (Polynomial.X - Polynomial.C (star (d i)))) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      IsQuatSchurForm T ∧
      A = U * T * Uᴴ ∧
      ∀ i : Fin n, T i i = (d i : ℍ[ℝ]) := by
  induction n with
  | zero =>
    exact ⟨1, A, one_mem _, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
      Matrix.ext fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    have hroot : A.quatToComplex.charpoly.IsRoot (d 0) := by
      rw [Polynomial.IsRoot.def, hchar, Fin.prod_univ_succ, Polynomial.eval_mul]
      simp
    have hmem : ((d 0 : ℂ) : ℍ[ℝ]) ∈ A.rightEigenvalues :=
      (Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly A (d 0)).mpr hroot
    obtain ⟨U₁, hU₁, hB00, hBcol⟩ := deflate_first_col_of_rightEigenvalue A hmem
    obtain ⟨_, hU₁_r⟩ := Unitary.mem_iff.mp hU₁
    rw [Matrix.star_eq_conjTranspose] at hU₁_r
    have hB_char_eq_A : (U₁ᴴ * A * U₁).quatToComplex.charpoly = A.quatToComplex.charpoly := by
      rw [Matrix.quatToComplex_mul, Matrix.quatToComplex_mul, Matrix.charpoly_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.quatToComplex_mul, hU₁_r,
        Matrix.quatToComplex_one, Matrix.one_mul]
    have hB_split := charpoly_quatToComplex_of_first_col_zero (U₁ᴴ * A * U₁) hB00 hBcol
    rw [hB_char_eq_A, hchar, Fin.prod_univ_succ] at hB_split
    have hfac_ne : (Polynomial.X - Polynomial.C (d 0)) *
        (Polynomial.X - Polynomial.C (star (d 0))) ≠ 0 :=
      ((Polynomial.monic_X_sub_C (d 0)).mul (Polynomial.monic_X_sub_C (star (d 0)))).ne_zero
    have hB₂₂_char : ((U₁ᴴ * A * U₁).submatrix Fin.succ Fin.succ).quatToComplex.charpoly =
        ∏ j : Fin n,
          (Polynomial.X - Polynomial.C (d j.succ)) *
            (Polynomial.X - Polynomial.C (star (d j.succ))) :=
      mul_left_cancel₀ hfac_ne hB_split.symm
    obtain ⟨U₂, T₂, hU₂, hT₂, hB₂₂, hT₂_diag⟩ :=
      ih ((U₁ᴴ * A * U₁).submatrix Fin.succ Fin.succ)
        (fun j ↦ d j.succ) (fun j ↦ hd j.succ) hB₂₂_char
    obtain ⟨U, T, hU, hT, hA, hT00, hTsucc⟩ :=
      lift_schur_step hU₁ (hd 0) hB00 hBcol hU₂ hT₂ hB₂₂
    refine ⟨U, T, hU, hT, hA, fun i ↦ ?_⟩
    refine Fin.cases hT00 (fun j ↦ ?_) i
    rw [hTsucc j, hT₂_diag j]

/-- **Arbitrary diagonal ordering in the quaternion Schur form**: if `A = U₀ * T₀ * U₀ᴴ` is a
quaternion Schur decomposition of `A` and `σ : Equiv.Perm (Fin n)` is any permutation, there exists
a quaternion Schur decomposition `A = U * T * Uᴴ` with `T i i = T₀ (σ i) (σ i)` for all `i`. -/
theorem exists_quatSchurForm_perm_diag {n : ℕ}
    {A U₀ T₀ : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hT₀ : IsQuatSchurForm T₀) (hA : A = U₀ * T₀ * U₀ᴴ)
    (σ : Equiv.Perm (Fin n)) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      IsQuatSchurForm T ∧
      A = U * T * Uᴴ ∧
      ∀ i : Fin n, T i i = T₀ (σ i) (σ i) := by
  obtain ⟨hU₀_l, _⟩ := Unitary.mem_iff.mp hU₀
  rw [Matrix.star_eq_conjTranspose] at hU₀_l
  let d : Fin n → ℂ := fun i ↦ Quaternion.cFst (T₀ (σ i) (σ i))
  have hd : ∀ i : Fin n, 0 ≤ (d i).im :=
    fun i ↦ im_cFst_nonneg_of_isStandardComplex (hT₀.isStandardComplex_diag (σ i))
  have hA_char : A.quatToComplex.charpoly =
      ∏ i : Fin n,
        (Polynomial.X - Polynomial.C (d i)) * (Polynomial.X - Polynomial.C (star (d i))) := by
    rw [hA, Matrix.quatToComplex_mul, Matrix.quatToComplex_mul, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.quatToComplex_mul, hU₀_l,
      Matrix.quatToComplex_one, Matrix.one_mul, charpoly_quatToComplex_of_isQuatSchurForm hT₀]
    exact (Equiv.prod_comp σ fun j ↦
      (Polynomial.X - Polynomial.C (Quaternion.cFst (T₀ j j))) *
        (Polynomial.X - Polynomial.C (star (Quaternion.cFst (T₀ j j))))).symm
  obtain ⟨U, T, hU, hT, hAUT, hdiag⟩ := exists_quatSchurForm_of_charpoly_eq A d hd hA_char
  refine ⟨U, T, hU, hT, hAUT, fun i ↦ ?_⟩
  rw [hdiag i]
  exact coeComplex_cFst_of_isStandardComplex (hT₀.isStandardComplex_diag (σ i))

/-! ### 4. Unitary Hessenberg reduction and implicit real-shift QR sweep invariants -/

private theorem exists_unitary_conjTranspose_mulVec_eq_single_zero {m : ℕ}
    (v : Fin (m + 1) → ℍ[ℝ]) :
    ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ],
      P ∈ unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ]) ∧
      Pᴴ *ᵥ v = Pi.single 0 ((‖WithLp.toLp 2 v‖ : ℝ) : ℍ[ℝ]) := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨1, one_mem _, ?_⟩
    simp
  · set r : ℝ := ‖WithLp.toLp 2 v‖
    have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦
      hv (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
    have hr0 : r ≠ 0 := hr_pos.ne'
    let w : Fin (m + 1) → ℍ[ℝ] := (r⁻¹ : ℝ) • v
    have hw_norm : ‖WithLp.toLp 2 w‖ = 1 := by
      change ‖(r⁻¹ : ℝ) • WithLp.toLp 2 v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr0]
    obtain ⟨P_sub, hP_apply⟩ :=
      TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (m + 1)) hw_norm
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ] := P_sub.1
    have hP : P ∈ unitary (Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ]) := P_sub.2
    obtain ⟨hP_l, _⟩ := Unitary.mem_iff.mp hP
    rw [Matrix.star_eq_conjTranspose] at hP_l
    have hPe0 : P *ᵥ Pi.single 0 1 = w := by
      have h := congrArg WithLp.ofLp hP_apply
      simpa [TauCeti.quaternionUnitaryIsometry_apply, P] using h
    have hPHw : Pᴴ *ᵥ w = Pi.single 0 1 := by
      rw [← hPe0, Matrix.mulVec_mulVec, hP_l, Matrix.one_mulVec]
    have hv_eq : v = r • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hr0]
    refine ⟨P, hP, ?_⟩
    calc
      Pᴴ *ᵥ v = Pᴴ *ᵥ (r • w) := by rw [hv_eq]
      _ = r • (Pᴴ *ᵥ w) := Matrix.mulVec_smul Pᴴ r w
      _ = r • Pi.single 0 1 := by rw [hPHw]
      _ = Pi.single 0 (r : ℍ[ℝ]) := by
        funext i
        by_cases hi : i = 0
        · subst hi
          simp [← Quaternion.coe_mul_eq_smul]
        · simp [hi]

/-- **Quaternion unitary upper Hessenberg reduction fixing `e₀`**: for every
`A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]`, there exists a unitary matrix `U` fixing the first
standard basis vector `Pi.single 0 1` such that `Uᴴ * A * U` is upper Hessenberg and
`A = U * (Uᴴ * A * U) * Uᴴ`. -/
theorem exists_quatUpperHessenberg_fixing_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ],
      U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) ∧
      U *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧
      (Uᴴ * A * U).IsUpperHessenberg ∧
      A = U * (Uᴴ * A * U) * Uᴴ := by
  induction n with
  | zero =>
    refine ⟨1, one_mem _, Matrix.one_mulVec _, ?_, by simp⟩
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    omega
  | succ m ih =>
    let v : Fin (m + 1) → ℍ[ℝ] := fun k ↦ A k.succ 0
    obtain ⟨P, hP, hPv⟩ := exists_unitary_conjTranspose_mulVec_eq_single_zero v
    have hW₁ : liftSucc P ∈ unitary (Matrix (Fin (m + 2)) (Fin (m + 2)) ℍ[ℝ]) :=
      liftSucc_mem_unitary hP
    let c : ℍ[ℝ] := ((‖WithLp.toLp 2 v‖ : ℝ) : ℍ[ℝ])
    have hB_col0 : (fun k : Fin (m + 1) ↦ ((liftSucc P)ᴴ * A * liftSucc P) k.succ 0) =
        Pi.single 0 c := by
      funext k
      rw [conj_liftSucc_succ_zero A P k]
      exact congr_fun hPv k
    obtain ⟨Q, hQ, hQe0, hQHess, -⟩ :=
      ih (((liftSucc P)ᴴ * A * liftSucc P).submatrix Fin.succ Fin.succ)
    obtain ⟨hQ_l, _⟩ := Unitary.mem_iff.mp hQ
    rw [Matrix.star_eq_conjTranspose] at hQ_l
    have hQHe0 : Qᴴ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      calc
        Qᴴ *ᵥ Pi.single 0 1 = Qᴴ *ᵥ (Q *ᵥ Pi.single 0 1) := by rw [hQe0]
        _ = (Qᴴ * Q) *ᵥ Pi.single 0 1 := by rw [Matrix.mulVec_mulVec]
        _ = Pi.single 0 1 := by rw [hQ_l, Matrix.one_mulVec]
    have hQHc : Qᴴ *ᵥ Pi.single 0 c = Pi.single 0 c := by
      have hsc : (Pi.single 0 c : Fin (m + 1) → ℍ[ℝ]) =
          fun k ↦ (Pi.single 0 1 : Fin (m + 1) → ℍ[ℝ]) k * c := by
        funext k
        by_cases hk : k = 0 <;> simp [hk]
      rw [hsc, mulVec_mul_scalar_right, hQHe0]
    have hW₂ : liftSucc Q ∈ unitary (Matrix (Fin (m + 2)) (Fin (m + 2)) ℍ[ℝ]) :=
      liftSucc_mem_unitary hQ
    let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℍ[ℝ] := liftSucc P * liftSucc Q
    have hU : U ∈ unitary (Matrix (Fin (m + 2)) (Fin (m + 2)) ℍ[ℝ]) := mul_mem hW₁ hW₂
    obtain ⟨_, hU_r⟩ := Unitary.mem_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at hU_r
    have hUe0 : U *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      rw [← Matrix.mulVec_mulVec, liftSucc_mulVec_single_zero, liftSucc_mulVec_single_zero]
    have hUHAU : Uᴴ * A * U = (liftSucc Q)ᴴ * ((liftSucc P)ᴴ * A * liftSucc P) * liftSucc Q := by
      simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    refine ⟨U, hU, hUe0, ?_, ?_⟩
    · rw [hUHAU, Matrix.isUpperHessenberg_fin_iff]
      intro i j
      refine Fin.cases ?_ ?_ j
      · refine Fin.cases ?_ ?_ i
        · intro hij
          omega
        · intro i₁
          refine Fin.cases ?_ ?_ i₁
          · intro hij
            simp only [Fin.val_zero, Fin.val_succ] at hij
            omega
          · intro i₂ _
            rw [conj_liftSucc_succ_zero _ Q i₂.succ, hB_col0, hQHc]
            simp
      · intro j'
        refine Fin.cases ?_ ?_ i
        · intro hij
          simp only [Fin.val_zero, Fin.val_succ] at hij
          omega
        · intro i' hij
          have hlt : (j' : ℕ) + 1 < (i' : ℕ) := by
            simp only [Fin.val_succ] at hij
            omega
          have hsub :=
            congr_fun₂ (conj_liftSucc_submatrix_succ ((liftSucc P)ᴴ * A * liftSucc P) Q) i' j'
          rw [Matrix.submatrix_apply] at hsub
          rw [hsub]
          exact Matrix.isUpperHessenberg_fin_iff.mp hQHess i' j' hlt
    · calc
        A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU_r, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]

/-- **Quaternion unitary upper Hessenberg reduction**: every square quaternion matrix
`A : Matrix (Fin n) (Fin n) ℍ[ℝ]` is unitarily similar to an upper Hessenberg matrix
`Uᴴ * A * U`. -/
theorem exists_quatUpperHessenberg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ U : Matrix (Fin n) (Fin n) ℍ[ℝ],
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      (Uᴴ * A * U).IsUpperHessenberg ∧
      A = U * (Uᴴ * A * U) * Uᴴ := by
  cases n with
  | zero =>
    refine ⟨(1 : Matrix (Fin 0) (Fin 0) ℍ[ℝ]), one_mem _, ?_, Matrix.ext fun i ↦ i.elim0⟩
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i
    exact i.elim0
  | succ m =>
    obtain ⟨U, hU, -, hHess, hA⟩ := exists_quatUpperHessenberg_fixing_zero A
    exact ⟨U, hU, hHess, hA⟩

/-- Real polynomial evaluation `Polynomial.aeval H p` commutes with `H` for any quaternion matrix
`H` and real polynomial `p : ℝ[X]`. -/
theorem aeval_mul_comm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) (p : ℝ[X]) :
    Polynomial.aeval H p * H = H * Polynomial.aeval H p := by
  have hpX : p * Polynomial.X = Polynomial.X * p := mul_comm p Polynomial.X
  calc
    Polynomial.aeval H p * H =
        Polynomial.aeval H p * Polynomial.aeval H (Polynomial.X : ℝ[X]) := by simp
    _ = Polynomial.aeval H (p * Polynomial.X) := (map_mul (Polynomial.aeval H) p Polynomial.X).symm
    _ = Polynomial.aeval H (Polynomial.X * p) := by rw [hpX]
    _ = H * Polynomial.aeval H p := by simp [map_mul]

/-- Unitary conjugation equivariance of real polynomial evaluation:
`Uᴴ * Polynomial.aeval H p * U = Polynomial.aeval (Uᴴ * H * U) p` for quaternionic unitary `U`. -/
theorem conjTranspose_mul_aeval_mul {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) (p : ℝ[X]) :
    Uᴴ * Polynomial.aeval H p * U = Polynomial.aeval (Uᴴ * H * U) p := by
  obtain ⟨hU_l, hU_r⟩ := Unitary.mem_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at hU_l hU_r
  let φ : Matrix (Fin n) (Fin n) ℍ[ℝ] →ₐ[ℝ] Matrix (Fin n) (Fin n) ℍ[ℝ] :=
    { toFun := fun M ↦ Uᴴ * M * U
      map_one' := by rw [Matrix.mul_one, hU_l]
      map_mul' := fun M N ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU_r, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, hU_l] }
  exact (Polynomial.aeval_algHom_apply φ H p).symm

/-- Forward unitary conjugation equivariance of real polynomial evaluation:
`U * Polynomial.aeval H p * Uᴴ = Polynomial.aeval (U * H * Uᴴ) p` for quaternionic unitary `U`. -/
theorem mul_aeval_mul_conjTranspose {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (H : Matrix (Fin n) (Fin n) ℍ[ℝ]) (p : ℝ[X]) :
    U * Polynomial.aeval H p * Uᴴ = Polynomial.aeval (U * H * Uᴴ) p := by
  have hUH : Uᴴ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  simpa using conjTranspose_mul_aeval_mul hUH H p

/-- If `Polynomial.aeval H p = Q * R` with `Q` unitary, then the QR-swept iterate
`H' = Qᴴ * H * Q` satisfies `Polynomial.aeval H' p = R * Q`. -/
theorem aeval_qrSweep_eq_mul_swap {n : ℕ}
    {H Q R : Matrix (Fin n) (Fin n) ℍ[ℝ]} {p : ℝ[X]}
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hQR : Polynomial.aeval H p = Q * R) :
    Polynomial.aeval (Qᴴ * H * Q) p = R * Q := by
  obtain ⟨hQ_l, _⟩ := Unitary.mem_iff.mp hQ
  rw [Matrix.star_eq_conjTranspose] at hQ_l
  rw [← conjTranspose_mul_aeval_mul hQ H p, hQR, ← Matrix.mul_assoc, hQ_l, Matrix.one_mul]

/-- **QR sweep similarity and polynomial factor-swap invariants**: if `A = U * H * Uᴴ` with `U`
unitary and `Polynomial.aeval H p = Q * R` with `Q` unitary, then `U' := U * Q` is unitary,
`H' := Qᴴ * H * Q` satisfies `A = U' * H' * U'ᴴ`, and `Polynomial.aeval H' p = R * Q`. -/
theorem qrSweep_similarity_invariants {n : ℕ}
    {A U H Q R : Matrix (Fin n) (Fin n) ℍ[ℝ]} {p : ℝ[X]}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hA : A = U * H * Uᴴ)
    (hQR : Polynomial.aeval H p = Q * R) :
    U * Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
      A = (U * Q) * (Qᴴ * H * Q) * (U * Q)ᴴ ∧
      Polynomial.aeval (Qᴴ * H * Q) p = R * Q := by
  obtain ⟨_, hQ_r⟩ := Unitary.mem_iff.mp hQ
  rw [Matrix.star_eq_conjTranspose] at hQ_r
  refine ⟨mul_mem hU hQ, ?_, aeval_qrSweep_eq_mul_swap hQ hQR⟩
  rw [hA, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Qᴴ, hQ_r, Matrix.one_mul, ← Matrix.mul_assoc Q Qᴴ, hQ_r, Matrix.one_mul]

private theorem isUpperHessenberg_mul_of_right_isUpperTriangular {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : A.IsUpperHessenberg) (hB : B.IsUpperTriangular) :
    (A * B).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hA ⊢
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : (k : ℕ) + 1 < (i : ℕ)
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := by
      simp only [Fin.lt_def]
      omega
    rw [hB hjk, mul_zero]

private theorem isUpperHessenberg_mul_of_left_isUpperTriangular {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperHessenberg) :
    (A * B).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hB ⊢
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k < i
  · rw [hA hki, zero_mul]
  · have hjk : (j : ℕ) + 1 < (k : ℕ) := by
      simp only [Fin.lt_def] at hki
      omega
    rw [hB k j hjk, mul_zero]

/-- For an upper-triangular quaternion matrix `R`, the complex determinant of `R.quatToComplex`
equals `∏ i, Quaternion.normSq (R i i)`. -/
theorem det_quatToComplex_of_isUpperTriangular {n : ℕ} {R : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hR : R.IsUpperTriangular) :
    R.quatToComplex.det = ∏ i : Fin n, ((Quaternion.normSq (R i i) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := finOneSumEquiv n
    let R₁₁ : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := Matrix.of fun _ _ ↦ R 0 0
    let R₁₂ : Matrix (Fin 1) (Fin n) ℍ[ℝ] := Matrix.of fun _ j ↦ R 0 j.succ
    let R₂₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := R.submatrix Fin.succ Fin.succ
    have hRre : Matrix.reindex e.symm e.symm R = Matrix.fromBlocks R₁₁ R₁₂ 0 R₂₂ := by
      refine Matrix.ext fun r s ↦ ?_
      rcases r with i | i <;> rcases s with j | j
      · fin_cases i; fin_cases j; simp [e, finOneSumEquiv, R₁₁]
      · fin_cases i; simp [e, finOneSumEquiv, R₁₂]
      · fin_cases j
        simp only [e, finOneSumEquiv, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hR (Fin.succ_pos i)
      · simp [e, finOneSumEquiv, R₂₂]
    have hdet_re : R.quatToComplex.det = (Matrix.reindex e.symm e.symm R).quatToComplex.det := by
      rw [Matrix.quatToComplex_reindex, Matrix.det_reindex_self]
    rw [hdet_re, hRre,
      ← Matrix.det_reindex_self (Equiv.sumSumSumComm (Fin 1) (Fin n) (Fin 1) (Fin n)),
      Matrix.reindex_sumSumSumComm_quatToComplex_fromBlocks, Matrix.quatToComplex_zero,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_quatToComplex_fin_one,
      ih (hR.submatrix_of_strictMono Fin.strictMono_succ), Fin.prod_univ_succ]
    rfl

private theorem diag_isUnit_of_isUpperTriangular_of_isUnit {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hR_tri : R.IsUpperTriangular) (hR_unit : IsUnit R) (i : Fin n) :
    IsUnit (R i i) := by
  obtain ⟨W, hRW⟩ := hR_unit.exists_right_inv
  have hdet_one : R.quatToComplex.det * W.quatToComplex.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.quatToComplex_mul, hRW, Matrix.quatToComplex_one,
      Matrix.det_one]
  have hdet_ne : R.quatToComplex.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet_one
  rw [det_quatToComplex_of_isUpperTriangular hR_tri] at hdet_ne
  have hns_ne : ((Quaternion.normSq (R i i) : ℝ) : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
  have hRii_ne : R i i ≠ 0 := fun h0 ↦ hns_ne (by simp [h0])
  exact IsUnit.mk0 (R i i) hRii_ne

/-- Over `ℍ[ℝ]`, the inverse of an invertible upper-triangular matrix `R` is upper triangular. -/
theorem isUpperTriangular_inv_of_isUpperTriangular {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hR_tri : R.IsUpperTriangular) (hR_unit : IsUnit R) :
    (↑hR_unit.unit⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]).IsUpperTriangular := by
  have hdiag : ∀ i : Fin n, IsUnit (R i i) :=
    diag_isUnit_of_isUpperTriangular_of_isUnit hR_tri hR_unit
  obtain ⟨V, hV_tri, hRV, _⟩ := hR_tri.exists_blockTriangular_inv_iff_forall_diag.mpr hdiag
  have hV_eq : (↑hR_unit.unit⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) = V := by
    calc
      (↑hR_unit.unit⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
          (↑hR_unit.unit⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * (R * V) := by rw [hRV, Matrix.mul_one]
      _ = ((↑hR_unit.unit⁻¹ : Matrix (Fin n) (Fin n) ℍ[ℝ]) * R) * V := (Matrix.mul_assoc _ _ _).symm
      _ = V := by rw [hR_unit.val_inv_mul, Matrix.one_mul]
  rwa [hV_eq]

/-- **Single real-shift Hessenberg preservation**: if `H` is upper Hessenberg and the shifted
matrix `H - algebraMap ℝ _ μ` admits an invertible QR factorization `Q * R` with `Q` unitary,
`R` upper triangular, and `IsUnit R`, then both `Q` and the QR-swept iterate `Qᴴ * H * Q` are
upper Hessenberg. -/
theorem isUpperHessenberg_qrSweep_of_real_shift {n : ℕ}
    {H Q R : Matrix (Fin n) (Fin n) ℍ[ℝ]} {μ : ℝ}
    (hH : H.IsUpperHessenberg)
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hR_tri : R.IsUpperTriangular)
    (hR_unit : IsUnit R)
    (hQR : H - algebraMap ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) μ = Q * R) :
    Q.IsUpperHessenberg ∧ (Qᴴ * H * Q).IsUpperHessenberg := by
  obtain ⟨hQ_l, _⟩ := Unitary.mem_iff.mp hQ
  rw [Matrix.star_eq_conjTranspose] at hQ_l
  let Rinv : Matrix (Fin n) (Fin n) ℍ[ℝ] := ↑hR_unit.unit⁻¹
  have hRinv_tri : Rinv.IsUpperTriangular :=
    isUpperTriangular_inv_of_isUpperTriangular hR_tri hR_unit
  have hshift_hess : (H - algebraMap ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) μ).IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff] at hH ⊢
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, hH i j hij, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero, sub_zero]
  have hQ_eq : Q = (H - algebraMap ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) μ) * Rinv := by
    rw [hQR, Matrix.mul_assoc, hR_unit.mul_val_inv, Matrix.mul_one]
  have hQ_hess : Q.IsUpperHessenberg := by
    rw [hQ_eq]
    exact isUpperHessenberg_mul_of_right_isUpperTriangular hshift_hess hRinv_tri
  have hH_eq : H = Q * R + algebraMap ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) μ :=
    sub_eq_iff_eq_add.mp hQR
  have hSweep_eq : Qᴴ * H * Q = R * Q + algebraMap ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) μ := by
    rw [hH_eq, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc Qᴴ Q R, hQ_l, Matrix.one_mul,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_l]
  have hRQ_hess : (R * Q).IsUpperHessenberg :=
    isUpperHessenberg_mul_of_left_isUpperTriangular hR_tri hQ_hess
  refine ⟨hQ_hess, ?_⟩
  rw [hSweep_eq, Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  have hne : i ≠ j := fun h ↦ by subst h; omega
  rw [Algebra.algebraMap_eq_smul_one, Matrix.add_apply,
    Matrix.isUpperHessenberg_fin_iff.mp hRQ_hess i j hij, Matrix.smul_apply,
    Matrix.one_apply_ne hne, smul_zero, add_zero]

/-- Variant of `isUpperHessenberg_qrSweep_of_real_shift` written with `H - μ • 1 = Q * R`. -/
theorem isUpperHessenberg_qrSweep_of_smul_shift {n : ℕ}
    {H Q R : Matrix (Fin n) (Fin n) ℍ[ℝ]} {μ : ℝ}
    (hH : H.IsUpperHessenberg)
    (hQ : Q ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hR_tri : R.IsUpperTriangular)
    (hR_unit : IsUnit R)
    (hQR : H - μ • (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) = Q * R) :
    Q.IsUpperHessenberg ∧ (Qᴴ * H * Q).IsUpperHessenberg :=
  isUpperHessenberg_qrSweep_of_real_shift hH hQ hR_tri hR_unit
    (by rwa [Algebra.algebraMap_eq_smul_one])

/-! ### 5. Concrete non-Hermitian `Fin 2` witness -/

/-- Concrete non-Hermitian `2 × 2` quaternion matrix in quaternion Schur form with genuinely
quaternionic superdiagonal entry `j + k` and distinct standardized eigenvalues `1 + i` and `2`,
certifying joint non-vacuity of `IsQuatSchurForm` and its spectral characterization. -/
theorem exists_nonHermitian_fin_two_isQuatSchurForm :
    ∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      ¬ T.IsHermitian ∧
      IsQuatSchurForm T ∧
      ¬ IsUnitQuatSimilar (T 0 0) (T 1 1) ∧
      (⟨1, 1, 0, 0⟩ : ℍ[ℝ]) ∈ T.rightEigenvalues ∧
      (⟨1, 0, 1, 0⟩ : ℍ[ℝ]) ∈ T.rightEigenvalues ∧
      (⟨2, 0, 0, 0⟩ : ℍ[ℝ]) ∈ T.rightEigenvalues := by
  let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then ⟨1, 1, 0, 0⟩ else ⟨0, 0, 1, 1⟩
      else
        if j = 0 then 0 else ⟨2, 0, 0, 0⟩
  have hSchur : IsQuatSchurForm T := by
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd hji (lt_irrefl _)
      · exact absurd hji (by decide)
      · rfl
      · exact absurd hji (lt_irrefl _)
    · fin_cases i <;> rw [isStandardComplex_iff_coords] <;> simp [T]
  refine ⟨T, ?_, hSchur, ?_, ?_, ?_, ?_⟩
  · intro hHerm
    have h10 := congr_fun₂ hHerm.eq 1 0
    have hfalse : (-1 : ℝ) = 0 := by
      simpa [T, Matrix.conjTranspose_apply] using congrArg QuaternionAlgebra.imJ h10
    norm_num at hfalse
  · rw [isUnitQuatSimilar_iff_eq_of_isStandardComplex
      (hSchur.isStandardComplex_diag 0) (hSchur.isStandardComplex_diag 1)]
    intro heq
    have hre : (1 : ℝ) = 2 := by
      simpa [T] using congrArg QuaternionAlgebra.re heq
    norm_num at hre
  · rw [mem_rightEigenvalues_of_isQuatSchurForm_iff hSchur
      (by rw [isStandardComplex_iff_coords]; simp)]
    exact ⟨0, rfl⟩
  · rw [mem_rightEigenvalues_of_isUpperTriangular_iff hSchur.isUpperTriangular]
    refine ⟨0, ?_⟩
    rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq]
    simp [T, Quaternion.normSq_def']
  · rw [mem_rightEigenvalues_of_isQuatSchurForm_iff hSchur
      (by rw [isStandardComplex_iff_coords]; simp)]
    exact ⟨1, rfl⟩

end Papers.arxiv_2511_02232
