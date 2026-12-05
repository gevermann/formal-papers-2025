module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi, "A
   Hidden Quantum Markov model framework for Entanglement and Topological Order in the AKLT
   Chain", arXiv:2512.18642 (v1), https://arxiv.org/abs/2512.18642. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18642.TransitionChannels
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.SchurMultiplier

/-!
# Symmetry Protection, Projective Representations, and Equivariance of AKLT HQMMs

Formalizes the symmetry-protected topological (SPT) order framework for the AKLT chain and its
hidden quantum Markov model (`akltHQMM`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18642.sphericalBasisChange`, `spin1RepOfSO3`,
  `unitary_akltMatrix_covariant`, `su2_akltMatrix_covariant`: spin-$1$ unitary representation of
  $\mathrm{SO}(3)$ via the Cartesian-to-spherical change of basis and exact AKLT MPS covariance.
* `Papers.arxiv_2512_18642.so3ProjectiveRep`, `isProjectiveRep_so3ProjectiveRep`,
  `so3ProjectiveRep_cohomologyClass_ne_zero`: normalized projective spin-$1/2$ representation of
  $\mathrm{SO}(3)$ via a section of `TauCeti.SU2.toSO3` and non-vanishing class in
  `TauCeti.schurMultiplier ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)`.
* `Papers.arxiv_2512_18642.akltEmissionExpectation_equivariant`, `akltEmissionDual_equivariant`:
  Theorem 5.1 and dual channel
  equivariance, specialized to $\mathrm{SU}(2)$, $\mathrm{SO}(3)$, and $D_2$.
* `Papers.arxiv_2512_18642.D2`, `d2VirtualMat`, `d2VirtualRep`, `d2FactorSet`,
  `isProjectiveRep_d2VirtualRep`, `d2VirtualRep_cohomologyClass_ne_zero`, `d2VirtualMat_sptIndex`,
  `d2PhysicalRep`: dihedral $D_2 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ projective
  representation, SPT invariant $\theta = -1$, non-trivial Schur multiplier class, and physical
  spin-$1$ covariance.
* `Papers.arxiv_2512_18642.exists_eq_Cov_row_counterexample`,
  `exists_eq_EOH2_equivariance_counterexample`, `exists_forwardMap_equivariance_counterexample`:
  concrete counterexamples for the Eq. 7, Eq. 20, and forward-map equivariance errata.

## Source correspondence

Formalizes Section 2.2 and Section 5 of `arXiv:2512.18642v1` (`HQMM_associated_with_AKLT.tex`).

## Formalization Notes

* `\label{eq:Cov}` (Eq. 7, lines 274 and 775 of `HQMM_associated_with_AKLT.tex`) writes the
  row sum $\sum_{k'} \rho(g)_{k k'} A_{k'} = \pi(g) A_k \pi(g)^\dagger$ rather than the column
  sum $\sum_{k'} \rho(g)_{k' k} A_{k'} = \pi(g) A_k \pi(g)^\dagger$. A concrete $\mathrm{SU}(2)$
  witness ($y$-rotation by $\pi/2$) shows the row-sum formula fails at $k = 0$.
* `\label{eq:EOH2}` (Eq. 20, line 771) repeats the swapped-index formula
  $\sum_{k,k'} \langle k' \rvert Y \lvert k \rangle A_k Z A_{k'}^\dagger$
  (`akltEmissionLiteralText`), which is not $\mathrm{SU}(2)$-equivariant at
  $g = \mathrm{diag}(e^{i\pi/4}, e^{-i\pi/4})$, $Z = I_2$, $Y = E_{01}$.
* Line 783 asserts equivariance of the forward map $E_{X,Y}(Z)$ (written with
  $\rho(g) X \rho(g)^\dagger$ in the virtual slot, and even after correcting to
  $\pi(g) X \pi(g)^\dagger$), which fails for $g = d2Gz$ ($\pi$-rotation about $z$) at
  $X = \sigma^z$, $Y = I_3$, $Z = I_2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18642

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix

/-! ### Part 1: Spin-1 Representation, Spherical Basis Change, and AKLT Covariance -/

section Spin1Covariance

private lemma sqrt2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt2_inv_sq_c : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2⁻¹ : ℂ) := by
  rw [sqrt2_sq_c]

private lemma sqrt2_inv_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
  rw [← sq, inv_pow, sqrt2_sq_c]

/-- Unitary change-of-basis matrix $C \in \mathrm{U}(3)$ from the Cartesian Pauli basis
$\{x, y, z\}$ to the spherical spin-$1$ basis $\{+, 0, -\}$: columns
$(1/\sqrt{2}, i/\sqrt{2}, 0)^T$, $(0, 0, 1)^T$, and $(-1/\sqrt{2}, i/\sqrt{2}, 0)^T$. -/
def sphericalBasisChange : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.sqrt 2 : ℂ)⁻¹, 0, -(Real.sqrt 2 : ℂ)⁻¹;
     I * (Real.sqrt 2 : ℂ)⁻¹, 0, I * (Real.sqrt 2 : ℂ)⁻¹;
     0, 1, 0]

theorem sphericalBasisChange_def :
    sphericalBasisChange =
      !![(Real.sqrt 2 : ℂ)⁻¹, 0, -(Real.sqrt 2 : ℂ)⁻¹;
         I * (Real.sqrt 2 : ℂ)⁻¹, 0, I * (Real.sqrt 2 : ℂ)⁻¹;
         0, 1, 0] := by rfl

@[simp, grind =]
theorem sphericalBasisChange_apply (i j : Fin 3) :
    sphericalBasisChange i j =
      if i = 0 ∧ j = 0 then (Real.sqrt 2 : ℂ)⁻¹
      else if i = 0 ∧ j = 2 then -(Real.sqrt 2 : ℂ)⁻¹
      else if i = 1 ∧ (j = 0 ∨ j = 2) then I * (Real.sqrt 2 : ℂ)⁻¹
      else if i = 2 ∧ j = 1 then 1 else 0 := by
  rw [sphericalBasisChange_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `sphericalBasisChangeᴴ * sphericalBasisChange = 1`. -/
theorem sphericalBasisChange_conjTranspose_mul_self :
    sphericalBasisChangeᴴ * sphericalBasisChange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_three,
      sphericalBasisChange_apply] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c, Complex.I_sq]

/-- `sphericalBasisChange * sphericalBasisChangeᴴ = 1`. -/
theorem sphericalBasisChange_mul_conjTranspose :
    sphericalBasisChange * sphericalBasisChangeᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_three,
      sphericalBasisChange_apply] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c, Complex.I_sq]

/-- `sphericalBasisChange` lies in the unitary group $\mathrm{U}(3)$. -/
theorem sphericalBasisChange_mem_unitaryGroup :
    sphericalBasisChange ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr sphericalBasisChange_mul_conjTranspose

/-- Expansion of the AKLT MPS matrices `akltMatrix k` in the Cartesian Pauli basis via
`sphericalBasisChange`. -/
theorem akltMatrix_eq_sum_pauli (k : Fin 3) :
    akltMatrix k =
      ∑ a : Fin 3, sphericalBasisChange a k • (Real.sqrt (1 / 3) : ℂ) •
        TauCeti.pauli (Pi.single a 1) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, TauCeti.pauli_apply] <;>
    field_simp [hs2] <;> norm_num [Complex.I_sq, sqrt2_sq_c]

private lemma ofReal_map_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma ofReal_map_mem_unitaryGroup (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hRR : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp R.2.1
  have hct : ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)ᴴ =
      ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).map Complex.ofReal := by
    ext i j; simp
  rw [hct, ← ofReal_map_mul, hRR]
  ext i j; simp [Matrix.one_apply, apply_ite Complex.ofReal]

/-- The spin-$1$ unitary representation $\mathrm{SO}(3) \to^* \mathrm{U}(3)$ obtained by
conjugating the real defining representation of $\mathrm{SO}(3)$ into the spherical basis
`sphericalBasisChange`. -/
def spin1RepOfSO3 :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun R :=
    ⟨sphericalBasisChangeᴴ * (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
        sphericalBasisChange, by
      have hR := ofReal_map_mem_unitaryGroup R
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hR ⊢
      have hU := sphericalBasisChange_conjTranspose_mul_self
      have hU' := sphericalBasisChange_mul_conjTranspose
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc sphericalBasisChange sphericalBasisChangeᴴ, hU', Matrix.one_mul,
        ← Matrix.mul_assoc ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)ᴴ
          ((R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal), hR, Matrix.one_mul, hU]⟩
  map_one' := by
    ext i j
    have h1 : ((1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext a b; simp [Matrix.one_apply, apply_ite Complex.ofReal]
    simp [OneMemClass.coe_one, h1, sphericalBasisChange_conjTranspose_mul_self]
  map_mul' R₁ R₂ := by
    ext i j
    have hm : ((R₁ * R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal =
        ((R₁ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
          ((R₂ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) := by
      rw [Submonoid.coe_mul, ofReal_map_mul]
    have hmul : sphericalBasisChangeᴴ *
          (((R₁ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
            ((R₂ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)) * sphericalBasisChange =
        (sphericalBasisChangeᴴ * ((R₁ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
          sphericalBasisChange) *
          (sphericalBasisChangeᴴ * ((R₂ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
            sphericalBasisChange) := by
      calc sphericalBasisChangeᴴ *
              (((R₁ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
                ((R₂ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal)) * sphericalBasisChange
          = sphericalBasisChangeᴴ * ((R₁ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
              (sphericalBasisChange * sphericalBasisChangeᴴ) *
              ((R₂ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) * sphericalBasisChange := by
              rw [sphericalBasisChange_mul_conjTranspose, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = (sphericalBasisChangeᴴ * ((R₁ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
              sphericalBasisChange) *
              (sphericalBasisChangeᴴ * ((R₂ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
                sphericalBasisChange) := by
              simp only [Matrix.mul_assoc]
    change (sphericalBasisChangeᴴ *
        (((R₁ * R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) * sphericalBasisChange) i j =
      ((sphericalBasisChangeᴴ * ((R₁ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
          sphericalBasisChange) *
        (sphericalBasisChangeᴴ * ((R₂ : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal) *
          sphericalBasisChange)) i j
    rw [hm]
    exact congrFun (congrFun hmul i) j

theorem spin1RepOfSO3_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (spin1RepOfSO3 R : Matrix (Fin 3) (Fin 3) ℂ) =
      sphericalBasisChangeᴴ * (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
        sphericalBasisChange := by rfl

@[simp, grind =]
theorem coe_spin1RepOfSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (spin1RepOfSO3 R : Matrix (Fin 3) (Fin 3) ℂ) =
      sphericalBasisChangeᴴ * (R : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
        sphericalBasisChange := by rfl

private lemma pauli_mulVec_single (R : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) :
    TauCeti.pauli (R *ᵥ Pi.single a 1) =
      ∑ b : Fin 3, (R b a : ℂ) • TauCeti.pauli (Pi.single b 1) := by
  have hvec : R *ᵥ Pi.single a (1 : ℝ) = ∑ b : Fin 3, R b a • Pi.single b 1 := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul]
  ext i j
  simp [smul_eq_mul]

/-- Exact AKLT MPS covariance under any unitary $U \in \mathrm{U}(2)$ paired with
$\rho(U) = \mathrm{spin1RepOfSO3}(\mathrm{pauliRotationHom}(U)) \in \mathrm{U}(3)$. -/
theorem unitary_akltMatrix_covariant (U : Matrix.unitaryGroup (Fin 2) ℂ) (k : Fin 3) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ m : Fin 3,
        (spin1RepOfSO3 (TauCeti.pauliRotationHom U) : Matrix (Fin 3) (Fin 3) ℂ) m k •
          akltMatrix m := by
  rw [akltMatrix_eq_sum_pauli k]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  have hconj (a : Fin 3) :
      (U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli (Pi.single a 1) *
          (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        ∑ b : Fin 3,
          ((TauCeti.pauliRotationHom U : Matrix (Fin 3) (Fin 3) ℝ) b a : ℂ) •
            TauCeti.pauli (Pi.single b 1) := by
    have hp := TauCeti.pauli_pauliRotation_mulVec U (Pi.single a 1)
    rw [Matrix.star_eq_conjTranspose] at hp
    rw [← hp, TauCeti.coe_pauliRotationHom, pauli_mulVec_single]
  simp_rw [hconj, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hleft :
      ∑ b : Fin 3, ∑ a : Fin 3,
          (sphericalBasisChange a k * ((Real.sqrt (1 / 3) : ℂ) *
            ((TauCeti.pauliRotationHom U : Matrix (Fin 3) (Fin 3) ℝ) b a : ℂ))) •
            TauCeti.pauli (Pi.single b 1) =
        ∑ b : Fin 3,
          ((TauCeti.pauliRotationHom U : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
            sphericalBasisChange) b k • (Real.sqrt (1 / 3) : ℂ) •
              TauCeti.pauli (Pi.single b 1) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_smul]
    simp only [Matrix.mul_apply, Matrix.map_apply, smul_smul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hR_eq :
      (TauCeti.pauliRotationHom U : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal *
          sphericalBasisChange =
        sphericalBasisChange *
          (spin1RepOfSO3 (TauCeti.pauliRotationHom U) : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [coe_spin1RepOfSO3]
    simp only [← Matrix.mul_assoc]
    rw [sphericalBasisChange_mul_conjTranspose, Matrix.one_mul]
  rw [hleft, hR_eq]
  have hrhs :
      ∑ b : Fin 3,
          (sphericalBasisChange *
            (spin1RepOfSO3 (TauCeti.pauliRotationHom U) : Matrix (Fin 3) (Fin 3) ℂ)) b k •
            (Real.sqrt (1 / 3) : ℂ) • TauCeti.pauli (Pi.single b 1) =
        ∑ b : Fin 3, ∑ m : Fin 3,
          (sphericalBasisChange b m *
            (spin1RepOfSO3 (TauCeti.pauliRotationHom U) : Matrix (Fin 3) (Fin 3) ℂ) m k *
            (Real.sqrt (1 / 3) : ℂ)) • TauCeti.pauli (Pi.single b 1) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [akltMatrix_eq_sum_pauli m, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm (sphericalBasisChange b m), mul_assoc]

/-- Exact AKLT MPS covariance for $g \in \mathrm{SU}(2)$ acting via `TauCeti.SU2.toSO3`. -/
theorem su2_akltMatrix_covariant (g : TauCeti.SU2) (k : Fin 3) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ m : Fin 3,
        (spin1RepOfSO3 (TauCeti.SU2.toSO3 g) : Matrix (Fin 3) (Fin 3) ℂ) m k •
          akltMatrix m := by
  have hto : TauCeti.SU2.toSO3 g =
      TauCeti.pauliRotationHom
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) :=
    Subtype.ext ((TauCeti.SU2.coe_toSO3 g).trans (TauCeti.coe_pauliRotationHom _).symm)
  rw [hto]
  exact unitary_akltMatrix_covariant
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) k

end Spin1Covariance

/-! ### Part 2: Projective SO(3) Spin-1/2 Representation and Non-Trivial Schur Class -/

section SO3ProjectiveRep

/-- Complex linear automorphism of `n → ℂ` induced by a unitary matrix $U \in \mathrm{U}(n)$. -/
def matrixEquivOfUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) where
  toFun v := (U : Matrix n n ℂ) *ᵥ v
  invFun v := (U : Matrix n n ℂ)ᴴ *ᵥ v
  left_inv v := by
    have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    change (U : Matrix n n ℂ)ᴴ *ᵥ ((U : Matrix n n ℂ) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  right_inv v := by
    have hU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    change (U : Matrix n n ℂ) *ᵥ ((U : Matrix n n ℂ)ᴴ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add _
  map_smul' c v := by simp [Matrix.mulVec_smul]

@[simp, grind =]
theorem matrixEquivOfUnitary_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    matrixEquivOfUnitary U v = (U : Matrix n n ℂ) *ᵥ v := by rfl

@[simp, grind =]
theorem matrixEquivOfUnitary_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (v : n → ℂ) :
    (matrixEquivOfUnitary U).symm v = (U : Matrix n n ℂ)ᴴ *ᵥ v := by rfl

@[simp, grind =]
theorem matrixEquivOfUnitary_one {n : Type*} [Fintype n] [DecidableEq n] :
    matrixEquivOfUnitary (1 : Matrix.unitaryGroup n ℂ) = 1 := by
  ext v i; simp [OneMemClass.coe_one]

/-- Normalized section $r \mapsto \tilde{r} \in \mathrm{SU}(2)$ of `TauCeti.SU2.toSO3` satisfying
`so3Lift 1 = 1`. -/
def so3Lift (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : TauCeti.SU2 :=
  if _ : r = 1 then 1 else Classical.choose (TauCeti.SU2.toSO3_surjective r)

theorem so3Lift_def (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3Lift r = if _ : r = 1 then 1 else Classical.choose (TauCeti.SU2.toSO3_surjective r) := by
  rfl

@[simp, grind =]
theorem so3Lift_one : so3Lift 1 = 1 := by
  simp [so3Lift]

@[simp, grind =]
theorem toSO3_so3Lift (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    TauCeti.SU2.toSO3 (so3Lift r) = r := by
  by_cases hr : r = 1
  · simp [so3Lift, hr]
  · simp only [so3Lift, hr, ↓reduceDIte]
    exact Classical.choose_spec (TauCeti.SU2.toSO3_surjective r)

private lemma so3Lift_mul_eq_or_neg (r₁ r₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((so3Lift r₁ * so3Lift r₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        (so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ) ∨
      ((so3Lift r₁ * so3Lift r₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        -(so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hker : TauCeti.SU2.toSO3 ((so3Lift r₁ * so3Lift r₂) * (so3Lift (r₁ * r₂))⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, toSO3_so3Lift, toSO3_so3Lift, toSO3_so3Lift, mul_inv_cancel]
  have hcancel :
      (((so3Lift r₁ * so3Lift r₂) * (so3Lift (r₁ * r₂))⁻¹ : TauCeti.SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) * (so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((so3Lift r₁ * so3Lift r₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Submonoid.coe_mul, inv_mul_cancel_right]
  rcases (TauCeti.SU2.toSO3_eq_one_iff _).mp hker with h1 | hneg1
  · left; rw [← hcancel, h1, Matrix.one_mul]
  · right; rw [← hcancel, hneg1, Matrix.neg_mul, Matrix.one_mul]

/-- The $\{\pm 1\}$-valued $2$-cocycle associated to the normalized section `so3Lift`. -/
def so3FactorSet (r₁ r₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℂˣ :=
  if ((so3Lift r₁ * so3Lift r₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ)
  then 1 else -1

theorem so3FactorSet_def (r₁ r₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3FactorSet r₁ r₂ =
      if ((so3Lift r₁ * so3Lift r₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          (so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ)
      then 1 else -1 := by rfl

/-- `so3FactorSet` takes values in `{1, -1}`. -/
theorem so3FactorSet_eq_one_or_neg_one (r₁ r₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3FactorSet r₁ r₂ = 1 ∨ so3FactorSet r₁ r₂ = -1 := by
  rw [so3FactorSet_def]; split_ifs <;> simp

/-- Projective spin-$1/2$ representation of $\mathrm{SO}(3)$ on $\mathbb{C}^2$ induced by the
section `so3Lift`. -/
def so3ProjectiveRep (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  matrixEquivOfUnitary
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup (so3Lift r))

theorem so3ProjectiveRep_def (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3ProjectiveRep r =
      matrixEquivOfUnitary
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup (so3Lift r)) := by rfl

@[simp, grind =]
theorem so3ProjectiveRep_apply (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 2 → ℂ) :
    so3ProjectiveRep r v = (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by rfl

private lemma so3Lift_akltMatrix_covariant
    (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Fin 3) :
    (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k *
        (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ m : Fin 3, (spin1RepOfSO3 r : Matrix (Fin 3) (Fin 3) ℂ) m k • akltMatrix m := by
  have h := su2_akltMatrix_covariant (so3Lift r) k
  rwa [toSO3_so3Lift] at h

/-- `so3ProjectiveRep` is a projective representation of $\mathrm{SO}(3)$ with factor set
`so3FactorSet`. -/
theorem isProjectiveRep_so3ProjectiveRep :
    TauCeti.IsProjectiveRep so3ProjectiveRep so3FactorSet := by
  refine TauCeti.IsProjectiveRep.of_map_one_mul_apply ?_ ?_
  · ext v i
    simp [so3ProjectiveRep_apply, OneMemClass.coe_one]
  · intro r₁ r₂ v
    rw [so3ProjectiveRep_apply, so3ProjectiveRep_apply, so3ProjectiveRep_apply,
      Matrix.mulVec_mulVec, ← Submonoid.coe_mul, so3FactorSet_def]
    rcases so3Lift_mul_eq_or_neg r₁ r₂ with h | h
    · simp [h]
    · have hne : ((so3Lift r₁ * so3Lift r₂ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) ≠
          (so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ) := by
        intro heq
        have hzero : (so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
          have hs := heq.symm.trans h
          have h2 : (2 : ℂ) • (so3Lift (r₁ * r₂) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
            rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hs
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp (so3Lift (r₁ * r₂)).2).2
        rw [hzero, Matrix.det_zero] at hdet
        norm_num at hdet
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), h, Units.val_neg, Units.val_one,
        Matrix.neg_mulVec, neg_one_smul]

private lemma ne_zero_cohomologyClass_of_anticomm {G : Type} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {ρ : G → V ≃ₗ[ℂ] V} {α : G → G → ℂˣ}
    [FaithfulSMul ℂˣ V] (h : TauCeti.IsProjectiveRep ρ α) {g₁ g₂ : G}
    (hcomm : g₁ * g₂ = g₂ * g₁) {v : V} (hv : v ≠ 0)
    (hanti : ρ g₁ (ρ g₂ v) = -(ρ g₂ (ρ g₁ v))) :
    h.cohomologyClass ≠ 0 := by
  intro hzero
  obtain ⟨c, π, hc⟩ := (TauCeti.IsProjectiveRep.cohomologyClass_eq_zero_iff h).mp hzero
  have h12 : ρ g₁ (ρ g₂ v) = ((c g₁ : ℂ) * (c g₂ : ℂ)) • π (g₁ * g₂) v := by
    rw [hc g₁, hc g₂, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.smulOfUnit_apply, LinearEquiv.smulOfUnit_apply, map_smul, smul_smul,
      map_mul, mul_apply_eq_comp]
  have h21 : ρ g₂ (ρ g₁ v) = ((c g₂ : ℂ) * (c g₁ : ℂ)) • π (g₂ * g₁) v := by
    rw [hc g₂, hc g₁, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.smulOfUnit_apply, LinearEquiv.smulOfUnit_apply, map_smul, smul_smul,
      map_mul, mul_apply_eq_comp]
  have heq : ρ g₁ (ρ g₂ v) = ρ g₂ (ρ g₁ v) := by
    rw [h12, h21, mul_comm (c g₁ : ℂ) (c g₂ : ℂ), hcomm]
  have hzero_vec : ρ g₂ (ρ g₁ v) = 0 := by
    have h2 : (2 : ℂ) • ρ g₂ (ρ g₁ v) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (heq.symm.trans hanti)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact hv ((ρ g₁).map_eq_zero_iff.mp ((ρ g₂).map_eq_zero_iff.mp hzero_vec))

private lemma su2_uY_mem : !![(0 : ℂ), 1; -1, 0] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]

private lemma su2_uZ_mem : !![(I : ℂ), 0; 0, -I] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]

private lemma ketUp_ne_zero : ketUp ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

private lemma so3Lift_eq_or_neg_of_toSO3_eq {r : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {u : TauCeti.SU2} (hu : TauCeti.SU2.toSO3 u = r) :
    (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) = (u : Matrix (Fin 2) (Fin 2) ℂ) ∨
      (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) = -(u : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hker : TauCeti.SU2.toSO3 (so3Lift r * u⁻¹) = 1 := by
    rw [map_mul, map_inv, toSO3_so3Lift, hu, mul_inv_cancel]
  have hcancel :
      ((so3Lift r * u⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
          (u : Matrix (Fin 2) (Fin 2) ℂ) =
        (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Submonoid.coe_mul, inv_mul_cancel_right]
  rcases (TauCeti.SU2.toSO3_eq_one_iff _).mp hker with h1 | hneg1
  · left; rw [← hcancel, h1, Matrix.one_mul]
  · right; rw [← hcancel, hneg1, Matrix.neg_mul, Matrix.one_mul]

/-- The projective spin-$1/2$ representation `so3ProjectiveRep` has non-trivial cohomology
class in $H^2(\mathrm{SO}(3), \mathbb{C}^\times) = \mathrm{TauCeti.schurMultiplier}\;\mathbb{C}\;
\mathrm{SO}(3)$. -/
theorem so3ProjectiveRep_cohomologyClass_ne_zero :
    isProjectiveRep_so3ProjectiveRep.cohomologyClass ≠ 0 := by
  let uY : TauCeti.SU2 := ⟨!![(0 : ℂ), 1; -1, 0], su2_uY_mem⟩
  let uZ : TauCeti.SU2 := ⟨!![(I : ℂ), 0; 0, -I], su2_uZ_mem⟩
  have huYZ_mat : (uY : Matrix (Fin 2) (Fin 2) ℂ) * (uZ : Matrix (Fin 2) (Fin 2) ℂ) =
      -((uZ : Matrix (Fin 2) (Fin 2) ℂ) * (uY : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [uY, uZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hcomm : TauCeti.SU2.toSO3 uY * TauCeti.SU2.toSO3 uZ =
      TauCeti.SU2.toSO3 uZ * TauCeti.SU2.toSO3 uY := by
    have hker : TauCeti.SU2.toSO3 ((uY * uZ) * (uZ * uY)⁻¹) = 1 := by
      refine (TauCeti.SU2.toSO3_eq_one_iff _).mpr (Or.inr ?_)
      have hsub : ((uY * uZ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
          -((uZ * uY : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
        simpa [Submonoid.coe_mul] using huYZ_mat
      rw [Submonoid.coe_mul, hsub, Matrix.neg_mul, ← Submonoid.coe_mul, mul_inv_cancel,
        OneMemClass.coe_one]
    rw [map_mul, map_mul, map_inv, map_mul] at hker
    exact eq_of_mul_inv_eq_one hker
  have hanti :
      so3ProjectiveRep (TauCeti.SU2.toSO3 uY) (so3ProjectiveRep (TauCeti.SU2.toSO3 uZ) ketUp) =
        -(so3ProjectiveRep (TauCeti.SU2.toSO3 uZ)
          (so3ProjectiveRep (TauCeti.SU2.toSO3 uY) ketUp)) := by
    rw [so3ProjectiveRep_apply, so3ProjectiveRep_apply, so3ProjectiveRep_apply,
      so3ProjectiveRep_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat :
        (so3Lift (TauCeti.SU2.toSO3 uY) : Matrix (Fin 2) (Fin 2) ℂ) *
            (so3Lift (TauCeti.SU2.toSO3 uZ) : Matrix (Fin 2) (Fin 2) ℂ) =
          -((so3Lift (TauCeti.SU2.toSO3 uZ) : Matrix (Fin 2) (Fin 2) ℂ) *
            (so3Lift (TauCeti.SU2.toSO3 uY) : Matrix (Fin 2) (Fin 2) ℂ)) := by
      rcases so3Lift_eq_or_neg_of_toSO3_eq (rfl : TauCeti.SU2.toSO3 uY = _) with hY | hY <;>
        rcases so3Lift_eq_or_neg_of_toSO3_eq (rfl : TauCeti.SU2.toSO3 uZ = _) with hZ | hZ <;>
        simp [hY, hZ, huYZ_mat]
    rw [hmat, Matrix.neg_mulVec]
  exact ne_zero_cohomologyClass_of_anticomm isProjectiveRep_so3ProjectiveRep hcomm ketUp_ne_zero
    hanti

end SO3ProjectiveRep

/-! ### Part 3: Theorem 5.1 — Equivariance of Emission Expectation and Dual Channel -/

section EmissionEquivariance

private lemma kronecker_mul_emissionIsometry
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (R : Matrix.unitaryGroup (Fin 3) ℂ)
    (hcov : ∀ k : Fin 3,
      (U : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        ∑ m : Fin 3, (R : Matrix (Fin 3) (Fin 3) ℂ) m k • akltMatrix m) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (R : Matrix (Fin 3) (Fin 3) ℂ)) * emissionIsometry =
      emissionIsometry * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hU_left : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hR_right : (R : Matrix (Fin 3) (Fin 3) ℂ) * (R : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp R.2
  have hcov_ct (k : Fin 3) :
      (U : Matrix (Fin 2) (Fin 2) ℂ) * (akltMatrix k)ᴴ =
        ∑ m : Fin 3,
          star ((R : Matrix (Fin 3) (Fin 3) ℂ) m k) •
            ((akltMatrix m)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hct := congrArg Matrix.conjTranspose (hcov k)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.mul_assoc] at hct
    have hmul := congrArg (· * (U : Matrix (Fin 2) (Fin 2) ℂ)) hct
    simp only [Matrix.mul_assoc, hU_left, Matrix.mul_one, Matrix.sum_mul, Matrix.smul_mul] at hmul
    exact hmul
  have hsum (m' : Fin 3) :
      ∑ k : Fin 3,
          (R : Matrix (Fin 3) (Fin 3) ℂ) m' k •
            ((U : Matrix (Fin 2) (Fin 2) ℂ) * (akltMatrix k)ᴴ) =
        (akltMatrix m')ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp_rw [hcov_ct, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hdelta (m : Fin 3) :
        ∑ k : Fin 3,
            (R : Matrix (Fin 3) (Fin 3) ℂ) m' k * star ((R : Matrix (Fin 3) (Fin 3) ℂ) m k) =
          if m' = m then 1 else 0 := by
      have h := congrFun (congrFun hR_right m') m
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [← Finset.sum_smul, hdelta]
    simp
  ext ⟨s, m'⟩ j
  have hl :
      (((U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (R : Matrix (Fin 3) (Fin 3) ℂ)) *
          emissionIsometry) (s, m') j =
        (∑ k : Fin 3,
          (R : Matrix (Fin 3) (Fin 3) ℂ) m' k •
            ((U : Matrix (Fin 2) (Fin 2) ℂ) * (akltMatrix k)ᴴ)) s j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
      emissionIsometry_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hl, hsum m']
  simp only [Matrix.mul_apply, emissionIsometry_apply]

private lemma emissionIsometry_intertwine_conjTranspose
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (R : Matrix.unitaryGroup (Fin 3) ℂ)
    (hcov : ∀ k : Fin 3,
      (U : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        ∑ m : Fin 3, (R : Matrix (Fin 3) (Fin 3) ℂ) m k • akltMatrix m) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (R : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) * emissionIsometry =
      emissionIsometry * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hW := kronecker_mul_emissionIsometry U R hcov
  have hU_right : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_left : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hR_left : (R : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (R : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp R.2
  have hmul := congrArg
    (fun M ↦ ((U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (R : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) * M *
      (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) hW
  simp only [← Matrix.mul_assoc] at hmul
  rw [← Matrix.mul_kronecker_mul, hU_left, hR_left, Matrix.one_kronecker_one, Matrix.one_mul]
    at hmul
  simp only [Matrix.mul_assoc, hU_right, Matrix.mul_one] at hmul
  exact hmul.symm

private lemma kronecker_conjTranspose
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [star_mul, mul_comm]

/-- Bipartite equivariance of `akltEmissionExpectation` under any unitary representations
satisfying AKLT covariance. -/
theorem akltEmissionExpectation_equivariant_bipartite {G : Type*}
    (ρ : G → Matrix.unitaryGroup (Fin 3) ℂ)
    (π : G → Matrix.unitaryGroup (Fin 2) ℂ)
    (hcov : ∀ (g : G) (k : Fin 3),
      (π g : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        ∑ m : Fin 3, (ρ g : Matrix (Fin 3) (Fin 3) ℂ) m k • akltMatrix m)
    (g : G) (M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    akltEmissionExpectation
        (((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)) * M *
          ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)) =
      (π g : Matrix (Fin 2) (Fin 2) ℂ) * akltEmissionExpectation M *
        (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hW1 := emissionIsometry_intertwine_conjTranspose (π g) (ρ g) (hcov g)
  have hW2 :
      emissionIsometryᴴ *
          ((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)) =
        (π g : Matrix (Fin 2) (Fin 2) ℂ) * emissionIsometryᴴ := by
    have h := congrArg Matrix.conjTranspose hW1
    simpa [Matrix.conjTranspose_mul, kronecker_conjTranspose] using h
  rw [akltEmissionExpectation_apply, akltEmissionExpectation_apply]
  calc emissionIsometryᴴ *
          (((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)) * M *
            ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)) *
          emissionIsometry
      = (emissionIsometryᴴ *
            ((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ))) * M *
          (((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) *
            emissionIsometry) := by simp only [Matrix.mul_assoc]
    _ = ((π g : Matrix (Fin 2) (Fin 2) ℂ) * emissionIsometryᴴ) * M *
          (emissionIsometry * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by rw [hW1, hW2]
    _ = (π g : Matrix (Fin 2) (Fin 2) ℂ) * (emissionIsometryᴴ * M * emissionIsometry) *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by simp only [Matrix.mul_assoc]

/-- $G$-equivariance of `akltEmissionExpectation` on Kronecker products $X \otimes Y$ under AKLT
covariance. -/
theorem akltEmissionExpectation_equivariant {G : Type*}
    (ρ : G → Matrix.unitaryGroup (Fin 3) ℂ)
    (π : G → Matrix.unitaryGroup (Fin 2) ℂ)
    (hcov : ∀ (g : G) (k : Fin 3),
      (π g : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        ∑ m : Fin 3, (ρ g : Matrix (Fin 3) (Fin 3) ℂ) m k • akltMatrix m)
    (g : G) (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltEmissionExpectation
        (((π g : Matrix (Fin 2) (Fin 2) ℂ) * X * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ⊗ₖ
          ((ρ g : Matrix (Fin 3) (Fin 3) ℂ) * Y * (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)) =
      (π g : Matrix (Fin 2) (Fin 2) ℂ) * akltEmissionExpectation (X ⊗ₖ Y) *
        (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hk :
      ((π g : Matrix (Fin 2) (Fin 2) ℂ) * X * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ⊗ₖ
          ((ρ g : Matrix (Fin 3) (Fin 3) ℂ) * Y * (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) =
        ((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)) * (X ⊗ₖ Y) *
          ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) := by
    simp only [Matrix.mul_kronecker_mul]
  rw [hk]
  exact akltEmissionExpectation_equivariant_bipartite ρ π hcov g (X ⊗ₖ Y)

/-- Dual emission channel equivariance:
$\mathcal{E}_{O,H}^*(\pi(g) \sigma \pi(g)^\dagger) =
(\pi(g) \otimes \rho(g)) \mathcal{E}_{O,H}^*(\sigma) (\pi(g)^\dagger \otimes \rho(g)^\dagger)$. -/
theorem akltEmissionDual_equivariant {G : Type*}
    (ρ : G → Matrix.unitaryGroup (Fin 3) ℂ)
    (π : G → Matrix.unitaryGroup (Fin 2) ℂ)
    (hcov : ∀ (g : G) (k : Fin 3),
      (π g : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        ∑ m : Fin 3, (ρ g : Matrix (Fin 3) (Fin 3) ℂ) m k • akltMatrix m)
    (g : G) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEmissionDual
        ((π g : Matrix (Fin 2) (Fin 2) ℂ) * σ * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      ((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)) *
        akltEmissionDual σ *
        ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) := by
  have hW1 := kronecker_mul_emissionIsometry (π g) (ρ g) (hcov g)
  have hW2 :
      (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * emissionIsometryᴴ =
        emissionIsometryᴴ *
          ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) := by
    have h := congrArg Matrix.conjTranspose hW1
    simpa [Matrix.conjTranspose_mul, kronecker_conjTranspose] using h.symm
  rw [akltEmissionDual_apply, akltEmissionDual_apply]
  calc emissionIsometry *
          ((π g : Matrix (Fin 2) (Fin 2) ℂ) * σ * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *
          emissionIsometryᴴ
      = (emissionIsometry * (π g : Matrix (Fin 2) (Fin 2) ℂ)) * σ *
          ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * emissionIsometryᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)) *
            emissionIsometry) * σ *
          (emissionIsometryᴴ *
            ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)) := by
          rw [hW1, hW2]
    _ = ((π g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)) *
          (emissionIsometry * σ * emissionIsometryᴴ) *
          ((π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]

/-- Specialization of `akltEmissionExpectation` equivariance to $\mathrm{SU}(2)$. -/
theorem su2_akltEmissionExpectation_equivariant (g : TauCeti.SU2)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltEmissionExpectation
        (((g : Matrix (Fin 2) (Fin 2) ℂ) * X * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ⊗ₖ
          ((spin1RepOfSO3 (TauCeti.SU2.toSO3 g) : Matrix (Fin 3) (Fin 3) ℂ) * Y *
            (spin1RepOfSO3 (TauCeti.SU2.toSO3 g) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * akltEmissionExpectation (X ⊗ₖ Y) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  akltEmissionExpectation_equivariant
    (fun h ↦ spin1RepOfSO3 (TauCeti.SU2.toSO3 h))
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
    su2_akltMatrix_covariant g X Y

/-- Specialization of dual channel equivariance to $\mathrm{SU}(2)$. -/
theorem su2_akltEmissionDual_equivariant (g : TauCeti.SU2) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEmissionDual
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * σ * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      ((g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (spin1RepOfSO3 (TauCeti.SU2.toSO3 g) : Matrix (Fin 3) (Fin 3) ℂ)) *
        akltEmissionDual σ *
        ((g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ
          (spin1RepOfSO3 (TauCeti.SU2.toSO3 g) : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) :=
  akltEmissionDual_equivariant
    (fun h ↦ spin1RepOfSO3 (TauCeti.SU2.toSO3 h))
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
    su2_akltMatrix_covariant g σ

/-- Specialization of `akltEmissionExpectation` equivariance to $\mathrm{SO}(3)$ via `so3Lift`. -/
theorem so3_akltEmissionExpectation_equivariant (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltEmissionExpectation
        (((so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) * X *
            (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ⊗ₖ
          ((spin1RepOfSO3 r : Matrix (Fin 3) (Fin 3) ℂ) * Y *
            (spin1RepOfSO3 r : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)) =
      (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) * akltEmissionExpectation (X ⊗ₖ Y) *
        (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  akltEmissionExpectation_equivariant spin1RepOfSO3
    (fun s ↦ Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup (so3Lift s))
    so3Lift_akltMatrix_covariant r X Y

/-- Specialization of dual channel equivariance to $\mathrm{SO}(3)$ via `so3Lift`. -/
theorem so3_akltEmissionDual_equivariant (r : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEmissionDual
        ((so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) * σ *
          (so3Lift r : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      ((so3Lift r : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (spin1RepOfSO3 r : Matrix (Fin 3) (Fin 3) ℂ)) *
        akltEmissionDual σ *
        ((so3Lift r : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ
          (spin1RepOfSO3 r : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) :=
  akltEmissionDual_equivariant spin1RepOfSO3
    (fun s ↦ Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup (so3Lift s))
    so3Lift_akltMatrix_covariant r σ

end EmissionEquivariance

/-! ### Part 4: D_2 Projective Representation, SPT Index θ = -1, and D_2-Equivariance -/

section DihedralSPT

/-- The dihedral group $D_2 \cong \mathbb{Z}_2 \times \mathbb{Z}_2$ of $\pi$-rotations about the
three coordinate axes. -/
abbrev D2 : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- Generator $g_x \in D_2$ corresponding to $\pi$-rotation about the $x$-axis. -/
def d2Gx : D2 := Multiplicative.ofAdd (1, 0)

/-- Generator $g_y \in D_2$ corresponding to $\pi$-rotation about the $y$-axis. -/
def d2Gy : D2 := Multiplicative.ofAdd (0, 1)

/-- Generator $g_z \in D_2$ corresponding to $\pi$-rotation about the $z$-axis. -/
def d2Gz : D2 := Multiplicative.ofAdd (1, 1)

theorem d2Gx_def : d2Gx = Multiplicative.ofAdd (1, 0) := by rfl
theorem d2Gy_def : d2Gy = Multiplicative.ofAdd (0, 1) := by rfl
theorem d2Gz_def : d2Gz = Multiplicative.ofAdd (1, 1) := by rfl

/-- `d2Gx * d2Gy = d2Gz`. -/
theorem d2Gx_mul_d2Gy : d2Gx * d2Gy = d2Gz := by decide

/-- `d2Gx * d2Gy = d2Gy * d2Gx` ($D_2$ is abelian). -/
theorem d2Gx_comm_d2Gy : d2Gx * d2Gy = d2Gy * d2Gx := by decide

/-- Pauli $\sigma^x$ belongs to $\mathrm{U}(2)$. -/
theorem sigmaX_mem_unitaryGroup : sigmaX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli $\sigma^y$ belongs to $\mathrm{U}(2)$. -/
theorem sigmaY_mem_unitaryGroup : sigmaY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Pauli $\sigma^z$ belongs to $\mathrm{U}(2)$. -/
theorem sigmaZ_mem_unitaryGroup : sigmaZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Virtual unitary matrices implementing $D_2$ on $\mathcal{H}_{1/2}$:
$e \mapsto I_2$, $g_x \mapsto \sigma^x$, $g_y \mapsto \sigma^y$, $g_z \mapsto \sigma^z$. -/
def d2VirtualMat (g : D2) : Matrix.unitaryGroup (Fin 2) ℂ :=
  let a := Multiplicative.toAdd g
  if a.1 = 0 then
    if a.2 = 0 then 1 else ⟨sigmaY, sigmaY_mem_unitaryGroup⟩
  else
    if a.2 = 0 then ⟨sigmaX, sigmaX_mem_unitaryGroup⟩ else ⟨sigmaZ, sigmaZ_mem_unitaryGroup⟩

theorem d2VirtualMat_def (g : D2) :
    d2VirtualMat g =
      let a := Multiplicative.toAdd g
      if a.1 = 0 then
        if a.2 = 0 then 1 else ⟨sigmaY, sigmaY_mem_unitaryGroup⟩
      else
        if a.2 = 0 then ⟨sigmaX, sigmaX_mem_unitaryGroup⟩
        else ⟨sigmaZ, sigmaZ_mem_unitaryGroup⟩ := by rfl

@[simp, grind =]
theorem d2VirtualMat_one : (d2VirtualMat 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [d2VirtualMat, OneMemClass.coe_one]

@[simp, grind =]
theorem d2VirtualMat_d2Gx : (d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ) = sigmaX := by
  simp [d2VirtualMat, d2Gx]

@[simp, grind =]
theorem d2VirtualMat_d2Gy : (d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ) = sigmaY := by
  simp [d2VirtualMat, d2Gy]

@[simp, grind =]
theorem d2VirtualMat_d2Gz : (d2VirtualMat d2Gz : Matrix (Fin 2) (Fin 2) ℂ) = sigmaZ := by
  simp [d2VirtualMat, d2Gz]

/-- Projective algebra relation $U_x^2 = I_2$ ($\eta_x = +1$). -/
theorem d2VirtualMat_d2Gx_sq :
    (d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Projective algebra relation $U_y^2 = I_2$ ($\eta_y = +1$). -/
theorem d2VirtualMat_d2Gy_sq :
    (d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply]

/-- Projective algebra relation $U_x U_y = -U_y U_x$ ($\eta_{xy} = -1$). -/
theorem d2VirtualMat_d2Gx_mul_d2Gy :
    (d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ) *
        (d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ) =
      -((d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ) *
        (d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Gauge-invariant SPT index formula: whenever unitaries $U_x, U_y \in \mathrm{U}(d)$ satisfy
$U_x U_y = \eta U_y U_x$, the normalized commutator trace equals $\eta$. -/
theorem sptIndex_of_anticomm {d : ℕ} [NeZero d] (U_x U_y : Matrix.unitaryGroup (Fin d) ℂ)
    {η : ℂ} (hcomm : (U_x : Matrix (Fin d) (Fin d) ℂ) * (U_y : Matrix (Fin d) (Fin d) ℂ) =
      η • ((U_y : Matrix (Fin d) (Fin d) ℂ) * (U_x : Matrix (Fin d) (Fin d) ℂ))) :
    (d : ℂ)⁻¹ *
        ((U_x : Matrix (Fin d) (Fin d) ℂ) * (U_y : Matrix (Fin d) (Fin d) ℂ) *
          (U_x : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U_y : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace =
      η := by
  have hUx : (U_x : Matrix (Fin d) (Fin d) ℂ) * (U_x : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U_x.2
  have hUy : (U_y : Matrix (Fin d) (Fin d) ℂ) * (U_y : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U_y.2
  have hprod :
      (U_x : Matrix (Fin d) (Fin d) ℂ) * (U_y : Matrix (Fin d) (Fin d) ℂ) *
          (U_x : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U_y : Matrix (Fin d) (Fin d) ℂ)ᴴ =
        η • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hcomm, Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    calc (U_y : Matrix (Fin d) (Fin d) ℂ) * (U_x : Matrix (Fin d) (Fin d) ℂ) *
            (U_x : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U_y : Matrix (Fin d) (Fin d) ℂ)ᴴ
        = (U_y : Matrix (Fin d) (Fin d) ℂ) *
            ((U_x : Matrix (Fin d) (Fin d) ℂ) * (U_x : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
            (U_y : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U_y : Matrix (Fin d) (Fin d) ℂ) * (U_y : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
            rw [hUx, Matrix.mul_one]
      _ = 1 := hUy
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [hprod, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp [hd]

/-- Gauge invariance of the commutator trace under phase rescalings $U_x \mapsto c_x U_x$,
$U_y \mapsto c_y U_y$ with $|c_x| = |c_y| = 1$. -/
theorem sptIndex_phase_invariant {d : ℕ} (U_x U_y : Matrix (Fin d) (Fin d) ℂ)
    {c_x c_y : ℂ} (hcx : c_x * star c_x = 1) (hcy : c_y * star c_y = 1) :
    ((c_x • U_x) * (c_y • U_y) * (c_x • U_x)ᴴ * (c_y • U_y)ᴴ).trace =
      (U_x * U_y * U_xᴴ * U_yᴴ).trace := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hc : star c_y * (star c_x * (c_y * c_x)) = 1 := by
    calc star c_y * (star c_x * (c_y * c_x))
        = (c_x * star c_x) * (c_y * star c_y) := by ring
      _ = 1 := by rw [hcx, hcy, mul_one]
  rw [hc, one_smul]

/-- Gauge-invariant SPT index for the AKLT $D_2$ virtual representation:
$\theta = \frac{1}{2}\mathrm{Tr}(U_x U_y U_x^\dagger U_y^\dagger) = -1$. -/
theorem d2VirtualMat_sptIndex :
    (2⁻¹ : ℂ) *
        ((d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ) *
          (d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ) *
          (d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          (d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace =
      -1 := by
  have hcomm :
      (d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ) *
          (d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ) =
        (-1 : ℂ) •
          ((d2VirtualMat d2Gy : Matrix (Fin 2) (Fin 2) ℂ) *
            (d2VirtualMat d2Gx : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [neg_one_smul]; exact d2VirtualMat_d2Gx_mul_d2Gy
  simpa using sptIndex_of_anticomm (d2VirtualMat d2Gx) (d2VirtualMat d2Gy) hcomm

/-- Normalized factor set $\omega : D_2 \times D_2 \to \mathbb{C}^\times$ for the Pauli
projective representation of $D_2$. -/
def d2FactorSet (g₁ g₂ : D2) : ℂˣ :=
  let a := Multiplicative.toAdd g₁
  let b := Multiplicative.toAdd g₂
  if a = (0, 0) ∨ b = (0, 0) ∨ a = b then 1
  else if (a = (1, 0) ∧ b = (0, 1)) ∨ (a = (0, 1) ∧ b = (1, 1)) ∨
      (a = (1, 1) ∧ b = (1, 0)) then
    ⟨I, -I, by simp, by simp⟩
  else
    ⟨-I, I, by simp, by simp⟩

theorem d2FactorSet_def (g₁ g₂ : D2) :
    d2FactorSet g₁ g₂ =
      let a := Multiplicative.toAdd g₁
      let b := Multiplicative.toAdd g₂
      if a = (0, 0) ∨ b = (0, 0) ∨ a = b then 1
      else if (a = (1, 0) ∧ b = (0, 1)) ∨ (a = (0, 1) ∧ b = (1, 1)) ∨
          (a = (1, 1) ∧ b = (1, 0)) then
        ⟨I, -I, by simp, by simp⟩
      else
        ⟨-I, I, by simp, by simp⟩ := by rfl

private lemma d2_cases (g : D2) : g = 1 ∨ g = d2Gx ∨ g = d2Gy ∨ g = d2Gz := by
  have h : ∀ a b : ZMod 2,
      (a, b) = (0, 0) ∨ (a, b) = (1, 0) ∨ (a, b) = (0, 1) ∨ (a, b) = (1, 1) := by decide
  rcases h (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2 with h0 | h1 | h2 | h3
  · left; exact Multiplicative.toAdd.injective (by rw [toAdd_one]; exact h0)
  · right; left; exact Multiplicative.toAdd.injective (by rw [d2Gx_def, toAdd_ofAdd]; exact h1)
  · right; right; left
    exact Multiplicative.toAdd.injective (by rw [d2Gy_def, toAdd_ofAdd]; exact h2)
  · right; right; right
    exact Multiplicative.toAdd.injective (by rw [d2Gz_def, toAdd_ofAdd]; exact h3)

private lemma d2VirtualMat_mul (g₁ g₂ : D2) :
    (d2VirtualMat g₁ : Matrix (Fin 2) (Fin 2) ℂ) *
        (d2VirtualMat g₂ : Matrix (Fin 2) (Fin 2) ℂ) =
      (d2FactorSet g₁ g₂ : ℂ) • (d2VirtualMat (g₁ * g₂) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hto1 : Multiplicative.toAdd (1 : D2) = (0, 0) := rfl
  have hmxx : d2Gx * d2Gx = 1 := by decide
  have hmyy : d2Gy * d2Gy = 1 := by decide
  have hmzz : d2Gz * d2Gz = 1 := by decide
  have hmyx : d2Gy * d2Gx = d2Gz := by decide
  have hmxz : d2Gx * d2Gz = d2Gy := by decide
  have hmzx : d2Gz * d2Gx = d2Gy := by decide
  have hmyz : d2Gy * d2Gz = d2Gx := by decide
  have hmzy : d2Gz * d2Gy = d2Gx := by decide
  rcases d2_cases g₁ with rfl | rfl | rfl | rfl <;>
    rcases d2_cases g₂ with rfl | rfl | rfl | rfl <;>
    · simp only [one_mul, mul_one, hmxx, hmyy, hmzz, d2Gx_mul_d2Gy, hmyx, hmxz, hmzx, hmyz,
        hmzy, d2VirtualMat_one, d2VirtualMat_d2Gx, d2VirtualMat_d2Gy, d2VirtualMat_d2Gz]
      simp only [d2FactorSet_def, d2Gx_def, d2Gy_def, d2Gz_def, hto1, toAdd_ofAdd]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h10, h01, Matrix.mul_apply, Fin.sum_univ_two]

private lemma d2FactorSet_mul_star (g₁ g₂ : D2) :
    (d2FactorSet g₁ g₂ : ℂ) * star (d2FactorSet g₁ g₂ : ℂ) = 1 := by
  rw [d2FactorSet_def]
  dsimp only
  split_ifs <;> simp

/-- Projective representation of $D_2$ on $\mathbb{C}^2$ induced by `d2VirtualMat`. -/
def d2VirtualRep (g : D2) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  matrixEquivOfUnitary (d2VirtualMat g)

theorem d2VirtualRep_def (g : D2) :
    d2VirtualRep g = matrixEquivOfUnitary (d2VirtualMat g) := by rfl

@[simp, grind =]
theorem d2VirtualRep_apply (g : D2) (v : Fin 2 → ℂ) :
    d2VirtualRep g v = (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by rfl

/-- `d2VirtualRep` is a projective representation of $D_2$ with factor set `d2FactorSet`. -/
theorem isProjectiveRep_d2VirtualRep :
    TauCeti.IsProjectiveRep d2VirtualRep d2FactorSet := by
  refine TauCeti.IsProjectiveRep.of_map_one_mul_apply ?_ ?_
  · ext v i; simp
  · intro g₁ g₂ v
    rw [d2VirtualRep_apply, d2VirtualRep_apply, d2VirtualRep_apply, Matrix.mulVec_mulVec,
      d2VirtualMat_mul, Matrix.smul_mulVec]

/-- The $D_2$ projective representation `d2VirtualRep` has non-trivial cohomology class in
$H^2(D_2, \mathbb{C}^\times) = \mathrm{TauCeti.schurMultiplier}\;\mathbb{C}\;D_2$, reflecting
the non-trivial SPT phase $\theta = -1$. -/
theorem d2VirtualRep_cohomologyClass_ne_zero :
    isProjectiveRep_d2VirtualRep.cohomologyClass ≠ 0 := by
  have hanti : d2VirtualRep d2Gx (d2VirtualRep d2Gy ketUp) =
      -(d2VirtualRep d2Gy (d2VirtualRep d2Gx ketUp)) := by
    rw [d2VirtualRep_apply, d2VirtualRep_apply, d2VirtualRep_apply, d2VirtualRep_apply,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, d2VirtualMat_d2Gx, d2VirtualMat_d2Gy,
      show sigmaX * sigmaY = -(sigmaY * sigmaX) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      Matrix.neg_mulVec]
  exact ne_zero_cohomologyClass_of_anticomm isProjectiveRep_d2VirtualRep d2Gx_comm_d2Gy
    ketUp_ne_zero hanti

private lemma pauliRotation_eq_of_eq_smul
    {U V : Matrix.unitaryGroup (Fin 2) ℂ} {c : ℂ} (hc : c * star c = 1)
    (hUV : (U : Matrix (Fin 2) (Fin 2) ℂ) = c • (V : Matrix (Fin 2) (Fin 2) ℂ)) :
    TauCeti.pauliRotation U = TauCeti.pauliRotation V := by
  refine (TauCeti.pauliRotation_eq_iff U).mpr fun x ↦ ?_
  rw [hUV, star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (star c) c, hc, one_smul, TauCeti.pauli_pauliRotation_mulVec]

/-- Physical spin-$1$ linear representation $D_2 \to^* \mathrm{U}(3)$ obtained by composing the
adjoint $\mathrm{SO}(3)$ action of `d2VirtualMat` with `spin1RepOfSO3`. -/
def d2PhysicalRep : D2 →* Matrix.unitaryGroup (Fin 3) ℂ :=
  spin1RepOfSO3.comp
    { toFun := fun g ↦ TauCeti.pauliRotationHom (d2VirtualMat g)
      map_one' := by
        ext i j
        have h1 : TauCeti.pauliRotation (d2VirtualMat 1) = TauCeti.pauliRotation 1 :=
          pauliRotation_eq_of_eq_smul (c := 1) (by simp) (by simp)
        simpa [OneMemClass.coe_one, TauCeti.coe_pauliRotationHom] using
          congrFun (congrFun h1 i) j
      map_mul' := fun g₁ g₂ ↦ by
        ext i j
        have hmul :
            TauCeti.pauliRotation (d2VirtualMat (g₁ * g₂)) =
              TauCeti.pauliRotation (d2VirtualMat g₁ * d2VirtualMat g₂) := by
          refine (pauliRotation_eq_of_eq_smul (c := (d2FactorSet g₁ g₂ : ℂ)⁻¹) ?_ ?_).trans rfl
          · have h := d2FactorSet_mul_star g₁ g₂
            have hinv : (d2FactorSet g₁ g₂ : ℂ)⁻¹ * star ((d2FactorSet g₁ g₂ : ℂ)⁻¹) =
                ((d2FactorSet g₁ g₂ : ℂ) * star (d2FactorSet g₁ g₂ : ℂ))⁻¹ := by
              rw [star_inv₀, mul_inv]
            rw [hinv, h, inv_one]
          · rw [Submonoid.coe_mul, d2VirtualMat_mul, inv_smul_smul₀ (Units.ne_zero _)]
        simpa [Submonoid.coe_mul, TauCeti.coe_pauliRotationHom, TauCeti.pauliRotation_mul] using
          congrFun (congrFun hmul i) j }

theorem d2PhysicalRep_def (g : D2) :
    d2PhysicalRep g = spin1RepOfSO3 (TauCeti.pauliRotationHom (d2VirtualMat g)) := by rfl

@[simp, grind =]
theorem d2PhysicalRep_apply (g : D2) :
    d2PhysicalRep g = spin1RepOfSO3 (TauCeti.pauliRotationHom (d2VirtualMat g)) := by rfl

/-- Exact AKLT MPS covariance under $D_2$. -/
theorem d2_akltMatrix_covariant (g : D2) (k : Fin 3) :
    (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k *
        (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ m : Fin 3, (d2PhysicalRep g : Matrix (Fin 3) (Fin 3) ℂ) m k • akltMatrix m := by
  rw [d2PhysicalRep_apply]
  exact unitary_akltMatrix_covariant (d2VirtualMat g) k

/-- Specialization of `akltEmissionExpectation` equivariance to $D_2$. -/
theorem d2_akltEmissionExpectation_equivariant (g : D2) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltEmissionExpectation
        (((d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) * X *
            (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ⊗ₖ
          ((d2PhysicalRep g : Matrix (Fin 3) (Fin 3) ℂ) * Y *
            (d2PhysicalRep g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)) =
      (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) * akltEmissionExpectation (X ⊗ₖ Y) *
        (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  akltEmissionExpectation_equivariant (fun h ↦ d2PhysicalRep h) d2VirtualMat
    d2_akltMatrix_covariant g X Y

/-- Specialization of dual channel equivariance to $D_2$. -/
theorem d2_akltEmissionDual_equivariant (g : D2) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEmissionDual
        ((d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) * σ *
          (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      ((d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (d2PhysicalRep g : Matrix (Fin 3) (Fin 3) ℂ)) *
        akltEmissionDual σ *
        ((d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ⊗ₖ
          (d2PhysicalRep g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) :=
  akltEmissionDual_equivariant (fun h ↦ d2PhysicalRep h) d2VirtualMat
    d2_akltMatrix_covariant g σ

end DihedralSPT

/-! ### Part 5: Source Discrepancy Counterexamples (Eq. 7, Eq. 20, and Line 783) -/

section SourceErrata

private lemma yRotHalfPi_mem_su2 :
    ((Real.sqrt 2 : ℂ)⁻¹ • !![(1 : ℂ), 1; -1, 1]) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [sqrt2_inv_sq_c]
  · suffices h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 by
      simpa [Matrix.det_fin_two] using h
    rw [sqrt2_inv_mul_self]; norm_num

private lemma toSO3_yRotHalfPi :
    (TauCeti.SU2.toSO3 ⟨(Real.sqrt 2 : ℂ)⁻¹ • !![(1 : ℂ), 1; -1, 1], yRotHalfPi_mem_su2⟩ :
        Matrix (Fin 3) (Fin 3) ℝ) =
      !![0, 0, -1; 0, 1, 0; 1, 0, 0] := by
  rw [TauCeti.SU2.coe_toSO3]
  refine (TauCeti.pauliRotation_eq_iff _).mpr fun x ↦ ?_
  rw [Submonoid.coe_inclusion, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [sqrt2_inv_sq_c] <;> ring

/-- Counterexample witness showing the row-sum form $\sum_{k'} \rho(g)_{k k'} A_{k'}$ disagrees
with $\pi(g) A_k \pi(g)^\dagger$ for the $\mathrm{SU}(2)$ $y$-rotation by $\pi/2$ at $k = 0$. -/
theorem exists_eq_Cov_row_counterexample :
    let ρ := spin1RepOfSO3.comp TauCeti.SU2.toSO3
    let π := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
    ∃ (g : TauCeti.SU2) (k : Fin 3),
      ∑ k' : Fin 3, (ρ g : Matrix (Fin 3) (Fin 3) ℂ) k k' • akltMatrix k' ≠
        (π g : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix k *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  intro ρ π
  let g : TauCeti.SU2 := ⟨(Real.sqrt 2 : ℂ)⁻¹ • !![(1 : ℂ), 1; -1, 1], yRotHalfPi_mem_su2⟩
  refine ⟨g, 0, fun heq ↦ ?_⟩
  have h00 := congrFun (congrFun heq 0) 0
  have hρ01 : (ρ g : Matrix (Fin 3) (Fin 3) ℂ) 0 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by
    have hto : (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) =
        !![0, 0, -1; 0, 1, 0; 1, 0, 0] := toSO3_yRotHalfPi
    change (spin1RepOfSO3 (TauCeti.SU2.toSO3 g) : Matrix (Fin 3) (Fin 3) ℂ) 0 1 = _
    rw [coe_spin1RepOfSO3, hto]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hrhs :
      ((π g : Matrix (Fin 2) (Fin 2) ℂ) * akltMatrix 0 *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) 0 0 =
        (Real.sqrt 2 : ℂ)⁻¹ * Real.sqrt (1 / 3) := by
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
    suffices h :
        (Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ =
          (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ by
      simpa [π, g, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h
    rw [div_eq_mul_inv, show (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ *
          (Real.sqrt 2 : ℂ)⁻¹ =
        ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) by ring,
      mul_inv_cancel₀ hs2, one_mul]
  have hlhs :
      (∑ k' : Fin 3, (ρ g : Matrix (Fin 3) (Fin 3) ℂ) 0 k' • akltMatrix k') 0 0 =
        -((Real.sqrt 2 : ℂ)⁻¹ * Real.sqrt (1 / 3)) := by
    simp [Fin.sum_univ_three, hρ01]
  rw [hlhs, hrhs] at h00
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ * Real.sqrt (1 / 3) := by positivity
  norm_cast at h00
  linarith

/-- Swapped-index operator expression
$\sum_{k,k'} \langle k' \rvert Y \lvert k \rangle A_k Z A_{k'}^\dagger$. -/
def akltEmissionLiteralText (Z : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k : Fin 3, ∑ k' : Fin 3, Y k' k • (akltMatrix k * Z * (akltMatrix k')ᴴ)

theorem akltEmissionLiteralText_def (Z : Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltEmissionLiteralText Z Y =
      ∑ k : Fin 3, ∑ k' : Fin 3, Y k' k • (akltMatrix k * Z * (akltMatrix k')ᴴ) := by rfl

private lemma torusExp_pi_div_four_sq :
    Complex.exp ((Real.pi / 4 : ℝ) * I) ^ 2 = I := by
  rw [← Complex.exp_nat_mul, show (2 : ℕ) * ((Real.pi / 4 : ℝ) * I) = (Real.pi / 2 : ℝ) * I by
    push_cast; ring, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

/-- Counterexample witness showing the swapped-index operator `akltEmissionLiteralText` fails
$\mathrm{SU}(2)$-equivariance at $g = \mathrm{diag}(e^{i\pi/4}, e^{-i\pi/4})$, $Z = I_2$, and
$Y = E_{01}$. -/
theorem exists_eq_EOH2_equivariance_counterexample :
    let ρ := spin1RepOfSO3.comp TauCeti.SU2.toSO3
    let π := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup
    ∃ (g : TauCeti.SU2) (Z : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ),
      akltEmissionLiteralText
          ((π g : Matrix (Fin 2) (Fin 2) ℂ) * Z * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
          ((ρ g : Matrix (Fin 3) (Fin 3) ℂ) * Y * (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) ≠
        (π g : Matrix (Fin 2) (Fin 2) ℂ) * akltEmissionLiteralText Z Y *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  intro ρ π
  let g : TauCeti.SU2 := TauCeti.SU2.torusExp (Real.pi / 4)
  refine ⟨g, 1, Matrix.single 0 1 1, fun heq ↦ ?_⟩
  have h10 := congrFun (congrFun heq 1) 0
  have htoSO3 : (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) =
      !![0, 1, 0; -1, 0, 0; 0, 0, 1] := by
    rw [show g = TauCeti.SU2.torusHom (Circle.exp (Real.pi / 4)) from
      TauCeti.SU2.torusExp_def (Real.pi / 4), TauCeti.SU2.coe_toSO3_torusHom]
    have hsq : ((Circle.exp (Real.pi / 4) : ℂ) ^ 2) = I := by
      rw [Circle.coe_exp]; exact torusExp_pi_div_four_sq
    rw [hsq]; simp
  have hρ : (ρ g : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![I, 1, -I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, coe_spin1RepOfSO3, htoSO3, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> norm_num [sqrt2_inv_sq_c, Complex.I_sq] <;> ring
  have hπ_one :
      (π g : Matrix (Fin 2) (Fin 2) ℂ) * 1 * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by
    rw [Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (π g).2
  have hρY :
      (ρ g : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.single (0 : Fin 3) 1 (1 : ℂ) *
          (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ =
        I • Matrix.single (0 : Fin 3) 1 (1 : ℂ) := by
    rw [hρ]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
  have hlhs :
      akltEmissionLiteralText
          ((π g : Matrix (Fin 2) (Fin 2) ℂ) * 1 * (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
          ((ρ g : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.single (0 : Fin 3) 1 1 *
            (ρ g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ) 1 0 =
        -(I * Real.sqrt (1 / 3) * Real.sqrt (2 / 3)) := by
    rw [hπ_one, hρY, akltEmissionLiteralText_def]
    simp [Fin.sum_univ_three, Matrix.single, Matrix.mul_apply]
    ring
  have hrhs :
      ((π g : Matrix (Fin 2) (Fin 2) ℂ) * akltEmissionLiteralText 1 (Matrix.single 0 1 1) *
          (π g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) 1 0 =
        I * Real.sqrt (1 / 3) * Real.sqrt (2 / 3) := by
    have hlit : akltEmissionLiteralText 1 (Matrix.single 0 1 1) =
        (-(Real.sqrt (1 / 3) * Real.sqrt (2 / 3)) : ℂ) • Matrix.single 1 0 1 := by
      rw [akltEmissionLiteralText_def]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, Matrix.single, Matrix.mul_apply]; ring
    have hg : (π g : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp ((Real.pi / 4 : ℝ) * I),
          Complex.exp (-((Real.pi / 4 : ℝ) * I))] := by
      simp [π, g]
    have hexp :
        Complex.exp (-((Real.pi / 4 : ℂ) * I)) *
            starRingEnd ℂ (Complex.exp ((Real.pi / 4 : ℂ) * I)) = -I := by
      rw [← Complex.exp_conj]
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      rw [← Complex.exp_add, show -((Real.pi / 4 : ℂ) * I) + -((Real.pi / 4 : ℂ) * I) =
        -((Real.pi / 2 : ℝ) * I) by push_cast; ring, Complex.exp_neg, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    have hdiag :
        (Matrix.diagonal ![Complex.exp ((Real.pi / 4 : ℝ) * I),
            Complex.exp (-((Real.pi / 4 : ℝ) * I))] *
          Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) *
          (Matrix.diagonal ![Complex.exp ((Real.pi / 4 : ℝ) * I),
            Complex.exp (-((Real.pi / 4 : ℝ) * I))])ᴴ) 1 0 = -I := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.single, Fin.sum_univ_two]
      norm_num
      exact hexp
    rw [hlit, Matrix.mul_smul, Matrix.smul_mul, hg, Matrix.smul_apply, smul_eq_mul, hdiag]
    ring
  rw [hlhs, hrhs] at h10
  have him := congrArg Complex.im h10
  simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im] at him
  have hpos : (0 : ℝ) < Real.sqrt (1 / 3) * Real.sqrt (2 / 3) := by positivity
  linarith

/-- Counterexample witness showing `forwardMap` is not $D_2$-equivariant at $g = d2Gz$,
$X = \sigma^z$, $Y = I_3$, and $Z = I_2$. -/
theorem exists_forwardMap_equivariance_counterexample
    (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) :
    ∃ (g : D2) (X Z : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ),
      (akltHQMM φ₀ hφ₀).forwardMap
          ((d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) * X *
            (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
          ((d2PhysicalRep g : Matrix (Fin 3) (Fin 3) ℂ) * Y *
            (d2PhysicalRep g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ)
          ((d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) * Z *
            (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ≠
        (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ) *
          (akltHQMM φ₀ hφ₀).forwardMap X Y Z *
          (d2VirtualMat g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  refine ⟨d2Gz, sigmaZ, 1, 1, fun heq ↦ ?_⟩
  have hhidden : akltHiddenExpectation (sigmaZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = sigmaX := by
    rw [akltHiddenExpectation_apply, virtualIsometry_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ketBra_apply,
        bellSinglet_apply, bellTripletZero_apply, ketUp_apply, ketDown_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [sqrt2_inv_sq_c]
  have hval : (akltHQMM φ₀ hφ₀).forwardMap sigmaZ 1 1 = -(3⁻¹ : ℂ) • sigmaX := by
    rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
      akltEmissionExpectation_kronecker_one, akltChannel_sigmaZ, Matrix.smul_kronecker,
      map_smul, hhidden]
  have hz_X : sigmaZ * sigmaZ * sigmaZᴴ = sigmaZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hz_Y :
      (d2PhysicalRep d2Gz : Matrix (Fin 3) (Fin 3) ℂ) * 1 *
          (d2PhysicalRep d2Gz : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 1 := by
    rw [Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (d2PhysicalRep d2Gz).2
  have hz_Z : sigmaZ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * sigmaZᴴ = 1 := by
    rw [Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp sigmaZ_mem_unitaryGroup
  have hz_sigmaX : sigmaZ * sigmaX * sigmaZᴴ = -sigmaX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [d2VirtualMat_d2Gz] at heq
  rw [hz_X, hz_Y, hz_Z, hval, Matrix.mul_smul, Matrix.smul_mul, hz_sigmaX] at heq
  simp only [smul_neg, neg_smul, neg_neg] at heq
  have h01 := congrFun (congrFun heq 0) 1
  norm_num at h01

end SourceErrata

end Papers.arxiv_2512_18642
