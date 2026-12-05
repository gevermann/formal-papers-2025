module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Compactification.OnePoint.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Orthogonal Actions on $\mathbb{C}^d$ and Möbius Action on the Riemann Sphere

Canonical $\mathbb{C}$-linear isometric actions of $\mathrm{O}(d)$ and $\mathrm{SO}(d)$ on
`EuclideanSpace ℂ (Fin d)`, block-diagonal embeddings $\mathrm{diag}(1, R)$ ($R \in \mathrm{SO}(3)$)
and $\mathrm{diag}(1, R, 1)$ ($R \in \mathrm{SO}(2)$) on `EuclideanSpace ℂ (Fin 4)`, and the
Möbius action of $\mathrm{GL}_2(\mathbb{C})$ on `OnePoint ℂ` with projective coordinate
equivariance under standard Lean axioms (`arXiv:2507.15534v2`, Section 4.1).

## Main declarations
* `Papers.arxiv_2507_15534.orthActLinearIsometryEquiv`,
  `Papers.arxiv_2507_15534.soActLinearIsometryEquiv`: $\mathbb{C}$-linear isometric actions of
  $\mathrm{O}(d)$ and $\mathrm{SO}(d)$.
* `Papers.arxiv_2507_15534.so2BlockSucc`, `Papers.arxiv_2507_15534.blockDiag1SO3`,
  `Papers.arxiv_2507_15534.blockDiag1SO21`: block-diagonal orthogonal actions on $\mathbb{C}^4$.
* `Papers.arxiv_2507_15534.moebiusAct`, `Papers.arxiv_2507_15534.instMulActionGL2OnePoint`,
  `Papers.arxiv_2507_15534.projCoord`,
  `Papers.arxiv_2507_15534.mem_span_singleton_iff_projCoord_eq`,
  `Papers.arxiv_2507_15534.projCoord_mulVec`: Möbius transformations and projective coordinates.

## Source correspondence
* `\label{lin::subsec:lines_in_C2}`
  (`Chapter/4_classification_of_lines.tex`): `moebiusAct`,
  `instMulActionGL2OnePoint`, `projCoord`, `mem_span_singleton_iff_projCoord_eq`,
  `projCoord_mulVec`.

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped InnerProductSpace OnePoint ComplexConjugate

namespace Papers.arxiv_2507_15534

/-! ### 1. Orthogonal and Special Orthogonal Actions on `EuclideanSpace ℂ (Fin d)` -/

section OrthogonalActions

private lemma map_ofReal_mem_unitaryGroup {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    Q.1.map Complex.ofRealHom ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (Q.1.map Complex.ofRealHom) = Q.1.transpose.map Complex.ofRealHom := by
    ext i j
    simp
  rw [hstar, ← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2]
  exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)

private def orthToUnitaryMonoidHom (d : ℕ) :
    Matrix.orthogonalGroup (Fin d) ℝ →* Matrix.unitaryGroup (Fin d) ℂ where
  toFun Q := ⟨Q.1.map Complex.ofRealHom, map_ofReal_mem_unitaryGroup Q⟩
  map_one' := Subtype.ext (Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _))
  map_mul' _ _ := Subtype.ext Matrix.map_mul

/-- The $\mathbb{C}$-linear isometric equivalence on `EuclideanSpace ℂ (Fin d)` induced by a real
orthogonal matrix $Q \in \mathrm{O}(d)$ acting entrywise via `Complex.ofRealHom`. -/
def orthActLinearIsometryEquiv {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv (orthToUnitaryMonoidHom d Q)

/-- Definitional formula for `orthActLinearIsometryEquiv` on vectors. -/
theorem orthActLinearIsometryEquiv_def {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (u : EuclideanSpace ℂ (Fin d)) :
    orthActLinearIsometryEquiv Q u =
      WithLp.toLp 2 ((Q.1.map Complex.ofRealHom).mulVec u.ofLp) := by
  rw [orthActLinearIsometryEquiv, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

/-- Application formula for `orthActLinearIsometryEquiv`. -/
@[simp, grind =]
theorem orthActLinearIsometryEquiv_apply {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (u : EuclideanSpace ℂ (Fin d)) :
    orthActLinearIsometryEquiv Q u =
      WithLp.toLp 2 ((Q.1.map Complex.ofRealHom).mulVec u.ofLp) :=
  orthActLinearIsometryEquiv_def Q u

/-- Coordinatewise formula for `orthActLinearIsometryEquiv`. -/
theorem orthActLinearIsometryEquiv_apply_coord {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (u : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    orthActLinearIsometryEquiv Q u i = ∑ j : Fin d, (Q.1 i j : ℂ) * u j := by
  simp [orthActLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct]

/-- The identity orthogonal matrix acts as the identity linear isometry. -/
@[simp, grind =]
theorem orthActLinearIsometryEquiv_one {d : ℕ} :
    orthActLinearIsometryEquiv (1 : Matrix.orthogonalGroup (Fin d) ℝ) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin d)) :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv.comp (orthToUnitaryMonoidHom d)).map_one

/-- Multiplication in $\mathrm{O}(d)$ corresponds to composition of linear isometries. -/
@[simp, grind =]
theorem orthActLinearIsometryEquiv_mul {d : ℕ}
    (Q₁ Q₂ : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthActLinearIsometryEquiv (Q₁ * Q₂) =
      (orthActLinearIsometryEquiv Q₂).trans (orthActLinearIsometryEquiv Q₁) :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv.comp (orthToUnitaryMonoidHom d)).map_mul Q₁ Q₂

/-- Inversion in $\mathrm{O}(d)$ corresponds to the inverse linear isometry. -/
@[simp, grind =]
theorem orthActLinearIsometryEquiv_symm {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    (orthActLinearIsometryEquiv Q).symm = orthActLinearIsometryEquiv Q⁻¹ :=
  ((Matrix.UnitaryGroup.toLinearIsometryEquiv.comp (orthToUnitaryMonoidHom d)).map_inv Q).symm

/-- `orthActLinearIsometryEquiv` preserves the complex inner product on
`EuclideanSpace ℂ (Fin d)`. -/
@[grind =]
theorem inner_orthActLinearIsometryEquiv {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪orthActLinearIsometryEquiv Q u, orthActLinearIsometryEquiv Q v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (orthActLinearIsometryEquiv Q).inner_map_map u v

/-- The $\mathbb{C}$-linear isometric equivalence on `EuclideanSpace ℂ (Fin d)` induced by a real
special orthogonal matrix $R \in \mathrm{SO}(d)$. -/
def soActLinearIsometryEquiv {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
  orthActLinearIsometryEquiv ⟨R.1, R.2.1⟩

/-- Definitional characterization of `soActLinearIsometryEquiv` via `orthActLinearIsometryEquiv`. -/
theorem soActLinearIsometryEquiv_def {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    soActLinearIsometryEquiv R = orthActLinearIsometryEquiv ⟨R.1, R.2.1⟩ := by rfl

/-- Application formula for `soActLinearIsometryEquiv`. -/
@[simp, grind =]
theorem soActLinearIsometryEquiv_apply {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (u : EuclideanSpace ℂ (Fin d)) :
    soActLinearIsometryEquiv R u = WithLp.toLp 2 ((R.1.map Complex.ofRealHom).mulVec u.ofLp) := by
  rw [soActLinearIsometryEquiv_def, orthActLinearIsometryEquiv_apply]

/-- Coordinatewise formula for `soActLinearIsometryEquiv`. -/
theorem soActLinearIsometryEquiv_apply_coord {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (u : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    soActLinearIsometryEquiv R u i = ∑ j : Fin d, (R.1 i j : ℂ) * u j :=
  orthActLinearIsometryEquiv_apply_coord ⟨R.1, R.2.1⟩ u i

/-- The identity special orthogonal matrix acts as the identity linear isometry. -/
@[simp, grind =]
theorem soActLinearIsometryEquiv_one {d : ℕ} :
    soActLinearIsometryEquiv (1 : Matrix.specialOrthogonalGroup (Fin d) ℝ) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin d)) := by
  rw [soActLinearIsometryEquiv_def]; exact orthActLinearIsometryEquiv_one

/-- Multiplication in $\mathrm{SO}(d)$ corresponds to composition of linear isometries. -/
@[simp, grind =]
theorem soActLinearIsometryEquiv_mul {d : ℕ}
    (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    soActLinearIsometryEquiv (R₁ * R₂) =
      (soActLinearIsometryEquiv R₂).trans (soActLinearIsometryEquiv R₁) := by
  rw [soActLinearIsometryEquiv_def, soActLinearIsometryEquiv_def, soActLinearIsometryEquiv_def]
  exact orthActLinearIsometryEquiv_mul ⟨R₁.1, R₁.2.1⟩ ⟨R₂.1, R₂.2.1⟩

/-- Inversion in $\mathrm{SO}(d)$ corresponds to the inverse linear isometry. -/
@[simp, grind =]
theorem soActLinearIsometryEquiv_symm {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (soActLinearIsometryEquiv R).symm = soActLinearIsometryEquiv R⁻¹ := by
  rw [soActLinearIsometryEquiv_def, soActLinearIsometryEquiv_def]
  exact orthActLinearIsometryEquiv_symm ⟨R.1, R.2.1⟩

/-- `soActLinearIsometryEquiv` preserves the complex inner product on
`EuclideanSpace ℂ (Fin d)`. -/
@[grind =]
theorem inner_soActLinearIsometryEquiv {d : ℕ} (R : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (u v : EuclideanSpace ℂ (Fin d)) :
    ⟪soActLinearIsometryEquiv R u, soActLinearIsometryEquiv R v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (soActLinearIsometryEquiv R).inner_map_map u v

/-- Block-diagonal embedding $\mathrm{diag}(R, 1)$ of $\mathrm{SO}(2)$ into $\mathrm{SO}(3)$. -/
def so2BlockSucc (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![R.1 0 0, R.1 0 1, 0], ![R.1 1 0, R.1 1 1, 0], ![0, 0, 1]], by
    obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
    have h10 : R.1 1 0 = -R.1 0 1 := by linarith
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ← h00, h10] <;>
        nlinarith
    · simp [Matrix.det_fin_three, ← h00, h10]
      nlinarith⟩

/-- Underlying $3 \times 3$ matrix of `so2BlockSucc R`. -/
@[simp, grind =]
theorem so2BlockSucc_coe (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (so2BlockSucc R).1 = Matrix.of ![![R.1 0 0, R.1 0 1, 0], ![R.1 1 0, R.1 1 1, 0], ![0, 0, 1]] :=
  by rfl

private lemma so2BlockSucc_one :
    so2BlockSucc (1 : Matrix.specialOrthogonalGroup (Fin 2) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so2BlockSucc]

private lemma so2BlockSucc_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    so2BlockSucc (R₁ * R₂) = so2BlockSucc R₁ * so2BlockSucc R₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so2BlockSucc, Matrix.mul_apply, Fin.sum_univ_two]

/-- Block-diagonal $\mathbb{C}$-linear isometric action $\mathrm{diag}(1, R)$ on
`EuclideanSpace ℂ (Fin 4)` for $R \in \mathrm{SO}(3)$, fixing coordinate `0` and rotating
coordinates `1, 2, 3`. -/
def blockDiag1SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  soActLinearIsometryEquiv (Matrix.SpecialOrthogonalGroup.fromBlocksOne ℝ 1 3 R)

/-- `blockDiag1SO3` sends `1` to the identity linear isometry. -/
@[simp, grind =]
theorem blockDiag1SO3_one :
    blockDiag1SO3 (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 4)) := by
  rw [blockDiag1SO3, map_one, soActLinearIsometryEquiv_one]

/-- `blockDiag1SO3` converts multiplication in $\mathrm{SO}(3)$ into composition. -/
@[simp, grind =]
theorem blockDiag1SO3_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    blockDiag1SO3 (R₁ * R₂) = (blockDiag1SO3 R₂).trans (blockDiag1SO3 R₁) := by
  rw [blockDiag1SO3, blockDiag1SO3, blockDiag1SO3, map_mul, soActLinearIsometryEquiv_mul]

/-- `blockDiag1SO3` converts inversion in $\mathrm{SO}(3)$ into `.symm`. -/
@[simp, grind =]
theorem blockDiag1SO3_symm (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (blockDiag1SO3 R).symm = blockDiag1SO3 R⁻¹ := by
  rw [blockDiag1SO3, blockDiag1SO3, soActLinearIsometryEquiv_symm, map_inv]

/-- `blockDiag1SO3` fixes coordinate `0`. -/
@[simp, grind =]
theorem blockDiag1SO3_apply_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) : blockDiag1SO3 R u 0 = u 0 := by
  rw [blockDiag1SO3, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_four]
  have h00 : (Matrix.SpecialOrthogonalGroup.fromBlocksOne ℝ 1 3 R : Matrix (Fin 4) (Fin 4) ℝ)
      0 0 = 1 := Matrix.SpecialOrthogonalGroup.fromBlocksOne_apply_castAdd_castAdd ℝ 1 R 0 0
  have h01 : (Matrix.SpecialOrthogonalGroup.fromBlocksOne ℝ 1 3 R : Matrix (Fin 4) (Fin 4) ℝ)
      0 1 = 0 := Matrix.SpecialOrthogonalGroup.fromBlocksOne_apply_castAdd_natAdd ℝ 1 R 0 0
  have h02 : (Matrix.SpecialOrthogonalGroup.fromBlocksOne ℝ 1 3 R : Matrix (Fin 4) (Fin 4) ℝ)
      0 2 = 0 := Matrix.SpecialOrthogonalGroup.fromBlocksOne_apply_castAdd_natAdd ℝ 1 R 0 1
  have h03 : (Matrix.SpecialOrthogonalGroup.fromBlocksOne ℝ 1 3 R : Matrix (Fin 4) (Fin 4) ℝ)
      0 3 = 0 := Matrix.SpecialOrthogonalGroup.fromBlocksOne_apply_castAdd_natAdd ℝ 1 R 0 2
  rw [h00, h01, h02, h03]; simp

/-- `blockDiag1SO3` acts on successor coordinates via `soActLinearIsometryEquiv R`. -/
@[simp, grind =]
theorem blockDiag1SO3_apply_succ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) (i : Fin 3) :
    blockDiag1SO3 R u i.succ =
      soActLinearIsometryEquiv R (WithLp.toLp 2 fun j : Fin 3 ↦ u j.succ) i := by
  have hi : i.succ = Fin.natAdd 1 i := Fin.ext (Nat.add_comm _ _)
  rw [blockDiag1SO3, soActLinearIsometryEquiv_apply_coord,
    soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_succ, hi,
    show (0 : Fin 4) = Fin.castAdd 3 (0 : Fin 1) from rfl,
    Matrix.SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_castAdd]
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show j.succ = Fin.natAdd 1 j from Fin.ext (Nat.add_comm _ _),
    Matrix.SpecialOrthogonalGroup.fromBlocksOne_apply_natAdd_natAdd]

/-- Explicit vector formula for `blockDiag1SO3`. -/
theorem blockDiag1SO3_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    blockDiag1SO3 R u =
      WithLp.toLp 2 fun i : Fin 4 ↦
        Fin.cases (u 0)
          (fun j : Fin 3 ↦ soActLinearIsometryEquiv R (WithLp.toLp 2 fun k : Fin 3 ↦ u k.succ) j)
          i := by
  ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i

/-- `blockDiag1SO3` preserves the complex inner product on `EuclideanSpace ℂ (Fin 4)`. -/
@[grind =]
theorem inner_blockDiag1SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℂ (Fin 4)) :
    ⟪blockDiag1SO3 R u, blockDiag1SO3 R v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (blockDiag1SO3 R).inner_map_map u v

/-- Block-diagonal $\mathbb{C}$-linear isometric action $\mathrm{diag}(1, R, 1)$ on
`EuclideanSpace ℂ (Fin 4)` for $R \in \mathrm{SO}(2)$, fixing coordinates `0` and `3` and rotating
coordinates `1, 2`. -/
def blockDiag1SO21 (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    EuclideanSpace ℂ (Fin 4) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  blockDiag1SO3 (so2BlockSucc R)

/-- `blockDiag1SO21` sends `1` to the identity linear isometry. -/
@[simp, grind =]
theorem blockDiag1SO21_one :
    blockDiag1SO21 (1 : Matrix.specialOrthogonalGroup (Fin 2) ℝ) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 4)) := by
  rw [blockDiag1SO21, so2BlockSucc_one, blockDiag1SO3_one]

/-- `blockDiag1SO21` converts multiplication in $\mathrm{SO}(2)$ into composition. -/
@[simp, grind =]
theorem blockDiag1SO21_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    blockDiag1SO21 (R₁ * R₂) = (blockDiag1SO21 R₂).trans (blockDiag1SO21 R₁) := by
  rw [blockDiag1SO21, blockDiag1SO21, blockDiag1SO21, so2BlockSucc_mul, blockDiag1SO3_mul]

/-- `blockDiag1SO21` converts inversion in $\mathrm{SO}(2)$ into `.symm`. -/
@[simp, grind =]
theorem blockDiag1SO21_symm (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    (blockDiag1SO21 R).symm = blockDiag1SO21 R⁻¹ := by
  apply LinearIsometryEquiv.ext; intro u; rw [LinearIsometryEquiv.symm_apply_eq]
  have h := LinearIsometryEquiv.congr_fun (blockDiag1SO21_mul R R⁻¹) u
  rw [mul_inv_cancel, blockDiag1SO21_one] at h; exact h

/-- `blockDiag1SO21` fixes coordinate `0`. -/
@[simp, grind =]
theorem blockDiag1SO21_apply_zero (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) : blockDiag1SO21 R u 0 = u 0 :=
  blockDiag1SO3_apply_zero (so2BlockSucc R) u

/-- Coordinate `1` of `blockDiag1SO21 R u`. -/
@[simp, grind =]
theorem blockDiag1SO21_apply_one (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    blockDiag1SO21 R u 1 = (R.1 0 0 : ℂ) * u 1 + (R.1 0 1 : ℂ) * u 2 := by
  change blockDiag1SO3 (so2BlockSucc R) u (0 : Fin 3).succ = _
  rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
  simp [so2BlockSucc]

/-- Coordinate `2` of `blockDiag1SO21 R u`. -/
@[simp, grind =]
theorem blockDiag1SO21_apply_two (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    blockDiag1SO21 R u 2 = (R.1 1 0 : ℂ) * u 1 + (R.1 1 1 : ℂ) * u 2 := by
  change blockDiag1SO3 (so2BlockSucc R) u (1 : Fin 3).succ = _
  rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
  simp [so2BlockSucc]

/-- `blockDiag1SO21` fixes coordinate `3`. -/
@[simp, grind =]
theorem blockDiag1SO21_apply_three (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) : blockDiag1SO21 R u 3 = u 3 := by
  change blockDiag1SO3 (so2BlockSucc R) u (2 : Fin 3).succ = _
  rw [blockDiag1SO3_apply_succ, soActLinearIsometryEquiv_apply_coord, Fin.sum_univ_three]
  simp [so2BlockSucc]

/-- Explicit vector formula for `blockDiag1SO21`. -/
theorem blockDiag1SO21_def (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    blockDiag1SO21 R u =
      WithLp.toLp 2 ![u 0, (R.1 0 0 : ℂ) * u 1 + (R.1 0 1 : ℂ) * u 2,
        (R.1 1 0 : ℂ) * u 1 + (R.1 1 1 : ℂ) * u 2, u 3] := by
  ext i; fin_cases i <;> simp

/-- `blockDiag1SO21` acts on the middle two coordinates `(u 1, u 2)` as
`soActLinearIsometryEquiv R`. -/
theorem blockDiag1SO21_middle (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u : EuclideanSpace ℂ (Fin 4)) :
    WithLp.toLp 2 ![blockDiag1SO21 R u 1, blockDiag1SO21 R u 2] =
      soActLinearIsometryEquiv R (WithLp.toLp 2 ![u 1, u 2]) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- `blockDiag1SO21` preserves the complex inner product on `EuclideanSpace ℂ (Fin 4)`. -/
@[grind =]
theorem inner_blockDiag1SO21 (R : Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (u v : EuclideanSpace ℂ (Fin 4)) :
    ⟪blockDiag1SO21 R u, blockDiag1SO21 R v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (blockDiag1SO21 R).inner_map_map u v

end OrthogonalActions

/-! ### 2. Möbius Transformations on `OnePoint ℂ` and Projective Coordinates on `ℂ²` -/

section MoebiusAndProjective

/-- The Möbius transformation action of $X = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{C})$ on the Riemann sphere `OnePoint ℂ`, sending $z \mapsto
(az + b)/(cz + d)$ with standard pole and $\infty$ conventions. -/
def moebiusAct (X : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : OnePoint ℂ) : OnePoint ℂ :=
  z.elim
    (if X.1 1 0 = 0 then ∞ else ↑(X.1 0 0 / X.1 1 0))
    (fun w : ℂ ↦
      if X.1 1 0 * w + X.1 1 1 = 0 then ∞
      else ↑((X.1 0 0 * w + X.1 0 1) / (X.1 1 0 * w + X.1 1 1)))

/-- Definitional formula for `moebiusAct`. -/
theorem moebiusAct_def (X : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : OnePoint ℂ) :
    moebiusAct X z =
      z.elim
        (if X.1 1 0 = 0 then ∞ else ↑(X.1 0 0 / X.1 1 0))
        (fun w : ℂ ↦
          if X.1 1 0 * w + X.1 1 1 = 0 then ∞
          else ↑((X.1 0 0 * w + X.1 0 1) / (X.1 1 0 * w + X.1 1 1))) := by rfl

/-- Value of `moebiusAct` at `∞`. -/
@[simp, grind =]
theorem moebiusAct_infty (X : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    moebiusAct X ∞ = if X.1 1 0 = 0 then ∞ else ↑(X.1 0 0 / X.1 1 0) := by rfl

/-- Value of `moebiusAct` at a finite complex point `w`. -/
@[simp, grind =]
theorem moebiusAct_coe (X : Matrix.GeneralLinearGroup (Fin 2) ℂ) (w : ℂ) :
    moebiusAct X (w : OnePoint ℂ) =
      if X.1 1 0 * w + X.1 1 1 = 0 then ∞
      else ↑((X.1 0 0 * w + X.1 0 1) / (X.1 1 0 * w + X.1 1 1)) := by rfl

/-- Projective coordinate $\varphi(u) = u_0 / u_1 \in \hat{\mathbb{C}}$ associated to a vector
$u \in \mathbb{C}^2$, taking the value $\infty$ when $u_1 = 0$. -/
def projCoord (u : EuclideanSpace ℂ (Fin 2)) : OnePoint ℂ :=
  if u 1 = 0 then ∞ else ↑(u 0 / u 1)

/-- Definitional formula for `projCoord`. -/
theorem projCoord_def (u : EuclideanSpace ℂ (Fin 2)) :
    projCoord u = if u 1 = 0 then ∞ else ↑(u 0 / u 1) := by rfl

/-- `projCoord` is invariant under nonzero complex scalar multiplication. -/
@[simp, grind =]
theorem projCoord_smul {c : ℂ} (hc : c ≠ 0) (u : EuclideanSpace ℂ (Fin 2)) :
    projCoord (c • u) = projCoord u := by
  rw [projCoord_def, projCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  split_ifs with h1 <;> [rfl; rw [mul_div_mul_left _ _ hc]]

private def liftOnePoint (z : OnePoint ℂ) : EuclideanSpace ℂ (Fin 2) :=
  z.elim (WithLp.toLp 2 ![1, 0]) (fun w : ℂ ↦ WithLp.toLp 2 ![w, 1])

private lemma liftOnePoint_ne_zero (z : OnePoint ℂ) : liftOnePoint z ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => intro h; simpa [liftOnePoint] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  | coe w => intro h; simpa [liftOnePoint] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h

private lemma projCoord_liftOnePoint (z : OnePoint ℂ) : projCoord (liftOnePoint z) = z := by
  induction z using OnePoint.rec <;> simp [liftOnePoint, projCoord_def]

private lemma exists_smul_liftOnePoint_projCoord {u : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ u = c • liftOnePoint (projCoord u) := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext i; fin_cases i <;> simp [h0, h1])
    have hproj : projCoord u = ∞ := by simp [projCoord_def, h1]
    refine ⟨u 0, h0, ?_⟩
    rw [hproj]
    ext i
    fin_cases i <;> simp [liftOnePoint, h1]
  · have hproj : projCoord u = ↑(u 0 / u 1) := by simp [projCoord_def, h1]
    refine ⟨u 1, h1, ?_⟩
    rw [hproj]
    ext i
    fin_cases i
    · simp only [liftOnePoint, OnePoint.elim_some, PiLp.smul_apply, smul_eq_mul]
      exact (mul_div_cancel₀ (u 0) h1).symm
    · simp [liftOnePoint]

private lemma projCoord_mulVec_liftOnePoint (X : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z : OnePoint ℂ) :
    projCoord (WithLp.toLp 2 (X.1.mulVec (liftOnePoint z).ofLp)) = moebiusAct X z := by
  induction z using OnePoint.rec with
  | infty => simp [liftOnePoint, projCoord_def, Matrix.mulVec, dotProduct]
  | coe w => simp [liftOnePoint, projCoord_def, Matrix.mulVec, dotProduct]

/-- Two nonzero vectors in $\mathbb{C}^2$ span the same line (`u₁ ∈ span {u₂}`) if and only if they
have the same projective coordinate `projCoord u₁ = projCoord u₂`. -/
theorem mem_span_singleton_iff_projCoord_eq {u₁ u₂ : EuclideanSpace ℂ (Fin 2)}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    u₁ ∈ Submodule.span ℂ {u₂} ↔ projCoord u₁ = projCoord u₂ := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hc0 : c ≠ 0 := by rintro rfl; exact hu₁ (by simpa using hc.symm)
    rw [← hc, projCoord_smul hc0]
  · obtain ⟨c₁, _, h₁⟩ := exists_smul_liftOnePoint_projCoord hu₁
    obtain ⟨c₂, hc₂, h₂⟩ := exists_smul_liftOnePoint_projCoord hu₂
    exact ⟨c₁ / c₂, by rw [h₁, h₂, heq, smul_smul, div_mul_cancel₀ _ hc₂]⟩

/-- Projective coordinates intertwine matrix multiplication by $X \in \mathrm{GL}_2(\mathbb{C})$ on
nonzero vectors with the Möbius transformation `moebiusAct X`. -/
theorem projCoord_mulVec (X : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    {u : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) :
    projCoord (WithLp.toLp 2 (X.1.mulVec u.ofLp)) = moebiusAct X (projCoord u) := by
  obtain ⟨c, hc, hu_eq⟩ := exists_smul_liftOnePoint_projCoord hu
  have hmul : WithLp.toLp 2 (X.1.mulVec u.ofLp) =
      c • WithLp.toLp 2 (X.1.mulVec (liftOnePoint (projCoord u)).ofLp) := by
    ext i
    conv_lhs => rw [hu_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hmul, projCoord_smul hc, projCoord_mulVec_liftOnePoint]

private lemma mulVec_ne_zero_of_gl2 (X : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    {u : EuclideanSpace ℂ (Fin 2)} (hu : u ≠ 0) :
    (WithLp.toLp 2 (X.1.mulVec u.ofLp) : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
  intro h0
  apply hu
  have hmul0 : X.1.mulVec u.ofLp = 0 :=
    funext fun i ↦ congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v i) h0
  have hu0 : u.ofLp = 0 := by
    calc u.ofLp = (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec u.ofLp := (Matrix.one_mulVec _).symm
      _ = ((X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ).1 * X.1).mulVec u.ofLp := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (X⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ).1.mulVec (X.1.mulVec u.ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  ext i
  exact congrFun hu0 i

/-- The identity matrix acts trivially under `moebiusAct`. -/
@[simp, grind =]
theorem moebiusAct_one (z : OnePoint ℂ) :
    moebiusAct (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) z = z := by
  rw [← projCoord_mulVec_liftOnePoint, Units.val_one, Matrix.one_mulVec, WithLp.toLp_ofLp,
    projCoord_liftOnePoint]

/-- `moebiusAct` respects matrix multiplication in $\mathrm{GL}_2(\mathbb{C})$. -/
@[simp, grind =]
theorem moebiusAct_mul (X Y : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : OnePoint ℂ) :
    moebiusAct (X * Y) z = moebiusAct X (moebiusAct Y z) := by
  rw [← projCoord_mulVec_liftOnePoint (X * Y) z, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hv := mulVec_ne_zero_of_gl2 Y (liftOnePoint_ne_zero z)
  change projCoord (WithLp.toLp 2
      (X.1.mulVec (WithLp.toLp 2 (Y.1.mulVec (liftOnePoint z).ofLp)).ofLp)) = _
  rw [projCoord_mulVec X hv, projCoord_mulVec_liftOnePoint]

/-- Group action of $\mathrm{GL}_2(\mathbb{C})$ on the Riemann sphere `OnePoint ℂ` by Möbius
transformations (`moebiusAct`). -/
scoped instance instMulActionGL2OnePoint :
    MulAction (Matrix.GeneralLinearGroup (Fin 2) ℂ) (OnePoint ℂ) where
  smul := moebiusAct
  one_smul := moebiusAct_one
  mul_smul := moebiusAct_mul

/-- Scalar multiplication by $X \in \mathrm{GL}_2(\mathbb{C})$ on `OnePoint ℂ` is `moebiusAct X`. -/
theorem gl2_smul_onePoint_def (X : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : OnePoint ℂ) :
    X • z = moebiusAct X z := by rfl

end MoebiusAndProjective

end Papers.arxiv_2507_15534
