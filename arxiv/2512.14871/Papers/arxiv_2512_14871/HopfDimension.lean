module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14871.Defs
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Tangent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Orthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Orthogonal.Tangent

/-!
# Affine Group-Scheme Hopf Ideal and Complex Dimension of Isotropy Subgroups

Defines the closed affine subgroup scheme `isotropyHopfIdeal M` of `GLₙ(ℂ)` cutting out `Σ_M`
on `A`-points for every `ℂ`-algebra `A`, and proves via Cartier's theorem
(`TauCeti.HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra`) that its Krull dimension over
`ℂ` equals `Module.finrank ℂ (isotropyLieSubmodule M)`.

## Main declarations

- `Papers.arxiv_2512_14871.isotropyHopfIdeal`: defining Hopf ideal of `Σ_M` in
  `O(GLₙ/ℂ)`.
- `Papers.arxiv_2512_14871.mem_isotropyHopfIdealPointsSubgroup_iff`: functor-of-points
  characterization `Q ∈ Σ_M(A) ↔ Q ∈ Oₙ(A) ∧ Qᵀ M Q = M`.
- `Papers.arxiv_2512_14871.ringKrullDim_isotropyHopfIdeal_eq`: Krull dimension of the coordinate
  ring of `Σ_M` equals `finrank ℂ (isotropyLieSubmodule M)`.

## Source correspondence

- Section 1 (`lines 170–188`) and Theorem 2.5 (`\label{stabw}`, complex dimension of `Σ_M` as an
  algebraic subgroup of `Oₙ(ℂ)` citing Milne `[Milne]`): `isotropyHopfIdeal`,
  `mem_isotropyHopfIdealPointsSubgroup_iff`, `ringKrullDim_isotropyHopfIdeal_eq`.

## Source notes

- None in this module.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2512_14871

open Matrix TauCeti TauCeti.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Affine group-scheme defining Hopf ideal for `Σ_M` as a closed subgroup scheme of `GLₙ(ℂ)`:
join of the orthogonal Hopf ideal (`X Xᵀ - 1`) and the matrix centralizer Hopf ideal
(`M X = X M`). -/
noncomputable def isotropyHopfIdeal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.HopfIdeal ℂ ↑(GeneralLinear.coordinateHopfAlgebra ℂ n) :=
  TauCeti.Orthogonal.definingHopfIdeal ℂ n ⊔
    TauCeti.centralizerHopfIdeal ↑(GeneralLinear.coordinateHopfAlgebra ℂ n)
      ((GeneralLinear.cotangentDualMatrixEquiv (k := ℂ) (n := n)).symm M)

/-- The `A`-points of the closed subgroup scheme cut out by `isotropyHopfIdeal M` in `GLₙ(ℂ)`
are precisely the orthogonal matrices `Q ∈ Oₙ(A)` satisfying `Qᵀ M Q = M`. -/
theorem mem_isotropyHopfIdealPointsSubgroup_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    {A : Type*} [CommRing A] [Algebra ℂ A] (Q : GL (Fin n) A) :
    Q ∈ GeneralLinear.hopfIdealPointsSubgroup n (isotropyHopfIdeal M) A ↔
      (Q : Matrix (Fin n) (Fin n) A) ∈ Matrix.orthogonalGroup (Fin n) A ∧
        (Q : Matrix (Fin n) (Fin n) A)ᵀ * M.map (algebraMap ℂ A) *
            (Q : Matrix (Fin n) (Fin n) A) =
          M.map (algebraMap ℂ A) := by
  rw [isotropyHopfIdeal, GeneralLinear.hopfIdealPointsSubgroup_sup, Subgroup.mem_inf,
    GeneralLinear.mem_hopfIdealPointsSubgroup_iff,
    GeneralLinear.mem_hopfIdealPointsSubgroup_iff]
  have h1 : (∀ x ∈ TauCeti.Orthogonal.definingHopfIdeal ℂ n,
      ((GeneralLinear.pointsMulEquiv (R := ℂ) n).symm Q).ofConv x = 0) ↔
      (Q : Matrix (Fin n) (Fin n) A) ∈ Matrix.orthogonalGroup (Fin n) A := by
    have h := TauCeti.Orthogonal.mem_definingPointsSubgroup_iff ℂ n
      ((GeneralLinear.pointsMulEquiv (R := ℂ) n).symm Q)
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, MulEquiv.apply_symm_apply] at h
    exact h
  have h2 : (∀ x ∈ TauCeti.centralizerHopfIdeal ↑(GeneralLinear.coordinateHopfAlgebra ℂ n)
        ((GeneralLinear.cotangentDualMatrixEquiv (k := ℂ) (n := n)).symm M),
      ((GeneralLinear.pointsMulEquiv (R := ℂ) n).symm Q).ofConv x = 0) ↔
      Commute (Q : Matrix (Fin n) (Fin n) A) (M.map (algebraMap ℂ A)) := by
    have h := GeneralLinear.centralizerHopfIdeal_le_ker_iff_commute
      ((GeneralLinear.cotangentDualMatrixEquiv (k := ℂ) (n := n)).symm M)
      ((GeneralLinear.pointsMulEquiv (R := ℂ) n).symm Q)
    rw [MulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    simpa only [IsConcreteLE.le_iff, HopfIdeal.mem_toIdeal, RingHom.mem_ker] using h
  rw [h1, h2]
  refine ⟨fun ⟨hO, hC⟩ => ⟨hO, ?_⟩, fun ⟨hO, hM⟩ => ⟨hO, ?_⟩⟩
  · have hQTQ : (Q : Matrix (Fin n) (Fin n) A)ᵀ * (Q : Matrix (Fin n) (Fin n) A) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hO
    rw [Matrix.mul_assoc, ← hC.eq, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  · have hQQT : (Q : Matrix (Fin n) (Fin n) A) * (Q : Matrix (Fin n) (Fin n) A)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp hO
    rw [Commute, SemiconjBy]
    calc
      (Q : Matrix (Fin n) (Fin n) A) * M.map (algebraMap ℂ A) =
          (Q : Matrix (Fin n) (Fin n) A) *
            ((Q : Matrix (Fin n) (Fin n) A)ᵀ * M.map (algebraMap ℂ A) *
              (Q : Matrix (Fin n) (Fin n) A)) := by rw [hM]
      _ = ((Q : Matrix (Fin n) (Fin n) A) * (Q : Matrix (Fin n) (Fin n) A)ᵀ) *
            M.map (algebraMap ℂ A) * (Q : Matrix (Fin n) (Fin n) A) := by
          simp only [Matrix.mul_assoc]
      _ = M.map (algebraMap ℂ A) * (Q : Matrix (Fin n) (Fin n) A) := by
          rw [hQQT, Matrix.one_mul]

/-- By Cartier's theorem and smooth group dimension (`TauCeti.HopfIdeal`), the Krull dimension of
the coordinate Hopf algebra of `Σ_M` over `ℂ` equals `finrank ℂ (isotropyLieSubmodule M)`. -/
theorem ringKrullDim_isotropyHopfIdeal_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ringKrullDim (↑(GeneralLinear.coordinateHopfAlgebra ℂ n) ⧸
        (isotropyHopfIdeal M).toIdeal) =
      (Module.finrank ℂ (isotropyLieSubmodule M) : WithBot ℕ∞) := by
  let x := (GeneralLinear.cotangentDualMatrixEquiv (k := ℂ) (n := n)).symm M
  rw [isotropyHopfIdeal,
    TauCeti.HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra
      (TauCeti.Orthogonal.definingHopfIdeal ℂ n ⊔
        TauCeti.centralizerHopfIdeal ↑(GeneralLinear.coordinateHopfAlgebra ℂ n) x)]
  congr 1
  have hmem_cent (d : Derivation ℂ ↑(GeneralLinear.coordinateHopfAlgebra ℂ n)
      (Bialgebra.CounitAlgebra ℂ ↑(GeneralLinear.coordinateHopfAlgebra ℂ n) ℂ)) :
      d ∈ (TauCeti.centralizerHopfIdeal ↑(GeneralLinear.coordinateHopfAlgebra ℂ n) x).lieSubalgebra
        (B := ℂ) ↔ GeneralLinear.tangentMatrix n d * M = M * GeneralLinear.tangentMatrix n d := by
    rw [TauCeti.mem_lieSubalgebra_centralizerHopfIdeal_iff x d,
      ← (GeneralLinear.tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).injective.eq_iff, map_zero]
    change (GeneralLinear.tangentLieEquivMatrix (R := ℂ) (B := ℂ) n)
        ⁅Derivation.cotangentDualLieEquiv x, d⁆ = 0 ↔ _
    rw [LieEquiv.map_lie]
    have hx : GeneralLinear.tangentLieEquivMatrix (R := ℂ) (B := ℂ) n
        (Derivation.cotangentDualLieEquiv (R := ℂ)
          (H := ↑(GeneralLinear.coordinateHopfAlgebra ℂ n)) x) = M := by
      rw [GeneralLinear.tangentLieEquivMatrix_apply, Derivation.cotangentDualLieEquiv_apply,
        ← GeneralLinear.cotangentDualMatrixEquiv_apply]
      exact (GeneralLinear.cotangentDualMatrixEquiv (k := ℂ) (n := n)).apply_symm_apply M
    rw [hx, GeneralLinear.tangentLieEquivMatrix_apply]
    change M * GeneralLinear.tangentMatrix n d - GeneralLinear.tangentMatrix n d * M = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  let e : (TauCeti.Orthogonal.definingHopfIdeal ℂ n ⊔
      TauCeti.centralizerHopfIdeal ↑(GeneralLinear.coordinateHopfAlgebra ℂ n) x).lieSubalgebra
        (B := ℂ) ≃ₗ[ℂ] isotropyLieSubmodule M :=
    { toFun := fun d => ⟨GeneralLinear.tangentMatrix n d.1, by
        have h := (TauCeti.HopfIdeal.mem_lieSubalgebra_sup_iff _ _ d.1).mp d.2
        rw [mem_isotropyLieSubmodule_iff]
        exact ⟨(TauCeti.Orthogonal.mem_lieSubalgebra_definingHopfIdeal_iff n d.1).mp h.1,
          (hmem_cent d.1).mp h.2⟩⟩
      invFun := fun X => ⟨(GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n).symm X.1, by
        rw [TauCeti.HopfIdeal.mem_lieSubalgebra_sup_iff]
        have hX := (mem_isotropyLieSubmodule_iff M X.1).mp X.2
        have happly : GeneralLinear.tangentMatrix n
            ((GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n).symm X.1) = X.1 := by
          rw [← GeneralLinear.tangentLinearEquivMatrix_apply, LinearEquiv.apply_symm_apply]
        refine ⟨(TauCeti.Orthogonal.mem_lieSubalgebra_definingHopfIdeal_iff n _).mpr ?_,
          (hmem_cent _).mpr ?_⟩
        · rw [happly]; exact hX.1
        · rw [happly]; exact hX.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun d => Subtype.ext (by
        change (GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n).symm
            (GeneralLinear.tangentMatrix n d.1) = d.1
        rw [← GeneralLinear.tangentLinearEquivMatrix_apply, LinearEquiv.symm_apply_apply])
      right_inv := fun X => Subtype.ext (by
        change GeneralLinear.tangentMatrix n
            ((GeneralLinear.tangentLinearEquivMatrix (R := ℂ) (B := ℂ) n).symm X.1) = X.1
        rw [← GeneralLinear.tangentLinearEquivMatrix_apply, LinearEquiv.apply_symm_apply]) }
  exact e.finrank_eq

end Papers.arxiv_2512_14871
