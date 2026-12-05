module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren J. Edwards, "Shifted Partial
   Derivative Polynomial Rank and Codimension", arXiv:2512.20729,
   https://arxiv.org/abs/2512.20729. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2512_20729.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Foundational Properties of SPDP Rank and Codimension

This module formalizes the foundational structural properties of the SPDP framework in
Sections 5.6, 6, 8, 10, and 11.1 of Darren J. Edwards, *Shifted Partial Derivative Polynomial
Rank and Codimension* (`arXiv:2512.20729`):

* `submatrix_monotonicity` (`lem:submatrix-monotonicity`): deleting rows and/or columns cannot
  increase the rank of `M_{κ,ℓ}(p)`.
* `blocked_rank_monotone` (`prop:blocked-rank-monotone`) and `blocked_rank_eq_of_trivial`
  (`rem:rank-comparison`): `Γ^B_{κ,ℓ}(p) ≤ Γ_{κ,ℓ}(p)`, with equality for the unfiltered trivial
  partition.
* `spdpRank_mono_shift` and `cumSPDPRank_mono_deriv` (`prop:monotonicity-params`): monotonicity
  in the shift parameter `ℓ` and in the cumulative derivative order `κ`.
* `spdpRank_basis_invariant`, `spdpCodim_basis_invariant`, `spdpRank_perm_invariant`, and
  `spdpCodim_perm_invariant` (`prop:basis-and-perm-invariance`): change-of-basis invariance (with
  the explicit coordinate relation `M = M' * Tᵀ`) and variable-permutation invariance.
* `affine_not_preserve_boolIdeal` (`rem:affine-scope`): explicit scope witness showing general
  affine substitutions need not preserve the Boolean ideal `⟨xᵢ² - xᵢ⟩`.
* `codim_lower_bound_of_rank_upper_bound` (`cor:codim-template`): dual codimension bound.
* Section 10 worked example (`main.tex:1917-1932`): `p(x₁,x₂,x₃) = x₁ x₂ + x₂ x₃` at
  `(κ, ℓ) = (1, 1)` with exact ambient dimension `7`, exact SPDP rank `6` (for `char F ≠ 2`),
  and exact SPDP codimension `1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_20729

open MvPolynomial

/-! ### Submatrix monotonicity and blocking (`lem:submatrix-monotonicity`,
`prop:blocked-rank-monotone`) -/

/-- **Lemma (`lem:submatrix-monotonicity`, `main.tex:536-543`)**: Any submatrix of `M_{κ,ℓ}(p)`
obtained by restricting rows and/or columns has rank at most `Γ_{κ,ℓ}(p)`. -/
theorem submatrix_monotonicity {σ F m₀ n₀ : Type*} [Field F] [Fintype σ]
    [Fintype n₀] (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (r : m₀ → SPDPRowIdx σ κ ℓ) (c : n₀ → mlBasisIdx σ (ambientDeg p κ ℓ)) :
    ((spdpMatrix p κ ℓ).submatrix r c).rank ≤ spdpRank p κ ℓ := by
  rw [spdpRank_eq_rank_matrix]
  exact Matrix.rank_submatrix_le (spdpMatrix p κ ℓ) r c

/-- **Proposition (`prop:blocked-rank-monotone`, `main.tex:514-520`)**: For every polynomial `p`
and every block-admissible row/column restriction, `Γ^B_{κ,ℓ}(p) ≤ Γ_{κ,ℓ}(p)`. -/
theorem blocked_rank_monotone {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (rowAdm : SPDPRowIdx σ κ ℓ → Prop)
    (colAdm : mlBasisIdx σ (ambientDeg p κ ℓ) → Prop) [DecidablePred colAdm] :
    blockedSPDPRank p κ ℓ rowAdm colAdm ≤ spdpRank p κ ℓ := by
  rw [blockedSPDPRank_eq, blockedSPDPMatrix_eq]
  exact submatrix_monotonicity p κ ℓ Subtype.val Subtype.val

/-- **Remark (`rem:rank-comparison`, `main.tex:1989-1990`)**: Taking the trivial unrestricted
partition recovers the unblocked SPDP rank exactly. -/
theorem blocked_rank_eq_of_trivial {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    blockedSPDPRank p κ ℓ (fun _ ↦ True) (fun _ ↦ True) = spdpRank p κ ℓ := by
  rw [blockedSPDPRank_eq, blockedSPDPMatrix_eq, spdpRank_eq_rank_matrix]
  exact Matrix.rank_submatrix (spdpMatrix p κ ℓ)
    (Equiv.subtypeUnivEquiv fun _ ↦ trivial) (Equiv.subtypeUnivEquiv fun _ ↦ trivial)

/-! ### Monotonicity in parameters (`prop:monotonicity-params`) -/

/-- **Proposition (`prop:monotonicity-params` (i), `main.tex:580-583`)**: SPDP rank is monotone
non-decreasing in the shift degree bound `ℓ`. -/
theorem spdpRank_mono_shift {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ : ℕ) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    spdpRank p κ ℓ ≤ spdpRank p κ ℓ' := by
  rw [spdpRank_eq_finrank_spdpSpace, spdpRank_eq_finrank_spdpSpace]
  have hfin : Module.Finite F (spdpSpace p κ ℓ') := finite_spdpSpace p κ ℓ'
  refine Submodule.finrank_mono ?_
  rw [spdpSpace_eq_span, spdpSpace_eq_span, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact Submodule.subset_span
    ⟨⟨r.derivSet, r.derivCard, r.shiftSet, r.shiftCard.trans hℓ⟩, by simp [spdpGen_eq]⟩

/-- Unquotiented classical SPD dimension is monotone non-decreasing in the shift bound `ℓ`. -/
theorem stdSPDPRank_mono_shift {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ : ℕ) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    stdSPDPRank p κ ℓ ≤ stdSPDPRank p κ ℓ' := by
  have hfin : Module.Finite F (stdSPDPSpace p κ ℓ') := finite_stdSPDPSpace p κ ℓ'
  rw [stdSPDPRank_eq_finrank, stdSPDPRank_eq_finrank]
  refine Submodule.finrank_mono ?_
  rw [stdSPDPSpace_eq_span, stdSPDPSpace_eq_span, Submodule.span_le]
  rintro q ⟨α, m, rfl⟩
  exact Submodule.subset_span ⟨α, ⟨m.1, m.2.trans hℓ⟩, rfl⟩

/-- **Proposition (`prop:monotonicity-params` (ii), `main.tex:584-596`)**: Cumulative SPDP rank
`Γ_{≤ κ, ℓ}(p)` is monotone non-decreasing in the derivative order bound `κ`. -/
theorem cumSPDPRank_mono_deriv {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) {κ κ' : ℕ} (hκ : κ ≤ κ') (ℓ : ℕ) :
    cumSPDPRank p κ ℓ ≤ cumSPDPRank p κ' ℓ := by
  rw [cumSPDPRank_eq_finrank, cumSPDPRank_eq_finrank]
  have hfin : Module.Finite F (cumSPDPSpace p κ' ℓ) := finite_cumSPDPSpace p κ' ℓ
  refine Submodule.finrank_mono ?_
  rw [cumSPDPSpace_eq_span, cumSPDPSpace_eq_span, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact Submodule.subset_span
    ⟨⟨r.derivSet, r.derivCard.trans hκ, r.shiftSet, r.shiftCard⟩, by simp [cumSPDPGen_eq]⟩

/-! ### Basis invariance and variable-permutation invariance (`prop:basis-and-perm-invariance`) -/

/-- Explicit matrix change-of-coordinates identity `M = M' * Tᵀ` where `T` converts `B'`-coordinates
to canonical `B_{κ,ℓ}`-coordinates (`main.tex:707`). -/
theorem spdpMatrix_eq_mul_toMatrix_transpose {σ F ι : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    [Fintype ι] (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (B' : Module.Basis ι F (mlAmbientSpace σ F (ambientDeg p κ ℓ))) :
    spdpMatrix p κ ℓ =
      spdpMatrixInBasis p κ ℓ B' *
        ((mlAmbientBasis σ F (ambientDeg p κ ℓ)).toMatrix B').transpose := by
  ext r b
  rw [spdpMatrix_eq_inBasis, Matrix.mul_apply]
  simp only [spdpMatrixInBasis_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  let v : mlAmbientSpace σ F (ambientDeg p κ ℓ) := ⟨spdpGen p r, spdpGen_mem_ambient p r⟩
  let φ : mlAmbientSpace σ F (ambientDeg p κ ℓ) →ₗ[F] F :=
    (LinearMap.proj b).comp (mlAmbientBasis σ F (ambientDeg p κ ℓ)).equivFun.toLinearMap
  have hv := congrArg φ (B'.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  exact hv.symm

/-- **Proposition (`prop:basis-and-perm-invariance` (i), `main.tex:672-674`)**: Replacing the
canonical basis `B_{κ,ℓ}` of `W_{κ,ℓ}(p)` by any other basis `B'` preserves SPDP rank. -/
theorem spdpRank_basis_invariant {σ F ι : Type*} [Field F] [Fintype σ]
    [Fintype ι] (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (B' : Module.Basis ι F (mlAmbientSpace σ F (ambientDeg p κ ℓ))) :
    (spdpMatrixInBasis p κ ℓ B').rank = spdpRank p κ ℓ := by
  rw [rank_spdpMatrixInBasis_eq_finrank, spdpRank_eq_finrank_spdpSpace]

/-- **Proposition (`prop:basis-and-perm-invariance` (i), codimension)**: Replacing `B_{κ,ℓ}` by
any other basis `B'` of `W_{κ,ℓ}(p)` also preserves SPDP codimension. -/
theorem spdpCodim_basis_invariant {σ F ι : Type*} [Field F] [Fintype σ]
    [Fintype ι] (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (B' : Module.Basis ι F (mlAmbientSpace σ F (ambientDeg p κ ℓ))) :
    Fintype.card ι - (spdpMatrixInBasis p κ ℓ B').rank = spdpCodim p κ ℓ := by
  have hcard : Fintype.card ι = spdpAmbientDim p κ ℓ := by
    rw [← Module.finrank_eq_card_basis B', spdpAmbientDim_eq_finrank]
  rw [hcard, spdpRank_basis_invariant, spdpCodim_eq]

/-- Variable permutations preserve total degree. -/
theorem totalDegree_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (p : MvPolynomial σ R) : (rename e p).totalDegree = p.totalDegree := by
  refine le_antisymm (totalDegree_rename_le e p) ?_
  calc p.totalDegree = (rename e.symm (rename e p)).totalDegree := by
        rw [rename_rename, e.symm_comp_self, rename_id_apply]
    _ ≤ (rename e p).totalDegree := totalDegree_rename_le e.symm (rename e p)

/-- Variable permutations preserve the ambient degree bound `D = max(0, deg(p) - κ + ℓ)`. -/
theorem ambientDeg_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (p : MvPolynomial σ R) (κ ℓ : ℕ) :
    ambientDeg (rename e p) κ ℓ = ambientDeg p κ ℓ := by
  simp only [ambientDeg_eq, totalDegree_rename_equiv]

/-- Variable relabeling transforms SPDP generators equivariantly (`main.tex:741-744`). -/
theorem spdpGen_rename_equiv {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (π : Equiv.Perm σ) (p : MvPolynomial σ F) (r : SPDPRowIdx σ κ ℓ) :
    spdpGen (rename π p) r =
      rename π (spdpGen p
        (⟨r.derivSet.map π.symm.toEmbedding, by simp [r.derivCard],
         r.shiftSet.map π.symm.toEmbedding, by simp [r.shiftCard]⟩ : SPDPRowIdx σ κ ℓ)) := by
  have hderiv : r.derivSet = (r.derivSet.map π.symm.toEmbedding).map π.toEmbedding := by
    ext i
    simp
  have hshift : r.shiftSet = (r.shiftSet.map π.symm.toEmbedding).map π.toEmbedding := by
    ext i
    simp
  rw [spdpGen_eq, spdpGen_eq, ← multilinearReduce_rename π]
  congr 1
  rw [map_mul, rename_mlMonomial, ← hshift, ← setPDeriv_rename π.injective]
  have hemb : (⟨⇑π, π.injective⟩ : σ ↪ σ) = π.toEmbedding := rfl
  rw [hemb, ← hderiv]

/-- Variable permutations act on the SPDP matrix by row and column permutations (`main.tex:756`). -/
theorem spdpMatrix_rename_equiv {σ F : Type*} [CommRing F] [Fintype σ]
    (π : Equiv.Perm σ) (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    ∃ (eRow : SPDPRowIdx σ κ ℓ ≃ SPDPRowIdx σ κ ℓ)
      (eCol : mlBasisIdx σ (ambientDeg (rename π p) κ ℓ) ≃ mlBasisIdx σ (ambientDeg p κ ℓ)),
      spdpMatrix (rename π p) κ ℓ = (spdpMatrix p κ ℓ).submatrix eRow eCol := by
  classical
  let eRow : SPDPRowIdx σ κ ℓ ≃ SPDPRowIdx σ κ ℓ :=
    { toFun := fun r ↦
        ⟨r.derivSet.map π.symm.toEmbedding, by simp [r.derivCard],
         r.shiftSet.map π.symm.toEmbedding, by simp [r.shiftCard]⟩
      invFun := fun r ↦
        ⟨r.derivSet.map π.toEmbedding, by simp [r.derivCard],
         r.shiftSet.map π.toEmbedding, by simp [r.shiftCard]⟩
      left_inv := fun r ↦ by ext i <;> simp
      right_inv := fun r ↦ by ext i <;> simp }
  let eCol : mlBasisIdx σ (ambientDeg (rename π p) κ ℓ) ≃ mlBasisIdx σ (ambientDeg p κ ℓ) :=
    { toFun := fun b ↦ ⟨b.1.map π.symm.toEmbedding, by
        simpa [ambientDeg_rename_equiv] using b.2⟩
      invFun := fun b ↦ ⟨b.1.map π.toEmbedding, by
        simpa [ambientDeg_rename_equiv] using b.2⟩
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun b ↦ by ext i; simp }
  refine ⟨eRow, eCol, ?_⟩
  ext r b
  simp only [spdpMatrix_apply, Matrix.submatrix_apply]
  rw [spdpGen_rename_equiv π p r]
  have hmap : subsetExponents b.1 = Finsupp.mapDomain π (subsetExponents (eCol b).1) := by
    rw [mapDomain_subsetExponents]
    congr 1
    ext i
    simp [eCol]
  rw [hmap, coeff_rename_mapDomain π π.injective]
  rfl

/-- **Proposition (`prop:basis-and-perm-invariance` (ii), `main.tex:675-682`)**: Variable
permutations preserve SPDP rank. -/
theorem spdpRank_perm_invariant {σ F : Type*} [Field F] [Fintype σ]
    (π : Equiv.Perm σ) (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpRank (rename π p) κ ℓ = spdpRank p κ ℓ := by
  obtain ⟨eRow, eCol, hmat⟩ := spdpMatrix_rename_equiv π p κ ℓ
  rw [spdpRank_eq_rank_matrix, hmat, Matrix.rank_submatrix, spdpRank_eq_rank_matrix]

/-- **Proposition (`prop:basis-and-perm-invariance` (ii), codimension)**: Variable permutations
preserve SPDP codimension. -/
theorem spdpCodim_perm_invariant {σ F : Type*} [Field F] [Fintype σ]
    (π : Equiv.Perm σ) (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpCodim (rename π p) κ ℓ = spdpCodim p κ ℓ := by
  rw [spdpCodim_eq, spdpCodim_eq, spdpRank_perm_invariant, spdpAmbientDim_eq, spdpAmbientDim_eq,
    ambientDeg_rename_equiv]

/-- Variable permutations also preserve the unquotiented classical SPD dimension. -/
theorem stdSPDPRank_perm_invariant {σ F : Type*} [Field F]
    (π : Equiv.Perm σ) (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    stdSPDPRank (rename π p) κ ℓ = stdSPDPRank p κ ℓ := by
  rw [stdSPDPRank_eq_finrank, stdSPDPRank_eq_finrank]
  have hmap : (stdSPDPSpace p κ ℓ).map (rename π).toLinearMap = stdSPDPSpace (rename π p) κ ℓ := by
    rw [stdSPDPSpace_eq_span, stdSPDPSpace_eq_span, Submodule.map_span]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨α, m, rfl⟩, rfl⟩
      refine ⟨π ∘ α, ⟨m.1.mapDomain π, by simpa [Finsupp.degree_mapDomain] using m.2⟩, ?_⟩
      change rename π (monomial m.1 1 * iteratedPDeriv α p) = _
      rw [map_mul, rename_monomial, iteratedPDeriv_rename π.injective]
    · rintro ⟨α, m, rfl⟩
      refine ⟨monomial (m.1.mapDomain π.symm) 1 * iteratedPDeriv (π.symm ∘ α) p,
        ⟨π.symm ∘ α, ⟨m.1.mapDomain π.symm, by simpa [Finsupp.degree_mapDomain] using m.2⟩, rfl⟩,
        ?_⟩
      change rename π (monomial (m.1.mapDomain π.symm) 1 * iteratedPDeriv (π.symm ∘ α) p) = _
      rw [map_mul, rename_monomial, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
        Finsupp.mapDomain_id, ← iteratedPDeriv_rename π.injective]
      have hcomp : (⇑π ∘ (⇑π.symm ∘ α)) = α := by
        funext i
        simp
      rw [hcomp]
  rw [← hmap]
  exact ((Submodule.equivMapOfInjective (rename π).toLinearMap (rename_injective π π.injective)
    (stdSPDPSpace p κ ℓ)).finrank_eq).symm

/-- **Remark (`rem:affine-scope`, `main.tex:776-781`, `2001-2018`)**: A general linear/affine
variable substitution does not preserve the Boolean ideal `⟨xᵢ² - xᵢ⟩` over `ℚ`: substituting
`x₀ ↦ x₀ + x₁` sends `x₀² - x₀ ∈ boolIdeal` to `(x₀ + x₁)² - (x₀ + x₁) ∉ boolIdeal`. -/
theorem affine_not_preserve_boolIdeal :
    let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      aeval (fun i : Fin 2 ↦ if i = 0 then X 0 + X 1 else X 1)
    (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) ℚ) ∈ Cslib.BitString.boolIdeal (Fin 2) ℚ ∧
    φ (X 0 ^ 2 - X 0) ∉ Cslib.BitString.boolIdeal (Fin 2) ℚ := by
  refine ⟨Cslib.BitString.X_sq_sub_X_mem_boolIdeal (Fin 2) ℚ 0, ?_⟩
  intro hmem
  have hev := (Cslib.BitString.mem_boolIdeal_iff_forall_eval_bitPoint.1 hmem) (fun _ ↦ true)
  simp only [map_sub, map_pow, aeval_X, ↓reduceIte, eval_add, eval_X, Cslib.BitString.bitPoint,
    Cslib.BitString.bitVal] at hev
  norm_num at hev

/-! ### Dual codimension bound (`cor:codim-template`) -/

/-- **Corollary (`cor:codim-template`, `main.tex:1684-1690`)**: Any upper bound `Γ_{κ,ℓ}(p) ≤ U`
translates into the codimension lower bound `codim_{κ,ℓ}(p) ≥ N_{κ,ℓ}(p) - U`. -/
theorem codim_lower_bound_of_rank_upper_bound {σ F : Type*} [CommRing F] [Fintype σ]
    {p : MvPolynomial σ F} {κ ℓ U : ℕ} (hU : spdpRank p κ ℓ ≤ U) :
    spdpAmbientDim p κ ℓ - U ≤ spdpCodim p κ ℓ := by
  rw [spdpCodim_eq]
  exact Nat.sub_le_sub_left hU (spdpAmbientDim p κ ℓ)

/-- Integer-valued form of `cor:codim-template` without natural-number truncation. -/
theorem codim_lower_bound_of_rank_upper_bound_int {σ F : Type*} [Field F] [Fintype σ]
    {p : MvPolynomial σ F} {κ ℓ U : ℕ} (hU : spdpRank p κ ℓ ≤ U) :
    (spdpAmbientDim p κ ℓ : ℤ) - (U : ℤ) ≤ (spdpCodim p κ ℓ : ℤ) := by
  have hadd := spdpRank_add_spdpCodim p κ ℓ
  omega

/-! ### Section 10: Worked example (`main.tex:1917-1932`) -/

/-- The worked-example polynomial `p(x₁, x₂, x₃) = x₁ x₂ + x₂ x₃` (`main.tex:1918`). -/
noncomputable def toyExamplePoly (F : Type*) [CommRing F] : MvPolynomial (Fin 3) F :=
  X 0 * X 1 + X 1 * X 2

/-- `toyExamplePoly F` is multilinear. -/
theorem toyExamplePoly_isMultilinear (F : Type*) [CommRing F] :
    IsMultilinearPoly (toyExamplePoly F) := by
  have h01 : (X 0 * X 1 : MvPolynomial (Fin 3) F) = mlMonomial ({0, 1} : Finset (Fin 3)) := by
    rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  have h12 : (X 1 * X 2 : MvPolynomial (Fin 3) F) = mlMonomial ({1, 2} : Finset (Fin 3)) := by
    rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  rw [isMultilinearPoly_iff, toyExamplePoly, h01, h12]
  exact Submodule.add_mem _ (mlMonomial_mem_restrictDegree _) (mlMonomial_mem_restrictDegree _)

/-- First partial derivative `∂_{x₁} p = x₂` (`main.tex:1925`). -/
theorem toyExamplePoly_pderiv_0 (F : Type*) [CommRing F] :
    pderiv 0 (toyExamplePoly F) = X 1 := by
  simp [toyExamplePoly]

/-- First partial derivative `∂_{x₂} p = x₁ + x₃` (`main.tex:1925`). -/
theorem toyExamplePoly_pderiv_1 (F : Type*) [CommRing F] :
    pderiv 1 (toyExamplePoly F) = X 0 + X 2 := by
  simp [toyExamplePoly]

/-- First partial derivative `∂_{x₃} p = x₂` (`main.tex:1925`). -/
theorem toyExamplePoly_pderiv_2 (F : Type*) [CommRing F] :
    pderiv 2 (toyExamplePoly F) = X 1 := by
  simp [toyExamplePoly]

/-- Over any nontrivial ring, `toyExamplePoly F` has total degree `2`. -/
theorem toyExamplePoly_totalDegree (F : Type*) [CommRing F] [Nontrivial F] :
    (toyExamplePoly F).totalDegree = 2 := by
  have h01 : (X 0 * X 1 : MvPolynomial (Fin 3) F) = mlMonomial ({0, 1} : Finset (Fin 3)) := by
    rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  have h12 : (X 1 * X 2 : MvPolynomial (Fin 3) F) = mlMonomial ({1, 2} : Finset (Fin 3)) := by
    rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  refine le_antisymm ?_ ?_
  · rw [toyExamplePoly, h01, h12]
    exact (totalDegree_add _ _).trans
      (max_le ((totalDegree_mlMonomial_le _).trans (by decide))
        ((totalDegree_mlMonomial_le _).trans (by decide)))
  · have hmem : subsetExponents ({0, 1} : Finset (Fin 3)) ∈ (toyExamplePoly F).support := by
      rw [mem_support_iff, toyExamplePoly, h01, h12, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_mlMonomial, coeff_mlMonomial]
      have hne : subsetExponents ({1, 2} : Finset (Fin 3)) ≠
          subsetExponents ({0, 1} : Finset (Fin 3)) :=
        fun h ↦ by
          have := subsetExponents_injective h
          exact absurd this (by decide)
      simp [hne]
    have hdeg : (subsetExponents ({0, 1} : Finset (Fin 3))).degree ≤
        (toyExamplePoly F).totalDegree := le_totalDegree hmem
    rw [degree_subsetExponents] at hdeg
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card).trans hdeg

/-- For `(κ, ℓ) = (1, 1)`, the ambient basis `B_{1,1}` of `toyExamplePoly F` has size `7`
(`main.tex:1921`). -/
theorem toyExamplePoly_ambientDim (F : Type*) [CommRing F] [Nontrivial F] :
    spdpAmbientDim (toyExamplePoly F) 1 1 = 7 := by
  rw [spdpAmbientDim_eq_sum_choose, ambientDeg_eq, toyExamplePoly_totalDegree]
  decide

/-- Exact SPDP space characterization for the worked example (`char F ≠ 2`): `V_{1,1}(p)` equals
the 6-dimensional span of all nonempty multilinear monomials of degree at most `2`. -/
theorem toyExamplePoly_spdpRank {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    spdpRank (toyExamplePoly F) 1 1 = 6 := by
  rw [spdpRank_eq_finrank_spdpSpace]
  let S6 : Set (mlBasisIdx (Fin 3) 2) := { A | A.1 ≠ ∅ }
  have hmemGen : ∀ (i : Fin 3) (T : Finset (Fin 3)) (hT : T.card ≤ 1),
      multilinearReduce (mlMonomial T * pderiv i (toyExamplePoly F)) ∈
        spdpSpace (toyExamplePoly F) 1 1 := fun i T hT ↦ by
    have hcard : ({i} : Finset (Fin 3)).card = 1 := Finset.card_singleton i
    have hmem := spdpGen_mem_spdpSpace (toyExamplePoly F)
      (⟨{i}, hcard, T, hT⟩ : SPDPRowIdx (Fin 3) 1 1)
    simpa only [spdpGen_eq, setPDeriv_singleton] using hmem
  have hX1 : (X 1 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := hmemGen 0 ∅ (by decide)
    rw [toyExamplePoly_pderiv_0, mlMonomial_empty, one_mul] at h
    have hml : (X 1 : MvPolynomial (Fin 3) F) ∈ restrictDegree (Fin 3) F 1 := by
      simpa [mlMonomial_eq_prod] using mlMonomial_mem_restrictDegree (R := F) ({1} : Finset (Fin 3))
    rwa [multilinearReduce_eq_self hml] at h
  have hX01 : (X 0 * X 1 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := hmemGen 0 {0} (by decide)
    rw [toyExamplePoly_pderiv_0, mlMonomial_eq_prod, Finset.prod_singleton] at h
    have hml : (X 0 * X 1 : MvPolynomial (Fin 3) F) ∈ restrictDegree (Fin 3) F 1 := by
      have hEq : (X 0 * X 1 : MvPolynomial (Fin 3) F) = mlMonomial ({0, 1} : Finset (Fin 3)) := by
        rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      rw [hEq]
      exact mlMonomial_mem_restrictDegree _
    rwa [multilinearReduce_eq_self hml] at h
  have hX12 : (X 1 * X 2 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := hmemGen 0 {2} (by decide)
    rw [toyExamplePoly_pderiv_0, mlMonomial_eq_prod, Finset.prod_singleton, mul_comm] at h
    have hml : (X 1 * X 2 : MvPolynomial (Fin 3) F) ∈ restrictDegree (Fin 3) F 1 := by
      have hEq : (X 1 * X 2 : MvPolynomial (Fin 3) F) = mlMonomial ({1, 2} : Finset (Fin 3)) := by
        rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
      rw [hEq]
      exact mlMonomial_mem_restrictDegree _
    rwa [multilinearReduce_eq_self hml] at h
  have hX0_add_X2 : (X 0 + X 2 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := hmemGen 1 ∅ (by decide)
    rw [toyExamplePoly_pderiv_1, mlMonomial_empty, one_mul] at h
    have hml : (X 0 + X 2 : MvPolynomial (Fin 3) F) ∈ restrictDegree (Fin 3) F 1 :=
      Submodule.add_mem _
        (by simpa [mlMonomial_eq_prod] using mlMonomial_mem_restrictDegree (R :=
          F) ({0} : Finset (Fin 3)))
        (by simpa [mlMonomial_eq_prod] using mlMonomial_mem_restrictDegree (R :=
          F) ({2} : Finset (Fin 3)))
    rwa [multilinearReduce_eq_self hml] at h
  have hX0_add_X02 :
      (X 0 + X 0 * X 2 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := hmemGen 1 {0} (by decide)
    rw [toyExamplePoly_pderiv_1, mlMonomial_eq_prod, Finset.prod_singleton, mul_add, map_add] at h
    have hsq : multilinearReduce (X 0 * X 0 : MvPolynomial (Fin 3) F) = X 0 := by
      have h0 : (X 0 : MvPolynomial (Fin 3) F) = mlMonomial ({0} : Finset (Fin 3)) := by
        rw [mlMonomial_eq_prod, Finset.prod_singleton]
      rw [h0, multilinearReduce_mlMonomial_mul, Finset.union_idempotent]
    have h02 : multilinearReduce (X 0 * X 2 : MvPolynomial (Fin 3) F) = X 0 * X 2 := by
      have hEq : (X 0 * X 2 : MvPolynomial (Fin 3) F) = mlMonomial ({0, 2} : Finset (Fin 3)) := by
        rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
      rw [hEq]
      exact multilinearReduce_eq_self (mlMonomial_mem_restrictDegree _)
    rwa [hsq, h02] at h
  have hX02_add_X2 :
      (X 0 * X 2 + X 2 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := hmemGen 1 {2} (by decide)
    rw [toyExamplePoly_pderiv_1, mlMonomial_eq_prod, Finset.prod_singleton, mul_add, map_add] at h
    have hsq : multilinearReduce (X 2 * X 2 : MvPolynomial (Fin 3) F) = X 2 := by
      have h2' : (X 2 : MvPolynomial (Fin 3) F) = mlMonomial ({2} : Finset (Fin 3)) := by
        rw [mlMonomial_eq_prod, Finset.prod_singleton]
      rw [h2', multilinearReduce_mlMonomial_mul, Finset.union_idempotent]
    have h20 : multilinearReduce (X 2 * X 0 : MvPolynomial (Fin 3) F) = X 0 * X 2 := by
      rw [mul_comm]
      have hEq : (X 0 * X 2 : MvPolynomial (Fin 3) F) = mlMonomial ({0, 2} : Finset (Fin 3)) := by
        rw [mlMonomial_eq_prod, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
      rw [hEq]
      exact multilinearReduce_eq_self (mlMonomial_mem_restrictDegree _)
    rwa [h20, hsq] at h
  have hX0_sub_X2 : (X 0 - X 2 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := Submodule.sub_mem _ hX0_add_X02 hX02_add_X2
    have hEq : (X 0 + X 0 * X 2 : MvPolynomial (Fin 3) F) - (X 0 * X 2 + X 2) = X 0 - X 2 := by ring
    rwa [hEq] at h
  have hX0 : (X 0 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := Submodule.smul_mem _ (2 : F)⁻¹ (Submodule.add_mem _ hX0_add_X2 hX0_sub_X2)
    have hEq : (2 : F)⁻¹ • ((X 0 + X 2 : MvPolynomial (Fin 3) F) + (X 0 - X 2)) = X 0 := by
      have htwo : ((X 0 + X 2 : MvPolynomial (Fin 3) F) + (X 0 - X 2)) = (2 : F) • X 0 := by
        rw [two_smul]; ring
      rw [htwo, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rwa [hEq] at h
  have hX2 : (X 2 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := Submodule.sub_mem _ hX0_add_X2 hX0
    have hEq : (X 0 + X 2 : MvPolynomial (Fin 3) F) - X 0 = X 2 := by ring
    rwa [hEq] at h
  have hX02 : (X 0 * X 2 : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1 := by
    have h := Submodule.sub_mem _ hX0_add_X02 hX0
    have hEq : (X 0 + X 0 * X 2 : MvPolynomial (Fin 3) F) - X 0 = X 0 * X 2 := by ring
    rwa [hEq] at h
  have hcoeff0 : ∀ q ∈ spdpSpace (toyExamplePoly F) 1 1, q.coeff 0 = 0 := by
    intro q hq
    rw [spdpSpace_eq_span] at hq
    refine Submodule.span_induction ?_ rfl
      (fun x y _ _ hx hy ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [coeff_smul, hx, smul_zero]) hq
    rintro _ ⟨r, rfl⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 r.derivCard
    have hder0 : (setPDeriv r.derivSet (toyExamplePoly F)).coeff 0 = 0 := by
      rw [hi, setPDeriv_singleton]
      fin_cases i
      · simp [toyExamplePoly_pderiv_0, coeff_X]
      · simp [toyExamplePoly_pderiv_1, AddMonoidAlgebra.coeff_add, coeff_X]
      · simp [toyExamplePoly_pderiv_2, coeff_X]
    have hmul0 : (mlMonomial (R := F) r.shiftSet *
        setPDeriv r.derivSet (toyExamplePoly F)).coeff 0 = 0 := by
      rw [← constantCoeff_eq, map_mul, constantCoeff_eq, constantCoeff_eq, hder0, mul_zero]
    rw [spdpGen_eq]
    have hred : ∀ f : MvPolynomial (Fin 3) F, (multilinearReduce f).coeff 0 = f.coeff 0 :=
      fun f ↦ by
      have h0 : eval (Cslib.BitString.bitPoint (fun _ : Fin 3 ↦ false)) (multilinearReduce f) =
          eval (Cslib.BitString.bitPoint (fun _ : Fin 3 ↦ false)) f :=
        eval_bitPoint_multilinearReduce f _
      have hbp : Cslib.BitString.bitPoint (R := F) (fun _ : Fin 3 ↦ false) = 0 := by
        funext j; simp [Cslib.BitString.bitPoint, Cslib.BitString.bitVal]
      rw [hbp] at h0
      simpa [eval_zero, constantCoeff_eq] using h0
    rw [hred, hmul0]
  let Wsub : Submodule F (mlAmbientSpace (Fin 3) F 2) :=
    (spdpSpace (toyExamplePoly F) 1 1).comap (mlAmbientSpace (Fin 3) F 2).subtype
  have hD : ambientDeg (toyExamplePoly F) 1 1 = 2 := by
    rw [ambientDeg_eq, toyExamplePoly_totalDegree]
  have hleAmb : spdpSpace (toyExamplePoly F) 1 1 ≤ mlAmbientSpace (Fin 3) F 2 := by
    simpa [hD] using spdpSpace_le_ambient (toyExamplePoly F) 1 1
  have hmap : Wsub.map (mlAmbientSpace (Fin 3) F 2).subtype = spdpSpace (toyExamplePoly F) 1 1 :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hleAmb)
  have hdimEq : Module.finrank F (spdpSpace (toyExamplePoly F) 1 1) = Module.finrank F Wsub := by
    rw [← hmap]
    exact ((Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) Wsub).finrank_eq).symm
  rw [hdimEq]
  let B := mlAmbientBasis (Fin 3) F 2
  have hWsub : Wsub = Submodule.span F (B '' S6) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [← B.sum_repr v]
      refine Submodule.sum_mem _ fun A _ ↦ ?_
      by_cases hA : A.1 = ∅
      · have hrep0 : B.repr v A = 0 := by
          rw [mlAmbientBasis_repr_apply, hA, subsetExponents_empty]
          exact hcoeff0 v.1 hv
        rw [hrep0, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, hA, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨A, hAcard⟩, hAne, rfl⟩
      change (B ⟨A, hAcard⟩ : MvPolynomial (Fin 3) F) ∈ spdpSpace (toyExamplePoly F) 1 1
      rw [coe_mlAmbientBasis]
      have hcases : A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} := by
        revert A hAcard hAne
        decide
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [mlMonomial_eq_prod] using hX0
      · simpa [mlMonomial_eq_prod] using hX1
      · simpa [mlMonomial_eq_prod] using hX2
      · simpa [mlMonomial_eq_prod, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)] using hX01
      · simpa [mlMonomial_eq_prod, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)] using hX02
      · simpa [mlMonomial_eq_prod, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)] using hX12
  rw [hWsub]
  have hind : LinearIndependent F (fun a : S6 ↦ B a.1) :=
    B.linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span F (B '' S6) = Submodule.span F (Set.range fun a : S6 ↦ B a.1) := by
    congr 1
    ext x
    simp
  rw [hspan, finrank_span_eq_card hind]
  have hcard6 : Fintype.card S6 = 6 := by decide
  exact hcard6

/-- Exact SPDP codimension for the worked example (`char F ≠ 2`): `codim_{1,1}(p) = 1`. -/
theorem toyExamplePoly_spdpCodim {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    spdpCodim (toyExamplePoly F) 1 1 = 1 := by
  rw [spdpCodim_eq, toyExamplePoly_ambientDim, toyExamplePoly_spdpRank h2]

end Papers.arxiv_2512_20729
