
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana del Barco, Gustavo Infanti,
   Exequiel Rivas, Paul Schwahn, "Formalizing a classification theorem for low-dimensional
   solvable Lie algebras in Lean", arXiv:2505.19975, https://arxiv.org/abs/2505.19975. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19975.Instances

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of 1- and 2-Dimensional Lie Algebras (`arXiv:2505.19975v1`, Section 4.1--4.2)

This module formalizes the complete classification, isomorphism invariants, and automatic
solvability of 1-dimensional and 2-dimensional Lie algebras over an arbitrary field `K` from
Sections 4.1 and 4.2 of del Barco, Infanti, Rivas, and Schwahn (`arXiv:2505.19975v1`):

* `isLieAbelian_of_finrank_le_one`: any Lie algebra of dimension at most `1` over a field `K` is
  abelian.
* `Dim1.classification` and `Dim1.isSolvable`: every 1-dimensional Lie algebra over `K` is
  isomorphic to the abelian Lie algebra `K` and is solvable.
* `Dim2.abelian_or_basis` and `Dim2.classification`: every 2-dimensional Lie algebra over `K` is
  either abelian (hence isomorphic to `Dim2.Abelian K`) or admits a basis `B` with
  `⁅B 0, B 1⁆ = B 1` (hence isomorphic to `Dim2.Affine K`).
* `Dim2.Affine.commutator_eq_span`, `Dim2.Affine.finrank_commutator`,
  `Dim2.Affine.not_isLieAbelian`, `Dim2.Affine.isSolvable`, and `Dim2.not_iso`: structural
  invariants distinguishing `Dim2.Affine K` from `Dim2.Abelian K`.
* `Dim2.abelian_iff` and `Dim2.affine_iff`: characterizations of 2-dimensional Lie algebras up to
  isomorphism by the dimension of their commutator ideal.
* `Dim2.isSolvable` and `isSolvable_of_finrank_le_two`: every Lie algebra of dimension at most `2`
  over a field `K` is solvable.
-/

@[expose] public section

namespace Papers.arxiv_2505_19975

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Any commutative ring `K` viewed as a Lie ring over itself via the associative commutator
bracket `⁅x, y⁆ = x * y - y * x` is abelian. -/
local instance instIsLieAbelianCommRing (K : Type*) [CommRing K] : IsLieAbelian K :=
  ⟨fun x y ↦ by
    change x * y - y * x = 0
    rw [mul_comm, sub_self]⟩

/-- Any field `K` viewed as a Lie algebra over itself via the commutator bracket is abelian. -/
local instance instIsLieAbelianField (K : Type*) [Field K] : IsLieAbelian K :=
  inferInstance

/-- **Lie algebras of dimension at most 1 are abelian** (`arXiv:2505.19975v1`, Section 4.1).
If `x, y : L` had `⁅x, y⁆ ≠ 0`, then `![x, y]` would be linearly independent by
`LieAlgebra.linearIndependent_of_bracket_ne_zero`, forcing `2 ≤ Module.finrank K L`. -/
theorem isLieAbelian_of_finrank_le_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (h : Module.finrank K L ≤ 1) : IsLieAbelian L := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  have hli := LieAlgebra.linearIndependent_of_bracket_ne_zero (K := K) x y hxy
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Any 1-dimensional Lie algebra over a field `K` is abelian (`arXiv:2505.19975v1`,
Section 4.1). -/
theorem isLieAbelian_of_finrank_eq_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 1) : IsLieAbelian L := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  exact isLieAbelian_of_finrank_le_one (K := K) (by omega)

namespace LieEquiv

variable {K L L' : Type*} [CommRing K] [LieRing L] [LieRing L'] [LieAlgebra K L] [LieAlgebra K L']

/-- Solvability of Lie algebras is preserved under Lie algebra isomorphisms. -/
theorem isSolvable_iff (e : L ≃ₗ⁅K⁆ L') :
    _root_.LieAlgebra.IsSolvable L ↔ _root_.LieAlgebra.IsSolvable L' := by
  rw [_root_.LieAlgebra.isSolvable_iff K L, _root_.LieAlgebra.isSolvable_iff K L']
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← LieIdeal.derivedSeries_map_eq k e.surjective, hk, LieIdeal.map_eq_bot_iff]
    exact bot_le
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← LieIdeal.derivedSeries_map_eq k e.symm.surjective, hk, LieIdeal.map_eq_bot_iff]
    exact bot_le

end LieEquiv

/-! ### Section 4.1: Classification in Dimension 1 -/

namespace Dim1

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Alias of `instIsLieAbelianField` in the `Dim1` namespace. -/
abbrev instIsLieAbelianField (K : Type*) [Field K] : IsLieAbelian K :=
  Papers.arxiv_2505_19975.instIsLieAbelianField K

/-- Alias of `isLieAbelian_of_finrank_le_one` in the `Dim1` namespace. -/
theorem isLieAbelian_of_finrank_le_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (h : Module.finrank K L ≤ 1) : IsLieAbelian L :=
  Papers.arxiv_2505_19975.isLieAbelian_of_finrank_le_one h

/-- **Classification of 1-dimensional Lie algebras** (`arXiv:2505.19975v1`, Section 4.1,
Theorem 1.1). Every 1-dimensional Lie algebra `L` over a field `K` is isomorphic to `K` with its
abelian Lie algebra structure. -/
theorem classification {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 1) : Nonempty (L ≃ₗ⁅K⁆ K) := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have : IsLieAbelian L := isLieAbelian_of_finrank_eq_one h
  let B := Module.finBasisOfFinrankEq K L h
  let e : L ≃ₗ[K] K := B.equivFun.trans (LinearEquiv.funUnique (Fin 1) K K)
  refine ⟨{ e with
    map_lie' := fun {x y} ↦ by
      change e ⁅x, y⁆ = ⁅e x, e y⁆
      rw [trivial_lie_zero L L x y, map_zero, trivial_lie_zero K K (e x) (e y)] }⟩

/-- **Every 1-dimensional Lie algebra over a field is solvable** (`arXiv:2505.19975v1`,
Section 4.1). -/
theorem isSolvable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 1) : _root_.LieAlgebra.IsSolvable L := by
  have : IsLieAbelian L := isLieAbelian_of_finrank_eq_one h
  infer_instance

end Dim1

/-! ### Section 4.1--4.2: Classification and Invariants in Dimension 2 -/

namespace Dim2

/-- **Structural dichotomy for 2-dimensional Lie algebras** (`arXiv:2505.19975v1`, Section 4.1).
Every 2-dimensional Lie algebra `L` over a field `K` is either abelian or admits a basis
`B : Module.Basis (Fin 2) K L` satisfying `⁅B 0, B 1⁆ = B 1`. -/
lemma abelian_or_basis {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 2) :
    IsLieAbelian L ∨ ∃ B : Module.Basis (Fin 2) K L, ⁅B 0, B 1⁆ = B 1 := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  by_cases hab : ∀ x y : L, ⁅x, y⁆ = 0
  · exact Or.inl ⟨hab⟩
  · push Not at hab
    obtain ⟨x, y, hxy⟩ := hab
    right
    set z : L := ⁅x, y⁆
    have hz : z ≠ 0 := hxy
    have hli₀ : LinearIndependent K ![x, y] :=
      LieAlgebra.linearIndependent_of_bracket_ne_zero x y hxy
    have hcard : Fintype.card (Fin 2) = Module.finrank K L := by
      rw [Fintype.card_fin, h]
    let B₀ : Module.Basis (Fin 2) K L :=
      _root_.basisOfLinearIndependentOfCardEqFinrank hli₀ hcard
    have hB₀0 : B₀ 0 = x := by simp [B₀]
    have hB₀1 : B₀ 1 = y := by simp [B₀]
    set c : K := B₀.repr z 0
    set d : K := B₀.repr z 1
    have hz_eq : z = c • x + d • y := by
      have hsum := B₀.sum_repr z
      rw [Fin.sum_univ_two, hB₀0, hB₀1] at hsum
      exact hsum.symm
    have hxz : ⁅x, z⁆ = d • z := by
      conv_lhs => rw [hz_eq]
      rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, zero_add]
    have hyz : ⁅y, z⁆ = (-c) • z := by
      conv_lhs => rw [hz_eq]
      rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, ← lie_skew y x,
        smul_neg, ← neg_smul]
    by_cases hd : d = 0
    · have hc : c ≠ 0 := by
        intro hc0
        apply hz
        rw [hz_eq, hc0, hd, zero_smul, zero_smul, add_zero]
      have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
      set b₀ : L := (-c)⁻¹ • y
      set b₁ : L := z
      have hb : ⁅b₀, b₁⁆ = b₁ := by
        change ⁅(-c)⁻¹ • y, z⁆ = z
        rw [smul_lie, hyz, inv_smul_smul₀ hnc]
      have hli : LinearIndependent K ![b₀, b₁] :=
        LieAlgebra.linearIndependent_of_bracket_ne_zero b₀ b₁ (hb.symm ▸ hz)
      let B : Module.Basis (Fin 2) K L :=
        _root_.basisOfLinearIndependentOfCardEqFinrank hli hcard
      refine ⟨B, ?_⟩
      have hB0 : B 0 = b₀ := by simp [B]
      have hB1 : B 1 = b₁ := by simp [B]
      rw [hB0, hB1, hb]
    · set b₀ : L := d⁻¹ • x
      set b₁ : L := z
      have hb : ⁅b₀, b₁⁆ = b₁ := by
        change ⁅d⁻¹ • x, z⁆ = z
        rw [smul_lie, hxz, inv_smul_smul₀ hd]
      have hli : LinearIndependent K ![b₀, b₁] :=
        LieAlgebra.linearIndependent_of_bracket_ne_zero b₀ b₁ (hb.symm ▸ hz)
      let B : Module.Basis (Fin 2) K L :=
        _root_.basisOfLinearIndependentOfCardEqFinrank hli hcard
      refine ⟨B, ?_⟩
      have hB0 : B 0 = b₀ := by simp [B]
      have hB1 : B 1 = b₁ := by simp [B]
      rw [hB0, hB1, hb]

/-- **Classification of 2-dimensional Lie algebras** (`arXiv:2505.19975v1`, Section 4.1,
Theorem 1.1). Every 2-dimensional Lie algebra `L` over a field `K` is isomorphic either to the
abelian Lie algebra `Dim2.Abelian K` (`K²`) or to the affine Lie algebra `Dim2.Affine K`
(`𝔞𝔣𝔣(K)`). -/
theorem classification {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 2) :
    Nonempty (L ≃ₗ⁅K⁆ Dim2.Abelian K) ∨ Nonempty (L ≃ₗ⁅K⁆ Dim2.Affine K) := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  rcases abelian_or_basis h with hab | ⟨B, hB⟩
  · left
    let B := Module.finBasisOfFinrankEq K L h
    exact ⟨LieAlgebra.equivMkAbelianOfLinearEquiv K (Fin 2 → K) B.equivFun⟩
  · right
    exact ⟨Dim2.Affine.equivOfBasis B hB⟩

namespace Abelian

variable (K : Type*) [Field K]

theorem finrank_eq : Module.finrank K (Dim2.Abelian K) = 2 := by
  change Module.finrank K (Fin 2 → K) = 2
  simp

/-- The commutator ideal of `Dim2.Abelian K` is trivial (`⊥`). -/
theorem commutator_eq_bot : LieAlgebra.commutator K (Dim2.Abelian K) = ⊥ :=
  (LieAlgebra.abelian_iff_commutator_eq_bot (K := K) (L := Dim2.Abelian K)).mp inferInstance

/-- The commutator ideal of `Dim2.Abelian K` has dimension `0` (`arXiv:2505.19975v1`,
Section 4.2). -/
@[simp]
theorem finrank_commutator :
    Module.finrank K (LieAlgebra.commutator K (Dim2.Abelian K)) = 0 :=
  (LieAlgebra.abelian_iff_dim_comm_zero (K := K) (L := Dim2.Abelian K)).mp inferInstance

/-- `Dim2.Abelian K` is solvable. -/
theorem isSolvable : _root_.LieAlgebra.IsSolvable (Dim2.Abelian K) :=
  inferInstance

end Abelian

namespace Affine

variable (K : Type*) [Field K]

/-- Every Lie bracket in `Dim2.Affine K` is a scalar multiple of `basis K 1`. -/
theorem bracket_eq_smul_basis_one (y z : Dim2.Affine K) :
    ⁅y, z⁆ = (y 0 * z 1 - z 0 * y 1) • basis K 1 := by
  ext i
  fin_cases i <;> simp

/-- **The commutator ideal of `Dim2.Affine K` is spanned by `basis K 1`** (`arXiv:2505.19975v1`,
Section 4.2). -/
theorem commutator_eq_span :
    (LieAlgebra.commutator K (Dim2.Affine K)).toSubmodule =
      Submodule.span K {basis K 1} := by
  apply le_antisymm
  · rw [LieAlgebra.commutator_eq_span, Submodule.span_le]
    rintro x ⟨y, z, rfl⟩
    rw [bracket_eq_smul_basis_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      LieSubmodule.mem_toSubmodule, ← lie_basis_zero_one (K := K)]
    exact LieAlgebra.lie_mem_commutator (basis K 0) (basis K 1)

/-- **The commutator ideal of `Dim2.Affine K` is 1-dimensional** (`arXiv:2505.19975v1`,
Section 4.2). -/
@[simp]
theorem finrank_commutator :
    Module.finrank K (LieAlgebra.commutator K (Dim2.Affine K)) = 1 := by
  change Module.finrank K (LieAlgebra.commutator K (Dim2.Affine K)).toSubmodule = 1
  rw [commutator_eq_span, finrank_span_singleton ((basis K).ne_zero 1)]

/-- **`Dim2.Affine K` is not abelian** (`arXiv:2505.19975v1`, Section 4.2). -/
theorem not_isLieAbelian : ¬ IsLieAbelian (Dim2.Affine K) := by
  rw [LieAlgebra.abelian_iff_dim_comm_zero (K := K), finrank_commutator]
  exact one_ne_zero

/-- **`Dim2.Affine K` is solvable** (`arXiv:2505.19975v1`, Section 4.1). Its commutator ideal is
1-dimensional, hence abelian and solvable. -/
theorem isSolvable : _root_.LieAlgebra.IsSolvable (Dim2.Affine K) :=
  LieAlgebra.solvable_of_commutator_solvable (Dim1.isSolvable (finrank_commutator K))

end Affine

/-- **Non-isomorphism of the 2-dimensional model Lie algebras** (`arXiv:2505.19975v1`,
Section 4.2). `Dim2.Affine K` (`𝔞𝔣𝔣(K)`) and `Dim2.Abelian K` (`K²`) are not isomorphic because
their commutator ideals have dimensions `1` and `0` respectively. -/
theorem not_iso (K : Type*) [Field K] : IsEmpty (Dim2.Affine K ≃ₗ⁅K⁆ Dim2.Abelian K) := by
  refine ⟨fun e ↦ ?_⟩
  have hdim := LieAlgebra.dim_commutator_eq_of_lieEquiv e
  rw [Affine.finrank_commutator, Abelian.finrank_commutator] at hdim
  exact one_ne_zero hdim

/-- Symmetry of `Dim2.not_iso`: `Dim2.Abelian K` is not isomorphic to `Dim2.Affine K`. -/
theorem not_iso_symm (K : Type*) [Field K] : IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim2.Affine K) :=
  ⟨fun e ↦ (not_iso K).false e.symm⟩

/-- **Every 2-dimensional Lie algebra over a field is solvable** (`arXiv:2505.19975v1`,
Section 4.1). -/
theorem isSolvable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 2) : _root_.LieAlgebra.IsSolvable L := by
  rcases classification h with h1 | h2
  · obtain ⟨e⟩ := h1
    exact (LieEquiv.isSolvable_iff e).mpr (Abelian.isSolvable K)
  · obtain ⟨e⟩ := h2
    exact (LieEquiv.isSolvable_iff e).mpr (Affine.isSolvable K)

/-- **Characterization of the 2-dimensional abelian Lie algebra by dimension and commutator
dimension** (`arXiv:2505.19975v1`, Section 4.2). -/
theorem abelian_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    Nonempty (L ≃ₗ⁅K⁆ Dim2.Abelian K) ↔
      Module.finrank K L = 2 ∧ Module.finrank K (LieAlgebra.commutator K L) = 0 := by
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ?_⟩
    · rw [e.toLinearEquiv.finrank_eq, Abelian.finrank_eq]
    · rw [LieAlgebra.dim_commutator_eq_of_lieEquiv e, Abelian.finrank_commutator]
  · rintro ⟨hdim, hcomm⟩
    rcases classification hdim with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨e⟩ := h2
      rw [LieAlgebra.dim_commutator_eq_of_lieEquiv e, Affine.finrank_commutator] at hcomm
      exact one_ne_zero hcomm

/-- **Characterization of the 2-dimensional affine Lie algebra `𝔞𝔣𝔣(K)` by dimension and
commutator dimension** (`arXiv:2505.19975v1`, Section 4.2). -/
theorem affine_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    Nonempty (L ≃ₗ⁅K⁆ Dim2.Affine K) ↔
      Module.finrank K L = 2 ∧ Module.finrank K (LieAlgebra.commutator K L) = 1 := by
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ?_⟩
    · rw [e.toLinearEquiv.finrank_eq, Affine.finrank_eq]
    · rw [LieAlgebra.dim_commutator_eq_of_lieEquiv e, Affine.finrank_commutator]
  · rintro ⟨hdim, hcomm⟩
    rcases classification hdim with h1 | h2
    · exfalso
      obtain ⟨e⟩ := h1
      rw [LieAlgebra.dim_commutator_eq_of_lieEquiv e, Abelian.finrank_commutator] at hcomm
      exact zero_ne_one hcomm
    · exact h2

end Dim2

/-- **Every Lie algebra of dimension at most 2 over a field is solvable** (`arXiv:2505.19975v1`,
Section 4.1). -/
theorem isSolvable_of_finrank_le_two {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (h : Module.finrank K L ≤ 2) :
    _root_.LieAlgebra.IsSolvable L := by
  by_cases h1 : Module.finrank K L ≤ 1
  · have : IsLieAbelian L := isLieAbelian_of_finrank_le_one h1
    infer_instance
  · exact Dim2.isSolvable (K := K) (by omega)

end Papers.arxiv_2505_19975
