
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Invariants of 3-Dimensional Model Lie Algebras (`arXiv:2505.19975v1`, Section 4.2)

This module computes the commutator ideals, centers, dimensions, and solvability of all
3-dimensional model Lie algebras from Table 1 of del Barco, Infanti, Rivas, and Schwahn
(`arXiv:2505.19975v1`, Sections 3 and 4.2), and establishes the non-redundancy theorems
distinguishing the representatives in Theorem 1.1(c):

* `Dim3.Abelian K`: 0-dimensional commutator ideal (`Abelian.commutator_eq_bot`,
  `Abelian.finrank_commutator`).
* `Dim3.Heisenberg K`: 1-dimensional commutator ideal and center both spanned by `b₀`, satisfying
  the 2-step nilpotency condition `center ≤ commutator` (`Heisenberg.commutator_toSubmodule`,
  `Heisenberg.center_toSubmodule`, `Heisenberg.center_eq_commutator`,
  `Heisenberg.center_le_commutator`, `Heisenberg.finrank_commutator`,
  `Heisenberg.finrank_center`, `Heisenberg.isSolvable`).
* `Dim3.AffinePlusAbelian K`: 1-dimensional commutator ideal spanned by `b₁` and 1-dimensional
  center spanned by `b₀`, with `¬ (center ≤ commutator)`
  (`AffinePlusAbelian.commutator_toSubmodule`, `AffinePlusAbelian.center_toSubmodule`,
  `AffinePlusAbelian.not_center_le_commutator`, `AffinePlusAbelian.finrank_commutator`,
  `AffinePlusAbelian.finrank_center`, `AffinePlusAbelian.isSolvable`,
  `Dim3.heisenberg_not_iso_affinePlusAbelian`).
* `Dim3.Hyperbolic K`: 2-dimensional abelian commutator ideal spanned by `{b₁, b₂}`, on which
  `ad(b₀)` acts as the identity (`Hyperbolic.commutator_toSubmodule`,
  `Hyperbolic.finrank_commutator`, `Hyperbolic.ad_basis_zero_eq_self`,
  `Hyperbolic.adCommutator_basis_zero`, `Hyperbolic.isSolvable`).
* `Dim3.Family K α β`: 2-dimensional abelian commutator ideal spanned by `{b₁, b₂}` when `α ≠ 0`,
  solvability, non-isomorphism with `Hyperbolic K` (`Family.not_iso_hyperbolic`), and the exact
  isomorphism criterion between members of the two-parameter family (`Family.iso_iff`, together
  with the corollaries `Family.L_iso_iff`, `Family.M_iso_iff`, and `Family.L_not_iso_M`).
-/

@[expose] public section

namespace Papers.arxiv_2505_19975

namespace Dim3

variable {K : Type*} [Field K]

/-! ### 1. The 3-Dimensional Abelian Lie Algebra `Dim3.Abelian K` -/

namespace Abelian

/-- The commutator ideal of `Dim3.Abelian K` is trivial (`⊥`). -/
theorem commutator_eq_bot : LieAlgebra.commutator K (Dim3.Abelian K) = ⊥ :=
  (LieAlgebra.abelian_iff_commutator_eq_bot (K := K) (L := Dim3.Abelian K)).mp inferInstance

/-- The commutator ideal of `Dim3.Abelian K` has dimension `0`
(`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem finrank_commutator :
    Module.finrank K (LieAlgebra.commutator K (Dim3.Abelian K)) = 0 :=
  (LieAlgebra.abelian_iff_dim_comm_zero (K := K) (L := Dim3.Abelian K)).mp inferInstance

/-- The dimension of `Dim3.Abelian K` is `3`. -/
theorem finrank_eq : Module.finrank K (Dim3.Abelian K) = 3 := by
  change Module.finrank K (Fin 3 → K) = 3
  simp

/-- `Dim3.Abelian K` is solvable. -/
theorem isSolvable : _root_.LieAlgebra.IsSolvable (Dim3.Abelian K) := inferInstance

end Abelian

/-! ### 2. The 3-Dimensional Heisenberg Lie Algebra `Dim3.Heisenberg K` -/

namespace Heisenberg

/-- Every Lie bracket in `Heisenberg K` is a scalar multiple of `basis K 0`. -/
theorem bracket_eq_smul_basis_zero (y z : Heisenberg K) :
    ⁅y, z⁆ = (y 1 * z 2 - y 2 * z 1) • basis K 0 := by
  ext i; fin_cases i <;> simp

/-- The basis vector `b₀` belongs to the commutator ideal of `Heisenberg K`. -/
theorem basis_zero_mem_commutator :
    basis K 0 ∈ LieAlgebra.commutator K (Heisenberg K) := by
  rw [← lie_basis_one_two]
  exact LieAlgebra.lie_mem_commutator (basis K 1) (basis K 2)

/-- The commutator ideal of `Heisenberg K` is spanned by `b₀`
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem commutator_toSubmodule :
    (LieAlgebra.commutator K (Heisenberg K)).toSubmodule = Submodule.span K {basis K 0} := by
  apply le_antisymm
  · rw [LieAlgebra.commutator_eq_span, Submodule.span_le]
    rintro x ⟨y, z, rfl⟩
    rw [SetLike.mem_coe, bracket_eq_smul_basis_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact basis_zero_mem_commutator

/-- Every element of `commutator K (Heisenberg K)` has coordinate `1` equal to `0`. -/
theorem mem_commutator_one_eq_zero {w : Heisenberg K}
    (hw : w ∈ LieAlgebra.commutator K (Heisenberg K)) : w 1 = 0 := by
  have hw' : w ∈ Submodule.span K {basis K 0} := by
    rwa [← commutator_toSubmodule]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
  simp

/-- Every element of `commutator K (Heisenberg K)` has coordinate `2` equal to `0`. -/
theorem mem_commutator_two_eq_zero {w : Heisenberg K}
    (hw : w ∈ LieAlgebra.commutator K (Heisenberg K)) : w 2 = 0 := by
  have hw' : w ∈ Submodule.span K {basis K 0} := by
    rwa [← commutator_toSubmodule]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
  simp

/-- The commutator ideal of `Heisenberg K` is 1-dimensional (`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem finrank_commutator :
    Module.finrank K (LieAlgebra.commutator K (Heisenberg K)) = 1 := by
  change Module.finrank K (LieAlgebra.commutator K (Heisenberg K)).toSubmodule = 1
  rw [commutator_toSubmodule, finrank_span_singleton ((basis K).ne_zero 0)]

/-- The basis vector `b₀` belongs to the center of `Heisenberg K`. -/
theorem basis_zero_mem_center :
    basis K 0 ∈ _root_.LieAlgebra.center K (Heisenberg K) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  ext i; fin_cases i <;> simp

/-- The center of `Heisenberg K` is spanned by `b₀` (`arXiv:2505.19975v1`, Section 4.2). -/
theorem center_toSubmodule :
    (_root_.LieAlgebra.center K (Heisenberg K)).toSubmodule = Submodule.span K {basis K 0} := by
  apply le_antisymm
  · intro x hx
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hx
    have hx1 : x 1 = 0 := by
      have h := congr_fun (hx (basis K 2)) 0
      simpa using h
    have hx2 : x 2 = 0 := by
      have h := congr_fun (hx (basis K 1)) 0
      simpa using h
    have hx_eq : x = x 0 • basis K 0 := by
      ext i; fin_cases i <;> simp [hx1, hx2]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact basis_zero_mem_center

/-- In `Heisenberg K`, the center coincides with the commutator ideal
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem center_eq_commutator :
    _root_.LieAlgebra.center K (Heisenberg K) = LieAlgebra.commutator K (Heisenberg K) := by
  rw [← LieSubmodule.toSubmodule_inj, center_toSubmodule, commutator_toSubmodule]

/-- `Heisenberg K` is 2-step nilpotent: its center is contained in its commutator ideal
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem center_le_commutator :
    _root_.LieAlgebra.center K (Heisenberg K) ≤ LieAlgebra.commutator K (Heisenberg K) :=
  center_eq_commutator.le

/-- The center of `Heisenberg K` is 1-dimensional (`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem finrank_center :
    Module.finrank K (_root_.LieAlgebra.center K (Heisenberg K)) = 1 := by
  rw [center_eq_commutator, finrank_commutator]

instance instIsLieAbelianCommutator :
    IsLieAbelian (LieAlgebra.commutator K (Heisenberg K)) where
  trivial u v := by
    apply Subtype.ext
    change ⁅u.1, v.1⁆ = 0
    have hu1 : u.1 1 = 0 := mem_commutator_one_eq_zero u.2
    have hu2 : u.1 2 = 0 := mem_commutator_two_eq_zero u.2
    ext i; fin_cases i <;> simp [hu1, hu2]

/-- `Heisenberg K` is a solvable Lie algebra (`arXiv:2505.19975v1`, Section 3). -/
theorem isSolvable : _root_.LieAlgebra.IsSolvable (Heisenberg K) :=
  LieAlgebra.solvable_of_commutator_solvable (R := K) inferInstance

instance instIsSolvable : _root_.LieAlgebra.IsSolvable (Heisenberg K) := isSolvable

end Heisenberg

/-! ### 3. The 3-Dimensional Lie Algebra `Dim3.AffinePlusAbelian K` (`𝔞𝔣𝔣(K) ⊕ K`) -/

namespace AffinePlusAbelian

/-- Every Lie bracket in `AffinePlusAbelian K` is a scalar multiple of `basis K 1`. -/
theorem bracket_eq_smul_basis_one (y z : AffinePlusAbelian K) :
    ⁅y, z⁆ = (y 1 * z 2 - y 2 * z 1) • basis K 1 := by
  ext i; fin_cases i <;> simp

/-- The basis vector `b₁` belongs to the commutator ideal of `AffinePlusAbelian K`. -/
theorem basis_one_mem_commutator :
    basis K 1 ∈ LieAlgebra.commutator K (AffinePlusAbelian K) := by
  rw [← lie_basis_one_two]
  exact LieAlgebra.lie_mem_commutator (basis K 1) (basis K 2)

/-- The commutator ideal of `AffinePlusAbelian K` is spanned by `b₁`
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem commutator_toSubmodule :
    (LieAlgebra.commutator K (AffinePlusAbelian K)).toSubmodule =
      Submodule.span K {basis K 1} := by
  apply le_antisymm
  · rw [LieAlgebra.commutator_eq_span, Submodule.span_le]
    rintro x ⟨y, z, rfl⟩
    rw [SetLike.mem_coe, bracket_eq_smul_basis_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact basis_one_mem_commutator

/-- Every element of `commutator K (AffinePlusAbelian K)` has coordinate `0` equal to `0`. -/
theorem mem_commutator_zero_eq_zero {w : AffinePlusAbelian K}
    (hw : w ∈ LieAlgebra.commutator K (AffinePlusAbelian K)) : w 0 = 0 := by
  have hw' : w ∈ Submodule.span K {basis K 1} := by
    rwa [← commutator_toSubmodule]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
  simp

/-- Every element of `commutator K (AffinePlusAbelian K)` has coordinate `2` equal to `0`. -/
theorem mem_commutator_two_eq_zero {w : AffinePlusAbelian K}
    (hw : w ∈ LieAlgebra.commutator K (AffinePlusAbelian K)) : w 2 = 0 := by
  have hw' : w ∈ Submodule.span K {basis K 1} := by
    rwa [← commutator_toSubmodule]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw'
  simp

/-- The commutator ideal of `AffinePlusAbelian K` is 1-dimensional
(`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem finrank_commutator :
    Module.finrank K (LieAlgebra.commutator K (AffinePlusAbelian K)) = 1 := by
  change Module.finrank K (LieAlgebra.commutator K (AffinePlusAbelian K)).toSubmodule = 1
  rw [commutator_toSubmodule, finrank_span_singleton ((basis K).ne_zero 1)]

/-- The basis vector `b₀` belongs to the center of `AffinePlusAbelian K`. -/
theorem basis_zero_mem_center :
    basis K 0 ∈ _root_.LieAlgebra.center K (AffinePlusAbelian K) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  ext i; fin_cases i <;> simp

/-- The center of `AffinePlusAbelian K` is spanned by `b₀`
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem center_toSubmodule :
    (_root_.LieAlgebra.center K (AffinePlusAbelian K)).toSubmodule =
      Submodule.span K {basis K 0} := by
  apply le_antisymm
  · intro x hx
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hx
    have hx1 : x 1 = 0 := by
      have h := congr_fun (hx (basis K 2)) 1
      simpa using h
    have hx2 : x 2 = 0 := by
      have h := congr_fun (hx (basis K 1)) 1
      simpa using h
    have hx_eq : x = x 0 • basis K 0 := by
      ext i; fin_cases i <;> simp [hx1, hx2]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact basis_zero_mem_center

/-- The center of `AffinePlusAbelian K` is 1-dimensional
(`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem finrank_center :
    Module.finrank K (_root_.LieAlgebra.center K (AffinePlusAbelian K)) = 1 := by
  change Module.finrank K (_root_.LieAlgebra.center K (AffinePlusAbelian K)).toSubmodule = 1
  rw [center_toSubmodule, finrank_span_singleton ((basis K).ne_zero 0)]

/-- In `AffinePlusAbelian K`, the center is not contained in the commutator ideal
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem not_center_le_commutator :
    ¬ (_root_.LieAlgebra.center K (AffinePlusAbelian K) ≤
      LieAlgebra.commutator K (AffinePlusAbelian K)) := by
  intro hle
  have hmem : basis K 0 ∈ LieAlgebra.commutator K (AffinePlusAbelian K) :=
    hle basis_zero_mem_center
  have h0 : (basis K 0 : AffinePlusAbelian K) 0 = 0 := mem_commutator_zero_eq_zero hmem
  simp at h0

instance instIsLieAbelianCommutator :
    IsLieAbelian (LieAlgebra.commutator K (AffinePlusAbelian K)) where
  trivial u v := by
    apply Subtype.ext
    change ⁅u.1, v.1⁆ = 0
    have hu2 : u.1 2 = 0 := mem_commutator_two_eq_zero u.2
    have hv2 : v.1 2 = 0 := mem_commutator_two_eq_zero v.2
    ext i; fin_cases i <;> simp [hu2, hv2]

/-- `AffinePlusAbelian K` is a solvable Lie algebra (`arXiv:2505.19975v1`, Section 3). -/
theorem isSolvable : _root_.LieAlgebra.IsSolvable (AffinePlusAbelian K) :=
  LieAlgebra.solvable_of_commutator_solvable (R := K) inferInstance

instance instIsSolvable : _root_.LieAlgebra.IsSolvable (AffinePlusAbelian K) := isSolvable

end AffinePlusAbelian

/-- **`Heisenberg K` and `AffinePlusAbelian K` are not isomorphic**
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem heisenberg_not_iso_affinePlusAbelian :
    IsEmpty (Heisenberg K ≃ₗ⁅K⁆ AffinePlusAbelian K) :=
  ⟨fun e ↦
    AffinePlusAbelian.not_center_le_commutator
      ((LieEquiv.center_le_commutator_iff e).mp Heisenberg.center_le_commutator)⟩

/-! ### 4. The 3-Dimensional Hyperbolic Lie Algebra `Dim3.Hyperbolic K` -/

namespace Hyperbolic

/-- Every Lie bracket in `Hyperbolic K` is a linear combination of `basis K 1` and `basis K 2`. -/
theorem bracket_eq_comb (y z : Hyperbolic K) :
    ⁅y, z⁆ = (y 0 * z 1 - y 1 * z 0) • basis K 1 + (y 0 * z 2 - y 2 * z 0) • basis K 2 := by
  ext i; fin_cases i <;> simp

/-- The basis vector `b₁` belongs to the commutator ideal of `Hyperbolic K`. -/
theorem basis_one_mem_commutator :
    basis K 1 ∈ LieAlgebra.commutator K (Hyperbolic K) := by
  rw [← lie_basis_zero_one]
  exact LieAlgebra.lie_mem_commutator (basis K 0) (basis K 1)

/-- The basis vector `b₂` belongs to the commutator ideal of `Hyperbolic K`. -/
theorem basis_two_mem_commutator :
    basis K 2 ∈ LieAlgebra.commutator K (Hyperbolic K) := by
  rw [← lie_basis_zero_two]
  exact LieAlgebra.lie_mem_commutator (basis K 0) (basis K 2)

/-- The commutator ideal of `Hyperbolic K` is spanned by `{b₁, b₂}`
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem commutator_toSubmodule :
    (LieAlgebra.commutator K (Hyperbolic K)).toSubmodule =
      Submodule.span K {basis K 1, basis K 2} := by
  apply le_antisymm
  · rw [LieAlgebra.commutator_eq_span, Submodule.span_le]
    rintro x ⟨y, z, rfl⟩
    rw [SetLike.mem_coe, bracket_eq_comb]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨basis_one_mem_commutator, basis_two_mem_commutator⟩

/-- Every element of `commutator K (Hyperbolic K)` has coordinate `0` equal to `0`. -/
theorem mem_commutator_zero_eq_zero {w : Hyperbolic K}
    (hw : w ∈ LieAlgebra.commutator K (Hyperbolic K)) : w 0 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.commutator_eq_span] at hw
  refine Submodule.span_induction (p := fun x _ ↦ x 0 = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨y, z, rfl⟩; rfl
  · rfl
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro c x _ hx; simp [hx]

/-- An element of `Hyperbolic K` lies in the commutator ideal if and only if its `0`-th coordinate
vanishes. -/
theorem mem_commutator_iff_zero_eq_zero {w : Hyperbolic K} :
    w ∈ LieAlgebra.commutator K (Hyperbolic K) ↔ w 0 = 0 := by
  constructor
  · exact mem_commutator_zero_eq_zero
  · intro hw0
    have hw_eq : w = w 1 • basis K 1 + w 2 • basis K 2 := by
      ext i; fin_cases i <;> simp [hw0]
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ basis_one_mem_commutator)
      (Submodule.smul_mem _ _ basis_two_mem_commutator)

/-- The pair `![b₁, b₂]` in `Hyperbolic K` is linearly independent. -/
theorem linearIndependent_basis_one_two :
    LinearIndependent K ![basis K 1, basis K 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : g 0 • basis K 1 + g 1 • basis K 2 = 0 := by
    simpa [Fin.sum_univ_two] using hg
  fin_cases i
  · simpa using congr_fun hg' 1
  · simpa using congr_fun hg' 2

/-- The commutator ideal of `Hyperbolic K` is 2-dimensional
(`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem finrank_commutator :
    Module.finrank K (LieAlgebra.commutator K (Hyperbolic K)) = 2 := by
  change Module.finrank K (LieAlgebra.commutator K (Hyperbolic K)).toSubmodule = 2
  have hrange : Set.range ![basis K 1, basis K 2] = {basis K 1, basis K 2} := by
    ext x
    simp [or_comm]
  rw [commutator_toSubmodule, ← hrange, finrank_span_eq_card linearIndependent_basis_one_two,
    Fintype.card_fin]

instance instIsLieAbelianCommutator :
    IsLieAbelian (LieAlgebra.commutator K (Hyperbolic K)) where
  trivial u v := by
    apply Subtype.ext
    change ⁅u.1, v.1⁆ = 0
    have hu0 : u.1 0 = 0 := mem_commutator_zero_eq_zero u.2
    have hv0 : v.1 0 = 0 := mem_commutator_zero_eq_zero v.2
    ext i; fin_cases i <;> simp [hu0, hv0]

/-- `Hyperbolic K` is a solvable Lie algebra (`arXiv:2505.19975v1`, Section 3). -/
theorem isSolvable : _root_.LieAlgebra.IsSolvable (Hyperbolic K) :=
  LieAlgebra.solvable_of_commutator_solvable (R := K) inferInstance

instance instIsSolvable : _root_.LieAlgebra.IsSolvable (Hyperbolic K) := isSolvable

/-- In `Hyperbolic K`, bracketing with `b₀` acts as the identity on the commutator ideal
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem ad_basis_zero_eq_self (y : Hyperbolic K)
    (hy : y ∈ LieAlgebra.commutator K (Hyperbolic K)) :
    ⁅basis K 0, y⁆ = y := by
  have hy0 : y 0 = 0 := mem_commutator_zero_eq_zero hy
  ext i; fin_cases i <;> simp [hy0]

/-- The restriction `adCommutator (basis K 0)` on `commutator K (Hyperbolic K)` is the identity
endomorphism (`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem adCommutator_basis_zero :
    LieAlgebra.adCommutator (K := K) (basis K 0) = LinearMap.id := by
  ext y i
  exact congr_fun (ad_basis_zero_eq_self y.1 y.2) i

end Hyperbolic

/-! ### 5. The Two-Parameter Family `Dim3.Family K α β` (`F_{α,β}`) -/

namespace Family

variable {α β : K}

/-- Every Lie bracket in `Family K α β` is a linear combination of `basis K α β 1` and
`basis K α β 2`. -/
theorem bracket_eq_comb (y z : Family K α β) :
    ⁅y, z⁆ =
      ((y 0 * z 2 - y 2 * z 0) * α) • basis K α β 1 +
        ((y 0 * z 2 - y 2 * z 0) * β + y 0 * z 1 - y 1 * z 0) • basis K α β 2 := by
  ext i; fin_cases i <;> simp

/-- The basis vector `b₂` belongs to the commutator ideal of `Family K α β`. -/
theorem basis_two_mem_commutator :
    basis K α β 2 ∈ LieAlgebra.commutator K (Family K α β) := by
  rw [← lie_basis_zero_one]
  exact LieAlgebra.lie_mem_commutator (basis K α β 0) (basis K α β 1)

/-- When `α ≠ 0`, the basis vector `b₁` belongs to the commutator ideal of `Family K α β`. -/
theorem basis_one_mem_commutator (hα : α ≠ 0) :
    basis K α β 1 ∈ LieAlgebra.commutator K (Family K α β) := by
  have hbr :
      ⁅basis K α β 0, α⁻¹ • basis K α β 2 - (α⁻¹ * β) • basis K α β 1⁆ = basis K α β 1 := by
    ext i; fin_cases i
    · simp
    · simp [inv_mul_cancel₀ hα]
    · simp
  rw [← hbr]
  exact LieAlgebra.lie_mem_commutator _ _

/-- When `α ≠ 0`, the commutator ideal of `Family K α β` is spanned by `{b₁, b₂}`
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem commutator_toSubmodule (hα : α ≠ 0) :
    (LieAlgebra.commutator K (Family K α β)).toSubmodule =
      Submodule.span K {basis K α β 1, basis K α β 2} := by
  apply le_antisymm
  · rw [LieAlgebra.commutator_eq_span, Submodule.span_le]
    rintro x ⟨y, z, rfl⟩
    rw [SetLike.mem_coe, bracket_eq_comb]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨basis_one_mem_commutator hα, basis_two_mem_commutator⟩

/-- Every element of `commutator K (Family K α β)` has coordinate `0` equal to `0`. -/
theorem mem_commutator_zero_eq_zero {w : Family K α β}
    (hw : w ∈ LieAlgebra.commutator K (Family K α β)) : w 0 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.commutator_eq_span] at hw
  refine Submodule.span_induction (p := fun x _ ↦ x 0 = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨y, z, rfl⟩; rfl
  · rfl
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro c x _ hx; simp [hx]

/-- When `α ≠ 0`, an element of `Family K α β` lies in the commutator ideal if and only if its
`0`-th coordinate vanishes. -/
theorem mem_commutator_iff_zero_eq_zero (hα : α ≠ 0) {w : Family K α β} :
    w ∈ LieAlgebra.commutator K (Family K α β) ↔ w 0 = 0 := by
  constructor
  · exact mem_commutator_zero_eq_zero
  · intro hw0
    have hw_eq : w = w 1 • basis K α β 1 + w 2 • basis K α β 2 := by
      ext i; fin_cases i <;> simp [hw0]
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (basis_one_mem_commutator hα))
      (Submodule.smul_mem _ _ basis_two_mem_commutator)

/-- The pair `![b₁, b₂]` in `Family K α β` is linearly independent. -/
theorem linearIndependent_basis_one_two :
    LinearIndependent K ![basis K α β 1, basis K α β 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : g 0 • basis K α β 1 + g 1 • basis K α β 2 = 0 := by
    simpa [Fin.sum_univ_two] using hg
  fin_cases i
  · simpa using congr_fun hg' 1
  · simpa using congr_fun hg' 2

/-- When `α ≠ 0`, the commutator ideal of `Family K α β` is 2-dimensional
(`arXiv:2505.19975v1`, Section 4.2). -/
@[simp]
theorem finrank_commutator (hα : α ≠ 0) :
    Module.finrank K (LieAlgebra.commutator K (Family K α β)) = 2 := by
  change Module.finrank K (LieAlgebra.commutator K (Family K α β)).toSubmodule = 2
  have hrange : Set.range ![basis K α β 1, basis K α β 2] = {basis K α β 1, basis K α β 2} := by
    ext x
    simp [or_comm]
  rw [commutator_toSubmodule hα, ← hrange, finrank_span_eq_card linearIndependent_basis_one_two,
    Fintype.card_fin]

instance instIsLieAbelianCommutator :
    IsLieAbelian (LieAlgebra.commutator K (Family K α β)) where
  trivial u v := by
    apply Subtype.ext
    change ⁅u.1, v.1⁆ = 0
    have hu0 : u.1 0 = 0 := mem_commutator_zero_eq_zero u.2
    have hv0 : v.1 0 = 0 := mem_commutator_zero_eq_zero v.2
    ext i; fin_cases i <;> simp [hu0, hv0]

/-- `Family K α β` is a solvable Lie algebra (`arXiv:2505.19975v1`, Section 3). -/
theorem isSolvable : _root_.LieAlgebra.IsSolvable (Family K α β) :=
  LieAlgebra.solvable_of_commutator_solvable (R := K) inferInstance

instance instIsSolvable : _root_.LieAlgebra.IsSolvable (Family K α β) := isSolvable

/-- **No member of `Family K α β` (with `α ≠ 0`) is isomorphic to `Hyperbolic K`**
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem not_iso_hyperbolic {α β : K} (hα : α ≠ 0) :
    IsEmpty (Family K α β ≃ₗ⁅K⁆ Hyperbolic K) := by
  refine ⟨fun e ↦ ?_⟩
  let z : Family K α β := e.symm (Hyperbolic.basis K 0)
  let b₁ : Family K α β := basis K α β 1
  have hb₁ : b₁ ∈ LieAlgebra.commutator K (Family K α β) := basis_one_mem_commutator hα
  have heb₁ : e b₁ ∈ LieAlgebra.commutator K (Hyperbolic K) := by
    rw [← LieEquiv.commutator_map e]
    exact LieIdeal.mem_map hb₁
  have hlie : e ⁅z, b₁⁆ = e b₁ := by
    rw [e.map_lie, e.apply_symm_apply, Hyperbolic.ad_basis_zero_eq_self (e b₁) heb₁]
  have hzb₁ : ⁅z, b₁⁆ = b₁ := e.injective hlie
  have h1 : (⁅z, b₁⁆ : Family K α β) 1 = b₁ 1 := congr_fun hzb₁ 1
  simp [b₁] at h1

/-- **Isomorphism criterion for the two-parameter family `Family K α β`**
(`arXiv:2505.19975v1`, Section 4.2): for `α ≠ 0` and `α' ≠ 0`, `Family K α β` and
`Family K α' β'` are isomorphic as Lie algebras if and only if there exists `γ ∈ Kˣ` such that
`α = γ ^ 2 * α'` and `β = γ * β'`. -/
theorem iso_iff {α α' β β' : K} (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Nonempty (Family K α β ≃ₗ⁅K⁆ Family K α' β') ↔
      ∃ γ : Kˣ, α = (γ : K) ^ 2 * α' ∧ β = (γ : K) * β' := by
  constructor
  · rintro ⟨e⟩
    let b := basis K α β
    let x : Family K α' β' := e (b 0)
    let u : Family K α' β' := e (b 1)
    let v : Family K α' β' := e (b 2)
    let c : K := x 0
    have hu_mem : u ∈ LieAlgebra.commutator K (Family K α' β') := by
      rw [← LieEquiv.commutator_map e]
      exact LieIdeal.mem_map (basis_one_mem_commutator hα)
    have hv_mem : v ∈ LieAlgebra.commutator K (Family K α' β') := by
      rw [← LieEquiv.commutator_map e]
      exact LieIdeal.mem_map basis_two_mem_commutator
    have hu0 : u 0 = 0 := (mem_commutator_iff_zero_eq_zero hα').mp hu_mem
    have hv0 : v 0 = 0 := (mem_commutator_iff_zero_eq_zero hα').mp hv_mem
    have hxu : ⁅x, u⁆ = v := by
      change ⁅e (b 0), e (b 1)⁆ = e (b 2)
      rw [← e.map_lie, lie_basis_zero_one]
    have hxv : ⁅x, v⁆ = α • u + β • v := by
      change ⁅e (b 0), e (b 2)⁆ = α • e (b 1) + β • e (b 2)
      rw [← e.map_lie, lie_basis_zero_two, map_add, map_smul, map_smul]
    have hv1 : v 1 = c * u 2 * α' := by
      have h := congr_fun hxu.symm 1
      simpa [c, hu0] using h
    have hv2 : v 2 = c * u 2 * β' + c * u 1 := by
      have h := congr_fun hxu.symm 2
      simpa [c, hu0] using h
    have h1 : α * u 1 + β * v 1 = c * v 2 * α' := by
      have h := congr_fun hxv.symm 1
      simpa [c, hv0] using h
    have h2 : α * u 2 + β * v 2 = c * v 2 * β' + c * v 1 := by
      have h := congr_fun hxv.symm 2
      simpa [c, hv0] using h
    have hα_det : (α - c ^ 2 * α') * (u 1 * v 2 - u 2 * v 1) = 0 := by
      linear_combination
        v 2 * h1 - v 1 * h2 - (c * β' * v 2 + c * v 1) * hv1 + c * α' * v 2 * hv2
    have hβ_det : (β - c * β') * (u 1 * v 2 - u 2 * v 1) = 0 := by
      linear_combination -u 2 * h1 + u 1 * h2 + v 2 * hv1 - v 1 * hv2
    have hdet : u 1 * v 2 - u 2 * v 1 ≠ 0 := by
      intro hdet0
      have hrel2 : v 2 • u - u 2 • v = 0 := by
        ext i; fin_cases i
        · simp [hu0, hv0]
        · simp; linear_combination hdet0
        · simp; ring
      have hrel1 : v 1 • u - u 1 • v = 0 := by
        ext i; fin_cases i
        · simp [hu0, hv0]
        · simp; ring
        · simp; linear_combination -hdet0
      have hb_rel2 : v 2 • b 1 - u 2 • b 2 = 0 := by
        apply e.injective
        rw [map_sub, map_smul, map_smul, map_zero]
        exact hrel2
      have hb_rel1 : v 1 • b 1 - u 1 • b 2 = 0 := by
        apply e.injective
        rw [map_sub, map_smul, map_smul, map_zero]
        exact hrel1
      have hv2_zero : v 2 = 0 := by
        have h := congr_fun hb_rel2 1
        simpa [b] using h
      have hv1_zero : v 1 = 0 := by
        have h := congr_fun hb_rel1 1
        simpa [b] using h
      have hv_zero : v = 0 := by
        ext i; fin_cases i <;> simp [hv0, hv1_zero, hv2_zero]
      have hb2_zero : b 2 = 0 := e.injective (hv_zero.trans (map_zero e).symm)
      have h_contra := congr_fun hb2_zero 2
      simp [b] at h_contra
    have hαc : α = c ^ 2 * α' :=
      sub_eq_zero.mp ((mul_eq_zero.mp hα_det).resolve_right hdet)
    have hβc : β = c * β' :=
      sub_eq_zero.mp ((mul_eq_zero.mp hβ_det).resolve_right hdet)
    have hc : c ≠ 0 := by
      intro hc0
      apply hα
      rw [hαc, hc0, sq, zero_mul, zero_mul]
    exact ⟨Units.mk0 c hc, hαc, hβc⟩
  · rintro ⟨γ, hαγ, hβγ⟩
    let b' := basis K α' β'
    let v : Fin 3 → Family K α' β' := ![(γ : K) • b' 0, b' 1, (γ : K) • b' 2]
    have hlin : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg' : g 0 • v 0 + g 1 • v 1 + g 2 • v 2 = 0 := by
        simpa [Fin.sum_univ_three] using hg
      fin_cases i
      · have h0 : g 0 * (γ : K) = 0 := by
          simpa [v, b'] using congr_fun hg' 0
        exact (mul_eq_zero.mp h0).resolve_right γ.ne_zero
      · simpa [v, b'] using congr_fun hg' 1
      · have h2 : g 2 * (γ : K) = 0 := by
          simpa [v, b'] using congr_fun hg' 2
        exact (mul_eq_zero.mp h2).resolve_right γ.ne_zero
    let B : Module.Basis (Fin 3) K (Family K α' β') :=
      _root_.basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
    have hB0 : B 0 = (γ : K) • b' 0 := by
      simp [B, v]
    have hB1 : B 1 = b' 1 := by
      simp [B, v]
    have hB2 : B 2 = (γ : K) • b' 2 := by
      simp [B, v]
    have h01 : ⁅B 0, B 1⁆ = B 2 := by
      rw [hB0, hB1, hB2, smul_lie, lie_basis_zero_one]
    have h12 : ⁅B 1, B 2⁆ = 0 := by
      rw [hB1, hB2, lie_smul, lie_basis_one_two, smul_zero]
    have h02 : ⁅B 0, B 2⁆ = α • B 1 + β • B 2 := by
      rw [hB0, hB1, hB2, smul_lie, lie_smul, lie_basis_zero_two]
      ext i; fin_cases i <;> simp [b', hαγ, hβγ] <;> ring
    exact ⟨(equivOfBasis α β B h01 h12 h02).symm⟩

/-- **Isomorphism criterion for the one-parameter subfamily `L_α = Family K α 0`**
(`arXiv:2505.19975v1`, Theorem 1.1(c) & Section 4.2). -/
theorem L_iso_iff {α α' : K} (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Nonempty (L K α ≃ₗ⁅K⁆ L K α') ↔ ∃ γ : Kˣ, α = (γ : K) ^ 2 * α' := by
  rw [iso_iff hα hα']
  simp

/-- **Isomorphism criterion for the one-parameter subfamily `M_α = Family K α 1`**
(`arXiv:2505.19975v1`, Theorem 1.1(c) & Section 4.2). -/
theorem M_iso_iff {α α' : K} (hα : α ≠ 0) (hα' : α' ≠ 0) :
    Nonempty (M K α ≃ₗ⁅K⁆ M K α') ↔ α = α' := by
  rw [iso_iff hα hα']
  constructor
  · rintro ⟨γ, hαγ, hγ1⟩
    have hγ : (γ : K) = 1 := by simpa using hγ1.symm
    simpa [hγ] using hαγ
  · rintro rfl
    exact ⟨1, by simp, by simp⟩

/-- **No member of `L_α = Family K α 0` is isomorphic to any member of `M_{α'} = Family K α' 1`**
(`arXiv:2505.19975v1`, Theorem 1.1(c) & Section 4.2). -/
theorem L_not_iso_M {α α' : K} (hα : α ≠ 0) (hα' : α' ≠ 0) :
    IsEmpty (L K α ≃ₗ⁅K⁆ M K α') := by
  rw [← not_nonempty_iff, iso_iff hα hα']
  rintro ⟨γ, _, h0⟩
  exact γ.ne_zero (by simpa using h0.symm)

end Family

/-! ### 6. Pairwise Non-Isomorphisms Across Commutator-Dimension Classes -/

/-- `Dim3.Abelian K` is not isomorphic to `Dim3.Heisenberg K`. -/
theorem abelian_not_iso_heisenberg :
    IsEmpty (Abelian K ≃ₗ⁅K⁆ Heisenberg K) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [Abelian.finrank_commutator, Heisenberg.finrank_commutator] at h
    exact zero_ne_one h⟩

/-- `Dim3.Abelian K` is not isomorphic to `Dim3.AffinePlusAbelian K`. -/
theorem abelian_not_iso_affinePlusAbelian :
    IsEmpty (Abelian K ≃ₗ⁅K⁆ AffinePlusAbelian K) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [Abelian.finrank_commutator, AffinePlusAbelian.finrank_commutator] at h
    exact zero_ne_one h⟩

/-- `Dim3.Abelian K` is not isomorphic to `Dim3.Hyperbolic K`. -/
theorem abelian_not_iso_hyperbolic :
    IsEmpty (Abelian K ≃ₗ⁅K⁆ Hyperbolic K) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [Abelian.finrank_commutator, Hyperbolic.finrank_commutator] at h
    omega⟩

/-- `Dim3.Abelian K` is not isomorphic to `Dim3.Family K α β` when `α ≠ 0`. -/
theorem abelian_not_iso_family {α β : K} (hα : α ≠ 0) :
    IsEmpty (Abelian K ≃ₗ⁅K⁆ Family K α β) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [Abelian.finrank_commutator, Family.finrank_commutator hα] at h
    omega⟩

/-- `Dim3.Heisenberg K` is not isomorphic to `Dim3.Hyperbolic K`. -/
theorem heisenberg_not_iso_hyperbolic :
    IsEmpty (Heisenberg K ≃ₗ⁅K⁆ Hyperbolic K) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [Heisenberg.finrank_commutator, Hyperbolic.finrank_commutator] at h
    omega⟩

/-- `Dim3.Heisenberg K` is not isomorphic to `Dim3.Family K α β` when `α ≠ 0`. -/
theorem heisenberg_not_iso_family {α β : K} (hα : α ≠ 0) :
    IsEmpty (Heisenberg K ≃ₗ⁅K⁆ Family K α β) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [Heisenberg.finrank_commutator, Family.finrank_commutator hα] at h
    omega⟩

/-- `Dim3.AffinePlusAbelian K` is not isomorphic to `Dim3.Hyperbolic K`. -/
theorem affinePlusAbelian_not_iso_hyperbolic :
    IsEmpty (AffinePlusAbelian K ≃ₗ⁅K⁆ Hyperbolic K) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [AffinePlusAbelian.finrank_commutator, Hyperbolic.finrank_commutator] at h
    omega⟩

/-- `Dim3.AffinePlusAbelian K` is not isomorphic to `Dim3.Family K α β` when `α ≠ 0`. -/
theorem affinePlusAbelian_not_iso_family {α β : K} (hα : α ≠ 0) :
    IsEmpty (AffinePlusAbelian K ≃ₗ⁅K⁆ Family K α β) :=
  ⟨fun e ↦ by
    have h := LieAlgebra.dim_commutator_eq_of_lieEquiv e
    rw [AffinePlusAbelian.finrank_commutator, Family.finrank_commutator hα] at h
    omega⟩

end Dim3

end Papers.arxiv_2505_19975
