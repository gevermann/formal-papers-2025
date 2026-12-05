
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

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Papers.arxiv_2505_19975.Classification3Basis
public import Papers.arxiv_2505_19975.SemidirectAlmostAbelian
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of 3-Dimensional Solvable Lie Algebras (`arXiv:2505.19975v1`, Thm. 1.1 & Sec. 4)

This module completes the formalization of Theorem 1.1, Section 2 (simple vs. solvable dichotomy in
dimension `≤ 3`), Section 4.1, Section 4.2, and the Section 5.4 almost-abelian corollary of
del Barco, Infanti, Rivas, and Schwahn (`arXiv:2505.19975v1`):

* `Dim3.classification`: every 3-dimensional solvable Lie algebra `L` over a field `K` is isomorphic
  to `Dim3.Abelian K`, `Dim3.Heisenberg K`, `Dim3.AffinePlusAbelian K`, `Dim3.Hyperbolic K`,
  `Dim3.Family K α 0` (`α ≠ 0`), or `Dim3.Family K α 1` (`α ≠ 0`).
* Characterizations of each 3-dimensional class (`Dim3.abelian_iff`, `Dim3.heisenberg_iff`,
  `Dim3.heisenberg_iff_commutator`, `Dim3.affinePlusAbelian_iff`,
  `Dim3.affinePlusAbelian_iff_commutator`, `Dim3.hyperbolic_iff`,
  `Dim3.hyperbolic_iff_adCommutator`, and `Dim3.family_iff`).
* `Units.squareSubgroup K`, `ModSquares K := Kˣ ⧸ Units.squareSubgroup K`, and
  `Dim3.LClass K δ`: the canonical parameterization of the `β = 0` one-parameter family
  `L_α = F_{α,0}` by square classes `δ ∈ Kˣ / (Kˣ)²`, together with the irredundancy theorems
  `Dim3.LClass_iso_iff`, `Dim3.M_units_iso_iff`, `Dim3.classification_modSquares`, and explicit
  disproofs of the transposed parameter-space claims (`Dim3.Family.not_M_iso_of_sq_mul`,
  `Dim3.Family.not_L_pairwise_not_iso`).
* `thm_main` and `ThmMainPairwiseNotIso`: Theorem 1.1 of `arXiv:2505.19975v1`, classifying all
  solvable Lie algebras of dimension `1`, `2`, and `3` over an arbitrary field `K` up to
  isomorphism with unique irredundant parameters and full pairwise non-isomorphism across all
  listed representatives.
* `Dim3.isAlmostAbelian` and `isAlmostAbelian_of_solvable_of_finrank_le_three`: every solvable Lie
  algebra of dimension `1 ≤ dim L ≤ 3` over a field `K` is almost abelian (Section 5.4).
* Section 2 simple-vs-solvable results (`LieAlgebra.not_isSolvable_of_isSimple`,
  `isSimple_or_isSolvable_of_finrank_le_three`, `LieAlgebra.not_isAlmostAbelian_of_isSimple`) and
  the `sl(2, K)` counterexample (`slFinTwo_isSimple`, `slFinTwo_not_isAlmostAbelian`,
  `not_forall_finrank_three_isAlmostAbelian`) to the prose omission of "solvable" at Section 5.4.
-/

@[expose] public section

namespace Papers.arxiv_2505_19975

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Dim3

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-! ### 1. Section 4.1: Classification Theorem in Dimension 3 -/

/-- **Classification of 3-dimensional solvable Lie algebras** (`arXiv:2505.19975v1`, Section 4.1,
Theorem 1.1(iii)). Every 3-dimensional solvable Lie algebra `L` over a field `K` is isomorphic to
one of `Dim3.Abelian K`, `Dim3.Heisenberg K`, `Dim3.AffinePlusAbelian K`, `Dim3.Hyperbolic K`,
`Dim3.Family K α 0` (`α ≠ 0`), or `Dim3.Family K α 1` (`α ≠ 0`). -/
theorem classification (h : Module.finrank K L = 3)
    (hs : _root_.LieAlgebra.IsSolvable L) :
    Nonempty (L ≃ₗ⁅K⁆ Abelian K) ∨
    Nonempty (L ≃ₗ⁅K⁆ Heisenberg K) ∨
    Nonempty (L ≃ₗ⁅K⁆ AffinePlusAbelian K) ∨
    Nonempty (L ≃ₗ⁅K⁆ Hyperbolic K) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (L ≃ₗ⁅K⁆ Family K α 0)) ∨
    (∃ α : K, α ≠ 0 ∧ Nonempty (L ≃ₗ⁅K⁆ Family K α 1)) := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hle : Module.finrank K (LieAlgebra.commutator K L) ≤ 2 :=
    commutator_finrank_le_two h hs
  have hcases :
      Module.finrank K (LieAlgebra.commutator K L) = 0 ∨
      Module.finrank K (LieAlgebra.commutator K L) = 1 ∨
      Module.finrank K (LieAlgebra.commutator K L) = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    have : IsLieAbelian L := (LieAlgebra.abelian_iff_dim_comm_zero (K := K)).mpr h0
    let B := Module.finBasisOfFinrankEq K L h
    exact ⟨LieAlgebra.equivMkAbelianOfLinearEquiv K (Fin 3 → K) B.equivFun⟩
  · by_cases hzc : _root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L
    · right; left
      obtain ⟨B, h12, h01, h02⟩ := (case1_center_le (K := K) (L := L)).mp ⟨h, h1, hzc⟩
      exact ⟨Heisenberg.equivOfBasis B h12 h01 h02⟩
    · right; right; left
      obtain ⟨B, h01, h02, h12⟩ := (case1_not_center_le (K := K) (L := L)).mp ⟨h, h1, hzc⟩
      exact ⟨AffinePlusAbelian.equivOfBasis B h01 h02 h12⟩
  · rcases (case2 (K := K) (L := L)).mp ⟨h, h2⟩ with
      ⟨B, h01, h02, h12⟩ | ⟨B, h01, h12, α, hα, h02⟩ | ⟨B, h01, h12, α, hα, h02⟩
    · right; right; right; left
      exact ⟨Hyperbolic.equivOfBasis B h01 h02 h12⟩
    · right; right; right; right; left
      have h02' : ⁅B 0, B 2⁆ = α • B 1 + (0 : K) • B 2 := by
        rw [h02, zero_smul, add_zero]
      exact ⟨α, hα, ⟨Family.equivOfBasis α 0 B h01 h12 h02'⟩⟩
    · right; right; right; right; right
      have h02' : ⁅B 0, B 2⁆ = α • B 1 + (1 : K) • B 2 := by
        rw [h02, one_smul]
      exact ⟨α, hα, ⟨Family.equivOfBasis α 1 B h01 h12 h02'⟩⟩

/-! ### 2. Section 4.2: Characterizations of the 3-Dimensional Classes -/

/-- **Characterization of the 3-dimensional abelian Lie algebra `K³`**
(`arXiv:2505.19975v1`, Section 4.2): a Lie algebra `L` is isomorphic to `Dim3.Abelian K` if and only
if `L` has dimension `3` and 0-dimensional commutator ideal. -/
theorem abelian_iff :
    Nonempty (L ≃ₗ⁅K⁆ Abelian K) ↔
      Module.finrank K L = 3 ∧ Module.finrank K (LieAlgebra.commutator K L) = 0 := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toLinearEquiv.finrank_eq.trans Abelian.finrank_eq,
      (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans Abelian.finrank_commutator⟩
  · rintro ⟨hdim, hcomm⟩
    have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
    have : IsLieAbelian L := (LieAlgebra.abelian_iff_dim_comm_zero (K := K)).mpr hcomm
    let B := Module.finBasisOfFinrankEq K L hdim
    exact ⟨LieAlgebra.equivMkAbelianOfLinearEquiv K (Fin 3 → K) B.equivFun⟩

/-- **Commutator-dimension characterization of `Dim3.Heisenberg K` (`𝔥𝔢𝔦𝔰₃(K)`)**
(`arXiv:2505.19975v1`, Section 4.1--4.2): a Lie algebra `L` is isomorphic to `Dim3.Heisenberg K`
if and only if `L` has dimension `3`, 1-dimensional commutator ideal, and its center is contained
in its commutator ideal. -/
theorem heisenberg_iff_commutator :
    Nonempty (L ≃ₗ⁅K⁆ Heisenberg K) ↔
      Module.finrank K L = 3 ∧
      Module.finrank K (LieAlgebra.commutator K L) = 1 ∧
      _root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toLinearEquiv.finrank_eq.trans Heisenberg.finrank_eq,
      (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans Heisenberg.finrank_commutator,
      (LieEquiv.center_le_commutator_iff e).mpr Heisenberg.center_le_commutator⟩
  · intro h
    obtain ⟨B, h12, h01, h02⟩ := (case1_center_le (K := K) (L := L)).mp h
    exact ⟨Heisenberg.equivOfBasis B h12 h01 h02⟩

/-- **Commutator-dimension characterization of `Dim3.AffinePlusAbelian K` (`𝔞𝔣𝔣(K) ⊕ K`)**
(`arXiv:2505.19975v1`, Section 4.1--4.2): a Lie algebra `L` is isomorphic to
`Dim3.AffinePlusAbelian K` if and only if `L` has dimension `3`, 1-dimensional commutator ideal,
and its center is not contained in its commutator ideal. -/
theorem affinePlusAbelian_iff_commutator :
    Nonempty (L ≃ₗ⁅K⁆ AffinePlusAbelian K) ↔
      Module.finrank K L = 3 ∧
      Module.finrank K (LieAlgebra.commutator K L) = 1 ∧
      ¬ (_root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toLinearEquiv.finrank_eq.trans AffinePlusAbelian.finrank_eq,
      (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans AffinePlusAbelian.finrank_commutator, ?_⟩
    intro hle
    exact AffinePlusAbelian.not_center_le_commutator
      ((LieEquiv.center_le_commutator_iff e).mp hle)
  · intro h
    obtain ⟨B, h01, h02, h12⟩ := (case1_not_center_le (K := K) (L := L)).mp h
    exact ⟨AffinePlusAbelian.equivOfBasis B h01 h02 h12⟩

/-- Any 3-dimensional Lie algebra `L` over a field `K` with 1-dimensional center is automatically
solvable, because its center `Z` is abelian and the quotient `L ⧸ Z` is 2-dimensional. -/
theorem isSolvable_of_finrank_center_eq_one
    (h : Module.finrank K L = 3)
    (hcent : Module.finrank K (_root_.LieAlgebra.center K L) = 1) :
    _root_.LieAlgebra.IsSolvable L := by
  have _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  let Z := _root_.LieAlgebra.center K L
  have hZ_ab : IsLieAbelian Z :=
    ⟨fun x y ↦ Subtype.ext ((LieModule.mem_maxTrivSubmodule K L L y.1).mp y.2 x.1)⟩
  have hZ_sol : _root_.LieAlgebra.IsSolvable Z := inferInstance
  have hq_dim : Module.finrank K (L ⧸ Z) = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank Z.toSubmodule
    change Module.finrank K (L ⧸ Z.toSubmodule) = 2
    change Module.finrank K Z.toSubmodule = 1 at hcent
    omega
  have hq_sol : _root_.LieAlgebra.IsSolvable (L ⧸ Z) := Dim2.isSolvable hq_dim
  exact LieAlgebra.solvable_of_ideal_and_quot_solvable hq_sol hZ_sol

/-- In any 3-dimensional Lie algebra `L` over a field `K`, the center is 1-dimensional if and only
if the commutator ideal is 1-dimensional (`arXiv:2505.19975v1`, Section 4.2). -/
theorem finrank_center_eq_one_iff_finrank_commutator_eq_one
    (h : Module.finrank K L = 3) :
    Module.finrank K (_root_.LieAlgebra.center K L) = 1 ↔
      Module.finrank K (LieAlgebra.commutator K L) = 1 := by
  constructor
  · intro hcent
    have hs : _root_.LieAlgebra.IsSolvable L := isSolvable_of_finrank_center_eq_one h hcent
    rcases classification h hs with
      h1 | h2 | h3 | h4 | ⟨α, hα, ⟨e⟩⟩ | ⟨α, hα, ⟨e⟩⟩
    · obtain ⟨e⟩ := h1
      have hc := (LieAlgebra.dim_center_eq_of_lieEquiv e).trans Abelian.finrank_center
      omega
    · obtain ⟨e⟩ := h2
      exact (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans Heisenberg.finrank_commutator
    · obtain ⟨e⟩ := h3
      exact (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans AffinePlusAbelian.finrank_commutator
    · obtain ⟨e⟩ := h4
      have hc := (LieAlgebra.dim_center_eq_of_lieEquiv e).trans Hyperbolic.finrank_center
      omega
    · have hc := (LieAlgebra.dim_center_eq_of_lieEquiv e).trans (Family.finrank_center hα)
      omega
    · have hc := (LieAlgebra.dim_center_eq_of_lieEquiv e).trans (Family.finrank_center hα)
      omega
  · exact finrank_center_eq_one_of_finrank_commutator_eq_one h

/-- **Characterization of the 3-dimensional Heisenberg Lie algebra `𝔥𝔢𝔦𝔰₃(K)`**
(`arXiv:2505.19975v1`, Section 4.2): a Lie algebra `L` over a field `K` is isomorphic to
`Dim3.Heisenberg K` if and only if `L` has dimension `3`, 1-dimensional center, and its center is
contained in its commutator ideal. -/
theorem heisenberg_iff :
    Nonempty (L ≃ₗ⁅K⁆ Heisenberg K) ↔
      Module.finrank K L = 3 ∧
      Module.finrank K (_root_.LieAlgebra.center K L) = 1 ∧
      _root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L := by
  rw [heisenberg_iff_commutator]
  constructor
  · rintro ⟨hdim, hcomm, hle⟩
    exact ⟨hdim, (finrank_center_eq_one_iff_finrank_commutator_eq_one hdim).mpr hcomm, hle⟩
  · rintro ⟨hdim, hcent, hle⟩
    exact ⟨hdim, (finrank_center_eq_one_iff_finrank_commutator_eq_one hdim).mp hcent, hle⟩

/-- **Characterization of `𝔞𝔣𝔣(K) ⊕ K` (`Dim3.AffinePlusAbelian K`)**
(`arXiv:2505.19975v1`, Section 4.2): a Lie algebra `L` over a field `K` is isomorphic to
`Dim3.AffinePlusAbelian K` if and only if `L` has dimension `3`, 1-dimensional center, and its
center is not contained in its commutator ideal. -/
theorem affinePlusAbelian_iff :
    Nonempty (L ≃ₗ⁅K⁆ AffinePlusAbelian K) ↔
      Module.finrank K L = 3 ∧
      Module.finrank K (_root_.LieAlgebra.center K L) = 1 ∧
      ¬ (_root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L) := by
  rw [affinePlusAbelian_iff_commutator]
  constructor
  · rintro ⟨hdim, hcomm, hle⟩
    exact ⟨hdim, (finrank_center_eq_one_iff_finrank_commutator_eq_one hdim).mpr hcomm, hle⟩
  · rintro ⟨hdim, hcent, hle⟩
    exact ⟨hdim, (finrank_center_eq_one_iff_finrank_commutator_eq_one hdim).mp hcent, hle⟩

/-- **Basis characterization of the 3-dimensional hyperbolic Lie algebra `𝔥𝔶𝔭₃(K)`**
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem hyperbolic_iff :
    Nonempty (L ≃ₗ⁅K⁆ Hyperbolic K) ↔
      ∃ B : Module.Basis (Fin 3) K L,
        ⁅B 0, B 1⁆ = B 1 ∧ ⁅B 0, B 2⁆ = B 2 ∧ ⁅B 1, B 2⁆ = 0 := by
  constructor
  · rintro ⟨e⟩
    let B : Module.Basis (Fin 3) K L := (Hyperbolic.basis K).map e.symm.toLinearEquiv
    have hB : ∀ i : Fin 3, B i = e.symm (Hyperbolic.basis K i) := fun _ ↦ rfl
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [hB 0, hB 1, ← e.symm.map_lie, Hyperbolic.lie_basis_zero_one]
    · rw [hB 0, hB 2, ← e.symm.map_lie, Hyperbolic.lie_basis_zero_two]
    · rw [hB 1, hB 2, ← e.symm.map_lie, Hyperbolic.lie_basis_one_two, map_zero]
  · rintro ⟨B, h01, h02, h12⟩
    exact ⟨Hyperbolic.equivOfBasis B h01 h02 h12⟩

/-- **Invariant characterization of `Dim3.Hyperbolic K` via `adCommutator`**
(`arXiv:2505.19975v1`, Section 4.2): a Lie algebra `L` is isomorphic to `𝔥𝔶𝔭₃(K)` if and only if
`dim L = 3`, `dim [L, L] = 2`, and there exists `x ∈ L` whose adjoint action on `[L, L]` is the
identity map. -/
theorem hyperbolic_iff_adCommutator :
    Nonempty (L ≃ₗ⁅K⁆ Hyperbolic K) ↔
      Module.finrank K L = 3 ∧
      Module.finrank K (LieAlgebra.commutator K L) = 2 ∧
      ∃ x : L, LieAlgebra.adCommutator (K := K) x = LinearMap.id := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toLinearEquiv.finrank_eq.trans Hyperbolic.finrank_eq,
      (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans Hyperbolic.finrank_commutator,
      e.symm (Hyperbolic.basis K 0), ?_⟩
    ext y
    change ⁅e.symm (Hyperbolic.basis K 0), y.1⁆ = y.1
    apply e.injective
    have hey : e y.1 ∈ LieAlgebra.commutator K (Hyperbolic K) := (LieEquiv.commutator_equiv e y).2
    change e ⁅e.symm (Hyperbolic.basis K 0), y.1⁆ = e y.1
    rw [e.map_lie, e.apply_symm_apply, Hyperbolic.ad_basis_zero_eq_self (e y.1) hey]
  · rintro ⟨hdim, hcomm, x, hx⟩
    rcases (case2 (K := K) (L := L)).mp ⟨hdim, hcomm⟩ with
      ⟨B, h01, h02, h12⟩ | ⟨B, h01, h12, α, hα, h02⟩ | ⟨B, h01, h12, α, hα, h02⟩
    · exact ⟨Hyperbolic.equivOfBasis B h01 h02 h12⟩
    · exfalso
      have h02' : ⁅B 0, B 2⁆ = α • B 1 + (0 : K) • B 2 := by
        rw [h02, zero_smul, add_zero]
      let e : L ≃ₗ⁅K⁆ Family K α 0 := Family.equivOfBasis α 0 B h01 h12 h02'
      let b₁ : Family K α 0 := Family.basis K α 0 1
      have hb₁ : b₁ ∈ LieAlgebra.commutator K (Family K α 0) :=
        Family.basis_one_mem_commutator hα
      let y : LieAlgebra.commutator K L := (LieEquiv.commutator_equiv e).symm ⟨b₁, hb₁⟩
      have hy : ⁅x, y.1⁆ = y.1 :=
        congr_arg Subtype.val (LinearMap.congr_fun hx y)
      have hey : ⁅e x, b₁⁆ = b₁ := by
        have hmap := congr_arg e hy
        simpa [y, LieEquiv.coe_commutator_equiv_symm_apply, e.map_lie] using hmap
      have h1 : (⁅e x, b₁⁆ : Family K α 0) 1 = b₁ 1 := congr_fun hey 1
      simp [b₁] at h1
    · exfalso
      have h02' : ⁅B 0, B 2⁆ = α • B 1 + (1 : K) • B 2 := by
        rw [h02, one_smul]
      let e : L ≃ₗ⁅K⁆ Family K α 1 := Family.equivOfBasis α 1 B h01 h12 h02'
      let b₁ : Family K α 1 := Family.basis K α 1 1
      have hb₁ : b₁ ∈ LieAlgebra.commutator K (Family K α 1) :=
        Family.basis_one_mem_commutator hα
      let y : LieAlgebra.commutator K L := (LieEquiv.commutator_equiv e).symm ⟨b₁, hb₁⟩
      have hy : ⁅x, y.1⁆ = y.1 :=
        congr_arg Subtype.val (LinearMap.congr_fun hx y)
      have hey : ⁅e x, b₁⁆ = b₁ := by
        have hmap := congr_arg e hy
        simpa [y, LieEquiv.coe_commutator_equiv_symm_apply, e.map_lie] using hmap
      have h1 : (⁅e x, b₁⁆ : Family K α 1) 1 = b₁ 1 := congr_fun hey 1
      simp [b₁] at h1

/-- **Basis characterization of the two-parameter family `Dim3.Family K α β` (`F_{α,β}`)**
(`arXiv:2505.19975v1`, Section 4.2). -/
theorem family_iff {α β : K} :
    Nonempty (L ≃ₗ⁅K⁆ Family K α β) ↔
      ∃ B : Module.Basis (Fin 3) K L,
        ⁅B 0, B 1⁆ = B 2 ∧ ⁅B 1, B 2⁆ = 0 ∧ ⁅B 0, B 2⁆ = α • B 1 + β • B 2 := by
  constructor
  · rintro ⟨e⟩
    let B : Module.Basis (Fin 3) K L := (Family.basis K α β).map e.symm.toLinearEquiv
    have hB : ∀ i : Fin 3, B i = e.symm (Family.basis K α β i) := fun _ ↦ rfl
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [hB 0, hB 1, hB 2, ← e.symm.map_lie, Family.lie_basis_zero_one]
    · rw [hB 1, hB 2, ← e.symm.map_lie, Family.lie_basis_one_two, map_zero]
    · rw [hB 0, hB 1, hB 2, ← e.symm.map_lie, Family.lie_basis_zero_two,
        map_add, map_smul, map_smul]
  · rintro ⟨B, h01, h12, h02⟩
    exact ⟨Family.equivOfBasis α β B h01 h12 h02⟩

end Dim3

/-! ### 3. Square Classes `Kˣ / (Kˣ)²` and Irredundant Representatives for Theorem 1.1 -/

/-- **The subgroup of squares `(Kˣ)²` in the group of units `Kˣ`**
(`arXiv:2505.19975v1`, Theorem 1.1). -/
def Units.squareSubgroup (K : Type*) [CommMonoid K] : Subgroup Kˣ :=
  MonoidHom.range (powMonoidHom 2 : Kˣ →* Kˣ)

@[simp]
theorem Units.mem_squareSubgroup_iff {K : Type*} [CommMonoid K] {u : Kˣ} :
    u ∈ Units.squareSubgroup K ↔ ∃ γ : Kˣ, γ ^ 2 = u :=
  Iff.rfl

/-- **The quotient group `Kˣ / (Kˣ)²` of nonzero scalars modulo squares**
(`arXiv:2505.19975v1`, Theorem 1.1). -/
abbrev ModSquares (K : Type*) [CommMonoid K] : Type _ :=
  Kˣ ⧸ Units.squareSubgroup K

/-- Two units `u, v : Kˣ` represent the same class in `ModSquares K = Kˣ ⧸ (Kˣ)²` if and only if
there exists `γ : Kˣ` such that `(u : K) = (γ : K) ^ 2 * (v : K)`. -/
theorem ModSquares.mk_eq_mk_iff {K : Type*} [Field K] (u v : Kˣ) :
    (QuotientGroup.mk u : ModSquares K) = QuotientGroup.mk v ↔
      ∃ γ : Kˣ, (u : K) = (γ : K) ^ 2 * (v : K) := by
  rw [QuotientGroup.eq, Units.mem_squareSubgroup_iff]
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨η⁻¹, ?_⟩
    have hu : u = (η⁻¹) ^ 2 * v := by
      rw [inv_pow, hη, mul_comm u⁻¹ v, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact_mod_cast congr_arg (fun w : Kˣ ↦ (w : K)) hu
  · rintro ⟨γ, hγ⟩
    refine ⟨γ⁻¹, ?_⟩
    have hu : u = γ ^ 2 * v := Units.ext (by exact_mod_cast hγ)
    rw [hu, inv_pow, mul_comm (γ ^ 2) v, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

namespace Dim3

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

variable (K) in
/-- **Canonical representative of the `β = 0` family `L_α = F_{α,0}` indexed by a square class
`δ ∈ Kˣ / (Kˣ)²`** (`arXiv:2505.19975v1`, Theorem 1.1 & Section 4.2).
By `Dim3.Family.iso_iff`, `F_{α,0} ≃ F_{α',0}` if and only if `α = γ² α'` for some `γ ∈ Kˣ`
(whereas `F_{α,1} ≃ F_{α',1}` if and only if `α = α'`). -/
def LClass (δ : ModSquares K) : Type _ :=
  Dim3.L K ((Quotient.out δ : Kˣ) : K)

noncomputable instance instAddCommGroupLClass (δ : ModSquares K) : AddCommGroup (LClass K δ) :=
  inferInstanceAs (AddCommGroup (Dim3.L K ((Quotient.out δ : Kˣ) : K)))

noncomputable instance instModuleLClass (δ : ModSquares K) : Module K (LClass K δ) :=
  inferInstanceAs (Module K (Dim3.L K ((Quotient.out δ : Kˣ) : K)))

instance instModuleFiniteLClass (δ : ModSquares K) : Module.Finite K (LClass K δ) :=
  inferInstanceAs (Module.Finite K (Dim3.L K ((Quotient.out δ : Kˣ) : K)))

instance instModuleFreeLClass (δ : ModSquares K) : Module.Free K (LClass K δ) :=
  inferInstanceAs (Module.Free K (Dim3.L K ((Quotient.out δ : Kˣ) : K)))

noncomputable instance instLieRingLClass (δ : ModSquares K) : LieRing (LClass K δ) :=
  inferInstanceAs (LieRing (Dim3.L K ((Quotient.out δ : Kˣ) : K)))

noncomputable instance instLieAlgebraLClass (δ : ModSquares K) : LieAlgebra K (LClass K δ) :=
  inferInstanceAs (LieAlgebra K (Dim3.L K ((Quotient.out δ : Kˣ) : K)))

instance instIsSolvableLClass (δ : ModSquares K) :
    _root_.LieAlgebra.IsSolvable (LClass K δ) :=
  inferInstanceAs (_root_.LieAlgebra.IsSolvable (Dim3.L K ((Quotient.out δ : Kˣ) : K)))

/-- Every member `L_u = F_{u,0}` (`u ∈ Kˣ`) is isomorphic to the canonical square-class
representative `LClass K (QuotientGroup.mk u)`. -/
theorem L_iso_LClass (u : Kˣ) :
    Nonempty (Dim3.L K (u : K) ≃ₗ⁅K⁆ LClass K (QuotientGroup.mk u)) := by
  change Nonempty (Dim3.L K (u : K) ≃ₗ⁅K⁆
    Dim3.L K ((Quotient.out (QuotientGroup.mk u : ModSquares K) : Kˣ) : K))
  rw [Family.L_iso_iff u.ne_zero (Quotient.out (QuotientGroup.mk u : ModSquares K)).ne_zero,
    ← ModSquares.mk_eq_mk_iff]
  exact (Quotient.out_eq (QuotientGroup.mk u : ModSquares K)).symm

/-- **Irredundancy of the square-class family `LClass K δ`** (`arXiv:2505.19975v1`, Theorem 1.1 &
Section 4.2): `LClass K δ₁` and `LClass K δ₂` are isomorphic if and only if `δ₁ = δ₂` in
`Kˣ / (Kˣ)²`. -/
theorem LClass_iso_iff (δ₁ δ₂ : ModSquares K) :
    Nonempty (LClass K δ₁ ≃ₗ⁅K⁆ LClass K δ₂) ↔ δ₁ = δ₂ := by
  change Nonempty (Dim3.L K ((Quotient.out δ₁ : Kˣ) : K) ≃ₗ⁅K⁆
    Dim3.L K ((Quotient.out δ₂ : Kˣ) : K)) ↔ δ₁ = δ₂
  rw [Family.L_iso_iff (Quotient.out δ₁).ne_zero (Quotient.out δ₂).ne_zero,
    ← ModSquares.mk_eq_mk_iff]
  have h1 : (QuotientGroup.mk (Quotient.out δ₁) : ModSquares K) = δ₁ := Quotient.out_eq δ₁
  have h2 : (QuotientGroup.mk (Quotient.out δ₂) : ModSquares K) = δ₂ := Quotient.out_eq δ₂
  rw [h1, h2]

/-- **Irredundancy of the unit-indexed family `M_u = F_{u,1}` (`u ∈ Kˣ`)**
(`arXiv:2505.19975v1`, Section 4.2): `M_{u₁}` and `M_{u₂}` are isomorphic if and only if
`u₁ = u₂`. -/
theorem M_units_iso_iff (u₁ u₂ : Kˣ) :
    Nonempty (Dim3.M K (u₁ : K) ≃ₗ⁅K⁆ Dim3.M K (u₂ : K)) ↔ u₁ = u₂ := by
  rw [Family.M_iso_iff u₁.ne_zero u₂.ne_zero, Units.ext_iff]

/-- **Contrast between `L_α = F_{α,0}` and `M_α = F_{α,1}` under square scaling**:
whenever `α' ≠ 0` and `γ ∈ Kˣ` satisfies `(γ : K) ^ 2 ≠ 1`, the algebras
`L_{γ² α'} = F_{γ² α', 0}` and `L_{α'} = F_{α', 0}` are isomorphic, whereas
`M_{γ² α'} = F_{γ² α', 1}` and `M_{α'} = F_{α', 1}` are **not** isomorphic. -/
theorem Family.L_iso_and_M_not_iso_of_sq_ne_one {α' : K} (hα' : α' ≠ 0) (γ : Kˣ)
    (hγ : (γ : K) ^ 2 ≠ 1) :
    Nonempty (Dim3.L K ((γ : K) ^ 2 * α') ≃ₗ⁅K⁆ Dim3.L K α') ∧
      IsEmpty (Dim3.M K ((γ : K) ^ 2 * α') ≃ₗ⁅K⁆ Dim3.M K α') := by
  have hγα' : (γ : K) ^ 2 * α' ≠ 0 := mul_ne_zero (pow_ne_zero 2 γ.ne_zero) hα'
  refine ⟨(Family.L_iso_iff hγα' hα').mpr ⟨γ, rfl⟩, ?_⟩
  rw [← not_nonempty_iff, Family.M_iso_iff hγα' hα']
  intro heq
  apply hγ
  exact mul_right_cancel₀ hα' (heq.trans (one_mul α').symm)

/-- Concrete witness over `K = ℚ` (`α = 4`, `α' = 1`, `γ = 2 ∈ ℚˣ`): although `4 = 2² · 1` lies in
the same square class modulo `(ℚˣ)²`, `M_4 = F_{4,1}` is not isomorphic to `M_1 = F_{1,1}`, whereas
`L_4 = F_{4,0}` is isomorphic to `L_1 = F_{1,0}`. -/
theorem Family.rat_L_four_iso_one_and_M_four_not_iso_one :
    Nonempty (Dim3.L ℚ 4 ≃ₗ⁅ℚ⁆ Dim3.L ℚ 1) ∧
      IsEmpty (Dim3.M ℚ 4 ≃ₗ⁅ℚ⁆ Dim3.M ℚ 1) := by
  let γ : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero
  have h := Family.L_iso_and_M_not_iso_of_sq_ne_one (K := ℚ) (α' := 1) one_ne_zero γ (by
    change (2 : ℚ) ^ 2 ≠ 1
    intro hsq
    have h3 : (3 : ℚ) = 0 := by
      calc (3 : ℚ) = (2 : ℚ) ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [hsq]
      _ = 0 := sub_self 1
    exact OfNat.ofNat_ne_zero 3 h3)
  have h4 : ((γ : ℚ) ^ 2 * (1 : ℚ) : ℚ) = 4 := by
    change (2 : ℚ) ^ 2 * 1 = 4
    ring
  rwa [h4] at h

/-- **Explicit disproof of the literal Section 3 (`arxiv.tex:460`) claim that `α = γ² α'` implies
`M_α ≃ M_{α'}`**: over `ℚ`, `4 = 2² · 1` yet `M_4 ≄ M_1`. -/
theorem Family.not_M_iso_of_sq_mul :
    ¬ ∀ (K : Type) [Field K] (α α' : K) (γ : Kˣ),
      α ≠ 0 → α' ≠ 0 → α = (γ : K) ^ 2 * α' →
      Nonempty (Dim3.M K α ≃ₗ⁅K⁆ Dim3.M K α') := by
  intro hall
  have h41 : Nonempty (Dim3.M ℚ 4 ≃ₗ⁅ℚ⁆ Dim3.M ℚ 1) :=
    hall ℚ 4 1 (Units.mk0 (2 : ℚ) two_ne_zero) (OfNat.ofNat_ne_zero 4) one_ne_zero (by
      change (4 : ℚ) = (2 : ℚ) ^ 2 * 1
      ring)
  exact Family.rat_L_four_iso_one_and_M_four_not_iso_one.2.false h41.some

/-- **Explicit disproof of the literal Theorem 1.1(iii) (`arxiv.tex:290, 292`) claim that the
algebras `L_α` (`α ∈ Kˣ`) are pairwise non-isomorphic**: over `ℚ`, `4 ≠ 1` yet `L_4 ≃ L_1`. -/
theorem Family.not_L_pairwise_not_iso :
    ¬ ∀ (K : Type) [Field K] (α α' : K),
      α ≠ 0 → α' ≠ 0 → α ≠ α' →
      IsEmpty (Dim3.L K α ≃ₗ⁅K⁆ Dim3.L K α') := by
  intro hall
  have hne : (4 : ℚ) ≠ 1 := by
    intro h
    have h3 : (3 : ℚ) = 0 := by
      calc (3 : ℚ) = (4 : ℚ) - 1 := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := sub_self 1
    exact OfNat.ofNat_ne_zero 3 h3
  have hempty := hall ℚ 4 1 (OfNat.ofNat_ne_zero 4) one_ne_zero hne
  exact hempty.false Family.rat_L_four_iso_one_and_M_four_not_iso_one.1.some

/-- Dimension of the square-class model `Dim3.LClass K δ`. -/
@[simp]
theorem LClass.finrank_eq (δ : ModSquares K) :
    Module.finrank K (LClass K δ) = 3 :=
  Family.finrank_eq ((Quotient.out δ : Kˣ) : K) 0

/-- Dimension of the unit-indexed model `Dim3.M K α`. -/
theorem M.finrank_eq (α : K) :
    Module.finrank K (M K α) = 3 :=
  Family.finrank_eq α 1

/-- `Dim3.Abelian K` is not isomorphic to `Dim3.LClass K δ` for any `δ ∈ Kˣ / (Kˣ)²`. -/
theorem abelian_not_iso_LClass (δ : ModSquares K) :
    IsEmpty (Abelian K ≃ₗ⁅K⁆ LClass K δ) :=
  abelian_not_iso_family (Quotient.out δ).ne_zero

/-- `Dim3.Abelian K` is not isomorphic to `Dim3.M K u` for any `u ∈ Kˣ`. -/
theorem abelian_not_iso_M (u : Kˣ) :
    IsEmpty (Abelian K ≃ₗ⁅K⁆ M K (u : K)) :=
  abelian_not_iso_family u.ne_zero

/-- `Dim3.Heisenberg K` is not isomorphic to `Dim3.LClass K δ` for any `δ ∈ Kˣ / (Kˣ)²`. -/
theorem heisenberg_not_iso_LClass (δ : ModSquares K) :
    IsEmpty (Heisenberg K ≃ₗ⁅K⁆ LClass K δ) :=
  heisenberg_not_iso_family (Quotient.out δ).ne_zero

/-- `Dim3.Heisenberg K` is not isomorphic to `Dim3.M K u` for any `u ∈ Kˣ`. -/
theorem heisenberg_not_iso_M (u : Kˣ) :
    IsEmpty (Heisenberg K ≃ₗ⁅K⁆ M K (u : K)) :=
  heisenberg_not_iso_family u.ne_zero

/-- `Dim3.AffinePlusAbelian K` is not isomorphic to `Dim3.LClass K δ` for any `δ ∈ Kˣ / (Kˣ)²`. -/
theorem affinePlusAbelian_not_iso_LClass (δ : ModSquares K) :
    IsEmpty (AffinePlusAbelian K ≃ₗ⁅K⁆ LClass K δ) :=
  affinePlusAbelian_not_iso_family (Quotient.out δ).ne_zero

/-- `Dim3.AffinePlusAbelian K` is not isomorphic to `Dim3.M K u` for any `u ∈ Kˣ`. -/
theorem affinePlusAbelian_not_iso_M (u : Kˣ) :
    IsEmpty (AffinePlusAbelian K ≃ₗ⁅K⁆ M K (u : K)) :=
  affinePlusAbelian_not_iso_family u.ne_zero

/-- `Dim3.LClass K δ` is not isomorphic to `Dim3.Hyperbolic K` for any `δ ∈ Kˣ / (Kˣ)²`. -/
theorem LClass_not_iso_hyperbolic (δ : ModSquares K) :
    IsEmpty (LClass K δ ≃ₗ⁅K⁆ Hyperbolic K) :=
  Family.not_iso_hyperbolic (Quotient.out δ).ne_zero

/-- `Dim3.M K u` is not isomorphic to `Dim3.Hyperbolic K` for any `u ∈ Kˣ`. -/
theorem M_not_iso_hyperbolic (u : Kˣ) :
    IsEmpty (M K (u : K) ≃ₗ⁅K⁆ Hyperbolic K) :=
  Family.not_iso_hyperbolic u.ne_zero

/-- `Dim3.LClass K δ` is not isomorphic to `Dim3.M K u` for any `δ ∈ Kˣ / (Kˣ)²` and `u ∈ Kˣ`. -/
theorem LClass_not_iso_M (δ : ModSquares K) (u : Kˣ) :
    IsEmpty (LClass K δ ≃ₗ⁅K⁆ M K (u : K)) :=
  Family.L_not_iso_M (Quotient.out δ).ne_zero u.ne_zero

variable (K) in
/-- All pairwise non-isomorphisms among the six 3-dimensional solvable Lie algebra families in
Theorem 1.1(iii) (`arXiv:2505.19975v1`, Section 1 & Section 4.2). -/
def PairwiseNotIso : Prop :=
  IsEmpty (Abelian K ≃ₗ⁅K⁆ Heisenberg K) ∧
  IsEmpty (Abelian K ≃ₗ⁅K⁆ AffinePlusAbelian K) ∧
  IsEmpty (Abelian K ≃ₗ⁅K⁆ Hyperbolic K) ∧
  (∀ δ : ModSquares K, IsEmpty (Abelian K ≃ₗ⁅K⁆ LClass K δ)) ∧
  (∀ u : Kˣ, IsEmpty (Abelian K ≃ₗ⁅K⁆ M K (u : K))) ∧
  IsEmpty (Heisenberg K ≃ₗ⁅K⁆ AffinePlusAbelian K) ∧
  IsEmpty (Heisenberg K ≃ₗ⁅K⁆ Hyperbolic K) ∧
  (∀ δ : ModSquares K, IsEmpty (Heisenberg K ≃ₗ⁅K⁆ LClass K δ)) ∧
  (∀ u : Kˣ, IsEmpty (Heisenberg K ≃ₗ⁅K⁆ M K (u : K))) ∧
  IsEmpty (AffinePlusAbelian K ≃ₗ⁅K⁆ Hyperbolic K) ∧
  (∀ δ : ModSquares K, IsEmpty (AffinePlusAbelian K ≃ₗ⁅K⁆ LClass K δ)) ∧
  (∀ u : Kˣ, IsEmpty (AffinePlusAbelian K ≃ₗ⁅K⁆ M K (u : K))) ∧
  (∀ δ : ModSquares K, IsEmpty (LClass K δ ≃ₗ⁅K⁆ Hyperbolic K)) ∧
  (∀ u : Kˣ, IsEmpty (M K (u : K) ≃ₗ⁅K⁆ Hyperbolic K)) ∧
  (∀ (δ : ModSquares K) (u : Kˣ), IsEmpty (LClass K δ ≃ₗ⁅K⁆ M K (u : K))) ∧
  (∀ δ₁ δ₂ : ModSquares K, δ₁ ≠ δ₂ → IsEmpty (LClass K δ₁ ≃ₗ⁅K⁆ LClass K δ₂)) ∧
  (∀ u₁ u₂ : Kˣ, u₁ ≠ u₂ → IsEmpty (M K (u₁ : K) ≃ₗ⁅K⁆ M K (u₂ : K)))

variable (K) in
/-- The six 3-dimensional families in Theorem 1.1(iii) are pairwise non-isomorphic
(`arXiv:2505.19975v1`, Theorem 1.1 & Section 4.2). -/
theorem pairwiseNotIso : PairwiseNotIso K :=
  ⟨abelian_not_iso_heisenberg,
   abelian_not_iso_affinePlusAbelian,
   abelian_not_iso_hyperbolic,
   abelian_not_iso_LClass,
   abelian_not_iso_M,
   heisenberg_not_iso_affinePlusAbelian,
   heisenberg_not_iso_hyperbolic,
   heisenberg_not_iso_LClass,
   heisenberg_not_iso_M,
   affinePlusAbelian_not_iso_hyperbolic,
   affinePlusAbelian_not_iso_LClass,
   affinePlusAbelian_not_iso_M,
   LClass_not_iso_hyperbolic,
   M_not_iso_hyperbolic,
   LClass_not_iso_M,
   fun _ _ hne ↦ not_nonempty_iff.mp fun h ↦ hne ((LClass_iso_iff _ _).mp h),
   fun _ _ hne ↦ not_nonempty_iff.mp fun h ↦ hne ((M_units_iso_iff _ _).mp h)⟩

/-- **Classification of 3-dimensional solvable Lie algebras with unique irredundant parameters
`δ ∈ Kˣ / (Kˣ)²` and `u ∈ Kˣ`** (`arXiv:2505.19975v1`, Theorem 1.1(iii)). -/
theorem classification_modSquares (h : Module.finrank K L = 3)
    (hs : _root_.LieAlgebra.IsSolvable L) :
    Nonempty (L ≃ₗ⁅K⁆ Abelian K) ∨
    Nonempty (L ≃ₗ⁅K⁆ Heisenberg K) ∨
    Nonempty (L ≃ₗ⁅K⁆ AffinePlusAbelian K) ∨
    Nonempty (L ≃ₗ⁅K⁆ Hyperbolic K) ∨
    (∃! δ : ModSquares K, Nonempty (L ≃ₗ⁅K⁆ LClass K δ)) ∨
    (∃! u : Kˣ, Nonempty (L ≃ₗ⁅K⁆ M K (u : K))) := by
  rcases classification h hs with
    h1 | h2 | h3 | h4 | ⟨α, hα, ⟨e⟩⟩ | ⟨α, hα, ⟨e⟩⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · right; right; right; right; left
    let u : Kˣ := Units.mk0 α hα
    obtain ⟨e'⟩ := L_iso_LClass u
    refine ⟨QuotientGroup.mk u, ⟨e.trans e'⟩, ?_⟩
    rintro δ' ⟨e''⟩
    exact ((LClass_iso_iff δ' (QuotientGroup.mk u)).mp ⟨e''.symm.trans (e.trans e')⟩)
  · right; right; right; right; right
    let u : Kˣ := Units.mk0 α hα
    refine ⟨u, ⟨e⟩, ?_⟩
    rintro u' ⟨e'⟩
    exact ((M_units_iso_iff u' u).mp ⟨e'.symm.trans e⟩)

end Dim3

/-! ### 4. Theorem 1.1 (`thm_main`) and Section 5.4 Corollary (`IsAlmostAbelian`) -/

/-- Lie algebras of unequal `K`-dimension are not isomorphic (`arXiv:2505.19975v1`, Section 1). -/
theorem LieEquiv.isEmpty_of_finrank_ne {K L₁ L₂ : Type*} [Field K] [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] (h : Module.finrank K L₁ ≠ Module.finrank K L₂) :
    IsEmpty (L₁ ≃ₗ⁅K⁆ L₂) :=
  ⟨fun e ↦ h e.toLinearEquiv.finrank_eq⟩

/-- Complete pairwise non-isomorphism statement across all nine families listed in Theorem 1.1
(`arXiv:2505.19975v1`, Section 1, p. 2): `K` in dimension 1; `K²` and `𝔞𝔣𝔣(K)` in dimension 2;
and `K³`, `𝔥𝔢𝔦𝔰₃(K)`, `𝔞𝔣𝔣(K) ⊕ K`, `𝔥𝔶𝔭₃(K)`, `LClass K δ` (`δ ∈ Kˣ / (Kˣ)²`), and `M K u`
(`u ∈ Kˣ`) in dimension 3. -/
def ThmMainPairwiseNotIso (K : Type*) [Field K] : Prop :=
  -- Dimension 1 vs. Dimension 2
  IsEmpty (K ≃ₗ⁅K⁆ Dim2.Abelian K) ∧
  IsEmpty (K ≃ₗ⁅K⁆ Dim2.Affine K) ∧
  -- Dimension 1 vs. Dimension 3
  IsEmpty (K ≃ₗ⁅K⁆ Dim3.Abelian K) ∧
  IsEmpty (K ≃ₗ⁅K⁆ Dim3.Heisenberg K) ∧
  IsEmpty (K ≃ₗ⁅K⁆ Dim3.AffinePlusAbelian K) ∧
  IsEmpty (K ≃ₗ⁅K⁆ Dim3.Hyperbolic K) ∧
  (∀ δ : ModSquares K, IsEmpty (K ≃ₗ⁅K⁆ Dim3.LClass K δ)) ∧
  (∀ u : Kˣ, IsEmpty (K ≃ₗ⁅K⁆ Dim3.M K (u : K))) ∧
  -- Dimension 2 vs. Dimension 2
  IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim2.Affine K) ∧
  -- Dimension 2 vs. Dimension 3
  IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim3.Abelian K) ∧
  IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim3.Heisenberg K) ∧
  IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim3.AffinePlusAbelian K) ∧
  IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim3.Hyperbolic K) ∧
  (∀ δ : ModSquares K, IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim3.LClass K δ)) ∧
  (∀ u : Kˣ, IsEmpty (Dim2.Abelian K ≃ₗ⁅K⁆ Dim3.M K (u : K))) ∧
  IsEmpty (Dim2.Affine K ≃ₗ⁅K⁆ Dim3.Abelian K) ∧
  IsEmpty (Dim2.Affine K ≃ₗ⁅K⁆ Dim3.Heisenberg K) ∧
  IsEmpty (Dim2.Affine K ≃ₗ⁅K⁆ Dim3.AffinePlusAbelian K) ∧
  IsEmpty (Dim2.Affine K ≃ₗ⁅K⁆ Dim3.Hyperbolic K) ∧
  (∀ δ : ModSquares K, IsEmpty (Dim2.Affine K ≃ₗ⁅K⁆ Dim3.LClass K δ)) ∧
  (∀ u : Kˣ, IsEmpty (Dim2.Affine K ≃ₗ⁅K⁆ Dim3.M K (u : K))) ∧
  -- Dimension 3 vs. Dimension 3 (including within-family parameter irredundancy)
  Dim3.PairwiseNotIso K

/-- All Lie algebras listed in Theorem 1.1 are pairwise non-isomorphic
(`arXiv:2505.19975v1`, Theorem 1.1, final sentence). -/
theorem thmMainPairwiseNotIso (K : Type*) [Field K] : ThmMainPairwiseNotIso K := by
  have h1 : Module.finrank K K = 1 := Module.finrank_self K
  have h2a : Module.finrank K (Dim2.Abelian K) = 2 := Dim2.Abelian.finrank_eq K
  have h2f : Module.finrank K (Dim2.Affine K) = 2 := Dim2.Affine.finrank_eq
  have h3a : Module.finrank K (Dim3.Abelian K) = 3 := Dim3.Abelian.finrank_eq
  have h3h : Module.finrank K (Dim3.Heisenberg K) = 3 := Dim3.Heisenberg.finrank_eq
  have h3af : Module.finrank K (Dim3.AffinePlusAbelian K) = 3 := Dim3.AffinePlusAbelian.finrank_eq
  have h3hy : Module.finrank K (Dim3.Hyperbolic K) = 3 := Dim3.Hyperbolic.finrank_eq
  exact
    ⟨LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     fun δ ↦ LieEquiv.isEmpty_of_finrank_ne (by rw [h1, Dim3.LClass.finrank_eq]; decide),
     fun u ↦ LieEquiv.isEmpty_of_finrank_ne (by rw [h1, Dim3.M.finrank_eq]; decide),
     ⟨fun e ↦ (Dim2.not_iso (K := K)).false e.symm⟩,
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     fun δ ↦ LieEquiv.isEmpty_of_finrank_ne (by rw [h2a, Dim3.LClass.finrank_eq]; decide),
     fun u ↦ LieEquiv.isEmpty_of_finrank_ne (by rw [h2a, Dim3.M.finrank_eq]; decide),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     LieEquiv.isEmpty_of_finrank_ne (by omega),
     fun δ ↦ LieEquiv.isEmpty_of_finrank_ne (by rw [h2f, Dim3.LClass.finrank_eq]; decide),
     fun u ↦ LieEquiv.isEmpty_of_finrank_ne (by rw [h2f, Dim3.M.finrank_eq]; decide),
     Dim3.pairwiseNotIso K⟩

/-- **Theorem 1.1 of del Barco, Infanti, Rivas, and Schwahn (`arXiv:2505.19975v1`)**:
Complete classification of solvable Lie algebras of dimension `≤ 3` over a field `K`:
(i) if `dim L = 1`, `L ≃ K`;
(ii) if `dim L = 2`, `L ≃ K²` or `L ≃ 𝔞𝔣𝔣(K)`;
(iii) if `dim L = 3`, `L` is isomorphic to one of `K³`, `𝔥𝔢𝔦𝔰₃(K)`, `𝔞𝔣𝔣(K) ⊕ K`, `𝔥𝔶𝔭₃(K)`,
`LClass K δ` for a unique square class `δ ∈ Kˣ / (Kˣ)²`, or `M_u` for a unique unit `u ∈ Kˣ`;
and all Lie algebras listed above are pairwise non-isomorphic (`ThmMainPairwiseNotIso K`). -/
theorem thm_main {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (hs : _root_.LieAlgebra.IsSolvable L) :
    (Module.finrank K L = 1 → Nonempty (L ≃ₗ⁅K⁆ K)) ∧
    (Module.finrank K L = 2 →
      Nonempty (L ≃ₗ⁅K⁆ Dim2.Abelian K) ∨ Nonempty (L ≃ₗ⁅K⁆ Dim2.Affine K)) ∧
    (Module.finrank K L = 3 →
      Nonempty (L ≃ₗ⁅K⁆ Dim3.Abelian K) ∨
      Nonempty (L ≃ₗ⁅K⁆ Dim3.Heisenberg K) ∨
      Nonempty (L ≃ₗ⁅K⁆ Dim3.AffinePlusAbelian K) ∨
      Nonempty (L ≃ₗ⁅K⁆ Dim3.Hyperbolic K) ∨
      (∃! δ : ModSquares K, Nonempty (L ≃ₗ⁅K⁆ Dim3.LClass K δ)) ∨
      (∃! u : Kˣ, Nonempty (L ≃ₗ⁅K⁆ Dim3.M K (u : K)))) ∧
    ThmMainPairwiseNotIso K :=
  ⟨fun h1 ↦ Dim1.classification h1,
   fun h2 ↦ Dim2.classification h2,
   fun h3 ↦ Dim3.classification_modSquares h3 hs,
   thmMainPairwiseNotIso K⟩

/-- **Every 1-dimensional Lie algebra over a field is almost abelian** (`arXiv:2505.19975v1`,
Section 5.4). -/
theorem Dim1.isAlmostAbelian_of_finrank_eq_one {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 1) : LieAlgebra.IsAlmostAbelian K L := by
  obtain ⟨e⟩ := Dim1.classification h
  exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim1.isAlmostAbelian K)

/-- **Every 2-dimensional Lie algebra over a field is almost abelian** (`arXiv:2505.19975v1`,
Section 5.4). -/
theorem Dim2.isAlmostAbelian {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 2) : LieAlgebra.IsAlmostAbelian K L := by
  rcases Dim2.classification h with h1 | h2
  · obtain ⟨e⟩ := h1
    exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim2.Abelian.isAlmostAbelian K)
  · obtain ⟨e⟩ := h2
    exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim2.Affine.isAlmostAbelian K)

/-- **Every 3-dimensional solvable Lie algebra over a field is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4, p. 11). -/
theorem Dim3.isAlmostAbelian {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (h : Module.finrank K L = 3) (hs : _root_.LieAlgebra.IsSolvable L) :
    LieAlgebra.IsAlmostAbelian K L := by
  rcases Dim3.classification h hs with
    h1 | h2 | h3 | h4 | ⟨α, _, ⟨e⟩⟩ | ⟨α, _, ⟨e⟩⟩
  · obtain ⟨e⟩ := h1
    exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim3.Abelian.isAlmostAbelian K)
  · obtain ⟨e⟩ := h2
    exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim3.Heisenberg.isAlmostAbelian K)
  · obtain ⟨e⟩ := h3
    exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim3.AffinePlusAbelian.isAlmostAbelian K)
  · obtain ⟨e⟩ := h4
    exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim3.Hyperbolic.isAlmostAbelian K)
  · exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim3.Family.isAlmostAbelian K α 0)
  · exact LieAlgebra.IsAlmostAbelian.of_lieEquiv e.symm (Dim3.Family.isAlmostAbelian K α 1)

/-- **Every solvable Lie algebra of dimension `1 ≤ dim L ≤ 3` over a field is almost abelian**
(`arXiv:2505.19975v1`, Section 5.4, p. 11). -/
theorem isAlmostAbelian_of_solvable_of_finrank_le_three {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (h1 : 1 ≤ Module.finrank K L) (h3 : Module.finrank K L ≤ 3)
    (hs : _root_.LieAlgebra.IsSolvable L) :
    LieAlgebra.IsAlmostAbelian K L := by
  have hcases :
      Module.finrank K L = 1 ∨ Module.finrank K L = 2 ∨ Module.finrank K L = 3 := by omega
  rcases hcases with hd1 | hd2 | hd3
  · exact Dim1.isAlmostAbelian_of_finrank_eq_one hd1
  · exact Dim2.isAlmostAbelian hd2
  · exact Dim3.isAlmostAbelian hd3 hs

/-! ### 5. Section 2 Dichotomy (Simple vs. Solvable) and `sl(2, K)` Counterexample -/

/-- **No Lie algebra can be both simple and solvable** (`arXiv:2505.19975v1`, Section 2, p. 3). -/
theorem LieAlgebra.not_isSolvable_of_isSimple {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (hsim : _root_.LieAlgebra.IsSimple R L) :
    ¬ _root_.LieAlgebra.IsSolvable L := by
  intro hsol
  rcases hsim.eq_bot_or_eq_top (_root_.LieAlgebra.derivedSeries R L 1) with hbot | htop
  · exact hsim.non_abelian ⟨fun x y ↦ by
      have hmem : ⁅x, y⁆ ∈ _root_.LieAlgebra.derivedSeries R L 1 :=
        LieAlgebra.lie_mem_commutator (K := R) x y
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact hmem⟩
  · obtain ⟨k, hk⟩ := (_root_.LieAlgebra.isSolvable_iff (R := R) (L := L)).mp hsol
    have htop_k : _root_.LieAlgebra.derivedSeries R L k = ⊤ :=
      LieIdeal.derivedSeries_eq_top (R := R) (L := L) k htop
    have hbot_eq_top : (⊥ : LieIdeal R L) = ⊤ := hk.symm.trans htop_k
    exact hsim.non_abelian ⟨fun x y ↦ by
      have hx : x ∈ (⊥ : LieIdeal R L) := hbot_eq_top ▸ trivial
      rw [LieSubmodule.mem_bot] at hx
      rw [hx, zero_lie]⟩

/-- **In dimension at most 3 over an arbitrary field `K`, every Lie algebra is either simple or
solvable** (`arXiv:2505.19975v1`, Section 1 & Section 2, p. 3). -/
theorem isSimple_or_isSolvable_of_finrank_le_three {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] (h : Module.finrank K L ≤ 3) :
    _root_.LieAlgebra.IsSimple K L ∨ _root_.LieAlgebra.IsSolvable L := by
  by_cases hle2 : Module.finrank K L ≤ 2
  · exact Or.inr (isSolvable_of_finrank_le_two hle2)
  · have h3 : Module.finrank K L = 3 := by omega
    by_cases hab : IsLieAbelian L
    · exact Or.inr inferInstance
    · by_cases hI : ∀ I : LieIdeal K L, I = ⊥ ∨ I = ⊤
      · exact Or.inl ⟨hI, hab⟩
      · right
        push Not at hI
        obtain ⟨I, hI_bot, hI_top⟩ := hI
        have hI_sub_bot : I.toSubmodule ≠ ⊥ := fun hb ↦
          hI_bot (SetLike.ext fun x ↦ by
            change x ∈ I.toSubmodule ↔ x ∈ (⊥ : LieIdeal K L).toSubmodule
            rw [hb]; rfl)
        have hI_sub_top : I.toSubmodule ≠ ⊤ := fun ht ↦
          hI_top (SetLike.ext fun x ↦ by
            change x ∈ I.toSubmodule ↔ x ∈ (⊤ : LieIdeal K L).toSubmodule
            rw [ht]; rfl)
        have hI_pos : 0 < Module.finrank K I := by
          by_contra h0
          have h0' : Module.finrank K I.toSubmodule = 0 := by
            change ¬ 0 < Module.finrank K I.toSubmodule at h0
            omega
          exact hI_sub_bot (Submodule.finrank_eq_zero.mp h0')
        have hI_lt : Module.finrank K I < 3 := by
          change Module.finrank K I.toSubmodule < 3
          exact h3 ▸ Submodule.finrank_lt hI_sub_top
        have hQ_le : Module.finrank K (L ⧸ I) ≤ 2 := by
          have hadd := Submodule.finrank_quotient_add_finrank I.toSubmodule
          change Module.finrank K (L ⧸ I.toSubmodule) ≤ 2
          change Module.finrank K I.toSubmodule > 0 at hI_pos
          omega
        have hI_sol : _root_.LieAlgebra.IsSolvable I :=
          isSolvable_of_finrank_le_two (K := K) (by omega)
        have hQ_sol : _root_.LieAlgebra.IsSolvable (L ⧸ I) :=
          isSolvable_of_finrank_le_two (K := K) hQ_le
        exact LieAlgebra.solvable_of_ideal_and_quot_solvable hQ_sol hI_sol

/-- **No simple Lie algebra over a field is almost abelian**: any ideal of a simple Lie algebra is
either `⊥` (forcing `dim L = 1`, which is abelian) or `⊤` (forcing `L` itself to be abelian). -/
theorem LieAlgebra.not_isAlmostAbelian_of_isSimple {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (hsim : _root_.LieAlgebra.IsSimple K L) :
    ¬ LieAlgebra.IsAlmostAbelian K L := by
  rintro ⟨I, hI_ab, hdim⟩
  rcases hsim.eq_bot_or_eq_top I with hbot | htop
  · have hI0 : Module.finrank K I = 0 := by
      subst hbot
      change Module.finrank K (⊥ : Submodule K L) = 0
      exact finrank_bot K L
    have h1 : Module.finrank K L = 1 := by omega
    exact hsim.non_abelian (isLieAbelian_of_finrank_eq_one h1)
  · exact hsim.non_abelian ⟨fun x y ↦ by
      have hx : x ∈ I := htop ▸ trivial
      have hy : y ∈ I := htop ▸ trivial
      have h0 : ⁅(⟨x, hx⟩ : I), (⟨y, hy⟩ : I)⁆ = 0 := hI_ab.trivial _ _
      exact congr_arg Subtype.val h0⟩

/-- The special linear Lie algebra `𝔰𝔩₂(K)` has dimension `3` over any field `K`. -/
theorem slFinTwo_finrank_eq (K : Type*) [Field K] :
    Module.finrank K (LieAlgebra.SpecialLinear.sl (Fin 2) K) = 3 := by
  rw [Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis K), Fintype.card_fin]

/-- Over any field `K` of characteristic `≠ 2`, the 3-dimensional Lie algebra `𝔰𝔩₂(K)` is simple. -/
theorem slFinTwo_isSimple (K : Type*) [Field K] [NeZero (2 : K)] :
    _root_.LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) := by
  let b := TauCeti.slFinTwoBasis K
  let E := b 0
  let F := b 1
  let H := b 2
  have hEF : ⁅E, F⁆ = H := TauCeti.lie_slFinTwoBasis_zero_one K
  have hFE : ⁅F, E⁆ = -H := by rw [← neg_eq_iff_eq_neg, lie_skew, hEF]
  have hHE : ⁅H, E⁆ = (2 : K) • E := TauCeti.lie_slFinTwoBasis_two_zero K
  have hEH : ⁅E, H⁆ = -((2 : K) • E) := by rw [← neg_eq_iff_eq_neg, lie_skew, hHE]
  have hHF : ⁅H, F⁆ = -((2 : K) • F) := TauCeti.lie_slFinTwoBasis_two_one K
  have hFH : ⁅F, H⁆ = (2 : K) • F := by
    rw [← neg_inj, lie_skew, hHF]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h_top_of_H : ∀ I : LieIdeal K (LieAlgebra.SpecialLinear.sl (Fin 2) K), H ∈ I → I = ⊤ := by
    intro I hH
    have hE : E ∈ I := by
      have h2E : (2 : K) • E ∈ I := by
        have hEH_mem : ⁅E, H⁆ ∈ I := I.lie_mem hH
        rw [hEH] at hEH_mem
        simpa using I.neg_mem hEH_mem
      rw [← one_smul K E, ← inv_mul_cancel₀ h2, mul_smul]
      exact I.smul_mem (2 : K)⁻¹ h2E
    have hF : F ∈ I := by
      have h2F : (2 : K) • F ∈ I := by
        rw [← hFH]
        exact I.lie_mem hH
      rw [← one_smul K F, ← inv_mul_cancel₀ h2, mul_smul]
      exact I.smul_mem (2 : K)⁻¹ h2F
    rw [eq_top_iff]
    intro y _
    have hy : y = b.repr y 0 • E + b.repr y 1 • F + b.repr y 2 • H := by
      have hsum := (b.sum_repr y).symm
      rw [Fin.sum_univ_three] at hsum
      exact hsum
    rw [hy]
    exact I.add_mem (I.add_mem (I.smul_mem _ hE) (I.smul_mem _ hF)) (I.smul_mem _ hH)
  refine ⟨fun I ↦ ?_, fun hab ↦ ?_⟩
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hbot (SetLike.ext fun x ↦
          ⟨fun hx ↦ by rw [LieSubmodule.mem_bot]; exact hall x hx,
           fun hx ↦ by rw [LieSubmodule.mem_bot] at hx; exact hx ▸ I.zero_mem⟩)
      obtain ⟨x, hxI, hx0⟩ := hne
      set a := b.repr x 0
      set c := b.repr x 1
      set d := b.repr x 2
      have hx : x = a • E + c • F + d • H := by
        have hsum := (b.sum_repr x).symm
        rw [Fin.sum_univ_three] at hsum
        exact hsum
      by_cases hc : c ≠ 0
      · have hE2x : ⁅E, ⁅E, x⁆⁆ = -((2 * c) • E) := by
          have hEx : ⁅E, x⁆ = c • H + d • -((2 : K) • E) := by
            rw [hx, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_self, smul_zero, zero_add,
              hEF, hEH]
          rw [hEx, lie_add, lie_smul, lie_smul, hEH, lie_neg, lie_smul, lie_self, smul_zero,
            neg_zero, smul_zero, add_zero, smul_neg, smul_smul, mul_comm c 2]
        have hmem : -((2 * c) • E) ∈ I := hE2x ▸ I.lie_mem (I.lie_mem hxI)
        have hE : E ∈ I := by
          have h2c : (2 * c : K) ≠ 0 := mul_ne_zero h2 hc
          have hpos : (2 * c) • E ∈ I := by simpa using I.neg_mem hmem
          rw [← one_smul K E, ← inv_mul_cancel₀ h2c, mul_smul]
          exact I.smul_mem (2 * c : K)⁻¹ hpos
        have hH : H ∈ I := by
          have hFE_mem : ⁅F, E⁆ ∈ I := I.lie_mem hE
          rw [hFE] at hFE_mem
          simpa using I.neg_mem hFE_mem
        exact h_top_of_H I hH
      · push Not at hc
        by_cases ha : a ≠ 0
        · have hF2x : ⁅F, ⁅F, x⁆⁆ = -((2 * a) • F) := by
            have hFx : ⁅F, x⁆ = a • (-H) + d • ((2 : K) • F) := by
              rw [hx, hc, zero_smul, add_zero, lie_add, lie_smul, lie_smul, hFE, hFH]
            rw [hFx, lie_add, lie_smul, lie_smul, lie_neg, hFH, lie_smul, lie_self, smul_zero,
              smul_zero, add_zero, smul_neg, smul_smul, mul_comm a 2]
          have hmem : -((2 * a) • F) ∈ I := hF2x ▸ I.lie_mem (I.lie_mem hxI)
          have hF : F ∈ I := by
            have h2a : (2 * a : K) ≠ 0 := mul_ne_zero h2 ha
            have hpos : (2 * a) • F ∈ I := by simpa using I.neg_mem hmem
            rw [← one_smul K F, ← inv_mul_cancel₀ h2a, mul_smul]
            exact I.smul_mem (2 * a : K)⁻¹ hpos
          have hH : H ∈ I := by
            rw [← hEF]
            exact I.lie_mem hF
          exact h_top_of_H I hH
        · push Not at ha
          have hxd : x = d • H := by simp [hx, ha, hc]
          have hd : d ≠ 0 := fun hd0 ↦ hx0 (by simp [hxd, hd0])
          have hH : H ∈ I := by
            have hmem : d • H ∈ I := hxd ▸ hxI
            rw [← one_smul K H, ← inv_mul_cancel₀ hd, mul_smul]
            exact I.smul_mem d⁻¹ hmem
          exact h_top_of_H I hH
  · have hH0 : H = 0 := hEF ▸ hab.trivial E F
    exact b.ne_zero 2 hH0

/-- Over any field `K` of characteristic `≠ 2`, `𝔰𝔩₂(K)` is not almost abelian. -/
theorem slFinTwo_not_isAlmostAbelian (K : Type*) [Field K] [NeZero (2 : K)] :
    ¬ LieAlgebra.IsAlmostAbelian K (LieAlgebra.SpecialLinear.sl (Fin 2) K) :=
  LieAlgebra.not_isAlmostAbelian_of_isSimple (slFinTwo_isSimple K)

/-- Concrete rational witness (`K = ℚ`): `𝔰𝔩₂(ℚ)` is a 3-dimensional Lie algebra over `ℚ` that is
not almost abelian, refuting the literal prose omission of "solvable" at Section 5.4
(`arXiv:2505.19975v1`, `arxiv.tex:795`). -/
theorem rat_slFinTwo_finrank_three_and_not_isAlmostAbelian :
    Module.finrank ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) = 3 ∧
      ¬ LieAlgebra.IsAlmostAbelian ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
  ⟨slFinTwo_finrank_eq ℚ, slFinTwo_not_isAlmostAbelian ℚ⟩

/-- **Explicit disproof of the literal Section 5.4 (`arxiv.tex:795`) prose statement that every
3-dimensional Lie algebra over a field is almost abelian** (omitting the standing hypothesis that
`L` is solvable, which holds in `Dim3.isAlmostAbelian`). -/
theorem not_forall_finrank_three_isAlmostAbelian :
    ¬ ∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L],
      Module.finrank K L = 3 → LieAlgebra.IsAlmostAbelian K L := by
  intro hall
  exact (slFinTwo_not_isAlmostAbelian ℚ)
    (hall ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) (slFinTwo_finrank_eq ℚ))

end Papers.arxiv_2505_19975
