module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur, "Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras",
arXiv:2511.21026 (2025-11-26), https://arxiv.org/abs/2511.21026v1. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.HomAlgebra.Malcev
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2511_21026.Preliminaries
public import TauCeti.Analysis.Semigroups.Group.ComplexLinear

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Hom--Banach--Malcev Algebras, Semigroups, Almost Periodic Subalgebras, and Cyclic Defects

Formalization of Section 3 and Proposition 6.2 of Marwa Ennaceur, *"Spectral Theory and Almost
Periodic Structures in Hom--Lie Banach Algebras"* (`arXiv:2511.21026`, 2025-11-26), on canonical
complex Banach--Malcev (`NormedMalcevRing`, `NormedMalcevAlgebra` from `Preliminaries`) and
`HomBanachBracketAlgebra` carriers:

1. **Twisted Banach--Malcev bracket algebras and continuity (§3, Def. 3.1, Lem. 3.2, Thm. 3.3)**:
   `HomBanachBracketAlgebra.ofMalcevAlgebra`, norm bounds `norm_ofMalcevAlgebra_bracketCLM_apply_le`
   and `norm_ofMalcevAlgebra_bracketCLM_le`, and `isHomMalcev_ofMalcevAlgebra_of_map_bracket`.
2. **Strongly continuous semigroups and isometric automorphisms (§3, Thm. 3.5, Prop. 3.6)**:
   `isHomMalcev_ofMalcevAlgebra_semigroup`, `continuous_ofMalcevAlgebra_semigroup_bracketCLM`,
   `isHomMalcev_ofMalcevAlgebra_of_isometry`, and `norm_ofMalcevAlgebra_bracketCLM_of_isometry`.
3. **Almost periodic elements and closed invariant subalgebras (§3, Thm. 3.7; §6, Prop. 6.2)**:
   `discreteAlmostPeriodicSubmodule`, `exists_opNorm_zpow_le_of_isCompact_orbit`,
   `ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic`, `almostPeriodicSubtypeHom_of_almostPeriodic`,
   and `discreteAlmostPeriodicSubmodule_eq_top`.
4. **Non-morphic cyclic-defect criterion and matrix witnesses (§3, Thm. 3.8, Ex. 3.9)**:
   `isHomMalcev_ofMalcevAlgebra_iff_of_cyclic`, `isHomLie_ofMalcevAlgebra_of_cyclic_of_jacobi`,
   `isHomMalcev_ofBanachAlgebra_of_cyclic`, `complexMatrixTraceTwist`, and
   `homBanachMalcev_unitary_witness`.

## Source correspondence (`main.tex`)

- §3 Def. 3.1 (ll. 272–290): `HomBanachBracketAlgebra.ofMalcevAlgebra`.
- §3 Lem. 3.2 (`\label{lem:continuity}`, ll. 292–304): `norm_ofMalcevAlgebra_bracketCLM_apply_le`,
  `norm_ofMalcevAlgebra_bracketCLM_le`.
- §3 Thm. 3.3 (`\label{thm:HM-identity}`, ll. 306–331):
  `isHomMalcev_ofMalcevAlgebra_of_map_bracket`.
- §3 Thm. 3.5 (`\label{thm:semigroup}`, ll. 419–424): `isHomMalcev_ofMalcevAlgebra_semigroup`,
  `continuous_ofMalcevAlgebra_semigroup_bracketCLM`.
- §3 Prop. 3.6 (`\label{prop:isometry}`, ll. 426–431): `isHomMalcev_ofMalcevAlgebra_of_isometry`,
  `norm_ofMalcevAlgebra_bracketCLM_of_isometry`, `homBanachMalcev_unitary_witness`.
- §3 Thm. 3.7 (`\label{thm:almostperiodic}`, ll. 433–446) & §6 Prop. 6.2 (`\label{prop:subalgebra}`,
  ll. 899–912): `discreteAlmostPeriodicSubmodule`, `exists_opNorm_zpow_le_of_isCompact_orbit`,
  `ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic`, `almostPeriodicSubtypeHom_of_almostPeriodic`,
  `discreteAlmostPeriodicSubmodule_eq_top`.
- §3 Thm. 3.8 (`\label{thm:non-morphism-HM}`, ll. 450–578):
  `isHomMalcev_ofMalcevAlgebra_iff_of_cyclic`, `isHomLie_ofMalcevAlgebra_of_cyclic_of_jacobi`,
  `isHomMalcev_ofBanachAlgebra_of_cyclic`.
- §3 Ex. 3.9 (ll. 580–590): `complexMatrixTraceTwist`,
  `isHomMalcev_ofMalcevAlgebra_complexMatrixTraceTwist`.

## Formalization notes

- Theorem 3.8 states that vanishing cyclic morphism defect alone implies the Hom--Malcev identity
  for a general Banach--Malcev algebra. In general, vanishing cyclic defect reduces the Hom--Malcev
  identity to `isHomMalcev_ofMalcevAlgebra_iff_of_cyclic`, which holds unconditionally when
  `malcevJacobian = 0` (`isHomLie_ofMalcevAlgebra_of_cyclic_of_jacobi`) and fails on
  `SagleMalcev4 ℂ` (`Papers/arxiv_2511_21026/Counterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2511_21026

noncomputable section

open scoped NNReal

/-! ### 1. Twisted Banach--Malcev Bracket Algebras and Continuity (Def. 3.1, Lem. 3.2, Thm. 3.3) -/

namespace HomBanachBracketAlgebra

section FromMalcevAlgebra

variable (M : Type*) [NormedMalcevRing M] [NormedMalcevAlgebra ℂ M] [CompleteSpace M]

/-- Canonical twisted bracket algebra `[x, y]_α = α ⁅x, y⁆` on a complex Banach--Malcev
algebra `M` with bounded Malcev bracket and bounded twist `α : M →L[ℂ] M` (Definition 3.1). -/
def ofMalcevAlgebra (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    HomBanachBracketAlgebra M where
  twistCLM := α
  bracketCLM :=
    LinearMap.mkContinuous₂
      ((HomBracketAlgebra.ofMalcevAlgebra ℂ M).twistBy α.toLinearMap).bracket
      (h_bound.choose * ‖α‖) fun x y ↦ by
        change ‖α ⁅x, y⁆‖ ≤ h_bound.choose * ‖α‖ * ‖x‖ * ‖y‖
        exact ((α.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (h_bound.choose_spec.2 x y) (norm_nonneg α))).trans_eq
          (by ring)
  bracket_self x := by change α ⁅x, x⁆ = 0; simp

@[simp, grind =] theorem ofMalcevAlgebra_twistCLM (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    (ofMalcevAlgebra M α h_bound).twistCLM = α := rfl

@[simp, grind =] theorem ofMalcevAlgebra_bracketCLM (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) (x y : M) :
    (ofMalcevAlgebra M α h_bound).bracketCLM x y = α ⁅x, y⁆ := rfl

/-- Underlying `HomBracketAlgebra` of `ofMalcevAlgebra M α h_bound` (Definition 3.1). -/
@[simp, grind =] theorem ofMalcevAlgebra_toHomBracketAlgebra (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    (ofMalcevAlgebra M α h_bound).toHomBracketAlgebra =
      (HomBracketAlgebra.ofMalcevAlgebra ℂ M).twistBy α.toLinearMap := by
  ext x y <;> rfl

/-- Pointwise norm bound `‖[x, y]_α‖ ≤ C * ‖α‖ * ‖x‖ * ‖y‖` (Lemma 3.2). -/
theorem norm_ofMalcevAlgebra_bracketCLM_apply_le (α : M →L[ℂ] M)
    (h_bound : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C' * ‖x‖ * ‖y‖)
    {C : ℝ} (hC : ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) (x y : M) :
    ‖(ofMalcevAlgebra M α h_bound).bracketCLM x y‖ ≤ C * ‖α‖ * ‖x‖ * ‖y‖ := by
  rw [ofMalcevAlgebra_bracketCLM]
  exact ((α.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x y) (norm_nonneg α))).trans_eq
    (by ring)

/-- Operator-norm bound `‖(ofMalcevAlgebra M α h_bound).bracketCLM‖ ≤ C * ‖α‖` (Lemma 3.2). -/
theorem norm_ofMalcevAlgebra_bracketCLM_le (α : M →L[ℂ] M)
    (h_bound : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C' * ‖x‖ * ‖y‖)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    ‖(ofMalcevAlgebra M α h_bound).bracketCLM‖ ≤ C * ‖α‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₀ (norm_nonneg α)) fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (norm_ofMalcevAlgebra_bracketCLM_apply_le M α h_bound hC x)

/-- **Theorem 3.3**: if `α : M →L[ℂ] M` is a bounded complex-linear
Malcev algebra morphism, then `ofMalcevAlgebra M α h_bound` satisfies `IsHomMalcev`. -/
theorem isHomMalcev_ofMalcevAlgebra_of_map_bracket (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hα : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆) :
    (ofMalcevAlgebra M α h_bound).toHomBracketAlgebra.IsHomMalcev := by
  rw [ofMalcevAlgebra_toHomBracketAlgebra]
  exact HomBracketAlgebra.IsHomMalcev.twistBy_of_map_bracket α.toLinearMap hα fun _ ↦ rfl

/-! ### 2. Strongly Continuous Semigroups and Isometric Morphisms (Thm. 3.5, Prop. 3.6) -/

/-- **Theorem 3.5 (`\label{thm:semigroup}`, Hom--Malcev identity)**: for a strongly continuous
semigroup `α` of bounded complex-linear Malcev morphisms on `M`,
  each `t : ℝ≥0` yields `IsHomMalcev`. -/
theorem isHomMalcev_ofMalcevAlgebra_semigroup
    (α : TauCeti.Semigroups.StronglyContinuousSemigroup M) (hα : α.IsComplexLinear)
    (hmor : ∀ (t : ℝ≥0) (x y : M), α t ⁅x, y⁆ = ⁅α t x, α t y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) (t : ℝ≥0) :
    (ofMalcevAlgebra M (α.complexLinearOperator hα t) h_bound).toHomBracketAlgebra.IsHomMalcev :=
  isHomMalcev_ofMalcevAlgebra_of_map_bracket M (α.complexLinearOperator hα t) h_bound fun x y ↦ by
    simpa only [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply] using
      hmor t x y

/-- **Theorem 3.5 (`\label{thm:semigroup}`, strong continuity)**: for a strongly continuous
semigroup `α` of bounded complex-linear operators on `M`, `t ↦ [x, y]_t` is norm continuous. -/
theorem continuous_ofMalcevAlgebra_semigroup_bracketCLM
    (α : TauCeti.Semigroups.StronglyContinuousSemigroup M) (hα : α.IsComplexLinear)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) (x y : M) :
    Continuous fun t : ℝ≥0 ↦
      (ofMalcevAlgebra M (α.complexLinearOperator hα t) h_bound).bracketCLM x y := by
  have heq :
      (fun t : ℝ≥0 ↦ (ofMalcevAlgebra M (α.complexLinearOperator hα t) h_bound).bracketCLM x y) =
      fun t : ℝ≥0 ↦ α.realOperator t ⁅x, y⁆ := by
    ext t; simp [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply]
  rw [heq]
  exact (α.continuous_realOperator_apply ⁅x, y⁆).comp continuous_subtype_val

/-- **Proposition 3.6 (`\label{prop:isometry}`, Hom--Malcev identity)**: if `α : M →L[ℂ] M` is a
bounded Malcev morphism, then `ofMalcevAlgebra M α h_bound` satisfies `IsHomMalcev`. -/
theorem isHomMalcev_ofMalcevAlgebra_of_isometry (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hα : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆) :
    (ofMalcevAlgebra M α h_bound).toHomBracketAlgebra.IsHomMalcev :=
  isHomMalcev_ofMalcevAlgebra_of_map_bracket M α h_bound hα

/-- **Proposition 3.6 (`\label{prop:isometry}`, norm preservation)**: for an isometric twisting
operator `α : M →L[ℂ] M`, `‖[x, y]_α‖ = ‖⁅x, y⁆‖` for all `x, y : M`. -/
theorem norm_ofMalcevAlgebra_bracketCLM_of_isometry (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hiso : Isometry α) (x y : M) :
    ‖(ofMalcevAlgebra M α h_bound).bracketCLM x y‖ = ‖⁅x, y⁆‖ := by
  rw [ofMalcevAlgebra_bracketCLM, ← dist_zero_right, ← map_zero α, hiso.dist_eq, dist_zero_right]

/-- **Proposition 3.6 (`\label{prop:isometry}`, combined)**: for an isometric Malcev morphism
`α : M →L[ℂ] M`, `(M, [·, ·]_α, α)` is a Hom--Banach--Malcev algebra preserving bracket norms. -/
theorem isHomMalcev_and_norm_ofMalcevAlgebra_of_isometry (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hiso : Isometry α) (hα : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆) :
    (ofMalcevAlgebra M α h_bound).toHomBracketAlgebra.IsHomMalcev ∧
      ∀ x y : M, ‖(ofMalcevAlgebra M α h_bound).bracketCLM x y‖ = ‖⁅x, y⁆‖ :=
  ⟨isHomMalcev_ofMalcevAlgebra_of_map_bracket M α h_bound hα,
    norm_ofMalcevAlgebra_bracketCLM_of_isometry M α h_bound hiso⟩

end FromMalcevAlgebra

end HomBanachBracketAlgebra

/-! ### 3. Almost Periodic Elements and Closed Subalgebras (Thm. 3.7, Prop. 6.2) -/

section AlmostPeriodic

section SubmoduleDefs

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

private theorem zpow_apply_add_one (α : M ≃L[ℂ] M) (n : ℤ) (x : M) :
    (α ^ n : M ≃L[ℂ] M) (α x) = (α ^ (n + 1) : M ≃L[ℂ] M) x := by
  rw [zpow_add, zpow_one]; rfl

private theorem zpow_apply_sub_one (α : M ≃L[ℂ] M) (n : ℤ) (x : M) :
    (α ^ n : M ≃L[ℂ] M) (α.symm x) = (α ^ (n - 1) : M ≃L[ℂ] M) x := by
  rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; rfl

/-- The complex submodule `M_ap` of elements `x : M` whose `ℤ`-orbit
`Set.range (fun n : ℤ ↦ (α ^ n) x)` has compact closure under `α : M ≃L[ℂ] M`. -/
def discreteAlmostPeriodicSubmodule (α : M ≃L[ℂ] M) : Submodule ℂ M where
  carrier := {x : M | IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x))}
  zero_mem' := (isCompact_singleton (x := (0 : M))).of_isClosed_subset isClosed_closure
    (closure_minimal (by rintro _ ⟨n, rfl⟩; simp only [map_zero, Set.mem_singleton_iff])
      isClosed_singleton)
  add_mem' {x y} hx hy := by
    have hK : IsCompact (((closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)) ×ˢ
        (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) y))).image
        fun p : M × M ↦ p.1 + p.2) := (hx.prod hy).image continuous_add
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal (by
      rintro _ ⟨n, rfl⟩
      exact ⟨((α ^ n : M ≃L[ℂ] M) x, (α ^ n : M ≃L[ℂ] M) y),
        ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩⟩, by simp⟩) hK.isClosed)
  smul_mem' c {x} hx := by
    have hK : IsCompact ((closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)).image
        fun u : M ↦ c • u) := hx.image (continuous_const_smul c)
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal (by
      rintro _ ⟨n, rfl⟩
      exact ⟨(α ^ n : M ≃L[ℂ] M) x, subset_closure ⟨n, rfl⟩, by simp⟩) hK.isClosed)

/-- Membership criterion for `discreteAlmostPeriodicSubmodule`. -/
@[simp, grind =] theorem mem_discreteAlmostPeriodicSubmodule_iff (α : M ≃L[ℂ] M) (x : M) :
    x ∈ discreteAlmostPeriodicSubmodule α ↔
      IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)) := Iff.rfl

/-- `discreteAlmostPeriodicSubmodule α` is invariant under `α`. -/
theorem map_mem_discreteAlmostPeriodicSubmodule (α : M ≃L[ℂ] M)
    {x : M} (hx : x ∈ discreteAlmostPeriodicSubmodule α) :
    α x ∈ discreteAlmostPeriodicSubmodule α := by
  rw [mem_discreteAlmostPeriodicSubmodule_iff] at hx ⊢
  exact hx.of_isClosed_subset isClosed_closure
    (closure_mono <| by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, (zpow_apply_add_one α n x).symm⟩)

/-- `discreteAlmostPeriodicSubmodule α` is invariant under `α.symm`. -/
theorem symm_map_mem_discreteAlmostPeriodicSubmodule (α : M ≃L[ℂ] M)
    {x : M} (hx : x ∈ discreteAlmostPeriodicSubmodule α) :
    α.symm x ∈ discreteAlmostPeriodicSubmodule α := by
  rw [mem_discreteAlmostPeriodicSubmodule_iff] at hx ⊢
  exact hx.of_isClosed_subset isClosed_closure
    (closure_mono <| by rintro _ ⟨n, rfl⟩; exact ⟨n - 1, (zpow_apply_sub_one α n x).symm⟩)

/-- **Theorem 3.7 (`\label{thm:almostperiodic}`, full space)**: if every `x : M` has relatively
compact `ℤ`-orbit under `α`, then `discreteAlmostPeriodicSubmodule α = ⊤`. -/
theorem discreteAlmostPeriodicSubmodule_eq_top (α : M ≃L[ℂ] M)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x))) :
    discreteAlmostPeriodicSubmodule α = ⊤ :=
  Submodule.eq_top_iff'.mpr hap

end SubmoduleDefs

/-- `discreteAlmostPeriodicSubmodule α` is norm-closed in a Banach space `M` when the
integer iterates of `α` are uniformly bounded. -/
theorem isClosed_discreteAlmostPeriodicSubmodule {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] [CompleteSpace M] (α : M ≃L[ℂ] M)
    (h_pb : ∃ B : ℝ, ∀ n : ℤ, ‖(α ^ n : M ≃L[ℂ] M).toContinuousLinearMap‖ ≤ B) :
    IsClosed (discreteAlmostPeriodicSubmodule α : Set M) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  rw [SetLike.mem_coe, mem_discreteAlmostPeriodicSubmodule_iff,
    isCompact_iff_totallyBounded_isComplete]
  refine ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  rcases h_pb with ⟨B, hB⟩
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hB'_le : ∀ n : ℤ, ‖(α ^ n : M ≃L[ℂ] M).toContinuousLinearMap‖ ≤ B' := fun n ↦
    (hB n).trans (le_max_left B 1)
  intro ε hε
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / (2 * B')) (by positivity)
  rw [SetLike.mem_coe, mem_discreteAlmostPeriodicSubmodule_iff] at hyS
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    (hyS.totallyBounded.subset subset_closure) (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩; rintro _ ⟨n, rfl⟩
  have hyn := ht_cov ⟨n, rfl⟩; rw [Set.mem_iUnion₂] at hyn ⊢; rcases hyn with ⟨z, hzt, hyz⟩
  refine ⟨z, hzt, (dist_triangle _ ((α ^ n : M ≃L[ℂ] M) y) z).trans_lt ?_⟩
  have hstep : dist ((α ^ n : M ≃L[ℂ] M) x) ((α ^ n : M ≃L[ℂ] M) y) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]; rw [dist_eq_norm] at hxy
    calc ‖(α ^ n : M ≃L[ℂ] M) (x - y)‖
        ≤ ‖(α ^ n : M ≃L[ℂ] M).toContinuousLinearMap‖ * ‖x - y‖ :=
          (α ^ n : M ≃L[ℂ] M).toContinuousLinearMap.le_opNorm _
      _ ≤ B' * ‖x - y‖ := mul_le_mul_of_nonneg_right (hB'_le n) (norm_nonneg _)
      _ < B' * (ε / (2 * B')) := mul_lt_mul_of_pos_left hxy hB'_pos
      _ = ε / 2 := by field_simp
  linarith [Metric.mem_ball.mp hyz]

/-- Uniform power boundedness of `α : M ≃L[ℂ] M` on a Banach space `M` when every `ℤ`-orbit has
compact closure, by the Uniform Boundedness Principle (`banach_steinhaus`). -/
theorem exists_opNorm_zpow_le_of_isCompact_orbit {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] [CompleteSpace M] (α : M ≃L[ℂ] M)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x))) :
    ∃ B : ℝ, ∀ n : ℤ, ‖(α ^ n : M ≃L[ℂ] M).toContinuousLinearMap‖ ≤ B :=
  banach_steinhaus fun x ↦ by
    obtain ⟨C, hC⟩ := (hap x).isBounded.exists_norm_le
    exact ⟨C, fun n ↦ hC _ (subset_closure ⟨n, rfl⟩)⟩

/-- `discreteAlmostPeriodicSubmodule α` is norm-closed in a Banach space `M` whenever every
`ℤ`-orbit has compact closure (Theorem 3.7). -/
theorem isClosed_discreteAlmostPeriodicSubmodule_of_almostPeriodic {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] (α : M ≃L[ℂ] M)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x))) :
    IsClosed (discreteAlmostPeriodicSubmodule α : Set M) :=
  isClosed_discreteAlmostPeriodicSubmodule α (exists_opNorm_zpow_le_of_isCompact_orbit α hap)

section MalcevInvariance

variable (M : Type*) [NormedMalcevRing M] [NormedMalcevAlgebra ℂ M]

private theorem zpow_map_bracket (α : M ≃L[ℂ] M) (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (n : ℤ) (x y : M) :
    (α ^ n : M ≃L[ℂ] M) ⁅x, y⁆ = ⁅(α ^ n : M ≃L[ℂ] M) x, (α ^ n : M ≃L[ℂ] M) y⁆ := by
  have hnat : ∀ (k : ℕ) (u v : M),
      (α ^ k : M ≃L[ℂ] M) ⁅u, v⁆ = ⁅(α ^ k : M ≃L[ℂ] M) u, (α ^ k : M ≃L[ℂ] M) v⁆ := fun k u v ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; exact (congrArg α ih).trans (hmor _ _)
  cases n with
  | ofNat k => exact hnat k x y
  | negSucc k =>
    simp only [zpow_negSucc]
    have hinv : ∀ e : M ≃L[ℂ] M, e⁻¹ = e.symm := fun _ ↦ rfl
    rw [hinv]; apply (α ^ (k + 1) : M ≃L[ℂ] M).injective
    rw [(α ^ (k + 1) : M ≃L[ℂ] M).apply_symm_apply, hnat,
      (α ^ (k + 1) : M ≃L[ℂ] M).apply_symm_apply, (α ^ (k + 1) : M ≃L[ℂ] M).apply_symm_apply]

/-- `discreteAlmostPeriodicSubmodule α` is closed under `⁅·, ·⁆` (Thm. 3.7, Prop. 6.2). -/
theorem bracket_mem_discreteAlmostPeriodicSubmodule (α : M ≃L[ℂ] M)
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    {x y : M} (hx : x ∈ discreteAlmostPeriodicSubmodule α)
    (hy : y ∈ discreteAlmostPeriodicSubmodule α) :
    ⁅x, y⁆ ∈ discreteAlmostPeriodicSubmodule α := by
  rw [mem_discreteAlmostPeriodicSubmodule_iff] at hx hy ⊢
  let brCLM : M →L[ℂ] M →L[ℂ] M := LinearMap.mkContinuous₂
    (HomBracketAlgebra.ofMalcevAlgebra ℂ M).bracket h_bound.choose
    fun u v ↦ h_bound.choose_spec.2 u v
  have hK : IsCompact (((closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)) ×ˢ
      (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) y))).image
      fun p : M × M ↦ ⁅p.1, p.2⁆) := (hx.prod hy).image brCLM.isBoundedBilinearMap.continuous
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal (by
    rintro _ ⟨n, rfl⟩
    exact ⟨((α ^ n : M ≃L[ℂ] M) x, (α ^ n : M ≃L[ℂ] M) y),
      ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩⟩,
      (zpow_map_bracket M α hmor n x y).symm⟩) hK.isClosed)

variable [CompleteSpace M]

/-- `discreteAlmostPeriodicSubmodule α` is closed under `[x, y]_α = α ⁅x, y⁆` (Prop. 6.2). -/
theorem twistedBracket_mem_discreteAlmostPeriodicSubmodule (α : M ≃L[ℂ] M)
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    {x y : M} (hx : x ∈ discreteAlmostPeriodicSubmodule α)
    (hy : y ∈ discreteAlmostPeriodicSubmodule α) :
    (HomBanachBracketAlgebra.ofMalcevAlgebra M α.toContinuousLinearMap h_bound).bracketCLM x y ∈
      discreteAlmostPeriodicSubmodule α :=
  map_mem_discreteAlmostPeriodicSubmodule α
    (bracket_mem_discreteAlmostPeriodicSubmodule M α hmor h_bound hx hy)

/-- **Proposition 6.2**: restriction of `ofMalcevAlgebra` to
`discreteAlmostPeriodicSubmodule α` under power boundedness `h_pb`. -/
def HomBanachBracketAlgebra.ofMalcevAlgebraAlmostPeriodic (α : M ≃L[ℂ] M)
    (h_pb : ∃ B : ℝ, ∀ n : ℤ, ‖(α ^ n : M ≃L[ℂ] M).toContinuousLinearMap‖ ≤ B)
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    @HomBanachBracketAlgebra (discreteAlmostPeriodicSubmodule α) _ _
      (isClosed_discreteAlmostPeriodicSubmodule α h_pb).completeSpace_coe :=
  @HomBanachBracketAlgebra.restrict M _ _ _
    (HomBanachBracketAlgebra.ofMalcevAlgebra M α.toContinuousLinearMap h_bound)
    (discreteAlmostPeriodicSubmodule α)
    (isClosed_discreteAlmostPeriodicSubmodule α h_pb).completeSpace_coe
    (fun _ hx ↦ map_mem_discreteAlmostPeriodicSubmodule α hx)
    (fun _ hx _ hy ↦ twistedBracket_mem_discreteAlmostPeriodicSubmodule M α hmor h_bound hx hy)

/-- Under `h_pb`, `ofMalcevAlgebraAlmostPeriodic` satisfies `IsHomMalcev`. -/
theorem HomBanachBracketAlgebra.isHomMalcev_ofMalcevAlgebraAlmostPeriodic (α : M ≃L[ℂ] M)
    (h_pb : ∃ B : ℝ, ∀ n : ℤ, ‖(α ^ n : M ≃L[ℂ] M).toContinuousLinearMap‖ ≤ B)
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    (@HomBanachBracketAlgebra.toHomBracketAlgebra (discreteAlmostPeriodicSubmodule α) _ _
      (isClosed_discreteAlmostPeriodicSubmodule α h_pb).completeSpace_coe
      (HomBanachBracketAlgebra.ofMalcevAlgebraAlmostPeriodic M α h_pb hmor h_bound)).IsHomMalcev :=
  @HomBanachBracketAlgebra.instIsHomMalcevRestrict M _ _ _
    (HomBanachBracketAlgebra.ofMalcevAlgebra M α.toContinuousLinearMap h_bound)
    (HomBanachBracketAlgebra.isHomMalcev_ofMalcevAlgebra_of_map_bracket M
      α.toContinuousLinearMap h_bound hmor)
    (discreteAlmostPeriodicSubmodule α)
    (isClosed_discreteAlmostPeriodicSubmodule α h_pb).completeSpace_coe
    (fun _ hx ↦ map_mem_discreteAlmostPeriodicSubmodule α hx)
    (fun _ hx _ hy ↦ twistedBracket_mem_discreteAlmostPeriodicSubmodule M α hmor h_bound hx hy)

/-- **Proposition 6.2**: restriction of `ofMalcevAlgebra` to
`discreteAlmostPeriodicSubmodule α` under `hap` alone (via Banach--Steinhaus). -/
def HomBanachBracketAlgebra.ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic (α : M ≃L[ℂ] M)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)))
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    @HomBanachBracketAlgebra (discreteAlmostPeriodicSubmodule α) _ _
      (isClosed_discreteAlmostPeriodicSubmodule_of_almostPeriodic α hap).completeSpace_coe :=
  HomBanachBracketAlgebra.ofMalcevAlgebraAlmostPeriodic M α
    (exists_opNorm_zpow_le_of_isCompact_orbit α hap) hmor h_bound

/-- Under `hap`, `ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic` satisfies `IsHomMalcev`. -/
theorem HomBanachBracketAlgebra.isHomMalcev_ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic
    (α : M ≃L[ℂ] M)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)))
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    (@HomBanachBracketAlgebra.toHomBracketAlgebra (discreteAlmostPeriodicSubmodule α) _ _
      (isClosed_discreteAlmostPeriodicSubmodule_of_almostPeriodic α hap).completeSpace_coe
      (HomBanachBracketAlgebra.ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic
        M α hap hmor h_bound)).IsHomMalcev :=
  HomBanachBracketAlgebra.isHomMalcev_ofMalcevAlgebraAlmostPeriodic M α
    (exists_opNorm_zpow_le_of_isCompact_orbit α hap) hmor h_bound

/-- Canonical inclusion `HomBanachBracketHom` from `ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic`
into `ofMalcevAlgebra M α.toContinuousLinearMap h_bound` (`main.tex:893-897`). -/
def HomBanachBracketAlgebra.almostPeriodicSubtypeHom_of_almostPeriodic (α : M ≃L[ℂ] M)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)))
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖) :
    @HomBanachBracketHom (discreteAlmostPeriodicSubmodule α) _ _
      (isClosed_discreteAlmostPeriodicSubmodule_of_almostPeriodic α hap).completeSpace_coe M _ _ _
      (HomBanachBracketAlgebra.ofMalcevAlgebraAlmostPeriodic_of_almostPeriodic M α hap hmor h_bound)
      (HomBanachBracketAlgebra.ofMalcevAlgebra M α.toContinuousLinearMap h_bound) :=
  @HomBanachBracketAlgebra.subtypeHom M _ _ _
    (HomBanachBracketAlgebra.ofMalcevAlgebra M α.toContinuousLinearMap h_bound)
    (discreteAlmostPeriodicSubmodule α)
    (isClosed_discreteAlmostPeriodicSubmodule_of_almostPeriodic α hap).completeSpace_coe
    (fun _ hx ↦ map_mem_discreteAlmostPeriodicSubmodule α hx)
    (fun _ hx _ hy ↦ twistedBracket_mem_discreteAlmostPeriodicSubmodule M α hmor h_bound hx hy)

theorem HomBanachBracketAlgebra.almostPeriodicSubtypeHom_of_almostPeriodic_apply (α : M ≃L[ℂ] M)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x)))
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (x : discreteAlmostPeriodicSubmodule α) :
    HomBanachBracketAlgebra.almostPeriodicSubtypeHom_of_almostPeriodic M α hap hmor h_bound x = x :=
  rfl

/-- **Theorem 3.7**: for an almost periodic bounded complex-linear
Malcev automorphism `α`, `discreteAlmostPeriodicSubmodule α = ⊤` and `IsHomMalcev` holds. -/
theorem HomBanachBracketAlgebra.isHomMalcev_ofMalcevAlgebra_of_almostPeriodic (α : M ≃L[ℂ] M)
    (hmor : ∀ x y : M, α ⁅x, y⁆ = ⁅α x, α y⁆)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hap : ∀ x : M, IsCompact (closure (Set.range fun n : ℤ ↦ (α ^ n : M ≃L[ℂ] M) x))) :
    discreteAlmostPeriodicSubmodule α = ⊤ ∧
      (HomBanachBracketAlgebra.ofMalcevAlgebra M α.toContinuousLinearMap
        h_bound).toHomBracketAlgebra.IsHomMalcev :=
  ⟨discreteAlmostPeriodicSubmodule_eq_top α hap,
    HomBanachBracketAlgebra.isHomMalcev_ofMalcevAlgebra_of_map_bracket M
      α.toContinuousLinearMap h_bound hmor⟩

end MalcevInvariance

end AlmostPeriodic

/-! ### 4. Non-Morphic Cyclic-Defect Criterion and Matrix Witness (Thm. 3.8, Ex. 3.9) -/

namespace HomBanachBracketAlgebra

section NonMorphicCyclicDefect

/-- Hom--Jacobiator of `ofMalcevAlgebra M α h_bound` under vanishing cyclic morphism defect. -/
theorem ofMalcevAlgebra_homJacobiator_of_cyclic (M : Type*) [NormedMalcevRing M]
    [NormedMalcevAlgebra ℂ M] [CompleteSpace M] (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hcyc : ∀ x y z : M,
      (HomBracketAlgebra.ofMalcevAlgebra ℂ M).morphDefect α.toLinearMap ⁅x, y⁆ z +
        (HomBracketAlgebra.ofMalcevAlgebra ℂ M).morphDefect α.toLinearMap ⁅y, z⁆ x +
        (HomBracketAlgebra.ofMalcevAlgebra ℂ M).morphDefect α.toLinearMap ⁅z, x⁆ y = 0)
    (x y z : M) :
    (ofMalcevAlgebra M α h_bound).toHomBracketAlgebra.homJacobiator x y z =
      -α (α (malcevJacobian x y z)) :=
  (ofMalcevAlgebra_toHomBracketAlgebra M α h_bound).symm ▸
    HomBracketAlgebra.ofMalcevAlgebra_twistBy_homJacobiator_of_cyclic α.toLinearMap hcyc x y z

/-- **Theorem 3.8 (`\label{thm:non-morphism-HM}`, exact Banach--Malcev criterion)**: under
vanishing cyclic morphism defect, `ofMalcevAlgebra M α h_bound` is Hom--Malcev iff
`α (α (malcevJacobian (α x) (α y) (α ⁅x, z⁆))) = α ⁅α (α (malcevJacobian x y z)), α (α x)⁆`. -/
theorem isHomMalcev_ofMalcevAlgebra_iff_of_cyclic (M : Type*) [NormedMalcevRing M]
    [NormedMalcevAlgebra ℂ M] [CompleteSpace M] (α : M →L[ℂ] M)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : M, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hcyc : ∀ x y z : M,
      (HomBracketAlgebra.ofMalcevAlgebra ℂ M).morphDefect α.toLinearMap ⁅x, y⁆ z +
        (HomBracketAlgebra.ofMalcevAlgebra ℂ M).morphDefect α.toLinearMap ⁅y, z⁆ x +
        (HomBracketAlgebra.ofMalcevAlgebra ℂ M).morphDefect α.toLinearMap ⁅z, x⁆ y = 0) :
    (ofMalcevAlgebra M α h_bound).toHomBracketAlgebra.IsHomMalcev ↔ ∀ x y z : M,
      α (α (malcevJacobian (α x) (α y) (α ⁅x, z⁆))) =
        α ⁅α (α (malcevJacobian x y z)), α (α x)⁆ := by
  rw [ofMalcevAlgebra_toHomBracketAlgebra]
  exact HomBracketAlgebra.isHomMalcev_ofMalcevAlgebra_twistBy_iff_of_cyclic α.toLinearMap hcyc

/-- **Theorem 3.8 (`\label{thm:non-morphism-HM}`, Banach--Lie case)**: on a complex Banach--Malcev
algebra `L` with vanishing `malcevJacobian`, vanishing cyclic morphism defect yields `IsHomLie`. -/
theorem isHomLie_ofMalcevAlgebra_of_cyclic_of_jacobi (L : Type*) [NormedMalcevRing L]
    [NormedMalcevAlgebra ℂ L] [CompleteSpace L] (α : L →L[ℂ] L)
    (hjac : ∀ x y z : L, malcevJacobian x y z = 0)
    (h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : L, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖)
    (hcyc : ∀ x y z : L,
      (HomBracketAlgebra.ofMalcevAlgebra ℂ L).morphDefect α.toLinearMap ⁅x, y⁆ z +
        (HomBracketAlgebra.ofMalcevAlgebra ℂ L).morphDefect α.toLinearMap ⁅y, z⁆ x +
        (HomBracketAlgebra.ofMalcevAlgebra ℂ L).morphDefect α.toLinearMap ⁅z, x⁆ y = 0) :
    (ofMalcevAlgebra L α h_bound).toHomBracketAlgebra.IsHomLie :=
  { hom_jacobi := fun x y z ↦ by
      rw [ofMalcevAlgebra_homJacobiator_of_cyclic L α h_bound hcyc, hjac x y z, map_zero, map_zero,
        neg_zero] }

/-- **Theorem 3.8 (`\label{thm:non-morphism-HM}`, associative Banach algebra corollary)**: on a
complex Banach algebra `A`, vanishing cyclic commutator morphism defect yields `IsHomMalcev`. -/
theorem isHomMalcev_ofBanachAlgebra_of_cyclic (A : Type*) [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    (α : A →L[ℂ] A)
    (hcyc : ∀ x y z : A,
      (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (x * y - y * x) z +
        (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (y * z - z * y) x +
        (HomBracketAlgebra.ofCommutator ℂ A).morphDefect α.toLinearMap (z * x - x * z) y = 0) :
    (ofBanachAlgebra A α).toHomBracketAlgebra.IsHomMalcev :=
  @HomBracketAlgebra.IsHomLie.toIsHomMalcev _ _ _ _ _ _
    (isHomLie_ofBanachAlgebra_of_cyclic A α hcyc)

end NonMorphicCyclicDefect

end HomBanachBracketAlgebra

section Example3_9

open scoped Matrix.Norms.Operator

local instance instCompleteSpaceComplexMatrix3 : CompleteSpace (Matrix (Fin 3) (Fin 3) ℂ) :=
  FiniteDimensional.completeSpace ℂ (Matrix (Fin 3) (Fin 3) ℂ)

/-- Lie ring structure on `3 × 3` complex matrices via the commutator. -/
local instance instLieRingComplexMatrix3 : LieRing (Matrix (Fin 3) (Fin 3) ℂ) :=
  LieRing.ofAssociativeRing

/-- Complex Lie algebra structure on `3 × 3` complex matrices via the commutator. -/
local instance instLieAlgebraComplexMatrix3 : LieAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  LieAlgebra.ofAssociativeAlgebra

/-- Normed Malcev ring structure on `3 × 3` complex matrices under the matrix commutator. -/
local instance instNormedMalcevRingComplexMatrix3 :
    NormedMalcevRing (Matrix (Fin 3) (Fin 3) ℂ) :=
  { LieRing.toMalcevRing (Matrix (Fin 3) (Fin 3) ℂ) with
    toNormedAddCommGroup := Matrix.linftyOpNormedAddCommGroup }

/-- Normed complex Malcev algebra structure on `3 × 3` complex matrices. -/
local instance instNormedMalcevAlgebraComplexMatrix3 :
    NormedMalcevAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  { LieAlgebra.toMalcevAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) with
    toNormedSpace := Matrix.linftyOpNormedSpace }

private theorem complexMatrix3_bracket_def (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅A, B⁆ = A * B - B * A := LieRing.of_associative_ring_bracket A B

private theorem complexMatrix3_malcevJacobian_eq_zero (A B C : Matrix (Fin 3) (Fin 3) ℂ) :
    malcevJacobian A B C = 0 := by
  simp only [malcevJacobian_apply, complexMatrix3_bracket_def, mul_sub, sub_mul, mul_assoc]; abel

/-- **Example 3.9**: bounded complex-linear map `α(A) = A + tr(A) • 1` on `3 × 3` matrices. -/
def complexMatrixTraceTwist : Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A + Matrix.trace A • (1 : Matrix (Fin 3) (Fin 3) ℂ)
      map_add' := fun _ _ ↦ by simp only [Matrix.trace_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.trace_smul, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] }
    4 fun A ↦ by
      have htr : ‖Matrix.trace A‖ ≤ 3 * ‖A‖ :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
          Matrix.norm_apply_le_linfty_opNorm A i i).trans_eq (by simp [mul_comm])
      calc ‖A + Matrix.trace A • (1 : Matrix (Fin 3) (Fin 3) ℂ)‖
          ≤ ‖A‖ + ‖Matrix.trace A‖ * ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul _ _).le)
        _ ≤ ‖A‖ + (3 * ‖A‖) * 1 := by
            rw [norm_one]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right htr zero_le_one)
        _ = 4 * ‖A‖ := by ring

@[simp, grind =] theorem complexMatrixTraceTwist_apply (A : Matrix (Fin 3) (Fin 3) ℂ) :
    complexMatrixTraceTwist A = A + Matrix.trace A • (1 : Matrix (Fin 3) (Fin 3) ℂ) := rfl

/-- `complexMatrixTraceTwist` is not multiplicative: `α (1 * 1) ≠ α 1 * α 1` (Example 3.9). -/
theorem complexMatrixTraceTwist_one_mul_one_ne :
    complexMatrixTraceTwist ((1 : Matrix (Fin 3) (Fin 3) ℂ) * 1) ≠
      complexMatrixTraceTwist (1 : Matrix (Fin 3) (Fin 3) ℂ) *
        complexMatrixTraceTwist (1 : Matrix (Fin 3) (Fin 3) ℂ) := fun h ↦ by
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
  simp only [mul_one, complexMatrixTraceTwist_apply, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_add, mul_smul_comm] at h00
  norm_num at h00

/-- `complexMatrixTraceTwist` has zero morphism defect on `Matrix (Fin 3) (Fin 3) ℂ` (Ex. 3.9). -/
theorem complexMatrixTraceTwist_morphDefect (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (HomBracketAlgebra.ofCommutator ℂ (Matrix (Fin 3) (Fin 3) ℂ)).morphDefect
      complexMatrixTraceTwist.toLinearMap A B = 0 := by
  simp only [HomBracketAlgebra.morphDefect_def, complexMatrixTraceTwist_apply,
    HomBracketAlgebra.ofCommutator_bracket, ContinuousLinearMap.coe_coe, Matrix.trace_sub,
    Matrix.trace_mul_comm A B, sub_self, zero_smul, add_zero, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, mul_one, one_mul, smul_add, smul_smul]
  rw [mul_comm (Matrix.trace A) (Matrix.trace B)]; abel

/-- Twisting `Matrix (Fin 3) (Fin 3) ℂ` by `complexMatrixTraceTwist` yields `IsHomLie`. -/
theorem isHomLie_ofBanachAlgebra_complexMatrixTraceTwist :
    (HomBanachBracketAlgebra.ofBanachAlgebra (Matrix (Fin 3) (Fin 3) ℂ)
      complexMatrixTraceTwist).toHomBracketAlgebra.IsHomLie :=
  HomBanachBracketAlgebra.isHomLie_ofBanachAlgebra_of_cyclic _ _ fun _ _ _ ↦ by
    simp only [complexMatrixTraceTwist_morphDefect, add_zero]

/-- Twisting `Matrix (Fin 3) (Fin 3) ℂ` by `complexMatrixTraceTwist` yields `IsHomMalcev`. -/
theorem isHomMalcev_ofBanachAlgebra_complexMatrixTraceTwist :
    (HomBanachBracketAlgebra.ofBanachAlgebra (Matrix (Fin 3) (Fin 3) ℂ)
      complexMatrixTraceTwist).toHomBracketAlgebra.IsHomMalcev :=
  HomBanachBracketAlgebra.isHomMalcev_ofBanachAlgebra_of_cyclic _ _ fun _ _ _ ↦ by
    simp only [complexMatrixTraceTwist_morphDefect, add_zero]

/-- Boundedness of the commutator bracket on `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem complexMatrix3_bracket_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, ‖⁅A, B⁆‖ ≤ C * ‖A‖ * ‖B‖ :=
  ⟨2, zero_le_two, fun A B ↦ by
    rw [complexMatrix3_bracket_def]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq
      (by ring)⟩

/-- Viewing `Matrix (Fin 3) (Fin 3) ℂ` as a Banach--Malcev algebra under the matrix commutator,
twisting by `complexMatrixTraceTwist` yields a Hom--Banach--Malcev algebra (Example 3.9). -/
theorem isHomMalcev_ofMalcevAlgebra_complexMatrixTraceTwist :
    (HomBanachBracketAlgebra.ofMalcevAlgebra (Matrix (Fin 3) (Fin 3) ℂ)
      complexMatrixTraceTwist complexMatrix3_bracket_bound).toHomBracketAlgebra.IsHomMalcev :=
  @HomBracketAlgebra.IsHomLie.toIsHomMalcev _ _ _ _ _ _
    (HomBanachBracketAlgebra.isHomLie_ofMalcevAlgebra_of_cyclic_of_jacobi
      (Matrix (Fin 3) (Fin 3) ℂ) complexMatrixTraceTwist complexMatrix3_malcevJacobian_eq_zero
      complexMatrix3_bracket_bound fun x y z ↦ by
        have hdef : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
            (HomBracketAlgebra.ofMalcevAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ)).morphDefect
              complexMatrixTraceTwist.toLinearMap X Y = 0 := fun X Y ↦ by
          simpa only [HomBracketAlgebra.morphDefect_def,
            HomBracketAlgebra.ofMalcevAlgebra_bracket, complexMatrix3_bracket_def,
            HomBracketAlgebra.ofCommutator_bracket] using
            complexMatrixTraceTwist_morphDefect X Y
        rw [hdef, hdef, hdef, add_zero, add_zero])

/-- Non-degenerate witness for Proposition 3.6 and Theorem 3.7 on `Matrix (Fin 3) (Fin 3) ℂ`:
conjugation `α(A) = U * A * U` by `U = diag(1, -1, 1)` is a nontrivial isometric Malcev
automorphism with `α^2 = 1` (compact `ℤ`-orbits), preserving bracket norms with `M_ap = ⊤`. -/
theorem homBanachMalcev_unitary_witness :
    ∃ α : Matrix (Fin 3) (Fin 3) ℂ ≃L[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      α ≠ ContinuousLinearEquiv.refl ℂ (Matrix (Fin 3) (Fin 3) ℂ) ∧ Isometry α ∧
        (∀ A B : Matrix (Fin 3) (Fin 3) ℂ, α ⁅A, B⁆ = ⁅α A, α B⁆) ∧
        (∀ A : Matrix (Fin 3) (Fin 3) ℂ, IsCompact (closure (Set.range fun n : ℤ ↦
          (α ^ n : Matrix (Fin 3) (Fin 3) ℂ ≃L[ℂ] Matrix (Fin 3) (Fin 3) ℂ) A))) ∧
        (HomBanachBracketAlgebra.ofMalcevAlgebra (Matrix (Fin 3) (Fin 3) ℂ)
          α.toContinuousLinearMap complexMatrix3_bracket_bound).toHomBracketAlgebra.IsHomMalcev ∧
        (∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
          ‖(HomBanachBracketAlgebra.ofMalcevAlgebra (Matrix (Fin 3) (Fin 3) ℂ)
            α.toContinuousLinearMap complexMatrix3_bracket_bound).bracketCLM A B‖ = ‖⁅A, B⁆‖) ∧
        discreteAlmostPeriodicSubmodule α = ⊤ := by
  let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, 1]
  have hUU : U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hinv : ∀ X : Matrix (Fin 3) (Fin 3) ℂ, U * (U * X * U) * U = X := fun X ↦ by
    rw [← mul_assoc U (U * X) U, ← mul_assoc U U X, hUU, one_mul, mul_assoc, hUU, mul_one]
  let α : Matrix (Fin 3) (Fin 3) ℂ ≃L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun A ↦ U * A * U, invFun := fun A ↦ U * A * U
      map_add' := fun _ _ ↦ by simp only [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
      left_inv := hinv, right_inv := hinv
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hne : α ≠ ContinuousLinearEquiv.refl ℂ (Matrix (Fin 3) (Fin 3) ℂ) := fun h ↦ by
    have h01 := congrArg (fun e ↦ e (Matrix.single 0 1 (1 : ℂ)) 0 1) h
    simp [α, U, Matrix.mul_apply, Fin.sum_univ_three] at h01; norm_num at h01
  have hiso : Isometry α := Isometry.of_dist_eq fun A B ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def,
      NNReal.coe_inj]
    refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← NNReal.coe_inj, coe_nnNorm]
    fin_cases i <;> fin_cases j <;> simp [α, U, Matrix.mul_apply, Fin.sum_univ_three, norm_sub_rev]
  have hmor : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, α ⁅A, B⁆ = ⁅α A, α B⁆ := fun A B ↦ by
    simp only [α, ContinuousLinearEquiv.coe_mk, complexMatrix3_bracket_def]
    calc U * (A * B - B * A) * U
        = U * A * (U * U) * B * U - U * B * (U * U) * A * U := by
            rw [hUU]; simp only [mul_one, mul_sub, sub_mul, mul_assoc]
      _ = (U * A * U) * (U * B * U) - (U * B * U) * (U * A * U) := by simp only [mul_assoc]
  have hsq : (α ^ (2 : ℤ) : Matrix (Fin 3) (Fin 3) ℂ ≃L[ℂ] Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
    DFunLike.ext _ _ fun A ↦ by change α (α A) = A; exact α.left_inv A
  have hap : ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
      IsCompact (closure (Set.range fun n : ℤ ↦
        (α ^ n : Matrix (Fin 3) (Fin 3) ℂ ≃L[ℂ] Matrix (Fin 3) (Fin 3) ℂ) A)) := fun A ↦ by
    have hfin : ({A, α A} : Set (Matrix (Fin 3) (Fin 3) ℂ)).Finite :=
      (Set.finite_singleton (α A)).insert A
    refine hfin.isCompact.of_isClosed_subset isClosed_closure (closure_minimal ?_ hfin.isClosed)
    rintro _ ⟨n, rfl⟩; dsimp only
    rw [(Int.mul_ediv_add_emod n 2).symm, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · rw [h0, zpow_zero]; exact Set.mem_insert A _
    · rw [h1, zpow_one]; exact Set.mem_insert_of_mem A rfl
  obtain ⟨hHM, hnorm⟩ := HomBanachBracketAlgebra.isHomMalcev_and_norm_ofMalcevAlgebra_of_isometry
    (Matrix (Fin 3) (Fin 3) ℂ) α.toContinuousLinearMap complexMatrix3_bracket_bound hiso hmor
  exact ⟨α, hne, hiso, hmor, hap, hHM, hnorm, discreteAlmostPeriodicSubmodule_eq_top α hap⟩

end Example3_9

end

end Papers.arxiv_2511_21026
