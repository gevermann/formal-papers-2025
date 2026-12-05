module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Barkman, "From Kinetic
   Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order
   Chapman--Enskog Transport Map", arXiv:2511.05514, https://arxiv.org/abs/2511.05514, DOI:
   https://doi.org/10.1515/tp-2026-0121. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Papers.arxiv_2511_05514.CollisionInvariants
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Restrict

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Linearized Collision Operator, Constructive Pseudoinverse, and Kinetic Response

Operator-level functional analysis for the linearized collision operator `L = DQ[M]` on
`WeightedVelL2 R ρ u T` (`L²_v(M⁻¹ dv)`), constructive spectral-gap pseudoinverse
`L⁻¹ : N(L)ᗮ →L[ℝ] N(L)ᗮ`, Fredholm solvability, kinetic response `ℛ_L = L⁻¹(I - Π)`, unitary
conjugation to `L²_v(ℝ^d, dv)`, and common-domain perturbation continuity (`arXiv:2511.05514`),
proved under standard Lean axioms.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)

* `\label{lem:null-coercive}`, `\label{eq:coercivity_lemma}` (A1 & A5):
  `isFormalAdjoint_of_isSelfAdjoint`, `IsCollisionInvariantNullOn`, `IsSpectralGapCoercive`,
  `ker_eq_collisionInvariantSubspace_of_spectralGap`, `isCompl_ker_ker_orthogonal`,
  `norm_mul_le_norm_apply_of_spectralGap`.
* `\label{prop:appendix-pseudoinverse}`,
  `\label{eq:Lxinv-bound}` (Appendix A, Steps 1--4): `isSelfAdjoint_restrictOrthog`,
  `spectralGapPseudoinverse`, `norm_spectralGapPseudoinverse_le`, `kineticResponseL2Vol`,
  `sub_commonDomain_inverse_apply`, `norm_sub_commonDomain_inverse_le`,
  `continuousAt_commonDomain_inverse`.
* `\label{lem:fredholm}`, `\label{eq:f1-factorized}` (A6):
  `IsFredholmPseudoinverse`, `isFredholmPseudoinverse_spectralGap`,
  `fredholm_solvable_iff_orthogonal`, `fredholm_solvable_iff_integral_eq_zero`,
  `orthogCollProjCLM`, `kineticResponseCLM`, `IsFredholmPseudoinverse.apply_kineticResponseCLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05514

open MeasureTheory Real Set
open scoped InnerProductSpace LinearPMap

/-! ### 1. Nullspace Structure, Conservation Laws, and Spectral-Gap Coercivity -/

/-- Every self-adjoint real `LinearPMap` on a Hilbert space is formally symmetric. -/
theorem isFormalAdjoint_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →ₗ.[ℝ] E} (hA : IsSelfAdjoint A) :
    A.IsFormalAdjoint A := by
  have h := A.adjoint_isFormalAdjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h

section NullspaceDefs
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)

private lemma subsingleton_ae_eq_set (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    {g : WeightedVelL2 R ρ u T | g =ᵐ[volume] ψ}.Subsingleton := fun _ hg₁ _ hg₂ ↦
  Lp.ext ((hg₁.trans hg₂.symm).filter_mono
    (velWeightMeasure_absolutelyContinuous_volume R ρ u T).ae_le)

private lemma finiteDimensional_collisionInvariantSubspace_all :
    FiniteDimensional ℝ (collisionInvariantSubspace R ρ u T) := by
  rw [collisionInvariantSubspace_def]
  have h0 := (subsingleton_ae_eq_set R ρ u T (maxwellianRT R ρ u T)).finite
  have h1 : {g : WeightedVelL2 R ρ u T |
      ∃ i : Fin d, g =ᵐ[volume] fun v ↦ v i * maxwellianRT R ρ u T v}.Finite := by
    rw [show {g : WeightedVelL2 R ρ u T |
        ∃ i : Fin d, g =ᵐ[volume] fun v ↦ v i * maxwellianRT R ρ u T v} =
      ⋃ i : Fin d, {g : WeightedVelL2 R ρ u T |
        g =ᵐ[volume] fun v ↦ v i * maxwellianRT R ρ u T v} by ext; simp]
    exact Set.finite_iUnion fun _ ↦ (subsingleton_ae_eq_set R ρ u T _).finite
  have h2 := (subsingleton_ae_eq_set R ρ u T (fun v ↦ ‖v‖ ^ 2 * maxwellianRT R ρ u T v)).finite
  exact FiniteDimensional.span_of_finite ℝ (h0.union (h1.union h2))

private lemma collProj_apply_mem_all (g : WeightedVelL2 R ρ u T) :
    collProj R ρ u T g ∈ collisionInvariantSubspace R ρ u T := by
  have := finiteDimensional_collisionInvariantSubspace_all R ρ u T; rw [collProj_def]
  simpa only [Submodule.topologicalClosure_eq_self (collisionInvariantSubspace R ρ u T)] using
    (collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection_apply_mem g

private lemma isCompl_collisionInvariantSubspace_orthogonal_all :
    IsCompl (collisionInvariantSubspace R ρ u T) (collisionInvariantSubspace R ρ u T)ᗮ := by
  have := finiteDimensional_collisionInvariantSubspace_all R ρ u T
  exact (collisionInvariantSubspace R ρ u T).isCompl_orthogonal

/-- Collision invariants lie in `ker L`: `collisionInvariantSubspace R ρ u T ≤ L.ker`. -/
def IsCollisionInvariantNullOn (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T) : Prop :=
  collisionInvariantSubspace R ρ u T ≤ L.ker

/-- Defining characterization of `IsCollisionInvariantNullOn`. -/
@[simp, grind =] theorem isCollisionInvariantNullOn_iff
    (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T) :
    IsCollisionInvariantNullOn R ρ u T L ↔ collisionInvariantSubspace R ρ u T ≤ L.ker := by rfl

/-- Spectral-gap coercivity `lam₀ > 0` and `lam₀ * ‖g‖² ≤ ⟪-L g, g⟫_ℝ` on `dom(L) ∩ N(L)ᗮ`. -/
def IsSpectralGapCoercive
    (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T) (lam₀ : ℝ) : Prop :=
  0 < lam₀ ∧ ∀ g : L.domain,
    (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ →
      lam₀ * ‖(g : WeightedVelL2 R ρ u T)‖ ^ 2 ≤ ⟪-L g, (g : WeightedVelL2 R ρ u T)⟫_ℝ

/-- Defining characterization of `IsSpectralGapCoercive`. -/
@[simp, grind =] theorem isSpectralGapCoercive_iff
    (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T) (lam₀ : ℝ) :
    IsSpectralGapCoercive R ρ u T L lam₀ ↔ 0 < lam₀ ∧ ∀ g : L.domain,
      (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ →
        lam₀ * ‖(g : WeightedVelL2 R ρ u T)‖ ^ 2 ≤ ⟪-L g, (g : WeightedVelL2 R ρ u T)⟫_ℝ := by rfl
end NullspaceDefs

section NullspaceTheorems
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T} {lam₀ : ℝ}

/-- Under `IsCollisionInvariantNullOn`, every collision invariant lies in `L.domain`. -/
theorem IsCollisionInvariantNullOn.le_domain (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    collisionInvariantSubspace R ρ u T ≤ L.domain :=
  ((isCollisionInvariantNullOn_iff R ρ u T L).mp hNull).trans L.ker_le_domain

/-- Under `IsCollisionInvariantNullOn`, `L` vanishes on every collision invariant. -/
theorem IsCollisionInvariantNullOn.apply_eq_zero (hNull : IsCollisionInvariantNullOn R ρ u T L)
    {φ : WeightedVelL2 R ρ u T} (hφ : φ ∈ collisionInvariantSubspace R ρ u T) :
    L ⟨φ, hNull.le_domain hφ⟩ = 0 :=
  L.coe_mem_ker_iff.mp (((isCollisionInvariantNullOn_iff R ρ u T L).mp hNull) hφ)

/-- Formal symmetry and `IsCollisionInvariantNullOn` imply `⟪L g, φ⟫_ℝ = 0` for `φ ∈ N(L)`. -/
theorem inner_apply_eq_zero_of_mem_collisionInvariantSubspace (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) (g : L.domain)
    {φ : WeightedVelL2 R ρ u T} (hφ : φ ∈ collisionInvariantSubspace R ρ u T) :
    ⟪L g, φ⟫_ℝ = 0 := by
  simpa only [hNull.apply_eq_zero hφ, inner_zero_right] using hSym g ⟨φ, hNull.le_domain hφ⟩

/-- Formal symmetry and `IsCollisionInvariantNullOn` imply `L g ∈ N(L)ᗮ` for all `g ∈ dom(L)`. -/
theorem apply_mem_collisionInvariantSubspace_orthogonal (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) (g : L.domain) :
    L g ∈ (collisionInvariantSubspace R ρ u T)ᗮ :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hφ ↦ by
    rw [real_inner_comm]
    exact inner_apply_eq_zero_of_mem_collisionInvariantSubspace hSym hNull g hφ

/-- Formal symmetry and `IsCollisionInvariantNullOn` imply `range(L) ≤ N(L)ᗮ`. -/
theorem range_le_collisionInvariantSubspace_orthogonal (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    LinearMap.range L.toFun ≤ (collisionInvariantSubspace R ρ u T)ᗮ := by
  rintro _ ⟨g, rfl⟩; exact apply_mem_collisionInvariantSubspace_orthogonal hSym hNull g

/-- Mass conservation `∫ (L g)(v) dv = 0` for formally symmetric `L`. -/
theorem integral_apply_eq_zero_of_formalAdjoint (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hSym : L.IsFormalAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L) (g : L.domain) :
    ∫ v, (L g) v = 0 :=
  ((mem_collisionInvariantSubspace_orthogonal_iff hR hρ hT).mp
    (apply_mem_collisionInvariantSubspace_orthogonal hSym hNull g)).1

/-- Momentum conservation `∫ v_i (L g)(v) dv = 0` for formally symmetric `L`. -/
theorem integral_coord_mul_apply_eq_zero_of_formalAdjoint (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hSym : L.IsFormalAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (g : L.domain) (i : Fin d) : ∫ v, v i * (L g) v = 0 :=
  ((mem_collisionInvariantSubspace_orthogonal_iff hR hρ hT).mp
    (apply_mem_collisionInvariantSubspace_orthogonal hSym hNull g)).2.1 i

/-- Kinetic energy conservation `∫ ‖v‖² (L g)(v) dv = 0` for formally symmetric `L`. -/
theorem integral_norm_sq_mul_apply_eq_zero_of_formalAdjoint (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hSym : L.IsFormalAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L) (g : L.domain) :
    ∫ v, ‖v‖ ^ 2 * (L g) v = 0 :=
  ((mem_collisionInvariantSubspace_orthogonal_iff hR hρ hT).mp
    (apply_mem_collisionInvariantSubspace_orthogonal hSym hNull g)).2.2

/-- `(collisionInvariantSubspace R ρ u T)ᗮ` is `L`-invariant when `L` is formally symmetric. -/
theorem orthog_invariant (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    ∀ g : L.domain, (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ →
      L g ∈ (collisionInvariantSubspace R ρ u T)ᗮ :=
  fun g _ ↦ apply_mem_collisionInvariantSubspace_orthogonal hSym hNull g

private lemma gap_pos (hGap : IsSpectralGapCoercive R ρ u T L lam₀) : 0 < lam₀ :=
  ((isSpectralGapCoercive_iff R ρ u T L lam₀).mp hGap).1

private lemma gap_coercive (hGap : IsSpectralGapCoercive R ρ u T L lam₀) (g : L.domain)
    (hg : (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ) :
    lam₀ * ‖(g : WeightedVelL2 R ρ u T)‖ ^ 2 ≤ ⟪-L g, (g : WeightedVelL2 R ρ u T)⟫_ℝ :=
  ((isSpectralGapCoercive_iff R ρ u T L lam₀).mp hGap).2 g hg

/-- **Nullspace identification**: `L.ker = collisionInvariantSubspace R ρ u T`. -/
theorem ker_eq_collisionInvariantSubspace_of_spectralGap
    (hNull : IsCollisionInvariantNullOn R ρ u T L) (hGap : IsSpectralGapCoercive R ρ u T L lam₀) :
    L.ker = collisionInvariantSubspace R ρ u T := by
  refine le_antisymm (fun x hx ↦ ?_) ((isCollisionInvariantNullOn_iff R ρ u T L).mp hNull)
  obtain ⟨g, rfl, hLg⟩ := L.mem_ker_iff.mp hx
  have hp_mem := collProj_apply_mem_all R ρ u T g.1
  let g_orth : L.domain := g - ⟨collProj R ρ u T g, hNull.le_domain hp_mem⟩
  have hcoerc := gap_coercive hGap g_orth (sub_collProj_mem_orthogonal R ρ u T g)
  rw [LinearPMap.map_sub, hLg, hNull.apply_eq_zero hp_mem, sub_zero, neg_zero,
    inner_zero_left] at hcoerc
  have h0 := le_antisymm (nonpos_of_mul_nonpos_right hcoerc (gap_pos hGap)) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))) ▸ hp_mem

/-- **Direct-sum nullspace decomposition**: `IsCompl L.ker L.kerᗮ`. -/
theorem isCompl_ker_ker_orthogonal (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (hGap : IsSpectralGapCoercive R ρ u T L lam₀) : IsCompl L.ker L.kerᗮ := by
  rw [ker_eq_collisionInvariantSubspace_of_spectralGap hNull hGap]
  exact isCompl_collisionInvariantSubspace_orthogonal_all R ρ u T

/-- **Lower operator bound on `N(L)ᗮ`**: `lam₀ * ‖g‖ ≤ ‖L g‖` for `g ∈ dom(L) ∩ N(L)ᗮ`. -/
theorem norm_mul_le_norm_apply_of_spectralGap (hGap : IsSpectralGapCoercive R ρ u T L lam₀)
    (g : L.domain) (hg : (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ) :
    lam₀ * ‖(g : WeightedVelL2 R ρ u T)‖ ≤ ‖L g‖ := by
  by_cases h0 : ‖g.1‖ = 0
  · rw [h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    calc (lam₀ * ‖g.1‖) * ‖g.1‖ = lam₀ * ‖g.1‖ ^ 2 := by ring
      _ ≤ ⟪-L g, g.1⟫_ℝ := gap_coercive hGap g hg
      _ ≤ ‖L g‖ * ‖g.1‖ := by simpa only [norm_neg] using real_inner_le_norm (-L g) g.1
end NullspaceTheorems

/-! ### 2. Constructive Pseudoinverse via Self-Adjoint Restriction and Resolvent -/

section ConstructivePseudoinverse
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}

/-- Restriction of a formally symmetric collision operator `L` to `N(L)ᗮ`. -/
def restrictOrthog (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
    (hSym : L.IsFormalAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    ↥(collisionInvariantSubspace R ρ u T)ᗮ →ₗ.[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ :=
  L.restrict (orthog_invariant hSym hNull)

/-- Defining formula for `restrictOrthog`. -/
theorem restrictOrthog_def (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
    (hSym : L.IsFormalAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    restrictOrthog L hSym hNull = L.restrict (orthog_invariant hSym hNull) := by rfl

variable {L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T} {lam₀ : ℝ}

/-- Domain membership in `restrictOrthog`. -/
@[simp] theorem mem_restrictOrthog_domain (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) (x : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    x ∈ (restrictOrthog L hSym hNull).domain ↔ (x : WeightedVelL2 R ρ u T) ∈ L.domain :=
  LinearPMap.mem_restrict_domain (orthog_invariant hSym hNull)

/-- Coercion of `restrictOrthog` evaluation to `WeightedVelL2 R ρ u T`. -/
@[simp] theorem coe_restrictOrthog_apply (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) (x : (restrictOrthog L hSym hNull).domain) :
    ((restrictOrthog L hSym hNull x : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
      WeightedVelL2 R ρ u T) = L ⟨(x : ↥(collisionInvariantSubspace R ρ u T)ᗮ),
        (mem_restrictOrthog_domain hSym hNull x.1).mp x.2⟩ :=
  LinearPMap.coe_restrict_apply (orthog_invariant hSym hNull) x

/-- `restrictOrthog` has dense domain in `N(L)ᗮ` whenever `L` has dense domain. -/
theorem dense_restrictOrthog_domain (hDense : Dense (L.domain : Set (WeightedVelL2 R ρ u T)))
    (hSym : L.IsFormalAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    Dense ((restrictOrthog L hSym hNull).domain :
      Set ↥(collisionInvariantSubspace R ρ u T)ᗮ) := by
  intro y; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨z, hz_dom, hz_dist⟩ := Metric.mem_closure_iff.mp (hDense y.1) ε hε
  let x : ↥(collisionInvariantSubspace R ρ u T)ᗮ :=
    ⟨z - collProj R ρ u T z, sub_collProj_mem_orthogonal R ρ u T z⟩
  refine ⟨x, (mem_restrictOrthog_domain hSym hNull x).mpr
    (L.domain.sub_mem hz_dom (hNull.le_domain (collProj_apply_mem_all R ρ u T z))), ?_⟩
  have hy_proj := (collProj_eq_zero_iff R ρ u T).mpr y.2
  rw [Subtype.dist_eq, dist_eq_norm]; change ‖y.1 - (z - collProj R ρ u T z)‖ < ε
  rw [show y.1 - (z - collProj R ρ u T z) = (y.1 - z) - collProj R ρ u T (y.1 - z) by
    simp only [map_sub, hy_proj, zero_sub]; abel]
  exact (sub_collProj_norm_le R ρ u T _).trans_lt (by simpa only [dist_eq_norm] using hz_dist)

/-- `restrictOrthog` is formally self-adjoint on `N(L)ᗮ`. -/
theorem isFormalAdjoint_restrictOrthog (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    (restrictOrthog L hSym hNull).IsFormalAdjoint (restrictOrthog L hSym hNull) := fun x y ↦ by
  simp only [Submodule.coe_inner, coe_restrictOrthog_apply]
  exact hSym ⟨x.1, (mem_restrictOrthog_domain hSym hNull x.1).mp x.2⟩
    ⟨y.1, (mem_restrictOrthog_domain hSym hNull y.1).mp y.2⟩

/-- **Self-adjointness of the reduced collision operator on `N(L)ᗮ`**. -/
theorem isSelfAdjoint_restrictOrthog (hSA : IsSelfAdjoint L) (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) :
    IsSelfAdjoint (restrictOrthog L hSym hNull) := by
  let L_orth := restrictOrthog L hSym hNull
  have hDense_orth := dense_restrictOrthog_domain hSA.dense_domain hSym hNull
  have hle := (isFormalAdjoint_restrictOrthog hSym hNull).le_adjoint hDense_orth
  have hdom_le : L_orth†.domain ≤ L_orth.domain := fun y hy ↦ by
    let w := L_orth† ⟨y, hy⟩
    have hy_adj : y.1 ∈ L†.domain := LinearPMap.mem_adjoint_domain_of_exists y.1 ⟨w.1, fun z ↦ by
      let p := collProj R ρ u T z.1; have hp_K := collProj_apply_mem_all R ρ u T z.1
      have hp_dom := hNull.le_domain hp_K; let q := z.1 - p
      let x : L_orth.domain := ⟨⟨q, sub_collProj_mem_orthogonal R ρ u T z.1⟩,
        (mem_restrictOrthog_domain hSym hNull _).mpr (L.domain.sub_mem z.2 hp_dom)⟩
      have hLz : L z = (L_orth x).1 := by
        rw [show z = ⟨p, hp_dom⟩ + ⟨q, L.domain.sub_mem z.2 hp_dom⟩ from
          Subtype.ext (add_sub_cancel p z.1).symm, LinearPMap.map_add, hNull.apply_eq_zero hp_K,
          zero_add, coe_restrictOrthog_apply]
      have hwp : ⟪w.1, p⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp w.2 p hp_K
      rw [show z.1 = p + q from (add_sub_cancel p _).symm, inner_add_right, hwp, zero_add, hLz]
      exact L_orth.adjoint_isFormalAdjoint hDense_orth ⟨y, hy⟩ x⟩
    rw [LinearPMap.isSelfAdjoint_def.mp hSA] at hy_adj
    exact (mem_restrictOrthog_domain hSym hNull y).mpr hy_adj
  exact LinearPMap.isSelfAdjoint_def.mpr
    (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_le)).symm

private lemma norm_mul_le_norm_zero_smul_sub_restrictOrthog (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (hGap : IsSpectralGapCoercive R ρ u T L lam₀) (x : (restrictOrthog L hSym hNull).domain) :
    lam₀ * ‖(x : ↥(collisionInvariantSubspace R ρ u T)ᗮ)‖ ≤
      ‖(0 : ℝ) • (x : ↥(collisionInvariantSubspace R ρ u T)ᗮ) -
        restrictOrthog L hSym hNull x‖ := by
  rw [zero_smul, zero_sub, norm_neg]
  change lam₀ * ‖x.1.1‖ ≤ ‖(restrictOrthog L hSym hNull x).1‖; rw [coe_restrictOrthog_apply]
  exact norm_mul_le_norm_apply_of_spectralGap hGap
    ⟨x.1, (mem_restrictOrthog_domain hSym hNull x.1).mp x.2⟩ x.1.2

/-- **Resolvent invertibility at `0` on `N(L)ᗮ`**. -/
theorem zero_mem_resolventSet_restrictOrthog (hSA : IsSelfAdjoint L) (hSym : L.IsFormalAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L) (hGap : IsSpectralGapCoercive R ρ u T L lam₀) :
    (0 : ℝ) ∈ (restrictOrthog L hSym hNull).resolventSet :=
  (isSelfAdjoint_restrictOrthog hSA hSym hNull).mem_resolventSet_of_norm_le (gap_pos hGap)
    (norm_mul_le_norm_zero_smul_sub_restrictOrthog hSym hNull hGap)

/-- Constructive bounded pseudoinverse `L⁻¹ := -((L|_{N(L)ᗮ}).resolvent 0)` on `N(L)ᗮ`. -/
def spectralGapPseudoinverse (hSA : IsSelfAdjoint L)
    (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (_hGap : IsSpectralGapCoercive R ρ u T L lam₀) :
    ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ :=
  -(restrictOrthog L (isFormalAdjoint_of_isSelfAdjoint hSA) hNull).resolvent 0

section SpectralGapProps
variable (hSA : IsSelfAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L)
  (hGap : IsSpectralGapCoercive R ρ u T L lam₀)

/-- Defining formula for `spectralGapPseudoinverse`. -/
theorem spectralGapPseudoinverse_def : spectralGapPseudoinverse hSA hNull hGap =
    -(restrictOrthog L (isFormalAdjoint_of_isSelfAdjoint hSA) hNull).resolvent 0 := by rfl

/-- **Operator-norm bound**: `‖spectralGapPseudoinverse hSA hNull hGap‖ ≤ lam₀⁻¹`. -/
theorem norm_spectralGapPseudoinverse_le :
    ‖spectralGapPseudoinverse hSA hNull hGap‖ ≤ lam₀⁻¹ := by
  let hSym := isFormalAdjoint_of_isSelfAdjoint hSA; rw [spectralGapPseudoinverse_def, norm_neg]
  exact (isSelfAdjoint_restrictOrthog hSA hSym hNull).norm_resolvent_le_of_norm_le (gap_pos hGap)
    (norm_mul_le_norm_zero_smul_sub_restrictOrthog hSym hNull hGap)

/-- **Pointwise norm bound**: `‖spectralGapPseudoinverse hSA hNull hGap h‖ ≤ lam₀⁻¹ * ‖h‖`. -/
theorem norm_spectralGapPseudoinverse_apply_le (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    ‖spectralGapPseudoinverse hSA hNull hGap h‖ ≤ lam₀⁻¹ * ‖h‖ :=
  (ContinuousLinearMap.le_opNorm _ h).trans
    (mul_le_mul_of_nonneg_right (norm_spectralGapPseudoinverse_le hSA hNull hGap) (norm_nonneg h))

/-- Every image `spectralGapPseudoinverse hSA hNull hGap h` belongs to `L.domain`. -/
theorem spectralGapPseudoinverse_mem_domain (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    (spectralGapPseudoinverse hSA hNull hGap h : WeightedVelL2 R ρ u T) ∈ L.domain := by
  let hSym := isFormalAdjoint_of_isSelfAdjoint hSA
  rw [← mem_restrictOrthog_domain hSym hNull, spectralGapPseudoinverse_def, neg_apply]
  exact Submodule.neg_mem _
    (LinearPMap.resolvent_mem_domain (zero_mem_resolventSet_restrictOrthog hSA hSym hNull hGap) h)

/-- **Right-inverse identity (`L (L⁻¹ h) = h`)**. -/
theorem apply_spectralGapPseudoinverse (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    L ⟨spectralGapPseudoinverse hSA hNull hGap h,
      spectralGapPseudoinverse_mem_domain hSA hNull hGap h⟩ = (h : WeightedVelL2 R ρ u T) := by
  let hSym := isFormalAdjoint_of_isSelfAdjoint hSA
  let L_orth := restrictOrthog L hSym hNull
  have hz := zero_mem_resolventSet_restrictOrthog hSA hSym hNull hGap
  have hres := LinearPMap.apply_resolvent hz h; rw [zero_smul, zero_sub] at hres
  have hneg : L_orth ⟨-(L_orth.resolvent 0 h),
      Submodule.neg_mem _ (LinearPMap.resolvent_mem_domain hz h)⟩ = h := by
    change L_orth (-⟨L_orth.resolvent 0 h, LinearPMap.resolvent_mem_domain hz h⟩) = h
    rw [LinearPMap.map_neg, hres, neg_neg]
  have hcoe := congrArg Subtype.val hneg; rw [coe_restrictOrthog_apply] at hcoe
  rwa [show (⟨spectralGapPseudoinverse hSA hNull hGap h,
      spectralGapPseudoinverse_mem_domain hSA hNull hGap h⟩ : L.domain) =
    ⟨-(L_orth.resolvent 0 h).1, (mem_restrictOrthog_domain hSym hNull _).mp
      (Submodule.neg_mem _ (LinearPMap.resolvent_mem_domain hz h))⟩ from Subtype.ext rfl]

/-- **Left-inverse identity (`L⁻¹ (L g) = g` on `dom(L) ∩ N(L)ᗮ`)**. -/
theorem spectralGapPseudoinverse_apply_of_mem_orthog (g : L.domain)
    (hg : (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ)
    (hLg : L g ∈ (collisionInvariantSubspace R ρ u T)ᗮ) :
    spectralGapPseudoinverse hSA hNull hGap ⟨L g, hLg⟩ = ⟨(g : WeightedVelL2 R ρ u T), hg⟩ := by
  let hSym := isFormalAdjoint_of_isSelfAdjoint hSA
  let L_orth := restrictOrthog L hSym hNull
  have hz := zero_mem_resolventSet_restrictOrthog hSA hSym hNull hGap
  let x : L_orth.domain := ⟨⟨g, hg⟩, (mem_restrictOrthog_domain hSym hNull _).mpr g.2⟩
  have hLx : L_orth x = ⟨L g, hLg⟩ := Subtype.ext (coe_restrictOrthog_apply hSym hNull x)
  have hleft := LinearPMap.resolvent_smul_sub_apply hz x
  rw [zero_smul, zero_sub, map_neg, hLx] at hleft; rwa [spectralGapPseudoinverse_def, neg_apply]

/-- `spectralGapPseudoinverse` is self-adjoint as a bounded operator on `N(L)ᗮ`. -/
theorem isSelfAdjoint_spectralGapPseudoinverse :
    IsSelfAdjoint (spectralGapPseudoinverse hSA hNull hGap) := by
  let hSym := isFormalAdjoint_of_isSelfAdjoint hSA
  have hz := zero_mem_resolventSet_restrictOrthog hSA hSym hNull hGap
  rw [spectralGapPseudoinverse_def]
  exact ((isSelfAdjoint_restrictOrthog hSA hSym hNull).isSelfAdjoint_resolvent hz (by simp)).neg

/-- Dissipativity `⟪spectralGapPseudoinverse hSA hNull hGap h, h⟫_ℝ ≤ 0`. -/
theorem inner_spectralGapPseudoinverse_self_nonpos (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    ⟪spectralGapPseudoinverse hSA hNull hGap h, h⟫_ℝ ≤ 0 := by
  let g : L.domain := ⟨spectralGapPseudoinverse hSA hNull hGap h,
    spectralGapPseudoinverse_mem_domain hSA hNull hGap h⟩
  have hcoerc := gap_coercive hGap g (spectralGapPseudoinverse hSA hNull hGap h).2
  rw [apply_spectralGapPseudoinverse hSA hNull hGap h, inner_neg_left, real_inner_comm] at hcoerc
  have hpos := mul_nonneg (gap_pos hGap).le (sq_nonneg ‖g.1‖)
  change ⟪g.1, h.1⟫_ℝ ≤ 0; linarith
end SpectralGapProps
end ConstructivePseudoinverse

/-! ### 3. General Fredholm Solvability and Kinetic Response Operator -/

section FredholmDefs
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)

/-- General Fredholm pseudoinverse relation for a linearized collision operator `L` on `N(L)ᗮ`. -/
def IsFredholmPseudoinverse (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R ρ u T)ᗮ) : Prop :=
  L.ker = collisionInvariantSubspace R ρ u T ∧
    LinearMap.range L.toFun = (collisionInvariantSubspace R ρ u T)ᗮ ∧
    (∀ h, ∃ hg : (Linv h : WeightedVelL2 R ρ u T) ∈ L.domain, L ⟨Linv h, hg⟩ = h.1) ∧
    (∀ (g : L.domain) (hg : g.1 ∈ (collisionInvariantSubspace R ρ u T)ᗮ)
      (hLg : L g ∈ (collisionInvariantSubspace R ρ u T)ᗮ), Linv ⟨L g, hLg⟩ = ⟨g, hg⟩)

/-- Defining characterization of `IsFredholmPseudoinverse`. -/
@[simp, grind =] theorem isFredholmPseudoinverse_iff
    (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    IsFredholmPseudoinverse R ρ u T L Linv ↔ L.ker = collisionInvariantSubspace R ρ u T ∧
      LinearMap.range L.toFun = (collisionInvariantSubspace R ρ u T)ᗮ ∧
      (∀ h, ∃ hg : (Linv h : WeightedVelL2 R ρ u T) ∈ L.domain, L ⟨Linv h, hg⟩ = h.1) ∧
      (∀ (g : L.domain) (hg : g.1 ∈ (collisionInvariantSubspace R ρ u T)ᗮ)
        (hLg : L g ∈ (collisionInvariantSubspace R ρ u T)ᗮ), Linv ⟨L g, hLg⟩ = ⟨g, hg⟩) := by rfl

/-- Complementary orthogonal projection `I - Π` onto `↥(collisionInvariantSubspace R ρ u T)ᗮ`. -/
def orthogCollProjCLM : WeightedVelL2 R ρ u T →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ :=
  (ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T).codRestrict
    (collisionInvariantSubspace R ρ u T)ᗮ (sub_collProj_mem_orthogonal R ρ u T)

/-- Defining formula for `orthogCollProjCLM`. -/
theorem orthogCollProjCLM_def : orthogCollProjCLM R ρ u T =
    (ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T).codRestrict
      (collisionInvariantSubspace R ρ u T)ᗮ (sub_collProj_mem_orthogonal R ρ u T) := by rfl

/-- Coercion of `orthogCollProjCLM R ρ u T h` equals `h - collProj R ρ u T h`. -/
@[simp, grind =] theorem coe_orthogCollProjCLM_apply (h : WeightedVelL2 R ρ u T) :
    (orthogCollProjCLM R ρ u T h : WeightedVelL2 R ρ u T) = h - collProj R ρ u T h := by rfl

/-- Kinetic response operator `ℛ_L = L⁻¹(I - Π)` on `WeightedVelL2 R ρ u T`. -/
def kineticResponseCLM
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    WeightedVelL2 R ρ u T →L[ℝ] WeightedVelL2 R ρ u T :=
  (collisionInvariantSubspace R ρ u T)ᗮ.subtypeL.comp (Linv.comp (orthogCollProjCLM R ρ u T))

/-- Defining formula for `kineticResponseCLM`. -/
theorem kineticResponseCLM_def
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    kineticResponseCLM R ρ u T Linv = (collisionInvariantSubspace R ρ u T)ᗮ.subtypeL.comp
      (Linv.comp (orthogCollProjCLM R ρ u T)) := by rfl

/-- Evaluation of `kineticResponseCLM`. -/
@[simp, grind =] theorem kineticResponseCLM_apply
    (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ)
    (h : WeightedVelL2 R ρ u T) : kineticResponseCLM R ρ u T Linv h =
      (Linv (orthogCollProjCLM R ρ u T h) : WeightedVelL2 R ρ u T) := by rfl
end FredholmDefs

section FredholmTheorems
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T}
  {Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ}

/-- Exact nullspace identity from `IsFredholmPseudoinverse`. -/
theorem IsFredholmPseudoinverse.ker_eq (hF : IsFredholmPseudoinverse R ρ u T L Linv) :
    L.ker = collisionInvariantSubspace R ρ u T :=
  ((isFredholmPseudoinverse_iff R ρ u T L Linv).mp hF).1

/-- Exact range identity `range L = N(L)ᗮ` from `IsFredholmPseudoinverse`. -/
theorem IsFredholmPseudoinverse.range_eq (hF : IsFredholmPseudoinverse R ρ u T L Linv) :
    LinearMap.range L.toFun = (collisionInvariantSubspace R ρ u T)ᗮ :=
  ((isFredholmPseudoinverse_iff R ρ u T L Linv).mp hF).2.1

/-- Domain membership `(Linv h : WeightedVelL2 R ρ u T) ∈ L.domain`. -/
theorem IsFredholmPseudoinverse.mem_domain (hF : IsFredholmPseudoinverse R ρ u T L Linv)
    (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) : (Linv h : WeightedVelL2 R ρ u T) ∈ L.domain :=
  (((isFredholmPseudoinverse_iff R ρ u T L Linv).mp hF).2.2.1 h).1

/-- Right-inverse identity `L (Linv h) = h` under `IsFredholmPseudoinverse`. -/
theorem IsFredholmPseudoinverse.apply_linv (hF : IsFredholmPseudoinverse R ρ u T L Linv)
    (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    L ⟨Linv h, hF.mem_domain h⟩ = (h : WeightedVelL2 R ρ u T) :=
  (((isFredholmPseudoinverse_iff R ρ u T L Linv).mp hF).2.2.1 h).2

/-- Left-inverse identity `Linv ⟨L g, hLg⟩ = ⟨g, hg⟩` under `IsFredholmPseudoinverse`. -/
theorem IsFredholmPseudoinverse.linv_apply (hF : IsFredholmPseudoinverse R ρ u T L Linv)
    (g : L.domain) (hg : (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ)
    (hLg : L g ∈ (collisionInvariantSubspace R ρ u T)ᗮ) : Linv ⟨L g, hLg⟩ = ⟨g, hg⟩ :=
  ((isFredholmPseudoinverse_iff R ρ u T L Linv).mp hF).2.2.2 g hg hLg

/-- **Constructive spectral-gap pseudoinverse satisfies `IsFredholmPseudoinverse`**. -/
theorem isFredholmPseudoinverse_spectralGap {lam₀ : ℝ}
    (hSA : IsSelfAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L)
    (hGap : IsSpectralGapCoercive R ρ u T L lam₀) :
    IsFredholmPseudoinverse R ρ u T L (spectralGapPseudoinverse hSA hNull hGap) := by
  let hSym := isFormalAdjoint_of_isSelfAdjoint hSA
  refine (isFredholmPseudoinverse_iff R ρ u T L _).mpr
    ⟨ker_eq_collisionInvariantSubspace_of_spectralGap hNull hGap,
      le_antisymm (range_le_collisionInvariantSubspace_orthogonal hSym hNull)
        (fun h hh ↦ ⟨⟨_, spectralGapPseudoinverse_mem_domain hSA hNull hGap ⟨h, hh⟩⟩,
          apply_spectralGapPseudoinverse hSA hNull hGap ⟨h, hh⟩⟩),
      fun h ↦ ⟨_, apply_spectralGapPseudoinverse hSA hNull hGap h⟩,
      fun g hg hLg ↦ spectralGapPseudoinverse_apply_of_mem_orthog hSA hNull hGap g hg hLg⟩

/-- **Uniqueness of the Fredholm pseudoinverse**. -/
theorem IsFredholmPseudoinverse.unique
    {Linv₁ Linv₂ : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ]
      ↥(collisionInvariantSubspace R ρ u T)ᗮ}
    (hF₁ : IsFredholmPseudoinverse R ρ u T L Linv₁)
    (hF₂ : IsFredholmPseudoinverse R ρ u T L Linv₂) : Linv₁ = Linv₂ :=
  ContinuousLinearMap.ext fun h ↦ by
    have hLg : L ⟨Linv₁ h, hF₁.mem_domain h⟩ ∈ (collisionInvariantSubspace R ρ u T)ᗮ :=
      (hF₁.apply_linv h).symm ▸ h.2
    have hleft := hF₂.linv_apply ⟨Linv₁ h, hF₁.mem_domain h⟩ (Linv₁ h).2 hLg
    rwa [show (⟨L ⟨Linv₁ h, hF₁.mem_domain h⟩, hLg⟩ :
      ↥(collisionInvariantSubspace R ρ u T)ᗮ) = h from Subtype.ext (hF₁.apply_linv h),
      eq_comm] at hleft

private lemma measurable_ennreal_inv_maxwellianRT :
    Measurable (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) :=
  (measurable_maxwellianRT R ρ u T).inv.ennreal_ofReal

/-- Lebesgue integrability of `v ↦ h v * φ v * (maxwellianRT R ρ u T v)⁻¹` (`R, ρ, T > 0`). -/
theorem integrable_mul_inv_maxwellianRT (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (h φ : WeightedVelL2 R ρ u T) :
    Integrable (fun v ↦ h v * φ v * (maxwellianRT R ρ u T v)⁻¹) volume := by
  have hinner : Integrable (fun v ↦ h v * φ v)
      (volume.withDensity fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) := by
    change Integrable (fun v ↦ h v * φ v) (velWeightMeasure R ρ u T)
    refine (L2.integrable_inner h φ).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integrable_withDensity_iff measurable_ennreal_inv_maxwellianRT
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hinner
  refine hinner.congr (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (maxwellianRT_nonneg hR.le hρ.le hT.le v)), mul_comm]

/-- Lebesgue integrability of `v ↦ h v * φ v / maxwellianRT R ρ u T v` (`R, ρ, T > 0`). -/
theorem integrable_mul_div_maxwellianRT (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (h φ : WeightedVelL2 R ρ u T) :
    Integrable (fun v ↦ h v * φ v / maxwellianRT R ρ u T v) volume := by
  simpa only [div_eq_mul_inv] using integrable_mul_inv_maxwellianRT hR hρ hT h φ

/-- Inner product in `WeightedVelL2 R ρ u T` equals `∫ h(v) φ(v) M(v)⁻¹ dv`. -/
theorem inner_eq_integral_mul_inv_maxwellianRT (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (h φ : WeightedVelL2 R ρ u T) : ⟪h, φ⟫_ℝ = ∫ v, h v * φ v * (maxwellianRT R ρ u T v)⁻¹ := by
  have hwd : ∫ v, ⟪h v, φ v⟫_ℝ ∂velWeightMeasure R ρ u T = ∫ v, ⟪h v, φ v⟫_ℝ
      ∂(volume.withDensity fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) := rfl
  rw [L2.inner_def, hwd, integral_withDensity_eq_integral_toReal_smul
    measurable_ennreal_inv_maxwellianRT
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
  rw [RCLike.inner_apply, conj_trivial, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (maxwellianRT_nonneg hR.le hρ.le hT.le v))]; ring

/-- Inner product in `WeightedVelL2 R ρ u T` equals `∫ h(v) φ(v) / M(v) dv`. -/
theorem inner_eq_integral_div_maxwellianRT (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (h φ : WeightedVelL2 R ρ u T) : ⟪h, φ⟫_ℝ = ∫ v, h v * φ v / maxwellianRT R ρ u T v := by
  simpa only [div_eq_mul_inv] using inner_eq_integral_mul_inv_maxwellianRT hR hρ hT h φ

/-- **Fredholm solvability (`L g = h` in `N(L)ᗮ`)**: solvable iff `h ∈ N(L)ᗮ`. -/
theorem fredholm_solvable_iff_orthogonal (hF : IsFredholmPseudoinverse R ρ u T L Linv)
    (h : WeightedVelL2 R ρ u T) :
    (∃ g : L.domain,
      (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧ L g = h) ↔
      h ∈ (collisionInvariantSubspace R ρ u T)ᗮ :=
  ⟨fun ⟨g, _, hLg⟩ ↦ hLg ▸ hF.range_eq ▸ ⟨g, rfl⟩,
   fun hh ↦ ⟨⟨Linv ⟨h, hh⟩, hF.mem_domain ⟨h, hh⟩⟩, (Linv ⟨h, hh⟩).2, hF.apply_linv ⟨h, hh⟩⟩⟩

/-- **Fredholm integral solvability (division form)**: solvable iff `∫ h φ / M = 0` on `N(L)`. -/
theorem fredholm_solvable_iff_integral_eq_zero (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) (h : WeightedVelL2 R ρ u T) :
    (∃ g : L.domain,
      (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧ L g = h) ↔
      ∀ φ : WeightedVelL2 R ρ u T, φ ∈ collisionInvariantSubspace R ρ u T →
        ∫ v, h v * φ v / maxwellianRT R ρ u T v = 0 := by
  rw [fredholm_solvable_iff_orthogonal hF, Submodule.mem_orthogonal]
  exact forall₂_congr fun φ _ ↦ by
    rw [real_inner_comm, inner_eq_integral_div_maxwellianRT hR hρ hT h φ]

/-- **Fredholm integral solvability (`M⁻¹` form)**: solvable iff `∫ h φ M⁻¹ dv = 0` on `N(L)`. -/
theorem fredholm_solvable_iff_integral_mul_inv_eq_zero (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) (h : WeightedVelL2 R ρ u T) :
    (∃ g : L.domain,
      (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧ L g = h) ↔
      ∀ φ : WeightedVelL2 R ρ u T, φ ∈ collisionInvariantSubspace R ρ u T →
        ∫ v, h v * φ v * (maxwellianRT R ρ u T v)⁻¹ = 0 := by
  simpa only [div_eq_mul_inv] using fredholm_solvable_iff_integral_eq_zero hR hρ hT hF h

/-- **Unique solvability in `N(L)ᗮ`**: for `h ∈ N(L)ᗮ`, `∃! g : L.domain, g ∈ N(L)ᗮ ∧ L g = h`. -/
theorem existsUnique_orthog_apply_eq (hF : IsFredholmPseudoinverse R ρ u T L Linv)
    {h : WeightedVelL2 R ρ u T} (hh : h ∈ (collisionInvariantSubspace R ρ u T)ᗮ) :
    ∃! g : L.domain,
      (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧ L g = h := by
  refine ⟨⟨Linv ⟨h, hh⟩, hF.mem_domain ⟨h, hh⟩⟩, ⟨(Linv ⟨h, hh⟩).2, hF.apply_linv ⟨h, hh⟩⟩, ?_⟩
  rintro g ⟨hg, rfl⟩
  exact Subtype.ext (congrArg
    (Subtype.val : ↥(collisionInvariantSubspace R ρ u T)ᗮ → WeightedVelL2 R ρ u T)
    (hF.linv_apply g hg hh).symm)

section KineticResponseBasic
variable (R ρ u T Linv)

/-- On `N(L)ᗮ`, `orthogCollProjCLM` acts as the identity subtype inclusion. -/
theorem orthogCollProjCLM_eq_of_mem_orthog {h : WeightedVelL2 R ρ u T}
    (hh : h ∈ (collisionInvariantSubspace R ρ u T)ᗮ) : orthogCollProjCLM R ρ u T h = ⟨h, hh⟩ :=
  Subtype.ext <| by
    rw [coe_orthogCollProjCLM_apply, (collProj_eq_zero_iff R ρ u T).mpr hh, sub_zero]

/-- Pointwise non-expansiveness `‖orthogCollProjCLM R ρ u T h‖ ≤ ‖h‖`. -/
theorem norm_orthogCollProjCLM_apply_le (h : WeightedVelL2 R ρ u T) :
    ‖orthogCollProjCLM R ρ u T h‖ ≤ ‖h‖ := by
  change ‖(orthogCollProjCLM R ρ u T h).1‖ ≤ ‖h‖
  rw [coe_orthogCollProjCLM_apply]; exact sub_collProj_norm_le R ρ u T h

/-- Operator-norm bound `‖orthogCollProjCLM R ρ u T‖ ≤ 1`. -/
theorem norm_orthogCollProjCLM_le : ‖orthogCollProjCLM R ρ u T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
    simpa only [one_mul] using norm_orthogCollProjCLM_apply_le R ρ u T h

/-- `kineticResponseCLM` maps every source `h` into `N(L)ᗮ`. -/
theorem kineticResponseCLM_apply_mem_orthog (h : WeightedVelL2 R ρ u T) :
    kineticResponseCLM R ρ u T Linv h ∈ (collisionInvariantSubspace R ρ u T)ᗮ :=
  (Linv (orthogCollProjCLM R ρ u T h)).2

/-- `collProj` vanishes on the output of `kineticResponseCLM`: `Π (ℛ_L h) = 0`. -/
theorem collProj_kineticResponseCLM (h : WeightedVelL2 R ρ u T) :
    collProj R ρ u T (kineticResponseCLM R ρ u T Linv h) = 0 :=
  (collProj_eq_zero_iff R ρ u T).mpr (kineticResponseCLM_apply_mem_orthog R ρ u T Linv h)

/-- `kineticResponseCLM` annihilates `collProj`: `ℛ_L (Π h) = 0`. -/
theorem kineticResponseCLM_collProj (h : WeightedVelL2 R ρ u T) :
    kineticResponseCLM R ρ u T Linv (collProj R ρ u T h) = 0 := by
  rw [kineticResponseCLM_apply, show orthogCollProjCLM R ρ u T (collProj R ρ u T h) = 0 from
    Subtype.ext (by simp [coe_orthogCollProjCLM_apply]), map_zero, Submodule.coe_zero]

/-- Operator composition `(kineticResponseCLM ...).comp (collProj ...) = 0`. -/
theorem kineticResponseCLM_comp_collProj :
    (kineticResponseCLM R ρ u T Linv).comp (collProj R ρ u T) = 0 :=
  ContinuousLinearMap.ext (kineticResponseCLM_collProj R ρ u T Linv)

/-- On `N(L)ᗮ`, `kineticResponseCLM` agrees with `Linv`: `ℛ_L h = L⁻¹ h`. -/
theorem kineticResponseCLM_eq_linv_of_mem_orthog {h : WeightedVelL2 R ρ u T}
    (hh : h ∈ (collisionInvariantSubspace R ρ u T)ᗮ) :
    kineticResponseCLM R ρ u T Linv h = (Linv ⟨h, hh⟩ : WeightedVelL2 R ρ u T) := by
  rw [kineticResponseCLM_apply, orthogCollProjCLM_eq_of_mem_orthog R ρ u T hh]

/-- Pointwise operator-norm bound `‖ℛ_L h‖ ≤ ‖Linv‖ * ‖h‖`. -/
theorem norm_kineticResponseCLM_apply_le (h : WeightedVelL2 R ρ u T) :
    ‖kineticResponseCLM R ρ u T Linv h‖ ≤ ‖Linv‖ * ‖h‖ := by
  rw [kineticResponseCLM_apply]
  exact (ContinuousLinearMap.le_opNorm Linv _).trans
    (mul_le_mul_of_nonneg_left (norm_orthogCollProjCLM_apply_le R ρ u T h) (norm_nonneg Linv))

/-- Operator-norm bound `‖kineticResponseCLM R ρ u T Linv‖ ≤ ‖Linv‖`. -/
theorem norm_kineticResponseCLM_le : ‖kineticResponseCLM R ρ u T Linv‖ ≤ ‖Linv‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Linv)
    (norm_kineticResponseCLM_apply_le R ρ u T Linv)

/-- Exact operator-norm identity `‖kineticResponseCLM R ρ u T Linv‖ = ‖Linv‖`. -/
theorem norm_kineticResponseCLM_eq : ‖kineticResponseCLM R ρ u T Linv‖ = ‖Linv‖ :=
  le_antisymm (norm_kineticResponseCLM_le R ρ u T Linv)
    (ContinuousLinearMap.opNorm_le_bound Linv (norm_nonneg _) fun y ↦ by
      calc ‖Linv y‖ = ‖kineticResponseCLM R ρ u T Linv y.1‖ := by
            rw [kineticResponseCLM_eq_linv_of_mem_orthog R ρ u T Linv y.2]; rfl
        _ ≤ ‖kineticResponseCLM R ρ u T Linv‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y.1)
end KineticResponseBasic

/-- Uniform operator-norm bound `‖kineticResponseCLM R ρ u T Linv‖ ≤ C_inv`. -/
theorem norm_kineticResponseCLM_le_of_le {C_inv : ℝ} (hC : ‖Linv‖ ≤ C_inv) :
    ‖kineticResponseCLM R ρ u T Linv‖ ≤ C_inv :=
  (norm_kineticResponseCLM_le R ρ u T Linv).trans hC

/-- Domain membership `kineticResponseCLM R ρ u T Linv h ∈ L.domain`. -/
theorem IsFredholmPseudoinverse.kineticResponseCLM_mem_domain
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) (h : WeightedVelL2 R ρ u T) :
    kineticResponseCLM R ρ u T Linv h ∈ L.domain := hF.mem_domain (orthogCollProjCLM R ρ u T h)

/-- **Projected kinetic equation (`L (ℛ_L h) = h - Π h`)**. -/
theorem IsFredholmPseudoinverse.apply_kineticResponseCLM
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) (h : WeightedVelL2 R ρ u T) :
    L ⟨kineticResponseCLM R ρ u T Linv h, hF.kineticResponseCLM_mem_domain h⟩ =
      h - collProj R ρ u T h := hF.apply_linv (orthogCollProjCLM R ρ u T h)

/-- **Exact Chapman--Enskog inversion under Euler compatibility (`Π h = 0`)**: `L (ℛ_L h) = h`. -/
theorem IsFredholmPseudoinverse.apply_kineticResponseCLM_of_collProj_eq_zero
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) {h : WeightedVelL2 R ρ u T}
    (hh : collProj R ρ u T h = 0) :
    L ⟨kineticResponseCLM R ρ u T Linv h, hF.kineticResponseCLM_mem_domain h⟩ = h := by
  rw [hF.apply_kineticResponseCLM, hh, sub_zero]

/-- **Uniqueness of `f^{(1)} = ℛ_L h`** under `Π h = 0`. -/
theorem IsFredholmPseudoinverse.eq_kineticResponseCLM_of_apply_eq
    (hF : IsFredholmPseudoinverse R ρ u T L Linv) {h : WeightedVelL2 R ρ u T}
    (hh : collProj R ρ u T h = 0) (g : L.domain)
    (hg : (g : WeightedVelL2 R ρ u T) ∈ (collisionInvariantSubspace R ρ u T)ᗮ) (hLg : L g = h) :
    (g : WeightedVelL2 R ρ u T) = kineticResponseCLM R ρ u T Linv h := by
  have hh_orth := (collProj_eq_zero_iff R ρ u T).mp hh
  have hleft := hF.linv_apply g hg (hLg ▸ hh_orth)
  rw [show (⟨L g, hLg ▸ hh_orth⟩ : ↥(collisionInvariantSubspace R ρ u T)ᗮ) = ⟨h, hh_orth⟩ from
    Subtype.ext hLg] at hleft
  rw [kineticResponseCLM_eq_linv_of_mem_orthog R ρ u T Linv hh_orth]
  exact congrArg Subtype.val hleft.symm
end FredholmTheorems

/-! ### 4. Unitary Conjugation to `L²_v(ℝ^d, dv)` and Common-Domain Perturbation Continuity -/

section Conjugation
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
  (Linv : ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ)

/-- Unitary conjugation of `kineticResponseCLM` to `Lp ℝ 2 volume` via `velWeightedToL2Vol`. -/
def kineticResponseL2Vol : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (velWeightedToL2Vol hR hρ hT).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((kineticResponseCLM R ρ u T Linv).comp
      (velWeightedToL2Vol hR hρ hT).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Defining formula for `kineticResponseL2Vol`. -/
theorem kineticResponseL2Vol_def : kineticResponseL2Vol hR hρ hT Linv =
    (velWeightedToL2Vol hR hρ hT).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((kineticResponseCLM R ρ u T Linv).comp
        (velWeightedToL2Vol hR hρ hT).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rfl

/-- Pointwise evaluation of `kineticResponseL2Vol`. -/
@[simp, grind =] theorem kineticResponseL2Vol_apply
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    kineticResponseL2Vol hR hρ hT Linv f = velWeightedToL2Vol hR hρ hT
      (kineticResponseCLM R ρ u T Linv ((velWeightedToL2Vol hR hρ hT).symm f)) := by rfl

/-- Unitary conjugation preserves the operator norm. -/
theorem norm_kineticResponseL2Vol :
    ‖kineticResponseL2Vol hR hρ hT Linv‖ = ‖kineticResponseCLM R ρ u T Linv‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_)
  · rw [kineticResponseL2Vol_apply, (velWeightedToL2Vol hR hρ hT).norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [(velWeightedToL2Vol hR hρ hT).symm.norm_map])
  · rw [show kineticResponseCLM R ρ u T Linv g = (velWeightedToL2Vol hR hρ hT).symm
        (kineticResponseL2Vol hR hρ hT Linv (velWeightedToL2Vol hR hρ hT g)) by
      simp [kineticResponseL2Vol_apply], (velWeightedToL2Vol hR hρ hT).symm.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [(velWeightedToL2Vol hR hρ hT).norm_map])

/-- Exact operator-norm identity `‖kineticResponseL2Vol hR hρ hT Linv‖ = ‖Linv‖`. -/
theorem norm_kineticResponseL2Vol_eq_norm_linv : ‖kineticResponseL2Vol hR hρ hT Linv‖ = ‖Linv‖ :=
  (norm_kineticResponseL2Vol hR hρ hT Linv).trans (norm_kineticResponseCLM_eq R ρ u T Linv)

/-- Operator-norm bound `‖kineticResponseL2Vol hR hρ hT Linv‖ ≤ ‖Linv‖`. -/
theorem norm_kineticResponseL2Vol_le : ‖kineticResponseL2Vol hR hρ hT Linv‖ ≤ ‖Linv‖ :=
  (norm_kineticResponseL2Vol_eq_norm_linv hR hρ hT Linv).le
end Conjugation

/-- **Second-resolvent / common-domain inverse difference identity**. -/
theorem sub_commonDomain_inverse_apply {H W : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] {D : Submodule ℝ H}
    (A B : D →ₗ[ℝ] W) (A_inv B_inv : W →L[ℝ] H)
    (hA_dom : ∀ w : W, A_inv w ∈ D) (hA_right : ∀ w : W, A ⟨A_inv w, hA_dom w⟩ = w)
    (hB_left : ∀ x : D, B_inv (B x) = (x : H)) (w : W) :
    (B_inv - A_inv) w = B_inv (A ⟨A_inv w, hA_dom w⟩ - B ⟨A_inv w, hA_dom w⟩) := by
  rw [sub_apply, map_sub, hA_right w, hB_left ⟨A_inv w, hA_dom w⟩]

/-- **Common-domain perturbation bound**: `‖B_inv - A_inv‖ ≤ ‖B_inv‖ * δ * ‖A_inv‖`. -/
theorem norm_sub_commonDomain_inverse_le {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Submodule ℝ H}
    (A B : D →ₗ[ℝ] W) (A_inv B_inv : W →L[ℝ] H)
    (hA_dom : ∀ w : W, A_inv w ∈ D) (hA_right : ∀ w : W, A ⟨A_inv w, hA_dom w⟩ = w)
    (hB_left : ∀ x : D, B_inv (B x) = (x : H)) {δ : ℝ}
    (hδ : ∀ x : D, ‖B x - A x‖ ≤ δ * ‖(x : H)‖) : ‖B_inv - A_inv‖ ≤ ‖B_inv‖ * δ * ‖A_inv‖ := by
  by_cases hA0 : A_inv = 0
  · have hW0 (w : W) : w = 0 := by
      have hw := hA_right w
      rwa [show (⟨A_inv w, hA_dom w⟩ : D) = 0 from Subtype.ext (by simp [hA0]), map_zero,
        eq_comm] at hw
    rw [show B_inv - A_inv = 0 from ContinuousLinearMap.ext fun w ↦ by
      rw [hW0 w, map_zero, zero_apply], hA0, norm_zero, mul_zero]
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, A_inv w₀ ≠ 0 := by
      by_contra! h; exact hA0 (ContinuousLinearMap.ext h)
    have hδ_nn : 0 ≤ δ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hδ ⟨A_inv w₀, hA_dom w₀⟩)) (norm_pos_iff.mpr hw₀)
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (norm_nonneg B_inv) hδ_nn) (norm_nonneg A_inv)) fun w ↦ ?_
    rw [sub_commonDomain_inverse_apply A B A_inv B_inv hA_dom hA_right hB_left w]
    calc ‖B_inv (A ⟨A_inv w, hA_dom w⟩ - B ⟨A_inv w, hA_dom w⟩)‖
        ≤ ‖B_inv‖ * ‖B ⟨A_inv w, hA_dom w⟩ - A ⟨A_inv w, hA_dom w⟩‖ := by
          rw [norm_sub_rev]; exact ContinuousLinearMap.le_opNorm B_inv _
      _ ≤ ‖B_inv‖ * (δ * (‖A_inv‖ * ‖w‖)) := mul_le_mul_of_nonneg_left
          ((hδ ⟨A_inv w, hA_dom w⟩).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.le_opNorm A_inv w) hδ_nn)) (norm_nonneg B_inv)
      _ = ‖B_inv‖ * δ * ‖A_inv‖ * ‖w‖ := by ring

/-- **Operator-norm continuity of `x ↦ L_x⁻¹` under common-domain perturbation continuity**. -/
theorem continuousAt_commonDomain_inverse {X H W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : Submodule ℝ H} (A : X → D →ₗ[ℝ] W) (A_inv : X → W →L[ℝ] H)
    (hdom : ∀ x w, A_inv x w ∈ D) (hright : ∀ x w, A x ⟨A_inv x w, hdom x w⟩ = w)
    (hleft : ∀ x (u : D), A_inv x (A x u) = (u : H)) {x₀ : X}
    (hcont : ∀ δ : ℝ, 0 < δ → ∀ᶠ x in nhds x₀, ∀ u : D, ‖A x u - A x₀ u‖ ≤ δ * ‖(u : H)‖) :
    ContinuousAt A_inv x₀ := by
  rw [Metric.continuousAt_iff']; intro ε hε
  let M : ℝ := ‖A_inv x₀‖ + 1; have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / (2 * M)) (ε / (4 * M ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [hcont δ hδ_pos] with x hx
  have hsub := norm_sub_commonDomain_inverse_le (A x₀) (A x) (A_inv x₀) (A_inv x)
    (hdom x₀) (hright x₀) (hleft x) hx
  have htri : ‖A_inv x‖ ≤ ‖A_inv x₀‖ + ‖A_inv x - A_inv x₀‖ := by
    simpa only [add_sub_cancel] using norm_add_le (A_inv x₀) (A_inv x - A_inv x₀)
  have hδ0 : δ * ‖A_inv x₀‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (show ‖A_inv x₀‖ ≤ M by linarith) hδ_pos.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le).trans_eq (by field_simp))
  have hstep : ‖A_inv x - A_inv x₀‖ ≤ (‖A_inv x₀‖ + ‖A_inv x - A_inv x₀‖) * (δ * ‖A_inv x₀‖) :=
    hsub.trans ((by ring : ‖A_inv x‖ * δ * ‖A_inv x₀‖ = ‖A_inv x‖ * (δ * ‖A_inv x₀‖)).le.trans
      (mul_le_mul_of_nonneg_right htri (mul_nonneg hδ_pos.le (norm_nonneg _))))
  have hhalf : (1 / 2) * ‖A_inv x - A_inv x₀‖ ≤ δ * M ^ 2 :=
    (show (1 / 2) * ‖A_inv x - A_inv x₀‖ ≤ δ * ‖A_inv x₀‖ ^ 2 by
      nlinarith [norm_nonneg (A_inv x - A_inv x₀)]).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [norm_nonneg (A_inv x₀), show ‖A_inv x₀‖ ≤ M by linarith]) hδ_pos.le)
  have h4 : δ * M ^ 2 ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg M)).trans_eq (by field_simp)
  rw [dist_eq_norm]; linarith

/-- **Joint non-vacuity witness on `WeightedVelL2 R ρ u T`** (`1 ≤ d`, `R, ρ, T, lam₀ > 0`). -/
theorem exists_selfAdjoint_spectralGap_collisionOperator {d : ℕ} (hd : 1 ≤ d)
    {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T lam₀ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (hlam₀ : 0 < lam₀) :
    ∃ (L : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T)
      (hSA : IsSelfAdjoint L) (hNull : IsCollisionInvariantNullOn R ρ u T L)
      (hGap : IsSpectralGapCoercive R ρ u T L lam₀),
      L ≠ 0 ∧ ‖spectralGapPseudoinverse hSA hNull hGap‖ = lam₀⁻¹ := by
  let B := (-lam₀) • (ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T)
  let L := B.toLinearMap.toPMap ⊤
  have hB_sa : IsSelfAdjoint B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    fun x y ↦ by
      change ⟪(-lam₀) • (x - collProj R ρ u T x), y⟫_ℝ = ⟪x, (-lam₀) • (y - collProj R ρ u T y)⟫_ℝ
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        collProj_isSymmetric R ρ u T x y, conj_trivial]
  have hSA : IsSelfAdjoint L := LinearPMap.isSelfAdjoint_def.mpr <| by
    simpa only [L, ContinuousLinearMap.isSelfAdjoint_iff'.mp hB_sa] using
      B.toPMap_adjoint_eq_adjoint_toPMap_of_dense (p := ⊤) dense_univ
  have hNull : IsCollisionInvariantNullOn R ρ u T L :=
    (isCollisionInvariantNullOn_iff R ρ u T L).mpr fun φ hφ ↦
      L.mem_ker_iff.mpr ⟨⟨φ, Submodule.mem_top⟩, rfl, by
        change (-lam₀) • (φ - collProj R ρ u T φ) = 0
        rw [(collProj_eq_self_iff hR hρ hT).mpr hφ, sub_self, smul_zero]⟩
  have hGap : IsSpectralGapCoercive R ρ u T L lam₀ :=
    (isSpectralGapCoercive_iff R ρ u T L lam₀).mpr ⟨hlam₀, fun g hg ↦ by
      have hLg : L g = (-lam₀) • g.1 := by
        change (-lam₀) • (g.1 - collProj R ρ u T g.1) = _
        rw [(collProj_eq_zero_iff R ρ u T).mpr hg, sub_zero]
      rw [hLg, neg_smul, neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq]⟩
  obtain ⟨w, hw_ne, hw_orth⟩ :=
    exists_nonzero_mem_collisionInvariantSubspace_orthogonal hd hR hρ hT
  have hLw : L ⟨w, Submodule.mem_top⟩ = (-lam₀) • w := by
    change (-lam₀) • (w - collProj R ρ u T w) = _
    rw [(collProj_eq_zero_iff R ρ u T).mpr hw_orth, sub_zero]
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hz := (by rintro _ rfl _; rfl : ∀ A : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T,
      A = 0 → ∀ g : A.domain, A g = 0) L h0 ⟨w, Submodule.mem_top⟩
    rw [hLw, smul_eq_zero] at hz; exact hz.elim (fun h ↦ by linarith) hw_ne
  let w_sub : ↥(collisionInvariantSubspace R ρ u T)ᗮ := ⟨w, hw_orth⟩
  have hLw_orth := hLw ▸ Submodule.smul_mem _ (-lam₀) hw_orth
  have hleft := (isFredholmPseudoinverse_spectralGap hSA hNull hGap).linv_apply
    ⟨w, Submodule.mem_top⟩ hw_orth hLw_orth
  rw [show (⟨L ⟨w, Submodule.mem_top⟩, hLw_orth⟩ : ↥(collisionInvariantSubspace R ρ u T)ᗮ) =
    (-lam₀) • w_sub from Subtype.ext hLw, map_smul] at hleft
  have hnorm_eq := congrArg Norm.norm hleft
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hlam₀] at hnorm_eq
  have hw_pos : 0 < ‖w_sub‖ := norm_pos_iff.mpr fun h0 ↦ hw_ne (congrArg Subtype.val h0)
  refine ⟨L, hSA, hNull, hGap, hL_ne, le_antisymm
    (norm_spectralGapPseudoinverse_le hSA hNull hGap)
    ((inv_le_iff_one_le_mul₀ hlam₀).mpr (le_of_mul_le_mul_right ?_ hw_pos))⟩
  calc 1 * ‖w_sub‖ = lam₀ * ‖spectralGapPseudoinverse hSA hNull hGap w_sub‖ := by linarith
    _ ≤ lam₀ * (‖spectralGapPseudoinverse hSA hNull hGap‖ * ‖w_sub‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w_sub) hlam₀.le
    _ = ‖spectralGapPseudoinverse hSA hNull hGap‖ * lam₀ * ‖w_sub‖ := by ring

end Papers.arxiv_2511_05514
