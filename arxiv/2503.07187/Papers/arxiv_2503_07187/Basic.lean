module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Regular evolution algebras are closed under subalgebras", arXiv:2503.07187v1,
   https://arxiv.org/abs/2503.07187v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic

import PaperLib.Algebra.EvolutionAlgebra.Automorphism

/-!
# One-Dimensional Subalgebras and Codimension-One Foundations

Foundational codimension-one subalgebra infrastructure and one-dimensional subalgebra
classifications for M. Ladra and A. Pérez-Rodríguez,
*Regular evolution algebras are closed under subalgebras*
(`arXiv:2503.07187v1`, `main.tex`).

## Main declarations

- **Codimension-one subalgebras, candidate subspaces, and submatrices** (`Papers.arxiv_2503_07187`):
  `IsCodimOneSubalgebra`, `isCodimOneSubalgebra_def`, `isCodimOneSubalgebra_iff`,
  `isCodimOneSubalgebra_iff_finrank_add_one`, `IsCodimOneSubalgebra.ne_top`,
  `IsCodimOneSubalgebra.mem_nontrivialSubalgebras`, `codimOneSubspace`, `codimOneSubspace_def`,
  `basis_mem_codimOneSubspace`, `mem_codimOneSubspace_self`, `mem_codimOneSubspace_iff`,
  `finrank_quot_codimOneSubspace`, `finrank_codimOneSubspace_add_one`, `codimOneSubmatrix`,
  `codimOneSubmatrix_def`, `codimOneSubmatrix_zero`, `codimOneSubmatrix_one`.
- **One-dimensional subalgebras, idempotents, and nonlinear system** (`Papers.arxiv_2503_07187`):
  `spanSingletonSubalgebra`, `IsSistSolution`, `isSistSolution_def`, `isSistSolution_iff`,
  `isSistSolution_iff_isNonzeroIdempotent`, `not_lemma1_forward_unscaled_rat`,
  `not_lemma1_backward_dim_one_rat`, `exists_isSistSolution_smul_iff`,
  `exists_oneDimSubalgebra_span_sum_iff`, `exists_oneDimSubalgebra_span_sum_iff_sq_eq`,
  `exists_nontrivialOneDimSubalgebra_span_sum_iff`, `oneDimIdempotent`, `oneDimIdempotent_mem`,
  `isNonzeroIdempotent_oneDimIdempotent`, `eq_oneDimIdempotent`, `span_oneDimIdempotent`,
  `sistSolutionsEquivOneDimSubalgebras`, `sistSolutionsEquivNontrivialOneDimSubalgebras`.

## Source correspondence

- `main.tex`:
  - Lemma 1 and Equation (1) (lines 150–166): `IsSistSolution`,
    `isSistSolution_iff_isNonzeroIdempotent`, `not_lemma1_forward_unscaled_rat`,
    `not_lemma1_backward_dim_one_rat`, `exists_oneDimSubalgebra_span_sum_iff`,
    `exists_oneDimSubalgebra_span_sum_iff_sq_eq`,
    `exists_nontrivialOneDimSubalgebra_span_sum_iff`, `sistSolutionsEquivOneDimSubalgebras`,
    `sistSolutionsEquivNontrivialOneDimSubalgebras`. See `README.md` (Note 1) for details on
    generator scaling and the `n = 1` properness boundary.
  - Equation (2) (lines 199–209): `IsCodimOneSubalgebra`, `codimOneSubspace`,
    `codimOneSubmatrix`, `mem_codimOneSubspace_iff`, `finrank_codimOneSubspace_add_one`,
    `finrank_quot_codimOneSubspace`.
-/

@[expose] public section

namespace Papers.arxiv_2503_07187

open EvolutionAlgebra

/-! ### 1. Codimension-one subalgebras, candidate subspaces, and submatrices -/

section CodimOneSubalgebra
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A non-unital `K`-subalgebra `U` of `A` has codimension one if the quotient `K`-module
`A ⧸ U.toSubmodule` has `finrank` equal to `1`. -/
def IsCodimOneSubalgebra (U : NonUnitalSubalgebra K A) : Prop :=
  Module.finrank K (A ⧸ U.toSubmodule) = 1

theorem isCodimOneSubalgebra_def (U : NonUnitalSubalgebra K A) :
    IsCodimOneSubalgebra U = (Module.finrank K (A ⧸ U.toSubmodule) = 1) := rfl

@[simp, grind =]
theorem isCodimOneSubalgebra_iff {U : NonUnitalSubalgebra K A} :
    IsCodimOneSubalgebra U ↔ Module.finrank K (A ⧸ U.toSubmodule) = 1 := Iff.rfl

/-- In a finite-dimensional algebra with basis `b : Module.Basis ι K A`, `U` has codimension one
if and only if `Module.finrank K U + 1 = Fintype.card ι`. -/
theorem isCodimOneSubalgebra_iff_finrank_add_one {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K A) (U : NonUnitalSubalgebra K A) :
    IsCodimOneSubalgebra U ↔ Module.finrank K U + 1 = Fintype.card ι := by
  have : Module.Finite K A := Module.Finite.of_basis b
  have hq := Submodule.finrank_quotient_add_finrank U.toSubmodule
  rw [Module.finrank_eq_card_basis b, U.toSubmoduleEquiv.finrank_eq] at hq
  rw [isCodimOneSubalgebra_iff]
  omega

/-- Every codimension-one non-unital subalgebra is proper (`U ≠ ⊤`). -/
theorem IsCodimOneSubalgebra.ne_top [IsScalarTower K A A] [SMulCommClass K A A]
    {U : NonUnitalSubalgebra K A} (hU : IsCodimOneSubalgebra U) : U ≠ ⊤ := by
  intro htop
  rw [htop, isCodimOneSubalgebra_iff, NonUnitalAlgebra.top_toSubmodule] at hU
  have : Subsingleton (A ⧸ (⊤ : Submodule K A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [Module.finrank_zero_of_subsingleton] at hU
  exact zero_ne_one hU

/-- In an algebra of dimension at least `2` with basis `b`, every codimension-one subalgebra is
proper and nonzero (`U ∈ NonAssocAlgebra.nontrivialSubalgebras K A`). -/
theorem IsCodimOneSubalgebra.mem_nontrivialSubalgebras {ι : Type*} [Fintype ι]
    [IsScalarTower K A A] [SMulCommClass K A A] {U : NonUnitalSubalgebra K A}
    (hU : IsCodimOneSubalgebra U) (b : Module.Basis ι K A) (hcard : 2 ≤ Fintype.card ι) :
    U ∈ NonAssocAlgebra.nontrivialSubalgebras K A := by
  refine ⟨?_, hU.ne_top⟩
  intro hbot
  rw [hbot] at hU
  have hdim := (isCodimOneSubalgebra_iff_finrank_add_one b ⊥).mp hU
  have hbot_dim : Module.finrank K (⊥ : NonUnitalSubalgebra K A) = 0 := by
    rw [← (⊥ : NonUnitalSubalgebra K A).toSubmoduleEquiv.finrank_eq,
      NonUnitalAlgebra.toSubmodule_bot, finrank_bot]
  omega

end CodimOneSubalgebra

section CodimOneSubspace

/-- Candidate codimension-one subspace `span({b i | i ≠ p ∧ i ≠ q} ∪ {v})` attached to a basis `b`,
two indices `p, q`, and a vector `v`. -/
noncomputable def codimOneSubspace {ι K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) (p q : ι) (v : A) : Submodule K A :=
  Submodule.span K ((b '' {i : ι | i ≠ p ∧ i ≠ q}) ∪ {v})

theorem codimOneSubspace_def {ι K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) (p q : ι) (v : A) :
    codimOneSubspace b p q v = Submodule.span K ((b '' {i : ι | i ≠ p ∧ i ≠ q}) ∪ {v}) := rfl

/-- Basis vectors `b i` with `i ≠ p` and `i ≠ q` belong to `codimOneSubspace b p q v`. -/
theorem basis_mem_codimOneSubspace {ι K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) {p q i : ι} (v : A) (hip : i ≠ p) (hiq : i ≠ q) :
    b i ∈ codimOneSubspace b p q v :=
  Submodule.subset_span (Or.inl ⟨i, ⟨hip, hiq⟩, rfl⟩)

/-- The distinguished vector `v` belongs to `codimOneSubspace b p q v`. -/
theorem mem_codimOneSubspace_self {ι K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) (p q : ι) (v : A) :
    v ∈ codimOneSubspace b p q v :=
  Submodule.subset_span (Or.inr rfl)

/-- Coordinate characterization of `codimOneSubspace b p q (α • b p + β • b q)` for `p ≠ q`:
`x` belongs to this subspace if and only if `(b.repr x p, b.repr x q) = (c * α, c * β)` for some
scalar `c : K`. -/
theorem mem_codimOneSubspace_iff {ι K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) {p q : ι} (hpq : p ≠ q) {α β : K} {x : A} :
    x ∈ codimOneSubspace b p q (α • b p + β • b q) ↔
      ∃ c : K, b.repr x p = c * α ∧ b.repr x q = c * β := by
  classical
  rw [codimOneSubspace_def, Submodule.span_union]
  constructor
  · intro hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hup_q : b.repr u p = 0 ∧ b.repr u q = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ b.repr y p = 0 ∧ b.repr y q = 0) ?_
        (by simp) (fun y z _ _ hy hz ↦ ⟨by simp [hy.1, hz.1], by simp [hy.2, hz.2]⟩)
        (fun r y _ hy ↦ ⟨by simp [hy.1], by simp [hy.2]⟩) hu
      rintro _ ⟨i, ⟨hip, hiq⟩, rfl⟩
      exact ⟨by simp [b.repr_self, hip.symm], by simp [b.repr_self, hiq.symm]⟩
    refine ⟨c, ?_, ?_⟩
    · simp [map_add, map_smul, b.repr_self, hup_q.1, hpq]
    · simp [map_add, map_smul, b.repr_self, hup_q.2, hpq.symm]
  · rintro ⟨c, hxp, hxq⟩
    let u : A := x - c • (α • b p + β • b q)
    have hup : b.repr u p = 0 := by
      simp [u, map_sub, map_add, map_smul, b.repr_self, hxp, hpq]
    have huq : b.repr u q = 0 := by
      simp [u, map_sub, map_add, map_smul, b.repr_self, hxq, hpq.symm]
    have hu_mem : u ∈ Submodule.span K (b '' {i : ι | i ≠ p ∧ i ≠ q}) := by
      have hsum : u = ∑ i ∈ (b.repr u).support, b.repr u i • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr u).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ <| Submodule.subset_span ?_
      have hne : b.repr u i ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact ⟨i, ⟨fun h ↦ hne (h ▸ hup), fun h ↦ hne (h ▸ huq)⟩, rfl⟩
    have hx_eq : x = u + c • (α • b p + β • b q) := (sub_add_cancel x _).symm
    rw [hx_eq]
    exact Submodule.add_mem_sup hu_mem (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

/-- Over a field `K`, for `p ≠ q` and any nonzero `v ∈ span {b p, b q}`, the quotient
`A ⧸ codimOneSubspace b p q v` has `finrank` equal to `1`. -/
theorem finrank_quot_codimOneSubspace {ι K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) {p q : ι} (hpq : p ≠ q) {v : A}
    (hv : v ∈ Submodule.span K {b p, b q}) (hv0 : v ≠ 0) :
    Module.finrank K (A ⧸ codimOneSubspace b p q v) = 1 := by
  classical
  rw [Submodule.span_insert] at hv
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h; push Not at h
    exact hv0 (by simp [h.1, h.2])
  let φ : A →ₗ[K] K :=
    β • (Finsupp.lapply p).comp b.repr.toLinearMap -
      α • (Finsupp.lapply q).comp b.repr.toLinearMap
  have hφ_apply : ∀ x : A, φ x = β * b.repr x p - α * b.repr x q := fun _ ↦ rfl
  have hker : LinearMap.ker φ = codimOneSubspace b p q (α • b p + β • b q) := by
    ext x
    rw [LinearMap.mem_ker, hφ_apply, sub_eq_zero, mem_codimOneSubspace_iff b hpq]
    constructor
    · intro hmul
      rcases hαβ with hα | hβ
      · refine ⟨b.repr x p * α⁻¹, (inv_mul_cancel_right₀ hα (b.repr x p)).symm, ?_⟩
        apply mul_left_cancel₀ hα
        calc
          α * b.repr x q = β * b.repr x p := hmul.symm
          _ = α * (b.repr x p * α⁻¹ * β) := by
            rw [mul_right_comm _ α⁻¹ β, mul_comm α _, mul_assoc, inv_mul_cancel₀ hα, mul_one,
              mul_comm]
      · by_cases hα : α = 0
        · subst hα
          simp only [zero_mul] at hmul
          have hxp0 : b.repr x p = 0 := (mul_eq_zero.mp hmul).resolve_left hβ
          refine ⟨b.repr x q * β⁻¹, ?_, (inv_mul_cancel_right₀ hβ (b.repr x q)).symm⟩
          rw [hxp0, mul_zero]
        · refine ⟨b.repr x p * α⁻¹, (inv_mul_cancel_right₀ hα (b.repr x p)).symm, ?_⟩
          apply mul_left_cancel₀ hα
          calc
            α * b.repr x q = β * b.repr x p := hmul.symm
            _ = α * (b.repr x p * α⁻¹ * β) := by
              rw [mul_right_comm _ α⁻¹ β, mul_comm α _, mul_assoc, inv_mul_cancel₀ hα, mul_one,
                mul_comm]
    · rintro ⟨c, hxp, hxq⟩
      rw [hxp, hxq]; ring
  have hsurj : Function.Surjective φ := fun r ↦ by
    rcases hαβ with hα | hβ
    · refine ⟨(-r * α⁻¹) • b q, ?_⟩
      rw [hφ_apply]
      have h1 : b.repr ((-r * α⁻¹) • b q) p = 0 := by simp [b.repr_self, hpq.symm]
      have h2 : b.repr ((-r * α⁻¹) • b q) q = -r * α⁻¹ := by simp [b.repr_self]
      rw [h1, h2, mul_zero, zero_sub, neg_mul, mul_neg, neg_neg, mul_comm r α⁻¹,
        mul_inv_cancel_left₀ hα r]
    · refine ⟨(r * β⁻¹) • b p, ?_⟩
      rw [hφ_apply]
      have h1 : b.repr ((r * β⁻¹) • b p) p = r * β⁻¹ := by simp [b.repr_self]
      have h2 : b.repr ((r * β⁻¹) • b p) q = 0 := by simp [b.repr_self, hpq]
      rw [h1, h2, mul_zero, sub_zero, mul_comm r β⁻¹, mul_inv_cancel_left₀ hβ r]
  have hequiv : (A ⧸ codimOneSubspace b p q (α • b p + β • b q)) ≃ₗ[K] K :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
  rw [hequiv.finrank_eq, Module.finrank_self]

/-- Over a field `K` on a finite index type `ι`, for `p ≠ q` and any nonzero
`v ∈ span {b p, b q}`, `Module.finrank K (codimOneSubspace b p q v) + 1 = Fintype.card ι`. -/
theorem finrank_codimOneSubspace_add_one {ι K A : Type*} [Fintype ι] [Field K]
    [AddCommGroup A] [Module K A] (b : Module.Basis ι K A) {p q : ι} (hpq : p ≠ q) {v : A}
    (hv : v ∈ Submodule.span K {b p, b q}) (hv0 : v ≠ 0) :
    Module.finrank K (codimOneSubspace b p q v) + 1 = Fintype.card ι := by
  have : Module.Finite K A := Module.Finite.of_basis b
  have hq := Submodule.finrank_quotient_add_finrank (codimOneSubspace b p q v)
  rw [finrank_quot_codimOneSubspace b hpq hv hv0, Module.finrank_eq_card_basis b, add_comm] at hq
  exact hq

end CodimOneSubspace

section CodimOneSubmatrix
variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The `(n - 2) × 2` submatrix `M_{p,q}` of `structureMatrix b` formed by columns `p` and `q` on
rows `{i : ι // i ≠ p ∧ i ≠ q}`. -/
noncomputable def codimOneSubmatrix (b : Module.Basis ι R A) (p q : ι) :
    Matrix {i : ι // i ≠ p ∧ i ≠ q} (Fin 2) R :=
  Matrix.of fun i c ↦ Fin.cases (structureMatrix b i.1 p) (fun _ ↦ structureMatrix b i.1 q) c

theorem codimOneSubmatrix_def (b : Module.Basis ι R A) (p q : ι) :
    codimOneSubmatrix b p q = Matrix.of fun i c ↦
      Fin.cases (structureMatrix b i.1 p) (fun _ ↦ structureMatrix b i.1 q) c := rfl

@[simp, grind =]
theorem codimOneSubmatrix_zero (b : Module.Basis ι R A) (p q : ι)
    (i : {i : ι // i ≠ p ∧ i ≠ q}) :
    codimOneSubmatrix b p q i 0 = structureMatrix b i.1 p := rfl

@[simp, grind =]
theorem codimOneSubmatrix_one (b : Module.Basis ι R A) (p q : ι)
    (i : {i : ι // i ≠ p ∧ i ≠ q}) :
    codimOneSubmatrix b p q i 1 = structureMatrix b i.1 q := rfl

end CodimOneSubmatrix

/-! ### 2. One-dimensional subalgebras, idempotents, and the nonlinear system -/

section SpanSingletonSubalgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The non-unital subalgebra `R ∙ u` spanned by an element `u : A` satisfying `u * u = c • u`. -/
def spanSingletonSubalgebra [IsScalarTower R A A] [SMulCommClass R A A] (u : A) (c : R)
    (hu : u * u = c • u) : NonUnitalSubalgebra R A :=
  (Submodule.span R {u}).toNonUnitalSubalgebra fun _ _ hx hy ↦ by
    obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_assoc, mul_smul_comm, hu, smul_smul, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨r₁ * (r₂ * c), mul_assoc r₁ r₂ c ▸ rfl⟩

@[simp, grind =]
theorem toSubmodule_spanSingletonSubalgebra [IsScalarTower R A A] [SMulCommClass R A A]
    (u : A) (c : R) (hu : u * u = c • u) :
    (spanSingletonSubalgebra (R := R) u c hu).toSubmodule = Submodule.span R {u} := rfl

@[simp, grind =]
theorem mem_spanSingletonSubalgebra_iff [IsScalarTower R A A] [SMulCommClass R A A]
    (u : A) (c : R) (hu : u * u = c • u) {x : A} :
    x ∈ spanSingletonSubalgebra (R := R) u c hu ↔ x ∈ Submodule.span R {u} := Iff.rfl

/-- The generator `u` belongs to `spanSingletonSubalgebra u c hu`. -/
theorem self_mem_spanSingletonSubalgebra [IsScalarTower R A A] [SMulCommClass R A A]
    (u : A) (c : R) (hu : u * u = c • u) :
    u ∈ spanSingletonSubalgebra (R := R) u c hu :=
  Submodule.subset_span (Set.mem_singleton u)

end SpanSingletonSubalgebra

/-- Over a field `K`, `spanSingletonSubalgebra u c hu` has `finrank` equal to `1` whenever
`u ≠ 0`. -/
theorem finrank_spanSingletonSubalgebra {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] {u : A} (hu0 : u ≠ 0) (c : K)
    (hu : u * u = c • u) :
    Module.finrank K (spanSingletonSubalgebra (R := K) u c hu) = 1 := by
  rw [← (spanSingletonSubalgebra (R := K) u c hu).toSubmoduleEquiv.finrank_eq,
    toSubmodule_spanSingletonSubalgebra, finrank_span_singleton hu0]

section SistSolution
variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NonUnitalNonAssocRing A]
  [Module K A]

/-- A vector `x : ι → K` is a nontrivial solution of the quadratic-linear system associated to a
basis `b` if `x ≠ 0` and `(fun i ↦ (x i) ^ 2) = (structureMatrix b).transpose⁻¹.mulVec x`. -/
def IsSistSolution (b : Module.Basis ι K A) (x : ι → K) : Prop :=
  x ≠ 0 ∧ (fun i ↦ (x i) ^ 2) = (structureMatrix b).transpose⁻¹.mulVec x

theorem isSistSolution_def (b : Module.Basis ι K A) (x : ι → K) :
    IsSistSolution b x =
      (x ≠ 0 ∧ (fun i ↦ (x i) ^ 2) = (structureMatrix b).transpose⁻¹.mulVec x) := rfl

@[simp, grind =]
theorem isSistSolution_iff (b : Module.Basis ι K A) (x : ι → K) :
    IsSistSolution b x ↔
      x ≠ 0 ∧ (fun i ↦ (x i) ^ 2) = (structureMatrix b).transpose⁻¹.mulVec x := Iff.rfl

/-- Scaling equivalence for `IsSistSolution`: `α` is a nonzero scalar multiple of a solution `x`
if and only if `α ≠ 0` and
`(fun i ↦ (α i) ^ 2) = (k : K) • (structureMatrix b).transpose⁻¹.mulVec α` for some `k : Kˣ`. -/
theorem exists_isSistSolution_smul_iff (b : Module.Basis ι K A) (α : ι → K) :
    (∃ (x : ι → K) (k : Kˣ), IsSistSolution b x ∧ α = (k : K) • x) ↔
      α ≠ 0 ∧ ∃ k : Kˣ,
        (fun i ↦ (α i) ^ 2) = (k : K) • (structureMatrix b).transpose⁻¹.mulVec α := by
  constructor
  · rintro ⟨x, k, ⟨hx0, hx⟩, rfl⟩
    refine ⟨smul_ne_zero k.ne_zero hx0, k, funext fun i ↦ ?_⟩
    have hxi := congrFun hx i
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hxi, Matrix.mulVec_smul]
    ring
  · rintro ⟨hα0, k, hα⟩
    refine ⟨((k⁻¹ : Kˣ) : K) • α, k, ⟨smul_ne_zero (k⁻¹).ne_zero hα0, funext fun i ↦ ?_⟩, ?_⟩
    · have hαi := congrFun hα i
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hαi, Matrix.mulVec_smul,
        Units.val_inv_eq_inv_val]
      have hk : (k : K) ≠ 0 := k.ne_zero
      field_simp
    · simp

end SistSolution

section PerfectSistHelpers
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma repr_sum_basis [Fintype ι] (b : Module.Basis ι K A) (x : ι → K) (j : ι) :
    b.repr (∑ i, x i • b i) j = x j := by
  classical
  simp [map_sum, b.repr_self, Finsupp.single_apply]

private lemma sum_basis_eq_zero_iff [Fintype ι] (b : Module.Basis ι K A) (x : ι → K) :
    ∑ i, x i • b i = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by simp [h]⟩
  have hj := congrArg (fun z ↦ b.repr z j) h
  rwa [repr_sum_basis, map_zero, Finsupp.zero_apply] at hj

private lemma repr_mul_self_sum_basis [Fintype ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (x : ι → K) (j : ι) :
    b.repr ((∑ i, x i • b i) * (∑ i, x i • b i)) j =
      (structureMatrix b).transpose.mulVec (fun i ↦ (x i) ^ 2) j := by
  have he := congrFun (map_mul (equivOfMatrix b hb) (∑ i, x i • b i) (∑ i, x i • b i)) j
  rw [equivOfMatrix_apply, ofMatrix_mul_apply] at he
  rw [he, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [equivOfMatrix_apply, repr_sum_basis, Matrix.transpose_apply, sq]

/-- In a finite-dimensional algebra with `2 ≤ Fintype.card ι`, every one-dimensional subalgebra is
proper and nonzero. -/
theorem mem_nontrivialSubalgebras_of_finrank_eq_one [Fintype ι] [IsScalarTower K A A]
    [SMulCommClass K A A] (b : Module.Basis ι K A) (hcard : 2 ≤ Fintype.card ι)
    {U : NonUnitalSubalgebra K A} (hdim : Module.finrank K U = 1) :
    U ∈ NonAssocAlgebra.nontrivialSubalgebras K A := by
  refine ⟨?_, ?_⟩
  · intro hbot
    rw [hbot, ← (⊥ : NonUnitalSubalgebra K A).toSubmoduleEquiv.finrank_eq,
      NonUnitalAlgebra.toSubmodule_bot, finrank_bot] at hdim
    exact zero_ne_one hdim
  · intro htop
    rw [htop, ← (⊤ : NonUnitalSubalgebra K A).toSubmoduleEquiv.finrank_eq,
      NonUnitalAlgebra.top_toSubmodule, finrank_top, Module.finrank_eq_card_basis b] at hdim
    omega

private lemma mul_self_ne_zero_of_isPerfect [Finite ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    {u : A} (hu : u ≠ 0) : u * u ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  intro h0
  have hli := linearIndependent_mul_self_of_isPerfect b hb hperf
  have hsum : u = ∑ i : ι, b.repr u i • b i := (b.sum_repr u).symm
  have hmul : u * u = ∑ i : ι, (b.repr u i) ^ 2 • (b i * b i) := by
    rw [hb.mul_eq_sum_repr]
    simp only [← sq]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_
    have hi0 : b.repr u i = 0 := by simpa [Finsupp.mem_support_iff] using hni
    simp [hi0]
  rw [h0] at hmul
  have hcoord : ∀ i : ι, (b.repr u i) ^ 2 = 0 :=
    (Fintype.linearIndependent_iff (R := K)).mp hli (fun j ↦ (b.repr u j) ^ 2) hmul.symm
  apply hu
  rw [hsum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [sq_eq_zero_iff.mp (hcoord i), zero_smul]

/-- Every one-dimensional subalgebra `U` of a finite-dimensional perfect evolution algebra contains
a unique nonzero idempotent. -/
theorem existsUnique_isNonzeroIdempotent_mem_of_finrank_eq_one [Finite ι]
    [IsScalarTower K A A] [SMulCommClass K A A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (U : NonUnitalSubalgebra K A)
    (hU : Module.finrank K U = 1) :
    ∃! u : A, u ∈ U ∧ NonAssocAlgebra.IsNonzeroIdempotent u := by
  have : Module.Finite K A := Module.Finite.of_basis b
  have hsub_dim : Module.finrank K U.toSubmodule = 1 := U.toSubmoduleEquiv.finrank_eq.trans hU
  have hne_bot : U.toSubmodule ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hsub_dim; omega
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_v : Submodule.span K {v} = U.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v _).mpr hvU)
      (by rw [finrank_span_singleton hv0, hsub_dim])
  have hvsq : v * v ∈ Submodule.span K {v} := by
    rw [hspan_v]; exact U.mul_mem hvU hvU
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hvsq
  have hk0 : k ≠ 0 := by
    rintro rfl; exact mul_self_ne_zero_of_isPerfect b hb hperf hv0 (by simpa using hk.symm)
  let u : A := k⁻¹ • v
  have huU : u ∈ U := U.toSubmodule.smul_mem k⁻¹ hvU
  have hu0 : u ≠ 0 := smul_ne_zero (inv_ne_zero hk0) hv0
  have huidem : u * u = u := by
    dsimp [u]
    rw [smul_mul_assoc, mul_smul_comm, ← hk, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hk0,
      mul_one]
  refine ⟨u, ⟨huU, hu0, huidem⟩, fun w ⟨hwU, hw0, hwidem⟩ ↦ ?_⟩
  have hspan_u : Submodule.span K {u} = U.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u _).mpr huU)
      (by rw [finrank_span_singleton hu0, hsub_dim])
  have hw_span : w ∈ Submodule.span K {u} := by rw [hspan_u]; exact hwU
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
  have hr0 : r ≠ 0 := fun hr ↦ hw0 (by simp [hr])
  have hmul_ru : (r • u) * (r • u) = (r * r) • u := by
    rw [smul_mul_assoc, mul_smul_comm, huidem, smul_smul]
  have hr_eq : (r * r - r) • u = 0 := by
    rw [sub_smul, ← hmul_ru, hwidem, sub_self]
  rcases smul_eq_zero.mp hr_eq with hsub0 | h0
  · have hr1 : r = 1 := mul_left_cancel₀ hr0 (by linear_combination hsub0)
    rw [hr1, one_smul]
  · exact (hu0 h0).elim

/-- The unique nonzero idempotent inside a one-dimensional subalgebra `U` of a finite-dimensional
perfect evolution algebra. -/
noncomputable def oneDimIdempotent [Finite ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (U : NonUnitalSubalgebra K A) (hU : Module.finrank K U = 1) : A :=
  (existsUnique_isNonzeroIdempotent_mem_of_finrank_eq_one b hb hperf U hU).choose

/-- `oneDimIdempotent` belongs to the one-dimensional subalgebra `U`. -/
theorem oneDimIdempotent_mem [Finite ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (U : NonUnitalSubalgebra K A) (hU : Module.finrank K U = 1) :
    oneDimIdempotent b hb hperf U hU ∈ U :=
  (existsUnique_isNonzeroIdempotent_mem_of_finrank_eq_one b hb hperf U hU).choose_spec.1.1

/-- `oneDimIdempotent` is a nonzero idempotent of `A`. -/
theorem isNonzeroIdempotent_oneDimIdempotent [Finite ι] [IsScalarTower K A A]
    [SMulCommClass K A A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (U : NonUnitalSubalgebra K A)
    (hU : Module.finrank K U = 1) :
    NonAssocAlgebra.IsNonzeroIdempotent (oneDimIdempotent b hb hperf U hU) :=
  (existsUnique_isNonzeroIdempotent_mem_of_finrank_eq_one b hb hperf U hU).choose_spec.1.2

/-- Any nonzero idempotent belonging to `U` equals `oneDimIdempotent`. -/
theorem eq_oneDimIdempotent [Finite ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (U : NonUnitalSubalgebra K A) (hU : Module.finrank K U = 1) {u : A} (hu : u ∈ U)
    (hidem : NonAssocAlgebra.IsNonzeroIdempotent u) :
    u = oneDimIdempotent b hb hperf U hU :=
  (existsUnique_isNonzeroIdempotent_mem_of_finrank_eq_one b hb hperf U hU).choose_spec.2 u
    ⟨hu, hidem⟩

/-- The `K`-span of `oneDimIdempotent` equals the underlying submodule of `U`. -/
theorem span_oneDimIdempotent [Finite ι] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (U : NonUnitalSubalgebra K A) (hU : Module.finrank K U = 1) :
    Submodule.span K {oneDimIdempotent b hb hperf U hU} = U.toSubmodule := by
  have : Module.Finite K A := Module.Finite.of_basis b
  exact Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ U.toSubmodule).mpr
      (oneDimIdempotent_mem b hb hperf U hU))
    (by rw [finrank_span_singleton (isNonzeroIdempotent_oneDimIdempotent b hb hperf U hU).1,
      U.toSubmoduleEquiv.finrank_eq, hU])

end PerfectSistHelpers

section PerfectSist
variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NonUnitalNonAssocRing A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

private lemma sum_basis_mul_self_eq_smul_iff (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (α : ι → K) (r : K) :
    (∑ i, α i • b i) * (∑ i, α i • b i) = r • ∑ i, α i • b i ↔
      (fun i ↦ (α i) ^ 2) = r • (structureMatrix b).transpose⁻¹.mulVec α := by
  let ω := structureMatrix b
  have hunit : IsUnit ω.transpose.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det ω).mp ((isPerfect_iff_isUnit_structureMatrix b hb).mp hperf)
  have hmulL : ω.transpose⁻¹ * ω.transpose = 1 := Matrix.nonsing_inv_mul ω.transpose hunit
  have hmulR : ω.transpose * ω.transpose⁻¹ = 1 := Matrix.mul_nonsing_inv ω.transpose hunit
  have hrepr : (∑ i, α i • b i) * (∑ i, α i • b i) = r • ∑ i, α i • b i ↔
      ω.transpose.mulVec (fun i ↦ (α i) ^ 2) = r • α := by
    constructor
    · intro h
      ext j
      have hj := congrArg (fun z ↦ b.repr z j) h
      rw [repr_mul_self_sum_basis b hb, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        repr_sum_basis] at hj
      exact hj
    · intro h
      apply b.repr.injective
      ext j
      have hj := congrFun h j
      rw [repr_mul_self_sum_basis b hb, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        repr_sum_basis]
      exact hj
  rw [hrepr]
  constructor
  · intro h
    calc
      (fun i ↦ (α i) ^ 2) = (1 : Matrix ι ι K).mulVec (fun i ↦ (α i) ^ 2) :=
        (Matrix.one_mulVec _).symm
      _ = ω.transpose⁻¹.mulVec (ω.transpose.mulVec (fun i ↦ (α i) ^ 2)) := by
        rw [Matrix.mulVec_mulVec, hmulL]
      _ = r • ω.transpose⁻¹.mulVec α := by rw [h, Matrix.mulVec_smul]
  · intro h
    calc
      ω.transpose.mulVec (fun i ↦ (α i) ^ 2) =
          ω.transpose.mulVec (r • ω.transpose⁻¹.mulVec α) := by rw [h]
      _ = r • (ω.transpose * ω.transpose⁻¹).mulVec α := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = r • α := by rw [hmulR, Matrix.one_mulVec]

/-- In a finite-dimensional perfect evolution algebra with natural basis `b`, `IsSistSolution b x`
holds if and only if `∑ i, x i • b i` is a nonzero idempotent of `A`. -/
theorem isSistSolution_iff_isNonzeroIdempotent (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (x : ι → K) :
    IsSistSolution b x ↔ NonAssocAlgebra.IsNonzeroIdempotent (∑ i, x i • b i) := by
  rw [isSistSolution_iff, NonAssocAlgebra.isNonzeroIdempotent_iff, ne_eq, ne_eq,
    sum_basis_eq_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  simpa only [one_smul] using (sum_basis_mul_self_eq_smul_iff b hb hperf x 1).symm

/-- In a finite-dimensional perfect evolution algebra, `span {∑ i, α i • b i}` is the underlying
submodule of a one-dimensional subalgebra if and only if `α = (k : K) • x` for some `x` satisfying
`IsSistSolution b x` and `k : Kˣ`. -/
theorem exists_oneDimSubalgebra_span_sum_iff (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (α : ι → K) :
    (∃ U : NonUnitalSubalgebra K A,
        Module.finrank K U = 1 ∧ U.toSubmodule = Submodule.span K {∑ i, α i • b i}) ↔
      ∃ (x : ι → K) (k : Kˣ), IsSistSolution b x ∧ α = (k : K) • x := by
  rw [exists_isSistSolution_smul_iff]
  constructor
  · rintro ⟨U, hdim, hsub⟩
    have hu0 : ∑ i, α i • b i ≠ 0 := by
      intro h0
      rw [← U.toSubmoduleEquiv.finrank_eq, hsub, h0, Submodule.span_zero_singleton,
        finrank_bot] at hdim
      exact zero_ne_one hdim
    have hα0 : α ≠ 0 := (sum_basis_eq_zero_iff b α).not.mp hu0
    have hu_mem : ∑ i, α i • b i ∈ U := by
      rw [← NonUnitalSubalgebra.mem_toSubmodule, hsub]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hsq_mem : (∑ i, α i • b i) * (∑ i, α i • b i) ∈ Submodule.span K {∑ i, α i • b i} := by
      rw [← hsub, NonUnitalSubalgebra.mem_toSubmodule]
      exact U.mul_mem hu_mem hu_mem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hsq_mem
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact mul_self_ne_zero_of_isPerfect b hb hperf hu0 (by simpa using hr.symm)
    refine ⟨hα0, Units.mk0 r hr0, ?_⟩
    exact (sum_basis_mul_self_eq_smul_iff b hb hperf α (Units.mk0 r hr0 : K)).mp hr.symm
  · rintro ⟨hα0, k, hsq⟩
    have hu0 : ∑ i, α i • b i ≠ 0 := (sum_basis_eq_zero_iff b α).not.mpr hα0
    have hmul : (∑ i, α i • b i) * (∑ i, α i • b i) = (k : K) • ∑ i, α i • b i :=
      (sum_basis_mul_self_eq_smul_iff b hb hperf α (k : K)).mpr hsq
    exact ⟨spanSingletonSubalgebra (R := K) (∑ i, α i • b i) (k : K) hmul,
      finrank_spanSingletonSubalgebra hu0 (k : K) hmul,
      toSubmodule_spanSingletonSubalgebra _ _ _⟩

/-- Equivalent scaled-system form of `exists_oneDimSubalgebra_span_sum_iff`:
`span {∑ i, α i • b i}` is a one-dimensional subalgebra if and only if `α ≠ 0` and
`(fun i ↦ (α i) ^ 2) = (k : K) • (structureMatrix b).transpose⁻¹.mulVec α` for some `k : Kˣ`. -/
theorem exists_oneDimSubalgebra_span_sum_iff_sq_eq (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) (α : ι → K) :
    (∃ U : NonUnitalSubalgebra K A,
        Module.finrank K U = 1 ∧ U.toSubmodule = Submodule.span K {∑ i, α i • b i}) ↔
      α ≠ 0 ∧ ∃ k : Kˣ,
        (fun i ↦ (α i) ^ 2) = (k : K) • (structureMatrix b).transpose⁻¹.mulVec α :=
  (exists_oneDimSubalgebra_span_sum_iff b hb hperf α).trans (exists_isSistSolution_smul_iff b α)

/-- In a perfect evolution algebra of dimension at least `2`, `span {∑ i, α i • b i}` is a proper
nonzero subalgebra if and only if `α = (k : K) • x` for some `IsSistSolution b x` and `k : Kˣ`. -/
theorem exists_nontrivialOneDimSubalgebra_span_sum_iff (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (hcard : 2 ≤ Fintype.card ι) (α : ι → K) :
    (∃ U ∈ NonAssocAlgebra.nontrivialSubalgebras K A,
        U.toSubmodule = Submodule.span K {∑ i, α i • b i}) ↔
      ∃ (x : ι → K) (k : Kˣ), IsSistSolution b x ∧ α = (k : K) • x := by
  rw [← exists_oneDimSubalgebra_span_sum_iff b hb hperf α]
  constructor
  · rintro ⟨U, ⟨hne_bot, _⟩, hsub⟩
    have hu0 : ∑ i, α i • b i ≠ 0 := fun h0 ↦
      hne_bot <| NonUnitalSubalgebra.toSubmodule_injective <| by
        rw [hsub, h0, Submodule.span_zero_singleton, NonUnitalAlgebra.toSubmodule_bot]
    exact ⟨U, by rw [← U.toSubmoduleEquiv.finrank_eq, hsub, finrank_span_singleton hu0], hsub⟩
  · exact fun ⟨U, hdim, hsub⟩ ↦
      ⟨U, mem_nontrivialSubalgebras_of_finrank_eq_one b hcard hdim, hsub⟩

/-- Canonical bijection between nontrivial solutions of the quadratic-linear system associated to
`b` and one-dimensional non-unital subalgebras of a perfect evolution algebra `A`. -/
noncomputable def sistSolutionsEquivOneDimSubalgebras (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A) :
    {x : ι → K // IsSistSolution b x} ≃
      {U : NonUnitalSubalgebra K A // Module.finrank K U = 1} where
  toFun x :=
    let hx := (isSistSolution_iff_isNonzeroIdempotent b hb hperf x.1).mp x.2
    ⟨spanSingletonSubalgebra (R := K) (∑ i, x.1 i • b i) (1 : K)
        (by rw [one_smul]; exact hx.2),
      finrank_spanSingletonSubalgebra hx.1 (1 : K) (by rw [one_smul]; exact hx.2)⟩
  invFun U :=
    let u := oneDimIdempotent b hb hperf U.1 U.2
    ⟨fun i ↦ b.repr u i, (isSistSolution_iff_isNonzeroIdempotent b hb hperf _).mpr <| by
      rw [b.sum_repr u]; exact isNonzeroIdempotent_oneDimIdempotent b hb hperf U.1 U.2⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by
    have hx := (isSistSolution_iff_isNonzeroIdempotent b hb hperf x.1).mp x.2
    let U : NonUnitalSubalgebra K A :=
      spanSingletonSubalgebra (R := K) (∑ j, x.1 j • b j) (1 : K)
        (by rw [one_smul]; exact hx.2)
    have hU : Module.finrank K U = 1 :=
      finrank_spanSingletonSubalgebra hx.1 (1 : K) (by rw [one_smul]; exact hx.2)
    have heq : ∑ j, x.1 j • b j = oneDimIdempotent b hb hperf U hU :=
      eq_oneDimIdempotent b hb hperf U hU (self_mem_spanSingletonSubalgebra _ _ _) hx
    change b.repr (oneDimIdempotent b hb hperf U hU) i = x.1 i
    rw [← heq, repr_sum_basis]
  right_inv U := Subtype.ext <| NonUnitalSubalgebra.toSubmodule_injective <| by
    dsimp only
    rw [toSubmodule_spanSingletonSubalgebra, b.sum_repr, span_oneDimIdempotent]

@[simp]
theorem sistSolutionsEquivOneDimSubalgebras_apply (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (x : {x : ι → K // IsSistSolution b x}) :
    (sistSolutionsEquivOneDimSubalgebras b hb hperf x).1 =
      spanSingletonSubalgebra (R := K) (∑ i, x.1 i • b i) (1 : K)
        (by
          rw [one_smul]
          exact ((isSistSolution_iff_isNonzeroIdempotent b hb hperf x.1).mp x.2).2) := rfl

@[simp]
theorem sistSolutionsEquivOneDimSubalgebras_symm_apply (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (U : {U : NonUnitalSubalgebra K A // Module.finrank K U = 1}) (i : ι) :
    ((sistSolutionsEquivOneDimSubalgebras b hb hperf).symm U).1 i =
      b.repr (oneDimIdempotent b hb hperf U.1 U.2) i := rfl

/-- Canonical bijection between nontrivial solutions of the quadratic-linear system and proper
nonzero one-dimensional subalgebras when `2 ≤ Fintype.card ι`. -/
noncomputable def sistSolutionsEquivNontrivialOneDimSubalgebras (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (hcard : 2 ≤ Fintype.card ι) :
    {x : ι → K // IsSistSolution b x} ≃
      {U : NonUnitalSubalgebra K A //
        U ∈ NonAssocAlgebra.nontrivialSubalgebras K A ∧ Module.finrank K U = 1} :=
  (sistSolutionsEquivOneDimSubalgebras b hb hperf).trans
    { toFun := fun U ↦ ⟨U.1, mem_nontrivialSubalgebras_of_finrank_eq_one b hcard U.2, U.2⟩
      invFun := fun U ↦ ⟨U.1, U.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem sistSolutionsEquivNontrivialOneDimSubalgebras_apply (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (hcard : 2 ≤ Fintype.card ι) (x : {x : ι → K // IsSistSolution b x}) :
    (sistSolutionsEquivNontrivialOneDimSubalgebras b hb hperf hcard x).1 =
      (sistSolutionsEquivOneDimSubalgebras b hb hperf x).1 := rfl

@[simp]
theorem sistSolutionsEquivNontrivialOneDimSubalgebras_symm_apply (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K A)
    (hcard : 2 ≤ Fintype.card ι)
    (U : {U : NonUnitalSubalgebra K A //
      U ∈ NonAssocAlgebra.nontrivialSubalgebras K A ∧ Module.finrank K U = 1}) :
    ((sistSolutionsEquivNontrivialOneDimSubalgebras b hb hperf hcard).symm U).1 =
      ((sistSolutionsEquivOneDimSubalgebras b hb hperf).symm ⟨U.1, U.2.2⟩).1 := rfl

end PerfectSist

section Lemma1BoundaryDisproofs

/-- Disproof of the unscaled forward direction on `OfMatrix (diagMatrix (Fin 2) ℚ)`: the algebra is
perfect, and for `α = ![2, 0]`, `span {∑ i, α i • b i}` is a proper nonzero one-dimensional
subalgebra even though `¬ IsSistSolution b α`. -/
theorem not_lemma1_forward_unscaled_rat :
    NonAssocAlgebra.IsPerfect ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)) ∧
      (∃ U ∈ NonAssocAlgebra.nontrivialSubalgebras ℚ (OfMatrix (diagMatrix (Fin 2) ℚ)),
        Module.finrank ℚ U = 1 ∧
          U.toSubmodule = Submodule.span ℚ
            {∑ i : Fin 2, (if i = 0 then (2 : ℚ) else 0) •
              stdBasis (diagMatrix (Fin 2) ℚ) i}) ∧
      ¬ IsSistSolution (stdBasis (diagMatrix (Fin 2) ℚ))
        (fun i : Fin 2 ↦ if i = 0 then (2 : ℚ) else 0) := by
  let ω := diagMatrix (Fin 2) ℚ
  let b := stdBasis ω
  let α : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 0
  have hsq : b 0 * b 0 = (1 : ℚ) • b 0 := by
    rw [one_smul]; refine funext fun j ↦ ?_
    rw [stdBasis_mul_self ω 0 j, stdBasis_apply]
    fin_cases j <;> simp [ω, diagMatrix_apply]
  let U : NonUnitalSubalgebra ℚ (OfMatrix ω) :=
    spanSingletonSubalgebra (R := ℚ) (b 0) (1 : ℚ) hsq
  have hU_dim : Module.finrank ℚ U = 1 := finrank_spanSingletonSubalgebra (b.ne_zero 0) 1 hsq
  have hU_nt : U ∈ NonAssocAlgebra.nontrivialSubalgebras ℚ (OfMatrix ω) :=
    mem_nontrivialSubalgebras_of_finrank_eq_one b (by simp) hU_dim
  have hα_sum : ∑ i : Fin 2, α i • b i = (2 : ℚ) • b 0 := by
    rw [Fin.sum_univ_two]; simp [α]
  have hU_span : U.toSubmodule = Submodule.span ℚ {∑ i : Fin 2, α i • b i} := by
    rw [toSubmodule_spanSingletonSubalgebra, hα_sum,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num))]
  refine ⟨isPerfect_ofMatrix_diag_fin2_rat, ⟨U, hU_nt, hU_dim, hU_span⟩, ?_⟩
  rw [isSistSolution_iff_isNonzeroIdempotent b (isNaturalBasis_stdBasis ω)
    isPerfect_ofMatrix_diag_fin2_rat, NonAssocAlgebra.isNonzeroIdempotent_iff]
  rintro ⟨_, hidem⟩; rw [hα_sum] at hidem
  have h0 := congrFun hidem 0
  simp [b, ω, ofMatrix_mul_apply, ofMatrix_smul_apply, stdBasis_apply] at h0

/-- Disproof of the `n = 1` backward direction on `OfMatrix (diagMatrix (Fin 1) ℚ)`: the algebra is
perfect and `α = fun _ ↦ 1` satisfies `IsSistSolution b α`, yet `span {∑ i, α i • b i} = ⊤` is not
a proper subalgebra. -/
theorem not_lemma1_backward_dim_one_rat :
    NonAssocAlgebra.IsPerfect ℚ (OfMatrix (diagMatrix (Fin 1) ℚ)) ∧
      IsSistSolution (stdBasis (diagMatrix (Fin 1) ℚ)) (fun _ : Fin 1 ↦ (1 : ℚ)) ∧
      ¬ ∃ U ∈ NonAssocAlgebra.nontrivialSubalgebras ℚ (OfMatrix (diagMatrix (Fin 1) ℚ)),
          U.toSubmodule = Submodule.span ℚ
            {∑ i : Fin 1, (1 : ℚ) • stdBasis (diagMatrix (Fin 1) ℚ) i} := by
  let b := stdBasis (diagMatrix (Fin 1) ℚ)
  have hperf : NonAssocAlgebra.IsPerfect ℚ (OfMatrix (diagMatrix (Fin 1) ℚ)) := by
    rw [isPerfect_ofMatrix_iff_det_ne_zero, diagMatrix_def, Matrix.det_one]
    exact one_ne_zero
  refine ⟨hperf, ?_, ?_⟩
  · rw [isSistSolution_iff_isNonzeroIdempotent b (isNaturalBasis_stdBasis _) hperf]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    refine ⟨b.ne_zero 0, funext fun j ↦ ?_⟩
    fin_cases j
    simp [b, stdBasis_apply]
  · rintro ⟨U, ⟨_, hne_top⟩, hsub⟩
    apply hne_top
    apply NonUnitalSubalgebra.toSubmodule_injective
    rw [hsub, NonUnitalAlgebra.top_toSubmodule, eq_top_iff]
    intro x _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul,
      Submodule.mem_span_singleton]
    refine ⟨x 0, funext fun j ↦ ?_⟩
    fin_cases j
    simp [stdBasis_apply, ofMatrix_smul_apply]

end Lemma1BoundaryDisproofs
end Papers.arxiv_2503_07187
