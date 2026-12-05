module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real Forms, Real Subspaces, and Real Functionals

Formalization of the definitions and Lemma `realcond` from Section 4
("$2$-strong uniqueness of a best approximation in real subspaces",
`2StrongUniquenessJATSource.tex`, lines 471–499) of Kobos and Lewicki:
- Real forms, coordinatewise real/imaginary parts, real subspaces, and real functionals relative to
  a finite complex basis (`realSpan`, `realPartOf`, `realPartOfLinearMap`, `imagPartOf`,
  `IsRealSubspaceOf`, `IsRealFunctionalOf`), and their coordinatewise counterparts on `Fin n → ℂ`
  (`IsRealVec`, `vecRe`, `vecIm`, `IsRealSubspace`, `realSlice`);
- Three-way characterization of real subspaces (`isRealSubspaceOf_tfae`, `realcond_tfae`) and dual
  annihilator characterization (`IsRealSubspaceOf.exists_dual_annihilators`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Finset

public section

/-! ### Real forms, real subspaces, and real functionals -/

/-- The real span of a complex basis `b : Module.Basis ι ℂ X`, forming the canonical real form of
`X` associated with `b`. -/
@[expose] noncomputable def realSpan {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] (b : Module.Basis ι ℂ X) : Submodule ℝ X :=
  Submodule.span ℝ (Set.range b)

theorem realSpan_def {ι X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    (b : Module.Basis ι ℂ X) :
    realSpan b = Submodule.span ℝ (Set.range b) := rfl

@[simp]
theorem mem_realSpan_iff {ι X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) {x : X} :
    x ∈ realSpan b ↔ ∀ i : ι, (b.repr x i).im = 0 := by
  constructor
  · intro hx
    rw [realSpan_def] at hx
    refine Submodule.span_induction ?_ (fun _ ↦ by simp)
      (fun _ _ _ _ hu hv i ↦ by simp [hu i, hv i]) (fun r u _ hu i ↦ ?_) hx
    · rintro _ ⟨j, rfl⟩ i
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · have hsmul : b.repr (r • u) i = (r : ℂ) * b.repr u i := by
        rw [← algebraMap_smul ℂ r u, map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl
      simp [hsmul, hu i]
  · intro him
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, realSpan_def]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hcoeff : b.repr x i = ((b.repr x i).re : ℂ) := Complex.ext rfl (by simp [him i])
    rw [hcoeff]
    change (algebraMap ℝ ℂ (b.repr x i).re) • b i ∈ Submodule.span ℝ (Set.range b)
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Coordinatewise real part of `x : X` with respect to a finite complex basis `b`. -/
@[expose] noncomputable def realPartOf {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x : X) : X :=
  ∑ i : ι, ((b.repr x i).re : ℂ) • b i

theorem realPartOf_def {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) :
    realPartOf b = fun x ↦ ∑ i : ι, ((b.repr x i).re : ℂ) • b i := rfl

@[simp]
theorem repr_realPartOf {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x : X) (i : ι) :
    b.repr (realPartOf b x) i = ((b.repr x i).re : ℂ) := by
  have h : realPartOf b x = b.equivFun.symm (fun k ↦ ((b.repr x k).re : ℂ)) :=
    (b.equivFun_symm_apply _).symm
  rw [h, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

@[simp]
theorem realPartOf_zero {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) : realPartOf b 0 = 0 := by
  apply b.repr.injective; ext i; simp

@[simp]
theorem realPartOf_add {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x y : X) :
    realPartOf b (x + y) = realPartOf b x + realPartOf b y := by
  apply b.repr.injective; ext i; simp

@[simp]
theorem realPartOf_sub {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x y : X) :
    realPartOf b (x - y) = realPartOf b x - realPartOf b y := by
  apply b.repr.injective; ext i; simp

@[simp]
theorem realPartOf_neg {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x : X) :
    realPartOf b (-x) = -realPartOf b x := by
  apply b.repr.injective; ext i; simp

@[simp]
theorem realPartOf_smul_real {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (r : ℝ) (x : X) :
    realPartOf b (r • x) = r • realPartOf b x := by
  apply b.repr.injective; ext i
  have h1 : b.repr (r • x) i = (r : ℂ) * b.repr x i := by
    rw [← algebraMap_smul ℂ r x, map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl
  have h2 : b.repr (r • realPartOf b x) i = (r : ℂ) * b.repr (realPartOf b x) i := by
    rw [← algebraMap_smul ℂ r _, map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl
  rw [repr_realPartOf, h1, h2, repr_realPartOf, Complex.re_ofReal_mul, Complex.ofReal_mul]

theorem realPartOf_mem_realSpan {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (x : X) :
    realPartOf b x ∈ realSpan b := by
  rw [mem_realSpan_iff]; intro i; simp

@[simp]
theorem realPartOf_eq_self_iff {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) {x : X} :
    realPartOf b x = x ↔ x ∈ realSpan b := by
  rw [mem_realSpan_iff, ← b.repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [repr_realPartOf, Complex.ext_iff]; simp [eq_comm]

theorem realPartOf_smul_of_mem_realSpan {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (c : ℂ) {x : X}
    (hx : x ∈ realSpan b) :
    realPartOf b (c • x) = c.re • x := by
  have him := (mem_realSpan_iff b).mp hx
  apply b.repr.injective; ext i
  rw [repr_realPartOf, ← algebraMap_smul ℂ c.re x, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  refine Complex.ext ?_ ?_
  · simp [Complex.mul_re, him i]
  · simp [Complex.mul_im, him i]

theorem realPartOf_I_smul_of_mem_realSpan {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) {x : X} (hx : x ∈ realSpan b) :
    realPartOf b (Complex.I • x) = 0 := by
  rw [realPartOf_smul_of_mem_realSpan b Complex.I hx, Complex.I_re, zero_smul]

/-- `realPartOf b` bundled as an `ℝ`-linear endomorphism of `X`. -/
@[expose] noncomputable def realPartOfLinearMap {ι X : Type*} [Fintype ι] [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) : X →ₗ[ℝ] X where
  toFun := realPartOf b
  map_add' := realPartOf_add b
  map_smul' := realPartOf_smul_real b

theorem realPartOfLinearMap_def {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) :
    ⇑(realPartOfLinearMap b) = realPartOf b := rfl

@[simp]
theorem realPartOfLinearMap_apply {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (x : X) :
    realPartOfLinearMap b x = realPartOf b x := rfl

/-- Coordinatewise imaginary part of `x : X` with respect to a finite complex basis `b`. -/
@[expose] noncomputable def imagPartOf {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x : X) : X :=
  ∑ i : ι, ((b.repr x i).im : ℂ) • b i

theorem imagPartOf_def {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) :
    imagPartOf b = fun x ↦ ∑ i : ι, ((b.repr x i).im : ℂ) • b i := rfl

@[simp]
theorem repr_imagPartOf {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis ι ℂ X) (x : X) (i : ι) :
    b.repr (imagPartOf b x) i = ((b.repr x i).im : ℂ) := by
  have h : imagPartOf b x = b.equivFun.symm (fun k ↦ ((b.repr x k).im : ℂ)) :=
    (b.equivFun_symm_apply _).symm
  rw [h, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem imagPartOf_mem_realSpan {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (x : X) :
    imagPartOf b x ∈ realSpan b := by
  rw [mem_realSpan_iff]; intro i; simp

theorem imagPartOf_eq_realPartOf_neg_I_smul {ι X : Type*} [Fintype ι] [AddCommGroup X]
    [Module ℂ X] (b : Module.Basis ι ℂ X) (x : X) :
    imagPartOf b x = realPartOf b ((-Complex.I) • x) := by
  apply b.repr.injective; ext i; simp

theorem realPartOf_add_I_smul_imagPartOf {ι X : Type*} [Fintype ι] [AddCommGroup X]
    [Module ℂ X] (b : Module.Basis ι ℂ X) (x : X) :
    realPartOf b x + Complex.I • imagPartOf b x = x := by
  apply b.repr.injective; ext i
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    repr_realPartOf, repr_imagPartOf, smul_eq_mul]
  rw [mul_comm Complex.I]; exact Complex.re_add_im (b.repr x i)

theorem imagPartOf_smul_of_mem_realSpan {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (c : ℂ) {x : X}
    (hx : x ∈ realSpan b) :
    imagPartOf b (c • x) = c.im • x := by
  rw [imagPartOf_eq_realPartOf_neg_I_smul, smul_smul, realPartOf_smul_of_mem_realSpan b _ hx]
  simp

/-- A `ℂ`-subspace `V ⊆ X` is a *real subspace* (relative to a complex basis `b`) if `V` admits
a `ℂ`-basis consisting of vectors in `realSpan b`. -/
@[expose] def IsRealSubspaceOf {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] (b : Module.Basis ι ℂ X) (V : Submodule ℂ X) : Prop :=
  ∃ (d : ℕ) (v : Fin d → X),
    (∀ k : Fin d, v k ∈ realSpan b) ∧ LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = V

theorem isRealSubspaceOf_def {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] (b : Module.Basis ι ℂ X) (V : Submodule ℂ X) :
    IsRealSubspaceOf b V ↔
      ∃ (d : ℕ) (v : Fin d → X),
        (∀ k : Fin d, v k ∈ realSpan b) ∧
        LinearIndependent ℂ v ∧
        Submodule.span ℂ (Set.range v) = V := Iff.rfl

/-- A `ℂ`-linear functional `f : X →ₗ[ℂ] ℂ` is a *real functional* (relative to `b`) if it sends
vectors in `realSpan b` to real scalars. -/
@[expose] def IsRealFunctionalOf {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] (b : Module.Basis ι ℂ X) (f : X →ₗ[ℂ] ℂ) : Prop :=
  ∀ x ∈ realSpan b, (f x).im = 0

theorem isRealFunctionalOf_def {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] (b : Module.Basis ι ℂ X) (f : X →ₗ[ℂ] ℂ) :
    IsRealFunctionalOf b f ↔ ∀ x ∈ realSpan b, (f x).im = 0 := Iff.rfl

theorem isRealFunctionalOf_iff_forall_basis {ι X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (f : X →ₗ[ℂ] ℂ) :
    IsRealFunctionalOf b f ↔ ∀ i : ι, (f (b i)).im = 0 := by
  refine ⟨fun hf i ↦ hf (b i) (Submodule.subset_span ⟨i, rfl⟩), fun hi x hx ↦ ?_⟩
  rw [mem_realSpan_iff] at hx
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, Complex.mul_im, hx i, hi i, mul_zero, zero_mul, add_zero]

theorem IsRealFunctionalOf.apply_realPartOf_eq {ι X : Type*} [Fintype ι] [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] {b : Module.Basis ι ℂ X} {f : X →ₗ[ℂ] ℂ}
    (hf : IsRealFunctionalOf b f) (x : X) :
    f (realPartOf b x) = ((f x).re : ℂ) := by
  have hx := realPartOf_add_I_smul_imagPartOf b x
  have h1 : (f (realPartOf b x)).im = 0 := hf _ (realPartOf_mem_realSpan b x)
  have h2 : (f (imagPartOf b x)).im = 0 := hf _ (imagPartOf_mem_realSpan b x)
  have hdecomp : f x = f (realPartOf b x) + Complex.I * f (imagPartOf b x) := by
    conv_lhs => rw [← hx]
    simp [map_add, map_smul, smul_eq_mul]
  exact Complex.ext (by rw [hdecomp]; simp [h2]) h1

/-! ### Coordinatewise real vectors and subspaces in `Fin n → ℂ` -/

/-- A vector `v : Fin n → ℂ` is *real* if all its coordinates have zero imaginary part. -/
@[expose] def IsRealVec {n : ℕ} (v : Fin n → ℂ) : Prop := ∀ j : Fin n, (v j).im = 0

theorem isRealVec_def {n : ℕ} (v : Fin n → ℂ) : IsRealVec v ↔ ∀ j : Fin n, (v j).im = 0 := Iff.rfl

@[simp]
theorem isRealVec_iff {n : ℕ} {v : Fin n → ℂ} : IsRealVec v ↔ ∀ j : Fin n, (v j).im = 0 := Iff.rfl

theorem isRealVec_iff_mem_realSpan {n : ℕ} {v : Fin n → ℂ} :
    IsRealVec v ↔ v ∈ realSpan (Pi.basisFun ℂ (Fin n)) := by
  simp [isRealVec_iff, mem_realSpan_iff]

/-- Coordinatewise real part of `v : Fin n → ℂ` embedded in `Fin n → ℂ`. -/
@[expose] def vecRe {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ := fun j ↦ ((v j).re : ℂ)

theorem vecRe_def {n : ℕ} :
    (vecRe : (Fin n → ℂ) → (Fin n → ℂ)) = fun v j ↦ ((v j).re : ℂ) := rfl

@[simp]
theorem vecRe_apply {n : ℕ} (v : Fin n → ℂ) (j : Fin n) : vecRe v j = ((v j).re : ℂ) := rfl

@[simp]
theorem realPartOf_pi_basisFun {n : ℕ} (v : Fin n → ℂ) :
    realPartOf (Pi.basisFun ℂ (Fin n)) v = vecRe v := by
  ext j; simpa using repr_realPartOf (Pi.basisFun ℂ (Fin n)) v j

/-- Coordinatewise imaginary part of `v : Fin n → ℂ` embedded in `Fin n → ℂ`. -/
@[expose] def vecIm {n : ℕ} (v : Fin n → ℂ) : Fin n → ℂ := fun j ↦ ((v j).im : ℂ)

theorem vecIm_def {n : ℕ} :
    (vecIm : (Fin n → ℂ) → (Fin n → ℂ)) = fun v j ↦ ((v j).im : ℂ) := rfl

@[simp]
theorem vecIm_apply {n : ℕ} (v : Fin n → ℂ) (j : Fin n) : vecIm v j = ((v j).im : ℂ) := rfl

@[simp]
theorem imagPartOf_pi_basisFun {n : ℕ} (v : Fin n → ℂ) :
    imagPartOf (Pi.basisFun ℂ (Fin n)) v = vecIm v := by
  ext j; simpa using repr_imagPartOf (Pi.basisFun ℂ (Fin n)) v j

/-- A complex subspace `V : Submodule ℂ (Fin n → ℂ)` is a *real subspace* if it admits a `ℂ`-basis
consisting of real vectors. -/
@[expose] def IsRealSubspace {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) : Prop :=
  IsRealSubspaceOf (Pi.basisFun ℂ (Fin n)) V

theorem isRealSubspace_def {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    IsRealSubspace V ↔ IsRealSubspaceOf (Pi.basisFun ℂ (Fin n)) V := Iff.rfl

theorem isRealSubspace_iff {n : ℕ} {V : Submodule ℂ (Fin n → ℂ)} :
    IsRealSubspace V ↔
      ∃ (d : ℕ) (v : Fin d → (Fin n → ℂ)),
        (∀ k : Fin d, IsRealVec (v k)) ∧
        LinearIndependent ℂ v ∧
        Submodule.span ℂ (Set.range v) = V := by
  simp [IsRealSubspace, IsRealSubspaceOf]

/-- Real slice `{u : Fin n → ℝ | (fun j ↦ (u j : ℂ)) ∈ V}` of `V : Submodule ℂ (Fin n → ℂ)`. -/
@[expose] def realSlice {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {u : Fin n → ℝ | (fun j ↦ (u j : ℂ)) ∈ V}
  zero_mem' := by change (fun _ : Fin n ↦ (0 : ℂ)) ∈ V; convert V.zero_mem
  add_mem' {u w} hu hw := by
    have hsum : (fun j ↦ ((u + w) j : ℂ)) = (fun j ↦ (u j : ℂ)) + (fun j ↦ (w j : ℂ)) := by
      ext j; simp
    rw [Set.mem_ofPred_eq, hsum]; exact V.add_mem hu hw
  smul_mem' r {u} hu := by
    have hsmul : (fun j ↦ ((r • u) j : ℂ)) = (r : ℂ) • (fun j ↦ (u j : ℂ)) := by ext j; simp
    rw [Set.mem_ofPred_eq, hsmul]; exact V.smul_mem (r : ℂ) hu

theorem realSlice_def {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    (realSlice V : Set (Fin n → ℝ)) = {u : Fin n → ℝ | (fun j ↦ (u j : ℂ)) ∈ V} := rfl

@[simp]
theorem mem_realSlice_iff {n : ℕ} {V : Submodule ℂ (Fin n → ℂ)} {u : Fin n → ℝ} :
    u ∈ realSlice V ↔ (fun j ↦ (u j : ℂ)) ∈ V := Iff.rfl

/-! ### Three-way characterization of real subspaces (`realcond`, Lemma `realcond`) -/

private noncomputable def basisRealIso {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) :
    realSpan b ≃ₗ[ℝ] (ι → ℝ) where
  toFun x := fun i ↦ (b.repr x.1 i).re
  map_add' x y := by ext i; simp
  map_smul' r x := by
    ext i
    have h : b.repr (r • x.1) i = (r : ℂ) * b.repr x.1 i := by
      rw [← algebraMap_smul ℂ r x.1, map_smul, Finsupp.smul_apply, smul_eq_mul]; rfl
    simp [h]
  invFun u := ⟨∑ i : ι, (u i : ℂ) • b i, by
    rw [mem_realSpan_iff]; intro i
    have h : (∑ k : ι, (u k : ℂ) • b k) = b.equivFun.symm (fun k ↦ (u k : ℂ)) :=
      (b.equivFun_symm_apply _).symm
    rw [h, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]; simp⟩
  left_inv x := by
    ext; have hx := (mem_realSpan_iff b).mp x.2
    conv_rhs => rw [← b.sum_repr x.1]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; exact Complex.ext rfl (by simp [hx i])
  right_inv u := by
    ext i
    change ((b.repr (∑ k : ι, (u k : ℂ) • b k)) i).re = u i
    have h : (∑ k : ι, (u k : ℂ) • b k) = b.equivFun.symm (fun k ↦ (u k : ℂ)) :=
      (b.equivFun_symm_apply _).symm
    rw [h, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]; simp

private lemma basisRealIso_symm_val {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (u : ι → ℝ) :
    ((basisRealIso b).symm u : X) = ∑ i : ι, (u i : ℂ) • b i := rfl

private lemma isRealSubspaceOf_one_implies_two {ι X : Type*} [Fintype ι] [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (V : Submodule ℂ X)
    (h1 : IsRealSubspaceOf b V) :
    ∃ f : Fin (Fintype.card ι - Module.finrank ℂ V) → (ι → ℝ),
      V = {x : X | ∀ j : Fin (Fintype.card ι - Module.finrank ℂ V),
        ∑ i : ι, b.repr x i * (f j i : ℂ) = 0} := by
  classical
  rcases h1 with ⟨d, v, hv_real, hv_li, hv_span⟩
  have hd : Module.finrank ℂ V = d := by
    rw [← hv_span, finrank_span_eq_card hv_li, Fintype.card_fin]
  subst hd
  let n := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let eR : realSpan b ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (basisRealIso b).trans ((LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) eι).trans
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)
  let vR : Fin (Module.finrank ℂ V) → realSpan b := fun k ↦ ⟨v k, hv_real k⟩
  have hvR_li : LinearIndependent ℝ vR := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : ∑ k, (c k : ℂ) • v k = 0 := by
      simpa [vR, ← algebraMap_smul ℂ] using congrArg Subtype.val hc
    exact fun k ↦ Complex.ofReal_injective (Fintype.linearIndependent_iff.mp hv_li _ hc' k)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range (eR ∘ vR))
  have hW_dim : Module.finrank ℝ W = Module.finrank ℂ V := by
    simpa [W] using finrank_span_eq_card (hvR_li.map' eR.toLinearMap (LinearEquiv.ker eR))
  have hW_orth_dim : Module.finrank ℝ Wᗮ = n - Module.finrank ℂ V := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    omega
  let bOrth : Module.Basis (Fin (n - Module.finrank ℂ V)) ℝ Wᗮ :=
    (Module.finBasis ℝ Wᗮ).reindex (finCongr hW_orth_dim)
  let f : Fin (n - Module.finrank ℂ V) → (ι → ℝ) := fun j i ↦ (bOrth j).1.ofLp (eι i)
  refine ⟨f, ?_⟩
  have hW_orth : ∀ (u : ι → ℝ),
      (∀ j : Fin (n - Module.finrank ℂ V), ∑ i : ι, u i * f j i = 0) ↔
        (basisRealIso b).symm u ∈ Submodule.span ℝ (Set.range vR) := by
    intro u
    let eu : EuclideanSpace ℝ (Fin n) := eR ((basisRealIso b).symm u)
    have heu_apply : ∀ m : Fin n, eu.ofLp m = u (eι.symm m) := fun m ↦ by
      simp [eu, eR, LinearEquiv.piCongrLeft]
    have horth_iff :
        (∀ j : Fin (n - Module.finrank ℂ V), ∑ i : ι, u i * f j i = 0) ↔ eu ∈ Wᗮᗮ := by
      rw [Submodule.mem_orthogonal]; refine ⟨fun h w hw ↦ ?_, fun h j ↦ ?_⟩
      · have hw_val : w = ∑ j, bOrth.repr ⟨w, hw⟩ j • (bOrth j).1 := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using
            congrArg Subtype.val (bOrth.sum_repr ⟨w, hw⟩).symm
        rw [hw_val, sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [real_inner_smul_left, mul_eq_zero]; right
        have hinner : inner ℝ (bOrth j).1 eu = ∑ i : ι, u i * f j i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp only [star_trivial]; rw [← eι.sum_comp]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [heu_apply, eι.symm_apply_apply]
        rw [hinner, h j]
      · have hinner := h (bOrth j).1 (bOrth j).2
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
        simp only [star_trivial] at hinner; rw [← eι.sum_comp] at hinner
        convert hinner using 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [heu_apply, eι.symm_apply_apply]
    rw [horth_iff, Submodule.orthogonal_orthogonal]
    have hW_map : W = (Submodule.span ℝ (Set.range vR)).map eR.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    change eR ((basisRealIso b).symm u) ∈ W ↔ _
    rw [hW_map, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  have hspan_mem : ∀ u : ι → ℝ,
      (basisRealIso b).symm u ∈ Submodule.span ℝ (Set.range vR) →
      ((basisRealIso b).symm u : X) ∈ V := by
    intro u hu; rw [← hv_span]
    refine Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩)
      (by simp) (fun _ _ _ _ ha hc ↦ by simpa using Submodule.add_mem _ ha hc)
      (fun r a _ ha ↦ ?_) hu
    have hsmul : ((r • a : realSpan b) : X) = (r : ℂ) • (a : X) := by simp [← algebraMap_smul ℂ]
    rw [hsmul]; exact Submodule.smul_mem _ _ ha
  ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]; constructor
  · intro hx j; rw [← hv_span] at hx
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hc ↦ by simp [map_add, add_mul, Finset.sum_add_distrib, ha, hc])
      (fun _ _ _ ha ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha,
          mul_zero]) hx
    rintro _ ⟨k, rfl⟩
    have hvk : (basisRealIso b).symm (basisRealIso b (vR k)) ∈
        Submodule.span ℝ (Set.range vR) := by
      rw [(basisRealIso b).symm_apply_apply]; exact Submodule.subset_span ⟨k, rfl⟩
    have hsum := ((hW_orth (basisRealIso b (vR k))).mpr hvk) j
    change ∑ i : ι, (b.repr (v k) i).re * f j i = 0 at hsum
    have hterm : ∀ i : ι, b.repr (v k) i * (f j i : ℂ) =
        (((b.repr (v k) i).re * f j i : ℝ) : ℂ) := fun i ↦ by
      have hc : b.repr (v k) i = ((b.repr (v k) i).re : ℂ) :=
        Complex.ext rfl (by simp [(mem_realSpan_iff b).mp (hv_real k) i])
      rw [hc]; push_cast; rfl
    simp_rw [hterm]
    have hcast : ∑ i : ι, (((b.repr (v k) i).re * f j i : ℝ) : ℂ) =
        ((∑ i : ι, (b.repr (v k) i).re * f j i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hsum, Complex.ofReal_zero]
  · intro hx
    let uRe : ι → ℝ := fun i ↦ (b.repr x i).re
    let uIm : ι → ℝ := fun i ↦ (b.repr x i).im
    have hReV : ((basisRealIso b).symm uRe : X) ∈ V :=
      hspan_mem uRe <| (hW_orth uRe).mp fun j ↦ by
        simpa [uRe, Complex.re_sum] using congrArg Complex.re (hx j)
    have hImV : ((basisRealIso b).symm uIm : X) ∈ V :=
      hspan_mem uIm <| (hW_orth uIm).mp fun j ↦ by
        simpa [uIm, Complex.im_sum] using congrArg Complex.im (hx j)
    have hx_eq :
        x = ((basisRealIso b).symm uRe : X) + Complex.I • ((basisRealIso b).symm uIm : X) := by
      rw [basisRealIso_symm_val, basisRealIso_symm_val, Finset.smul_sum, ← Finset.sum_add_distrib]
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← add_smul, mul_comm Complex.I]; congr 1
      exact (Complex.re_add_im (b.repr x i)).symm
    rw [hx_eq]; exact V.add_mem hReV (V.smul_mem Complex.I hImV)

/-- Three-way equivalence characterizing real subspaces relative to any finite complex basis `b`
(generalized version of Lemma `realcond`). -/
theorem isRealSubspaceOf_tfae {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (V : Submodule ℂ X) :
    List.TFAE [
      IsRealSubspaceOf b V,
      ∃ f : Fin (Fintype.card ι - Module.finrank ℂ V) → (ι → ℝ),
        V = {x : X | ∀ j : Fin (Fintype.card ι - Module.finrank ℂ V),
          ∑ i : ι, b.repr x i * (f j i : ℂ) = 0},
      ∀ v ∈ V, realPartOf b v ∈ V
    ] := by
  classical
  tfae_have 1 → 2 := isRealSubspaceOf_one_implies_two b V
  tfae_have 2 → 3 := by
    rintro ⟨f, hV⟩ v hv; rw [Set.ext_iff] at hV
    have hv' := (hV v).mp hv; simp only [Set.mem_ofPred_eq] at hv'
    rw [← SetLike.mem_coe, hV (realPartOf b v), Set.mem_ofPred_eq]; intro j
    have hcast : ∑ i : ι, b.repr (realPartOf b v) i * (f j i : ℂ) =
        ((∑ i : ι, (b.repr v i).re * f j i : ℝ) : ℂ) := by
      simp only [repr_realPartOf]; push_cast; rfl
    have hre : ∑ i : ι, (b.repr v i).re * f j i = 0 := by
      simpa [Complex.re_sum] using congrArg Complex.re (hv' j)
    rw [hcast, hre, Complex.ofReal_zero]
  tfae_have 3 → 1 := by
    intro hre
    have him : ∀ v ∈ V, imagPartOf b v ∈ V := fun v hv ↦ by
      rw [imagPartOf_eq_realPartOf_neg_I_smul]; exact hre _ (V.smul_mem (-Complex.I) hv)
    have hfin : FiniteDimensional ℂ X := Module.Finite.of_basis b
    let bV := Module.finBasis ℂ V
    let S : Set X :=
      Set.range (fun k ↦ realPartOf b (bV k).1) ∪ Set.range (fun k ↦ imagPartOf b (bV k).1)
    have hS_real : ∀ x ∈ S, x ∈ realSpan b := by
      rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact realPartOf_mem_realSpan b _
      · exact imagPartOf_mem_realSpan b _
    have hS_sub : S ⊆ (V : Set X) := by
      rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact hre _ (bV k).2
      · exact him _ (bV k).2
    have hS_span : Submodule.span ℂ S = V := by
      refine le_antisymm (Submodule.span_le.mpr hS_sub) fun v hv ↦ ?_
      have hv_val : v = ∑ k, bV.repr ⟨v, hv⟩ k • (bV k).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (bV.sum_repr ⟨v, hv⟩).symm
      rw [hv_val]; refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      rw [← realPartOf_add_I_smul_imagPartOf b (bV k).1]
      exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨k, rfl⟩))
        (Submodule.smul_mem _ Complex.I (Submodule.subset_span (Or.inr ⟨k, rfl⟩)))
    obtain ⟨B, hBS, hB_span, hB_li⟩ := exists_linearIndependent ℂ S
    have hB_fin : B.Finite := ((Set.finite_range _).union (Set.finite_range _)).subset hBS
    let eB := hB_fin.toFinset.equivFin
    let v : Fin hB_fin.toFinset.card → X := fun k ↦ (eB.symm k).1
    refine ⟨hB_fin.toFinset.card, v,
      fun k ↦ hS_real _ (hBS (hB_fin.mem_toFinset.mp (eB.symm k).2)), ?_, ?_⟩
    · refine hB_li.comp (fun k ↦ ⟨v k, hB_fin.mem_toFinset.mp (eB.symm k).2⟩) fun a b hab ↦ ?_
      have hval : v a = v b := congrArg (Subtype.val : B → X) hab
      exact eB.symm.injective (Subtype.ext hval)
    · have hrange : Set.range v = B := by
        ext x; simp only [v, Set.mem_range]; constructor
        · rintro ⟨k, rfl⟩; exact hB_fin.mem_toFinset.mp (eB.symm k).2
        · intro hx; exact ⟨eB ⟨x, hB_fin.mem_toFinset.mpr hx⟩, by simp⟩
      rw [hrange, hB_span, hS_span]
  tfae_finish

theorem isRealSubspaceOf_one_iff_three {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] (b : Module.Basis ι ℂ X) (V : Submodule ℂ X) :
    IsRealSubspaceOf b V ↔ ∀ v ∈ V, realPartOf b v ∈ V :=
  (isRealSubspaceOf_tfae b V).out 1 3

theorem IsRealSubspaceOf.realPartOf_mem {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] {b : Module.Basis ι ℂ X} {V : Submodule ℂ X}
    (hV : IsRealSubspaceOf b V) {v : X} (hv : v ∈ V) : realPartOf b v ∈ V :=
  (isRealSubspaceOf_one_iff_three b V).mp hV v hv

theorem IsRealSubspaceOf.imagPartOf_mem {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] {b : Module.Basis ι ℂ X} {V : Submodule ℂ X}
    (hV : IsRealSubspaceOf b V) {v : X} (hv : v ∈ V) : imagPartOf b v ∈ V := by
  rw [imagPartOf_eq_realPartOf_neg_I_smul]
  exact hV.realPartOf_mem (V.smul_mem (-Complex.I) hv)

/-- Lemma `realcond` (`2StrongUniquenessJATSource.tex`, Lemma `realcond`): for any subspace
`V ⊆ ℂ^n` of dimension `d = Module.finrank ℂ V`, being a real subspace is equivalent to being the
annihilator of `n - d` real vectors and to closure under coordinatewise real parts. -/
theorem realcond_tfae {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    List.TFAE [
      IsRealSubspace V,
      ∃ f : Fin (n - Module.finrank ℂ V) → (Fin n → ℝ),
        V = {v : Fin n → ℂ | ∀ j : Fin (n - Module.finrank ℂ V),
          ∑ k : Fin n, v k * (f j k : ℂ) = 0},
      ∀ v ∈ V, vecRe v ∈ V
    ] := by
  have h := isRealSubspaceOf_tfae (Pi.basisFun ℂ (Fin n)) V
  rw [Fintype.card_fin] at h
  simpa only [IsRealSubspace, Pi.basisFun_repr, realPartOf_pi_basisFun] using h

theorem realcond_one_iff_two {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    IsRealSubspace V ↔
      ∃ f : Fin (n - Module.finrank ℂ V) → (Fin n → ℝ),
        V = {v : Fin n → ℂ | ∀ j : Fin (n - Module.finrank ℂ V),
          ∑ k : Fin n, v k * (f j k : ℂ) = 0} := (realcond_tfae V).out 1 2

theorem realcond_one_iff_three {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    IsRealSubspace V ↔ ∀ v ∈ V, vecRe v ∈ V := (realcond_tfae V).out 1 3

theorem realcond_two_iff_three {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    (∃ f : Fin (n - Module.finrank ℂ V) → (Fin n → ℝ),
        V = {v : Fin n → ℂ | ∀ j : Fin (n - Module.finrank ℂ V),
          ∑ k : Fin n, v k * (f j k : ℂ) = 0}) ↔
      ∀ v ∈ V, vecRe v ∈ V := (realcond_tfae V).out 2 3

theorem IsRealSubspace.vecRe_mem {n : ℕ} {V : Submodule ℂ (Fin n → ℂ)}
    (hV : IsRealSubspace V) {v : Fin n → ℂ} (hv : v ∈ V) : vecRe v ∈ V :=
  (realcond_one_iff_three V).mp hV v hv

theorem IsRealSubspace.vecIm_mem {n : ℕ} {V : Submodule ℂ (Fin n → ℂ)}
    (hV : IsRealSubspace V) {v : Fin n → ℂ} (hv : v ∈ V) : vecIm v ∈ V := by
  have h : vecIm v = vecRe ((-Complex.I) • v) := by ext j; simp
  rw [h]; exact hV.vecRe_mem (V.smul_mem (-Complex.I) hv)

theorem isRealSubspace_span_of_forall_isRealVec {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : ∀ v ∈ S, IsRealVec v) : IsRealSubspace (Submodule.span ℂ S) := by
  rw [realcond_one_iff_three]; intro v hv
  suffices ∀ w ∈ Submodule.span ℂ S, vecRe w ∈ Submodule.span ℂ S ∧ vecIm w ∈ Submodule.span ℂ S
    from (this v hv).1
  intro w hw; refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · intro u hu
    have hre : vecRe u = u := by ext j; exact Complex.ext rfl (by simp [hS u hu j])
    have him : vecIm u = 0 := by ext j; simp [hS u hu j]
    rw [hre, him]; exact ⟨Submodule.subset_span hu, Submodule.zero_mem _⟩
  · have hz1 : vecRe (0 : Fin n → ℂ) = 0 := by ext j; simp
    have hz2 : vecIm (0 : Fin n → ℂ) = 0 := by ext j; simp
    rw [hz1, hz2]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · intro u w _ _ hu hw
    have h1 : vecRe (u + w) = vecRe u + vecRe w := by ext j; simp
    have h2 : vecIm (u + w) = vecIm u + vecIm w := by ext j; simp
    rw [h1, h2]; exact ⟨Submodule.add_mem _ hu.1 hw.1, Submodule.add_mem _ hu.2 hw.2⟩
  · intro c u _ hu
    have h1 : vecRe (c • u) = (c.re : ℂ) • vecRe u - (c.im : ℂ) • vecIm u := by
      ext j; simp [Complex.mul_re]
    have h2 : vecIm (c • u) = (c.re : ℂ) • vecIm u + (c.im : ℂ) • vecRe u := by
      ext j; simp [Complex.mul_im]
    rw [h1, h2]
    exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hu.1) (Submodule.smul_mem _ _ hu.2),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hu.2) (Submodule.smul_mem _ _ hu.1)⟩

/-- Any real subspace `V` of a finite-dimensional complex normed space with real basis `b` is
the joint kernel of `card ι - finrank ℂ V` real continuous linear functionals. -/
theorem IsRealSubspaceOf.exists_dual_annihilators {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℂ X] (b : Module.Basis ι ℂ X) {V : Submodule ℂ X} (hV : IsRealSubspaceOf b V) :
    ∃ g : Fin (Fintype.card ι - Module.finrank ℂ V) → StrongDual ℂ X,
      (∀ j, IsRealFunctionalOf b (g j).toLinearMap) ∧
      V = ⨅ j, LinearMap.ker (g j).toLinearMap := by
  have hfin : FiniteDimensional ℂ X := Module.Finite.of_basis b
  obtain ⟨f, hfV⟩ := ((isRealSubspaceOf_tfae b V).out 1 2).mp hV
  let gLin : Fin (Fintype.card ι - Module.finrank ℂ V) → (X →ₗ[ℂ] ℂ) := fun j ↦
    { toFun := fun x ↦ ∑ i : ι, b.repr x i * (f j i : ℂ)
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply] }
  refine ⟨fun j ↦ (gLin j).toContinuousLinearMap, fun j ↦ ?_, ?_⟩
  · rw [isRealFunctionalOf_iff_forall_basis]; intro i
    change (∑ k : ι, b.repr (b i) k * (f j k : ℂ)).im = 0
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · ext x; rw [Set.ext_iff] at hfV
    have hfx := hfV x
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq] at hfx
    rw [hfx]; simp [gLin, Submodule.mem_iInf]

end

end Papers.arxiv_2504_03542
