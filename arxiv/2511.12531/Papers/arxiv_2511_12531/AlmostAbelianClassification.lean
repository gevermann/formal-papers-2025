module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterAction
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Papers.arxiv_2511_12531.AlmostAbelian
public import Papers.arxiv_2511_12531.CocompleteCohomology

import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Classification of Almost Abelian Cocomplete Lie Algebras (`arXiv:2511.12531`, §4.3)

This module formalizes the general classification theory in Section 4.3 of `arXiv:2511.12531`:

1. **Proportional similarity** (`PropSimilar`, `propSimilar_def`, `propSimilar_equivalence`,
   `propSimilar_genEigenspace_finrank_eq`, `propSimilar_eigenvalue_scaling`,
   `propSimilar_charpoly`): equivalence relation on linear endomorphisms up to nonzero scalar
   rescaling and conjugation, together with scaling invariance of eigenvalues, generalized
   eigenspace dimensions, and characteristic polynomials.
2. **Isomorphism criterion for almost abelian Lie algebras**
   (`almostAbelianLie_equiv_of_propSimilar`, `lieEquiv_almostAbelianLie_iff_propSimilar`): two
   nontrivial finite-dimensional almost abelian Lie algebras `almostAbelianLie D` and
   `almostAbelianLie D'` are isomorphic if and only if `PropSimilar D D'` holds.
3. **Reduction to `GL0` quotients** (`GL0`, `mem_GL0_iff_isCocomplete`,
   `mem_GL0_iff_isCocomplete_complex`, `mem_GL0_iff_isCocomplete_real`,
   `lieEquiv_almostAbelianLie_iff_propSimilar_of_mem_GL0`,
   `exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_complex`,
   `exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_real`,
   `almostAbelianCocompleteQuotientEquiv`, `almostAbelianCocompleteQuotientEquiv_complex`,
   `almostAbelianCocompleteQuotientEquiv_real`): over subfields of `ℂ` (in particular `ℂ` or
   `ℝ`), isomorphism classes of `(n + 1)`-dimensional cocomplete almost abelian Lie algebras
   correspond bijectively to `PropSimilar`-classes in `GL0 K (Fin n → K)`.

## Main declarations

* `Papers.arxiv_2511_12531.PropSimilar`, `Papers.arxiv_2511_12531.propSimilar_def`,
  `Papers.arxiv_2511_12531.propSimilar_equivalence`,
  `Papers.arxiv_2511_12531.propSimilar_eigenvalue_scaling`
* `Papers.arxiv_2511_12531.almostAbelianLie_equiv_of_propSimilar`,
  `Papers.arxiv_2511_12531.lieEquiv_almostAbelianLie_iff_propSimilar`
* `Papers.arxiv_2511_12531.GL0`, `Papers.arxiv_2511_12531.mem_GL0_iff_isCocomplete`,
  `Papers.arxiv_2511_12531.mem_GL0_iff_isCocomplete_complex`,
  `Papers.arxiv_2511_12531.mem_GL0_iff_isCocomplete_real`,
  `Papers.arxiv_2511_12531.lieEquiv_almostAbelianLie_iff_propSimilar_of_mem_GL0`
* `Papers.arxiv_2511_12531.AlmostAbelianCocompleteLie`,
  `Papers.arxiv_2511_12531.almostAbelianCocompleteQuotientEquiv`,
  `Papers.arxiv_2511_12531.almostAbelianCocompleteQuotientEquiv_complex`,
  `Papers.arxiv_2511_12531.almostAbelianCocompleteQuotientEquiv_real`

## Source correspondence

* `ArXiv_Version.tex`: Proposition 4.13 (`P351`), Definition 4.14 (`D352`), Remark 4.15
  (`R353`), Proposition 4.16 (`classification-aac`), Proposition 4.17 (`P354`), and Algorithm 3
  (`alg3`).

## Formalization Notes

* Remark 4.15 (`ArXiv_Version.tex:986`) states that `M ~_p N` via `α` makes the Jordan forms of
  `α M` and `N` coincide; under Definition 4.14 (`α N = P⁻¹ M P`), it is `M` and `α N` whose
  Jordan forms coincide (eigenvalues of `M` equal `α` times eigenvalues of `N`).
* Algorithm 3 (`ArXiv_Version.tex:1029`) has a caption typo reading "complete" for "cocomplete".
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module
open scoped TensorProduct

section ProportionalSimilarity

/-- Two linear endomorphisms `D, D' : Module.End K V` are *proportionally similar* if there
exist `α : Kˣ` and `Φ : V ≃ₗ[K] V` such that
`α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap`. -/
def PropSimilar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D D' : Module.End K V) : Prop :=
  ∃ (α : Kˣ) (Φ : V ≃ₗ[K] V), α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap

/-- Definitional expansion of `PropSimilar`. -/
theorem propSimilar_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D D' : Module.End K V) :
    PropSimilar D D' =
      (∃ (α : Kˣ) (Φ : V ≃ₗ[K] V),
        α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) := by
  rfl

private lemma propSimilar_symm_aux {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D D' : Module.End K V} {α : Kˣ} {Φ : V ≃ₗ[K] V}
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) :
    (α⁻¹).1 • D = (Φ.symm).symm.toLinearMap ∘ₗ D' ∘ₗ Φ.symm.toLinearMap := by
  ext v
  have h1 := LinearMap.congr_fun h (Φ.symm v)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at h1
  have h2 := congrArg Φ h1
  rw [map_smul, LinearEquiv.apply_symm_apply] at h2
  simp only [LinearMap.smul_apply, Units.val_inv_eq_inv_val, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm]
  rw [← h2, smul_smul, inv_mul_cancel₀ α.ne_zero, one_smul]

/-- Proportional similarity is an equivalence relation on `Module.End K V`. -/
theorem propSimilar_equivalence {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    Equivalence (PropSimilar (K := K) (V := V)) where
  refl D := ⟨1, LinearEquiv.refl K V, by ext; simp⟩
  symm := by
    rintro D D' ⟨α, Φ, h⟩
    exact ⟨α⁻¹, Φ.symm, propSimilar_symm_aux h⟩
  trans := by
    rintro D₁ D₂ D₃ ⟨α, Φ, h₁⟩ ⟨β, Ψ, h₂⟩
    refine ⟨α * β, Ψ.trans Φ, ?_⟩
    ext v
    simp only [Units.val_mul, mul_smul, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
    have h2v := LinearMap.congr_fun h₂ v
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h2v
    have h1v := LinearMap.congr_fun h₁ (Ψ v)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1v
    rw [h2v, ← map_smul Ψ.symm, h1v]

/-- Symmetric form of `PropSimilar`. -/
theorem propSimilar_symm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D D' : Module.End K V} (h : PropSimilar D D') : PropSimilar D' D :=
  propSimilar_equivalence.symm h

/-- `PropSimilar` preserves invertibility of endomorphisms. -/
theorem propSimilar_isUnit_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D D' : Module.End K V} (h : PropSimilar D D') : IsUnit D ↔ IsUnit D' := by
  rcases h with ⟨α, Φ, h⟩
  have hconj : α.1 • D' = Φ.symm.conj D := by
    ext v
    simp [LinearEquiv.conj_apply, LinearMap.congr_fun h v]
  have hunit_conj : IsUnit (Φ.symm.conj D) ↔ IsUnit D :=
    MulEquiv.isUnit_map Φ.symm.conjRingEquiv.toMulEquiv
  have hunit_smul : IsUnit (α.1 • D') ↔ IsUnit D' := by
    let u : (Module.End K V)ˣ :=
      ⟨α.1 • (1 : Module.End K V), α.1⁻¹ • (1 : Module.End K V),
        by ext v; simp [smul_smul], by ext v; simp [smul_smul]⟩
    have hmul : α.1 • D' = u.1 * D' := by ext v; simp [u]
    constructor
    · intro hα
      rw [hmul] at hα
      simpa [← mul_assoc] using u⁻¹.isUnit.mul hα
    · intro hD'
      rw [hmul]
      exact u.isUnit.mul hD'
  rw [← hunit_conj, ← hconj, hunit_smul]

private lemma smul_sub_smul_one_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (α : Kˣ) (D' : Module.End K V) (μ : K) (m : ℕ) :
    (α.1 • D' - (α.1 * μ) • (1 : Module.End K V)) ^ m =
      α.1 ^ m • (D' - μ • (1 : Module.End K V)) ^ m := by
  have h1 : α.1 • D' - (α.1 * μ) • (1 : Module.End K V) =
      α.1 • (D' - μ • (1 : Module.End K V)) := by
    ext v; simp [smul_sub, mul_smul]
  rw [h1]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', ih, smul_mul_smul_comm, pow_succ']

private lemma genEigenspace_smul_unit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (α : Kˣ) (D' : Module.End K V) (μ : K) (k : ℕ∞) :
    (α.1 • D').genEigenspace (α.1 * μ) k = D'.genEigenspace μ k := by
  ext v
  simp only [Module.End.mem_genEigenspace, LinearMap.mem_ker, smul_sub_smul_one_pow,
    LinearMap.smul_apply, smul_eq_zero, pow_eq_zero_iff', α.ne_zero, false_and, false_or]

private lemma genEigenspace_conj_aux {R U W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] (e : U ≃ₗ[R] W) (f : Module.End R U) (μ : R) (k : ℕ∞) :
    (e.conj f).genEigenspace μ k = (f.genEigenspace μ k).map e.toLinearMap := by
  have hstep (m : ℕ) (x : U) :
      ((e.conj f - μ • (1 : Module.End R W)) ^ m) (e x) =
        e (((f - μ • (1 : Module.End R U)) ^ m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      simp [LinearEquiv.conj_apply, map_sub, map_smul]
  ext y
  simp only [Module.End.mem_genEigenspace, LinearMap.mem_ker, Submodule.mem_map,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨m, hm, hym⟩
    refine ⟨e.symm y, ⟨m, hm, ?_⟩, e.apply_symm_apply y⟩
    apply e.injective
    rw [← hstep m (e.symm y), e.apply_symm_apply, hym, map_zero]
  · rintro ⟨x, ⟨m, hm, hxm⟩, rfl⟩
    refine ⟨m, hm, ?_⟩
    rw [hstep m x, hxm, map_zero]

private lemma hasEigenvalue_conj_iff_aux {R U W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup W] [Module R W]
    (e : U ≃ₗ[R] W) (f : Module.End R U) (μ : R) :
    (e.conj f).HasEigenvalue μ ↔ f.HasEigenvalue μ := by
  rw [Module.End.HasEigenvalue, Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue,
    Module.End.HasUnifEigenvalue, genEigenspace_conj_aux,
    ← (Submodule.map_injective_of_injective e.injective).ne_iff, Submodule.map_bot]

/-- Proportional similarity `α.1 • D' = Φ.symm ∘ₗ D ∘ₗ Φ` preserves the dimensions of generalized
eigenspaces at every order `k : ℕ∞` while scaling eigenvalues by `α.1`. -/
theorem propSimilar_genEigenspace_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D D' : Module.End K V} {α : Kˣ} {Φ : V ≃ₗ[K] V}
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) (μ : K) (k : ℕ∞) :
    Module.finrank K (D.genEigenspace (α.1 * μ) k) = Module.finrank K (D'.genEigenspace μ k) := by
  have hconj : α.1 • D' = Φ.symm.conj D := by
    ext v; simp [LinearEquiv.conj_apply, LinearMap.congr_fun h v]
  rw [← genEigenspace_smul_unit α D' μ k, hconj, genEigenspace_conj_aux]
  exact (Submodule.equivMapOfInjective Φ.symm.toLinearMap Φ.symm.injective
    (D.genEigenspace (α.1 * μ) k)).finrank_eq

/-- Scalar-extension compatibility of proportional similarity along any field extension
`L / K`. -/
theorem propSimilar_baseChange {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] {D D' : Module.End K V} {α : Kˣ} {Φ : V ≃ₗ[K] V}
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) :
    (algebraMap K L α.1) • D'.baseChange L =
      (Φ.baseChange K L V V).symm.toLinearMap ∘ₗ D.baseChange L ∘ₗ
        (Φ.baseChange K L V V).toLinearMap := by
  have hbc := congrArg (LinearMap.baseChange L) h
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hbc
  rw [← LinearEquiv.baseChange_symm]
  change (algebraMap K L α.1) • D'.baseChange L =
    (Φ.symm.baseChange K L V V : L ⊗[K] V →ₗ[L] L ⊗[K] V) ∘ₗ D.baseChange L ∘ₗ
      (Φ.baseChange K L V V : L ⊗[K] V →ₗ[L] L ⊗[K] V)
  rw [LinearEquiv.coe_baseChange, LinearEquiv.coe_baseChange]
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hbc x
  simpa [algebraMap_smul] using hx

/-- If `α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap`, then eigenvalues of `D.baseChange L`
and `D'.baseChange L` correspond via scaling by `algebraMap K L α.1`. -/
theorem propSimilar_eigenvalue_scaling {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] {D D' : Module.End K V} {α : Kˣ} {Φ : V ≃ₗ[K] V}
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) (μ : L) :
    Module.End.HasEigenvalue (D.baseChange L) μ ↔
      Module.End.HasEigenvalue (D'.baseChange L) ((algebraMap K L α.1)⁻¹ * μ) := by
  let αL : Lˣ := Units.map (algebraMap K L : K →* L) α
  have hbc : αL.1 • D'.baseChange L = (Φ.baseChange K L V V).symm.conj (D.baseChange L) := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun (propSimilar_baseChange (L := L) h) x
    simpa [αL, LinearEquiv.conj_apply] using hx
  have hgen :
      Module.End.genEigenspace (αL.1 • D'.baseChange L) (αL.1 * (αL.1⁻¹ * μ)) 1 =
        Module.End.genEigenspace (D'.baseChange L) (αL.1⁻¹ * μ) 1 :=
    genEigenspace_smul_unit αL (D'.baseChange L) (αL.1⁻¹ * μ) 1
  rw [mul_inv_cancel_left₀ αL.ne_zero, hbc] at hgen
  have hiff :
      Module.End.HasEigenvalue ((Φ.baseChange K L V V).symm.conj (D.baseChange L)) μ ↔
        Module.End.HasEigenvalue (D'.baseChange L) (αL.1⁻¹ * μ) := by
    simp only [Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue, hgen]
  rw [hasEigenvalue_conj_iff_aux] at hiff
  exact hiff

/-- Base-field specialization of eigenvalue scaling under proportional similarity. -/
theorem propSimilar_eigenvalue_scaling_self {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D D' : Module.End K V} {α : Kˣ} {Φ : V ≃ₗ[K] V}
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) (μ : K) :
    D.HasEigenvalue (α.1 * μ) ↔ D'.HasEigenvalue μ := by
  have hconj : α.1 • D' = Φ.symm.conj D := by
    ext v; simp [LinearEquiv.conj_apply, LinearMap.congr_fun h v]
  have hgen : (α.1 • D').genEigenspace (α.1 * μ) 1 = D'.genEigenspace μ 1 :=
    genEigenspace_smul_unit α D' μ 1
  rw [hconj] at hgen
  have hiff : (Φ.symm.conj D).HasEigenvalue (α.1 * μ) ↔ D'.HasEigenvalue μ := by
    simp only [Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue, hgen]
  rwa [hasEigenvalue_conj_iff_aux] at hiff

/-- Under proportional similarity `α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap`,
`α.1 • D'` and `D` have the same characteristic polynomial. -/
theorem propSimilar_charpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {D D' : Module.End K V} {α : Kˣ} {Φ : V ≃ₗ[K] V}
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) :
    (α.1 • D').charpoly = D.charpoly := by
  have hconj : α.1 • D' = Φ.symm.conj D := by
    ext v; simp [LinearEquiv.conj_apply, LinearMap.congr_fun h v]
  rw [hconj, LinearEquiv.charpoly_conj]

end ProportionalSimilarity

section AlmostAbelianIsomorphism

/-- Explicit Lie algebra isomorphism `almostAbelianLie D ≃ₗ⁅K⁆ almostAbelianLie D'` built from
`α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap`, sending `⟨⟨v⟩, ⟨t⟩⟩` to
`⟨⟨Φ.symm v⟩, ⟨α.1 * t⟩⟩`. -/
def almostAbelianLie_equiv_of_propSimilar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {D D' : Module.End K V} (α : Kˣ) (Φ : V ≃ₗ[K] V)
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) :
    almostAbelianLie D ≃ₗ⁅K⁆ almostAbelianLie D' where
  toFun z := ⟨⟨Φ.symm z.left.val⟩, ⟨α.1 * z.right.val⟩⟩
  invFun w := ⟨⟨Φ w.left.val⟩, ⟨α.1⁻¹ * w.right.val⟩⟩
  left_inv z := by
    rcases z with ⟨⟨v⟩, ⟨t⟩⟩
    simp
  right_inv w := by
    rcases w with ⟨⟨v⟩, ⟨t⟩⟩
    simp
  map_add' z₁ z₂ := by
    ext <;> simp [map_add, mul_add]
  map_smul' c z := by
    ext <;> simp [map_smul, smul_eq_mul, mul_left_comm]
  map_lie' {z₁ z₂} := by
    rcases z₁ with ⟨⟨v₁⟩, ⟨t₁⟩⟩
    rcases z₂ with ⟨⟨v₂⟩, ⟨t₂⟩⟩
    rw [almostAbelianLie_lie_mk, almostAbelianLie_lie_mk]
    have hD' (v : V) : α.1 • D' (Φ.symm v) = Φ.symm (D v) := by
      have hv := LinearMap.congr_fun h (Φ.symm v)
      simpa using hv
    ext
    · change Φ.symm (t₁ • D v₂ - t₂ • D v₁) =
        (α.1 * t₁) • D' (Φ.symm v₂) - (α.1 * t₂) • D' (Φ.symm v₁)
      rw [map_sub, map_smul, map_smul, ← hD' v₂, ← hD' v₁, mul_comm α.1 t₁, mul_comm α.1 t₂,
        mul_smul, mul_smul]
    · simp

@[simp]
theorem almostAbelianLie_equiv_of_propSimilar_apply {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {D D' : Module.End K V} (α : Kˣ) (Φ : V ≃ₗ[K] V)
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) (v : V) (t : K) :
    almostAbelianLie_equiv_of_propSimilar α Φ h ⟨⟨v⟩, ⟨t⟩⟩ = ⟨⟨Φ.symm v⟩, ⟨α.1 * t⟩⟩ := by
  rfl

@[simp]
theorem almostAbelianLie_equiv_of_propSimilar_symm_apply {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {D D' : Module.End K V} (α : Kˣ) (Φ : V ≃ₗ[K] V)
    (h : α.1 • D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap) (v : V) (t : K) :
    (almostAbelianLie_equiv_of_propSimilar α Φ h).symm ⟨⟨v⟩, ⟨t⟩⟩ =
      ⟨⟨Φ v⟩, ⟨α.1⁻¹ * t⟩⟩ := by
  rfl

private def inlV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) : V →ₗ[K] almostAbelianLie T :=
  (SemiDirectSum.inl (almostAbelianDeriv T)).toLinearMap.comp
    (AbelianLie.linearEquiv K V).toLinearMap

private lemma inlV_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (v : V) : inlV T v = ⟨⟨v⟩, 0⟩ := by
  simp [inlV, SemiDirectSum.inl_eq_mk, AbelianLie.linearEquiv_apply]

private lemma inlV_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) : Function.Injective (inlV T) :=
  (SemiDirectSum.inl_injective _).comp (AbelianLie.linearEquiv K V).injective

private lemma derivedSeries_one_almostAbelianLie {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (T : Module.End K V) :
    (LieAlgebra.derivedSeries K (almostAbelianLie T) 1).toSubmodule =
      (LinearMap.range T).map (inlV T) := by
  change (LieAlgebra.derivedSeries K (almostAbelianLie T) 1 : Submodule K (almostAbelianLie T)) =
    (LinearMap.range T).map (inlV T)
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨v₁⟩, ⟨t₁⟩⟩, ⟨⟨v₂⟩, ⟨t₂⟩⟩, rfl⟩
    rw [almostAbelianLie_lie_mk]
    refine ⟨t₁ • T v₂ - t₂ • T v₁, ⟨t₁ • v₂ - t₂ • v₁, ?_⟩, inlV_apply T _⟩
    simp [map_sub, map_smul]
  · rintro _ ⟨w, ⟨v, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨0, ⟨1⟩⟩, ⟨⟨v⟩, 0⟩, ?_⟩
    rw [almostAbelianLie_lie_mk, inlV_apply]
    ext <;> simp

private lemma center_almostAbelianLie {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} (hT : T ≠ 0) :
    (LieAlgebra.center K (almostAbelianLie T)).toSubmodule =
      (LinearMap.ker T).map (inlV T) := by
  ext z
  simp only [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule, Submodule.mem_map,
    LinearMap.mem_ker]
  constructor
  · intro hz
    rcases z with ⟨⟨v⟩, ⟨t⟩⟩
    obtain ⟨w, hw⟩ : ∃ w : V, T w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hT (LinearMap.ext hall)
    have htw := hz ⟨⟨w⟩, 0⟩
    rw [almostAbelianLie_lie_mk] at htw
    have htw' : t • T w = 0 := by
      have hc := congrArg (fun a : almostAbelianLie T ↦ a.left.val) htw
      simpa using hc
    have ht0 : t = 0 := (smul_eq_zero.mp htw').resolve_right hw
    have hTv := hz ⟨0, ⟨1⟩⟩
    rw [almostAbelianLie_lie_mk] at hTv
    have hTv0 : T v = 0 := by
      have hc := congrArg (fun a : almostAbelianLie T ↦ a.left.val) hTv
      simpa using hc
    refine ⟨v, hTv0, ?_⟩
    rw [inlV_apply]
    subst ht0
    rfl
  · rintro ⟨v, hv, rfl⟩ ⟨⟨w⟩, ⟨s⟩⟩
    rw [inlV_apply, almostAbelianLie_lie_mk]
    ext <;> simp [hv]

private lemma exists_conj_of_finrank_range_eq_one_of_sq_eq_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {D D' : Module.End K V}
    (hrD : Module.finrank K (LinearMap.range D) = 1) (hsqD : D ∘ₗ D = 0)
    (hrD' : Module.finrank K (LinearMap.range D') = 1) (hsqD' : D' ∘ₗ D' = 0) :
    ∃ Φ : V ≃ₗ[K] V, D' = Φ.symm.toLinearMap ∘ₗ D ∘ₗ Φ.toLinearMap := by
  have extract (T : Module.End K V) (hr : Module.finrank K (LinearMap.range T) = 1)
      (hsq : T ∘ₗ T = 0) :
      ∃ (w₁ w₂ : V) (W : Submodule K (LinearMap.ker T)),
        w₁ = T w₂ ∧ w₁ ≠ 0 ∧ T w₁ = 0 ∧
          ∃ (e : (K × K × W) ≃ₗ[K] V),
            (∀ (a b : K) (w : W), T (e (a, b, w)) = e (b, 0, 0)) ∧
              Module.finrank K W + 2 = Module.finrank K V := by
    have _ : Nontrivial (LinearMap.range T) := (Module.finrank_pos_iff (R := K)).mp (by omega :
      0 < Module.finrank K (LinearMap.range T))
    obtain ⟨⟨w₁, hw₁_mem⟩, hw₁_ne⟩ := exists_ne (0 : LinearMap.range T)
    have hw₁0 : w₁ ≠ 0 := fun h ↦ hw₁_ne (Subtype.ext h)
    obtain ⟨w₂, hw₂⟩ := LinearMap.mem_range.mp hw₁_mem
    have hTw₁ : T w₁ = 0 := by
      have h := LinearMap.congr_fun hsq w₂
      simpa [hw₂] using h
    have hw₁ker : w₁ ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTw₁
    let S₁ : Submodule K (LinearMap.ker T) := Submodule.span K {(⟨w₁, hw₁ker⟩ : LinearMap.ker T)}
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl S₁
    have hS₁dim : Module.finrank K S₁ = 1 :=
      finrank_span_singleton (fun h ↦ hw₁0 (congrArg Subtype.val h))
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [hr] at hrk
    have hkerW := Submodule.finrank_sup_add_finrank_inf_eq S₁ W
    rw [hW.codisjoint.eq_top, hW.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hS₁dim]
      at hkerW
    let eLM : K × K × W →ₗ[K] V :=
      { toFun := fun ⟨a, b, w⟩ ↦ a • w₁ + b • w₂ + (w : LinearMap.ker T).1
        map_add' := fun ⟨a₁, b₁, w₁'⟩ ⟨a₂, b₂, w₂'⟩ ↦ by
          change (a₁ + a₂) • w₁ + (b₁ + b₂) • w₂ + (w₁'.1.1 + w₂'.1.1) =
            (a₁ • w₁ + b₁ • w₂ + w₁'.1.1) + (a₂ • w₁ + b₂ • w₂ + w₂'.1.1)
          simp only [add_smul]
          abel
        map_smul' := fun r ⟨a, b, w⟩ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
            smul_smul, SetLike.val_smul] }
    have hinj : Function.Injective eLM := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b, w⟩ hzero
      have hTz : T (a • w₁ + b • w₂ + (w : LinearMap.ker T).1) = 0 := by
        change T (eLM (a, b, w)) = 0
        rw [hzero, map_zero]
      rw [map_add, map_add, map_smul, map_smul, hTw₁, smul_zero, zero_add, hw₂,
        LinearMap.mem_ker.mp w.1.2, add_zero] at hTz
      have hb0 : b = 0 := (smul_eq_zero.mp hTz).resolve_right hw₁0
      change a • w₁ + b • w₂ + (w : LinearMap.ker T).1 = 0 at hzero
      rw [hb0, zero_smul, add_zero] at hzero
      have hmem : (⟨a • w₁, LinearMap.ker T |>.smul_mem a hw₁ker⟩ : LinearMap.ker T) = -w.1 :=
        Subtype.ext (eq_neg_of_add_eq_zero_left hzero)
      have hinf : (⟨a • w₁, LinearMap.ker T |>.smul_mem a hw₁ker⟩ : LinearMap.ker T) ∈
          S₁ ⊓ W := by
        refine ⟨Submodule.smul_mem S₁ a (Submodule.subset_span rfl), ?_⟩
        rw [hmem]
        exact W.neg_mem w.2
      rw [hW.disjoint.eq_bot, Submodule.mem_bot] at hinf
      have ha0 : a = 0 := by
        have hv : a • w₁ = 0 := congrArg Subtype.val hinf
        exact (smul_eq_zero.mp hv).resolve_right hw₁0
      have hw0 : w = 0 := by
        apply Subtype.ext
        rw [← neg_neg w.1, ← hmem, hinf, neg_zero]
        rfl
      ext <;> simp [ha0, hb0, hw0]
    have hdimE : Module.finrank K (K × K × W) = Module.finrank K V := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
      omega
    have hbij : Function.Bijective eLM :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimE).mp hinj⟩
    refine ⟨w₁, w₂, W, hw₂.symm, hw₁0, hTw₁, LinearEquiv.ofBijective eLM hbij, fun a b w ↦ ?_,
      by omega⟩
    simp only [LinearEquiv.ofBijective_apply, eLM, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      map_smul, hTw₁, smul_zero, zero_add, LinearMap.mem_ker.mp w.1.2, add_zero, hw₂,
      ZeroMemClass.coe_zero, zero_smul]
  obtain ⟨w₁, w₂, W, _, _, _, eD, heD, hdimW⟩ := extract D hrD hsqD
  obtain ⟨w₁', w₂', W', _, _, _, eD', heD', hdimW'⟩ := extract D' hrD' hsqD'
  let eW : W ≃ₗ[K] W' := LinearEquiv.ofFinrankEq W W' (by omega)
  let eMid : (K × K × W') ≃ₗ[K] (K × K × W) :=
    LinearEquiv.prodCongr (LinearEquiv.refl K K)
      (LinearEquiv.prodCongr (LinearEquiv.refl K K) eW.symm)
  let Φ : V ≃ₗ[K] V := eD'.symm.trans (eMid.trans eD)
  refine ⟨Φ, LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨⟨a, b, w'⟩, rfl⟩ := eD'.surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Φ, LinearEquiv.trans_apply,
    LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, eMid,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  rw [heD, LinearEquiv.symm_apply_apply]
  change D' (eD' (a, b, w')) = eD' (b, 0, eW 0)
  rw [map_zero, heD']

private lemma idealfinrank_almostAbelianLie {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) :
    Module.finrank K (almostAbelianLie T) = Module.finrank K V + 1 := by
  rw [(SemiDirectSum.toProdl (almostAbelianDeriv T)).finrank_eq, Module.finrank_prod,
    ← (AbelianLie.linearEquiv K V).finrank_eq, ← (AbelianLie.linearEquiv K K).finrank_eq,
    Module.finrank_self]

/-- Two nontrivial finite-dimensional almost abelian Lie algebras `almostAbelianLie D` and
`almostAbelianLie D'` are isomorphic if and only if `PropSimilar D D'`. -/
theorem lieEquiv_almostAbelianLie_iff_propSimilar
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {D D' : Module.End K V} (hD : D ≠ 0) (hD' : D' ≠ 0) :
    Nonempty (almostAbelianLie D ≃ₗ⁅K⁆ almostAbelianLie D') ↔ PropSimilar D D' := by
  constructor
  · rintro ⟨ψ⟩
    let I₀ : LieIdeal K (almostAbelianLie D) :=
      SemiDirectSum.inlIdeal (almostAbelianDeriv D)
    let I₀' : LieIdeal K (almostAbelianLie D') :=
      SemiDirectSum.inlIdeal (almostAbelianDeriv D')
    let I₁ : LieIdeal K (almostAbelianLie D') :=
      { toSubmodule := I₀.toSubmodule.map ψ.toLinearMap
        lie_mem := fun {x y} hy ↦ by
          rcases hy with ⟨a, ha, rfl⟩
          refine ⟨⁅ψ.symm x, a⁆, I₀.lie_mem ha, ?_⟩
          change ψ ⁅ψ.symm x, a⁆ = ⁅x, ψ a⁆
          rw [ψ.map_lie]
          simp }
    by_cases hsub : I₁.toSubmodule ≤ I₀'.toSubmodule
    · have hright (v : V) : (ψ ⟨⟨v⟩, 0⟩).right = 0 := by
        have hmem : ψ ⟨⟨v⟩, 0⟩ ∈ I₀' := hsub ⟨⟨⟨v⟩, 0⟩, rfl, rfl⟩
        exact (SemiDirectSum.mem_inlIdeal_iff _).mp hmem
      let Φ₀ : V →ₗ[K] V :=
        { toFun := fun v ↦ (ψ ⟨⟨v⟩, 0⟩).left.val
          map_add' := fun v₁ v₂ ↦ by
            have hadd : (⟨⟨v₁ + v₂⟩, 0⟩ : almostAbelianLie D) = ⟨⟨v₁⟩, 0⟩ + ⟨⟨v₂⟩, 0⟩ := by
              ext <;> simp
            rw [hadd, map_add]
            rfl
          map_smul' := fun r v ↦ by
            have hsm : (⟨⟨r • v⟩, 0⟩ : almostAbelianLie D) = r • ⟨⟨v⟩, 0⟩ := by
              ext <;> simp
            rw [hsm, map_smul]
            rfl }
      have hinj : Function.Injective Φ₀ := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hψ0 : ψ ⟨⟨v⟩, 0⟩ = 0 := by
          ext
          · exact hv
          · exact congrArg AbelianLie.val (hright v)
        have hv0 : (⟨⟨v⟩, 0⟩ : almostAbelianLie D) = 0 :=
          ψ.injective (hψ0.trans (map_zero ψ).symm)
        exact congrArg AbelianLie.val (congrArg SemiDirectSum.left hv0)
      let Φ : V ≃ₗ[K] V :=
        LinearEquiv.ofBijective Φ₀
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      let e₀ : almostAbelianLie D := ⟨0, ⟨1⟩⟩
      have hψe₀_ne : (ψ e₀).right.val ≠ 0 := by
        intro h0
        let w : V := (ψ e₀).left.val
        have hψw : ψ ⟨⟨Φ.symm w⟩, 0⟩ = ψ e₀ := by
          ext
          · have hΦ : Φ (Φ.symm w) = w := Φ.apply_symm_apply w
            exact hΦ
          · have hrw : (ψ ⟨⟨Φ.symm w⟩, 0⟩).right.val = 0 :=
              congrArg AbelianLie.val (hright (Φ.symm w))
            exact hrw.trans h0.symm
        have heq := ψ.injective hψw
        have hr := congrArg (fun z : almostAbelianLie D ↦ z.right.val) heq
        exact zero_ne_one hr
      let α : Kˣ := Units.mk0 (ψ e₀).right.val hψe₀_ne
      have hcomm (v : V) : Φ (D v) = α.1 • D' (Φ v) := by
        have hbr := ψ.map_lie e₀ ⟨⟨v⟩, 0⟩
        have hlhs : ⁅e₀, (⟨⟨v⟩, 0⟩ : almostAbelianLie D)⁆ = ⟨⟨D v⟩, 0⟩ := by
          rw [almostAbelianLie_lie_mk]; ext <;> simp
        rw [hlhs] at hbr
        have hrhs : ⁅ψ e₀, ψ ⟨⟨v⟩, 0⟩⁆ =
            (⟨⟨α.1 • D' (Φ v)⟩, 0⟩ : almostAbelianLie D') := by
          have h1 : ψ e₀ = ⟨⟨(ψ e₀).left.val⟩, ⟨α.1⟩⟩ := by
            ext <;> rfl
          have h2 : ψ ⟨⟨v⟩, 0⟩ = ⟨⟨Φ v⟩, 0⟩ := by
            ext
            · rfl
            · exact congrArg AbelianLie.val (hright v)
          rw [h1, h2, almostAbelianLie_lie_mk]
          ext <;> simp
        rw [hrhs] at hbr
        exact congrArg (fun z : almostAbelianLie D' ↦ z.left.val) hbr
      refine ⟨α, Φ.symm, LinearMap.ext fun v ↦ ?_⟩
      simpa using (hcomm (Φ.symm v)).symm
    · obtain ⟨x, hxI₁, hxI₀'⟩ : ∃ x ∈ I₁, x ∉ I₀' := by
        by_contra hall
        push Not at hall
        exact hsub fun x hx ↦ hall x hx
      have hxr : x.right.val ≠ 0 := fun h0 ↦
        hxI₀' ((SemiDirectSum.mem_inlIdeal_iff _).mpr (AbelianLie.ext h0))
      let x₀ : almostAbelianLie D' := (x.right.val)⁻¹ • x
      have hx₀I₁ : x₀ ∈ I₁ := I₁.smul_mem _ hxI₁
      have hx₀r : x₀.right = ⟨1⟩ := by
        apply AbelianLie.ext
        change (x.right.val)⁻¹ * x.right.val = 1
        exact inv_mul_cancel₀ hxr
      have hx₀I₀' : x₀ ∉ I₀' := fun h ↦ by
        have h1 := congrArg AbelianLie.val ((SemiDirectSum.mem_inlIdeal_iff _).mp h)
        rw [hx₀r] at h1
        exact one_ne_zero h1
      have hI₁ab : ∀ a ∈ I₁, ∀ b ∈ I₁, ⁅a, b⁆ = 0 := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        change ⁅ψ a, ψ b⁆ = 0
        rw [← ψ.map_lie]
        have hzero : ⁅a, b⁆ = 0 := by
          have ha0 : a.right = 0 := (SemiDirectSum.mem_inlIdeal_iff _).mp ha
          have hb0 : b.right = 0 := (SemiDirectSum.mem_inlIdeal_iff _).mp hb
          rcases a with ⟨va, ta⟩
          rcases b with ⟨vb, tb⟩
          change ta = 0 at ha0
          change tb = 0 at hb0
          subst ha0 hb0
          rw [almostAbelianLie_lie_mk]
          ext <;> simp
        rw [hzero, map_zero]
      have hD'mem (v : V) : inlV D' (D' v) ∈ I₀'.toSubmodule ⊓ I₁.toSubmodule := by
        have heq : ⁅x₀, inlV D' v⁆ = inlV D' (D' v) := by
          rcases x₀ with ⟨vx, tx⟩
          change AbelianLie K at tx
          have htx : tx = ⟨1⟩ := hx₀r
          subst htx
          rw [inlV_apply, inlV_apply, almostAbelianLie_lie_mk]
          ext <;> simp
        rw [← heq]
        refine ⟨?_, ?_⟩
        · have hv : inlV D' v ∈ I₀' := by
            rw [SemiDirectSum.mem_inlIdeal_iff, inlV_apply]
          exact I₀'.lie_mem hv
        · rw [← lie_skew]
          exact I₁.neg_mem (I₁.lie_mem hx₀I₁)
      have hsqD' : D' ∘ₗ D' = 0 := LinearMap.ext fun v ↦ by
        have h0 := hI₁ab x₀ hx₀I₁ (inlV D' (D' v)) (hD'mem v).2
        have hbr : ⁅x₀, inlV D' (D' v)⁆ = inlV D' (D' (D' v)) := by
          rcases x₀ with ⟨vx, tx⟩
          have htx : tx = ⟨1⟩ := hx₀r
          subst htx
          rw [inlV_apply, inlV_apply, almostAbelianLie_lie_mk]
          ext <;> simp
        rw [hbr] at h0
        exact inlV_injective D' (h0.trans (map_zero (inlV D')).symm)
      have hinf_le : I₀'.toSubmodule ⊓ I₁.toSubmodule ≤ (LinearMap.ker D').map (inlV D') := by
        intro y ⟨hy0, hy1⟩
        have hyr : y.right = 0 := (SemiDirectSum.mem_inlIdeal_iff _).mp hy0
        have h0 := hI₁ab x₀ hx₀I₁ y hy1
        have hbr : ⁅x₀, y⁆ = inlV D' (D' y.left.val) := by
          rcases x₀ with ⟨vx, tx⟩
          rcases y with ⟨vy, ty⟩
          have htx : tx = ⟨1⟩ := hx₀r
          have hty : ty = 0 := hyr
          subst htx hty
          rw [inlV_apply, almostAbelianLie_lie_mk]
          ext <;> simp
        rw [hbr] at h0
        have hker : y.left.val ∈ LinearMap.ker D' :=
          LinearMap.mem_ker.mpr (inlV_injective D' (h0.trans (map_zero (inlV D')).symm))
        refine ⟨y.left.val, hker, ?_⟩
        rw [inlV_apply]
        ext
        · rfl
        · exact congrArg AbelianLie.val hyr.symm
      have hsup : I₀'.toSubmodule ⊔ I₁.toSubmodule = ⊤ := by
        have hdimI₀' : Module.finrank K I₀'.toSubmodule + 1 =
            Module.finrank K (almostAbelianLie D') := by
          have e0 : V ≃ₗ[K] I₀'.toSubmodule :=
            LinearEquiv.ofInjective (inlV D') (inlV_injective D') |>.trans
              (LinearEquiv.ofEq _ _ <| by
                ext z
                simp only [LinearMap.mem_range, LieSubmodule.mem_toSubmodule]
                constructor
                · rintro ⟨v, rfl⟩; rw [inlV_apply, SemiDirectSum.mem_inlIdeal_iff]
                · intro h; refine ⟨z.left.val, ?_⟩
                  rw [inlV_apply]
                  have hr : z.right = 0 := (SemiDirectSum.mem_inlIdeal_iff _).mp h
                  ext <;> simp [hr])
          rw [← e0.finrank_eq, idealfinrank_almostAbelianLie]
        have hc : IsCompl I₀'.toSubmodule (Submodule.span K {x₀}) := by
          have hdisj : Disjoint I₀'.toSubmodule (Submodule.span K {x₀}) :=
            Submodule.disjoint_span_singleton.mpr fun hx ↦ absurd hx hx₀I₀'
          have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx₀I₀' (h0 ▸ I₀'.zero_mem)
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq I₀'.toSubmodule
            (Submodule.span K {x₀})
          rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hx₀0] at hadd
          exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (by omega))⟩
        exact eq_top_iff.mpr (hc.codisjoint.eq_top ▸ sup_le le_sup_left
          (le_trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀I₁)) le_sup_right))
      have hdimI₀ : Module.finrank K I₀.toSubmodule = Module.finrank K V := by
        have e0 : V ≃ₗ[K] I₀.toSubmodule :=
          LinearEquiv.ofInjective (inlV D) (inlV_injective D) |>.trans
            (LinearEquiv.ofEq _ _ <| by
              ext z
              simp only [LinearMap.mem_range, LieSubmodule.mem_toSubmodule]
              constructor
              · rintro ⟨v, rfl⟩; rw [inlV_apply, SemiDirectSum.mem_inlIdeal_iff]
              · intro h; refine ⟨z.left.val, ?_⟩
                rw [inlV_apply]
                have hr : z.right = 0 := (SemiDirectSum.mem_inlIdeal_iff _).mp h
                ext <;> simp [hr])
        exact e0.finrank_eq.symm
      have hdimI₀' : Module.finrank K I₀'.toSubmodule = Module.finrank K V := by
        have e0 : V ≃ₗ[K] I₀'.toSubmodule :=
          LinearEquiv.ofInjective (inlV D') (inlV_injective D') |>.trans
            (LinearEquiv.ofEq _ _ <| by
              ext z
              simp only [LinearMap.mem_range, LieSubmodule.mem_toSubmodule]
              constructor
              · rintro ⟨v, rfl⟩; rw [inlV_apply, SemiDirectSum.mem_inlIdeal_iff]
              · intro h; refine ⟨z.left.val, ?_⟩
                rw [inlV_apply]
                have hr : z.right = 0 := (SemiDirectSum.mem_inlIdeal_iff _).mp h
                ext <;> simp [hr])
        exact e0.finrank_eq.symm
      have hdimI₁ : Module.finrank K I₁.toSubmodule = Module.finrank K V := by
        have hinj : Function.Injective (ψ.toLinearMap.comp I₀.toSubmodule.subtype) :=
          ψ.injective.comp Subtype.coe_injective
        have e1 : I₀.toSubmodule ≃ₗ[K] I₁.toSubmodule :=
          (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ <| by
            ext z; simp [I₁])
        rw [← e1.finrank_eq, hdimI₀]
      have hVpos : 1 ≤ Module.finrank K V := by
        by_contra h0
        have hfin0 : Module.finrank K V = 0 := by omega
        have : Subsingleton V := (Module.finrank_zero_iff (R := K)).mp hfin0
        exact hD (Subsingleton.elim D 0)
      have hinf_dim : Module.finrank K ↥(I₀'.toSubmodule ⊓ I₁.toSubmodule) =
          Module.finrank K V - 1 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq I₀'.toSubmodule I₁.toSubmodule
        rw [hsup, finrank_top, idealfinrank_almostAbelianLie, hdimI₀', hdimI₁] at hadd
        omega
      have hker_dim : Module.finrank K V - 1 ≤ Module.finrank K (LinearMap.ker D') := by
        have hle := Submodule.finrank_mono hinf_le
        have eker : LinearMap.ker D' ≃ₗ[K] ((LinearMap.ker D').map (inlV D')) :=
          Submodule.equivMapOfInjective (inlV D') (inlV_injective D') _
        rw [← eker.finrank_eq] at hle
        omega
      have hrk' := LinearMap.finrank_range_add_finrank_ker D'
      have hrange_pos' : 1 ≤ Module.finrank K (LinearMap.range D') :=
        (Module.finrank_pos_iff (R := K)).mpr
          (Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hD'))
      have hrD' : Module.finrank K (LinearMap.range D') = 1 := by omega
      have hder_eq : (LieAlgebra.derivedSeries K (almostAbelianLie D) 1).toSubmodule.map
          ψ.toLinearMap = (LieAlgebra.derivedSeries K (almostAbelianLie D') 1).toSubmodule := by
        have hmap := congrArg LieSubmodule.toSubmodule
          (LieIdeal.derivedSeries_map_eq 1 ψ.surjective)
        rw [LieIdeal.coe_map_of_surjective ψ.surjective] at hmap
        exact hmap
      have hder_dim :
          Module.finrank K (LieAlgebra.derivedSeries K (almostAbelianLie D) 1).toSubmodule =
          Module.finrank K
            (LieAlgebra.derivedSeries K (almostAbelianLie D') 1).toSubmodule := by
        rw [← hder_eq]
        exact (Submodule.equivMapOfInjective ψ.toLinearMap ψ.injective _).finrank_eq
      have hrange_eq (T : Module.End K V) :
          Module.finrank K (LieAlgebra.derivedSeries K (almostAbelianLie T) 1).toSubmodule =
            Module.finrank K (LinearMap.range T) := by
        rw [derivedSeries_one_almostAbelianLie]
        exact (Submodule.equivMapOfInjective (inlV T) (inlV_injective T) _).finrank_eq.symm
      have hrD : Module.finrank K (LinearMap.range D) = 1 := by
        rw [← hrange_eq D, hder_dim, hrange_eq D', hrD']
      have hcent_eq : (LieAlgebra.center K (almostAbelianLie D)).toSubmodule.map ψ.toLinearMap =
          (LieAlgebra.center K (almostAbelianLie D')).toSubmodule := by
        ext z
        simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule,
          LieModule.mem_maxTrivSubmodule, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom]
        constructor
        · rintro ⟨a, ha, rfl⟩ w
          obtain ⟨b, rfl⟩ := ψ.surjective w
          change ⁅ψ b, ψ a⁆ = 0
          rw [← ψ.map_lie, ha b, map_zero]
        · intro hz
          refine ⟨ψ.symm z, fun b ↦ ψ.injective ?_, ψ.apply_symm_apply z⟩
          change ψ ⁅b, ψ.symm z⁆ = ψ 0
          rw [ψ.map_lie, ψ.apply_symm_apply, map_zero]
          exact hz (ψ b)
      have hder_le' : (LieAlgebra.derivedSeries K (almostAbelianLie D') 1).toSubmodule ≤
          (LieAlgebra.center K (almostAbelianLie D')).toSubmodule := by
        rw [derivedSeries_one_almostAbelianLie, center_almostAbelianLie hD']
        refine Submodule.map_mono fun w hw ↦ ?_
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
        exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hsqD' u)
      have hder_le : (LieAlgebra.derivedSeries K (almostAbelianLie D) 1).toSubmodule ≤
          (LieAlgebra.center K (almostAbelianLie D)).toSubmodule := by
        intro a ha
        have ha' : ψ a ∈ (LieAlgebra.center K (almostAbelianLie D')).toSubmodule := by
          rw [← hder_eq] at hder_le'
          exact hder_le' ⟨a, ha, rfl⟩
        rw [← hcent_eq] at ha'
        rcases ha' with ⟨b, hb, hba⟩
        exact (ψ.injective hba) ▸ hb
      have hsqD : D ∘ₗ D = 0 := LinearMap.ext fun v ↦ by
        have hmem : inlV D (D v) ∈ (LieAlgebra.center K (almostAbelianLie D)).toSubmodule := by
          apply hder_le
          rw [derivedSeries_one_almostAbelianLie]
          exact ⟨D v, LinearMap.mem_range_self D v, rfl⟩
        rw [center_almostAbelianLie hD] at hmem
        rcases hmem with ⟨w, hw, hweq⟩
        change D (D v) = 0
        rw [← inlV_injective D hweq]
        exact LinearMap.mem_ker.mp hw
      obtain ⟨Φ, hΦ⟩ := exists_conj_of_finrank_range_eq_one_of_sq_eq_zero hrD hsqD hrD' hsqD'
      exact ⟨1, Φ, by simpa using hΦ⟩
  · rintro ⟨α, Φ, h⟩
    exact ⟨almostAbelianLie_equiv_of_propSimilar α Φ h⟩

end AlmostAbelianIsomorphism

section GL0Classification

/-- The set `GL0 K V` of invertible linear endomorphisms `D : Module.End K V` whose
complexification `D.baseChange ℂ` has no pair of eigenvalues summing to zero. -/
def GL0 (K V : Type*) [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V] :
    Set (Module.End K V) :=
  {D | IsUnit D ∧
    ∀ μ ν : ℂ, Module.End.HasEigenvalue (D.baseChange ℂ) μ →
      Module.End.HasEigenvalue (D.baseChange ℂ) ν → μ + ν ≠ 0}

/-- Membership characterization for `GL0 K V`. -/
@[simp]
theorem mem_GL0_iff {K V : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
    (D : Module.End K V) :
    D ∈ GL0 K V ↔
      IsUnit D ∧
        ∀ μ ν : ℂ, Module.End.HasEigenvalue (D.baseChange ℂ) μ →
          Module.End.HasEigenvalue (D.baseChange ℂ) ν → μ + ν ≠ 0 :=
  Iff.rfl

/-- Every element of `GL0 K V` on a nontrivial vector space `V` is nonzero. -/
theorem ne_zero_of_mem_GL0 {K V : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
    [Nontrivial V] {D : Module.End K V} (hD : D ∈ GL0 K V) : D ≠ 0 := by
  intro h0
  rw [mem_GL0_iff, h0] at hD
  exact not_isUnit_zero hD.1

private lemma isUnit_baseChange_iff
    {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (D : Module.End K V) :
    IsUnit (D.baseChange L) ↔ IsUnit D := by
  constructor
  · intro hL
    have _ : FiniteDimensional L (L ⊗[K] V) :=
      Module.Finite.of_basis ((Module.finBasis K V).baseChange L)
    rw [LinearMap.isUnit_iff_ker_eq_bot] at hL ⊢
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hmem : (1 : L) ⊗ₜ[K] v ∈ LinearMap.ker (D.baseChange L) := by
      rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, hv, TensorProduct.tmul_zero]
    rw [hL, Submodule.mem_bot] at hmem
    let hb := Module.finBasis K V
    let hbc := hb.baseChange L
    rw [Submodule.mem_bot]
    apply hb.ext_elem
    intro i
    have hi : hbc.repr ((1 : L) ⊗ₜ[K] v) i = 0 := by rw [hmem, map_zero, Finsupp.zero_apply]
    simp only [hbc, Module.Basis.baseChange_repr_tmul, mul_one, Algebra.smul_def] at hi
    rw [map_zero]
    exact (RingHom.injective (algebraMap K L)) (by simpa using hi)
  · rintro ⟨u, hu⟩
    have hcomp (f g : Module.End K V) (hfg : f ∘ₗ g = 1) :
        (f.baseChange L) ∘ₗ (g.baseChange L) = 1 := by
      refine LinearMap.ext fun x ↦ ?_
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        change f.baseChange L (g.baseChange L (a ⊗ₜ[K] v)) = a ⊗ₜ[K] v
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← LinearMap.comp_apply,
          hfg, one_apply_eq_self]
      | add x y hx hy => simp [map_add, hx, hy]
    refine ⟨⟨u.val.baseChange L, u.inv.baseChange L, ?_, ?_⟩, ?_⟩
    · exact hcomp u.val u.inv u.val_inv
    · exact hcomp u.inv u.val u.inv_val
    · simp [hu]

private def alternatingOfBilinear
    {K V N : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
    (B : V →ₗ[K] V →ₗ[K] N) (hB : ∀ v : V, B v v = 0) :
    V [⋀^Fin 2]→ₗ[K] N where
  toFun v := B (v 0) (v 1)
  map_update_add' m i x y := by
    fin_cases i
    · change B (Function.update m 0 (x + y) 0) (Function.update m 0 (x + y) 1) =
        B (Function.update m 0 x 0) (Function.update m 0 x 1) +
        B (Function.update m 0 y 0) (Function.update m 0 y 1)
      simp [map_add]
    · change B (Function.update m 1 (x + y) 0) (Function.update m 1 (x + y) 1) =
        B (Function.update m 1 x 0) (Function.update m 1 x 1) +
        B (Function.update m 1 y 0) (Function.update m 1 y 1)
      simp [map_add]
  map_update_smul' m i c x := by
    fin_cases i
    · change B (Function.update m 0 (c • x) 0) (Function.update m 0 (c • x) 1) =
        c • B (Function.update m 0 x 0) (Function.update m 0 x 1)
      simp [map_smul]
    · change B (Function.update m 1 (c • x) 0) (Function.update m 1 (c • x) 1) =
        c • B (Function.update m 1 x 0) (Function.update m 1 x 1)
      simp [map_smul]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hv ▸ hB (v 0)
    · exact hv ▸ hB (v 1)
    · exact absurd rfl hij

private lemma altSwap
    {K V N : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
    (ω : V [⋀^Fin 2]→ₗ[K] N) (x y : V) :
    ω ![x, y] = -ω ![y, x] := by
  have hs := ω.map_swap (v := ![x, y]) (i := 0) (j := 1) (by decide)
  have hsw : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    ext i; fin_cases i <;> rfl
  rw [hsw] at hs
  rw [hs, neg_neg]

private lemma altExpand
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ω : V [⋀^Fin 2]→ₗ[K] K) {n : ℕ} (b : Basis (Fin n) K V) (v₁ v₂ : V) :
    ω ![v₁, v₂] = ∑ i, ∑ j, b.repr v₁ i * b.repr v₂ j * ω ![b i, b j] := by
  have hupd₀ (z w : V) : Function.update ![0, w] (0 : Fin 2) z = ![z, w] := by
    ext i; fin_cases i <;> rfl
  have hupd₁ (z w : V) : Function.update ![z, 0] (1 : Fin 2) w = ![z, w] := by
    ext i; fin_cases i <;> rfl
  let hL (w : V) : V →ₗ[K] K :=
    { toFun := fun z ↦ ω ![z, w]
      map_add' := fun a c ↦ by
        simpa [hupd₀] using ω.map_update_add ![0, w] 0 a c
      map_smul' := fun r a ↦ by
        simpa [hupd₀] using ω.map_update_smul ![0, w] 0 r a }
  let hR (z : V) : V →ₗ[K] K :=
    { toFun := fun w ↦ ω ![z, w]
      map_add' := fun a c ↦ by
        simpa [hupd₁] using ω.map_update_add ![z, 0] 1 a c
      map_smul' := fun r a ↦ by
        simpa [hupd₁] using ω.map_update_smul ![z, 0] 1 r a }
  calc ω ![v₁, v₂]
      = hL v₂ (∑ i, b.repr v₁ i • b i) := by rw [b.sum_repr]; rfl
    _ = ∑ i, b.repr v₁ i * hR (b i) (∑ j, b.repr v₂ j • b j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, b.sum_repr]
        rfl
    _ = ∑ i, ∑ j, b.repr v₁ i * b.repr v₂ j * ω ![b i, b j] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        change b.repr v₁ i * (b.repr v₂ j * ω ![b i, b j]) = _
        ring

private lemma dualCancelSubmodule_baseChange_complex_eq_bot_iff
    {K V : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Module.End K V) :
    dualCancelSubmodule (D.baseChange ℂ) = ⊥ ↔ dualCancelSubmodule D = ⊥ := by
  constructor
  · intro hC
    rw [eq_bot_iff]
    intro ω hω
    let b := Module.finBasis K V
    let bC := b.baseChange ℂ
    let B : (ℂ ⊗[K] V) →ₗ[ℂ] (ℂ ⊗[K] V) →ₗ[ℂ] ℂ :=
      { toFun := fun u ↦
          { toFun := fun w ↦
              ∑ i, ∑ j, bC.repr u i * bC.repr w j * algebraMap K ℂ (ω ![b i, b j])
            map_add' := fun w₁ w₂ ↦ by
              simp only [map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c w ↦ by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by
          change ∑ i, ∑ j, bC.repr (u₁ + u₂) i * bC.repr w j *
              algebraMap K ℂ (ω ![b i, b j]) =
            (∑ i, ∑ j, bC.repr u₁ i * bC.repr w j * algebraMap K ℂ (ω ![b i, b j])) +
              (∑ i, ∑ j, bC.repr u₂ i * bC.repr w j * algebraMap K ℂ (ω ![b i, b j]))
          simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ LinearMap.ext fun w ↦ by
          change ∑ i, ∑ j, bC.repr (c • u) i * bC.repr w j *
              algebraMap K ℂ (ω ![b i, b j]) =
            c * ∑ i, ∑ j, bC.repr u i * bC.repr w j * algebraMap K ℂ (ω ![b i, b j])
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring }
    have hBalt (u : ℂ ⊗[K] V) : B u u = 0 := by
      set S := ∑ i, ∑ j, bC.repr u i * bC.repr u j * algebraMap K ℂ (ω ![b i, b j])
      have hS : S = -S := by
        calc S = ∑ j, ∑ i, bC.repr u i * bC.repr u j * algebraMap K ℂ (ω ![b i, b j]) :=
              Finset.sum_comm
          _ = ∑ j, ∑ i, -(bC.repr u j * bC.repr u i * algebraMap K ℂ (ω ![b j, b i])) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [altSwap ω (b i) (b j), map_neg]
              ring
          _ = -S := by simp only [Finset.sum_neg_distrib, S]
      have h2 : (2 : ℂ) * S = 0 := by linear_combination hS
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    let ωC : (ℂ ⊗[K] V) [⋀^Fin 2]→ₗ[ℂ] ℂ := alternatingOfBilinear B hBalt
    have hωC_tmul (v₁ v₂ : V) :
        ωC ![1 ⊗ₜ[K] v₁, 1 ⊗ₜ[K] v₂] = algebraMap K ℂ (ω ![v₁, v₂]) := by
      have hrepr (v : V) (i : Fin (Module.finrank K V)) :
          bC.repr (1 ⊗ₜ[K] v) i = algebraMap K ℂ (b.repr v i) := by
        simp [bC, Algebra.smul_def]
      change ∑ i, ∑ j, bC.repr (1 ⊗ₜ[K] v₁) i * bC.repr (1 ⊗ₜ[K] v₂) j *
          algebraMap K ℂ (ω ![b i, b j]) = algebraMap K ℂ (ω ![v₁, v₂])
      simp_rw [hrepr]
      rw [altExpand ω b v₁ v₂, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_mul]
    have hωC_mem : ωC ∈ dualCancelSubmodule (D.baseChange ℂ) := by
      rw [mem_dualCancelSubmodule]
      intro u w
      let F : (ℂ ⊗[K] V) →ₗ[ℂ] (ℂ ⊗[K] V) →ₗ[ℂ] ℂ :=
        { toFun := fun x ↦
            { toFun := fun y ↦ B ((D.baseChange ℂ) x) y + B x ((D.baseChange ℂ) y)
              map_add' := fun y₁ y₂ ↦ by simp only [map_add]; ring
              map_smul' := fun c y ↦ by
                simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
            change B ((D.baseChange ℂ) (x₁ + x₂)) y + B (x₁ + x₂) ((D.baseChange ℂ) y) =
              (B ((D.baseChange ℂ) x₁) y + B x₁ ((D.baseChange ℂ) y)) +
                (B ((D.baseChange ℂ) x₂) y + B x₂ ((D.baseChange ℂ) y))
            simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
            change B ((D.baseChange ℂ) (c • x)) y + B (c • x) ((D.baseChange ℂ) y) =
              c * (B ((D.baseChange ℂ) x) y + B x ((D.baseChange ℂ) y))
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
      change F u w = 0
      induction u using TensorProduct.inductionOn with
      | tmul a v₁ =>
        induction w using TensorProduct.inductionOn with
        | tmul c v₂ =>
          have hsm₁ : a ⊗ₜ[K] v₁ = a • ((1 : ℂ) ⊗ₜ[K] v₁) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hsm₂ : c ⊗ₜ[K] v₂ = c • ((1 : ℂ) ⊗ₜ[K] v₂) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hsm₁, hsm₂, map_smul F, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
          have h11 : F (1 ⊗ₜ[K] v₁) (1 ⊗ₜ[K] v₂) = 0 := by
            change B ((D.baseChange ℂ) (1 ⊗ₜ[K] v₁)) (1 ⊗ₜ[K] v₂) +
              B (1 ⊗ₜ[K] v₁) ((D.baseChange ℂ) (1 ⊗ₜ[K] v₂)) = 0
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
            change ωC ![1 ⊗ₜ[K] D v₁, 1 ⊗ₜ[K] v₂] + ωC ![1 ⊗ₜ[K] v₁, 1 ⊗ₜ[K] D v₂] = 0
            rw [hωC_tmul, hωC_tmul, ← map_add, (mem_dualCancelSubmodule D ω).mp hω v₁ v₂,
              map_zero]
          rw [h11, mul_zero, mul_zero]
        | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
      | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
    rw [hC, Submodule.mem_bot] at hωC_mem
    rw [Submodule.mem_bot]
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    apply RingHom.injective (algebraMap K ℂ)
    rw [← hωC_tmul (v 0) (v 1), hωC_mem]
    simp
  · intro hK
    rw [eq_bot_iff]
    intro ωC hωC
    have hsm (c : K) (a : V) :
        (1 : ℂ) ⊗ₜ[K] (c • a) = (algebraMap K ℂ c) • ((1 : ℂ) ⊗ₜ[K] a) := by
      rw [algebraMap_smul, TensorProduct.tmul_smul]
    have hupd₀ (z w : ℂ ⊗[K] V) : Function.update ![0, w] (0 : Fin 2) z = ![z, w] := by
      ext i; fin_cases i <;> rfl
    have hupd₁ (z w : ℂ ⊗[K] V) : Function.update ![z, 0] (1 : Fin 2) w = ![z, w] := by
      ext i; fin_cases i <;> rfl
    let BC : (ℂ ⊗[K] V) →ₗ[ℂ] (ℂ ⊗[K] V) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦
          { toFun := fun y ↦ ωC ![x, y]
            map_add' := fun a b ↦ by
              simpa [hupd₁] using ωC.map_update_add ![x, 0] 1 a b
            map_smul' := fun r a ↦ by
              simpa [hupd₁] using ωC.map_update_smul ![x, 0] 1 r a }
        map_add' := fun a b ↦ LinearMap.ext fun y ↦ by
          change ωC ![a + b, y] = ωC ![a, y] + ωC ![b, y]
          simpa [hupd₀] using ωC.map_update_add ![0, y] 0 a b
        map_smul' := fun r a ↦ LinearMap.ext fun y ↦ by
          change ωC ![r • a, y] = r • ωC ![a, y]
          simpa [hupd₀] using ωC.map_update_smul ![0, y] 0 r a }
    have htmul (v₁ v₂ : V) : ωC ![1 ⊗ₜ[K] v₁, 1 ⊗ₜ[K] v₂] = 0 := by
      by_contra hnz
      let g : K →ₗ[K] ℂ := LinearMap.toSpanSingleton K ℂ (ωC ![1 ⊗ₜ[K] v₁, 1 ⊗ₜ[K] v₂])
      have hg_ker : LinearMap.ker g = ⊥ := by
        rw [eq_bot_iff]
        intro c hc
        rw [LinearMap.mem_ker] at hc
        change c • ωC ![1 ⊗ₜ[K] v₁, 1 ⊗ₜ[K] v₂] = 0 at hc
        rw [Algebra.smul_def, mul_eq_zero] at hc
        rcases hc with hc0 | hzero
        · rw [Submodule.mem_bot]
          exact RingHom.injective (algebraMap K ℂ) (by simpa using hc0)
        · exact absurd hzero hnz
      obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective g hg_ker
      let Bf : V →ₗ[K] V →ₗ[K] K :=
        { toFun := fun x₁ ↦
            { toFun := fun x₂ ↦ f (BC (1 ⊗ₜ[K] x₁) (1 ⊗ₜ[K] x₂))
              map_add' := fun a b ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
              map_smul' := fun r a ↦ by
                rw [hsm, map_smul, RingHom.id_apply, algebraMap_smul, map_smul] }
          map_add' := fun a b ↦ LinearMap.ext fun y ↦ by
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
              TensorProduct.tmul_add, map_add]
          map_smul' := fun r a ↦ LinearMap.ext fun y ↦ by
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hsm, map_smul, LinearMap.smul_apply, RingHom.id_apply, algebraMap_smul,
              map_smul] }
      let ωf : V [⋀^Fin 2]→ₗ[K] K := alternatingOfBilinear Bf (fun x ↦ by
        change f (ωC ![1 ⊗ₜ[K] x, 1 ⊗ₜ[K] x]) = 0
        rw [ωC.map_eq_zero_of_eq ![1 ⊗ₜ[K] x, 1 ⊗ₜ[K] x] (i := 0) (j := 1) rfl (by decide),
          map_zero])
      have hωf_mem : ωf ∈ dualCancelSubmodule D := by
        rw [mem_dualCancelSubmodule]
        intro x₁ x₂
        have h := (mem_dualCancelSubmodule (D.baseChange ℂ) ωC).mp hωC (1 ⊗ₜ[K] x₁) (1 ⊗ₜ[K] x₂)
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h
        change f (ωC ![1 ⊗ₜ[K] D x₁, 1 ⊗ₜ[K] x₂]) + f (ωC ![1 ⊗ₜ[K] x₁, 1 ⊗ₜ[K] D x₂]) = 0
        rw [← map_add, h, map_zero]
      rw [hK, Submodule.mem_bot] at hωf_mem
      have hval := congrArg (fun φ : V [⋀^Fin 2]→ₗ[K] K ↦ φ ![v₁, v₂]) hωf_mem
      have h1 : f (g 1) = 1 := LinearMap.congr_fun hf 1
      have hg1 : g 1 = ωC ![1 ⊗ₜ[K] v₁, 1 ⊗ₜ[K] v₂] := one_smul K _
      rw [hg1] at h1
      change f (ωC ![1 ⊗ₜ[K] v₁, 1 ⊗ₜ[K] v₂]) = 0 at hval
      exact one_ne_zero (h1.symm.trans hval)
    rw [Submodule.mem_bot]
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, zero_apply]
    change BC (v 0) (v 1) = 0
    induction (v 0) using TensorProduct.inductionOn with
    | tmul a x =>
      induction (v 1) using TensorProduct.inductionOn with
      | tmul c y =>
        have hsm₁ : a ⊗ₜ[K] x = a • ((1 : ℂ) ⊗ₜ[K] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hsm₂ : c ⊗ₜ[K] y = c • ((1 : ℂ) ⊗ₜ[K] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm₁, hsm₂, map_smul BC, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
        change a * (c * ωC ![1 ⊗ₜ[K] x, 1 ⊗ₜ[K] y]) = 0
        rw [htmul x y, mul_zero, mul_zero]
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

/-- Over any subfield `K` of `ℂ`, `D ∈ GL0 K V` if and only if `almostAbelianLie D` is
cocomplete. -/
theorem mem_GL0_iff_isCocomplete
    {K V : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Module.End K V) :
    D ∈ GL0 K V ↔ IsCocomplete K (almostAbelianLie D) := by
  have _ : FiniteDimensional ℂ (ℂ ⊗[K] V) :=
    Module.Finite.of_basis ((Module.finBasis K V).baseChange ℂ)
  have hunit := isUnit_baseChange_iff (L := ℂ) D
  rw [mem_GL0_iff, ← hunit, ← isCocomplete_almostAbelianLie_iff_complex (D.baseChange ℂ),
    isCocomplete_almostAbelianLie_iff_dualCancelSubmodule_eq_bot_and_isUnit (D.baseChange ℂ),
    dualCancelSubmodule_baseChange_complex_eq_bot_iff D, hunit,
    ← isCocomplete_almostAbelianLie_iff_dualCancelSubmodule_eq_bot_and_isUnit D]

/-- Over `ℂ`, `D ∈ GL0 ℂ V` if and only if `almostAbelianLie D` is cocomplete. -/
theorem mem_GL0_iff_isCocomplete_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (D : Module.End ℂ V) :
    D ∈ GL0 ℂ V ↔ IsCocomplete ℂ (almostAbelianLie D) :=
  mem_GL0_iff_isCocomplete D

/-- Over `ℝ`, `D ∈ GL0 ℝ V` if and only if `almostAbelianLie D` is cocomplete. -/
theorem mem_GL0_iff_isCocomplete_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : Module.End ℝ V) :
    D ∈ GL0 ℝ V ↔ IsCocomplete ℝ (almostAbelianLie D) :=
  mem_GL0_iff_isCocomplete D

/-- Two cocomplete almost abelian Lie algebras `almostAbelianLie D₁` and `almostAbelianLie D₂`
with `D₁, D₂ ∈ GL0 K V` are isomorphic if and only if `PropSimilar D₁ D₂`. -/
theorem lieEquiv_almostAbelianLie_iff_propSimilar_of_mem_GL0
    {K V : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {D₁ D₂ : Module.End K V} (h₁ : D₁ ∈ GL0 K V) (h₂ : D₂ ∈ GL0 K V) :
    Nonempty (almostAbelianLie D₁ ≃ₗ⁅K⁆ almostAbelianLie D₂) ↔ PropSimilar D₁ D₂ := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hD₁ : D₁ = 0 := Subsingleton.elim _ _
    have hD₂ : D₂ = 0 := Subsingleton.elim _ _
    subst hD₁ hD₂
    exact ⟨fun _ ↦ propSimilar_equivalence.refl 0, fun _ ↦ ⟨LieEquiv.refl⟩⟩
  · exact lieEquiv_almostAbelianLie_iff_propSimilar
      (ne_zero_of_mem_GL0 h₁) (ne_zero_of_mem_GL0 h₂)

/-- Every `(n + 1)`-dimensional cocomplete almost abelian Lie algebra over `ℂ` is isomorphic to
`almostAbelianLie D` for some `D ∈ GL0 ℂ (Fin n → ℂ)`. -/
theorem exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_complex
    {C : Type*} [LieRing C] [LieAlgebra ℂ C] [FiniteDimensional ℂ C] {n : ℕ}
    (hdim : Module.finrank ℂ C = n + 1) (hAA : IsAlmostAbelian ℂ C) (hCoc : IsCocomplete ℂ C) :
    ∃ D ∈ GL0 ℂ (Fin n → ℂ), Nonempty (C ≃ₗ⁅ℂ⁆ almostAbelianLie D) := by
  obtain ⟨m, D, hm, _, ⟨e⟩⟩ := lieEquiv_almostAbelianLie_of_isAlmostAbelian hAA
  have hmn : m = n := by omega
  subst hmn
  have hDcoc : IsCocomplete ℂ (almostAbelianLie D) := (isCocomplete_congr e).mp hCoc
  exact ⟨D, (mem_GL0_iff_isCocomplete_complex D).mpr hDcoc, ⟨e⟩⟩

/-- Every `(n + 1)`-dimensional cocomplete almost abelian Lie algebra over `ℝ` is isomorphic to
`almostAbelianLie D` for some `D ∈ GL0 ℝ (Fin n → ℝ)`. -/
theorem exists_mem_GL0_of_isAlmostAbelian_of_isCocomplete_real
    {C : Type*} [LieRing C] [LieAlgebra ℝ C] [FiniteDimensional ℝ C] {n : ℕ}
    (hdim : Module.finrank ℝ C = n + 1) (hAA : IsAlmostAbelian ℝ C) (hCoc : IsCocomplete ℝ C) :
    ∃ D ∈ GL0 ℝ (Fin n → ℝ), Nonempty (C ≃ₗ⁅ℝ⁆ almostAbelianLie D) := by
  obtain ⟨m, D, hm, _, ⟨e⟩⟩ := lieEquiv_almostAbelianLie_of_isAlmostAbelian hAA
  have hmn : m = n := by omega
  subst hmn
  have hDcoc : IsCocomplete ℝ (almostAbelianLie D) := (isCocomplete_congr e).mp hCoc
  exact ⟨D, (mem_GL0_iff_isCocomplete_real D).mpr hDcoc, ⟨e⟩⟩

universe uK

/-- Bundled `(n + 1)`-dimensional cocomplete almost abelian Lie algebra over `K`. -/
structure AlmostAbelianCocompleteLie (K : Type uK) (n : ℕ) [Field K] where
  /-- The underlying Lie algebra carrier. -/
  carrier : Type uK
  /-- Lie ring instance on the carrier. -/
  [instLieRing : LieRing carrier]
  /-- Lie algebra instance on the carrier. -/
  [instLieAlgebra : LieAlgebra K carrier]
  /-- Finite-dimensionality of the carrier over `K`. -/
  [instFiniteDimensional : FiniteDimensional K carrier]
  /-- Dimension equals `n + 1`. -/
  finrank_eq : Module.finrank K carrier = n + 1
  /-- The carrier is almost abelian. -/
  isAlmostAbelian : IsAlmostAbelian K carrier
  /-- The carrier is cocomplete. -/
  isCocomplete : IsCocomplete K carrier

attribute [local instance] AlmostAbelianCocompleteLie.instLieRing
  AlmostAbelianCocompleteLie.instLieAlgebra AlmostAbelianCocompleteLie.instFiniteDimensional

/-- Isomorphism equivalence relation on `(n + 1)`-dimensional cocomplete almost abelian Lie
algebras over `K`. -/
def almostAbelianCocompleteSetoid (K : Type uK) (n : ℕ) [Field K] :
    Setoid (AlmostAbelianCocompleteLie K n) where
  r A B := Nonempty (A.carrier ≃ₗ⁅K⁆ B.carrier)
  iseqv :=
    { refl := fun _ ↦ ⟨LieEquiv.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Proportional similarity equivalence relation on `GL0 K (Fin n → K)`. -/
def propSimilarGL0Setoid (K : Type uK) (n : ℕ) [Field K] [Algebra K ℂ] :
    Setoid {D : Module.End K (Fin n → K) // D ∈ GL0 K (Fin n → K)} where
  r D₁ D₂ := PropSimilar D₁.1 D₂.1
  iseqv :=
    { refl := fun D ↦ propSimilar_equivalence.refl D.1
      symm := fun h ↦ propSimilar_equivalence.symm h
      trans := fun h₁ h₂ ↦ propSimilar_equivalence.trans h₁ h₂ }

private noncomputable def almostAbelianCocompleteToGL0
    (K : Type uK) [Field K] [Algebra K ℂ] (n : ℕ)
    (A : AlmostAbelianCocompleteLie K n) :
    {D : Module.End K (Fin n → K) // D ∈ GL0 K (Fin n → K)} := by
  have hex : ∃ D : Module.End K (Fin n → K),
      D ∈ GL0 K (Fin n → K) ∧ Nonempty (A.carrier ≃ₗ⁅K⁆ almostAbelianLie D) := by
    obtain ⟨m, D, hm, _, ⟨e⟩⟩ := lieEquiv_almostAbelianLie_of_isAlmostAbelian A.isAlmostAbelian
    have hmn : m = n := by
      have hdim := A.finrank_eq
      omega
    subst hmn
    exact ⟨D, (mem_GL0_iff_isCocomplete D).mpr ((isCocomplete_congr e).mp A.isCocomplete), ⟨e⟩⟩
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

private lemma almostAbelianCocompleteToGL0_equiv
    (K : Type uK) [Field K] [Algebra K ℂ] (n : ℕ)
    (A : AlmostAbelianCocompleteLie K n) :
    Nonempty (A.carrier ≃ₗ⁅K⁆ almostAbelianLie (almostAbelianCocompleteToGL0 K n A).1) := by
  have hex : ∃ D : Module.End K (Fin n → K),
      D ∈ GL0 K (Fin n → K) ∧ Nonempty (A.carrier ≃ₗ⁅K⁆ almostAbelianLie D) := by
    obtain ⟨m, D, hm, _, ⟨e⟩⟩ := lieEquiv_almostAbelianLie_of_isAlmostAbelian A.isAlmostAbelian
    have hmn : m = n := by
      have hdim := A.finrank_eq
      omega
    subst hmn
    exact ⟨D, (mem_GL0_iff_isCocomplete D).mpr ((isCocomplete_congr e).mp A.isCocomplete), ⟨e⟩⟩
  exact (Classical.choose_spec hex).2

/-- Explicit bijection between isomorphism classes of `(n + 1)`-dimensional cocomplete almost
abelian Lie algebras over `K` and proportional-similarity classes in `GL0 K (Fin n → K)`. -/
noncomputable def almostAbelianCocompleteQuotientEquiv
    (K : Type uK) [Field K] [Algebra K ℂ] (n : ℕ) [NeZero n] :
    Quotient (almostAbelianCocompleteSetoid K n) ≃ Quotient (propSimilarGL0Setoid K n) where
  toFun := Quotient.lift
    (fun A ↦ Quotient.mk (propSimilarGL0Setoid K n) (almostAbelianCocompleteToGL0 K n A))
    (fun A B ⟨eAB⟩ ↦ Quotient.sound <| by
      obtain ⟨eA⟩ := almostAbelianCocompleteToGL0_equiv K n A
      obtain ⟨eB⟩ := almostAbelianCocompleteToGL0_equiv K n B
      exact (lieEquiv_almostAbelianLie_iff_propSimilar_of_mem_GL0
        (almostAbelianCocompleteToGL0 K n A).2
        (almostAbelianCocompleteToGL0 K n B).2).mp ⟨eA.symm.trans (eAB.trans eB)⟩)
  invFun := Quotient.lift
    (fun D ↦ Quotient.mk (almostAbelianCocompleteSetoid K n)
      { carrier := almostAbelianLie D.1
        finrank_eq := by
          rw [idealfinrank_almostAbelianLie, Module.finrank_fin_fun]
        isAlmostAbelian := (isAlmostAbelian_almostAbelianLie_iff D.1).mpr (by
          have _ : Nontrivial (Fin n → K) :=
            ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ one_ne_zero (congrFun h ⟨0, NeZero.pos n⟩)⟩⟩
          exact ne_zero_of_mem_GL0 D.2)
        isCocomplete := (mem_GL0_iff_isCocomplete D.1).mp D.2 })
    (fun D₁ D₂ hsim ↦ Quotient.sound <| by
      rcases hsim with ⟨α, Φ, h⟩
      exact ⟨almostAbelianLie_equiv_of_propSimilar α Φ h⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h A =>
      apply Quotient.sound
      exact (almostAbelianCocompleteToGL0_equiv K n A).elim fun e ↦ ⟨e.symm⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h D =>
      apply Quotient.sound
      obtain ⟨e⟩ := almostAbelianCocompleteToGL0_equiv K n
        { carrier := almostAbelianLie D.1
          finrank_eq := by rw [idealfinrank_almostAbelianLie, Module.finrank_fin_fun]
          isAlmostAbelian := (isAlmostAbelian_almostAbelianLie_iff D.1).mpr (by
            have _ : Nontrivial (Fin n → K) :=
              ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ one_ne_zero (congrFun h ⟨0, NeZero.pos n⟩)⟩⟩
            exact ne_zero_of_mem_GL0 D.2)
          isCocomplete := (mem_GL0_iff_isCocomplete D.1).mp D.2 }
      exact (lieEquiv_almostAbelianLie_iff_propSimilar_of_mem_GL0
        (almostAbelianCocompleteToGL0 K n _).2 D.2).mp ⟨e.symm⟩

/-- Quotient classification equivalence for `(n + 1)`-dimensional cocomplete almost abelian Lie
algebras over `ℂ`. -/
noncomputable def almostAbelianCocompleteQuotientEquiv_complex (n : ℕ) [NeZero n] :
    Quotient (almostAbelianCocompleteSetoid ℂ n) ≃ Quotient (propSimilarGL0Setoid ℂ n) :=
  almostAbelianCocompleteQuotientEquiv ℂ n

/-- Quotient classification equivalence for `(n + 1)`-dimensional cocomplete almost abelian Lie
algebras over `ℝ`. -/
noncomputable def almostAbelianCocompleteQuotientEquiv_real (n : ℕ) [NeZero n] :
    Quotient (almostAbelianCocompleteSetoid ℝ n) ≃ Quotient (propSimilarGL0Setoid ℝ n) :=
  almostAbelianCocompleteQuotientEquiv ℝ n

end GL0Classification

end Papers.arxiv_2511_12531
