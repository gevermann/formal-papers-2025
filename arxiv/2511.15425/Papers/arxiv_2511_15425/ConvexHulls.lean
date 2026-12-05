module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Papers.arxiv_2511_15425.ExtendedMeasures

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp

/-!
# Linear, Convex, Conic, and Integral Hulls and Subsampling

Foundation module for linear, convex, conic, and integral hulls, supporting hyperplanes,
row-rank/column-rank equality, Carathéodory–Tchakaloff subsampling, and effective real dimension
of scalar function spaces in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.linHull`, `reFun`, `imFun`, `reLinearMap`, `imLinearMap`,
  `reSubspace`, `imSubspace`, `effDim`, `finrank_le_effDim`, `effDim_le_two_mul_finrank`:
  linear hull, real/imaginary projections, and effective real dimension.
* `Papers.arxiv_2511_15425.column_rank`, `exists_nodes_column_basis`,
  `linHull_range_eq_of_linearIndependent`, `intLinHull`, `intLinHull_eq_linHull`,
  `dimension_subsampling`: row-rank/column-rank coincidence, integral linear hull, and
  dimension-based subsampling.
* `Papers.arxiv_2511_15425.coneHull`, `intConvHull`, `intConeHull`,
  `IsSupportingHyperplane`, `exists_isSupportingHyperplane`, `intConvHull_eq_convexHull`,
  `intConeHull_eq_coneHull`: conic hull, integral convex and conic hulls, supporting hyperplanes,
  and equality of integral and classical hulls in finite-dimensional `𝕜`-spaces.
* `Papers.arxiv_2511_15425.caratheodory_coneHull`, `caratheodory_convexHull`,
  `caratheodory_subsampling_coneHull`, `caratheodory_subsampling_convexHull`,
  `caratheodory_tchakaloff_subsampling_cone`, `caratheodory_tchakaloff_subsampling_conv`,
  `effDim_eq_finrank_span_range`: Carathéodory's theorem in `𝕜^n`, Carathéodory–Tchakaloff
  subsampling, and the column-space formula for `effDim`.

## Source correspondence

* `def:lin_hull`, `eqdef:Re-Op`, `eqdef:Im-Op`, `def:eff_dim`: `linHull`, `reFun`, `imFun`,
  `reSubspace`, `imSubspace`, `effDim`, `finrank_le_effDim`, `effDim_le_two_mul_finrank`.
* `lem:column_rank`, `cor:column_rank`, `def:int_lin_hull`, `lem:intlin_eq_lin`, `ContSub`:
  `column_rank`, `exists_nodes_column_basis`, `linHull_range_eq_of_linearIndependent`,
  `intLinHull`, `intLinHull_eq_linHull`, `dimension_subsampling`.
* `def:conic_hull`, `def:int_conic_hull`, `def:support_hyperplane`, `thm:support_hyperplane`,
  `lem:intcone_eq_cone`: `coneHull`, `intConvHull`, `intConeHull`, `IsSupportingHyperplane`,
  `exists_isSupportingHyperplane`, `intConvHull_eq_convexHull`, `intConeHull_eq_coneHull`.
* `CarClassic`, `CarSub`, `prop:ContCarSub`, `lem:effdim`: `caratheodory_coneHull`,
  `caratheodory_convexHull`, `caratheodory_subsampling_coneHull`,
  `caratheodory_subsampling_convexHull`, `caratheodory_tchakaloff_subsampling_cone`,
  `caratheodory_tchakaloff_subsampling_conv`, `effDim_eq_finrank_span_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Linear Hull, Real/Imaginary Projections, and Effective Real Dimension -/

section LinearHullAndEffDim

/-- Linear hull of a subset `M` of a `𝕜`-module `E`. -/
def linHull (𝕜 : Type*) [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (M : Set E) : Set E :=
  (Submodule.span 𝕜 M : Set E)

theorem linHull_def (𝕜 : Type*) [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (M : Set E) : linHull 𝕜 M = (Submodule.span 𝕜 M : Set E) := by rw [linHull]

@[simp, grind =]
theorem mem_linHull_iff {𝕜 : Type*} [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {M : Set E} {x : E} : x ∈ linHull 𝕜 M ↔ x ∈ Submodule.span 𝕜 M := by rw [linHull]; rfl

theorem subset_linHull (𝕜 : Type*) [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (M : Set E) : M ⊆ linHull 𝕜 M := Submodule.subset_span

theorem zero_mem_linHull (𝕜 : Type*) [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    (M : Set E) : (0 : E) ∈ linHull 𝕜 M := (Submodule.span 𝕜 M).zero_mem

theorem linHull_mono (𝕜 : Type*) [Semiring 𝕜] {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
    {M₁ M₂ : Set E} (h : M₁ ⊆ M₂) : linHull 𝕜 M₁ ⊆ linHull 𝕜 M₂ := Submodule.span_mono h

/-- Finite-sum characterization of `linHull 𝕜 M` over `Fin N` (`N ≥ 1` when `M.Nonempty`). -/
theorem mem_linHull_iff_exists_sum_fin {𝕜 : Type*} [Semiring 𝕜] {E : Type*} [AddCommMonoid E]
    [Module 𝕜 E] {M : Set E} (hM : M.Nonempty) {x : E} :
    x ∈ linHull 𝕜 M ↔
      ∃ (N : ℕ) (_ : 0 < N) (c : Fin N → 𝕜) (v : Fin N → E),
        (∀ j, v j ∈ M) ∧ ∑ j, c j • v j = x := by
  classical
  constructor
  · intro hx
    rw [mem_linHull_iff, Submodule.mem_span_set] at hx
    rcases hx with ⟨f, hf_supp, rfl⟩
    by_cases h0 : f.support.card = 0
    · obtain ⟨m₀, hm₀⟩ := hM
      refine ⟨1, Nat.zero_lt_one, 0, fun _ ↦ m₀, fun _ ↦ hm₀, ?_⟩
      simp [Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)]
    · let e : Fin f.support.card ≃ f.support := f.support.equivFin.symm
      refine ⟨f.support.card, Nat.pos_of_ne_zero h0, fun j ↦ f (e j), fun j ↦ (e j : E),
        fun j ↦ hf_supp (e j).2, ?_⟩
      rw [Finsupp.sum, ← Finset.sum_attach (s := f.support)]
      exact Equiv.sum_comp e fun y : f.support ↦ f y • (y : E)
  · rintro ⟨N, -, c, v, hv, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hv j))

/-- Equality of `linHull 𝕜 M` with the set of nonempty finite linear combinations. -/
theorem linHull_eq_setOf_sum_fin {𝕜 : Type*} [Semiring 𝕜] {E : Type*} [AddCommMonoid E]
    [Module 𝕜 E] {M : Set E} (hM : M.Nonempty) :
    linHull 𝕜 M =
      {x : E | ∃ (N : ℕ) (_ : 0 < N) (c : Fin N → 𝕜) (v : Fin N → E),
        (∀ j, v j ∈ M) ∧ ∑ j, c j • v j = x} := by
  ext x; exact mem_linHull_iff_exists_sum_fin hM

/-- Pointwise real-part projection `f ↦ (x ↦ RCLike.re (f x))`. -/
def reFun {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) : Ω → ℝ := fun x ↦ RCLike.re (f x)

theorem reFun_def {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) :
    reFun f = fun x ↦ RCLike.re (f x) := funext fun x ↦ by rw [reFun]

@[simp, grind =]
theorem reFun_apply {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) (x : Ω) :
    reFun f x = RCLike.re (f x) := by rw [reFun]

@[simp, grind =] theorem reFun_zero {Ω 𝕜 : Type*} [RCLike 𝕜] : reFun (0 : Ω → 𝕜) = 0 := by ext; simp
@[simp, grind =] theorem reFun_add {Ω 𝕜 : Type*} [RCLike 𝕜] (f g : Ω → 𝕜) :
    reFun (f + g) = reFun f + reFun g := by ext; simp
@[simp, grind =] theorem reFun_real_smul {Ω 𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (f : Ω → 𝕜) :
    reFun (r • f) = r • reFun f := by ext; simp [RCLike.smul_re]

/-- Pointwise imaginary-part projection `f ↦ (x ↦ RCLike.im (f x))`. -/
def imFun {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) : Ω → ℝ := fun x ↦ RCLike.im (f x)

theorem imFun_def {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) :
    imFun f = fun x ↦ RCLike.im (f x) := funext fun x ↦ by rw [imFun]

@[simp, grind =]
theorem imFun_apply {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) (x : Ω) :
    imFun f x = RCLike.im (f x) := by rw [imFun]

@[simp, grind =] theorem imFun_zero {Ω 𝕜 : Type*} [RCLike 𝕜] : imFun (0 : Ω → 𝕜) = 0 := by ext; simp
@[simp, grind =] theorem imFun_add {Ω 𝕜 : Type*} [RCLike 𝕜] (f g : Ω → 𝕜) :
    imFun (f + g) = imFun f + imFun g := by ext; simp
@[simp, grind =] theorem imFun_real_smul {Ω 𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (f : Ω → 𝕜) :
    imFun (r • f) = r • imFun f := by ext; simp [RCLike.smul_im]
@[simp, grind =] theorem reFun_real_eq {Ω : Type*} (f : Ω → ℝ) : reFun f = f := by ext; simp
@[simp, grind =] theorem imFun_real_eq_zero {Ω : Type*} (f : Ω → ℝ) : imFun f = 0 := by ext; simp

/-- Real-linear map sending `f : Ω → 𝕜` to `reFun f : Ω → ℝ`. -/
noncomputable def reLinearMap (Ω 𝕜 : Type*) [RCLike 𝕜] : (Ω → 𝕜) →ₗ[ℝ] (Ω → ℝ) where
  toFun := reFun
  map_add' := reFun_add
  map_smul' := reFun_real_smul

theorem reLinearMap_def (Ω 𝕜 : Type*) [RCLike 𝕜] :
    (reLinearMap Ω 𝕜 : (Ω → 𝕜) → Ω → ℝ) = reFun := by rw [reLinearMap]; rfl

@[simp, grind =] theorem reLinearMap_apply {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) :
    reLinearMap Ω 𝕜 f = reFun f := by rw [reLinearMap]; rfl

/-- Real-linear map sending `f : Ω → 𝕜` to `imFun f : Ω → ℝ`. -/
noncomputable def imLinearMap (Ω 𝕜 : Type*) [RCLike 𝕜] : (Ω → 𝕜) →ₗ[ℝ] (Ω → ℝ) where
  toFun := imFun
  map_add' := imFun_add
  map_smul' := imFun_real_smul

theorem imLinearMap_def (Ω 𝕜 : Type*) [RCLike 𝕜] :
    (imLinearMap Ω 𝕜 : (Ω → 𝕜) → Ω → ℝ) = imFun := by rw [imLinearMap]; rfl

@[simp, grind =] theorem imLinearMap_apply {Ω 𝕜 : Type*} [RCLike 𝕜] (f : Ω → 𝕜) :
    imLinearMap Ω 𝕜 f = imFun f := by rw [imLinearMap]; rfl

/-- Associated real subspace `Re(V) = {reFun f | f ∈ V}` of a `𝕜`-subspace `V` of `Ω → 𝕜`. -/
noncomputable def reSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) : Submodule ℝ (Ω → ℝ) :=
  (V.restrictScalars ℝ).map (reLinearMap Ω 𝕜)

theorem reSubspace_def {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    reSubspace V = (V.restrictScalars ℝ).map (reLinearMap Ω 𝕜) := by rw [reSubspace]

@[simp, grind =]
theorem mem_reSubspace_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)} {g : Ω → ℝ} :
    g ∈ reSubspace V ↔ ∃ f ∈ V, reFun f = g := by
  rw [reSubspace_def, Submodule.mem_map]
  simp only [Submodule.restrictScalars_mem, reLinearMap_apply]

/-- Associated real subspace `Im(V) = {imFun f | f ∈ V}` of a `𝕜`-subspace `V` of `Ω → 𝕜`. -/
noncomputable def imSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) : Submodule ℝ (Ω → ℝ) :=
  (V.restrictScalars ℝ).map (imLinearMap Ω 𝕜)

theorem imSubspace_def {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    imSubspace V = (V.restrictScalars ℝ).map (imLinearMap Ω 𝕜) := by rw [imSubspace]

@[simp, grind =]
theorem mem_imSubspace_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)} {g : Ω → ℝ} :
    g ∈ imSubspace V ↔ ∃ f ∈ V, imFun f = g := by
  rw [imSubspace_def, Submodule.mem_map]
  simp only [Submodule.restrictScalars_mem, imLinearMap_apply]

theorem reFun_mem_reSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)} {f : Ω → 𝕜}
    (hf : f ∈ V) : reFun f ∈ reSubspace V := mem_reSubspace_iff.mpr ⟨f, hf, rfl⟩

theorem imFun_mem_imSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)} {f : Ω → 𝕜}
    (hf : f ∈ V) : imFun f ∈ imSubspace V := mem_imSubspace_iff.mpr ⟨f, hf, rfl⟩

/-- For every `RCLike` scalar field `𝕜`, if `f ∈ V` then `imFun f ∈ reSubspace V`. -/
theorem imFun_mem_reSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)} {f : Ω → 𝕜}
    (hf : f ∈ V) : imFun f ∈ reSubspace V := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · rw [show imFun f = 0 by ext x; exact RCLike.im_eq_zero hI0 (f x)]
    exact (reSubspace V).zero_mem
  · exact mem_reSubspace_iff.mpr ⟨-(RCLike.I : 𝕜) • f, V.smul_mem _ hf, by ext x; simp [hI1]⟩

/-- Over `ℂ`, the real-part and imaginary-part subspaces of `V` coincide. -/
theorem reSubspace_eq_imSubspace_complex {Ω : Type*} (V : Submodule ℂ (Ω → ℂ)) :
    reSubspace V = imSubspace V := by
  ext g; simp only [mem_reSubspace_iff, mem_imSubspace_iff]
  exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨Complex.I • f, V.smul_mem _ hf, by ext x; simp [← h]⟩,
    fun ⟨f, hf, h⟩ ↦ ⟨-Complex.I • f, V.smul_mem _ hf, by ext x; simp [← h]⟩⟩

@[simp, grind =] theorem reSubspace_real_eq {Ω : Type*} (V : Submodule ℝ (Ω → ℝ)) :
    reSubspace V = V := by ext; simp

theorem reSubspace_mono {Ω 𝕜 : Type*} [RCLike 𝕜] {V₁ V₂ : Submodule 𝕜 (Ω → 𝕜)} (h : V₁ ≤ V₂) :
    reSubspace V₁ ≤ reSubspace V₂ := Submodule.map_mono h

instance instFiniteDimensionalReSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜))
    [FiniteDimensional 𝕜 V] : FiniteDimensional ℝ (reSubspace V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ 𝕜 V
  have : FiniteDimensional ℝ (V.restrictScalars ℝ) := this
  exact Module.Finite.map (V.restrictScalars ℝ) (reLinearMap Ω 𝕜)

/-- Effective real dimension `dim_ℝ Re(V)` of a `𝕜`-subspace `V` of `Ω → 𝕜`. -/
noncomputable def effDim {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) : ℕ :=
  Module.finrank ℝ (reSubspace V)

theorem effDim_def {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    effDim V = Module.finrank ℝ (reSubspace V) := by rw [effDim]

@[simp, grind =] theorem effDim_bot {Ω 𝕜 : Type*} [RCLike 𝕜] :
    effDim (⊥ : Submodule 𝕜 (Ω → 𝕜)) = 0 := by
  rw [effDim_def, show reSubspace (⊥ : Submodule 𝕜 (Ω → 𝕜)) = ⊥ by ext; simp [eq_comm], finrank_bot]

@[simp, grind =] theorem effDim_real_eq_finrank {Ω : Type*} (V : Submodule ℝ (Ω → ℝ)) :
    effDim V = Module.finrank ℝ V := by rw [effDim_def, reSubspace_real_eq]

theorem effDim_mono {Ω 𝕜 : Type*} [RCLike 𝕜] {V₁ V₂ : Submodule 𝕜 (Ω → 𝕜)}
    [FiniteDimensional 𝕜 V₂] (h : V₁ ≤ V₂) : effDim V₁ ≤ effDim V₂ :=
  Submodule.finrank_mono (reSubspace_mono h)

/-- Lower bound `dim_𝕜 V ≤ effDim V` for any finite-dimensional `𝕜`-subspace `V`. -/
theorem finrank_le_effDim {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜))
    [FiniteDimensional 𝕜 V] : Module.finrank 𝕜 V ≤ effDim V := by
  let W : Submodule 𝕜 (Ω → 𝕜) :=
    { carrier := {f : Ω → 𝕜 | reFun f ∈ reSubspace V ∧ imFun f ∈ reSubspace V}
      add_mem' := fun hf hg ↦ ⟨by simpa only [reFun_add] using (reSubspace V).add_mem hf.1 hg.1,
        by simpa only [imFun_add] using (reSubspace V).add_mem hf.2 hg.2⟩
      zero_mem' := ⟨by simpa only [reFun_zero] using (reSubspace V).zero_mem,
        by simpa only [imFun_zero] using (reSubspace V).zero_mem⟩
      smul_mem' := fun c {f} hf ↦
        ⟨by rw [show reFun (c • f) = RCLike.re c • reFun f - RCLike.im c • imFun f by
              ext x; simp [RCLike.mul_re]]
            exact (reSubspace V).sub_mem ((reSubspace V).smul_mem _ hf.1)
              ((reSubspace V).smul_mem _ hf.2),
         by rw [show imFun (c • f) = RCLike.re c • imFun f + RCLike.im c • reFun f by
              ext x; simp [RCLike.mul_im, add_comm]]
            exact (reSubspace V).add_mem ((reSubspace V).smul_mem _ hf.2)
              ((reSubspace V).smul_mem _ hf.1)⟩ }
  have hVW : V ≤ W := fun f hf ↦ ⟨reFun_mem_reSubspace hf, imFun_mem_reSubspace hf⟩
  let b := Module.finBasis ℝ (reSubspace V)
  let bK : Fin (effDim V) → Ω → 𝕜 := fun i x ↦ ((b i : Ω → ℝ) x : 𝕜)
  have hW_le : W ≤ Submodule.span 𝕜 (Set.range bK) := by
    intro f hf
    have hfeq : f = ∑ i, ((b.repr ⟨reFun f, hf.1⟩ i : 𝕜) +
        (b.repr ⟨imFun f, hf.2⟩ i : 𝕜) * RCLike.I) • bK i := by
      ext x
      have hxre : reFun f x = ∑ i, b.repr ⟨reFun f, hf.1⟩ i * (b i : Ω → ℝ) x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using
          congr_fun (congrArg Subtype.val (b.sum_repr ⟨reFun f, hf.1⟩).symm) x
      have hxim : imFun f x = ∑ i, b.repr ⟨imFun f, hf.2⟩ i * (b i : Ω → ℝ) x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using
          congr_fun (congrArg Subtype.val (b.sum_repr ⟨imFun f, hf.2⟩).symm) x
      calc
        f x = (reFun f x : 𝕜) + (imFun f x : 𝕜) * RCLike.I := (RCLike.re_add_im (f x)).symm
        _ = (∑ i, ((b.repr ⟨reFun f, hf.1⟩ i : 𝕜) +
              (b.repr ⟨imFun f, hf.2⟩ i : 𝕜) * RCLike.I) • bK i) x := by
            rw [hxre, hxim]; push_cast
            rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by simp only [bK, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfeq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range bK)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range bK)
  exact (Submodule.finrank_mono (hVW.trans hW_le)).trans
    ((finrank_range_le_card bK).trans_eq (Fintype.card_fin _))

/-- Upper bound `effDim V ≤ 2 * dim_𝕜 V` for any finite-dimensional `𝕜`-subspace `V`. -/
theorem effDim_le_two_mul_finrank {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜))
    [FiniteDimensional 𝕜 V] : effDim V ≤ 2 * Module.finrank 𝕜 V := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ 𝕜 V
  have : FiniteDimensional ℝ (V.restrictScalars ℝ) := this
  have hmap : effDim V ≤ Module.finrank ℝ (V.restrictScalars ℝ) :=
    Submodule.finrank_map_le (reLinearMap Ω 𝕜) (V.restrictScalars ℝ)
  have hmul : Module.finrank ℝ (V.restrictScalars ℝ) =
      Module.finrank ℝ 𝕜 * Module.finrank 𝕜 V := (Module.finrank_mul_finrank ℝ 𝕜 V).symm
  let g : Fin 2 → 𝕜 := ![1, RCLike.I]
  have htop : (⊤ : Submodule ℝ 𝕜) ≤ Submodule.span ℝ (Set.range g) := fun x _ ↦ by
    rw [← RCLike.re_add_im x]
    refine Submodule.add_mem _ ?_ ?_
    · have h0 : (1 : 𝕜) ∈ Submodule.span ℝ (Set.range g) := Submodule.subset_span ⟨0, rfl⟩
      simpa [RCLike.real_smul_eq_coe_mul] using Submodule.smul_mem _ (RCLike.re x) h0
    · have h1 : (RCLike.I : 𝕜) ∈ Submodule.span ℝ (Set.range g) := Submodule.subset_span ⟨1, rfl⟩
      simpa [RCLike.real_smul_eq_coe_mul] using Submodule.smul_mem _ (RCLike.im x) h1
  have hle2 : Module.finrank ℝ 𝕜 ≤ 2 :=
    (finrank_top ℝ 𝕜).symm.trans_le <|
      (Submodule.finrank_mono htop).trans ((finrank_range_le_card g).trans_eq (Fintype.card_fin 2))
  exact (hmap.trans_eq hmul).trans (Nat.mul_le_mul_right _ hle2)

/-- Adjoining a real-valued function `g` (`∀ x, im (g x) = 0`) increases `effDim` by at most `1`. -/
theorem effDim_sup_span_singleton_le_of_im_eq_zero {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] {g : Ω → 𝕜}
    (hg : ∀ x, RCLike.im (g x) = 0) :
    effDim (V ⊔ Submodule.span 𝕜 {g}) ≤ effDim V + 1 := by
  have hsub : reSubspace (V ⊔ Submodule.span 𝕜 {g}) ≤
      reSubspace V ⊔ Submodule.span ℝ {reFun g} := by
    rintro h
    rw [mem_reSubspace_iff]
    rintro ⟨f, hf, rfl⟩
    rcases Submodule.mem_sup.mp hf with ⟨v, hv, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [show reFun (v + c • g) = reFun v + RCLike.re c • reFun g by
      ext x; simp [RCLike.mul_re, hg x]]
    exact Submodule.add_mem_sup (reFun_mem_reSubspace hv)
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hspan_le : Module.finrank ℝ (Submodule.span ℝ ({reFun g} : Set (Ω → ℝ))) ≤ 1 := by
    simpa using finrank_span_le_card ({reFun g} : Set (Ω → ℝ))
  rw [effDim_def, effDim_def]
  exact (Submodule.finrank_mono hsub).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hspan_le _))

end LinearHullAndEffDim

/-! ### 2. Column Rank, Integral Linear Hull, and Dimension-Based Subsampling -/

section LinearSubsampling

/-- Equality of row rank (`dim_𝕜 span {g i | i}`) and column rank (`dim_𝕜 span {x ↦ g j x | x ∈ Ω}`)
for any finite family `g : Fin m → Ω → 𝕜`. -/
theorem column_rank {Ω 𝕜 : Type*} [Field 𝕜] {m : ℕ} (g : Fin m → Ω → 𝕜) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g)) =
      Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun x : Ω ↦ fun j : Fin m ↦ g j x)) := by
  let T : (Fin m → 𝕜) →ₗ[𝕜] (Ω → 𝕜) :=
    { toFun := fun c x ↦ ∑ j, c j * g j x
      map_add' := fun c d ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by ext x; simp [mul_assoc, Finset.mul_sum] }
  have hrange : LinearMap.range T = Submodule.span 𝕜 (Set.range g) := by
    ext f; simp only [LinearMap.mem_range]
    refine ⟨?_, fun hf ↦ Submodule.span_induction ?_ ⟨0, by ext x; simp [T]⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩)
      (fun a _ _ ⟨c₁, h₁⟩ ↦ ⟨a • c₁, by rw [map_smul, h₁]⟩) hf⟩
    · rintro ⟨c, rfl⟩
      rw [show T c = ∑ j, c j • g j by ext x; simp [T, Finset.sum_apply]]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩; classical
      exact ⟨Pi.single j 1, by ext x; simp [T, Pi.single_apply]⟩
  let W := Submodule.span 𝕜 (Set.range fun x : Ω ↦ fun j : Fin m ↦ g j x)
  let dotEquiv : (Fin m → 𝕜) ≃ₗ[𝕜] Module.Dual 𝕜 (Fin m → 𝕜) :=
    { toFun := fun c ↦
        { toFun := fun u ↦ ∑ j, c j * u j
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a u ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring }
      map_add' := fun c d ↦ by ext u; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext u; simp [mul_assoc, Finset.mul_sum]
      invFun := fun φ j ↦ by classical exact φ (Pi.single j 1)
      left_inv := fun c ↦ by classical ext j; simp [Pi.single_apply]
      right_inv := fun φ ↦ by
        classical
        apply LinearMap.ext; intro u
        have hu : u = ∑ j, u j • Pi.single j 1 := by ext k; simp [Pi.single_apply]
        conv_rhs => rw [hu, map_sum]
        simp [mul_comm] }
  have hker_ortho : ∀ c : Fin m → 𝕜, c ∈ LinearMap.ker T ↔ ∀ w ∈ W, ∑ j, c j * w j = 0 := fun c ↦ by
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, T, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun hc w hw ↦ Submodule.span_induction (fun _ ⟨x, hx⟩ ↦ hx ▸ hc x) (by simp)
      (fun u v _ _ hu hv ↦ by simp [mul_add, Finset.sum_add_distrib, hu, hv])
      (fun a u _ hu ↦ by
        calc
          ∑ j, c j * (a * u j) = a * ∑ j, c j * u j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [hu, mul_zero]) hw,
      fun hc x ↦ hc (fun j ↦ g j x) (Submodule.subset_span ⟨x, rfl⟩)⟩
  have hmap_ker : (LinearMap.ker T).map dotEquiv.toLinearMap = W.dualAnnihilator := by
    ext φ; simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator]
    exact ⟨fun ⟨c, hc, hφ⟩ w hw ↦ hφ ▸ (hker_ortho c).mp hc w hw,
      fun hφ ↦ ⟨dotEquiv.symm φ, (hker_ortho _).mpr fun w hw ↦ by
        change dotEquiv (dotEquiv.symm φ) w = 0
        rw [dotEquiv.apply_symm_apply]; exact hφ w hw, dotEquiv.apply_symm_apply φ⟩⟩
  have hsum1 := LinearMap.finrank_range_add_finrank_ker T
  have hsum2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hrange, ← dotEquiv.finrank_map_eq (LinearMap.ker T), hmap_ker] at hsum1
  exact add_right_cancel (hsum1.trans hsum2.symm)

/-- Existence of `N = dim_𝕜 span {g_j}` nodes `x_1, …, x_N ∈ Ω` whose column vectors
`j ↦ g j (x_k)` are linearly independent and span the entire column space. -/
theorem exists_nodes_column_basis {Ω 𝕜 : Type*} [Field 𝕜] {m : ℕ} (g : Fin m → Ω → 𝕜) :
    let N := Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g))
    ∃ x : Fin N → Ω,
      LinearIndependent 𝕜 (fun k : Fin N ↦ fun j : Fin m ↦ g j (x k)) ∧
        linHull 𝕜 (Set.range fun ω : Ω ↦ fun j : Fin m ↦ g j ω) =
          linHull 𝕜 (Set.range fun k : Fin N ↦ fun j : Fin m ↦ g j (x k)) := by
  classical
  let N := Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g))
  let col : Ω → Fin m → 𝕜 := fun ω j ↦ g j ω
  have hdimW : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range col)) = N := (column_rank g).symm
  obtain ⟨κ, a, _, hspan_a, hli_a⟩ := exists_linearIndependent' 𝕜 col
  have : Finite κ := hli_a.finite
  cases nonempty_fintype κ
  have hcard : Fintype.card κ = N := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.span hli_a)
    rw [hspan_a, hdimW] at h1; exact h1.symm
  let e : Fin N ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let x : Fin N → Ω := a ∘ e
  have hrange_x : Set.range (col ∘ x) = Set.range (col ∘ a) := by
    ext v; simp only [Set.mem_range, Function.comp_apply, x]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  refine ⟨x, hli_a.comp e e.injective, ?_⟩
  rw [linHull_def, linHull_def]
  change (Submodule.span 𝕜 (Set.range col) : Set (Fin m → 𝕜)) =
    Submodule.span 𝕜 (Set.range (col ∘ x))
  rw [hrange_x, hspan_a]

/-- Corollary of `column_rank`: whenever nodes `x : Fin N → Ω` give linearly independent columns
of count `N = dim_𝕜 span {g_j}`, their column span equals the full column span over `Ω`. -/
theorem linHull_range_eq_of_linearIndependent {Ω 𝕜 : Type*} [Field 𝕜] {m N : ℕ}
    (g : Fin m → Ω → 𝕜) (x : Fin N → Ω)
    (hN : N = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g)))
    (hli : LinearIndependent 𝕜 (fun k : Fin N ↦ fun j : Fin m ↦ g j (x k))) :
    linHull 𝕜 (Set.range fun ω : Ω ↦ fun j : Fin m ↦ g j ω) =
      linHull 𝕜 (Set.range fun k : Fin N ↦ fun j : Fin m ↦ g j (x k)) := by
  let col : Ω → Fin m → 𝕜 := fun ω j ↦ g j ω
  let W := Submodule.span 𝕜 (Set.range col)
  let WX := Submodule.span 𝕜 (Set.range (col ∘ x))
  have hle : WX ≤ W := Submodule.span_mono (Set.range_comp_subset_range x col)
  have hdimWX : Module.finrank 𝕜 WX = N :=
    (finrank_span_eq_card (R := 𝕜) (b := col ∘ x) hli).trans (Fintype.card_fin N)
  have hdimW : Module.finrank 𝕜 W = N := (column_rank g).symm.trans hN.symm
  rw [linHull_def, linHull_def]
  exact congrArg SetLike.coe (Submodule.eq_of_le_of_finrank_eq hle (hdimWX.trans hdimW.symm)).symm

/-- Integral `𝕜`-linear hull `intlin_𝕜 M` of a subset `M ⊆ E` of a normed `𝕜`-space `E`:
the set of Bochner integrals `μ.integral v` over measurable spaces `(Ω, Σ)` in `Type u`, extended
`𝕜`-measures `μ : KMeasure Ω 𝕜`, and `|μ|`-integrable functions `v : Ω → E` valued in `M`. -/
def intLinHull.{u} (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (M : Set E) : Set E :=
  {y : E | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @KMeasure Ω mΩ 𝕜 _) (v : Ω → E),
    (∀ x, v x ∈ M) ∧ Integrable v μ.totalVariation ∧ μ.integral v = y}

theorem intLinHull_def.{u} (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] (M : Set E) :
    intLinHull.{u} 𝕜 M =
      {y : E | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @KMeasure Ω mΩ 𝕜 _) (v : Ω → E),
        (∀ x, v x ∈ M) ∧ Integrable v μ.totalVariation ∧ μ.integral v = y} := by
  rw [intLinHull]

/-- Inclusion `linHull 𝕜 M ⊆ intLinHull 𝕜 M` for any subset `M` of a Banach `𝕜`-space `E`. -/
theorem linHull_subset_intLinHull.{u} (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] (M : Set E) :
    linHull 𝕜 M ⊆ intLinHull.{u} 𝕜 M := by
  by_cases hM : M.Nonempty
  · intro y hy
    obtain ⟨N, _, c, v, hv, rfl⟩ := (mem_linHull_iff_exists_sum_fin hM).mp hy
    let Ω : Type u := ULift.{u} (Fin N)
    let mΩ : MeasurableSpace Ω := ⊤
    have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
    let dMeas (w : Fin N → ℝ) : Measure Ω :=
      ∑ j : Fin N, ENNReal.ofReal (max (w j) 0) • Measure.dirac (ULift.up j)
    have hfin_smul : ∀ (r : ℝ) (j : Fin N),
        IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac (ULift.up j : Ω)) :=
      fun _ _ ↦ ⟨by simp⟩
    have hfin_d : ∀ w, IsFiniteMeasure (dMeas w) := fun _ ↦ ⟨by simp [dMeas, ENNReal.sum_lt_top]⟩
    have : IsFiniteMeasure (dMeas fun j ↦ RCLike.re (c j)) := hfin_d _
    have : IsFiniteMeasure (dMeas fun j ↦ -RCLike.re (c j)) := hfin_d _
    have : IsFiniteMeasure (dMeas fun j ↦ RCLike.im (c j)) := hfin_d _
    have : IsFiniteMeasure (dMeas fun j ↦ -RCLike.im (c j)) := hfin_d _
    let σ_re := (dMeas fun j ↦ RCLike.re (c j)).toSignedMeasure -
      (dMeas fun j ↦ -RCLike.re (c j)).toSignedMeasure
    let σ_im := (dMeas fun j ↦ RCLike.im (c j)).toSignedMeasure -
      (dMeas fun j ↦ -RCLike.im (c j)).toSignedMeasure
    let μ : KMeasure Ω 𝕜 :=
      { re := KMeasure.signedMeasureToExtended σ_re
        im := KMeasure.signedMeasureToExtended σ_im
        im_eq_zero := fun hI ↦ by
          have him0 : ∀ j, RCLike.im (c j) = 0 := fun j ↦ RCLike.im_eq_zero hI (c j)
          ext s; simp [σ_im, dMeas, him0] }
    let vΩ : Ω → E := fun ω ↦ v ω.down
    obtain ⟨hfin_re, hint_re⟩ := KMeasure.signedMeasureToExtended_sub_finite_integral
      (dMeas fun j ↦ RCLike.re (c j)) (dMeas fun j ↦ -RCLike.re (c j)) vΩ
    obtain ⟨hfin_im, hint_im⟩ := KMeasure.signedMeasureToExtended_sub_finite_integral
      (dMeas fun j ↦ RCLike.im (c j)) (dMeas fun j ↦ -RCLike.im (c j)) vΩ
    have : IsFiniteMeasure μ.re.posPart := hfin_re
    have : IsFiniteMeasure μ.im.posPart := hfin_im
    have hint_tv : Integrable vΩ μ.totalVariation :=
      (KMeasure.integrable_totalVariation_iff μ vΩ).mpr
        ⟨Integrable.of_finite, Integrable.of_finite, Integrable.of_finite, Integrable.of_finite⟩
    have hsum_meas : ∀ w : Fin N → ℝ, ∫ x, vΩ x ∂dMeas w = ∑ j : Fin N, max (w j) 0 • v j :=
      fun w ↦ by
        rw [integral_finsetSum_measure (fun j _ ↦ by
          have := hfin_smul (max (w j) 0) j; exact Integrable.of_finite)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_smul_measure, integral_dirac vΩ (ULift.up j),
          ENNReal.toReal_ofReal (le_max_right _ _)]
    refine ⟨Ω, mΩ, μ, vΩ, fun ω ↦ hv ω.down, hint_tv, ?_⟩
    rw [KMeasure.integral_def]
    change (∫ x, vΩ x ∂(KMeasure.signedMeasureToExtended σ_re).posPart -
        ∫ x, vΩ x ∂(KMeasure.signedMeasureToExtended σ_re).negPart) +
      (RCLike.I : 𝕜) • (∫ x, vΩ x ∂(KMeasure.signedMeasureToExtended σ_im).posPart -
        ∫ x, vΩ x ∂(KMeasure.signedMeasureToExtended σ_im).negPart) = _
    rw [hint_re, hint_im, hsum_meas, hsum_meas, hsum_meas, hsum_meas]
    have hsub_sum : ∀ a : Fin N → ℝ,
        (∑ j : Fin N, max (a j) 0 • v j) - (∑ j : Fin N, max (-a j) 0 • v j) =
          ∑ j : Fin N, a j • v j := fun a ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul]; congr 1
      rcases le_total 0 (a j) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
    rw [hsub_sum, hsub_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      ← mul_smul, ← add_smul, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  · rw [Set.not_nonempty_iff_eq_empty.mp hM]
    intro y hy
    rw [mem_linHull_iff, Submodule.span_empty, Submodule.mem_bot] at hy; subst hy
    let m0 : MeasurableSpace PEmpty.{u + 1} := ⊤
    exact ⟨PEmpty.{u + 1}, m0, 0, 0, fun x ↦ x.elim, integrable_zero _ _ _,
      KMeasure.integral_zero 0⟩

/-- **Equality of integral linear hull and classical linear hull** in `𝕜^n`:
`intLinHull 𝕜 M = linHull 𝕜 M` for every `M ⊆ Fin n → 𝕜`. -/
theorem intLinHull_eq_linHull.{u} (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (M : Set (Fin n → 𝕜)) :
    intLinHull.{u} 𝕜 M = linHull 𝕜 M := by
  apply Set.Subset.antisymm _ (linHull_subset_intLinHull.{u} 𝕜 M)
  rintro y ⟨Ω, mΩ, μ, v, hvM, hvi, rfl⟩
  let S := Submodule.span 𝕜 M
  rw [mem_linHull_iff, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S]
  intro φ hφ
  let φc : (Fin n → 𝕜) →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap φ
  have hcomm : φ (μ.integral v) = μ.integral (φc ∘ v) := μ.integral_comp_comm φc hvi
  have hzero : φc ∘ v = 0 := by
    ext x
    exact (Submodule.mem_dualAnnihilator φ).mp hφ (v x) (Submodule.subset_span (hvM x))
  rw [hcomm, hzero, KMeasure.integral_zero]

/-- **Dimension-based subsampling**: for any `g : Fin m → Ω → 𝕜`, there exist
`N = dim_𝕜 span {g_j}` nodes `x : Fin N → Ω` such that
`intLinHull 𝕜 {g(ω) | ω ∈ Ω} = linHull 𝕜 {g(x_k) | k}`. -/
theorem dimension_subsampling.{u} {Ω 𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (g : Fin m → Ω → 𝕜) :
    let N := Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range g))
    ∃ x : Fin N → Ω,
      intLinHull.{u} 𝕜 (Set.range fun ω : Ω ↦ fun j : Fin m ↦ g j ω) =
        linHull 𝕜 (Set.range fun k : Fin N ↦ fun j : Fin m ↦ g j (x k)) := by
  obtain ⟨x, _, heq⟩ := exists_nodes_column_basis g
  exact ⟨x, (intLinHull_eq_linHull.{u} 𝕜 _).trans heq⟩

end LinearSubsampling

/-! ### 3. Conic Hull, Integral Convex/Conic Hulls, and Supporting Hyperplanes -/

section ConvexAndConicHulls

/-- Conic hull `cone M` of a subset `M` of a real module `E`, defined via `PointedCone.hull ℝ M`. -/
def coneHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : Set E) : Set E :=
  (PointedCone.hull ℝ M : Set E)

theorem coneHull_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : Set E) :
    coneHull M = (PointedCone.hull ℝ M : Set E) := by rw [coneHull]

@[simp, grind =]
theorem mem_coneHull_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {M : Set E} {x : E} :
    x ∈ coneHull M ↔ x ∈ PointedCone.hull ℝ M := by rw [coneHull]; rfl

theorem subset_coneHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : Set E) :
    M ⊆ coneHull M := PointedCone.subset_hull

theorem zero_mem_coneHull {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : Set E) :
    (0 : E) ∈ coneHull M := (PointedCone.hull ℝ M).zero_mem

theorem coneHull_mono {E : Type*} [AddCommMonoid E] [Module ℝ E] {M₁ M₂ : Set E} (h : M₁ ⊆ M₂) :
    coneHull M₁ ⊆ coneHull M₂ := Submodule.span_mono h

/-- Finite nonnegative-sum characterization of `coneHull M` (`N ≥ 1` when `M.Nonempty`). -/
theorem mem_coneHull_iff_exists_sum_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} (hM : M.Nonempty) {x : E} :
    x ∈ coneHull M ↔
      ∃ (N : ℕ) (_ : 0 < N) (w : Fin N → ℝ) (v : Fin N → E),
        (∀ j, 0 ≤ w j) ∧ (∀ j, v j ∈ M) ∧ ∑ j, w j • v j = x := by
  classical
  constructor
  · intro hx
    rw [mem_coneHull_iff, PointedCone.mem_hull_set] at hx
    rcases hx with ⟨c, hc_supp, hc_nonneg, rfl⟩
    by_cases h0 : c.support.card = 0
    · obtain ⟨m₀, hm₀⟩ := hM
      refine ⟨1, Nat.zero_lt_one, 0, fun _ ↦ m₀, fun _ ↦ le_rfl, fun _ ↦ hm₀, ?_⟩
      simp [Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)]
    · let e : Fin c.support.card ≃ c.support := c.support.equivFin.symm
      refine ⟨c.support.card, Nat.pos_of_ne_zero h0, fun j ↦ c (e j), fun j ↦ (e j : E),
        fun j ↦ hc_nonneg _, fun j ↦ hc_supp (e j).2, ?_⟩
      rw [Finsupp.sum, ← Finset.sum_attach (s := c.support)]
      exact Equiv.sum_comp e fun y : c.support ↦ c y • (y : E)
  · rintro ⟨N, -, w, v, hw, hv, rfl⟩
    change ∑ j, (⟨w j, hw j⟩ : ℝ≥0) • v j ∈ PointedCone.hull ℝ M
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hv j))

/-- Finite convex-sum characterization of `convexHull ℝ M` over `Fin N` (`N ≥ 1`). -/
theorem mem_convexHull_iff_exists_sum_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} {x : E} :
    x ∈ convexHull ℝ M ↔
      ∃ (N : ℕ) (_ : 0 < N) (w : Fin N → ℝ) (v : Fin N → E),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, v j ∈ M) ∧ ∑ j, w j • v j = x := by
  constructor
  · intro hx
    obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hpos : 0 < Fintype.card ι := by
      by_contra h
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
      simp at hw1
    exact ⟨Fintype.card ι, hpos, w ∘ e, z ∘ e, fun j ↦ hw0 (e j),
      Equiv.sum_comp e w |>.trans hw1, fun j ↦ hz (e j), Equiv.sum_comp e fun i ↦ w i • z i⟩
  · rintro ⟨N, _, w, v, hw0, hw1, hv, rfl⟩
    exact mem_convexHull_of_exists_fintype w v hw0 hw1 hv rfl

/-- Integral convex hull `intconv M` of a subset `M ⊆ E` of a real normed space `E`:
integrals `∫ v dμ` over probability spaces `(Ω, Σ, μ)` in `Type u` with `v : Ω → E` integrable
and `∀ x, v x ∈ M`. -/
def intConvHull.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E) : Set E :=
  {y : E | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (v : Ω → E),
    @IsProbabilityMeasure Ω mΩ μ ∧ (∀ x, v x ∈ M) ∧ Integrable v μ ∧ ∫ x, v x ∂μ = y}

theorem intConvHull_def.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E) :
    intConvHull.{u} M =
      {y : E | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (v : Ω → E),
        @IsProbabilityMeasure Ω mΩ μ ∧ (∀ x, v x ∈ M) ∧ Integrable v μ ∧ ∫ x, v x ∂μ = y} := by
  rw [intConvHull]

/-- Integral conic hull `intcone M` of a subset `M ⊆ E` of a real normed space `E`:
integrals `∫ v dμ` over positive measure spaces `(Ω, Σ, μ)` in `Type u` with `v : Ω → E`
integrable and `∀ x, v x ∈ M`. -/
def intConeHull.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E) : Set E :=
  {y : E | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (v : Ω → E),
    (∀ x, v x ∈ M) ∧ Integrable v μ ∧ ∫ x, v x ∂μ = y}

theorem intConeHull_def.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E) :
    intConeHull.{u} M =
      {y : E | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (v : Ω → E),
        (∀ x, v x ∈ M) ∧ Integrable v μ ∧ ∫ x, v x ∂μ = y} := by
  rw [intConeHull]

/-- Inclusion `convexHull ℝ M ⊆ intConvHull M`. -/
theorem convexHull_subset_intConvHull.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (M : Set E) :
    convexHull ℝ M ⊆ intConvHull.{u} M := by
  intro y hy
  obtain ⟨N, _, w, v, hw0, hw1, hv, rfl⟩ := mem_convexHull_iff_exists_sum_fin.mp hy
  let Ω : Type u := ULift.{u} (Fin N)
  let mΩ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let μ : Measure Ω := ∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (ULift.up j)
  have hfin_smul : ∀ j : Fin N,
      IsFiniteMeasure (ENNReal.ofReal (w j) • Measure.dirac (ULift.up j : Ω)) :=
    fun _ ↦ ⟨by simp⟩
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : μ Set.univ = ∑ j : Fin N, ENNReal.ofReal (w j) := by
      simp [μ]
    rw [huniv, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw0 j), hw1, ENNReal.ofReal_one]
  let vΩ : Ω → E := fun ω ↦ v ω.down
  have hint : Integrable vΩ μ := Integrable.of_finite
  refine ⟨Ω, mΩ, μ, vΩ, hprob, fun ω ↦ hv ω.down, hint, ?_⟩
  rw [integral_finsetSum_measure (fun j _ ↦ by have := hfin_smul j; exact Integrable.of_finite)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac vΩ (ULift.up j), ENNReal.toReal_ofReal (hw0 j)]

/-- Inclusion `coneHull M ⊆ intConeHull M`. -/
theorem coneHull_subset_intConeHull.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (M : Set E) :
    coneHull M ⊆ intConeHull.{u} M := by
  by_cases hM : M.Nonempty
  · intro y hy
    obtain ⟨N, _, w, v, hw0, hv, rfl⟩ := (mem_coneHull_iff_exists_sum_fin hM).mp hy
    let Ω : Type u := ULift.{u} (Fin N)
    let mΩ : MeasurableSpace Ω := ⊤
    have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
    let μ : Measure Ω := ∑ j : Fin N, ENNReal.ofReal (w j) • Measure.dirac (ULift.up j)
    have hfin_smul : ∀ j : Fin N,
        IsFiniteMeasure (ENNReal.ofReal (w j) • Measure.dirac (ULift.up j : Ω)) :=
      fun _ ↦ ⟨by simp⟩
    have : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.sum_lt_top]⟩
    let vΩ : Ω → E := fun ω ↦ v ω.down
    refine ⟨Ω, mΩ, μ, vΩ, fun ω ↦ hv ω.down, Integrable.of_finite, ?_⟩
    rw [integral_finsetSum_measure (fun j _ ↦ by have := hfin_smul j; exact Integrable.of_finite)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, integral_dirac vΩ (ULift.up j), ENNReal.toReal_ofReal (hw0 j)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hM]
    intro y hy
    have hy0 : y = 0 := by
      have hsub : coneHull (∅ : Set E) ⊆ (Submodule.span ℝ (∅ : Set E) : Set E) :=
        PointedCone.hull_le_span ℝ ∅
      simpa using hsub hy
    subst hy0
    let m0 : MeasurableSpace PEmpty.{u + 1} := ⊤
    exact ⟨PEmpty.{u + 1}, m0, 0, 0, fun x ↦ x.elim, integrable_zero _ _ _, integral_zero _ _⟩

/-- A supporting hyperplane `H = {x | φ x = c}` (with `φ : StrongDual ℝ E`, `φ ≠ 0`) of `M ⊆ E`:
`M` is contained in the closed half-space `{x | φ x ≤ c}` and `(frontier M ∩ H).Nonempty`. -/
def IsSupportingHyperplane {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (M : Set E) (φ : StrongDual ℝ E) (c : ℝ) : Prop :=
  φ ≠ 0 ∧ (∀ x ∈ M, φ x ≤ c) ∧ (frontier M ∩ {x : E | φ x = c}).Nonempty

theorem isSupportingHyperplane_def {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (M : Set E) (φ : StrongDual ℝ E) (c : ℝ) :
    IsSupportingHyperplane M φ c ↔
      φ ≠ 0 ∧ (∀ x ∈ M, φ x ≤ c) ∧ (frontier M ∩ {x : E | φ x = c}).Nonempty := by
  rw [IsSupportingHyperplane]

/-- **Supporting hyperplane theorem**: for any convex set `M` in a finite-dimensional real
normed space `E` and any boundary point `m₀ ∈ frontier M`, there exists a supporting hyperplane
`{x | φ x = c}` of `M` passing through `m₀` (`φ m₀ = c`). -/
theorem exists_isSupportingHyperplane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} (hM : Convex ℝ M)
    {m₀ : E} (hm₀ : m₀ ∈ frontier M) :
    ∃ (φ : StrongDual ℝ E) (c : ℝ), IsSupportingHyperplane M φ c ∧ φ m₀ = c := by
  by_cases hint : (interior M).Nonempty
  · obtain ⟨φ, hφ_ne, hφ_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hM hm₀.2 hint
    exact ⟨φ, φ m₀, ⟨hφ_ne, hφ_le, ⟨m₀, hm₀, rfl⟩⟩, rfl⟩
  · have hspan_ne_top : affineSpan ℝ M ≠ ⊤ :=
      fun htop ↦ hint (hM.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
    have hm₀_aff : m₀ ∈ affineSpan ℝ M := by
      have hcl : closure M ⊆ affineSpan ℝ M :=
        closure_minimal (subset_affineSpan ℝ M) (affineSpan ℝ M).isClosed_of_finiteDimensional
      exact hcl hm₀.1
    have hdir_ne_top : (affineSpan ℝ M).direction ≠ ⊤ :=
      mt (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨m₀, hm₀_aff⟩).mp hspan_ne_top
    have hann_ne_bot : (affineSpan ℝ M).direction.dualAnnihilator ≠ ⊥ := by
      rwa [ne_eq, Submodule.dualAnnihilator_eq_bot_iff]
    obtain ⟨ψ, hψ_mem, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne_bot
    let φ : StrongDual ℝ E := LinearMap.toContinuousLinearMap ψ
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hψ_ne (LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x)
    refine ⟨φ, φ m₀, ⟨hφ_ne, fun x hx ↦ ?_, ⟨m₀, hm₀, rfl⟩⟩, rfl⟩
    have hvsub : x -ᵥ m₀ ∈ (affineSpan ℝ M).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ M hx) hm₀_aff
    have hzero : ψ (x - m₀) = 0 := (Submodule.mem_dualAnnihilator ψ).mp hψ_mem _ hvsub
    change ψ x ≤ ψ m₀
    linarith [show ψ x - ψ m₀ = 0 by rw [← map_sub, hzero]]

private lemma intConvHull_subset_convexHull_fin.{u} :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d → ∀ (M : Set E), intConvHull.{u} M ⊆ convexHull ℝ M
  | 0, E, _, _, _, hd, M => by
    have : Subsingleton E := Module.finrank_zero_iff.mp hd
    rintro y ⟨Ω, mΩ, μ, v, hprob, hvM, _, rfl⟩
    obtain ⟨x₀⟩ : Nonempty Ω := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h1 := hprob.measure_univ
      rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty] at h1
      exact zero_ne_one h1
    rw [Subsingleton.elim (∫ x, v x ∂μ) (v x₀)]
    exact subset_convexHull ℝ M (hvM x₀)
  | d + 1, E, _, _, _, hd, M => by
    rintro y ⟨Ω, mΩ, μ, v, hprob, hvM, hvi, rfl⟩
    set C := convexHull ℝ M
    have hC_conv : Convex ℝ C := convex_convexHull ℝ M
    have hv_cl : ∀ᵐ x ∂μ, v x ∈ closure C :=
      Eventually.of_forall fun x ↦ subset_closure (subset_convexHull ℝ M (hvM x))
    have hy_cl : (∫ x, v x ∂μ) ∈ closure C :=
      hC_conv.closure.integral_mem isClosed_closure hv_cl hvi
    by_cases hy_int : (∫ x, v x ∂μ) ∈ interior C
    · exact interior_subset hy_int
    · have hy_front : (∫ x, v x ∂μ) ∈ frontier C := ⟨hy_cl, hy_int⟩
      obtain ⟨φ, c, ⟨hφ_ne, hφ_le, -⟩, hφ_y⟩ := exists_isSupportingHyperplane hC_conv hy_front
      have hnonneg : ∀ x, 0 ≤ c - φ (v x) := fun x ↦
        sub_nonneg.mpr (hφ_le (v x) (subset_convexHull ℝ M (hvM x)))
      have hint_φ : Integrable (fun x ↦ c - φ (v x)) μ :=
        (integrable_const c).sub (φ.integrable_comp hvi)
      have hint_zero : ∫ x, (c - φ (v x)) ∂μ = 0 := by
        rw [integral_sub (integrable_const c) (φ.integrable_comp hvi),
          integral_const, probReal_univ, one_smul]
        have hc_comm : ∫ x, φ (v x) ∂μ = φ (∫ x, v x ∂μ) := φ.integral_comp_comm hvi
        rw [hc_comm, hφ_y, sub_self]
      have hae_zero : (fun x ↦ c - φ (v x)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg hnonneg hint_φ).mp hint_zero
      obtain ⟨S, hS_sub, hS_meas, hS_null⟩ :=
        exists_measurable_superset_of_null (mem_ae_iff.mp hae_zero)
      have hv_on_Sc : ∀ x ∈ Sᶜ, φ (v x) = c := fun x hx ↦ by
        by_contra hne
        have hmem : x ∈ {z | (fun z ↦ c - φ (v z)) z ≠ (0 : Ω → ℝ) z} :=
          sub_ne_zero.mpr (Ne.symm hne)
        exact hx (hS_sub hmem)
      have hSc_univ : μ Sᶜ = 1 := by
        have hu := measure_add_measure_compl hS_meas (μ := μ)
        rwa [hS_null, zero_add, hprob.measure_univ] at hu
      obtain ⟨x₀, hx₀⟩ : Sᶜ.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, measure_empty] at hSc_univ
        exact zero_ne_one hSc_univ
      have hvx₀_M : v x₀ ∈ M := hvM x₀
      have hvx₀_φ : φ (v x₀) = c := hv_on_Sc x₀ hx₀
      let K : Submodule ℝ E := LinearMap.ker φ.toLinearMap
      have hfin_K : Module.finrank ℝ K = d := by
        have hsurj : Function.Surjective φ.toLinearMap := by
          obtain ⟨z, hz⟩ : ∃ z, φ z ≠ 0 := by
            by_contra hall; push Not at hall
            exact hφ_ne (ContinuousLinearMap.ext hall)
          exact fun r ↦ ⟨(r / φ z) • z, by simp [smul_eq_mul, div_mul_cancel₀ _ hz]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hd] at hrk
        change 1 + Module.finrank ℝ K = d + 1 at hrk
        omega
      classical
      let wE : Ω → E := Sᶜ.indicator fun x ↦ v x - v x₀
      have hwE_mem_K : ∀ x, wE x ∈ K := fun x ↦ by
        by_cases hx : x ∈ Sᶜ
        · simp only [wE, Set.indicator_of_mem hx, K, LinearMap.mem_ker, map_sub,
            ContinuousLinearMap.coe_coe, hv_on_Sc x hx, hvx₀_φ, sub_self]
        · simp [wE, hx]
      let wK : Ω → K := fun x ↦ ⟨wE x, hwE_mem_K x⟩
      have hwE_ae : wE =ᵐ[μ] fun x ↦ v x - v x₀ := by
        filter_upwards [compl_mem_ae_iff.mpr hS_null] with x hx
        simp [wE, hx]
      have hwE_int : Integrable wE μ := (hvi.sub (integrable_const (v x₀))).congr hwE_ae.symm
      have hwK_int : Integrable wK μ := by
        have hcomp : K.subtypeL ∘ wK = wE := rfl
        have hanti : AntilipschitzWith 1 K.subtypeL :=
          Isometry.antilipschitzWith fun _ _ ↦ rfl
        exact (LipschitzWith.integrable_comp_iff_of_antilipschitz
          K.subtypeL.lipschitzWith hanti (map_zero K.subtypeL)).mp (hcomp ▸ hwE_int)
      let MK : Set K := {u : K | (u : E) + v x₀ ∈ M}
      have hwK_mem : ∀ x, wK x ∈ MK := fun x ↦ by
        by_cases hx : x ∈ Sᶜ
        · change Sᶜ.indicator (fun z ↦ v z - v x₀) x + v x₀ ∈ M
          rw [Set.indicator_of_mem hx, sub_add_cancel]; exact hvM x
        · change Sᶜ.indicator (fun z ↦ v z - v x₀) x + v x₀ ∈ M
          rw [Set.indicator_of_notMem hx, zero_add]; exact hvx₀_M
      have hconv_K : ∫ x, wK x ∂μ ∈ convexHull ℝ MK :=
        intConvHull_subset_convexHull_fin d hfin_K MK ⟨Ω, mΩ, μ, wK, hprob, hwK_mem, hwK_int, rfl⟩
      obtain ⟨m, _, lam, u, hlam0, hlam1, hu_MK, hu_sum⟩ :=
        mem_convexHull_iff_exists_sum_fin.mp hconv_K
      have hint_sub : (K.subtypeL (∫ x, wK x ∂μ) : E) = (∫ x, v x ∂μ) - v x₀ := by
        have hc_sub : K.subtypeL (∫ x, wK x ∂μ) = ∫ x, K.subtypeL (wK x) ∂μ :=
          (K.subtypeL.integral_comp_comm hwK_int).symm
        rw [hc_sub]
        change ∫ x, wE x ∂μ = (∫ x, v x ∂μ) - v x₀
        rw [integral_congr_ae hwE_ae, integral_sub hvi (integrable_const (v x₀)),
          integral_const, probReal_univ, one_smul]
      have hy_sum : ∫ x, v x ∂μ = ∑ j : Fin m, lam j • ((u j : E) + v x₀) := by
        have h1 : (K.subtypeL (∫ x, wK x ∂μ) : E) = ∑ j : Fin m, lam j • (u j : E) := by
          rw [← hu_sum, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ K.subtypeL.map_smul (lam j) (u j)
        rw [hint_sub] at h1
        calc
          ∫ x, v x ∂μ = ((∫ x, v x ∂μ) - v x₀) + v x₀ := (sub_add_cancel _ _).symm
          _ = (∑ j : Fin m, lam j • (u j : E)) + (∑ j : Fin m, lam j) • v x₀ := by
              rw [h1, hlam1, one_smul]
          _ = ∑ j : Fin m, lam j • ((u j : E) + v x₀) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ (smul_add (lam j) (u j : E) (v x₀)).symm
      exact mem_convexHull_of_exists_fintype lam (fun j ↦ (u j : E) + v x₀)
        hlam0 hlam1 (fun j ↦ hu_MK j) hy_sum.symm

/-- **Equality of integral convex hull and classical convex hull** in any finite-dimensional
real normed space `E` (in particular `𝕜^n` for `𝕜 ∈ {ℝ, ℂ}`): `intConvHull M = convexHull ℝ M`. -/
theorem intConvHull_eq_convexHull.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) :
    intConvHull.{u} M = convexHull ℝ M :=
  Set.Subset.antisymm (intConvHull_subset_convexHull_fin.{u} (Module.finrank ℝ E) rfl M)
    (convexHull_subset_intConvHull.{u} M)

/-- **Equality of integral conic hull and classical conic hull** in any finite-dimensional
real normed space `E` (in particular `𝕜^n` for `𝕜 ∈ {ℝ, ℂ}`): `intConeHull M = coneHull M`. -/
theorem intConeHull_eq_coneHull.{u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) :
    intConeHull.{u} M = coneHull M := by
  apply Set.Subset.antisymm _ (coneHull_subset_intConeHull.{u} M)
  rintro y ⟨Ω, mΩ, μ, v, hvM, hvi, rfl⟩
  let hf_fin := hvi.aefinStronglyMeasurable
  let t := hf_fin.sigmaFiniteSet
  have ht_meas : MeasurableSet t := hf_fin.measurableSet
  have : SigmaFinite (μ.restrict t) := hf_fin.sigmaFinite_restrict
  have ht_compl_zero : v =ᵐ[μ.restrict tᶜ] 0 := hf_fin.ae_eq_zero_compl
  have hint_eq_t : ∫ x, v x ∂μ = ∫ x, v x ∂(μ.restrict t) := by
    have hadd := integral_add_measure (f := v)
      (hvi.mono_measure Measure.restrict_le_self) (hvi.mono_measure Measure.restrict_le_self)
      (μ := μ.restrict t) (ν := μ.restrict tᶜ)
    rw [Measure.restrict_add_restrict_compl ht_meas] at hadd
    have hcompl0 : ∫ x, v x ∂(μ.restrict tᶜ) = 0 := by
      refine (integral_congr_ae ht_compl_zero).trans ?_
      exact integral_zero Ω E
    rw [hadd, hcompl0, add_zero]
  by_cases hμt0 : μ.restrict t = 0
  · rw [hint_eq_t, hμt0, integral_zero_measure]
    exact zero_mem_coneHull M
  · obtain ⟨g, hg_pos, hg_meas, hg_lt⟩ :=
      exists_pos_lintegral_lt_of_sigmaFinite (μ.restrict t) one_ne_zero
    let I : ℝ≥0∞ := ∫⁻ x, (g x : ℝ≥0∞) ∂(μ.restrict t)
    have hI_ne_top : I ≠ ∞ := hg_lt.ne_top
    have hI_ne_zero : I ≠ 0 := by
      intro h0
      rw [lintegral_eq_zero_iff hg_meas.coe_nnreal_ennreal] at h0
      have hae_pos : ∀ᵐ x ∂(μ.restrict t), (g x : ℝ≥0∞) ≠ 0 :=
        Eventually.of_forall fun x ↦ ENNReal.coe_ne_zero.mpr (hg_pos x).ne'
      have hbot : ae (μ.restrict t) = ⊥ := Filter.empty_mem_iff_bot.mp <| by
        filter_upwards [h0, hae_pos] with x hx1 hx2 using hx2 hx1
      exact hμt0 (ae_eq_bot.mp hbot)
    let c : ℝ≥0 := I.toNNReal⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (ENNReal.toNNReal_pos hI_ne_zero hI_ne_top)
    let ω : Ω → ℝ≥0 := fun x ↦ c * g x
    have hω_meas : Measurable ω := hg_meas.const_mul c
    have hω_pos : ∀ x, 0 < (ω x : ℝ) := fun x ↦ NNReal.coe_pos.mpr (mul_pos hc_pos (hg_pos x))
    let ν : Measure Ω := (μ.restrict t).withDensity fun x ↦ (ω x : ℝ≥0∞)
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp_rw [ω, ENNReal.coe_mul, lintegral_const_mul _ hg_meas.coe_nnreal_ennreal]
      have hI_def : ∫⁻ a, (g a : ℝ≥0∞) ∂(μ.restrict t) = I := rfl
      rw [hI_def]
      change ((I.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) * I = 1
      rw [ENNReal.coe_inv (ENNReal.toNNReal_pos hI_ne_zero hI_ne_top).ne',
        ENNReal.coe_toNNReal hI_ne_top, ENNReal.inv_mul_cancel hI_ne_zero hI_ne_top]
    let u : Ω → E := fun x ↦ (ω x : ℝ)⁻¹ • v x
    have hsmul_eq : (fun x ↦ (ω x : ℝ≥0) • u x) = v := by
      ext x
      change (ω x : ℝ) • ((ω x : ℝ)⁻¹ • v x) = v x
      rw [smul_smul, mul_inv_cancel₀ (hω_pos x).ne', one_smul]
    have hu_int : Integrable u ν := by
      rw [integrable_withDensity_iff_integrable_smul hω_meas, hsmul_eq]
      exact hvi.mono_measure Measure.restrict_le_self
    have hint_ν : ∫ x, u x ∂ν = ∫ x, v x ∂μ := by
      rw [integral_withDensity_eq_integral_smul hω_meas, hsmul_eq, ← hint_eq_t]
    let Mu : Set E := Set.range u
    have hmem_intconv : ∫ x, v x ∂μ ∈ intConvHull.{u} Mu :=
      ⟨Ω, mΩ, ν, u, hν_prob, fun x ↦ ⟨x, rfl⟩, hu_int, hint_ν⟩
    rw [intConvHull_eq_convexHull.{u} Mu] at hmem_intconv
    obtain ⟨m, hm_pos, lam, z, hlam0, -, hz_Mu, hz_sum⟩ :=
      mem_convexHull_iff_exists_sum_fin.mp hmem_intconv
    choose xj hxj using hz_Mu
    rw [← hz_sum]
    have hsum_cone : ∑ j : Fin m, lam j • z j =
        ∑ j : Fin m, (lam j * (ω (xj j) : ℝ)⁻¹) • v (xj j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hxj j, smul_smul]
    rw [hsum_cone]
    exact (mem_coneHull_iff_exists_sum_fin ⟨v (xj ⟨0, hm_pos⟩), hvM _⟩).mpr
      ⟨m, hm_pos, fun j ↦ lam j * (ω (xj j) : ℝ)⁻¹,
        fun j ↦ v (xj j),
        fun j ↦ mul_nonneg (hlam0 j) (inv_nonneg.mpr (hω_pos _).le),
        fun j ↦ hvM _, rfl⟩

end ConvexAndConicHulls

/-! ### 4. Carathéodory–Tchakaloff Subsampling and Effective Dimension Formula -/

section CaratheodoryTchakaloff

private lemma caratheodory_cone_erase {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {t : Finset E} (hnot : ¬LinearIndependent ℝ ((↑) : t → E))
    {w : E → ℝ} (hw : ∀ z ∈ t, 0 ≤ w z) :
    ∃ y ∈ t, ∃ w' : E → ℝ, (∀ z ∈ t.erase y, 0 ≤ w' z) ∧
      ∑ z ∈ t.erase y, w' z • z = ∑ z ∈ t, w z • z := by
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg_sum, i₀, hi₀_ne⟩ := hnot
  obtain ⟨g', hg'_sum, j₀, hj₀_pos⟩ :
      ∃ g' : t → ℝ, ∑ z : t, g' z • (z : E) = 0 ∧ ∃ j₀ : t, 0 < g' j₀ := by
    rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
    · refine ⟨-g, ?_, i₀, neg_pos.mpr hneg⟩
      simp_rw [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg_sum, neg_zero]
    · exact ⟨g, hg_sum, i₀, hpos⟩
  let gE : E → ℝ := fun z ↦ if hz : z ∈ t then g' ⟨z, hz⟩ else 0
  have hgE_sum : ∑ z ∈ t, gE z • z = 0 := by
    rw [← Finset.sum_attach (s := t)]
    have hcongr : ∑ z ∈ t.attach, gE (z : E) • (z : E) = ∑ z : t, g' z • (z : E) := by
      change ∑ z : t, gE (z : E) • (z : E) = ∑ z : t, g' z • (z : E)
      exact Finset.sum_congr rfl fun z _ ↦ by simp [gE, z.2]
    exact hcongr.trans hg'_sum
  let posSet := {z ∈ t | 0 < gE z}
  have hpos_nonempty : posSet.Nonempty :=
    ⟨j₀.1, Finset.mem_filter.mpr ⟨j₀.2, by simp [gE, j₀.2, hj₀_pos]⟩⟩
  obtain ⟨y, hy_pos, hy_min⟩ := posSet.exists_min_image (fun z ↦ w z / gE z) hpos_nonempty
  have hy_t : y ∈ t := (Finset.mem_filter.mp hy_pos).1
  have hgy_pos : 0 < gE y := (Finset.mem_filter.mp hy_pos).2
  let α : ℝ := w y / gE y
  have hα_nonneg : 0 ≤ α := div_nonneg (hw y hy_t) hgy_pos.le
  let w' : E → ℝ := fun z ↦ w z - α * gE z
  have hw'_y : w' y = 0 := by simp [w', α, div_mul_cancel₀ _ hgy_pos.ne']
  refine ⟨y, hy_t, w', fun z hz ↦ ?_, ?_⟩
  · have hzt : z ∈ t := Finset.mem_of_mem_erase hz
    dsimp [w']
    by_cases hgz : 0 < gE z
    · have := (le_div_iff₀ hgz).mp (hy_min z (Finset.mem_filter.mpr ⟨hzt, hgz⟩))
      linarith
    · push Not at hgz
      linarith [hw z hzt, mul_nonpos_of_nonneg_of_nonpos hα_nonneg hgz]
  · calc
      ∑ z ∈ t.erase y, w' z • z = ∑ z ∈ t, w' z • z :=
        Finset.sum_erase t (f := fun z ↦ w' z • z) (by rw [hw'_y, zero_smul])
      _ = ∑ z ∈ t, w z • z - α • ∑ z ∈ t, gE z • z := by
        simp_rw [w', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
      _ = ∑ z ∈ t, w z • z := by rw [hgE_sum, smul_zero, sub_zero]

/-- **Carathéodory's theorem for conic hulls** in any real vector space `E` with
`N = dim_ℝ span_ℝ M` finite: every `x ∈ coneHull M` is a nonnegative combination of at most `N`
points of `M`. -/
theorem caratheodory_coneHull {E : Type*} [AddCommGroup E] [Module ℝ E] {M : Set E}
    [FiniteDimensional ℝ (Submodule.span ℝ M)] {x : E} (hx : x ∈ coneHull M) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ (Submodule.span ℝ M))
      (w : Fin k → ℝ) (v : Fin k → E),
      (∀ j, 0 ≤ w j) ∧ (∀ j, v j ∈ M) ∧ ∑ j, w j • v j = x := by
  classical
  rw [mem_coneHull_iff, PointedCone.mem_hull_set] at hx
  rcases hx with ⟨c, hc_supp, hc_nonneg, rfl⟩
  have hclaim : ∀ (t : Finset E), (↑t : Set E) ⊆ M →
      ∀ w : E → ℝ, (∀ z ∈ t, 0 ≤ w z) →
      ∃ s : Finset E, (↑s : Set E) ⊆ M ∧ LinearIndependent ℝ ((↑) : s → E) ∧
        ∃ w' : E → ℝ, (∀ z ∈ s, 0 ≤ w' z) ∧ ∑ z ∈ s, w' z • z = ∑ z ∈ t, w z • z := by
    intro t
    induction t using Finset.strongInduction with
    | H t ih =>
      intro htM w hw
      by_cases hli : LinearIndependent ℝ ((↑) : t → E)
      · exact ⟨t, htM, hli, w, hw, rfl⟩
      · obtain ⟨y, hyt, w', hw', hsum'⟩ := caratheodory_cone_erase hli hw
        obtain ⟨s, hsM, hs_li, w'', hw'', hsum''⟩ := ih (t.erase y) (Finset.erase_ssubset hyt)
          ((Finset.coe_erase y t ▸ Set.sdiff_subset).trans htM) w' hw'
        exact ⟨s, hsM, hs_li, w'', hw'', hsum''.trans hsum'⟩
  obtain ⟨s, hsM, hs_li, w', hw', hsum⟩ := hclaim c.support hc_supp c (fun z _ ↦ hc_nonneg z)
  let S := Submodule.span ℝ M
  let vS : s → S := fun z ↦ ⟨z.1, Submodule.subset_span (hsM z.2)⟩
  have hvS_li : LinearIndependent ℝ vS := by
    have hcomp : Subtype.val ∘ vS = ((↑) : s → E) := rfl
    exact LinearIndependent.of_comp S.subtype (by simpa [hcomp] using hs_li)
  have hcard : s.card ≤ Module.finrank ℝ S := by
    simpa [Fintype.card_coe] using hvS_li.fintype_card_le_finrank
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, hcard, fun j ↦ w' (e j), fun j ↦ (e j : E),
    fun j ↦ hw' _ (e j).2, fun j ↦ hsM (e j).2, ?_⟩
  have hc_sum : c.sum (fun m r ↦ r • m) = ∑ z ∈ c.support, c z • z := rfl
  rw [hc_sum, ← hsum, ← Finset.sum_attach (s := s)]
  exact Equiv.sum_comp e fun z : s ↦ w' z • (z : E)

/-- **Carathéodory's theorem for convex hulls** in any real vector space `E` with
`N = dim_ℝ span_ℝ M` finite: every `x ∈ convexHull ℝ M` is a convex combination of `k ≤ N + 1`
points of `M` (`1 ≤ k`). -/
theorem caratheodory_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {M : Set E}
    [FiniteDimensional ℝ (Submodule.span ℝ M)] {x : E} (hx : x ∈ convexHull ℝ M) :
    ∃ (k : ℕ) (_ : 0 < k) (_ : k ≤ Module.finrank ℝ (Submodule.span ℝ M) + 1)
      (w : Fin k → ℝ) (v : Fin k → E),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, v j ∈ M) ∧ ∑ j, w j • v j = x := by
  obtain ⟨ι, _, z, w, hzM, haff, hw_pos, hw_sum, hsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  let S := Submodule.span ℝ M
  let zS : ι → S := fun i ↦ ⟨z i, Submodule.subset_span (hzM ⟨i, rfl⟩)⟩
  have haff_S : AffineIndependent ℝ zS := by
    have hcomp : S.subtype.toAffineMap ∘ zS = z := rfl
    exact AffineIndependent.of_comp S.subtype.toAffineMap (hcomp ▸ haff)
  have hpos_card : 0 < Fintype.card ι := by
    by_contra h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simp at hw_sum
  have : Nonempty ι := Fintype.card_pos_iff.mp hpos_card
  have hcard_le : Fintype.card ι ≤ Module.finrank ℝ S + 1 := by
    have hle := haff_S.card_le_finrank_succ
    have hdir_le : Module.finrank ℝ (vectorSpan ℝ (Set.range zS)) ≤ Module.finrank ℝ S :=
      (Submodule.finrank_mono (le_top : vectorSpan ℝ (Set.range zS) ≤ ⊤)).trans_eq (finrank_top ℝ S)
    omega
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hpos_card, hcard_le, w ∘ e, z ∘ e,
    fun j ↦ (hw_pos (e j)).le, Equiv.sum_comp e w |>.trans hw_sum,
    fun j ↦ hzM ⟨e j, rfl⟩, ?_⟩
  exact (Equiv.sum_comp e fun i ↦ w i • z i).trans hsum

private lemma sum_fin_pad_zero {M : Type*} [AddCommMonoid M] {k m : ℕ} (hle : k ≤ m)
    (f : Fin k → M) :
    (∑ j : Fin m, if h : j.1 < k then f ⟨j.1, h⟩ else 0) = ∑ i : Fin k, f i := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  have hsub : (∑ j : Fin m, if h : j.1 < k then f ⟨j.1, h⟩ else 0) =
      ∑ j ∈ S, if h : j.1 < k then f ⟨j.1, h⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hnot : ¬j.1 < k := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact dite_eq_right hnot
  rw [hsub]
  refine Finset.sum_bij'
    (fun (j : Fin m) (hj : j ∈ S) ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun (i : Fin k) _ ↦ (⟨i.1, i.2.trans_le hle⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun j hj ↦ dite_eq_left (Finset.mem_filter.mp hj).2)

/-- **Carathéodory subsampling for conic hulls**: for `φ : Ω → E` on `Nonempty Ω` with
`N = dim_ℝ span_ℝ (range φ)`, `coneHull (range φ)` is `{0}` when `N = 0` and the union of
`coneHull` over all `N`-tuples of nodes in `Ω` when `0 < N`. -/
theorem caratheodory_subsampling_coneHull {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : Ω → E) [FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))]
    (hΩ : Nonempty Ω) :
    let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
    coneHull (Set.range φ) =
      if N = 0 then {(0 : E)}
      else ⋃ x : Fin N → Ω, coneHull (Set.range fun j : Fin N ↦ φ (x j)) := by
  let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
  change coneHull (Set.range φ) =
    if N = 0 then {(0 : E)}
    else ⋃ x : Fin N → Ω, coneHull (Set.range fun j : Fin N ↦ φ (x j))
  split_ifs with hN0
  · have hbot : Submodule.span ℝ (Set.range φ) = ⊥ := Submodule.finrank_eq_zero.mp hN0
    ext y; simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ zero_mem_coneHull _⟩
    have hsub : coneHull (Set.range φ) ⊆ (Submodule.span ℝ (Set.range φ) : Set E) :=
      PointedCone.hull_le_span ℝ (Set.range φ)
    simpa [hbot] using hsub hy
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨k, hk_le, w, v, hw0, hv_mem, rfl⟩ := caratheodory_coneHull hy
      obtain ⟨ω₀⟩ := hΩ
      choose pts hpts using hv_mem
      let x : Fin N → Ω := fun j ↦ if h : j.1 < k then pts ⟨j.1, h⟩ else ω₀
      let wN : Fin N → ℝ := fun j ↦ if h : j.1 < k then w ⟨j.1, h⟩ else 0
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      have hne_x : (Set.range fun j : Fin N ↦ φ (x j)).Nonempty :=
        ⟨φ (x ⟨0, hN_pos⟩), ⟨⟨0, hN_pos⟩, rfl⟩⟩
      refine (mem_coneHull_iff_exists_sum_fin hne_x).mpr
        ⟨N, hN_pos, wN, fun j ↦ φ (x j),
          fun j ↦ by dsimp [wN]; split_ifs with h; exacts [hw0 _, le_rfl],
          fun j ↦ ⟨j, rfl⟩, ?_⟩
      calc
        ∑ j : Fin N, wN j • φ (x j)
          = ∑ j : Fin N, if h : j.1 < k then w ⟨j.1, h⟩ • v ⟨j.1, h⟩ else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [wN, x]; split_ifs with h
            · rw [hpts]
            · simp
        _ = ∑ i : Fin k, w i • v i := sum_fin_pad_zero hk_le fun i ↦ w i • v i
    · exact Set.iUnion_subset fun x ↦ coneHull_mono (Set.range_comp_subset_range x φ)

/-- **Carathéodory subsampling for convex hulls**: for `φ : Ω → E` with
`N = dim_ℝ span_ℝ (range φ)`, `convexHull ℝ (range φ)` is the union of `convexHull ℝ` over all
`(N + 1)`-tuples of nodes in `Ω`. -/
theorem caratheodory_subsampling_convexHull {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : Ω → E) [FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ))] :
    let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
    convexHull ℝ (Set.range φ) =
      ⋃ x : Fin (N + 1) → Ω, convexHull ℝ (Set.range fun j : Fin (N + 1) ↦ φ (x j)) := by
  let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨k, hk_pos, hk_le, w, v, hw0, hw1, hv_mem, rfl⟩ := caratheodory_convexHull hy
    choose pts hpts using hv_mem
    let ω₀ : Ω := pts ⟨0, hk_pos⟩
    let x : Fin (N + 1) → Ω := fun j ↦ if h : j.1 < k then pts ⟨j.1, h⟩ else ω₀
    let wN : Fin (N + 1) → ℝ := fun j ↦ if h : j.1 < k then w ⟨j.1, h⟩ else 0
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    refine mem_convexHull_of_exists_fintype wN (fun j ↦ φ (x j))
      (fun j ↦ by dsimp [wN]; split_ifs with h; exacts [hw0 _, le_rfl])
      ((sum_fin_pad_zero hk_le w).trans hw1) (fun j ↦ ⟨j, rfl⟩) ?_
    calc
      ∑ j : Fin (N + 1), wN j • φ (x j)
        = ∑ j : Fin (N + 1), if h : j.1 < k then w ⟨j.1, h⟩ • v ⟨j.1, h⟩ else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [wN, x]; split_ifs with h
          · rw [hpts]
          · simp
      _ = ∑ i : Fin k, w i • v i := sum_fin_pad_zero hk_le fun i ↦ w i • v i
  · exact Set.iUnion_subset fun x ↦ convexHull_mono (Set.range_comp_subset_range x φ)

/-- **Carathéodory–Tchakaloff subsampling for integral conic hulls**: for `φ : Ω → E` into a
finite-dimensional real normed space `E` (in particular `𝕜^n`) on `Nonempty Ω`, every
`y ∈ intConeHull (Set.range φ)` lies in `coneHull {φ (x_j) | j : Fin N}` for some `N`-tuple of
nodes `x : Fin N → Ω`, where `N = dim_ℝ span_ℝ (Set.range φ)`. -/
theorem caratheodory_tchakaloff_subsampling_cone.{u} {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : Ω → E) (hΩ : Nonempty Ω) {y : E} (hy : y ∈ intConeHull.{u} (Set.range φ)) :
    let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
    ∃ x : Fin N → Ω, y ∈ coneHull (Set.range fun j : Fin N ↦ φ (x j)) := by
  let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
  rw [intConeHull_eq_coneHull.{u}, caratheodory_subsampling_coneHull φ hΩ] at hy
  by_cases hN : N = 0
  · rw [ite_eq_left hN, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Fin.elim0 ∘ Fin.cast hN, zero_mem_coneHull _⟩
  · rw [ite_eq_right hN] at hy
    exact Set.mem_iUnion.mp hy

/-- Variant of `caratheodory_tchakaloff_subsampling_cone` without `Nonempty Ω`, returning
`k ≤ N` nodes `x : Fin k → Ω`. -/
theorem caratheodory_tchakaloff_subsampling_cone_le.{u} {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : Ω → E) {y : E} (hy : y ∈ intConeHull.{u} (Set.range φ)) :
    let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
    ∃ (k : ℕ) (_ : k ≤ N) (x : Fin k → Ω),
      y ∈ coneHull (Set.range fun j : Fin k ↦ φ (x j)) := by
  rw [intConeHull_eq_coneHull.{u}] at hy
  obtain ⟨k, hk_le, w, v, hw0, hv_mem, rfl⟩ := caratheodory_coneHull hy
  choose x hx using hv_mem
  refine ⟨k, hk_le, x, ?_⟩
  rw [coneHull_def]
  change ∑ j : Fin k, (⟨w j, hw0 j⟩ : ℝ≥0) • v j ∈ PointedCone.hull ℝ _
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [← hx j]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- **Carathéodory–Tchakaloff subsampling for integral convex hulls**: for `φ : Ω → E` into a
finite-dimensional real normed space `E` (in particular `𝕜^n`), every
`y ∈ intConvHull (Set.range φ)` lies in `convexHull ℝ {φ (x_j) | j : Fin (N + 1)}` with
`N = dim_ℝ span_ℝ (Set.range φ)`. -/
theorem caratheodory_tchakaloff_subsampling_conv.{u} {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : Ω → E) {y : E} (hy : y ∈ intConvHull.{u} (Set.range φ)) :
    let N := Module.finrank ℝ (Submodule.span ℝ (Set.range φ))
    ∃ x : Fin (N + 1) → Ω,
      y ∈ convexHull ℝ (Set.range fun j : Fin (N + 1) ↦ φ (x j)) := by
  rw [intConvHull_eq_convexHull.{u}, caratheodory_subsampling_convexHull φ] at hy
  exact Set.mem_iUnion.mp hy

/-- **Column-space formula for effective real dimension**: for any `φ : Fin n → Ω → 𝕜`,
`effDim (Submodule.span 𝕜 (Set.range φ))` equals the real dimension
`Module.finrank ℝ (Submodule.span ℝ (Set.range fun ω : Ω ↦ fun j : Fin n ↦ φ j ω))`. -/
theorem effDim_eq_finrank_span_range {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) :
    effDim (Submodule.span 𝕜 (Set.range φ)) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun ω : Ω ↦ fun j : Fin n ↦ φ j ω)) := by
  let V := Submodule.span 𝕜 (Set.range φ)
  let g : Fin (2 * n) → Ω → ℝ := fun k ↦
    if h : k.1 < n then reFun (φ ⟨k.1, h⟩)
    else imFun (φ ⟨k.1 - n, by omega⟩)
  have hreV_eq : reSubspace V = Submodule.span ℝ (Set.range g) := by
    apply le_antisymm
    · rintro h
      rw [mem_reSubspace_iff]
      rintro ⟨f, hf, rfl⟩
      have hboth : ∀ u ∈ V, reFun u ∈ Submodule.span ℝ (Set.range g) ∧
          imFun u ∈ Submodule.span ℝ (Set.range g) := fun u hu ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨j, rfl⟩
          refine ⟨Submodule.subset_span ⟨⟨j.1, by omega⟩, by simp [g, j.2]⟩, ?_⟩
          have hg_im : g ⟨j.1 + n, by omega⟩ = imFun (φ j) := by
            dsimp [g]
            have hnot : ¬(j.1 + n < n) := by omega
            rw [dite_eq_right hnot]
            congr 2; ext; simp
          exact hg_im ▸ Submodule.subset_span ⟨⟨j.1 + n, by omega⟩, rfl⟩
        · simp
        · intro u₁ u₂ _ _ h₁ h₂
          exact ⟨by simpa only [reFun_add] using Submodule.add_mem _ h₁.1 h₂.1,
            by simpa only [imFun_add] using Submodule.add_mem _ h₁.2 h₂.2⟩
        · intro c u₁ _ h₁
          refine ⟨?_, ?_⟩
          · rw [show reFun (c • u₁) = RCLike.re c • reFun u₁ - RCLike.im c • imFun u₁ by
              ext x; simp [RCLike.mul_re]]
            exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h₁.1) (Submodule.smul_mem _ _ h₁.2)
          · rw [show imFun (c • u₁) = RCLike.re c • imFun u₁ + RCLike.im c • reFun u₁ by
              ext x; simp [RCLike.mul_im, add_comm]]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ h₁.2) (Submodule.smul_mem _ _ h₁.1)
      exact (hboth f hf).1
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      dsimp [g]
      split_ifs with h
      · exact reFun_mem_reSubspace (Submodule.subset_span ⟨⟨k.1, h⟩, rfl⟩)
      · exact imFun_mem_reSubspace (Submodule.subset_span ⟨⟨k.1 - n, by omega⟩, rfl⟩)
  rw [effDim_def, hreV_eq, column_rank g]
  let L : (Fin n → 𝕜) →ₗ[ℝ] (Fin (2 * n) → ℝ) :=
    { toFun := fun v k ↦
        if h : k.1 < n then RCLike.re (v ⟨k.1, h⟩)
        else RCLike.im (v ⟨k.1 - n, by omega⟩)
      map_add' := fun u v ↦ by ext k; dsimp; split_ifs <;> simp
      map_smul' := fun r v ↦ by ext k; dsimp; split_ifs <;> simp [RCLike.smul_re, RCLike.smul_im] }
  have hL_inj : Function.Injective L := by
    intro u v huv
    ext j
    apply RCLike.ext
    · have h1 := congr_fun huv ⟨j.1, by omega⟩
      simpa [L, j.2] using h1
    · have h2 := congr_fun huv ⟨j.1 + n, by omega⟩
      have hnot : ¬(j.1 + n < n) := by omega
      dsimp [L] at h2
      rw [dite_eq_right hnot, dite_eq_right hnot] at h2
      simpa using h2
  have hL_col :
      (L ∘ fun ω : Ω ↦ fun j : Fin n ↦ φ j ω) = fun ω : Ω ↦ fun k : Fin (2 * n) ↦ g k ω := by
    ext ω k; dsimp [L, g]; split_ifs <;> simp
  let S_K := Submodule.span ℝ (Set.range fun ω : Ω ↦ fun j : Fin n ↦ φ j ω)
  have hmap_S :
      S_K.map L = Submodule.span ℝ (Set.range fun x : Ω ↦ fun j : Fin (2 * n) ↦ g j x) := by
    dsimp [S_K]
    rw [LinearMap.map_span, ← Set.range_comp, hL_col]
  rw [← hmap_S]
  exact (Submodule.equivMapOfInjective L hL_inj S_K).finrank_eq.symm

end CaratheodoryTchakaloff

end Papers.arxiv_2511_15425
