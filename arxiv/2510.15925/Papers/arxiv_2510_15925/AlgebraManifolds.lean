module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Papers.arxiv_2510_15925.BanachCalculus

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Differential Manifolds over Banach Algebras (Chapter 5, Section 5.1)

Formalization of Chapter 5, §5.1 ("Differential Manifold over Algebra") of Aleks Kleyn,
*Continuous Group of Transformations* (`arXiv:2510.15925v1`): Banach-algebra charts
(`AlgebraChart`, `PartialAlgebraChart`), `C^k` diffeomorphisms (`IsAlgebraDiffeomorphism`),
simple and differential `B`-manifolds (`SimpleAlgebraManifold`, `DiffAlgebraManifold`),
Mathlib `ChartedSpace`/`IsManifold` bridges, and the 2-sphere `S2`.

Charts target open convex subsets of `Fin n → B` (`[NormedAddCommGroup B] [NormedSpace ℝ B]`),
covering Banach `ℝ`-algebras (`banachUnitCLE`) and `ℝ`. On `S2`, open hemispheres map onto
`stereoDisk ⊆ Fin 2 → ℝ`, giving `DiffAlgebraManifold ℝ 2 ω S2`; the equatorial strip image is
non-convex (`equatorialStrip_image_not_convex`), so `DiffAlgebraManifold` checks `C^k` overlap
transitions directly while `ofOverlapSimple` captures simple overlaps. Source:
`Diff.Geometry.English.tex`, `Stmt.Fiber.English.tex`, `Stmt.Fiber.Eq.tex`. Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Filter Function Metric Set
open scoped Topology Manifold ContDiff RealInnerProductSpace

universe u v

/-! ### Section 5.1.1: Banach-Algebra Charts and Coordinate Tuples -/

/-- A chart on `M` over a normed space or Banach algebra `B` (`Kleyn §5.1, Definition chart`):
a homeomorphism `M ≃ₜ target` onto an open convex subset `target ⊆ Fin n → B`. -/
structure AlgebraChart (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (M : Type v) [TopologicalSpace M] where
  /-- Convex open target region in `Fin n → B`. -/
  target : Set (Fin n → B)
  convex_target : Convex ℝ target
  open_target : IsOpen target
  /-- Underlying homeomorphism `M ≃ₜ target`. -/
  toHomeomorph : M ≃ₜ target
namespace AlgebraChart
section
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {M : Type v}
  [TopologicalSpace M]
/-- Coordinate map `M → Fin n → B` of an `AlgebraChart`. -/
def coord (c : AlgebraChart B n M) (m : M) : Fin n → B := (c.toHomeomorph m).1
/-- Inverse coordinate map `c.target → M` of an `AlgebraChart`. -/
def invCoord (c : AlgebraChart B n M) (y : c.target) : M := c.toHomeomorph.symm y
@[simp] theorem coord_mem_target (c : AlgebraChart B n M) (m : M) : c.coord m ∈ c.target :=
  (c.toHomeomorph m).2
@[simp] theorem invCoord_coord (c : AlgebraChart B n M) (m : M) :
    c.invCoord ⟨c.coord m, c.coord_mem_target m⟩ = m := c.toHomeomorph.symm_apply_apply m
@[simp] theorem coord_invCoord (c : AlgebraChart B n M) (y : c.target) :
    c.coord (c.invCoord y) = y.1 := congrArg Subtype.val (c.toHomeomorph.apply_symm_apply y)
@[ext] theorem ext {c₁ c₂ : AlgebraChart B n M} (ht : c₁.target = c₂.target)
    (hc : ∀ m : M, c₁.coord m = c₂.coord m) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at ht; subst ht; congr 1
  exact Homeomorph.ext fun m => Subtype.ext (hc m)
/-- Injectivity and uniqueness of chart coordinates (`Kleyn §5.1, Remark chart`). -/
theorem chart_coords_injective (c : AlgebraChart B n M) : Injective c.coord :=
  Subtype.val_injective.comp c.toHomeomorph.injective
theorem unique_coords (c : AlgebraChart B n M) (m : M) :
    ∃! a : Fin n → B, ∃ ha : a ∈ c.target, c.invCoord ⟨a, ha⟩ = m :=
  ⟨c.coord m, ⟨c.coord_mem_target m, c.invCoord_coord m⟩,
    fun a ⟨ha, h⟩ => (c.coord_invCoord ⟨a, ha⟩).symm.trans (congrArg c.coord h)⟩
theorem isOpenEmbedding_coord (c : AlgebraChart B n M) : Topology.IsOpenEmbedding c.coord :=
  c.open_target.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.isOpenEmbedding
/-- Upgrade an `AlgebraChart` on nonempty `M` to an `OpenPartialHomeomorph`. -/
noncomputable def toOpenPartialHomeomorph (c : AlgebraChart B n M) (hM : Nonempty M) :
    OpenPartialHomeomorph M (Fin n → B) :=
  @Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ c.coord c.isOpenEmbedding_coord hM
@[simp] theorem toOpenPartialHomeomorph_apply (c : AlgebraChart B n M) (hM : Nonempty M)
    (m : M) : c.toOpenPartialHomeomorph hM m = c.coord m := rfl
@[simp] theorem toOpenPartialHomeomorph_source (c : AlgebraChart B n M) (hM : Nonempty M) :
    (c.toOpenPartialHomeomorph hM).source = Set.univ := rfl
@[simp] theorem toOpenPartialHomeomorph_target (c : AlgebraChart B n M) (hM : Nonempty M) :
    (c.toOpenPartialHomeomorph hM).target = c.target := by
  rw [toOpenPartialHomeomorph, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact Set.ext fun y => ⟨fun ⟨m, hm⟩ => hm ▸ c.coord_mem_target m,
    fun hy => ⟨c.invCoord ⟨y, hy⟩, c.coord_invCoord ⟨y, hy⟩⟩⟩
theorem toOpenPartialHomeomorph_symm_apply (c : AlgebraChart B n M) (hM : Nonempty M)
    {y : Fin n → B} (hy : y ∈ c.target) :
    (c.toOpenPartialHomeomorph hM).symm y = c.invCoord ⟨y, hy⟩ := by
  apply c.chart_coords_injective; rw [c.coord_invCoord]
  exact (c.toOpenPartialHomeomorph hM).right_inv (by simpa using hy)
/-- Lift an `AlgebraChart` on nonempty open `U ⊆ M` to `OpenPartialHomeomorph M (Fin n → B)`. -/
noncomputable def liftOpenPartialHomeomorph {U : Set M} (c : AlgebraChart B n U)
    (hU : Nonempty U) (hUopen : IsOpen U) : OpenPartialHomeomorph M (Fin n → B) :=
  (c.toOpenPartialHomeomorph hU).lift_openEmbedding hUopen.isOpenEmbedding_subtypeVal
@[simp] theorem liftOpenPartialHomeomorph_source {U : Set M} (c : AlgebraChart B n U)
    (hU : Nonempty U) (hUopen : IsOpen U) :
    (c.liftOpenPartialHomeomorph hU hUopen).source = U := by simp [liftOpenPartialHomeomorph]
@[simp] theorem liftOpenPartialHomeomorph_target {U : Set M} (c : AlgebraChart B n U)
    (hU : Nonempty U) (hUopen : IsOpen U) :
    (c.liftOpenPartialHomeomorph hU hUopen).target = c.target := by simp [liftOpenPartialHomeomorph]
@[simp] theorem liftOpenPartialHomeomorph_apply {U : Set M} (c : AlgebraChart B n U)
    (hU : Nonempty U) (hUopen : IsOpen U) (m : U) :
    c.liftOpenPartialHomeomorph hU hUopen (m : M) = c.coord m := by
  rw [liftOpenPartialHomeomorph, OpenPartialHomeomorph.lift_openEmbedding_apply,
    toOpenPartialHomeomorph_apply]
theorem liftOpenPartialHomeomorph_symm_apply {U : Set M} (c : AlgebraChart B n U)
    (hU : Nonempty U) (hUopen : IsOpen U) {y : Fin n → B} (hy : y ∈ c.target) :
    (c.liftOpenPartialHomeomorph hU hUopen).symm y = (c.invCoord ⟨y, hy⟩ : M) := by
  simp [liftOpenPartialHomeomorph, c.toOpenPartialHomeomorph_symm_apply hU hy]
/-- Pull back an `AlgebraChart` along a homeomorphism `e : M' ≃ₜ M`. -/
def compHomeomorph {M' : Type*} [TopologicalSpace M'] (e : M' ≃ₜ M)
    (c : AlgebraChart B n M) : AlgebraChart B n M' :=
  ⟨c.target, c.convex_target, c.open_target, e.trans c.toHomeomorph⟩
theorem mem_target_of_mem_image (c : AlgebraChart B n M) {V : Set M} {y : Fin n → B}
    (hy : y ∈ c.coord '' V) : y ∈ c.target := let ⟨m, _, hm⟩ := hy; hm ▸ c.coord_mem_target m
theorem invCoord_mem_of_mem_image (c : AlgebraChart B n M) {V : Set M} {y : Fin n → B}
    (hy : y ∈ c.coord '' V) : c.invCoord ⟨y, c.mem_target_of_mem_image hy⟩ ∈ V := by
  rcases hy with ⟨m, hmV, hmy⟩; rwa [c.chart_coords_injective ((c.coord_invCoord _).trans hmy.symm)]
/-- Restrict an `AlgebraChart` on `M` to an open subset `V ⊆ M` with convex chart image. -/
def restrictOpen (c : AlgebraChart B n M) {V : Set M} (hV : IsOpen V)
    (hconv : Convex ℝ (c.coord '' V)) : AlgebraChart B n V where
  target := c.coord '' V; convex_target := hconv
  open_target := c.isOpenEmbedding_coord.isOpenMap V hV
  toHomeomorph :=
    { toFun := fun v => ⟨c.coord v.1, v.1, v.2, rfl⟩
      invFun := fun y =>
        ⟨c.invCoord ⟨y.1, c.mem_target_of_mem_image y.2⟩, c.invCoord_mem_of_mem_image y.2⟩
      left_inv := fun v => Subtype.ext (c.invCoord_coord v.1)
      right_inv := fun _ => Subtype.ext (c.coord_invCoord _)
      continuous_toFun :=
        (c.isOpenEmbedding_coord.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (c.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
/-- Transform an `AlgebraChart` by a continuous linear equivalence on `Fin n → B`. -/
noncomputable def compContinuousLinearEquiv (c : AlgebraChart B n M)
    (L : (Fin n → B) ≃L[ℝ] (Fin n → B)) : AlgebraChart B n M :=
  ⟨L '' c.target, c.convex_target.linear_image L.toLinearEquiv.toLinearMap,
    L.toHomeomorph.isOpenMap _ c.open_target, c.toHomeomorph.trans (L.toHomeomorph.image c.target)⟩
@[simp] theorem compContinuousLinearEquiv_coord (c : AlgebraChart B n M)
    (L : (Fin n → B) ≃L[ℝ] (Fin n → B)) (m : M) :
    (c.compContinuousLinearEquiv L).coord m = L (c.coord m) := rfl
end
end AlgebraChart
/-- A partial `B`-algebra chart on `M`: an `OpenPartialHomeomorph` with convex target in `B^n`. -/
@[ext] structure PartialAlgebraChart (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (M : Type v) [TopologicalSpace M] where
  /-- Underlying `OpenPartialHomeomorph M (Fin n → B)`. -/
  toOpenPartialHomeomorph : OpenPartialHomeomorph M (Fin n → B)
  convex_target : Convex ℝ toOpenPartialHomeomorph.target
/-- Canonical model `AlgebraChart` on an open convex subset `N ⊆ Fin n → B`. -/
def modelAlgebraChart (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (N : Set (Fin n → B)) (hc : Convex ℝ N) (ho : IsOpen N) : AlgebraChart B n N :=
  ⟨N, hc, ho, Homeomorph.refl N⟩
/-- Left multiplication by a unit `a : Bˣ` in a normed `ℝ`-algebra yields a CLE on `Fin n → B`. -/
noncomputable def banachUnitCLE {B : Type u} [NormedRing B] [NormedAlgebra ℝ B] (n : ℕ)
    (a : Bˣ) : (Fin n → B) ≃L[ℝ] (Fin n → B) :=
  ContinuousLinearEquiv.piCongrRight fun _ =>
    { toLinearEquiv :=
        { toFun := fun x => (a : B) * x, invFun := fun x => ((a⁻¹ : Bˣ) : B) * x
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun _ _ => by simp only [RingHom.id_apply, Algebra.mul_smul_comm]
          left_inv := fun _ => by simp [← mul_assoc]
          right_inv := fun _ => by simp [← mul_assoc] }
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }

/-! ### Section 5.1.2: `C^k` Diffeomorphisms and Simple `B`-Manifolds -/

/-- A `C^k` diffeomorphism between open sets `U, V ⊆ Fin n → B` (`Kleyn §5.1, Remark 2 charts`). -/
structure IsAlgebraDiffeomorphism {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} (k : ℕ∞ω) (U V : Set (Fin n → B)) (f g : (Fin n → B) → (Fin n → B)) : Prop where
  open_source : IsOpen U
  open_target : IsOpen V
  contDiffOn_toFun : ContDiffOn ℝ k f U
  contDiffOn_invFun : ContDiffOn ℝ k g V
  mapsTo_toFun : MapsTo f U V
  mapsTo_invFun : MapsTo g V U
  leftInvOn : LeftInvOn g f U
  rightInvOn : RightInvOn g f V
namespace IsAlgebraDiffeomorphism
section
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
theorem of_le {m k : ℕ∞ω} {U V : Set (Fin n → B)} {f g : (Fin n → B) → (Fin n → B)}
    (h : IsAlgebraDiffeomorphism k U V f g) (hmk : m ≤ k) : IsAlgebraDiffeomorphism m U V f g :=
  { h with contDiffOn_toFun := h.contDiffOn_toFun.of_le hmk
           contDiffOn_invFun := h.contDiffOn_invFun.of_le hmk }
theorem refl {k : ℕ∞ω} {U : Set (Fin n → B)} (hU : IsOpen U) :
    IsAlgebraDiffeomorphism k U U id id :=
  ⟨hU, hU, contDiffOn_id, contDiffOn_id, mapsTo_id U, mapsTo_id U, fun _ _ => rfl, fun _ _ => rfl⟩
theorem symm {k : ℕ∞ω} {U V : Set (Fin n → B)} {f g : (Fin n → B) → (Fin n → B)}
    (h : IsAlgebraDiffeomorphism k U V f g) : IsAlgebraDiffeomorphism k V U g f :=
  ⟨h.open_target, h.open_source, h.contDiffOn_invFun, h.contDiffOn_toFun,
    h.mapsTo_invFun, h.mapsTo_toFun, h.rightInvOn, h.leftInvOn⟩
theorem comp {k : ℕ∞ω} {U V W : Set (Fin n → B)} {f₁ g₁ f₂ g₂ : (Fin n → B) → (Fin n → B)}
    (h₂ : IsAlgebraDiffeomorphism k V W f₂ g₂) (h₁ : IsAlgebraDiffeomorphism k U V f₁ g₁) :
    IsAlgebraDiffeomorphism k U W (f₂ ∘ f₁) (g₁ ∘ g₂) :=
  ⟨h₁.open_source, h₂.open_target, h₂.contDiffOn_toFun.comp h₁.contDiffOn_toFun h₁.mapsTo_toFun,
    h₁.contDiffOn_invFun.comp h₂.contDiffOn_invFun h₂.mapsTo_invFun,
    h₂.mapsTo_toFun.comp h₁.mapsTo_toFun, h₁.mapsTo_invFun.comp h₂.mapsTo_invFun,
    fun _ hx => (congrArg g₁ (h₂.leftInvOn (h₁.mapsTo_toFun hx))).trans (h₁.leftInvOn hx),
    fun _ hz => (congrArg f₂ (h₁.rightInvOn (h₂.mapsTo_invFun hz))).trans (h₂.rightInvOn hz)⟩
theorem of_trans {M : Type v} [TopologicalSpace M] {k : ℕ∞ω}
    (e₁ e₂ : OpenPartialHomeomorph M (Fin n → B))
    (hf : ContDiffOn ℝ k (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).source)
    (hg : ContDiffOn ℝ k (e₁.symm ≫ₕ e₂).symm (e₁.symm ≫ₕ e₂).target) :
    IsAlgebraDiffeomorphism k (e₁.symm ≫ₕ e₂).source (e₁.symm ≫ₕ e₂).target
      (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).symm :=
  ⟨(e₁.symm ≫ₕ e₂).open_source, (e₁.symm ≫ₕ e₂).open_target, hf, hg, (e₁.symm ≫ₕ e₂).mapsTo,
    (e₁.symm ≫ₕ e₂).mapsTo_symm, (e₁.symm ≫ₕ e₂).leftInvOn, (e₁.symm ≫ₕ e₂).rightInvOn⟩
/-- Package an `IsAlgebraDiffeomorphism` as an `OpenPartialHomeomorph` on `Fin n → B`. -/
noncomputable def toOpenPartialHomeomorph {k : ℕ∞ω} {U V : Set (Fin n → B)}
    {f g : (Fin n → B) → (Fin n → B)} (h : IsAlgebraDiffeomorphism k U V f g) :
    OpenPartialHomeomorph (Fin n → B) (Fin n → B) where
  toFun := f
  invFun := g
  source := U
  target := V
  map_source' := h.mapsTo_toFun
  map_target' := h.mapsTo_invFun
  left_inv' := h.leftInvOn
  right_inv' := h.rightInvOn
  open_source := h.open_source
  open_target := h.open_target
  continuousOn_toFun := h.contDiffOn_toFun.continuousOn
  continuousOn_invFun := h.contDiffOn_invFun.continuousOn
theorem mem_contDiffGroupoid {k : ℕ∞ω} {U V : Set (Fin n → B)}
    {f g : (Fin n → B) → (Fin n → B)} (h : IsAlgebraDiffeomorphism k U V f g) :
    h.toOpenPartialHomeomorph ∈ contDiffGroupoid k 𝓘(ℝ, Fin n → B) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id]
  exact ⟨h.contDiffOn_toFun, h.contDiffOn_invFun⟩
/-- Componentwise `C^k` characterization and chain-rule invertibility (`Kleyn §5.1`). -/
theorem contDiffOn_pi_iff {k : ℕ∞ω} {U : Set (Fin n → B)} {f : (Fin n → B) → (Fin n → B)} :
    ContDiffOn ℝ k f U ↔ ∀ i : Fin n, ContDiffOn ℝ k (fun x => f x i) U := contDiffOn_pi
theorem fderiv_comp_inv_eq_id {k : ℕ∞ω} (hk : 1 ≤ k) {U V : Set (Fin n → B)}
    {f g : (Fin n → B) → (Fin n → B)} (h : IsAlgebraDiffeomorphism k U V f g) {x : Fin n → B}
    (hx : x ∈ U) :
    (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ (Fin n → B) := by
  have hne : k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hk)
  have hf := (h.contDiffOn_toFun.contDiffAt (h.open_source.mem_nhds hx)).differentiableAt hne
  have hg := (h.contDiffOn_invFun.contDiffAt
    (h.open_target.mem_nhds (h.mapsTo_toFun hx))).differentiableAt hne
  have hev : (g ∘ f) =ᶠ[𝓝 x] (fun y => y) :=
    eventuallyEq_of_mem (h.open_source.mem_nhds hx) h.leftInvOn
  rw [← (chain_rule_fderiv hg hf).1, hev.fderiv_eq, fderiv_fun_id]
theorem inv_comp_fderiv_eq_id {k : ℕ∞ω} (hk : 1 ≤ k) {U V : Set (Fin n → B)}
    {f g : (Fin n → B) → (Fin n → B)} (h : IsAlgebraDiffeomorphism k U V f g) {x : Fin n → B}
    (hx : x ∈ U) :
    (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ (Fin n → B) := by
  simpa [h.leftInvOn hx] using h.symm.fderiv_comp_inv_eq_id hk (h.mapsTo_toFun hx)
/-- For `k ≥ 1`, `fderiv ℝ f x` is a continuous linear equivalence on `Fin n → B`. -/
noncomputable def fderivEquiv {k : ℕ∞ω} (hk : 1 ≤ k) {U V : Set (Fin n → B)}
    {f g : (Fin n → B) → (Fin n → B)} (h : IsAlgebraDiffeomorphism k U V f g)
    {x : Fin n → B} (hx : x ∈ U) : (Fin n → B) ≃L[ℝ] (Fin n → B) :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f x) (fderiv ℝ g (f x))
    (fun v => by simpa using DFunLike.congr_fun (h.fderiv_comp_inv_eq_id hk hx) v)
    (fun v => by simpa using DFunLike.congr_fun (h.inv_comp_fderiv_eq_id hk hx) v)
end
end IsAlgebraDiffeomorphism
section Compatibility
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {M : Type v}
  [TopologicalSpace M]
/-- Two `AlgebraChart`s on `M` are `C^k`-compatible (`Kleyn §5.1, Remark 2 charts`). -/
def ChartsCompatible (k : ℕ∞ω) (c₁ c₂ : AlgebraChart B n M) : Prop :=
  ∃ f g : (Fin n → B) → (Fin n → B), IsAlgebraDiffeomorphism k c₁.target c₂.target f g ∧
    (∀ y (hy : y ∈ c₁.target), f y = c₂.coord (c₁.invCoord ⟨y, hy⟩)) ∧
    (∀ z (hz : z ∈ c₂.target), g z = c₁.coord (c₂.invCoord ⟨z, hz⟩))
theorem ChartsCompatible.refl (k : ℕ∞ω) (c : AlgebraChart B n M) : ChartsCompatible k c c :=
  ⟨id, id, IsAlgebraDiffeomorphism.refl c.open_target,
    fun _ hy => (c.coord_invCoord ⟨_, hy⟩).symm, fun _ hz => (c.coord_invCoord ⟨_, hz⟩).symm⟩
theorem ChartsCompatible.symm {k : ℕ∞ω} {c₁ c₂ : AlgebraChart B n M}
    (h : ChartsCompatible k c₁ c₂) : ChartsCompatible k c₂ c₁ :=
  let ⟨f, g, hd, hf, hg⟩ := h; ⟨g, f, hd.symm, hg, hf⟩
theorem ChartsCompatible.trans {k : ℕ∞ω} {c₁ c₂ c₃ : AlgebraChart B n M}
    (h₁₂ : ChartsCompatible k c₁ c₂) (h₂₃ : ChartsCompatible k c₂ c₃) :
    ChartsCompatible k c₁ c₃ := by
  obtain ⟨f₁₂, g₁₂, hd₁₂, hf₁₂, hg₁₂⟩ := h₁₂; obtain ⟨f₂₃, g₂₃, hd₂₃, hf₂₃, hg₂₃⟩ := h₂₃
  refine ⟨f₂₃ ∘ f₁₂, g₁₂ ∘ g₂₃, hd₂₃.comp hd₁₂, fun y hy => ?_, fun z hz => ?_⟩
  · have hy₂ := hd₁₂.mapsTo_toFun hy
    rw [Function.comp_apply, hf₂₃ _ hy₂,
      c₂.chart_coords_injective ((c₂.coord_invCoord ⟨f₁₂ y, hy₂⟩).trans (hf₁₂ y hy))]
  · have hz₂ := hd₂₃.mapsTo_invFun hz
    rw [Function.comp_apply, hg₁₂ _ hz₂,
      c₂.chart_coords_injective ((c₂.coord_invCoord ⟨g₂₃ z, hz₂⟩).trans (hg₂₃ z hz))]
theorem chartsCompatible_compContinuousLinearEquiv (k : ℕ∞ω) (c : AlgebraChart B n M)
    (L : (Fin n → B) ≃L[ℝ] (Fin n → B)) : ChartsCompatible k c (c.compContinuousLinearEquiv L) := by
  refine ⟨L, L.symm, ⟨c.open_target, (c.compContinuousLinearEquiv L).open_target,
      L.contDiff.contDiffOn, L.symm.contDiff.contDiffOn, mapsTo_image L c.target,
      fun _ ⟨y, hy, hyz⟩ => by simpa [← hyz] using hy,
      fun y _ => L.symm_apply_apply y, fun z _ => L.apply_symm_apply z⟩,
    fun y hy => by rw [AlgebraChart.compContinuousLinearEquiv_coord, c.coord_invCoord], ?_⟩
  rintro z ⟨y, hy, rfl⟩; apply L.injective; rw [L.apply_symm_apply]
  exact ((c.compContinuousLinearEquiv L).coord_invCoord ⟨L y, ⟨y, hy, rfl⟩⟩).symm
end Compatibility
/-- A simple `B`-manifold of class `C^k` (`Kleyn §5.1, Definition simple manifold`). -/
structure SimpleAlgebraManifold (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (k : ℕ∞ω) (M : Type v) [TopologicalSpace M] where
  /-- Nonempty atlas of `C^k`-compatible global `AlgebraChart`s on `M`. -/
  charts : Set (AlgebraChart B n M)
  nonempty_charts : charts.Nonempty
  compatible : ∀ c₁ ∈ charts, ∀ c₂ ∈ charts, ChartsCompatible k c₁ c₂
namespace SimpleAlgebraManifold
section
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {k : ℕ∞ω} {M : Type v}
  [TopologicalSpace M]
/-- Simple `B`-manifold generated by a single `AlgebraChart`. -/
def ofChart (c : AlgebraChart B n M) : SimpleAlgebraManifold B n k M :=
  ⟨{c}, ⟨c, rfl⟩, fun _ hc₁ _ hc₂ => by
    rw [mem_singleton_iff.1 hc₁, mem_singleton_iff.1 hc₂]; exact ChartsCompatible.refl k c⟩
/-- Relax regularity of a `SimpleAlgebraManifold` from `k` to `m ≤ k`. -/
def of_le {m : ℕ∞ω} (hmk : m ≤ k) (sm : SimpleAlgebraManifold B n k M) :
    SimpleAlgebraManifold B n m M :=
  ⟨sm.charts, sm.nonempty_charts, fun c₁ hc₁ c₂ hc₂ =>
    let ⟨f, g, hd, hf, hg⟩ := sm.compatible c₁ hc₁ c₂ hc₂; ⟨f, g, hd.of_le hmk, hf, hg⟩⟩
/-- Canonical analytic simple `B`-manifold on an open convex subset `N ⊆ Fin n → B`. -/
def model (N : Set (Fin n → B)) (hc : Convex ℝ N) (ho : IsOpen N) :
    SimpleAlgebraManifold B n ω N := ofChart (modelAlgebraChart B n N hc ho)
/-- The `ChartedSpace` and Mathlib `IsManifold` structure of a `SimpleAlgebraManifold`. -/
@[instance_reducible]
noncomputable def toChartedSpace (sm : SimpleAlgebraManifold B n k M) :
    ChartedSpace (Fin n → B) M where
  atlas := {e | ∃ (hM : Nonempty M) (c : AlgebraChart B n M),
    c ∈ sm.charts ∧ e = c.toOpenPartialHomeomorph hM}
  chartAt x := sm.nonempty_charts.some.toOpenPartialHomeomorph ⟨x⟩
  mem_chart_source _ := by simp
  chart_mem_atlas x := ⟨⟨x⟩, sm.nonempty_charts.some, sm.nonempty_charts.some_mem, rfl⟩
theorem isManifold (sm : SimpleAlgebraManifold B n k M) :
    @IsManifold ℝ _ (Fin n → B) _ _ (Fin n → B) _ 𝓘(ℝ, Fin n → B) k M _ sm.toChartedSpace := by
  refine @isManifold_of_contDiffOn ℝ _ (Fin n → B) _ _ (Fin n → B) _
    𝓘(ℝ, Fin n → B) k M _ sm.toChartedSpace ?_
  intro e e' he he'
  dsimp only [toChartedSpace, atlas] at he he'
  rcases he with ⟨hM₁, c₁, hc₁, rfl⟩
  rcases he' with ⟨hM₂, c₂, hc₂, rfl⟩
  obtain ⟨f, _, hd, hf, _⟩ := sm.compatible c₁ hc₁ c₂ hc₂
  have heq : EqOn (c₂.toOpenPartialHomeomorph hM₂ ∘ (c₁.toOpenPartialHomeomorph hM₁).symm)
      f c₁.target := fun y hy => by
    simp only [Function.comp_apply, c₁.toOpenPartialHomeomorph_symm_apply hM₁ hy,
      c₂.toOpenPartialHomeomorph_apply hM₂, hf y hy]
  simpa only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_source, OpenPartialHomeomorph.symm_toPartialEquiv,
    PartialEquiv.symm_source, AlgebraChart.toOpenPartialHomeomorph_target,
    AlgebraChart.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id,
    id_eq, Function.id_comp, Function.comp_id] using hd.contDiffOn_toFun.congr heq
end
end SimpleAlgebraManifold

/-! ### Section 5.1.3: Differential `B`-Manifolds -/

/-- A differential `B`-manifold of class `C^k` (`Kleyn §5.1, Definition differential manifold`). -/
structure DiffAlgebraManifold (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) (k : ℕ∞ω) (M : Type v) [TopologicalSpace M] where
  /-- Open cover of `M`. -/
  openCover : Set (TopologicalSpace.Opens M)
  sUnion_cover : (⋃ U ∈ openCover, (U : Set M)) = Set.univ
  /-- Simple `B`-manifold structure on each open set in the cover. -/
  piece : ∀ U ∈ openCover, SimpleAlgebraManifold B n k U
  overlap_compatible : ∀ (U₁ : TopologicalSpace.Opens M) (hU₁ : U₁ ∈ openCover)
    (U₂ : TopologicalSpace.Opens M) (hU₂ : U₂ ∈ openCover) (h₁ : Nonempty U₁) (h₂ : Nonempty U₂)
    {c₁ : AlgebraChart B n U₁} {c₂ : AlgebraChart B n U₂},
    c₁ ∈ (piece U₁ hU₁).charts → c₂ ∈ (piece U₂ hU₂).charts →
    let e₁ := c₁.liftOpenPartialHomeomorph h₁ U₁.2
    let e₂ := c₂.liftOpenPartialHomeomorph h₂ U₂.2
    IsAlgebraDiffeomorphism k (e₁.symm ≫ₕ e₂).source (e₁.symm ≫ₕ e₂).target
      (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).symm
namespace DiffAlgebraManifold
section
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {n : ℕ} {k : ℕ∞ω} {M : Type v} [TopologicalSpace M]
/-- Relax regularity of a `DiffAlgebraManifold` from `k` to `m ≤ k`. -/
def of_le {m : ℕ∞ω} (hmk : m ≤ k) (dm : DiffAlgebraManifold B n k M) :
    DiffAlgebraManifold B n m M :=
  ⟨dm.openCover, dm.sUnion_cover, fun U hU => (dm.piece U hU).of_le hmk,
    fun U₁ hU₁ U₂ hU₂ h₁ h₂ _ _ hc₁ hc₂ =>
      (dm.overlap_compatible U₁ hU₁ U₂ hU₂ h₁ h₂ hc₁ hc₂).of_le hmk⟩
/-- Homeomorphism identifying `U ∈ ({⊤} : Set (Opens M))` with `M`. -/
def topEquiv {U : TopologicalSpace.Opens M} (hU : U ∈ ({⊤} : Set (TopologicalSpace.Opens M))) :
    U ≃ₜ M :=
  (Homeomorph.setCongr (congrArg SetLike.coe (mem_singleton_iff.1 hU))).trans
    (Homeomorph.Set.univ M)
/-- Canonical homeomorphism from `↥(U₁ ⊓ U₂)` to `{m : U₁ | (m : M) ∈ U₂}`. -/
def leftOverlapEquiv (U₁ U₂ : TopologicalSpace.Opens M) :
    ↥(U₁ ⊓ U₂ : TopologicalSpace.Opens M) ≃ₜ {m : U₁ | (m : M) ∈ (U₂ : Set M)} :=
  ⟨⟨fun m => ⟨⟨m.1, m.2.1⟩, m.2.2⟩, fun m => ⟨m.1.1, m.1.2, m.2⟩, fun _ => rfl, fun _ => rfl⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
/-- Canonical homeomorphism from `↥(U₁ ⊓ U₂)` to `{m : U₂ | (m : M) ∈ U₁}`. -/
def rightOverlapEquiv (U₁ U₂ : TopologicalSpace.Opens M) :
    ↥(U₁ ⊓ U₂ : TopologicalSpace.Opens M) ≃ₜ {m : U₂ | (m : M) ∈ (U₁ : Set M)} :=
  ⟨⟨fun m => ⟨⟨m.1, m.2.2⟩, m.2.1⟩, fun m => ⟨m.1.1, m.2, m.1.2⟩, fun _ => rfl, fun _ => rfl⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
private theorem overlap_contDiffOn {U₁ U₂ W : TopologicalSpace.Opens M}
    (hW₁ : ∀ w : W, (w : M) ∈ (U₁ : Set M)) (hW₂ : ∀ w : W, (w : M) ∈ (U₂ : Set M))
    (hinter : ∀ m, m ∈ (U₁ : Set M) → m ∈ (U₂ : Set M) → ∃ w : W, (w : M) = m)
    (h₁ : Nonempty U₁) (h₂ : Nonempty U₂) (c₁ : AlgebraChart B n U₁) (c₂ : AlgebraChart B n U₂)
    {c₁' c₂' : AlgebraChart B n W} (ht₁ : ∀ w : W, c₁'.coord w = c₁.coord ⟨w.1, hW₁ w⟩)
    (ht₂ : ∀ w : W, c₂'.coord w = c₂.coord ⟨w.1, hW₂ w⟩) {f : (Fin n → B) → (Fin n → B)}
    (hdf : ContDiffOn ℝ k f c₁'.target)
    (hf : ∀ y (hy : y ∈ c₁'.target), f y = c₂'.coord (c₁'.invCoord ⟨y, hy⟩)) :
    let e₁ := c₁.liftOpenPartialHomeomorph h₁ U₁.2
    let e₂ := c₂.liftOpenPartialHomeomorph h₂ U₂.2
    ContDiffOn ℝ k (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).source := by
  intro e₁ e₂
  have hpt : ∀ y ∈ (e₁.symm ≫ₕ e₂).source,
      ∃ w : W, c₁'.coord w = y ∧ e₁.symm y = (w : M) := fun y hy => by
    have hy₁ : y ∈ c₁.target := by simpa [e₁] using hy.1
    have hsym := c₁.liftOpenPartialHomeomorph_symm_apply h₁ U₁.2 hy₁
    obtain ⟨w, hw⟩ := hinter _ (c₁.invCoord ⟨y, hy₁⟩).2 (hsym ▸ by simpa [e₂] using hy.2)
    exact ⟨w, by rw [ht₁ w, show (⟨w.1, hW₁ w⟩ : U₁) = c₁.invCoord ⟨y, hy₁⟩ from
      Subtype.ext hw, c₁.coord_invCoord], by rw [hsym, hw]⟩
  refine hdf.congr_mono (fun y hy => ?_) fun y hy =>
    let ⟨w, hcw, _⟩ := hpt y hy; hcw ▸ c₁'.coord_mem_target w
  obtain ⟨w, hcw, hsym⟩ := hpt y hy
  have hyc₁' : y ∈ c₁'.target := hcw ▸ c₁'.coord_mem_target w
  change e₂ (e₁.symm y) = f y
  rw [hsym, show (w : M) = (⟨w.1, hW₂ w⟩ : U₂) from rfl,
    c₂.liftOpenPartialHomeomorph_apply h₂ U₂.2, hf y hyc₁',
    c₁'.chart_coords_injective ((c₁'.coord_invCoord ⟨y, hyc₁'⟩).trans hcw.symm), ht₂ w]
/-- Every `SimpleAlgebraManifold` is a `DiffAlgebraManifold` with cover `{⊤}`. -/
def ofSimple (sm : SimpleAlgebraManifold B n k M) : DiffAlgebraManifold B n k M where
  openCover := {⊤}; sUnion_cover := by simp
  piece U hU := ⟨{c | ∃ c₀ ∈ sm.charts, c = c₀.compHomeomorph (topEquiv hU)},
    ⟨_, sm.nonempty_charts.some, sm.nonempty_charts.some_mem, rfl⟩,
    by rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩; exact sm.compatible c₁ hc₁ c₂ hc₂⟩
  overlap_compatible := by
    rintro U₁ hU₁ U₂ hU₂ h₁ h₂ _ _ ⟨c₁₀, hc₁₀, rfl⟩ ⟨c₂₀, hc₂₀, rfl⟩
    obtain rfl := mem_singleton_iff.1 hU₁; obtain rfl := mem_singleton_iff.1 hU₂
    obtain rfl : hU₁ = hU₂ := rfl
    obtain ⟨f, g, hd, hf, hg⟩ := sm.compatible c₁₀ hc₁₀ c₂₀ hc₂₀
    refine IsAlgebraDiffeomorphism.of_trans _ _
      (overlap_contDiffOn (W := ⊤) (fun w => w.2) (fun w => w.2) (fun m hm _ => ⟨⟨m, hm⟩, rfl⟩)
        h₁ h₂ (c₁₀.compHomeomorph (topEquiv hU₁)) (c₂₀.compHomeomorph (topEquiv hU₁))
        (fun _ => rfl) (fun _ => rfl) hd.contDiffOn_toFun fun y hy =>
          (hf y hy).trans <| congrArg (fun m => (c₂₀.toHomeomorph m).1)
            ((topEquiv hU₁).apply_symm_apply _).symm) ?_
    simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
      overlap_contDiffOn (W := ⊤) (fun w => w.2) (fun w => w.2) (fun m hm _ => ⟨⟨m, hm⟩, rfl⟩)
        h₂ h₁ (c₂₀.compHomeomorph (topEquiv hU₁)) (c₁₀.compHomeomorph (topEquiv hU₁))
        (fun _ => rfl) (fun _ => rfl) hd.contDiffOn_invFun fun z hz =>
          (hg z hz).trans <| congrArg (fun m => (c₁₀.toHomeomorph m).1)
            ((topEquiv hU₁).apply_symm_apply _).symm
/-- Kleyn's overlap-simple constructor (`Kleyn §5.1, Definition differential manifold`). -/
def ofOverlapSimple (openCover : Set (TopologicalSpace.Opens M))
    (sUnion_cover : (⋃ U ∈ openCover, (U : Set M)) = Set.univ)
    (piece : ∀ U ∈ openCover, SimpleAlgebraManifold B n k U)
    (interPiece : ∀ U₁ ∈ openCover, ∀ U₂ ∈ openCover, SimpleAlgebraManifold B n k ↥(U₁ ⊓ U₂))
    (hconv₁ : ∀ (U₁) (h₁ : U₁ ∈ openCover) (U₂) (_ : U₂ ∈ openCover) (c : AlgebraChart B n U₁),
      c ∈ (piece U₁ h₁).charts → Convex ℝ (c.coord '' {m : U₁ | (m : M) ∈ (U₂ : Set M)}))
    (hmem₁ : ∀ (U₁ U₂ : TopologicalSpace.Opens M) (h₁ : U₁ ∈ openCover) (h₂ : U₂ ∈ openCover)
      (c : AlgebraChart B n U₁) (hc : c ∈ (piece U₁ h₁).charts),
      ((c.restrictOpen (U₂.2.preimage continuous_subtype_val)
        (hconv₁ U₁ h₁ U₂ h₂ c hc)).compHomeomorph (leftOverlapEquiv U₁ U₂)) ∈
        (interPiece U₁ h₁ U₂ h₂).charts)
    (hmem₂ : ∀ (U₁ U₂ : TopologicalSpace.Opens M) (h₁ : U₁ ∈ openCover) (h₂ : U₂ ∈ openCover)
      (c : AlgebraChart B n U₂) (hc : c ∈ (piece U₂ h₂).charts),
      ((c.restrictOpen (U₁.2.preimage continuous_subtype_val)
        (hconv₁ U₂ h₂ U₁ h₁ c hc)).compHomeomorph (rightOverlapEquiv U₁ U₂)) ∈
        (interPiece U₁ h₁ U₂ h₂).charts) :
    DiffAlgebraManifold B n k M where
  openCover := openCover; sUnion_cover := sUnion_cover; piece := piece
  overlap_compatible := by
    intro U₁ hU₁ U₂ hU₂ h₁ h₂ c₁ c₂ hc₁ hc₂
    obtain ⟨f, g, hd, hf, hg⟩ := (interPiece U₁ hU₁ U₂ hU₂).compatible _
      (hmem₁ U₁ U₂ hU₁ hU₂ c₁ hc₁) _ (hmem₂ U₁ U₂ hU₁ hU₂ c₂ hc₂)
    refine IsAlgebraDiffeomorphism.of_trans _ _
      (overlap_contDiffOn (W := U₁ ⊓ U₂) (fun w => w.2.1) (fun w => w.2.2)
        (fun m hm₁ hm₂ => ⟨⟨m, hm₁, hm₂⟩, rfl⟩) h₁ h₂ c₁ c₂
        (fun _ => rfl) (fun _ => rfl) hd.contDiffOn_toFun hf) ?_
    simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
      overlap_contDiffOn (W := U₁ ⊓ U₂) (fun w => w.2.2) (fun w => w.2.1)
        (fun m hm₂ hm₁ => ⟨⟨m, hm₁, hm₂⟩, rfl⟩) h₂ h₁ c₂ c₁
        (fun _ => rfl) (fun _ => rfl) hd.contDiffOn_invFun hg
theorem exists_cover_mem (dm : DiffAlgebraManifold B n k M) (x : M) :
    ∃ U ∈ dm.openCover, x ∈ (U : Set M) :=
  by simpa using (dm.sUnion_cover ▸ Set.mem_univ x : x ∈ ⋃ U ∈ dm.openCover, (U : Set M))
/-- The `ChartedSpace` and Mathlib `IsManifold` structure of a `DiffAlgebraManifold`. -/
@[instance_reducible]
noncomputable def toChartedSpace (dm : DiffAlgebraManifold B n k M) :
    ChartedSpace (Fin n → B) M where
  atlas := {e | ∃ (U : TopologicalSpace.Opens M) (hU : U ∈ dm.openCover) (hne : Nonempty U)
    (c : AlgebraChart B n U), c ∈ (dm.piece U hU).charts ∧
    e = c.liftOpenPartialHomeomorph hne U.2}
  chartAt x := let h := dm.exists_cover_mem x
    (dm.piece h.choose h.choose_spec.1).nonempty_charts.some.liftOpenPartialHomeomorph
      ⟨⟨x, h.choose_spec.2⟩⟩ h.choose.2
  mem_chart_source x := by
    dsimp only; rw [AlgebraChart.liftOpenPartialHomeomorph_source]
    exact (dm.exists_cover_mem x).choose_spec.2
  chart_mem_atlas x := let h := dm.exists_cover_mem x
    ⟨h.choose, h.choose_spec.1, ⟨⟨x, h.choose_spec.2⟩⟩,
      (dm.piece _ h.choose_spec.1).nonempty_charts.some,
      (dm.piece _ h.choose_spec.1).nonempty_charts.some_mem, rfl⟩
theorem isManifold (dm : DiffAlgebraManifold B n k M) :
    @IsManifold ℝ _ (Fin n → B) _ _ (Fin n → B) _ 𝓘(ℝ, Fin n → B) k M _ dm.toChartedSpace := by
  refine @isManifold_of_contDiffOn ℝ _ (Fin n → B) _ _ (Fin n → B) _
    𝓘(ℝ, Fin n → B) k M _ dm.toChartedSpace ?_
  intro e e' he he'
  dsimp only [toChartedSpace, atlas] at he he'
  rcases he with ⟨U₁, hU₁, hne₁, c₁, hc₁, rfl⟩
  rcases he' with ⟨U₂, hU₂, hne₂, c₂, hc₂, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.preimage_id, Set.inter_univ, id_eq, Function.id_comp, Function.comp_id]
    using (dm.overlap_compatible U₁ hU₁ U₂ hU₂ hne₁ hne₂ hc₁ hc₂).contDiffOn_toFun
end
end DiffAlgebraManifold

/-! ### Section 5.1.4: Example — Two-Dimensional Sphere (`Kleyn §5.1, Example`) -/

/-- The unit two-dimensional sphere in `ℝ³` and distinguished points. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- North pole `(0, 0, 1)` on `S2`. -/
noncomputable def northPole : S2 := ⟨!₂[0, 0, 1], mem_sphere_zero_iff_norm.2
  (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])⟩
/-- South pole `(0, 0, -1)` on `S2`. -/
noncomputable def southPole : S2 := -northPole
/-- Equatorial point `(1, 0, 0)` on `S2`. -/
noncomputable def equatorPoint : S2 := ⟨!₂[1, 0, 0], mem_sphere_zero_iff_norm.2
  (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])⟩
/-- No homeomorphism exists from `S2` to `Fin 2 → ℝ` (`Kleyn §5.1, Example`), by compactness. -/
theorem sphere_not_homeomorphic_plane : IsEmpty (S2 ≃ₜ (Fin 2 → ℝ)) := by
  refine ⟨fun h => ?_⟩
  have hcomp : IsCompact (Set.univ : Set (Fin 2 → ℝ)) := by
    rw [← h.surjective.range_eq, ← Set.image_univ]; exact isCompact_univ.image h.continuous
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)).1 hcomp.isBounded
  let k : ℕ := Nat.floor (max R 0) + 1
  have hmem : ‖fun _ : Fin 2 => (k : ℝ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_univ (fun _ : Fin 2 => (k : ℝ)))
  have hxk : (k : ℝ) ≤ R :=
    (le_of_eq (by simp)).trans ((norm_le_pi_norm (fun _ : Fin 2 => (k : ℝ)) 0).trans hmem)
  linarith [show R < (k : ℝ) from by
    push_cast [k]; exact (le_max_left R 0).trans_lt (Nat.lt_floor_add_one _)]
/-- Open northern hemisphere `{x ∈ S2 | -1/2 < x₂}` extending past the equator. -/
def northernHemisphere : TopologicalSpace.Opens S2 :=
  ⟨{x : S2 | -(1 / 2 : ℝ) < x.1 2}, isOpen_Ioi.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)⟩
/-- Open southern hemisphere `{x ∈ S2 | x₂ < 1/2}` extending past the equator. -/
def southernHemisphere : TopologicalSpace.Opens S2 :=
  ⟨{x : S2 | x.1 2 < 1 / 2}, isOpen_Iio.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)⟩
/-- Equatorial strip `northernHemisphere ⊓ southernHemisphere`. -/
def equatorialStrip : TopologicalSpace.Opens S2 := northernHemisphere ⊓ southernHemisphere
theorem hemispheres_cover :
    (northernHemisphere : Set S2) ∪ (southernHemisphere : Set S2) = Set.univ := by
  ext x; simp only [Set.mem_union, SetLike.mem_coe, Set.mem_univ, iff_true]
  rcases lt_or_ge (x.1 2) (1 / 2 : ℝ) with h | h
  · exact Or.inr (show x ∈ southernHemisphere from h)
  · exact Or.inl (show -(1 / 2 : ℝ) < x.1 2 by linarith)
theorem equatorialStrip_nonempty : (equatorialStrip : Set S2).Nonempty :=
  ⟨equatorPoint, by simp [equatorialStrip, northernHemisphere, southernHemisphere, equatorPoint]⟩
theorem northPole_mem_northern : northPole ∈ northernHemisphere := by
  simp [northernHemisphere, northPole]; norm_num
theorem southPole_mem_southern : southPole ∈ southernHemisphere := by
  simp [southernHemisphere, southPole, northPole]; norm_num
private theorem northern_ne_southern : northernHemisphere ≠ southernHemisphere := fun h => by
  have hsp : southPole ∈ northernHemisphere := h ▸ southPole_mem_southern
  have : -(1 / 2 : ℝ) < -1 := by simpa [northernHemisphere, southPole, northPole] using hsp
  norm_num at this
/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℝ`. -/
noncomputable def planeLpEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
/-- Open stereographic disk of radius `√12` in `Fin 2 → ℝ`. -/
noncomputable def stereoDisk : Set (Fin 2 → ℝ) :=
  planeLpEquiv.symm ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 12)
theorem isOpen_stereoDisk : IsOpen stereoDisk :=
  Metric.isOpen_ball.preimage planeLpEquiv.symm.continuous
theorem convex_stereoDisk : Convex ℝ stereoDisk :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 12)).linear_preimage
    planeLpEquiv.symm.toLinearEquiv.toLinearMap
private theorem inner_stereographic_eq (v : S2) {x : S2} (hx : x ≠ v) :
    ⟪v.1, x.1⟫ = (‖(stereographic (norm_eq_of_mem_sphere v) x).1‖ ^ 2 - 4) /
        (‖(stereographic (norm_eq_of_mem_sphere v) x).1‖ ^ 2 + 4) := by
  set hv := norm_eq_of_mem_sphere v; set w := stereographic hv x
  have hxinv : ((stereographic hv).symm w : EuclideanSpace ℝ (Fin 3)) = x.1 :=
    congrArg Subtype.val ((stereographic hv).left_inv (by simpa [stereographic_source] using hx))
  rw [← hxinv, show (stereographic hv).symm w = stereoInvFun hv w from rfl,
    stereoInvFun_apply, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, real_inner_self_eq_norm_sq, hv]
  simp only [one_pow, Submodule.norm_coe, mul_zero, zero_add, mul_one, inv_mul_eq_div]
private theorem norm_sq_lt_12_iff (r : ℝ) : r ^ 2 < 12 ↔ (r ^ 2 - 4) / (r ^ 2 + 4) < 1 / 2 := by
  rw [div_lt_iff₀ (by positivity)]; exact ⟨fun h => by linarith, fun h => by linarith⟩
private theorem hemi_lt_half {v : S2} {U : TopologicalSpace.Opens S2}
    (hU : (U : Set S2) = {x : S2 | ⟪v.1, x.1⟫ < 1 / 2}) {x : S2} (hx : x ∈ U) :
    ⟪v.1, x.1⟫ < 1 / 2 := by have hx' : x ∈ (U : Set S2) := hx; rw [hU] at hx'; exact hx'
private theorem hemi_ne_pole {v x : S2} (hx : ⟪v.1, x.1⟫ < 1 / 2) : x ≠ v := fun heq => by
  have h1 : ⟪v.1, v.1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]
  rw [heq, h1] at hx; linarith
/-- Orthonormal identification of `(ℝ ∙ v.1)ᗮ` with `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stereoOrthoEquiv (v : S2) : (ℝ ∙ v.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere v)).repr
/-- Stereographic `AlgebraChart` on any open hemisphere `{x ∈ S2 | ⟪v, x⟫ < 1/2}`. -/
noncomputable def hemisphereChart (v : S2) (U : TopologicalSpace.Opens S2)
    (hU : (U : Set S2) = {x : S2 | ⟪v.1, x.1⟫ < 1 / 2}) : AlgebraChart ℝ 2 U where
  target := stereoDisk; convex_target := convex_stereoDisk; open_target := isOpen_stereoDisk
  toHomeomorph :=
    { toFun := fun x =>
        ⟨planeLpEquiv (stereoOrthoEquiv v (stereographic (norm_eq_of_mem_sphere v) x.1)), by
          have hxlt := hemi_lt_half hU x.2
          have hsq : ‖(stereographic (norm_eq_of_mem_sphere v) x.1).1‖ ^ 2 < 12 := by
            rw [norm_sq_lt_12_iff, ← inner_stereographic_eq v (hemi_ne_pole hxlt)]; exact hxlt
          simpa [stereoDisk, dist_zero_right, LinearIsometryEquiv.norm_map] using
            Real.lt_sqrt_of_sq_lt hsq⟩
      invFun := fun y =>
        ⟨stereoInvFun (norm_eq_of_mem_sphere v) ((stereoOrthoEquiv v).symm (planeLpEquiv.symm y.1)),
          show stereoInvFun _ _ ∈ (U : Set S2) by
            set w := (stereoOrthoEquiv v).symm (planeLpEquiv.symm y.1)
            have hyb : ‖planeLpEquiv.symm y.1‖ < Real.sqrt 12 := by
              simpa [stereoDisk, dist_zero_right] using y.2
            have hsq : ‖w.1‖ ^ 2 < 12 := by
              rw [show ‖w.1‖ = ‖planeLpEquiv.symm y.1‖ from
                ((stereoOrthoEquiv v).symm.norm_map _).trans (by simp)]
              nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12),
                norm_nonneg (planeLpEquiv.symm y.1)]
            have hin := inner_stereographic_eq v
              (stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere v) w)
            rw [show stereographic (norm_eq_of_mem_sphere v) (stereoInvFun
              (norm_eq_of_mem_sphere v) w) = w from stereo_right_inv _ w] at hin
            rw [hU]; exact show ⟪v.1, (stereoInvFun _ w).1⟫ < 1 / 2 from
              hin ▸ (norm_sq_lt_12_iff _).1 hsq⟩
      left_inv := fun x => by
        ext1
        simp only [ContinuousLinearEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
        exact (stereographic (norm_eq_of_mem_sphere v)).left_inv
          (by simpa [stereographic_source] using hemi_ne_pole (hemi_lt_half hU x.2))
      right_inv := fun y => by
        ext1; dsimp only
        rw [show stereographic (norm_eq_of_mem_sphere v) (stereoInvFun (norm_eq_of_mem_sphere v)
            ((stereoOrthoEquiv v).symm (planeLpEquiv.symm y.1))) =
            (stereoOrthoEquiv v).symm (planeLpEquiv.symm y.1) from stereo_right_inv _ _,
          LinearIsometryEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk (planeLpEquiv.continuous.comp
          ((stereoOrthoEquiv v).continuous.comp (continuousOn_univ.1 ((stereographic
            (norm_eq_of_mem_sphere v)).continuousOn.comp continuous_subtype_val.continuousOn
            fun z _ => ?_)))) _
        simpa [stereographic_source, Subtype.ext_iff] using hemi_ne_pole (hemi_lt_half hU z.2)
      continuous_invFun := Continuous.subtype_mk ((continuous_stereoInvFun _).comp
        ((stereoOrthoEquiv v).symm.continuous.comp
          (planeLpEquiv.symm.continuous.comp continuous_subtype_val))) _ }
theorem hemiSet_northPole :
    (southernHemisphere : Set S2) = {x : S2 | ⟪northPole.1, x.1⟫ < 1 / 2} := by
  ext x; simp [southernHemisphere, PiLp.inner_apply, northPole, Fin.sum_univ_three]
theorem hemiSet_southPole :
    (northernHemisphere : Set S2) = {x : S2 | ⟪southPole.1, x.1⟫ < 1 / 2} := by
  ext x; have hinner : ⟪southPole.1, x.1⟫ = -x.1 2 := by
    rw [show southPole.1 = -northPole.1 from rfl, inner_neg_left]
    simp [PiLp.inner_apply, northPole, Fin.sum_univ_three]
  change -(1 / 2 : ℝ) < x.1 2 ↔ ⟪_, _⟫ < 1 / 2; rw [hinner]
  exact ⟨fun h => by linarith, fun h => by linarith⟩
/-- Northern stereographic chart on `northernHemisphere`. -/
noncomputable def northernChart : AlgebraChart ℝ 2 northernHemisphere :=
  hemisphereChart southPole northernHemisphere hemiSet_southPole
/-- Southern stereographic chart on `southernHemisphere`. -/
noncomputable def southernChart : AlgebraChart ℝ 2 southernHemisphere :=
  hemisphereChart northPole southernHemisphere hemiSet_northPole
/-- Simple `ℝ`-manifold structure on `northernHemisphere`. -/
noncomputable def northernSimple : SimpleAlgebraManifold ℝ 2 ω northernHemisphere :=
  SimpleAlgebraManifold.ofChart northernChart
/-- Simple `ℝ`-manifold structure on `southernHemisphere`. -/
noncomputable def southernSimple : SimpleAlgebraManifold ℝ 2 ω southernHemisphere :=
  SimpleAlgebraManifold.ofChart southernChart
/-- Non-convexity of the equatorial strip image: contains `p` and `-p` while omitting `0`. -/
theorem equatorialStrip_image_not_convex :
    ¬ Convex ℝ (northernChart.coord '' {m : northernHemisphere |
      (m : S2) ∈ (southernHemisphere : Set S2)}) := by
  intro hconv
  have heq : equatorPoint ∈ northernHemisphere ∧ equatorPoint ∈ southernHemisphere :=
    ⟨by simp [northernHemisphere, equatorPoint], by simp [southernHemisphere, equatorPoint]⟩
  have hneg : -equatorPoint ∈ northernHemisphere ∧ -equatorPoint ∈ southernHemisphere :=
    ⟨by simp [northernHemisphere, equatorPoint], by simp [southernHemisphere, equatorPoint]⟩
  let p := northernChart.coord ⟨equatorPoint, heq.1⟩
  let q := northernChart.coord ⟨-equatorPoint, hneg.1⟩
  have hqp : q = -p := by
    have hin1 : ⟪southPole.1, equatorPoint.1⟫ = 0 := by
      rw [show southPole.1 = -northPole.1 from rfl, inner_neg_left]
      simp [PiLp.inner_apply, northPole, equatorPoint, Fin.sum_univ_three]
    have hst : stereographic (norm_eq_of_mem_sphere southPole) (-equatorPoint) =
        -(stereographic (norm_eq_of_mem_sphere southPole) equatorPoint) := by
      ext1; simp [stereographic_apply, hin1]
    change planeLpEquiv (stereoOrthoEquiv southPole
        (stereographic (norm_eq_of_mem_sphere southPole) (-equatorPoint))) =
      -planeLpEquiv (stereoOrthoEquiv southPole
        (stereographic (norm_eq_of_mem_sphere southPole) equatorPoint))
    rw [hst, map_neg, map_neg]
  rcases (show (0 : Fin 2 → ℝ) ∈ northernChart.coord '' {m : northernHemisphere |
      (m : S2) ∈ (southernHemisphere : Set S2)} from
    (show (0 : Fin 2 → ℝ) = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q by
      rw [hqp, smul_neg, add_neg_cancel]) ▸
      hconv ⟨⟨equatorPoint, heq.1⟩, heq.2, rfl⟩ ⟨⟨-equatorPoint, hneg.1⟩, hneg.2, rfl⟩
        (by norm_num) (by norm_num) (by norm_num)) with ⟨m, hmS, hm0⟩
  have h0 : northernChart.coord ⟨northPole, northPole_mem_northern⟩ = 0 := by
    change planeLpEquiv (stereoOrthoEquiv southPole
      (stereographic (norm_eq_of_mem_sphere southPole) northPole)) = 0
    rw [show southPole = -northPole from rfl, stereographic_neg_apply northPole, map_zero, map_zero]
  have hmS' : (m : S2) ∈ (southernHemisphere : Set S2) := hmS
  have hm_eq : (m : S2) = northPole :=
    congrArg Subtype.val (northernChart.chart_coords_injective (hm0.trans h0.symm))
  have hnpS : northPole ∈ southernHemisphere := hm_eq ▸ hmS'
  have : (1 : ℝ) < 1 / 2 := by simpa [southernHemisphere, northPole] using hnpS
  norm_num at this
private theorem contDiffOn_hemisphereChart_trans {v₁ v₂ : S2} {U₁ U₂ : TopologicalSpace.Opens S2}
    (hU₁ : (U₁ : Set S2) = {x : S2 | ⟪v₁.1, x.1⟫ < 1 / 2})
    (hU₂ : (U₂ : Set S2) = {x : S2 | ⟪v₂.1, x.1⟫ < 1 / 2})
    (hne₁ : Nonempty U₁) (hne₂ : Nonempty U₂) :
    let e₁ := (hemisphereChart v₁ U₁ hU₁).liftOpenPartialHomeomorph hne₁ U₁.2
    let e₂ := (hemisphereChart v₂ U₂ hU₂).liftOpenPartialHomeomorph hne₂ U₂.2
    ContDiffOn ℝ ω (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).source := by
  intro e₁ e₂
  have H₁ := (planeLpEquiv.toContinuousLinearMap.comp
    (stereoOrthoEquiv v₂).toContinuousLinearMap).contDiff.comp_contDiffOn
    (contDiffOn_stereoToFun (n := ω) (v := v₂.1))
  have H₂ := contDiff_stereoInvFunAux (m := ω) (v := v₁.1) |>.comp
    ((ℝ ∙ v₁.1)ᗮ.subtypeL.contDiff.comp
      ((stereoOrthoEquiv v₁).symm.contDiff.comp planeLpEquiv.symm.contDiff))
  refine (H₁.comp H₂.contDiffOn (fun y hy => ?_)).congr (fun y hy => ?_)
  · have hy₁ : y ∈ (hemisphereChart v₁ U₁ hU₁).target := by simpa [e₁] using hy.1
    have hy₂ : e₁.symm y ∈ (U₂ : Set S2) := by simpa [e₂] using hy.2
    rw [AlgebraChart.liftOpenPartialHomeomorph_symm_apply _ hne₁ U₁.2 hy₁] at hy₂
    have hlt : ⟪v₂.1, stereoInvFunAux v₁.1
        ((stereoOrthoEquiv v₁).symm (planeLpEquiv.symm y)).1⟫ < 1 / 2 := by
      rw [hU₂] at hy₂; exact hy₂
    intro heq; rw [innerSL_apply_apply] at heq
    change ⟪v₂.1, stereoInvFunAux v₁.1
      ((stereoOrthoEquiv v₁).symm (planeLpEquiv.symm y)).1⟫ = 1 at heq; linarith
  · have hy₁ : y ∈ (hemisphereChart v₁ U₁ hU₁).target := by simpa [e₁] using hy.1
    have hy₂ : e₁.symm y ∈ (U₂ : Set S2) := by simpa [e₂] using hy.2
    have hsym := AlgebraChart.liftOpenPartialHomeomorph_symm_apply
      (hemisphereChart v₁ U₁ hU₁) hne₁ U₁.2 hy₁
    have hy₂' : (((hemisphereChart v₁ U₁ hU₁).invCoord ⟨y, hy₁⟩ : U₁) : S2) ∈ (U₂ : Set S2) :=
      hsym ▸ hy₂
    change e₂ (e₁.symm y) = _; rw [hsym]
    exact (AlgebraChart.liftOpenPartialHomeomorph_apply (hemisphereChart v₂ U₂ hU₂) hne₂ U₂.2
      (⟨((hemisphereChart v₁ U₁ hU₁).invCoord ⟨y, hy₁⟩ : U₁).1, hy₂'⟩ : U₂)).trans rfl
/-- Simple-manifold piece assignment on the two-hemisphere cover of `S2`. -/
noncomputable def spherePiece (U : TopologicalSpace.Opens S2)
    (hU : U ∈ ({northernHemisphere, southernHemisphere} : Set (TopologicalSpace.Opens S2))) :
    SimpleAlgebraManifold ℝ 2 ω U := by
  classical
  exact if h : U = northernHemisphere then h ▸ northernSimple
    else (by simpa [h] using hU : U = southernHemisphere) ▸ southernSimple
private theorem sphere_chart_eq {U : TopologicalSpace.Opens S2}
    (hU : U ∈ ({northernHemisphere, southernHemisphere} : Set (TopologicalSpace.Opens S2)))
    {c : AlgebraChart ℝ 2 U} (hc : c ∈ (spherePiece U hU).charts) :
    ∃ (v : S2) (hv : (U : Set S2) = {x : S2 | ⟪v.1, x.1⟫ < 1 / 2}),
      c = hemisphereChart v U hv := by
  rcases hU with rfl | rfl
  · exact ⟨southPole, hemiSet_southPole,
      by simpa [spherePiece, northernSimple, SimpleAlgebraManifold.ofChart, northernChart] using hc⟩
  · exact ⟨northPole, hemiSet_northPole, by simpa [spherePiece, northern_ne_southern.symm,
      southernSimple, SimpleAlgebraManifold.ofChart, southernChart] using hc⟩
/-- Two-hemisphere analytic `DiffAlgebraManifold ℝ 2 ω S2` (`Kleyn §5.1, Example`). -/
noncomputable def sphereDiffManifold : DiffAlgebraManifold ℝ 2 ω S2 where
  openCover := {northernHemisphere, southernHemisphere}
  sUnion_cover := by rw [Set.biUnion_pair]; exact hemispheres_cover
  piece := spherePiece
  overlap_compatible := by
    rintro U₁ hU₁ U₂ hU₂ hne₁ hne₂ c₁ c₂ hc₁ hc₂
    obtain ⟨v₁, hv₁, rfl⟩ := sphere_chart_eq hU₁ hc₁
    obtain ⟨v₂, hv₂, rfl⟩ := sphere_chart_eq hU₂ hc₂
    exact IsAlgebraDiffeomorphism.of_trans _ _ (contDiffOn_hemisphereChart_trans hv₁ hv₂ hne₁ hne₂)
      (by simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
        contDiffOn_hemisphereChart_trans hv₂ hv₁ hne₂ hne₁)
/-- Smooth (`C^∞`) differential manifold structure on `S2`. -/
noncomputable def sphereDiffManifoldSmooth : DiffAlgebraManifold ℝ 2 ∞ S2 :=
  sphereDiffManifold.of_le le_top
theorem sphere_isManifold_mathlib :
    @IsManifold ℝ _ (Fin 2 → ℝ) _ _ (Fin 2 → ℝ) _ 𝓘(ℝ, Fin 2 → ℝ) ω S2 _
      sphereDiffManifold.toChartedSpace ∧ IsManifold (𝓡 2) ω S2 ∧ IsManifold (𝓡 2) ∞ S2 :=
  ⟨sphereDiffManifold.isManifold, inferInstance, inferInstance⟩
end Papers.arxiv_2510_15925
