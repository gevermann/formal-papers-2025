/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import Papers.arxiv_2512_21098.LinearVariety

import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Matroids of Vector Subspaces, Linear Varieties, Slices, and Equational Duality

Formalization of Section 6 (`sec:matroidlinvar`, lines 997–1317) of Alexander Guterman and Andrey
Yurkov, *Linear varieties and matroids with applications to the Cullis' determinant*
(`arXiv:2512.21098`), built directly on `Submodule.realizedMatroid`, `Matrix.colMatroid`,
`AffineSubspace`, and the equational-representation and coordinate-projection API from
`Papers.arxiv_2512_21098.LinearVariety`.

The matroid $\mathbf{M}(V)$ of a vector subspace $V \subseteq \mathbb{F}^E$ is modeled directly
as `V.realizedMatroid`, the matroid $\mathbf{M}(\mathcal{K})$ of a linear variety
$\mathcal{K} \subseteq \mathbb{F}^E$ directly as `K.direction.realizedMatroid`, and the vector
matroid $\mathbf{M}[A]$ of a matrix $A \in \mathrm{M}_{m,E}(\mathbb{F})$ directly as
`A.colMatroid`.

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

* **Subspace & linear-variety matroids**:
  `realizedMatroid_rk_eq_finrank`, `realizedMatroid_rank_eq_finrank`,
  `dual_realizedMatroid_rank_eq_affineCodim`.
* **Coordinate surjectivity & independence**:
  `surjective_coordProj_subtype_iff_realizedMatroid_indep`,
  `realizedMatroid_indep_iff_forall_exists_eqOn`.
* **Coordinate-projection lifting**:
  `realizedMatroidMapCoordProjIso`,
  `realizedMatroidMapCoordProjIso_toEquiv_val`,
  `realizedMatroidMapCoordProjIso_image`,
  `realizedMatroid_map_coordProj_rk`.
* **Coordinate vanishing & contraction**:
  `coordVanishing`, `coordVanishing_def`, `mem_coordVanishing_iff`,
  `coordVanishing_le`, `coordVanishing_realizedMatroid_rk_add`,
  `coordVanishing_realizedMatroid_rk`,
  `coordVanishing_realizedMatroid_delete`, `finrank_coordVanishing_add`,
  `finrank_coordVanishing_compl_add`, `finrank_coordVanishing_compl`.
* **Coordinate slices & section-projection isomorphism**:
  `coordSlice`, `coordSlice_def`,
  `mem_coordSlice_iff`, `coordSlice_nonempty`,
  `direction_coordSlice`, `coordSlice_zero_eq`,
  `direction_coordSlice_eq_span`, `nonempty_inf_coordSlice`,
  `direction_inf_coordSlice_of_nonempty`, `direction_inf_coordSlice`,
  `realizedMatroid_inf_coordSlice_delete`,
  `realizedMatroidMapCoordProjSliceIso`,
  `realizedMatroidMapCoordProjSliceIso_toEquiv_val`,
  `realizedMatroidMapCoordProjSliceIso_image`,
  `realizedMatroidMapCoordProjSliceIso_image_of_disjoint`.
* **Equational-representation matroid duality**:
  `colMatroid_rk_add_realizedMatroid_rank`, `colMatroid_eq_dual_realizedMatroid`,
  `realizedMatroid_eq_dual_colMatroid`, `colMatroid_eq_of_solAffineSubspace_eq`.
* **Reduced equational representations & cobasis exchange**:
  `IsReducedForCobasis`, `isReducedForCobasis_def`,
  `isReducedForCobasis_iff`, `IsReducedForCobasis.existsUnique_nonzero_mem`,
  `IsReducedForCobasis.isBase_colMatroid`,
  `IsReducedForCobasis.isCobase_realizedMatroid`,
  `IsReducedForCobasis.isBase_insert_sdiff_colMatroid`,
  `IsReducedForCobasis.isCobase_insert_sdiff`,
  `IsReducedForCobasis.isCobase_symmDiff_of_ne`,
  `alsReducedBNonzeroExchange_symmDiff_counterexample`,
  `exists_isReducedForCobasis_solAffineSubspace`.

## Source correspondence

`LinearSpacesCullistoArXiV.tex`, Section `\label{sec:matroidlinvar}`
(lines 997–1317):
* Definition `\label{def:matSubspace}` (line 1001): `Submodule.realizedMatroid`,
  `realizedMatroid_rk_eq_finrank`.
* Definition `\label{def:matLinVar}` / `\label{def:MatroidMK}` (line 1009) & Corollary
  `\label{cor:matLinVarDim}` (line 1012): `realizedMatroid_rank_eq_finrank`,
  `dual_realizedMatroid_rank_eq_affineCodim`.
* Lemma `\label{lem:IndepEveryValVectors}` (line 1015):
  `surjective_coordProj_subtype_iff_realizedMatroid_indep`.
* Corollary `\label{cor:IndepEveryVal}` (line 1029):
  `realizedMatroid_indep_iff_forall_exists_eqOn`.
* Lemma `\label{lem:ALSLifting}` (lines 1035–1041):
  `realizedMatroid_map_coordProj_rk`,
  `realizedMatroidMapCoordProjIso`,
  `realizedMatroidMapCoordProjIso_toEquiv_val`,
  `realizedMatroidMapCoordProjIso_image`.
* Coordinate vanishing definition (line 1060): `coordVanishing`.
* Lemma `\label{lem:VectorEmbeddingMatroid}` (lines 1064–1072):
  `coordVanishing_realizedMatroid_rk_add`,
  `coordVanishing_realizedMatroid_rk`,
  `coordVanishing_realizedMatroid_delete` (generalized to arbitrary `X : Set E`).
* Corollary `\label{cor:DimEmbRank}` (line 1109):
  `finrank_coordVanishing_compl_add`, `finrank_coordVanishing_compl`.
* Definition `\label{def:Slice}` (line 1114) & Corollary `\label{cor:SliceInZero}` (line 1127):
  `coordSlice`, `coordSlice_nonempty`,
  `direction_coordSlice`, `coordSlice_zero_eq`,
  `direction_coordSlice_eq_span`.
* Lemma `\label{lem:SliceBelong}` (lines 1131–1133):
  `nonempty_inf_coordSlice`, `direction_inf_coordSlice`.
* Lemma `\label{lem:LinVarSec}` (lines 1144–1146):
  `realizedMatroid_inf_coordSlice_delete`.
* Lemma `\label{lem:LinVarSecProj}` (lines 1166–1169):
  `realizedMatroidMapCoordProjSliceIso`,
  `realizedMatroidMapCoordProjSliceIso_toEquiv_val`,
  `realizedMatroidMapCoordProjSliceIso_image`.
* Lemma `\label{lem:IdepMatroidCorr}` (lines 1226–1234):
  `colMatroid_rk_add_realizedMatroid_rank`, `colMatroid_eq_dual_realizedMatroid`.
* Corollary `\label{cor:MatMatDualToIndepMat}` (line 1274):
  `realizedMatroid_eq_dual_colMatroid`.
* Corollary `\label{cor:EqEqRepImplyEqMat}` (line 1277):
  `colMatroid_eq_of_solAffineSubspace_eq`.
* Reduced equational representation definition (line 1284): `IsReducedForCobasis`,
  `IsReducedForCobasis.isBase_colMatroid`,
  `IsReducedForCobasis.isCobase_realizedMatroid`.
* Lemma `\label{lem:ReducedERExists}` (line 1287):
  `exists_isReducedForCobasis_solAffineSubspace` (also holding for `K = ⊤`).
* Lemma `\label{lem:ALSReducedBNonzeroExchange}` (lines 1303–1305, repaired):
  `IsReducedForCobasis.isCobase_insert_sdiff`,
  `IsReducedForCobasis.isCobase_symmDiff_of_ne`, and refutation
  `alsReducedBNonzeroExchange_symmDiff_counterexample`.

## Formalization Notes

* **Typographical notes (`arXiv:2512.21098`, Section 6)**:
  Line 1226 writes $\mathbf b \in \F^n$ rather than $\mathbf b \in \F^m$ for
  $A \in \M_{m\,E}(\F)$; line 1284 says "$B^* \subseteq E$ be a cobasis of $\m[A]$" where
  "basis of $\m[A]$" (equivalently cobasis of $\m(\K)$) is intended; and lines 1131–1137
  require finiteness of the coordinate index set (or of $I$) for the surjectivity equivalence
  in `\label{lem:IndepEveryValVectors}` and `\label{cor:IndepEveryVal}`.
* **Statement discrepancy in Lemma `\label{lem:ALSReducedBNonzeroExchange}` (`arXiv:2512.21098`,
  lines 1303–1305)**:
  The statement asserts that if $A$ is reduced with respect to $B^*$, $e_{\mathrm{old}} \in B^*$
  is the unique element with $A_{i\,e_{\mathrm{old}}} \neq 0$, and $A_{i\,e_{\mathrm{new}}} \neq 0$,
  then $B^* \triangle \{e_{\mathrm{old}}, e_{\mathrm{new}}\}$ is a cobasis of $\m(\K)$. When
  $e_{\mathrm{new}} = e_{\mathrm{old}}$ (which always satisfies $A_{i\,e_{\mathrm{new}}} \neq 0$),
  $B^* \triangle \{e_{\mathrm{old}}, e_{\mathrm{old}}\} = B^* \setminus \{e_{\mathrm{old}}\}$ has
  strictly smaller cardinality and is not a cobasis
  (`alsReducedBNonzeroExchange_symmDiff_counterexample`).
  The unconditional single-element exchange `insert e_new (B \ {e_old})` holds without
  restriction (`IsReducedForCobasis.isCobase_insert_sdiff`), and the symmetric-difference
  form holds under the additional hypothesis `e_new ≠ e_old` via
  `IsReducedForCobasis.isCobase_symmDiff_of_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open AffineSubspace Matrix Submodule
open scoped Affine Matrix Matroid

/-! ### 1. Subspace and Linear-Variety Matroids -/


/-- For a finite coordinate index type `E`, the matroid rank `V.realizedMatroid.rk X` equals the
dimension of the span of the restricted coordinate functionals `LinearMap.proj i ∘ V.subtype`
for `i ∈ X`. -/
theorem realizedMatroid_rk_eq_finrank {F E : Type*} [Field F] [Finite E]
    (V : Submodule F (E → F)) (X : Set E) :
    V.realizedMatroid.rk X =
      Module.finrank F
        ↥(Submodule.span F ((fun i ↦ (LinearMap.proj (R := F) i).comp V.subtype) '' X)) := by
  have h := Matroid.vectorMatroid_rk_eq_finrank F
    (fun e ↦ (LinearMap.proj (R := F) e).comp V.subtype) Set.univ X
  rw [Set.inter_univ, ← realizedMatroid_def] at h
  exact h



/-- For a finite coordinate index type `E`, the rank of `K.direction.realizedMatroid` equals
`Module.finrank F K.direction`. -/
theorem realizedMatroid_rank_eq_finrank {F E : Type*} [Field F] [Finite E]
    (K : AffineSubspace F (E → F)) :
    K.direction.realizedMatroid.rank = Module.finrank F K.direction :=
  Submodule.realizedMatroid_rank_eq_finrank K.direction

/-- For a finite coordinate index type `E`, the rank of the dual matroid
`(K.direction.realizedMatroid)✶` equals `affineCodim K`. -/
theorem dual_realizedMatroid_rank_eq_affineCodim {F E : Type*} [Field F] [Finite E]
    (K : AffineSubspace F (E → F)) :
    (K.direction.realizedMatroid)✶.rank = affineCodim K := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have h1 := K.direction.realizedMatroid.rank_add_dual_rank
  have h2 := finrank_direction_add_affineCodim K
  rw [Submodule.realizedMatroid_rank_eq_finrank K.direction, Submodule.realizedMatroid_ground,
    Set.ncard_univ, Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card (R := F)] at h1
  omega


/-! ### 2. Independence via Coordinate Surjectivity -/


/-- A finite subset `X : Set E` is independent in `V.realizedMatroid` if and only if the
coordinate projection `(linearCoordProj F ((↑) : X → E)).comp V.subtype : V →ₗ[F] (X → F)` is
surjective. -/
theorem surjective_coordProj_subtype_iff_realizedMatroid_indep {F E : Type*} [Field F]
    (V : Submodule F (E → F)) (X : Set E) [Finite X] :
    Function.Surjective ((linearCoordProj F ((↑) : X → E)).comp V.subtype) ↔
      V.realizedMatroid.Indep X := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let T : V →ₗ[F] (X → F) := (linearCoordProj F ((↑) : X → E)).comp V.subtype
  let b : Module.Basis X F (Module.Dual F (X → F)) := (Pi.basisFun F X).dualBasis
  have hb : ∀ i : X, T.dualMap (b i) = (LinearMap.proj (R := F) (i : E)).comp V.subtype := by
    intro i
    refine LinearMap.ext fun v ↦ ?_
    have hbi : b i = LinearMap.proj i := by
      have h := coe_dualBasis_piBasisFun F (E := X)
      exact congrFun h i
    rw [LinearMap.dualMap_apply, hbi, LinearMap.proj_apply]
    rfl
  rw [← LinearMap.dualMap_injective_iff, realizedMatroid_indep_iff]
  refine ⟨fun hinj ↦ ?_, fun hli ↦ ?_⟩
  · have hcomp : (fun i : X ↦ (LinearMap.proj (R := F) (i : E)).comp V.subtype) =
        T.dualMap ∘ b := funext fun i ↦ (hb i).symm
    rw [hcomp]
    exact b.linearIndependent.map' T.dualMap (LinearMap.ker_eq_bot.mpr hinj)
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    have hsum : ∑ i : X, b.repr φ i • T.dualMap (b i) = 0 := by
      calc
        ∑ i : X, b.repr φ i • T.dualMap (b i)
            = T.dualMap (∑ i : X, b.repr φ i • b i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (map_smul T.dualMap _ _).symm
        _ = T.dualMap φ := by rw [b.sum_repr φ]
        _ = 0 := hφ
    simp_rw [hb] at hsum
    have hcoeff := Fintype.linearIndependent_iff.mp hli (b.repr φ) hsum
    rw [← b.sum_repr φ]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff i, zero_smul]



/-- For a nonempty affine subspace `K` of `E → F` and a finite subset `X : Set E`, `X` is
independent in `K.direction.realizedMatroid` if and only if every assignment `c : X → F` extends
to some vector `x ∈ K`. -/
theorem realizedMatroid_indep_iff_forall_exists_eqOn {F E : Type*} [Field F]
    {K : AffineSubspace F (E → F)} (hne : (K : Set (E → F)).Nonempty)
    (X : Set E) [Finite X] :
    K.direction.realizedMatroid.Indep X ↔ ∀ c : X → F, ∃ x ∈ K, ∀ i : X, x i = c i := by
  obtain ⟨s, hs⟩ := hne
  rw [← surjective_coordProj_subtype_iff_realizedMatroid_indep (K.direction) X]
  refine ⟨fun hsurj c ↦ ?_, fun hall c ↦ ?_⟩
  · obtain ⟨⟨v, hv⟩, hvc⟩ := hsurj (fun i : X ↦ c i - s i.1)
    refine ⟨v + s, AffineSubspace.vadd_mem_of_mem_direction hv hs, fun i ↦ ?_⟩
    have hi := congrFun hvc i
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, linearCoordProj_apply,
      Pi.add_apply] at hi ⊢
    rw [hi, sub_add_cancel]
  · obtain ⟨x, hx, hxc⟩ := hall (fun i : X ↦ c i + s i.1)
    refine ⟨⟨x - s, AffineSubspace.vsub_mem_direction hx hs⟩, funext fun i ↦ ?_⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, linearCoordProj_apply,
      Pi.sub_apply, hxc i, add_sub_cancel_right]


/-! ### 3. Coordinate-Projection Lifting -/


private lemma realizedMatroid_map_coordProj_indep_iff {F E₁ E₂ : Type*} [Field F]
    (V : Submodule F (E₁ → F)) {f : E₂ → E₁} (hf : Function.Injective f) (I : Set E₂) :
    (V.map (linearCoordProj F f)).realizedMatroid.Indep I ↔
      V.realizedMatroid.Indep (f '' I) := by
  let V' := V.map (linearCoordProj F f)
  let φ : V →ₗ[F] V' :=
    { toFun := fun v ↦ ⟨linearCoordProj F f v.1, Submodule.mem_map_of_mem v.2⟩
      map_add' := fun u v ↦ Subtype.ext ((linearCoordProj F f).map_add u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext ((linearCoordProj F f).map_smul c v.1) }
  have hφ : Function.Surjective φ := by
    rintro ⟨y, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  have hinj : Function.Injective φ.dualMap := LinearMap.dualMap_injective_of_surjective hφ
  have hdual : ∀ i : E₂,
      φ.dualMap ((LinearMap.proj (R := F) i).comp V'.subtype) =
        (LinearMap.proj (R := F) (f i)).comp V.subtype := fun i ↦
    LinearMap.ext fun _ ↦ rfl
  rw [realizedMatroid_indep_iff, realizedMatroid_indep_iff,
    ← LinearMap.linearIndependent_iff φ.dualMap (LinearMap.ker_eq_bot.mpr hinj)]
  let g : I ≃ (f '' I : Set E₁) :=
    { toFun := fun i ↦ ⟨f i.1, i.1, i.2, rfl⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun i ↦ Subtype.ext (hf (i.2 |> fun hi ↦
        (⟨f i.1, i.1, hi, rfl⟩ : f '' I).2.choose_spec.2))
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2 }
  have hcomp :
      (fun i : I ↦ φ.dualMap ((LinearMap.proj (R := F) (i : E₂)).comp V'.subtype)) =
        (fun y : (f '' I : Set E₁) ↦ (LinearMap.proj (R := F) (y : E₁)).comp V.subtype) ∘ g :=
    funext fun i ↦ hdual i.1
  change LinearIndependent F
      (fun i : I ↦ φ.dualMap ((LinearMap.proj (R := F) (i : E₂)).comp V'.subtype)) ↔
    LinearIndependent F
      (fun y : (f '' I : Set E₁) ↦ (LinearMap.proj (R := F) (y : E₁)).comp V.subtype)
  rw [hcomp, linearIndependent_equiv g]



/-- For an injective coordinate map `f : E₂ → E₁`, `f` induces a bundled matroid isomorphism from
`(K.map (affineCoordProj F f)).direction.realizedMatroid` to the restriction
`K.direction.realizedMatroid ↾ Set.range f`. -/
noncomputable def realizedMatroidMapCoordProjIso {F E₁ E₂ : Type*} [Field F]
    (K : AffineSubspace F (E₁ → F)) {f : E₂ → E₁} (hf : Function.Injective f) :
    (K.map (affineCoordProj F f)).direction.realizedMatroid.Iso
      (K.direction.realizedMatroid ↾ Set.range f) :=
  let g : (K.map (affineCoordProj F f)).direction.realizedMatroid.E ≃
      (K.direction.realizedMatroid ↾ Set.range f).E :=
    { toFun := fun x ↦ ⟨f x.1, Set.mem_range_self x.1⟩
      invFun := fun y ↦ ⟨y.2.choose, Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (hf (Set.mem_range_self x.1).choose_spec)
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec }
  Matroid.Iso.ofForallIndep g fun I ↦ by
    have himg : ((↑) '' (g '' I) : Set E₁) = f '' ((↑) '' I) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨g a, ⟨a, ha, rfl⟩, rfl⟩
    have hiff : ∀ S : Set E₂,
        (K.map (affineCoordProj F f)).direction.realizedMatroid.Indep S ↔
          (K.direction.realizedMatroid ↾ Set.range f).Indep (f '' S) := by
      intro S
      rw [Matroid.restrict_indep_iff,
        and_iff_left (Set.image_mono (Set.subset_univ S) |>.trans (Set.image_subset_range f _)),
        AffineSubspace.map_direction, affineCoordProj_linear,
        realizedMatroid_map_coordProj_indep_iff K.direction hf S]
    rw [himg, hiff ((↑) '' I)]

/-- The underlying equivalence of `realizedMatroidMapCoordProjIso` acts as `f`. -/
theorem realizedMatroidMapCoordProjIso_toEquiv_val {F E₁ E₂ : Type*} [Field F]
    (K : AffineSubspace F (E₁ → F)) {f : E₂ → E₁} (hf : Function.Injective f)
    (x : (K.map (affineCoordProj F f)).direction.realizedMatroid.E) :
    ((realizedMatroidMapCoordProjIso K hf).toEquiv x : E₁) = f x.1 :=
  rfl

/-- `realizedMatroidMapCoordProjIso` maps every subset `X : Set E₂` to `f '' X`. -/
@[simp]
theorem realizedMatroidMapCoordProjIso_image {F E₁ E₂ : Type*} [Field F]
    (K : AffineSubspace F (E₁ → F)) {f : E₂ → E₁} (hf : Function.Injective f) (X : Set E₂) :
    (realizedMatroidMapCoordProjIso K hf).image X = f '' X := by
  rw [Matroid.Iso.image_def]
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨a, _⟩, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨⟨a, Set.mem_univ a⟩, ha, rfl⟩, rfl⟩

/-- For an injective coordinate map `f : E₂ → E₁`, the rank of `X` in
`(K.map (affineCoordProj F f)).direction.realizedMatroid` equals the rank of `f '' X` in
`K.direction.realizedMatroid`. -/
theorem realizedMatroid_map_coordProj_rk {F E₁ E₂ : Type*} [Field F]
    (K : AffineSubspace F (E₁ → F)) {f : E₂ → E₁} (hf : Function.Injective f) (X : Set E₂) :
    (K.map (affineCoordProj F f)).direction.realizedMatroid.rk X =
      K.direction.realizedMatroid.rk (f '' X) := by
  have h1 := ((realizedMatroidMapCoordProjIso K hf).rk_image (Set.subset_univ X)).symm
  rw [realizedMatroidMapCoordProjIso_image,
    Matroid.restrict_rk_eq _ (Set.image_subset_range f X)] at h1
  exact h1


/-! ### 4. Coordinate Vanishing Subspaces and Contraction -/


/-- The subspace `V_S = {x ∈ V | ∀ i ∈ S, x i = 0}` of vectors in `V` vanishing on `S`. -/
def coordVanishing {F E : Type*} [Semiring F] (V : Submodule F (E → F)) (S : Set E) :
    Submodule F (E → F) where
  carrier := {x ∈ V | ∀ i ∈ S, x i = 0}
  add_mem' hx hy := ⟨V.add_mem hx.1 hy.1, fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
  zero_mem' := ⟨V.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c x hx := ⟨V.smul_mem c hx.1, fun i hi ↦ by simp [hx.2 i hi]⟩

/-- Definitional unfolding of `coordVanishing`. -/
theorem coordVanishing_def {F E : Type*} [Semiring F] (V : Submodule F (E → F)) (S : Set E) :
    coordVanishing V S =
      { carrier := {x ∈ V | ∀ i ∈ S, x i = 0}
        add_mem' := fun hx hy ↦ ⟨V.add_mem hx.1 hy.1, fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
        zero_mem' := ⟨V.zero_mem, fun _ _ ↦ rfl⟩
        smul_mem' := fun c x hx ↦ ⟨V.smul_mem c hx.1, fun i hi ↦ by simp [hx.2 i hi]⟩ } :=
  rfl

/-- Membership characterization of `coordVanishing`. -/
@[simp, grind =]
theorem mem_coordVanishing_iff {F E : Type*} [Semiring F] (V : Submodule F (E → F))
    (S : Set E) (x : E → F) :
    x ∈ coordVanishing V S ↔ x ∈ V ∧ ∀ i ∈ S, x i = 0 :=
  Iff.rfl

/-- `coordVanishing V S` is contained in `V`. -/
theorem coordVanishing_le {F E : Type*} [Semiring F] (V : Submodule F (E → F)) (S : Set E) :
    coordVanishing V S ≤ V :=
  fun _ hx ↦ hx.1

/-- Subtraction-free rank identity for coordinate vanishing on finite coordinate spaces
(holding unconditionally for all `X : Set E`, in particular `X ⊆ Set.univ \ E₂`):
`(coordVanishing V E₂).realizedMatroid.rk X + V.realizedMatroid.rk E₂ =
V.realizedMatroid.rk (X ∪ E₂)`. -/
theorem coordVanishing_realizedMatroid_rk_add {F E : Type*} [Field F] [Finite E]
    (V : Submodule F (E → F)) (E₂ X : Set E) :
    (coordVanishing V E₂).realizedMatroid.rk X + V.realizedMatroid.rk E₂ =
      V.realizedMatroid.rk (X ∪ E₂) := by
  let V₀ := coordVanishing V E₂
  let v : E → Module.Dual F V := fun i ↦ (LinearMap.proj (R := F) i).comp V.subtype
  let w : E → Module.Dual F V₀ := fun i ↦ (LinearMap.proj (R := F) i).comp V₀.subtype
  let ι : V₀ →ₗ[F] V := Submodule.inclusion (coordVanishing_le V E₂)
  have hdual : ∀ i : E, ι.dualMap (v i) = w i := fun _ ↦ LinearMap.ext fun _ ↦ rfl
  let S : Submodule F (Module.Dual F V) := Submodule.span F (v '' E₂)
  let T : Submodule F (Module.Dual F V) := Submodule.span F (v '' (X ∪ E₂))
  have hST : S ≤ T := Submodule.span_mono (Set.image_mono Set.subset_union_right)
  have hrange_ι : LinearMap.range ι = S.dualCoannihilator := by
    ext ⟨x, hxV⟩
    rw [LinearMap.mem_range, Submodule.mem_dualCoannihilator]
    refine ⟨?_, fun hxS ↦ ?_⟩
    · rintro ⟨⟨y, hy₀⟩, hy⟩ φ hφ
      have hsub : (⟨x, hxV⟩ : V) = ⟨y, coordVanishing_le V E₂ hy₀⟩ := hy.symm
      rw [hsub]
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
        (fun _ _ _ h1 ↦ by simp [h1]) hφ
      rintro _ ⟨i, hiE₂, rfl⟩
      exact ((mem_coordVanishing_iff V E₂ y).mp hy₀).2 i hiE₂
    · have hx₀ : x ∈ V₀ := (mem_coordVanishing_iff V E₂ x).mpr
        ⟨hxV, fun i hiE₂ ↦ hxS (v i) (Submodule.subset_span (Set.mem_image_of_mem v hiE₂))⟩
      exact ⟨⟨x, hx₀⟩, rfl⟩
  have hker_dual : LinearMap.ker ι.dualMap = S := by
    rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, hrange_ι,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  let f : T →ₗ[F] Module.Dual F V₀ := ι.dualMap.domRestrict T
  have hrange_f : LinearMap.range f = Submodule.span F (w '' X) := by
    have hvan : ∀ i ∈ E₂, w i = 0 := fun i hiE₂ ↦ LinearMap.ext fun ⟨y, hy⟩ ↦
      ((mem_coordVanishing_iff V E₂ y).mp hy).2 i hiE₂
    have hmap : T.map ι.dualMap = Submodule.span F (w '' (X ∪ E₂)) := by
      rw [LinearMap.map_span, ← Set.image_comp]
      rfl
    have hspan_w : Submodule.span F (w '' (X ∪ E₂)) = Submodule.span F (w '' X) := by
      rw [Set.image_union, Submodule.span_union, sup_eq_left]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hiE₂, rfl⟩
      simp [hvan i hiE₂]
    have hrf : LinearMap.range f = T.map ι.dualMap := by
      ext ψ
      simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists, f]
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩⟩
    rw [hrf, hmap, hspan_w]
  have hker_f : Module.finrank F (LinearMap.ker f) = Module.finrank F S := by
    have hsub : Submodule.map T.subtype (LinearMap.ker f) = S := by
      ext φ
      simp only [Submodule.mem_map, LinearMap.mem_ker, Subtype.exists, Submodule.coe_subtype,
        exists_and_right, exists_eq_right, f]
      refine ⟨fun ⟨_, hker⟩ ↦ ?_, fun hφS ↦ ⟨hST hφS, ?_⟩⟩
      · rw [← hker_dual, LinearMap.mem_ker]
        exact hker
      · change ι.dualMap φ = 0
        rw [← LinearMap.mem_ker, hker_dual]
        exact hφS
    rw [← hsub]
    exact (Submodule.equivMapOfInjective T.subtype T.injective_subtype (LinearMap.ker f)).finrank_eq
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_f, hker_f] at hdim
  rw [realizedMatroid_rk_eq_finrank V₀ X, realizedMatroid_rk_eq_finrank V E₂,
    realizedMatroid_rk_eq_finrank V (X ∪ E₂)]
  exact hdim

/-- Rank formula for coordinate vanishing on finite coordinate spaces:
`(coordVanishing V E₂).realizedMatroid.rk X =
V.realizedMatroid.rk (X ∪ E₂) - V.realizedMatroid.rk E₂`. -/
theorem coordVanishing_realizedMatroid_rk {F E : Type*} [Field F] [Finite E]
    (V : Submodule F (E → F)) (E₂ X : Set E) :
    (coordVanishing V E₂).realizedMatroid.rk X =
      V.realizedMatroid.rk (X ∪ E₂) - V.realizedMatroid.rk E₂ := by
  have h := coordVanishing_realizedMatroid_rk_add V E₂ X
  omega

/-- Deleting `E₂` from `(coordVanishing V E₂).realizedMatroid` equals contracting `E₂` in
`V.realizedMatroid`. -/
theorem coordVanishing_realizedMatroid_delete {F E : Type*} [Field F] [Finite E]
    (V : Submodule F (E → F)) (E₂ : Set E) :
    (coordVanishing V E₂).realizedMatroid ＼ E₂ = V.realizedMatroid ／ E₂ := by
  refine Matroid.ext_indep rfl fun I hI ↦ ?_
  rw [Matroid.delete_ground, realizedMatroid_ground] at hI
  have hIfin : I.Finite := Set.toFinite I
  have hE₁ : ((coordVanishing V E₂).realizedMatroid ＼ E₂).Finite := ⟨Set.toFinite _⟩
  have hE₂ : (V.realizedMatroid ／ E₂).Finite := ⟨Set.toFinite _⟩
  have hI₁ : I ⊆ ((coordVanishing V E₂).realizedMatroid ＼ E₂).E := hI
  have hI₂ : I ⊆ (V.realizedMatroid ／ E₂).E := hI
  rw [← Matroid.nullity_eq_zero_iff_indep hI₁ hIfin,
    ← Matroid.nullity_eq_zero_iff_indep hI₂ hIfin,
    Matroid.nullity_def, Matroid.nullity_def,
    Set.inter_eq_self_of_subset_left hI₁, Set.inter_eq_self_of_subset_left hI₂]
  have hrk₁ : ((coordVanishing V E₂).realizedMatroid ＼ E₂).rk I =
      (coordVanishing V E₂).realizedMatroid.rk (I \ E₂) := Matroid.delete_rk_eq _ _ _
  have hdj : Disjoint I E₂ := Set.disjoint_sdiff_left.mono_left hI
  have hrk₂ : (V.realizedMatroid ／ E₂).rk I + V.realizedMatroid.rk E₂ =
      V.realizedMatroid.rk (I ∪ E₂) := Matroid.contract_rk_add_rk_eq _ _ _
  have hrk₃ := coordVanishing_realizedMatroid_rk_add V E₂ I
  rw [hdj.sdiff_eq_left] at hrk₁
  have hrk_eq : ((coordVanishing V E₂).realizedMatroid ＼ E₂).rk I =
      (V.realizedMatroid ／ E₂).rk I := by omega
  rw [hrk_eq]

/-- Subtraction-free dimension formula for `coordVanishing V S`:
`Module.finrank F (coordVanishing V S) + V.realizedMatroid.rk S = V.realizedMatroid.rank`. -/
theorem finrank_coordVanishing_add {F E : Type*} [Field F] [Finite E]
    (V : Submodule F (E → F)) (S : Set E) :
    Module.finrank F (coordVanishing V S) + V.realizedMatroid.rk S = V.realizedMatroid.rank := by
  have h := coordVanishing_realizedMatroid_rk_add V S Set.univ
  rw [Set.univ_union] at h
  have h1 : (coordVanishing V S).realizedMatroid.rk Set.univ =
      Module.finrank F (coordVanishing V S) := by
    rw [← (coordVanishing V S).realizedMatroid_ground, Matroid.rk_ground,
      _root_.Submodule.realizedMatroid_rank_eq_finrank]
  have h2 : V.realizedMatroid.rk Set.univ = V.realizedMatroid.rank := by
    rw [← V.realizedMatroid_ground, Matroid.rk_ground]
  rw [h1, h2] at h
  exact h

/-- Subtraction-free dimension formula for `coordVanishing V (Set.univ \ X)`:
`Module.finrank F (coordVanishing V (Set.univ \ X)) + V.realizedMatroid.rk (Set.univ \ X) =
V.realizedMatroid.rank`. -/
theorem finrank_coordVanishing_compl_add {F E : Type*} [Field F] [Finite E]
    (V : Submodule F (E → F)) (X : Set E) :
    Module.finrank F (coordVanishing V (Set.univ \ X)) + V.realizedMatroid.rk (Set.univ \ X) =
      V.realizedMatroid.rank :=
  finrank_coordVanishing_add V (Set.univ \ X)

/-- Dimension formula for `coordVanishing V (Set.univ \ X)`:
`Module.finrank F (coordVanishing V (Set.univ \ X)) =
V.realizedMatroid.rank - V.realizedMatroid.rk (Set.univ \ X)`. -/
theorem finrank_coordVanishing_compl {F E : Type*} [Field F] [Finite E]
    (V : Submodule F (E → F)) (X : Set E) :
    Module.finrank F (coordVanishing V (Set.univ \ X)) =
      V.realizedMatroid.rank - V.realizedMatroid.rk (Set.univ \ X) := by
  have h := finrank_coordVanishing_compl_add V X
  omega


/-! ### 5. Coordinate Slices and Section-Projection Isomorphism -/


section SliceBasic

/-- The coordinate slice `U(x_i = c_i | i ∈ S)` in `E → F`, consisting of all vectors agreeing
with `c` on `S`. -/
def coordSlice {F E : Type*} [Ring F] (S : Set E) (c : S → F) : AffineSubspace F (E → F) where
  carrier := {x | ∀ i : S, x i = c i}
  smul_vsub_vadd_mem' a p₁ p₂ p₃ hp₁ hp₂ hp₃ i := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply] at hp₁ hp₂ hp₃ ⊢
    rw [hp₁ i, hp₂ i, hp₃ i, sub_self, mul_zero, zero_add]

/-- Definitional unfolding of `coordSlice`. -/
theorem coordSlice_def {F E : Type*} [Ring F] (S : Set E) (c : S → F) :
    coordSlice S c =
      { carrier := {x | ∀ i : S, x i = c i}
        smul_vsub_vadd_mem' := fun a p₁ p₂ p₃ hp₁ hp₂ hp₃ i ↦ by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Pi.sub_apply] at hp₁ hp₂ hp₃ ⊢
          rw [hp₁ i, hp₂ i, hp₃ i, sub_self, mul_zero, zero_add] } :=
  rfl

/-- Membership characterization of `coordSlice`. -/
@[simp, grind =]
theorem mem_coordSlice_iff {F E : Type*} [Ring F] (S : Set E) (c : S → F) (x : E → F) :
    x ∈ coordSlice S c ↔ ∀ i : S, x i = c i :=
  Iff.rfl

/-- Every coordinate slice `coordSlice S c` is nonempty. -/
theorem coordSlice_nonempty {F E : Type*} [Ring F] (S : Set E) (c : S → F) :
    (coordSlice S c : Set (E → F)).Nonempty := by
  classical
  exact ⟨fun i ↦ if hi : i ∈ S then c ⟨i, hi⟩ else 0, fun i ↦ by simp [i.2]⟩

/-- The direction subspace of `coordSlice S c` is `coordVanishing (⊤ : Submodule F (E → F)) S`. -/
theorem direction_coordSlice {F E : Type*} [Ring F] (S : Set E) (c : S → F) :
    (coordSlice S c).direction = coordVanishing (⊤ : Submodule F (E → F)) S := by
  obtain ⟨p, hp⟩ := coordSlice_nonempty S c
  ext v
  rw [← vadd_mem_iff_mem_direction v hp, vadd_eq_add, mem_coordSlice_iff,
    mem_coordVanishing_iff, and_iff_right Submodule.mem_top]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have := h ⟨i, hi⟩
    rw [Pi.add_apply, (mem_coordSlice_iff S c p).mp hp ⟨i, hi⟩, add_eq_right] at this
    exact this
  · rw [Pi.add_apply, h i.1 i.2, zero_add, (mem_coordSlice_iff S c p).mp hp i]

/-- The zero coordinate slice `coordSlice S 0` coincides with the submodule
`coordVanishing (⊤ : Submodule F (E → F)) S` viewed as an affine subspace. -/
theorem coordSlice_zero_eq {F E : Type*} [Ring F] (S : Set E) :
    coordSlice S (0 : S → F) =
      ((coordVanishing (⊤ : Submodule F (E → F)) S : Submodule F (E → F)) :
        AffineSubspace F (E → F)) := by
  ext x
  simp only [mem_coordSlice_iff, Pi.zero_apply, Submodule.mem_toAffineSubspace,
    mem_coordVanishing_iff, Submodule.mem_top, true_and, Subtype.forall]

/-- On a finite coordinate index type `E`, the direction of `coordSlice S c` equals the span of
the standard basis vectors indexed by `Set.univ \ S`. -/
theorem direction_coordSlice_eq_span {F E : Type*} [Ring F] [Finite E] [DecidableEq E]
    (S : Set E) (c : S → F) :
    (coordSlice S c).direction =
      Submodule.span F ((fun i : E ↦ Pi.single i (1 : F)) '' (Set.univ \ S)) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  rw [direction_coordSlice]
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [mem_coordVanishing_iff] at hv
    have hv_sum : v = ∑ i ∈ Finset.univ.filter (fun i : E ↦ i ∉ S),
        v i • Pi.single i (1 : F) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hj : j ∈ S
      · rw [hv.2 j hj]
        symm
        exact Finset.sum_eq_zero fun i hi ↦ by
          have hi' : i ∉ S := (Finset.mem_filter.mp hi).2
          have hij : j ≠ i := fun h ↦ hi' (h ▸ hj)
          simp [hij]
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
          (fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).elim)]
        simp
    rw [hv_sum]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨i, ⟨Set.mem_univ i, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  · rintro _ ⟨i, ⟨_, hiS⟩, rfl⟩
    rw [SetLike.mem_coe, mem_coordVanishing_iff, and_iff_right Submodule.mem_top]
    intro j hjS
    have hij : j ≠ i := fun h ↦ hiS (h ▸ hjS)
    simp [hij]

end SliceBasic

section SliceMatroid

/-- If `K` is a nonempty affine subspace of `E → F` and `I : Set E` is finite and independent in
`K.direction.realizedMatroid`, then `K ⊓ coordSlice I c` is nonempty for every `c : I → F`. -/
theorem nonempty_inf_coordSlice {F E : Type*} [Field F] {K : AffineSubspace F (E → F)}
    (hne : (K : Set (E → F)).Nonempty) {I : Set E} [Finite I]
    (hI : K.direction.realizedMatroid.Indep I) (c : I → F) :
    ((K ⊓ coordSlice I c : AffineSubspace F (E → F)) : Set (E → F)).Nonempty := by
  obtain ⟨x, hxK, hxc⟩ := (realizedMatroid_indep_iff_forall_exists_eqOn hne I).mp hI c
  exact ⟨x, hxK, hxc⟩

/-- Whenever `K ⊓ coordSlice S c` is nonempty, its direction is `coordVanishing K.direction S`. -/
theorem direction_inf_coordSlice_of_nonempty {F E : Type*} [Ring F]
    {K : AffineSubspace F (E → F)} {S : Set E} {c : S → F}
    (hne : ((K ⊓ coordSlice S c : AffineSubspace F (E → F)) : Set (E → F)).Nonempty) :
    (K ⊓ coordSlice S c).direction = coordVanishing K.direction S := by
  obtain ⟨p, hp⟩ := hne
  rw [direction_inf_of_mem_inf hp, direction_coordSlice]
  ext v
  simp only [Submodule.mem_inf, mem_coordVanishing_iff, Submodule.mem_top, true_and]

/-- Under the hypotheses of `nonempty_inf_coordSlice`, the direction of
`K ⊓ coordSlice I c` equals `coordVanishing K.direction I`. -/
theorem direction_inf_coordSlice {F E : Type*} [Field F] {K : AffineSubspace F (E → F)}
    (hne : (K : Set (E → F)).Nonempty) {I : Set E} [Finite I]
    (hI : K.direction.realizedMatroid.Indep I) (c : I → F) :
    (K ⊓ coordSlice I c).direction = coordVanishing K.direction I :=
  direction_inf_coordSlice_of_nonempty (nonempty_inf_coordSlice hne hI c)

/-- Slicing `K` along a finite independent coordinate set `I` and deleting `I` from the realized
matroid equals contracting `I` in `K.direction.realizedMatroid`. -/
theorem realizedMatroid_inf_coordSlice_delete {F E : Type*} [Field F] [Finite E]
    {K : AffineSubspace F (E → F)} (hne : (K : Set (E → F)).Nonempty) {I : Set E}
    (hI : K.direction.realizedMatroid.Indep I) (c : I → F) :
    (K ⊓ coordSlice I c).direction.realizedMatroid ＼ I = K.direction.realizedMatroid ／ I := by
  rw [direction_inf_coordSlice hne hI c, coordVanishing_realizedMatroid_delete]

/-- Bundled matroid isomorphism between
`((K ⊓ coordSlice I c).map (affineCoordProj F f)).direction.realizedMatroid ＼ (f ⁻¹' I)`
and `(K.direction.realizedMatroid ／ I) ↾ (Set.range f \ I)` for an injective map `f : E₂ → E₁`,
whose underlying equivalence acts as `f`. -/
noncomputable def realizedMatroidMapCoordProjSliceIso {F E₁ E₂ : Type*} [Field F] [Finite E₁]
    (K : AffineSubspace F (E₁ → F)) (hne : (K : Set (E₁ → F)).Nonempty)
    {I : Set E₁} (hI : K.direction.realizedMatroid.Indep I) (c : I → F)
    {f : E₂ → E₁} (hf : Function.Injective f) :
    (((K ⊓ coordSlice I c).map (affineCoordProj F f)).direction.realizedMatroid ＼
      (f ⁻¹' I)).Iso ((K.direction.realizedMatroid ／ I) ↾ (Set.range f \ I)) :=
  let K_I := K ⊓ coordSlice I c
  let M₁ := (K_I.map (affineCoordProj F f)).direction.realizedMatroid
  let e₁ := realizedMatroidMapCoordProjIso K_I hf
  let g : (M₁ ＼ (f ⁻¹' I)).E ≃ ((K.direction.realizedMatroid ／ I) ↾ (Set.range f \ I)).E :=
    { toFun := fun x ↦ ⟨f x.1, Set.mem_range_self x.1, x.2.2⟩
      invFun := fun y ↦ ⟨y.2.1.choose, Set.mem_univ _, fun hyI ↦
        y.2.2 ((congrArg (· ∈ I) y.2.1.choose_spec).mp hyI)⟩
      left_inv := fun x ↦ Subtype.ext (hf (Set.mem_range_self x.1).choose_spec)
      right_inv := fun y ↦ Subtype.ext y.2.1.choose_spec }
  Matroid.Iso.ofForallIndep g fun J ↦ by
    have hdel := (e₁.delete (Set.subset_univ (f ⁻¹' I))).indep_image_iff (I := (↑) '' J)
      (fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2)
    have hJimg : (e₁.delete (Set.subset_univ (f ⁻¹' I))).image ((↑) '' J) =
        ((↑) '' (g '' J) : Set E₁) := by
      rw [Matroid.Iso.image_def]
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        obtain ⟨x, hxJ, hbx⟩ := hb
        exact ⟨g x, ⟨x, hxJ, rfl⟩, congrArg f hbx⟩
      · rintro ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
        exact ⟨_, ⟨⟨x.1, Set.mem_univ _, x.2.2⟩, ⟨x, hxJ, rfl⟩, rfl⟩, rfl⟩
    have hmat_eq : (K_I.direction.realizedMatroid ↾ Set.range f) ＼ (e₁.image (f ⁻¹' I)) =
        (K.direction.realizedMatroid ／ I) ↾ (Set.range f \ I) := by
      have himg_pre : e₁.image (f ⁻¹' I) = f '' (f ⁻¹' I) :=
        realizedMatroidMapCoordProjIso_image K_I hf (f ⁻¹' I)
      have hrange_diff : Set.range f \ f '' (f ⁻¹' I) = Set.range f \ I := by
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨x, rfl⟩, hn⟩
          exact ⟨⟨x, rfl⟩, fun hfx ↦ hn ⟨x, hfx, rfl⟩⟩
        · rintro ⟨⟨x, rfl⟩, hn⟩
          exact ⟨⟨x, rfl⟩, fun ⟨z, hzf, hzx⟩ ↦ hn (hzx ▸ hzf)⟩
      rw [himg_pre, Matroid.delete_eq_restrict, Matroid.restrict_ground_eq,
        Matroid.restrict_restrict_eq _ Set.sdiff_subset, hrange_diff,
        ← realizedMatroid_inf_coordSlice_delete hne hI c, Matroid.delete_eq_restrict,
        Submodule.realizedMatroid_ground,
        Matroid.restrict_restrict_eq _ (Set.sdiff_subset_sdiff_left (Set.subset_univ _))]
    rw [← hdel, hJimg, hmat_eq]

/-- The underlying equivalence of `realizedMatroidMapCoordProjSliceIso` acts as
`f`. -/
theorem realizedMatroidMapCoordProjSliceIso_toEquiv_val {F E₁ E₂ : Type*} [Field F] [Finite E₁]
    (K : AffineSubspace F (E₁ → F)) (hne : (K : Set (E₁ → F)).Nonempty)
    {I : Set E₁} (hI : K.direction.realizedMatroid.Indep I) (c : I → F)
    {f : E₂ → E₁} (hf : Function.Injective f)
    (x : (((K ⊓ coordSlice I c).map (affineCoordProj F f)).direction.realizedMatroid ＼
      (f ⁻¹' I)).E) :
    ((realizedMatroidMapCoordProjSliceIso K hne hI c hf).toEquiv x : E₁) = f x.1 :=
  rfl

/-- `realizedMatroidMapCoordProjSliceIso` maps every subset `X : Set E₂` to
`f '' X \ I`. -/
@[simp]
theorem realizedMatroidMapCoordProjSliceIso_image {F E₁ E₂ : Type*} [Field F] [Finite E₁]
    (K : AffineSubspace F (E₁ → F)) (hne : (K : Set (E₁ → F)).Nonempty)
    {I : Set E₁} (hI : K.direction.realizedMatroid.Indep I) (c : I → F)
    {f : E₂ → E₁} (hf : Function.Injective f) (X : Set E₂) :
    (realizedMatroidMapCoordProjSliceIso K hne hI c hf).image X = f '' X \ I := by
  rw [Matroid.Iso.image_def]
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨a.1, ha, rfl⟩, a.2.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, hnI⟩
    exact ⟨_, ⟨⟨x, Set.mem_univ x, hnI⟩, hx, rfl⟩, rfl⟩

/-- When `f '' X` is disjoint from `I`, `realizedMatroidMapCoordProjSliceIso` maps
`X` to `f '' X`. -/
theorem realizedMatroidMapCoordProjSliceIso_image_of_disjoint {F E₁ E₂ : Type*} [Field F]
    [Finite E₁] (K : AffineSubspace F (E₁ → F)) (hne : (K : Set (E₁ → F)).Nonempty)
    {I : Set E₁} (hI : K.direction.realizedMatroid.Indep I) (c : I → F)
    {f : E₂ → E₁} (hf : Function.Injective f) {X : Set E₂} (hdj : Disjoint (f '' X) I) :
    (realizedMatroidMapCoordProjSliceIso K hne hI c hf).image X = f '' X := by
  rw [realizedMatroidMapCoordProjSliceIso_image, hdj.sdiff_eq_left]

end SliceMatroid


/-! ### 6. Matroid Duality for Equational Representations -/


section EquationalDuality

/-- Rank relation between the column matroid `A.colMatroid` and the realized matroid of the
solution variety `solAffineSubspace A b` (when nonempty):
`A.colMatroid.rk X + (solAffineSubspace A b).direction.realizedMatroid.rank =
X.ncard + (solAffineSubspace A b).direction.realizedMatroid.rk (Set.univ \ X)`. -/
theorem colMatroid_rk_add_realizedMatroid_rank {m E F : Type*} [Field F] [Fintype E]
    (A : Matrix m E F) (b : m → F) (hne : (solAffineSubspace A b : Set (E → F)).Nonempty)
    (X : Set E) :
    A.colMatroid.rk X + (solAffineSubspace A b).direction.realizedMatroid.rank =
      X.ncard + (solAffineSubspace A b).direction.realizedMatroid.rk (Set.univ \ X) := by
  classical
  have hdir : (solAffineSubspace A b).direction = LinearMap.ker A.mulVecLin :=
    direction_solAffineSubspace_of_nonempty A b hne
  let V : Submodule F (E → F) := LinearMap.ker A.mulVecLin
  let T : (X → F) →ₗ[F] (m → F) :=
    { toFun := fun x ↦ ∑ i : X, x i • (fun r ↦ A r i.1)
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hrange : LinearMap.range T = Submodule.span F ((fun j i ↦ A i j) '' X) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
    · rintro _ ⟨j, hjX, rfl⟩
      refine ⟨fun i : X ↦ if i.1 = j then 1 else 0, ?_⟩
      change ∑ i : X, (if i.1 = j then (1 : F) else 0) • (fun r ↦ A r i.1) = fun r ↦ A r j
      rw [Finset.sum_eq_single (⟨j, hjX⟩ : X)
        (fun i _ hij ↦ by
          have hij' : i.1 ≠ j := fun h ↦ hij (Subtype.ext h)
          simp [hij'])
        (fun hnot ↦ (hnot (Finset.mem_univ (⟨j, hjX⟩ : X))).elim)]
      simp
  have hcol_rk : A.colMatroid.rk X = Module.finrank F (LinearMap.range T) := by
    have hfin : ((fun j i ↦ A i j) '' (X ∩ Set.univ)).Finite := (Set.toFinite _).image _
    have _ : Module.Finite F ↥(Submodule.span F ((fun j i ↦ A i j) '' (X ∩ Set.univ))) :=
      Module.Finite.span_of_finite F hfin
    have h := Matroid.vectorMatroid_rk_eq_finrank F (fun j i ↦ A i j) Set.univ X
    rw [Set.inter_univ, ← Matrix.colMatroid_def, ← hrange] at h
    exact h
  let extZero : (X → F) → (E → F) := fun x e ↦ if he : e ∈ X then x ⟨e, he⟩ else 0
  have hext_T : ∀ x : X → F, A *ᵥ extZero x = T x := fun x ↦ by
    ext r
    simp only [mulVec, dotProduct, T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    calc
      ∑ e : E, A r e * extZero x e
          = ∑ e ∈ Finset.univ.filter (· ∈ X), A r e * extZero x e := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X)]
              have h0 : ∑ e ∈ Finset.univ.filter (· ∉ X), A r e * extZero x e = 0 :=
                Finset.sum_eq_zero fun e he ↦ by
                  simp [extZero, (Finset.mem_filter.mp he).2]
              rw [h0, add_zero]
      _ = ∑ i : X, x i * A r i.1 :=
          Finset.sum_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
            (fun e he ↦ by
              simp only [extZero, (Finset.mem_filter.mp he).2, ↓reduceDIte, mul_comm])
  let eKer : coordVanishing V (Set.univ \ X) ≃ₗ[F] LinearMap.ker T :=
    { toFun := fun v ↦ ⟨fun i : X ↦ v.1 i.1, by
        rw [LinearMap.mem_ker, ← hext_T]
        have hveq : extZero (fun i : X ↦ v.1 i.1) = v.1 := by
          ext e
          by_cases he : e ∈ X
          · simp [extZero, he]
          · simp only [extZero, he, ↓reduceDIte]
            exact ((mem_coordVanishing_iff V (Set.univ \ X) v.1).mp v.2).2 e
              ⟨Set.mem_univ e, he⟩ |>.symm
        rw [hveq]
        exact LinearMap.mem_ker.mp ((mem_coordVanishing_iff V _ v.1).mp v.2).1⟩
      invFun := fun x ↦ ⟨extZero x.1, (mem_coordVanishing_iff V _ _).mpr
        ⟨by rw [LinearMap.mem_ker, mulVecLin_apply, hext_T]; exact LinearMap.mem_ker.mp x.2,
          fun e ⟨_, he⟩ ↦ by simp [extZero, he]⟩⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun e ↦ by
        by_cases he : e ∈ X
        · simp [extZero, he]
        · simp only [extZero, he, ↓reduceDIte]
          exact ((mem_coordVanishing_iff V _ v.1).mp v.2).2 e
            ⟨Set.mem_univ e, he⟩ |>.symm
      right_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by simp [extZero, i.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_dim : Module.finrank F (LinearMap.ker T) =
      Module.finrank F (coordVanishing V (Set.univ \ X)) :=
    eKer.finrank_eq.symm
  have hdim_T := LinearMap.finrank_range_add_finrank_ker T
  rw [← hcol_rk, hker_dim, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hdim_T
  have hV := finrank_coordVanishing_compl_add V X
  rw [hdir]
  change A.colMatroid.rk X + V.realizedMatroid.rank =
    X.ncard + V.realizedMatroid.rk (Set.univ \ X)
  omega

/-- The column matroid `A.colMatroid` equals the dual of
`(solAffineSubspace A b).direction.realizedMatroid` whenever `solAffineSubspace A b` is
nonempty. -/
theorem colMatroid_eq_dual_realizedMatroid {m E F : Type*} [Field F] [Fintype E]
    (A : Matrix m E F) (b : m → F) (hne : (solAffineSubspace A b : Set (E → F)).Nonempty) :
    A.colMatroid = (solAffineSubspace A b).direction.realizedMatroid✶ := by
  let M := (solAffineSubspace A b).direction.realizedMatroid
  have hMfin : M.Finite := ⟨Set.toFinite _⟩
  refine Matroid.ext_indep rfl fun I hI ↦ ?_
  rw [colMatroid_ground] at hI
  have hIfin : I.Finite := Set.toFinite I
  have hI₁ : I ⊆ A.colMatroid.E := hI
  have hI₂ : I ⊆ M✶.E := hI
  rw [← Matroid.nullity_eq_zero_iff_indep hI₁ hIfin,
    ← Matroid.nullity_eq_zero_iff_indep hI₂ hIfin,
    Matroid.nullity_def, Matroid.nullity_def,
    Set.inter_eq_self_of_subset_left hI₁, Set.inter_eq_self_of_subset_left hI₂]
  have h1 := colMatroid_rk_add_realizedMatroid_rank A b hne I
  have h2 := M.dual_rk_add_rank hI₂
  rw [Submodule.realizedMatroid_ground] at h2
  dsimp only [M] at h2 ⊢
  have hrk : A.colMatroid.rk I = (solAffineSubspace A b).direction.realizedMatroid✶.rk I := by
    omega
  rw [hrk]

/-- The realized matroid `(solAffineSubspace A b).direction.realizedMatroid` equals the dual of
`A.colMatroid` whenever `solAffineSubspace A b` is nonempty. -/
theorem realizedMatroid_eq_dual_colMatroid {m E F : Type*} [Field F] [Fintype E]
    (A : Matrix m E F) (b : m → F) (hne : (solAffineSubspace A b : Set (E → F)).Nonempty) :
    (solAffineSubspace A b).direction.realizedMatroid = A.colMatroid✶ := by
  rw [colMatroid_eq_dual_realizedMatroid A b hne, Matroid.dual_dual]

/-- Two consistent linear systems with identical solution varieties have identical column
matroids. -/
theorem colMatroid_eq_of_solAffineSubspace_eq {m m' E F : Type*} [Field F] [Fintype E]
    {A : Matrix m E F} {b : m → F} {A' : Matrix m' E F} {b' : m' → F}
    (hne : (solAffineSubspace A b : Set (E → F)).Nonempty)
    (heq : solAffineSubspace A b = solAffineSubspace A' b') :
    A.colMatroid = A'.colMatroid := by
  rw [colMatroid_eq_dual_realizedMatroid A b hne,
    colMatroid_eq_dual_realizedMatroid A' b' (heq ▸ hne), heq]

end EquationalDuality


/-! ### 7. Reduced Equational Representations and Cobasis Exchange -/


section ReducedEquational

/-- A matrix `A : Matrix m E F` is *reduced with respect to* `B : Set E` if `A` has full row rank
`A.rank = Fintype.card m` and some bijection `σ : m ≃ B` realizes `A.submatrix id (fun j ↦ σ j)`
as the identity matrix `1 : Matrix m m F`. -/
def IsReducedForCobasis {m E F : Type*} [Field F] [Fintype m] [DecidableEq m] [Fintype E]
    (A : Matrix m E F) (B : Set E) : Prop :=
  A.rank = Fintype.card m ∧ ∃ σ : m ≃ B, ∀ i j : m, A i (σ j) = if i = j then 1 else 0

/-- Definitional unfolding of `IsReducedForCobasis`. -/
theorem isReducedForCobasis_def {m E F : Type*} [Field F] [Fintype m] [DecidableEq m] [Fintype E]
    (A : Matrix m E F) (B : Set E) :
    IsReducedForCobasis A B =
      (A.rank = Fintype.card m ∧ ∃ σ : m ≃ B, ∀ i j : m, A i (σ j) = if i = j then 1 else 0) :=
  rfl

/-- Characterization of `IsReducedForCobasis`. -/
@[grind =]
theorem isReducedForCobasis_iff {m E F : Type*} [Field F] [Fintype m] [DecidableEq m] [Fintype E]
    {A : Matrix m E F} {B : Set E} :
    IsReducedForCobasis A B ↔
      A.rank = Fintype.card m ∧ ∃ σ : m ≃ B, ∀ i j : m, A i (σ j) = if i = j then 1 else 0 :=
  Iff.rfl

private lemma eq_sigma_of_mem_of_ne_zero {m E F : Type*} [Field F] [DecidableEq m]
    {A : Matrix m E F} {B : Set E} {σ : m ≃ B}
    (hσ : ∀ i j : m, A i (σ j) = if i = j then 1 else 0)
    {i : m} {e : E} (heB : e ∈ B) (hAne : A i e ≠ 0) :
    (σ i : E) = e := by
  let j := σ.symm ⟨e, heB⟩
  have hje : (σ j : E) = e := congrArg Subtype.val (σ.apply_symm_apply ⟨e, heB⟩)
  have hij : i = j := by
    by_contra hne_ij
    have h0 := hσ i j
    rw [hje] at h0
    simp only [hne_ij, ↓reduceIte] at h0
    exact hAne h0
  rw [hij, hje]

/-- If `A` is reduced with respect to `B`, then every row `i : m` has a unique nonzero entry on
`B` (equal to `1`). -/
theorem IsReducedForCobasis.existsUnique_nonzero_mem {m E F : Type*} [Field F] [Fintype m]
    [DecidableEq m] [Fintype E] {A : Matrix m E F} {B : Set E}
    (hred : IsReducedForCobasis A B) (i : m) :
    ∃! e : E, e ∈ B ∧ A i e ≠ 0 := by
  obtain ⟨_, σ, hσ⟩ := hred
  exact ⟨(σ i : E), ⟨(σ i).2, by simp [hσ i i]⟩,
    fun _ ⟨heB, hne⟩ ↦ (eq_sigma_of_mem_of_ne_zero hσ heB hne).symm⟩

/-- If `A` is reduced with respect to `B`, then `B` is a base of `A.colMatroid`. -/
theorem IsReducedForCobasis.isBase_colMatroid {m E F : Type*} [Field F] [Fintype m] [DecidableEq m]
    [Fintype E] {A : Matrix m E F} {B : Set E} (hred : IsReducedForCobasis A B) :
    A.colMatroid.IsBase B := by
  obtain ⟨_, σ, hσ⟩ := hred
  refine (colMatroid_isBase_iff_det_ne_zero A σ).mpr ?_
  have hsub : A.submatrix id (fun j ↦ (σ j : E)) = (1 : Matrix m m F) := by
    ext i j
    rw [submatrix_apply, id_eq, hσ i j, Matrix.one_apply]
  rw [hsub, det_one]
  exact one_ne_zero

/-- If `A` is reduced with respect to `B` and `solAffineSubspace A b` is nonempty, then `B` is a
cobasis of `(solAffineSubspace A b).direction.realizedMatroid`. -/
theorem IsReducedForCobasis.isCobase_realizedMatroid {m E F : Type*} [Field F] [Fintype m]
    [DecidableEq m] [Fintype E] {A : Matrix m E F} {B : Set E} (hred : IsReducedForCobasis A B)
    {b : m → F} (hne : (solAffineSubspace A b : Set (E → F)).Nonempty) :
    (solAffineSubspace A b).direction.realizedMatroid✶.IsBase B := by
  rw [← colMatroid_eq_dual_realizedMatroid A b hne]
  exact hred.isBase_colMatroid

/-- Single-element base exchange for `A.colMatroid` when `A` is reduced with respect to `B`:
if `e_old ∈ B` satisfies `A i e_old ≠ 0` and `A i e_new ≠ 0`, then `insert e_new (B \ {e_old})`
is a base of `A.colMatroid`. -/
theorem IsReducedForCobasis.isBase_insert_sdiff_colMatroid {m E F : Type*} [Field F] [Fintype m]
    [DecidableEq m] [Fintype E] {A : Matrix m E F} {B : Set E} (hred : IsReducedForCobasis A B)
    {i : m} {e_old e_new : E} (he_old : e_old ∈ B) (hA_old : A i e_old ≠ 0)
    (hA_new : A i e_new ≠ 0) :
    A.colMatroid.IsBase (insert e_new (B \ {e_old})) := by
  classical
  by_cases hsame : e_new = e_old
  · subst hsame
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he_old]
    exact hred.isBase_colMatroid
  · obtain ⟨_, σ, hσ⟩ := hred
    have hσi : (σ i : E) = e_old := eq_sigma_of_mem_of_ne_zero hσ he_old hA_old
    have he_new_notMem : e_new ∉ B := fun he_newB ↦
      hsame ((eq_sigma_of_mem_of_ne_zero hσ he_newB hA_new).symm.trans hσi)
    let B' : Set E := insert e_new (B \ {e_old})
    let τ : m ≃ B' :=
      { toFun := fun j ↦
          if hj : j = i then ⟨e_new, Set.mem_insert _ _⟩
          else ⟨(σ j : E), Set.mem_insert_of_mem _ ⟨(σ j).2, fun h ↦
            hj (σ.injective (Subtype.ext (h.trans hσi.symm)))⟩⟩
        invFun := fun y ↦
          if hy : y.1 = e_new then i
          else σ.symm ⟨y.1, by
            rcases y.2 with hy_eq | ⟨hyB, _⟩
            · exact (hy hy_eq).elim
            · exact hyB⟩
        left_inv := fun j ↦ by
          by_cases hj : j = i
          · simp [hj]
          · have hne_new : (σ j : E) ≠ e_new := fun h ↦ he_new_notMem (h ▸ (σ j).2)
            simp [hj, hne_new]
        right_inv := fun y ↦ by
          by_cases hy : y.1 = e_new
          · simp only [hy, ↓reduceDIte]
            exact Subtype.ext hy.symm
          · have hy_neq : σ.symm ⟨y.1, by
                rcases y.2 with hy_eq | ⟨hyB, _⟩
                · exact (hy hy_eq).elim
                · exact hyB⟩ ≠ i := fun h ↦ by
              rcases y.2 with hy_eq | ⟨hyB, hy_old⟩
              · exact hy hy_eq
              · have hval := congrArg (fun k : m ↦ (σ k : E)) h
                simp only [Equiv.apply_symm_apply, hσi] at hval
                exact hy_old hval
            simp only [hy, ↓reduceDIte, hy_neq]
            rw [Subtype.ext_iff]
            exact congrArg (fun z : B ↦ (z : E)) (σ.apply_symm_apply _) }
    refine (colMatroid_isBase_iff_det_ne_zero A τ).mpr ?_
    rw [← nonsingular_iff_det_ne_zero, ← linearIndependent_col_iff, Fintype.linearIndependent_iff]
    intro c hc
    have hci : c i = 0 := by
      have hi_eq := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, submatrix_apply, id_eq,
        Pi.zero_apply] at hi_eq
      have hterm : ∑ j : m, c j * A i (τ j : E) = c i * A i e_new := by
        rw [Finset.sum_eq_single i
          (fun j _ hji ↦ by
            simp only [τ, Equiv.coe_fn_mk, hji, ↓reduceDIte, hσ i j, hji.symm, ↓reduceIte,
              mul_zero])
          (fun hnot ↦ (hnot (Finset.mem_univ i)).elim)]
        simp [τ]
      rw [hterm] at hi_eq
      exact (mul_eq_zero.mp hi_eq).resolve_right hA_new
    intro r
    by_cases hri : r = i
    · exact hri ▸ hci
    · have hr_eq := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, submatrix_apply, id_eq,
        Pi.zero_apply] at hr_eq
      have hterm : ∑ j : m, c j * A r (τ j : E) = c r := by
        rw [Finset.sum_eq_single r
          (fun j _ hjr ↦ by
            by_cases hji : j = i
            · subst hji
              rw [hci, zero_mul]
            · simp only [τ, Equiv.coe_fn_mk, hji, ↓reduceDIte, hσ r j, hjr.symm, ↓reduceIte,
                mul_zero])
          (fun hnot ↦ (hnot (Finset.mem_univ r)).elim)]
        simp [τ, hri, hσ r r]
      rwa [hterm] at hr_eq

/-- Unconditional single-element cobasis exchange (`lem:ALSReducedBNonzeroExchange`, repaired):
if `A` is reduced with respect to `B`, `solAffineSubspace A b` is nonempty, `e_old ∈ B` has
`A i e_old ≠ 0`, and `A i e_new ≠ 0`, then `insert e_new (B \ {e_old})` is a cobasis of
`(solAffineSubspace A b).direction.realizedMatroid`. -/
theorem IsReducedForCobasis.isCobase_insert_sdiff {m E F : Type*} [Field F] [Fintype m]
    [DecidableEq m] [Fintype E] {A : Matrix m E F} {B : Set E} (hred : IsReducedForCobasis A B)
    {b : m → F} (hne : (solAffineSubspace A b : Set (E → F)).Nonempty)
    {i : m} {e_old e_new : E} (he_old : e_old ∈ B) (hA_old : A i e_old ≠ 0)
    (hA_new : A i e_new ≠ 0) :
    (solAffineSubspace A b).direction.realizedMatroid✶.IsBase (insert e_new (B \ {e_old})) := by
  rw [← colMatroid_eq_dual_realizedMatroid A b hne]
  exact hred.isBase_insert_sdiff_colMatroid he_old hA_old hA_new

/-- Symmetric-difference cobasis exchange: under the hypotheses of
`IsReducedForCobasis.isCobase_insert_sdiff` together with `e_new ≠ e_old`,
`symmDiff B {e_old, e_new}` is a cobasis of `(solAffineSubspace A b).direction.realizedMatroid`. -/
theorem IsReducedForCobasis.isCobase_symmDiff_of_ne {m E F : Type*} [Field F] [Fintype m]
    [DecidableEq m] [Fintype E] {A : Matrix m E F} {B : Set E} (hred : IsReducedForCobasis A B)
    {b : m → F} (hne : (solAffineSubspace A b : Set (E → F)).Nonempty)
    {i : m} {e_old e_new : E} (he_old : e_old ∈ B) (hA_old : A i e_old ≠ 0)
    (hA_new : A i e_new ≠ 0) (hdiff : e_new ≠ e_old) :
    (solAffineSubspace A b).direction.realizedMatroid✶.IsBase (symmDiff B {e_old, e_new}) := by
  have hbase := hred.isCobase_insert_sdiff hne he_old hA_old hA_new
  obtain ⟨_, σ, hσ⟩ := hred
  have hσi : (σ i : E) = e_old := eq_sigma_of_mem_of_ne_zero hσ he_old hA_old
  have he_new_notMem : e_new ∉ B := fun he_newB ↦
    hdiff ((eq_sigma_of_mem_of_ne_zero hσ he_newB hA_new).symm.trans hσi)
  have hsymm : symmDiff B {e_old, e_new} = insert e_new (B \ {e_old}) := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨hxB, hx⟩ | ⟨rfl | rfl, hxB⟩)
      · exact Or.inr ⟨hxB, fun h ↦ hx (Or.inl h)⟩
      · exact (hxB he_old).elim
      · exact Or.inl rfl
    · rintro (rfl | ⟨hxB, hx_old⟩)
      · exact Or.inr ⟨Or.inr rfl, he_new_notMem⟩
      · exact Or.inl ⟨hxB, fun h ↦ h.elim hx_old fun hx_new ↦ he_new_notMem (hx_new ▸ hxB)⟩
  rwa [hsymm]

/-- Counterexample showing that `e_new ≠ e_old` is necessary for the symmetric-difference
formulation of Lemma `lem:ALSReducedBNonzeroExchange`: for `A = Matrix.of ![![1, 1]] : Matrix
(Fin 1) (Fin 2) ℚ`, `b = 0`, `B = {0}`, `i = 0`, and `e_old = e_new = 0`, all literal hypotheses
hold yet `symmDiff B {0, 0} = ∅` is not a cobasis of
`(solAffineSubspace A b).direction.realizedMatroid`. -/
theorem alsReducedBNonzeroExchange_symmDiff_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℚ := 0
    let B : Set (Fin 2) := {0}
    (solAffineSubspace A b : Set (Fin 2 → ℚ)).Nonempty ∧
      (solAffineSubspace A b).direction.realizedMatroid✶.IsBase B ∧
      IsReducedForCobasis A B ∧
      (0 : Fin 2) ∈ B ∧
      A 0 0 ≠ 0 ∧
      ¬ (solAffineSubspace A b).direction.realizedMatroid✶.IsBase
          (symmDiff B {(0 : Fin 2), (0 : Fin 2)}) := by
  intro A b B
  have hne : (solAffineSubspace A b : Set (Fin 2 → ℚ)).Nonempty :=
    ⟨0, by simp [A, b]⟩
  have hred : IsReducedForCobasis A B := by
    refine ⟨?_, ?_⟩
    · refine le_antisymm (rank_le_card_height A) ?_
      have hpos : 1 ≤ A.rank := by
        by_contra! hlt
        have hzero : A.rank = 0 := Nat.lt_one_iff.mp hlt
        rw [Matrix.rank, Submodule.finrank_eq_zero] at hzero
        have hmem : A.mulVecLin ![1, 0] ∈ (⊥ : Submodule ℚ (Fin 1 → ℚ)) :=
          hzero ▸ LinearMap.mem_range_self _ _
        have h0 := congrFun ((Submodule.mem_bot ℚ).mp hmem) 0
        simp [A, mulVec, dotProduct] at h0
      simpa [Fintype.card_fin] using hpos
    · refine ⟨{ toFun := fun _ ↦ ⟨0, Set.mem_singleton 0⟩
                invFun := fun _ ↦ 0
                left_inv := fun i ↦ (Fin.eq_zero i).symm
                right_inv := fun y ↦ Subtype.ext y.2.symm }, fun i j ↦ ?_⟩
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [A]
  have hB : (solAffineSubspace A b).direction.realizedMatroid✶.IsBase B :=
    hred.isCobase_realizedMatroid hne
  refine ⟨hne, hB, hred, Set.mem_singleton 0, by simp [A], fun hnot ↦ ?_⟩
  have hcard1 : B.ncard = (solAffineSubspace A b).direction.realizedMatroid✶.rank :=
    hB.ncard_eq_rank
  have hcard2 : (symmDiff B {(0 : Fin 2), (0 : Fin 2)}).ncard =
      (solAffineSubspace A b).direction.realizedMatroid✶.rank := hnot.ncard_eq_rank
  have hsymm : symmDiff B {(0 : Fin 2), (0 : Fin 2)} = ∅ := by
    ext x
    simp [B]
  rw [hsymm, Set.ncard_empty] at hcard2
  rw [Set.ncard_singleton] at hcard1
  omega

end ReducedEquational



/-- Every nonempty affine subspace `K` of `E → F` (`F` a field, `E` finite) admits an equational
representation `(A, b)` of size `Fin (affineCodim K) × E` that is reduced with respect to any given
cobasis `B` of `K.direction.realizedMatroid`. -/
theorem exists_isReducedForCobasis_solAffineSubspace {E F : Type*} [Field F] [Fintype E]
    (K : AffineSubspace F (E → F)) (hne : (K : Set (E → F)).Nonempty)
    {B : Set E} (hB : K.direction.realizedMatroid✶.IsBase B) :
    ∃ (A : Matrix (Fin (affineCodim K)) E F) (b : Fin (affineCodim K) → F),
      K = solAffineSubspace A b ∧ IsReducedForCobasis A B := by
  classical
  obtain ⟨A₀, b₀, hK₀, hrank₀⟩ := exists_fullRank_eq_solAffineSubspace K hne
  have hB_col : A₀.colMatroid.IsBase B := by
    rw [colMatroid_eq_dual_realizedMatroid A₀ b₀ (hK₀ ▸ hne), ← hK₀]
    exact hB
  have hcard : Fintype.card (Fin (affineCodim K)) = Fintype.card B := by
    rw [Fintype.card_fin, ← dual_realizedMatroid_rank_eq_affineCodim K, ← hB.ncard_eq_rank,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨σ⟩ := Fintype.card_eq.mp hcard
  let S : Matrix (Fin (affineCodim K)) (Fin (affineCodim K)) F :=
    A₀.submatrix id (fun j ↦ (σ j : E))
  have hS_det : S.det ≠ 0 := (Matrix.colMatroid_isBase_iff_det_ne_zero A₀ σ).mp hB_col
  let C : Matrix (Fin (affineCodim K)) (Fin (affineCodim K)) F := S⁻¹
  let A : Matrix (Fin (affineCodim K)) E F := C * A₀
  let b : Fin (affineCodim K) → F := C *ᵥ b₀
  have hmul : C * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det)
  have hK : K = solAffineSubspace A b := by
    have hDC : S * C = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det)
    have hCu : IsUnit C := ⟨⟨C, S, hmul, hDC⟩, rfl⟩
    rw [solAffineSubspace_mul_left_of_isUnit hCu, ← hK₀]
  have hrank : A.rank = Fintype.card (Fin (affineCodim K)) := by
    rw [rank_eq_affineCodim_of_eq_solAffineSubspace hne hK, Fintype.card_fin]
  refine ⟨A, b, hK, hrank, σ, fun i j ↦ ?_⟩
  have hij := congrFun (congrFun hmul i) j
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, C, S, A] using hij


end Papers.arxiv_2512_21098
