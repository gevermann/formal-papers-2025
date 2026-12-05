module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Hybrid
   Nehari-Schauder type fixed point results and applications", arXiv:2512.05054,
   https://arxiv.org/abs/2512.05054. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.ANRIndex

/-!
# Fixed-Point Index on Closed Convex Subsets of Normed Spaces

Local fixed-point index `convexFixedPointIndex` for compact maps on relatively open subsets of
closed convex subsets of real normed linear spaces, built over `Dynamics.anrFixedPointIndex` and
`TopologicalSpace.isAbsoluteNeighborhoodRetractForMetrizable_of_convex` in Lean with standard
axioms (with existence stated for arbitrary subsets of topological spaces and normalization stated
without requiring closedness).

## Main declarations

- `Papers.arxiv_2512_05054.convexSubspaceSelfMap`: self-map restriction of an ambient operator
  `T : X → X` to a subset `C : Set X`.
- `Papers.arxiv_2512_05054.convexFixedPointIndex`: fixed-point index $\mathrm{ind}_C(T, U)$ on a
  relatively open subset `U : Set C`.
- `Papers.arxiv_2512_05054.isCompactAdmissibleMapOn_convexSubspaceSelfMap`: compact-admissibility
  bridge for compact operators on `closure U` without boundary fixed points.
- `Papers.arxiv_2512_05054.exists_fixedPoint_of_convexFixedPointIndex_ne_zero`: existence
  property.
- `Papers.arxiv_2512_05054.convexFixedPointIndex_homotopy`: homotopy invariance property.
- `Papers.arxiv_2512_05054.convexFixedPointIndex_const_of_mem`,
  `Papers.arxiv_2512_05054.convexFixedPointIndex_const_of_notMem`,
  `Papers.arxiv_2512_05054.convexFixedPointIndex_const_of_notMem_closure`,
  `Papers.arxiv_2512_05054.convexFixedPointIndex_const`: normalization property.

## Source correspondence

Corresponds to `bjourdoc.tex`:
- Section 1, Proposition (lines 193–226): `convexFixedPointIndex`,
  `exists_fixedPoint_of_convexFixedPointIndex_ne_zero`, `convexFixedPointIndex_homotopy`,
  `convexFixedPointIndex_const_of_mem`, `convexFixedPointIndex_const_of_notMem_closure`,
  `convexFixedPointIndex_const`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05054

open Set Filter Topology TopologicalSpace

section Definitions

/-- Self-map on a subtype `↥C` induced by an ambient operator `T : X → X`, mapping `x` to
`⟨T x.1, h⟩` whenever `T x.1 ∈ C` and falling back to `x` outside `C`. On any domain where
`T` maps into `C`, this agrees identically with the subtype restriction of `T`. -/
noncomputable def convexSubspaceSelfMap {X : Type*} (C : Set X) (T : X → X) (x : C) : C := by
  classical exact if h : T x.1 ∈ C then ⟨T x.1, h⟩ else x

/-- Unfolding lemma for `convexSubspaceSelfMap`. -/
theorem convexSubspaceSelfMap_def {X : Type*} (C : Set X) (T : X → X) (x : C) :
    convexSubspaceSelfMap C T x =
      (by classical exact if h : T x.1 ∈ C then ⟨T x.1, h⟩ else x) := rfl

/-- Coercion of `convexSubspaceSelfMap C T x` when `T x.1 ∈ C`. -/
@[simp, grind =]
theorem coe_convexSubspaceSelfMap_of_mem {X : Type*} {C : Set X} {T : X → X} {x : C}
    (hx : T x.1 ∈ C) : (convexSubspaceSelfMap C T x : X) = T x.1 := by
  classical simp [convexSubspaceSelfMap, hx]

/-- Subtype equality for `convexSubspaceSelfMap C T x` when `T x.1 ∈ C`. -/
theorem convexSubspaceSelfMap_of_mem {X : Type*} {C : Set X} {T : X → X} {x : C}
    (hx : T x.1 ∈ C) : convexSubspaceSelfMap C T x = ⟨T x.1, hx⟩ :=
  Subtype.ext (coe_convexSubspaceSelfMap_of_mem hx)

/-- Fixed-point characterization for `convexSubspaceSelfMap C T x` when `T x.1 ∈ C`. -/
theorem convexSubspaceSelfMap_eq_self_iff {X : Type*} {C : Set X} {T : X → X} {x : C}
    (hx : T x.1 ∈ C) : convexSubspaceSelfMap C T x = x ↔ T x.1 = x.1 := by
  rw [← Subtype.coe_inj, coe_convexSubspaceSelfMap_of_mem hx]

/-- The fixed-point index $\mathrm{ind}_C(T, U)$ of an operator `T : X → X` in a subset
`C : Set X` over a relatively open subset `U : Set C`, defined via
`Dynamics.anrFixedPointIndex`. -/
noncomputable def convexFixedPointIndex {X : Type*} [TopologicalSpace X] (C : Set X)
    (T : X → X) (U : Set C) : ℤ :=
  Dynamics.anrFixedPointIndex (convexSubspaceSelfMap C T) U

/-- Unfolding lemma for `convexFixedPointIndex`. -/
theorem convexFixedPointIndex_def {X : Type*} [TopologicalSpace X] (C : Set X) (T : X → X)
    (U : Set C) :
    convexFixedPointIndex C T U = Dynamics.anrFixedPointIndex (convexSubspaceSelfMap C T) U := rfl

/-- Congruence of `convexFixedPointIndex` for operators agreeing on `Subtype.val '' U`. -/
theorem convexFixedPointIndex_congr_eqOn {X : Type*} [TopologicalSpace X] {C : Set X}
    {T₁ T₂ : X → X} {U : Set C} (h : Set.EqOn T₁ T₂ (Subtype.val '' U)) :
    convexFixedPointIndex C T₁ U = convexFixedPointIndex C T₂ U := by
  refine Dynamics.anrFixedPointIndex_congr_eqOn fun x hxU ↦ ?_
  classical
  simp only [convexSubspaceSelfMap, h ⟨x, hxU, rfl⟩]

end Definitions

section AdmissibilityAndProperties

private lemma mem_of_mem_closure_of_not_frontier {A : Type*} [TopologicalSpace A] {U : Set A}
    (hU : IsOpen U) {x : A} (hx_cl : x ∈ closure U) (hx_nf : x ∉ frontier U) : x ∈ U := by
  rw [frontier, hU.interior_eq] at hx_nf
  by_contra hxU
  exact hx_nf ⟨hx_cl, hxU⟩

private lemma isCompact_of_image_subset_compact {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC_closed : IsClosed C) {S : Set C} {K : Set X} (hK : IsCompact K)
    (hS_closed : IsClosed S) (hSK : Subtype.val '' S ⊆ K) : IsCompact S := by
  rw [hC_closed.isClosedEmbedding_subtypeVal.isInducing.isCompact_iff]
  exact hK.of_isClosed_subset (hC_closed.isClosedEmbedding_subtypeVal.isClosedMap S hS_closed) hSK

/-- Compact-admissibility bridge for `convexSubspaceSelfMap C T` on a relatively open subset
`U ⊆ C` when `C` is closed in `X`, `T` is continuous and maps `closure U` into `C` with
relatively compact image, and `T` has no fixed points on `frontier U`. -/
theorem isCompactAdmissibleMapOn_convexSubspaceSelfMap {X : Type*} [TopologicalSpace X]
    [T2Space X] {C : Set X} (hC_closed : IsClosed C) {U : Set C} (hU : IsOpen U) {T : X → X}
    (hT_cont : ContinuousOn T (Subtype.val '' closure U))
    (hT_maps : Set.MapsTo T (Subtype.val '' closure U) C)
    (hT_comp : IsCompact (closure (T '' (Subtype.val '' closure U))))
    (hT_bdry : ∀ x ∈ frontier U, T x.1 ≠ x.1) :
    Dynamics.IsCompactAdmissibleMapOn (convexSubspaceSelfMap C T) U := by
  let f := convexSubspaceSelfMap C T
  have hf_cont_cl : ContinuousOn f (closure U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((hT_cont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun x ↦ ⟨x.1, x.2, rfl⟩).subtype_mk fun x ↦ hT_maps ⟨x.1, x.2, rfl⟩).congr
      fun x ↦ Subtype.ext (coe_convexSubspaceSelfMap_of_mem (hT_maps ⟨x.1, x.2, rfl⟩)).symm
  have hf_comp : IsCompact (closure (f '' U)) := by
    refine isCompact_of_image_subset_compact hC_closed hT_comp isClosed_closure ?_
    refine (image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
    have hx_cl : x ∈ closure U := subset_closure hxU
    rw [coe_convexSubspaceSelfMap_of_mem (hT_maps ⟨x, hx_cl, rfl⟩)]
    exact ⟨x.1, ⟨x, hx_cl, rfl⟩, rfl⟩
  have hfix_eq : {x ∈ U | f x = x} = {x ∈ closure U | f x = x} := by
    ext x
    constructor
    · rintro ⟨hxU, hfx⟩
      exact ⟨subset_closure hxU, hfx⟩
    · rintro ⟨hx_cl, hfx⟩
      refine ⟨mem_of_mem_closure_of_not_frontier hU hx_cl fun hx_fr ↦ ?_, hfx⟩
      exact hT_bdry x hx_fr ((convexSubspaceSelfMap_eq_self_iff
        (hT_maps ⟨x, hx_cl, rfl⟩)).mp hfx)
  have hfix_closed : IsClosed {x ∈ closure U | f x = x} := by
    have hEq : {x ∈ closure U | f x = x} = closure U ∩ (fun x ↦ (f x, x)) ⁻¹' diagonal C := by
      ext x
      simp
    rw [hEq]
    exact (hf_cont_cl.prodMk continuousOn_id).preimage_isClosed_of_isClosed isClosed_closure
      isClosed_diagonal
  have hfix_comp : IsCompact {x ∈ U | f x = x} := by
    rw [hfix_eq]
    refine isCompact_of_image_subset_compact hC_closed hT_comp hfix_closed ?_
    rintro _ ⟨x, ⟨hx_cl, hfx⟩, rfl⟩
    have hx_fix : T x.1 = x.1 := (convexSubspaceSelfMap_eq_self_iff
      (hT_maps ⟨x, hx_cl, rfl⟩)).mp hfx
    exact subset_closure ⟨x.1, ⟨x, hx_cl, rfl⟩, hx_fix⟩
  exact ⟨hU, hf_cont_cl.mono subset_closure, hf_comp, hfix_comp⟩

/-- **Existence** for `convexFixedPointIndex`: if `C ⊆ X` is a subset of a topological space `X`,
`U ⊆ C`, `T : X → X` maps `Subtype.val '' U` into `C`, and `convexFixedPointIndex C T U ≠ 0`,
then `T` has a fixed point in `U`. -/
theorem exists_fixedPoint_of_convexFixedPointIndex_ne_zero {X : Type*} [TopologicalSpace X]
    {C : Set X} {U : Set C} {T : X → X} (hT_maps : Set.MapsTo T (Subtype.val '' U) C)
    (hne : convexFixedPointIndex C T U ≠ 0) :
    ∃ u ∈ U, u.1 = T u.1 := by
  obtain ⟨u, huU, hfu⟩ := Dynamics.exists_fixedPoint_of_anrFixedPointIndex_ne_zero hne
  exact ⟨u, huU, ((convexSubspaceSelfMap_eq_self_iff (hT_maps ⟨u, huU, rfl⟩)).mp hfu).symm⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Homotopy invariance** for `convexFixedPointIndex`: if `C ⊆ X` is closed and convex, `U ⊆ C`
is relatively open, and `H : X × ℝ → X` restricts to a compact continuous homotopy
`closure U × [0, 1] → C` with `H (u, t) ≠ u` for all `u ∈ frontier U` and `t ∈ [0, 1]`, then
`convexFixedPointIndex C (fun x ↦ H (x, 1)) U = convexFixedPointIndex C (fun x ↦ H (x, 0)) U`. -/
theorem convexFixedPointIndex_homotopy {C : Set X} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {U : Set C} (hU : IsOpen U) {H : X × ℝ → X}
    (hH_cont : ContinuousOn H ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1))
    (hH_maps : Set.MapsTo H ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1) C)
    (hH_comp : IsCompact (closure (H '' ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1))))
    (hH_bdry : ∀ u ∈ frontier U, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (u.1, t) ≠ u.1) :
    convexFixedPointIndex C (fun x ↦ H (x, 1)) U =
      convexFixedPointIndex C (fun x ↦ H (x, 0)) U := by
  let H_C : ℝ → C → C := fun t x ↦ convexSubspaceSelfMap C (fun z ↦ H (z, t)) x
  let dom : Set (ℝ × C) := Set.Icc (0 : ℝ) 1 ×ˢ closure U
  have hH_C_cont_cl : ContinuousOn (fun p : ℝ × C ↦ H_C p.1 p.2) dom := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((hH_cont.comp_continuous
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_fst.comp continuous_subtype_val))
      fun p ↦ ⟨⟨p.1.2, p.2.2, rfl⟩, p.2.1⟩).subtype_mk
      fun p ↦ hH_maps ⟨⟨p.1.2, p.2.2, rfl⟩, p.2.1⟩).congr
      fun p ↦ Subtype.ext (coe_convexSubspaceSelfMap_of_mem (T := fun z ↦ H (z, p.1.1))
        (x := p.1.2) (hH_maps ⟨⟨p.1.2, p.2.2, rfl⟩, p.2.1⟩)).symm
  have hH_C_comp :
      IsCompact (closure ((fun p : ℝ × C ↦ H_C p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ U))) := by
    refine isCompact_of_image_subset_compact hC_closed hH_comp isClosed_closure ?_
    refine (image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨⟨t, x⟩, ⟨ht, hxU⟩, rfl⟩, rfl⟩
    have hx_cl : x ∈ closure U := subset_closure hxU
    rw [coe_convexSubspaceSelfMap_of_mem (hH_maps ⟨⟨x, hx_cl, rfl⟩, ht⟩)]
    exact ⟨(x.1, t), ⟨⟨x, hx_cl, rfl⟩, ht⟩, rfl⟩
  have hfix_eq : {x ∈ U | ∃ t ∈ Set.Icc (0 : ℝ) 1, H_C t x = x} =
      {x ∈ closure U | ∃ t ∈ Set.Icc (0 : ℝ) 1, H_C t x = x} := by
    ext x
    constructor
    · rintro ⟨hxU, t, ht, hfx⟩
      exact ⟨subset_closure hxU, t, ht, hfx⟩
    · rintro ⟨hx_cl, t, ht, hfx⟩
      refine ⟨mem_of_mem_closure_of_not_frontier hU hx_cl fun hx_fr ↦ ?_, t, ht, hfx⟩
      exact hH_bdry x hx_fr t ht ((convexSubspaceSelfMap_eq_self_iff
        (hH_maps ⟨⟨x, hx_cl, rfl⟩, ht⟩)).mp hfx)
  have hfix_comp : IsCompact {x ∈ U | ∃ t ∈ Set.Icc (0 : ℝ) 1, H_C t x = x} := by
    rw [hfix_eq]
    let S_prod : Set (ℝ × C) := {p ∈ dom | H_C p.1 p.2 = p.2}
    have hS_closed : IsClosed S_prod := by
      have hEq : S_prod = dom ∩ (fun p : ℝ × C ↦ (H_C p.1 p.2, p.2)) ⁻¹' diagonal C := by
        ext p
        simp [S_prod]
      rw [hEq]
      exact (hH_C_cont_cl.prodMk continuousOn_snd).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_closure) isClosed_diagonal
    let K_C : Set C :=
      Subtype.val ⁻¹' closure (H '' ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1))
    have hK_C : IsCompact K_C := by
      rw [hC_closed.isClosedEmbedding_subtypeVal.isInducing.isCompact_iff]
      have hIm : Subtype.val '' K_C =
          C ∩ closure (H '' ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1)) := by
        ext y
        simp only [K_C, mem_image, mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right, mem_inter_iff]
        tauto
      rw [hIm]
      exact hH_comp.of_isClosed_subset (hC_closed.inter isClosed_closure) inter_subset_right
    have hS_sub : S_prod ⊆ Set.Icc (0 : ℝ) 1 ×ˢ K_C := by
      rintro ⟨t, x⟩ ⟨⟨ht, hx_cl⟩, hfx⟩
      refine ⟨ht, ?_⟩
      change x.1 ∈ closure (H '' ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1))
      have hx_fix : H (x.1, t) = x.1 :=
        (convexSubspaceSelfMap_eq_self_iff (hH_maps ⟨⟨x, hx_cl, rfl⟩, ht⟩)).mp hfx
      exact subset_closure ⟨(x.1, t), ⟨⟨x, hx_cl, rfl⟩, ht⟩, hx_fix⟩
    have hS_comp : IsCompact S_prod :=
      (isCompact_Icc.prod hK_C).of_isClosed_subset hS_closed hS_sub
    have hIm_eq : {x ∈ closure U | ∃ t ∈ Set.Icc (0 : ℝ) 1, H_C t x = x} = Prod.snd '' S_prod := by
      ext x
      constructor
      · rintro ⟨hx_cl, t, ht, hfx⟩
        exact ⟨(t, x), ⟨⟨ht, hx_cl⟩, hfx⟩, rfl⟩
      · rintro ⟨⟨t, _⟩, ⟨⟨ht, hx_cl⟩, hfx⟩, rfl⟩
        exact ⟨hx_cl, t, ht, hfx⟩
    rw [hIm_eq]
    exact hS_comp.image continuous_snd
  have hH_adm : Dynamics.IsCompactAdmissibleMapHomotopyOn H_C U :=
    ⟨hU, hH_C_cont_cl.mono (prod_mono_right subset_closure), hH_C_comp, hfix_comp⟩
  have hANR : IsAbsoluteNeighborhoodRetractForMetrizable ↥C :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex hC_conv
  exact (Dynamics.anrFixedPointIndex_homotopy hANR hH_adm).symm

/-- **Normalization (in)** for `convexFixedPointIndex`: if `C ⊆ X` is convex, `U ⊆ C` is
relatively open, and `u₀ ∈ U`, then `convexFixedPointIndex C (fun _ ↦ u₀.1) U = 1`. -/
theorem convexFixedPointIndex_const_of_mem {C : Set X} (hC_conv : Convex ℝ C) {U : Set C}
    (hU : IsOpen U) {u₀ : C} (hu₀ : u₀ ∈ U) :
    convexFixedPointIndex C (fun _ ↦ u₀.1) U = 1 := by
  have hfun : convexSubspaceSelfMap C (fun _ ↦ u₀.1) = fun _ ↦ u₀ :=
    funext fun _ ↦ convexSubspaceSelfMap_of_mem u₀.2
  rw [convexFixedPointIndex_def, hfun]
  exact Dynamics.anrFixedPointIndex_const_of_mem
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex hC_conv) hU hu₀

/-- **Normalization (outside `U`)** for `convexFixedPointIndex`: if `C ⊆ X` is convex, `U ⊆ C`
is relatively open, and `u₀ ∉ U`, then `convexFixedPointIndex C (fun _ ↦ u₀.1) U = 0`. -/
theorem convexFixedPointIndex_const_of_notMem {C : Set X} (hC_conv : Convex ℝ C) {U : Set C}
    (hU : IsOpen U) {u₀ : C} (hu₀ : u₀ ∉ U) :
    convexFixedPointIndex C (fun _ ↦ u₀.1) U = 0 := by
  have hfun : convexSubspaceSelfMap C (fun _ ↦ u₀.1) = fun _ ↦ u₀ :=
    funext fun _ ↦ convexSubspaceSelfMap_of_mem u₀.2
  rw [convexFixedPointIndex_def, hfun]
  exact Dynamics.anrFixedPointIndex_const_of_notMem
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex hC_conv) hU hu₀

/-- **Normalization (outside `closure U`)** for `convexFixedPointIndex`: if `C ⊆ X` is convex,
`U ⊆ C` is relatively open, and `u₀ ∉ closure U`, then
`convexFixedPointIndex C (fun _ ↦ u₀.1) U = 0`. -/
theorem convexFixedPointIndex_const_of_notMem_closure {C : Set X} (hC_conv : Convex ℝ C)
    {U : Set C} (hU : IsOpen U) {u₀ : C} (hu₀ : u₀ ∉ closure U) :
    convexFixedPointIndex C (fun _ ↦ u₀.1) U = 0 :=
  convexFixedPointIndex_const_of_notMem hC_conv hU fun h ↦ hu₀ (subset_closure h)

/-- **Normalization** (piecewise form) for `convexFixedPointIndex`: if `C ⊆ X` is convex,
`U ⊆ C` is relatively open, and `u₀ : C`, then
`convexFixedPointIndex C (fun _ ↦ u₀.1) U = if u₀ ∈ U then 1 else 0`. -/
theorem convexFixedPointIndex_const {C : Set X} (hC_conv : Convex ℝ C) {U : Set C}
    (hU : IsOpen U) {u₀ : C} [Decidable (u₀ ∈ U)] :
    convexFixedPointIndex C (fun _ ↦ u₀.1) U = if u₀ ∈ U then 1 else 0 := by
  split_ifs with hmem
  · exact convexFixedPointIndex_const_of_mem hC_conv hU hmem
  · exact convexFixedPointIndex_const_of_notMem hC_conv hU hmem

end AdmissibilityAndProperties

section Benchmarks

private lemma isOpen_coneBall (r : ℝ) : IsOpen {x : Set.Ici (0 : ℝ) | x.1 < r} :=
  isOpen_Iio.preimage continuous_subtype_val

/-- Concrete normalization benchmark on the closed convex cone `[0, ∞) ⊆ ℝ`: constant map `1`
on `{x ∈ [0, ∞) | x < 2}` has fixed-point index `1`. -/
theorem convexFixedPointIndex_cone_const_one_mem :
    convexFixedPointIndex (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) {x | x.1 < 2} = 1 :=
  convexFixedPointIndex_const_of_mem (convex_Ici 0) (isOpen_coneBall 2)
    (u₀ := ⟨1, zero_le_one⟩) (by norm_num)

/-- Concrete normalization benchmark on the closed convex cone `[0, ∞) ⊆ ℝ`: constant map `1`
on `{x ∈ [0, ∞) | x < 1 / 2}` has fixed-point index `0`. -/
theorem convexFixedPointIndex_cone_const_one_notMem :
    convexFixedPointIndex (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) {x | x.1 < 1 / 2} = 0 :=
  convexFixedPointIndex_const_of_notMem_closure (convex_Ici 0)
    (isOpen_coneBall (1 / 2)) (u₀ := ⟨1, zero_le_one⟩) fun hcl ↦ by
      have hle : (1 : ℝ) ≤ 1 / 2 := by
        have hsub : {x : Set.Ici (0 : ℝ) | x.1 < 1 / 2} ⊆ {x : Set.Ici (0 : ℝ) | x.1 ≤ 1 / 2} :=
          ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt
        exact closure_minimal hsub (isClosed_Iic.preimage continuous_subtype_val) hcl
      norm_num at hle

/-- Non-constant homotopy and existence benchmark on the closed convex cone `[0, ∞) ⊆ ℝ`:
`T x = (x + 1) / 2` on `U = {x ∈ [0, ∞) | x < 2}` is homotopic to `1`, has index `1`, and admits
a fixed point in `U`. -/
theorem convexFixedPointIndex_cone_affine_benchmark :
    convexFixedPointIndex (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ (x + 1) / 2) {x | x.1 < 2} = 1 ∧
      ∃ u ∈ ({x : Set.Ici (0 : ℝ) | x.1 < 2}), u.1 = (u.1 + 1) / 2 := by
  let C : Set ℝ := Set.Ici 0
  let U : Set C := {x | x.1 < 2}
  let T : ℝ → ℝ := fun x ↦ (x + 1) / 2
  let H : ℝ × ℝ → ℝ := fun p ↦ p.2 * T p.1 + (1 - p.2) * 1
  have hU : IsOpen U := isOpen_coneBall 2
  have hcl_sub : closure U ⊆ {x : C | x.1 ≤ 2} :=
    closure_minimal (ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
      (isClosed_Iic.preimage continuous_subtype_val)
  have hcl_mem : ∀ x ∈ Subtype.val '' closure U, (0 : ℝ) ≤ x ∧ x ≤ 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hcl_sub hx⟩
  have hH_cont : ContinuousOn H ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((continuous_snd.mul ((continuous_fst.add continuous_const).div_const 2)).add
      ((continuous_const.sub continuous_snd).mul continuous_const)).continuousOn
  have hH_maps : Set.MapsTo H ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1) C := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hx0 : 0 ≤ x := (hcl_mem x hx).1
    change 0 ≤ t * ((x + 1) / 2) + (1 - t) * 1
    nlinarith [ht.1, ht.2]
  have hH_comp : IsCompact (closure (H '' ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1))) := by
    have hbdd : H '' ((Subtype.val '' closure U) ×ˢ Set.Icc (0 : ℝ) 1) ⊆ Set.Icc (0 : ℝ) 2 := by
      rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      obtain ⟨hx0, hx2⟩ := hcl_mem x hx
      dsimp only [H, T]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hbdd isClosed_Icc)
  have hH_bdry : ∀ u ∈ frontier U, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (u.1, t) ≠ u.1 := by
    intro u hu t ht heq
    have hu_cl : u.1 ≤ 2 := hcl_sub hu.1
    have hu_nU : ¬ u.1 < 2 := by
      rw [frontier, hU.interior_eq] at hu
      exact hu.2
    have hu2 : u.1 = 2 := le_antisymm hu_cl (not_lt.mp hu_nU)
    change t * ((u.1 + 1) / 2) + (1 - t) * 1 = u.1 at heq
    rw [hu2] at heq
    linarith [ht.1, ht.2]
  have hind : convexFixedPointIndex C T U = 1 := by
    have h1 : (fun x ↦ H (x, 1)) = T := by ext x; simp [H, T]
    have h0 : (fun x ↦ H (x, 0)) = fun _ ↦ (1 : ℝ) := by ext x; simp [H]
    calc
      convexFixedPointIndex C T U = convexFixedPointIndex C (fun x ↦ H (x, 1)) U := by rw [h1]
      _ = convexFixedPointIndex C (fun x ↦ H (x, 0)) U :=
        convexFixedPointIndex_homotopy isClosed_Ici (convex_Ici 0) hU hH_cont hH_maps hH_comp
          hH_bdry
      _ = convexFixedPointIndex C (fun _ ↦ (1 : ℝ)) U := by rw [h0]
      _ = 1 := convexFixedPointIndex_cone_const_one_mem
  refine ⟨hind, exists_fixedPoint_of_convexFixedPointIndex_ne_zero ?_ (hind ▸ one_ne_zero)⟩
  rintro _ ⟨x, _, rfl⟩
  have hx0 : (0 : ℝ) ≤ x.1 := x.2
  change 0 ≤ (x.1 + 1) / 2
  linarith

end Benchmarks

end Papers.arxiv_2512_05054
