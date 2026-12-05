module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import Papers.arxiv_2503_23651.FaceGroup
public import Papers.arxiv_2503_23651.Bridging

/-!
# Identification of the Face Group `F(X, x₀)` with `π₂(|X|, x₀)`

This module formalizes Section 8 (`\label{sec: face group iso}`,
`main.tex`, lines 1990–2198) and the first main theorem from
Section 1 (lines 118–124) of Lupton, Scoville, and Staecker (`arXiv:2503.23651v2`) under standard
Lean axioms: the canonical group isomorphism `Φ : F(X, x₀) ≃* π₂(|X|, x₀)` sending `[g]` to
`[|g ∘ E|]` for any based abstract simplicial complex `(X, x₀)`.

## Main declarations

- `Papers.arxiv_2503_23651.FaceSphere.homotopic_toGenLoop_trivialExt`,
  `Papers.arxiv_2503_23651.ExtContiguityEquiv.homotopic_toGenLoop`:
  boundary-relative homotopy invariance of `|g ∘ E|` under trivial extensions, contiguity, and
  extension-contiguity equivalence.
- `Papers.arxiv_2503_23651.faceGroupToPi2Fun`,
  `Papers.arxiv_2503_23651.faceGroupToPi2Fun_mul`,
  `Papers.arxiv_2503_23651.faceGroupToPi2Hom`:
  the well-defined map `Φ : FaceGroup X x₀ → π_ 2 (Realization X) (X.vertex x₀)` and its group
  homomorphism structure.
- `Papers.arxiv_2503_23651.surjective_faceGroupToPi2Hom`,
  `Papers.arxiv_2503_23651.injective_faceGroupToPi2Hom`:
  surjectivity via relative simplicial approximation and digitalization `D_g`, and injectivity via
  relative homotopy-to-contiguity, switching `E` with `ρ_k`, and `D_{ḡ ∘ E} ≈ g`.
- `Papers.arxiv_2503_23651.faceGroupMulEquivPi2`,
  `Papers.arxiv_2503_23651.faceGroupMulEquivPi2_mk`,
  `Papers.arxiv_2503_23651.faceGroupMulEquivPi2_symm_mk`:
  the canonical group isomorphism `FaceGroup X x₀ ≃* π_ 2 (Realization X) (X.vertex x₀)` and its
  explicit action on `[g]` and `[|f|]`.

## Source correspondence

- First Section 1 `introtheorem` (`main.tex`, lines 118–124) and
  `\label{thm: Face group iso homotopy group}` (`main.tex`,
  lines 2004–2198):
  - Well-definedness on trivial extensions (lines 2013–2050):
    `trivialExtTriangMap`, `FaceSphere.homotopic_toGenLoop_trivialExt`.
  - Well-definedness on contiguous maps and `ExtContiguityEquiv` (lines 2052–2061):
    `FaceSphere.AreContiguous.homotopic_toGenLoop`,
    `FaceSphere.ContiguityEquiv.homotopic_toGenLoop`,
    `ExtContiguityEquiv.homotopic_toGenLoop`, `faceGroupToPi2Fun`.
  - Homomorphism property `Φ([g₁] · [g₂]) = Φ([g₁]) · Φ([g₂])` (lines 2062–2163):
    `FaceSphere.homotopic_horizConcat_transAt`, `faceGroupToPi2Fun_mul`, `faceGroupToPi2Hom`.
  - Surjectivity (lines 2166–2178):
    `faceGroupToPi2Fun_mk_digitalize`, `surjective_faceGroupToPi2Hom`.
  - Injectivity and main isomorphism (lines 2180–2198):
    `injective_faceGroupToPi2Hom`, `faceGroupMulEquivPi2`,
    `faceGroupMulEquivPi2_mk`, `faceGroupMulEquivPi2_symm_mk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open scoped unitInterval Topology
open Topology.Homotopy PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Well-Definedness: Trivial Extensions, Contiguity, and `ExtContiguityEquiv` -/

/-- Right-endpoint iterated shrinking `α_m^p : I_{m + p} → I_m` is monotone. -/
theorem monotone_intervalShrinkIter_last (m p : ℕ) :
    Monotone (intervalShrinkIter m (Fin.last m) p) := by
  intro a b hab
  have hle := Fin.le_def.mp hab
  refine Fin.le_def.mpr ?_
  rw [val_intervalShrinkIter_last_apply, val_intervalShrinkIter_last_apply]
  split_ifs <;> omega

/-- Ordered-triangulation simplicial map `I_{m + p, n + q} → I_{m, n}` induced by the monotone
product `α_m^p × α_n^q`. -/
def trivialExtTriangMap (m n p q : ℕ) :
    SimplicialMap
      (rectTriangulation (m + p) (n + q)).toPreAbstractSimplicialComplex
      (rectTriangulation m n).toPreAbstractSimplicialComplex where
  toFun u := (intervalShrinkIter m (Fin.last m) p u.1, intervalShrinkIter n (Fin.last n) q u.2)
  map_face' τ hτ := by
    rw [toPreAbstractSimplicialComplex_rectTriangulation] at hτ ⊢
    simpa using (SimplicialMap.orderedProdMap
      (intervalShrinkIter m (Fin.last m) p) (intervalShrinkIter n (Fin.last n) q)
      (monotone_intervalShrinkIter_last m p) (monotone_intervalShrinkIter_last n q)).map_face hτ

@[simp, grind =]
theorem trivialExtTriangMap_apply (m n p q : ℕ) (u : Fin (m + p + 1) × Fin (n + q + 1)) :
    trivialExtTriangMap m n p q u =
      (intervalShrinkIter m (Fin.last m) p u.1, intervalShrinkIter n (Fin.last n) q u.2) := by
  rfl

/-- Bridge pullback commutes with trivial extension via `trivialExtTriangMap`. -/
theorem FaceSphere.toSimplicialMap_toTriangulatedSphere_trivialExt {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : FaceSphere X x₀ m n) (p q : ℕ) :
    (g.trivialExt p q).toTriangulatedSphere.toSimplicialMap =
      g.toTriangulatedSphere.toSimplicialMap.comp (trivialExtTriangMap m n p q) := by
  refine DFunLike.ext _ _ fun u ↦ ?_
  simp [FaceSphere.trivialExt_def]

noncomputable section

private lemma unitInterval_convex_comb (t u v : unitInterval) :
    (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ∈ unitInterval :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) u.2.1) (mul_nonneg t.2.1 v.2.1),
    calc
      (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ≤
          (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.mpr t.2.2))
          (mul_le_mul_of_nonneg_left v.2.2 t.2.1)
      _ = 1 := by ring⟩

private lemma unitToIntervalRealization_pos_zero {M : ℕ} (hM : 0 < M) :
    unitToIntervalRealization M 0 = (intervalAsc M).vertex 0 := by
  apply (intervalRealizationHomeomorph hM).injective
  rw [intervalRealizationHomeomorph_unitToIntervalRealization hM,
    intervalRealizationHomeomorph_vertex_zero hM]

private lemma unitToIntervalRealization_pos_one {M : ℕ} (hM : 0 < M) :
    unitToIntervalRealization M 1 = (intervalAsc M).vertex (Fin.last M) := by
  apply (intervalRealizationHomeomorph hM).injective
  rw [intervalRealizationHomeomorph_unitToIntervalRealization hM,
    intervalRealizationHomeomorph_vertex_last hM]

private lemma deltaCube_preserve_side {m n p q : ℕ} (hm : 0 < m) (hn : 0 < n) (y : I^(Fin 2))
    (i : Fin 2) (b : unitInterval) (hb : b = 0 ∨ b = 1) (hy : y i = b) :
    rectTriangulationHomeomorph hm hn
      ((trivialExtTriangMap m n p q).realizationMap
        (cubeToRectTriangulation (m + p) (n + q) y)) i = b := by
  have hmp : 0 < m + p := Nat.add_pos_left hm p
  have hnq : 0 < n + q := Nat.add_pos_left hn q
  let z := cubeToRectTriangulation (m + p) (n + q) y
  set w := (trivialExtTriangMap m n p q).realizationMap z
  have hw_supp : w.1.support = z.1.support.image (trivialExtTriangMap m n p q) :=
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap
      (trivialExtTriangMap m n p q) z
  have hzfst : z.1.support.image Prod.fst =
      (unitToIntervalRealization (m + p) (y 0)).1.support := by
    rw [← support_fst_rectTriangulationProdHomeomorph,
      rectTriangulationProdHomeomorph_cubeToRectTriangulation]
  have hzsnd : z.1.support.image Prod.snd =
      (unitToIntervalRealization (n + q) (y 1)).1.support := by
    rw [← support_snd_rectTriangulationProdHomeomorph,
      rectTriangulationProdHomeomorph_cubeToRectTriangulation]
  have hw_sum : ∑ u : Fin (m + 1) × Fin (n + 1), w.1 u = 1 := by
    have hs := Realization.sum_eq_one (rectTriangulation m n) w
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
  have hcoord {M : ℕ} (hM : 0 < M) (c : Fin (m + 1) × Fin (n + 1) → ℕ)
      (hc0 : b = 0 → ∀ u ∈ w.1.support, c u = 0)
      (hcM : b = 1 → ∀ u ∈ w.1.support, c u = M) :
      ∑ u : Fin (m + 1) × Fin (n + 1), w.1 u * ((c u : ℝ) / M) = (b : ℝ) := by
    rcases hb with rfl | rfl
    · simp only [Set.Icc.coe_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ w.1.support
      · rw [hc0 rfl u hu, Nat.cast_zero, zero_div, mul_zero]
      · rw [Finsupp.notMem_support_iff.mp hu, zero_mul]
    · simp only [Set.Icc.coe_one]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hw_sum
      by_cases hu : u ∈ w.1.support
      · rw [hcM rfl u hu, div_self hM_ne, mul_one]
      · rw [Finsupp.notMem_support_iff.mp hu, zero_mul]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · refine Subtype.ext ((rectTriangulationHomeomorph_apply_zero_coe hm hn w).trans ?_)
    refine hcoord hm (fun u ↦ u.1.val) (fun hb0 u hu ↦ ?_) (fun hb1 u hu ↦ ?_) <;>
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hw_supp ▸ hu) <;>
      have hv1 := Finset.mem_image_of_mem Prod.fst hv
    · rw [hzfst, hy, hb0, unitToIntervalRealization_pos_zero hmp, support_vertex,
        Finset.mem_singleton] at hv1
      simp [hv1]
    · rw [hzfst, hy, hb1, unitToIntervalRealization_pos_one hmp, support_vertex,
        Finset.mem_singleton] at hv1
      simp [hv1]
  · refine Subtype.ext ((rectTriangulationHomeomorph_apply_one_coe hm hn w).trans ?_)
    refine hcoord hn (fun u ↦ u.2.val) (fun hb0 u hu ↦ ?_) (fun hb1 u hu ↦ ?_) <;>
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hw_supp ▸ hu) <;>
      have hv2 := Finset.mem_image_of_mem Prod.snd hv
    · rw [hzsnd, hy, hb0, unitToIntervalRealization_pos_zero hnq, support_vertex,
        Finset.mem_singleton] at hv2
      simp [hv2]
    · rw [hzsnd, hy, hb1, unitToIntervalRealization_pos_one hnq, support_vertex,
        Finset.mem_singleton] at hv2
      simp [hv2]

namespace FaceSphere

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

/-- Dimension casts leave the induced generalized loop `|g ∘ E|` unchanged. -/
@[simp]
theorem toGenLoop_cast {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (g : FaceSphere X x₀ m n) :
    (g.cast hm hn).toTriangulatedSphere.toGenLoop = g.toTriangulatedSphere.toGenLoop := by
  subst hm; subst hn; rw [FaceSphere.cast_rfl]

/-- Trivial extensions preserve the boundary-relative homotopy class of `|g ∘ E|`:
`|(g ∘ (α_m^p × α_n^q)) ∘ E| ≃ |g ∘ E|` relative to `∂I²`. -/
theorem homotopic_toGenLoop_trivialExt {m n : ℕ} (g : FaceSphere X x₀ m n) (p q : ℕ) :
    GenLoop.Homotopic (g.trivialExt p q).toTriangulatedSphere.toGenLoop
      g.toTriangulatedSphere.toGenLoop := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [g.eq_const_of_zero_left, FaceSphere.const_trivialExt,
      FaceSphere.toTriangulatedSphere_const, FaceSphere.toTriangulatedSphere_const,
      TriangulatedSphere.toGenLoop_const, TriangulatedSphere.toGenLoop_const]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [g.eq_const_of_zero_right, FaceSphere.const_trivialExt,
      FaceSphere.toTriangulatedSphere_const, FaceSphere.toTriangulatedSphere_const,
      TriangulatedSphere.toGenLoop_const, TriangulatedSphere.toGenLoop_const]
  let δCube : C(I^(Fin 2), I^(Fin 2)) :=
    (rectTriangulationHomeomorph hm hn : C(_, _)).comp
      ((trivialExtTriangMap m n p q).realizationMap.comp
        (cubeToRectTriangulation (m + p) (n + q)))
  let HCube : C(unitInterval × I^(Fin 2), I^(Fin 2)) :=
    { toFun := fun s i ↦
        ⟨(1 - (s.1 : ℝ)) * (δCube s.2 i : ℝ) + (s.1 : ℝ) * (s.2 i : ℝ),
          unitInterval_convex_comb s.1 (δCube s.2 i) (s.2 i)⟩
      continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp
            (δCube.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))) _ }
  refine ⟨{
    toContinuousMap := g.toTriangulatedSphere.toGenLoop.1.comp HCube
    map_zero_left := fun y ↦ by
      have h0 : HCube (0, y) = δCube y := funext fun i ↦ Subtype.ext (by simp [HCube])
      change g.toTriangulatedSphere.toGenLoop (HCube (0, y)) =
        (g.trivialExt p q).toTriangulatedSphere.toGenLoop y
      rw [h0, TriangulatedSphere.toGenLoop_apply, TriangulatedSphere.toGenLoop_apply,
        g.toSimplicialMap_toTriangulatedSphere_trivialExt, SimplicialMap.realizationMap_comp]
      simp [δCube]
    map_one_left := fun y ↦ by
      have h1 : HCube (1, y) = y := funext fun i ↦ Subtype.ext (by simp [HCube])
      change g.toTriangulatedSphere.toGenLoop (HCube (1, y)) =
        g.toTriangulatedSphere.toGenLoop y
      rw [h1]
    prop' := fun t y hy ↦ by
      obtain ⟨i, hi⟩ := hy
      have hbd : HCube (t, y) ∈ Cube.boundary (Fin 2) := by
        refine ⟨i, ?_⟩
        rcases hi with hi0 | hi1
        · left
          have hδ0 : δCube y i = 0 := deltaCube_preserve_side hm hn y i 0 (Or.inl rfl) hi0
          exact Subtype.ext (by simp [HCube, hi0, hδ0])
        · right
          have hδ1 : δCube y i = 1 := deltaCube_preserve_side hm hn y i 1 (Or.inr rfl) hi1
          exact Subtype.ext (by simp [HCube, hi1, hδ1])
      change g.toTriangulatedSphere.toGenLoop (HCube (t, y)) =
        (g.trivialExt p q).toTriangulatedSphere.toGenLoop y
      rw [GenLoop.boundary g.toTriangulatedSphere.toGenLoop (HCube (t, y)) hbd,
        GenLoop.boundary (g.trivialExt p q).toTriangulatedSphere.toGenLoop y ⟨i, hi⟩] }⟩

/-- Contiguous face spheres have boundary-relative homotopic realizations `|g ∘ E| ≃ |g' ∘ E|`. -/
theorem AreContiguous.homotopic_toGenLoop {m n : ℕ} {g g' : FaceSphere X x₀ m n}
    (h : g.AreContiguous g') :
    GenLoop.Homotopic g.toTriangulatedSphere.toGenLoop g'.toTriangulatedSphere.toGenLoop :=
  TriangulatedSphere.homotopic_toGenLoop_of_areContiguous
    (TriangulatedSphere.areContiguous_def.mp h.toTriangulatedSphere)

/-- Contiguity-equivalent face spheres have boundary-relative homotopic realizations. -/
theorem ContiguityEquiv.homotopic_toGenLoop {m n : ℕ} {g g' : FaceSphere X x₀ m n}
    (h : g.ContiguityEquiv g') :
    GenLoop.Homotopic g.toTriangulatedSphere.toGenLoop g'.toTriangulatedSphere.toGenLoop := by
  rw [FaceSphere.contiguityEquiv_def] at h
  induction h with
  | refl => exact GenLoop.Homotopic.refl _
  | tail _ hbc ih => exact ih.trans hbc.homotopic_toGenLoop

end FaceSphere

/-- Extension-contiguity equivalent face spheres induce boundary-relative homotopic generalized
loops `|g₁ ∘ E| ≃ |g₂ ∘ E|`. -/
theorem ExtContiguityEquiv.homotopic_toGenLoop {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m₁ n₁ m₂ n₂ : ℕ}
    {g₁ : FaceSphere X x₀ m₁ n₁} {g₂ : FaceSphere X x₀ m₂ n₂}
    (h : ExtContiguityEquiv g₁ g₂) :
    GenLoop.Homotopic g₁.toTriangulatedSphere.toGenLoop g₂.toTriangulatedSphere.toGenLoop := by
  obtain ⟨r₁, r₂, s₁, s₂, hm, hn, hcont⟩ := extContiguityEquiv_def.mp h
  refine (g₁.homotopic_toGenLoop_trivialExt r₁ s₁).symm.trans ?_
  rw [← FaceSphere.toGenLoop_cast hm hn (g₁.trivialExt r₁ s₁)]
  exact hcont.homotopic_toGenLoop.trans (g₂.homotopic_toGenLoop_trivialExt r₂ s₂)

/-- The canonical map `Φ : FaceGroup X x₀ → π_ 2 (Realization X) (X.vertex x₀)` sending `[g]` to
`⟦|g ∘ E|⟧`. -/
def faceGroupToPi2Fun {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    FaceGroup X x₀ → π_ 2 (Realization X) (X.vertex x₀) :=
  FaceGroup.lift
    (fun g ↦ (⟦g.toTriangulatedSphere.toGenLoop⟧ : π_ 2 (Realization X) (X.vertex x₀)))
    fun h ↦ Quotient.sound h.homotopic_toGenLoop

@[simp]
theorem faceGroupToPi2Fun_mk {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι}
    {x₀ : ι} {m n : ℕ} (g : FaceSphere X x₀ m n) :
    faceGroupToPi2Fun X x₀ (FaceGroup.mk g) = ⟦g.toTriangulatedSphere.toGenLoop⟧ :=
  FaceGroup.lift_mk
    (F := fun g ↦ (⟦g.toTriangulatedSphere.toGenLoop⟧ : π_ 2 (Realization X) (X.vertex x₀)))
    (fun h ↦ Quotient.sound h.homotopic_toGenLoop) g

@[simp]
theorem faceGroupToPi2Fun_one {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι)
    (x₀ : ι) :
    faceGroupToPi2Fun X x₀ 1 = 1 := by
  rw [FaceGroup.one_eq_mk_const, faceGroupToPi2Fun_mk, FaceSphere.toTriangulatedSphere_const,
    TriangulatedSphere.toGenLoop_const, HomotopyGroup.one_def]

/-! ### 2. Homomorphism Property: Horizontal Concatenation and `GenLoop.transAt` -/

private def horizLeftTriangMap (m n : ℕ) :
    SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex
      (rectTriangulation (2 * m + 1) n).toPreAbstractSimplicialComplex := by
  let ιL : SimplicialMap (intervalComplex m) (intervalComplex (2 * m + 1)) :=
    { toFun := fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
      map_face' := fun τ hτ ↦ by
        obtain ⟨hne, hstep⟩ := mem_intervalComplex.mp hτ
        refine mem_intervalComplex.mpr ⟨hne.image _, ?_⟩
        simp only [Finset.forall_mem_image]
        intro a ha b hb; exact hstep a ha b hb }
  exact
    { toFun := fun p ↦ (ιL p.1, p.2)
      map_face' := fun τ hτ ↦ by
        rw [toPreAbstractSimplicialComplex_rectTriangulation,
          PreAbstractSimplicialComplex.mem_orderedProd_iff] at hτ ⊢
        refine ⟨?_, ?_, ?_⟩
        · simpa [Finset.image_image, Function.comp_def] using ιL.map_face hτ.1
        · simpa [Finset.image_image, Function.comp_def] using hτ.2.1
        · rw [Finset.coe_image]
          have hmono : Monotone (fun p : Fin (m + 1) × Fin (n + 1) ↦ (ιL p.1, p.2)) :=
            fun _ _ h ↦ ⟨Fin.le_def.mpr (Fin.le_def.mp h.1), h.2⟩
          exact hmono.isChain_image hτ.2.2 }

private def horizRightTriangMap (m n : ℕ) :
    SimplicialMap
      (rectTriangulation m n).toPreAbstractSimplicialComplex
      (rectTriangulation (2 * m + 1) n).toPreAbstractSimplicialComplex := by
  let ιR : SimplicialMap (intervalComplex m) (intervalComplex (2 * m + 1)) :=
    { toFun := fun i ↦ ⟨m + 1 + i.val, by have := i.isLt; omega⟩
      map_face' := fun τ hτ ↦ by
        obtain ⟨hne, hstep⟩ := mem_intervalComplex.mp hτ
        refine mem_intervalComplex.mpr ⟨hne.image _, ?_⟩
        simp only [Finset.forall_mem_image]
        intro a ha b hb; have := hstep a ha b hb; omega }
  exact
    { toFun := fun p ↦ (ιR p.1, p.2)
      map_face' := fun τ hτ ↦ by
        rw [toPreAbstractSimplicialComplex_rectTriangulation,
          PreAbstractSimplicialComplex.mem_orderedProd_iff] at hτ ⊢
        refine ⟨?_, ?_, ?_⟩
        · simpa [Finset.image_image, Function.comp_def] using ιR.map_face hτ.1
        · simpa [Finset.image_image, Function.comp_def] using hτ.2.1
        · rw [Finset.coe_image]
          have hmono : Monotone (fun p : Fin (m + 1) × Fin (n + 1) ↦ (ιR p.1, p.2)) :=
            fun _ _ h ↦
              ⟨Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp h.1) (m + 1)), h.2⟩
          exact hmono.isChain_image hτ.2.2 }

@[simp]
private lemma horizLeftTriangMap_apply (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    horizLeftTriangMap m n p = (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2) := by rfl

@[simp]
private lemma horizRightTriangMap_apply (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    horizRightTriangMap m n p = (⟨m + 1 + p.1.val, by have := p.1.isLt; omega⟩, p.2) := by rfl

private lemma sum_mapDomain_realization {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (z : Realization K) (w : β → ℝ) :
    ∑ b : β, (φ.realizationMap z).1 b * w b = ∑ a : α, z.1 a * w (φ a) := by
  rw [SimplicialMap.realizationMap_val]
  have h1 : (Finsupp.mapDomain φ z.1).sum (fun b r ↦ r * w b) =
      ∑ b : β, (Finsupp.mapDomain φ z.1) b * w b := Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  have h2 : z.1.sum (fun a r ↦ r * w (φ a)) = ∑ a : α, z.1 a * w (φ a) :=
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  rw [← h1, ← h2]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _)

private def horizClampLeft (m : ℕ) (u : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((2 * m + 1 : ℝ) / m) * (u : ℝ))

private def horizClampRight (m : ℕ) (u : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((2 * m + 1 : ℝ) / m) * (u : ℝ) - ((m + 1 : ℝ) / m))

private def horizReparam1D (m : ℕ) : C(unitInterval, unitInterval) where
  toFun u :=
    ⟨(1 / 2 : ℝ) * (horizClampLeft m u : ℝ) + (1 / 2 : ℝ) * (horizClampRight m u : ℝ),
      ⟨by
        have h1 := (horizClampLeft m u).2.1
        have h2 := (horizClampRight m u).2.1
        positivity,
       by
        have h1 := (horizClampLeft m u).2.2
        have h2 := (horizClampRight m u).2.2
        linarith⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcL : Continuous (fun u : unitInterval ↦ (horizClampLeft m u : ℝ)) :=
      continuous_subtype_val.comp
        (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val))
    have hcR : Continuous (fun u : unitInterval ↦ (horizClampRight m u : ℝ)) :=
      continuous_subtype_val.comp
        (continuous_projIcc.comp
          ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    exact (continuous_const.mul hcL).add (continuous_const.mul hcR)

private lemma horizReparam1D_zero {m : ℕ} (hm : 0 < m) : horizReparam1D m 0 = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL : horizClampLeft m 0 = 0 := by
    ext; simp [horizClampLeft]
  have hR : horizClampRight m 0 = 0 := by
    dsimp [horizClampRight]
    rw [mul_zero, zero_sub]
    exact Set.projIcc_of_le_left zero_le_one (neg_nonpos.mpr (by positivity))
  exact Subtype.ext (by
    change (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ = 0
    rw [hL, hR, Set.Icc.coe_zero]; ring)

private lemma horizReparam1D_one {m : ℕ} (hm : 0 < m) : horizReparam1D m 1 = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hL : horizClampLeft m 1 = 1 := by
    dsimp [horizClampLeft]
    rw [mul_one]
    exact Set.projIcc_of_right_le zero_le_one (by rw [le_div_iff₀ hm_pos]; linarith)
  have hR : horizClampRight m 1 = 1 := by
    dsimp [horizClampRight]
    have hval : ((2 * m + 1 : ℝ) / m) * 1 - ((m + 1 : ℝ) / m) = 1 := by
      field_simp; ring
    rw [hval]
    ext; simp
  exact Subtype.ext (by
    change (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ = 1
    rw [hL, hR, Set.Icc.coe_one]; ring)

private lemma transAt_zero_apply {α : Type*} [TopologicalSpace α] {x : α}
    (F₁ F₂ : Ω^ (Fin 2) α x) (y : I^(Fin 2)) :
    GenLoop.transAt (0 : Fin 2) F₁ F₂ y =
      if (y 0 : ℝ) ≤ 1 / 2 then
        F₁ (Function.update y 0 (Set.projIcc 0 1 zero_le_one (2 * (y 0 : ℝ))))
      else
        F₂ (Function.update y 0 (Set.projIcc 0 1 zero_le_one (2 * (y 0 : ℝ) - 1))) := by
  rfl

/-- For positive dimensions `0 < m` and `0 < n`, the horizontal side-by-side concatenation
`g₁ | g₂` realizes a generalized loop homotopic relative to `∂I²` to
`GenLoop.transAt 0 |g₁ ∘ E| |g₂ ∘ E|`. -/
theorem FaceSphere.homotopic_horizConcat_transAt {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (g₁ g₂ : FaceSphere X x₀ m n) :
    GenLoop.Homotopic (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toGenLoop
      (GenLoop.transAt (0 : Fin 2)
        g₁.toTriangulatedSphere.toGenLoop g₂.toTriangulatedSphere.toGenLoop) := by
  have hm' : 0 < 2 * m + 1 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm'_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.mpr hm'
  have hm'_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := hm'_pos.ne'
  have hm'_cast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  let F₁ := g₁.toTriangulatedSphere.toGenLoop
  let F₂ := g₂.toTriangulatedSphere.toGenLoop
  let T := GenLoop.transAt (0 : Fin 2) F₁ F₂
  let Φ : C(I^(Fin 2), I^(Fin 2)) :=
    { toFun := fun y i ↦ if i = 0 then horizReparam1D m (y 0) else y 1
      continuous_toFun := continuous_pi fun i ↦ by
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · simp only [↓reduceIte]
          exact (horizReparam1D m).continuous.comp (continuous_apply (0 : Fin 2))
        · simpa using continuous_apply (1 : Fin 2) }
  have hpt : ∀ y : I^(Fin 2),
      (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toGenLoop y = T (Φ y) := by
    intro y
    let u : unitInterval := y 0
    let v : unitInterval := y 1
    have hΦ0 : Φ y 0 = horizReparam1D m u := by rfl
    have hΦ1 : Φ y 1 = v := by rfl
    by_cases hL_le : (u : ℝ) ≤ (m : ℝ) / (2 * (m : ℝ) + 1)
    · have hr_lo : 0 ≤ ((2 * (m : ℝ) + 1) / m) * (u : ℝ) :=
        mul_nonneg (div_nonneg (by positivity) hm_pos.le) u.2.1
      have hr_hi : ((2 * (m : ℝ) + 1) / m) * (u : ℝ) ≤ 1 := by
        calc
          ((2 * (m : ℝ) + 1) / m) * (u : ℝ) ≤
              ((2 * (m : ℝ) + 1) / m) * ((m : ℝ) / (2 * (m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hL_le (div_nonneg (by positivity) hm_pos.le)
          _ = 1 := by field_simp
      have hclampL : (horizClampLeft m u : ℝ) = ((2 * (m : ℝ) + 1) / m) * (u : ℝ) := by
        dsimp [horizClampLeft]
        rw [Set.coe_projIcc, min_eq_right hr_hi, max_eq_right hr_lo]
      have hclampR : (horizClampRight m u : ℝ) = 0 := by
        dsimp [horizClampRight]
        rw [Set.coe_projIcc, max_eq_left]
        refine min_le_of_right_le ?_
        have h1 : 1 ≤ ((m : ℝ) + 1) / m := by rw [le_div_iff₀ hm_pos]; linarith
        linarith
      have hψ_val : (horizReparam1D m u : ℝ) = (1 / 2 : ℝ) * (horizClampLeft m u : ℝ) := by
        change (1 / 2 : ℝ) * (horizClampLeft m u : ℝ) +
          (1 / 2 : ℝ) * (horizClampRight m u : ℝ) = _
        rw [hclampR]; ring
      have hψ_le : (Φ y 0 : ℝ) ≤ 1 / 2 := by
        rw [hΦ0, hψ_val]; linarith [(horizClampLeft m u).2.2]
      have h2ψ : Set.projIcc 0 1 zero_le_one (2 * (Φ y 0 : ℝ)) = horizClampLeft m u := by
        ext; rw [Set.coe_projIcc, hΦ0, hψ_val]
        have h2 : 2 * ((1 / 2 : ℝ) * (horizClampLeft m u : ℝ)) = (horizClampLeft m u : ℝ) := by
          ring
        rw [h2, min_eq_right (horizClampLeft m u).2.2, max_eq_right (horizClampLeft m u).2.1]
      let yL : I^(Fin 2) := Function.update (Φ y) 0 (horizClampLeft m u)
      have hT_eq : T (Φ y) = F₁ yL := by
        dsimp only [T]
        rw [transAt_zero_apply, ite_eq_left_iff.mpr fun h ↦ absurd hψ_le h, h2ψ]
      rw [hT_eq]
      have hyL0 : (yL 0 : ℝ) = ((2 * (m : ℝ) + 1) / m) * (u : ℝ) := by
        simp [yL, hclampL]
      have hyL1 : yL 1 = v := by simp [yL, hΦ1]
      have hreal_eq : (horizLeftTriangMap m n).realizationMap (cubeToRectTriangulation m n yL) =
          cubeToRectTriangulation (2 * m + 1) n y := by
        apply (rectTriangulationHomeomorph hm' hn).injective
        rw [rectTriangulationHomeomorph_cubeToRectTriangulation hm' hn]
        ext i
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · rw [rectTriangulationHomeomorph_apply_zero_coe hm' hn,
            sum_mapDomain_realization (horizLeftTriangMap m n)]
          have hsum_scale :
              ∑ q : Fin (m + 1) × Fin (n + 1),
                (cubeToRectTriangulation m n yL).1 q *
                  ((((horizLeftTriangMap m n q).1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)) =
              ((m : ℝ) / (2 * (m : ℝ) + 1)) *
                ∑ q : Fin (m + 1) × Fin (n + 1),
                  (cubeToRectTriangulation m n yL).1 q * ((q.1 : ℝ) / m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [horizLeftTriangMap_apply, hm'_cast]
            field_simp
          rw [hsum_scale, ← rectTriangulationHomeomorph_apply_zero_coe hm hn,
            rectTriangulationHomeomorph_cubeToRectTriangulation hm hn, hyL0]
          change ((m : ℝ) / (2 * (m : ℝ) + 1)) * (((2 * (m : ℝ) + 1) / m) * (u : ℝ)) = (u : ℝ)
          field_simp
        · rw [rectTriangulationHomeomorph_apply_one_coe hm' hn,
            sum_mapDomain_realization (horizLeftTriangMap m n)]
          have hsum_id :
              ∑ q : Fin (m + 1) × Fin (n + 1),
                (cubeToRectTriangulation m n yL).1 q *
                  ((((horizLeftTriangMap m n q).2 : ℕ) : ℝ) / n) =
              ∑ q : Fin (m + 1) × Fin (n + 1),
                (cubeToRectTriangulation m n yL).1 q * ((q.2 : ℝ) / n) :=
            Finset.sum_congr rfl fun _ _ ↦ rfl
          rw [hsum_id, ← rectTriangulationHomeomorph_apply_one_coe hm hn,
            rectTriangulationHomeomorph_cubeToRectTriangulation hm hn, hyL1]
      have hcomp_eq :
          (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toSimplicialMap.comp
            (horizLeftTriangMap m n) = g₁.toTriangulatedSphere.toSimplicialMap := by
        refine DFunLike.ext _ _ fun q ↦ ?_
        have hq := Nat.lt_succ_iff.mp q.1.isLt
        simp [FaceSphere.horizConcat_apply, hq]
      dsimp only [F₁]
      rw [TriangulatedSphere.toGenLoop_apply, TriangulatedSphere.toGenLoop_apply,
        ← hreal_eq, ← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp, hcomp_eq]
    · by_cases hR_ge : ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ≤ (u : ℝ)
      · have hs_lo : 0 ≤ ((2 * (m : ℝ) + 1) / m) * (u : ℝ) - ((m : ℝ) + 1) / m := by
          have hmul : ((2 * (m : ℝ) + 1) / m) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) ≤
              ((2 * (m : ℝ) + 1) / m) * (u : ℝ) :=
            mul_le_mul_of_nonneg_left hR_ge (div_nonneg (by positivity) hm_pos.le)
          have hcancel : ((2 * (m : ℝ) + 1) / m) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) =
              ((m : ℝ) + 1) / m := by field_simp
          linarith
        have hs_hi : ((2 * (m : ℝ) + 1) / m) * (u : ℝ) - ((m : ℝ) + 1) / m ≤ 1 := by
          have hmul : ((2 * (m : ℝ) + 1) / m) * (u : ℝ) ≤ ((2 * (m : ℝ) + 1) / m) * 1 :=
            mul_le_mul_of_nonneg_left u.2.2 (div_nonneg (by positivity) hm_pos.le)
          have h1 : ((2 * (m : ℝ) + 1) / m) * 1 - ((m : ℝ) + 1) / m = 1 := by field_simp; ring
          linarith
        have hclampL : (horizClampLeft m u : ℝ) = 1 := by
          dsimp [horizClampLeft]
          rw [Set.coe_projIcc, min_eq_left, max_eq_right zero_le_one]
          linarith [show 1 ≤ ((m : ℝ) + 1) / m by rw [le_div_iff₀ hm_pos]; linarith]
        have hclampR : (horizClampRight m u : ℝ) =
            ((2 * (m : ℝ) + 1) / m) * (u : ℝ) - ((m : ℝ) + 1) / m := by
          dsimp [horizClampRight]
          rw [Set.coe_projIcc, min_eq_right hs_hi, max_eq_right hs_lo]
        have hψ_val : (horizReparam1D m u : ℝ) =
            1 / 2 + (1 / 2 : ℝ) * (horizClampRight m u : ℝ) := by
          change (1 / 2 : ℝ) * (horizClampLeft m u : ℝ) +
            (1 / 2 : ℝ) * (horizClampRight m u : ℝ) = _
          rw [hclampL]; ring
        let yR : I^(Fin 2) := Function.update (Φ y) 0 (horizClampRight m u)
        have hT_eq : T (Φ y) = F₂ yR := by
          dsimp only [T]
          rw [transAt_zero_apply]
          split_ifs with hle
          · have hs0 : horizClampRight m u = 0 := Subtype.ext (by
              simp only [Set.Icc.coe_zero]
              have := (horizClampRight m u).2.1
              rw [hΦ0, hψ_val] at hle; linarith)
            have h1_eq : Set.projIcc 0 1 zero_le_one (2 * (Φ y 0 : ℝ)) = 1 := by
              ext; rw [hΦ0, hψ_val, hs0, Set.Icc.coe_zero, mul_zero, add_zero,
                Set.coe_projIcc, Set.Icc.coe_one]
              norm_num
            rw [h1_eq, GenLoop.boundary F₁ _ ⟨0, Or.inr (by simp)⟩,
              GenLoop.boundary F₂ yR ⟨0, Or.inl (by simp [yR, hs0])⟩]
          · have h2ψ : Set.projIcc 0 1 zero_le_one (2 * (Φ y 0 : ℝ) - 1) =
                horizClampRight m u := by
              ext; rw [Set.coe_projIcc, hΦ0, hψ_val]
              have h2 : 2 * (1 / 2 + (1 / 2 : ℝ) * (horizClampRight m u : ℝ)) - 1 =
                  (horizClampRight m u : ℝ) := by ring
              rw [h2, min_eq_right (horizClampRight m u).2.2,
                max_eq_right (horizClampRight m u).2.1]
            rw [h2ψ]
        rw [hT_eq]
        have hyR0 : (yR 0 : ℝ) = ((2 * (m : ℝ) + 1) / m) * (u : ℝ) - ((m : ℝ) + 1) / m := by
          simp [yR, hclampR]
        have hyR1 : yR 1 = v := by simp [yR, hΦ1]
        have hzR_sum : ∑ q : Fin (m + 1) × Fin (n + 1),
            (cubeToRectTriangulation m n yR).1 q = 1 := by
          have hs := Realization.sum_eq_one (rectTriangulation m n)
            (cubeToRectTriangulation m n yR)
          rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
        have hreal_eq : (horizRightTriangMap m n).realizationMap
            (cubeToRectTriangulation m n yR) = cubeToRectTriangulation (2 * m + 1) n y := by
          apply (rectTriangulationHomeomorph hm' hn).injective
          rw [rectTriangulationHomeomorph_cubeToRectTriangulation hm' hn]
          ext i
          rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
          · rw [rectTriangulationHomeomorph_apply_zero_coe hm' hn,
              sum_mapDomain_realization (horizRightTriangMap m n)]
            have hsum_aff :
                ∑ q : Fin (m + 1) × Fin (n + 1),
                  (cubeToRectTriangulation m n yR).1 q *
                    ((((horizRightTriangMap m n q).1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)) =
                (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) *
                  (∑ q : Fin (m + 1) × Fin (n + 1), (cubeToRectTriangulation m n yR).1 q) +
                ((m : ℝ) / (2 * (m : ℝ) + 1)) *
                  (∑ q : Fin (m + 1) × Fin (n + 1),
                    (cubeToRectTriangulation m n yR).1 q * ((q.1 : ℝ) / m)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              simp only [horizRightTriangMap_apply, hm'_cast, Nat.cast_add, Nat.cast_one]
              field_simp
            rw [hsum_aff, hzR_sum, mul_one, ← rectTriangulationHomeomorph_apply_zero_coe hm hn,
              rectTriangulationHomeomorph_cubeToRectTriangulation hm hn, hyR0]
            change ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) +
              ((m : ℝ) / (2 * (m : ℝ) + 1)) *
                (((2 * (m : ℝ) + 1) / m) * (u : ℝ) - ((m : ℝ) + 1) / m) = (u : ℝ)
            field_simp; ring
          · rw [rectTriangulationHomeomorph_apply_one_coe hm' hn,
              sum_mapDomain_realization (horizRightTriangMap m n)]
            have hsum_id :
                ∑ q : Fin (m + 1) × Fin (n + 1),
                  (cubeToRectTriangulation m n yR).1 q *
                    ((((horizRightTriangMap m n q).2 : ℕ) : ℝ) / n) =
                ∑ q : Fin (m + 1) × Fin (n + 1),
                  (cubeToRectTriangulation m n yR).1 q * ((q.2 : ℝ) / n) :=
              Finset.sum_congr rfl fun _ _ ↦ rfl
            rw [hsum_id, ← rectTriangulationHomeomorph_apply_one_coe hm hn,
              rectTriangulationHomeomorph_cubeToRectTriangulation hm hn, hyR1]
        have hcomp_eq :
            (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toSimplicialMap.comp
              (horizRightTriangMap m n) = g₂.toTriangulatedSphere.toSimplicialMap := by
          refine DFunLike.ext _ _ fun q ↦ ?_
          have hnot : ¬ (m + 1 + q.1.val ≤ m) := by omega
          simp only [SimplicialMap.comp_apply, horizRightTriangMap_apply,
            TriangulatedSphere.toSimplicialMap_apply, FaceSphere.toTriangulatedSphere_apply,
            FaceSphere.horizConcat_apply, hnot, ↓reduceDIte]
          exact congrArg g₂ (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
        dsimp only [F₂]
        rw [TriangulatedSphere.toGenLoop_apply, TriangulatedSphere.toGenLoop_apply,
          ← hreal_eq, ← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp, hcomp_eq]
      · -- Middle buffer strip: `m / (2m + 1) < u < (m + 1) / (2m + 1)`
        have hu_gt : (m : ℝ) / (2 * (m : ℝ) + 1) < (u : ℝ) := lt_of_not_ge hL_le
        have hu_lt : (u : ℝ) < ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := lt_of_not_ge hR_ge
        have hclampL : (horizClampLeft m u : ℝ) = 1 := by
          dsimp [horizClampLeft]
          rw [Set.coe_projIcc, min_eq_left, max_eq_right zero_le_one]
          have hmul : ((2 * (m : ℝ) + 1) / m) * ((m : ℝ) / (2 * (m : ℝ) + 1)) <
              ((2 * (m : ℝ) + 1) / m) * (u : ℝ) :=
            mul_lt_mul_of_pos_left hu_gt (div_pos (by positivity) hm_pos)
          have h1 : ((2 * (m : ℝ) + 1) / m) * ((m : ℝ) / (2 * (m : ℝ) + 1)) = 1 := by field_simp
          linarith
        have hclampR : (horizClampRight m u : ℝ) = 0 := by
          dsimp [horizClampRight]
          rw [Set.coe_projIcc, max_eq_left]
          refine min_le_of_right_le ?_
          have hmul : ((2 * (m : ℝ) + 1) / m) * (u : ℝ) <
              ((2 * (m : ℝ) + 1) / m) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hu_lt (div_pos (by positivity) hm_pos)
          have hcancel : ((2 * (m : ℝ) + 1) / m) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) =
              ((m : ℝ) + 1) / m := by field_simp
          linarith
        have hψ_half : (Φ y 0 : ℝ) = 1 / 2 := by
          rw [hΦ0]
          change (1 / 2 : ℝ) * (horizClampLeft m u : ℝ) +
            (1 / 2 : ℝ) * (horizClampRight m u : ℝ) = 1 / 2
          rw [hclampL, hclampR]; ring
        have hT_x0 : T (Φ y) = X.vertex x₀ := by
          dsimp only [T]
          rw [transAt_zero_apply, ite_eq_left_iff.mpr fun h ↦ absurd hψ_half.le h]
          have h1_eq : Set.projIcc 0 1 zero_le_one (2 * (Φ y 0 : ℝ)) = 1 := by
            ext; rw [hψ_half, Set.coe_projIcc, Set.Icc.coe_one]; norm_num
          rw [h1_eq]
          exact GenLoop.boundary F₁ _ ⟨0, Or.inr (by simp)⟩
        rw [hT_x0]
        let x := unitToIntervalRealization (2 * m + 1) u
        have hx_sum : ∑ i : Fin (2 * m + 2), x.1 i * (i : ℝ) = (2 * (m : ℝ) + 1) * (u : ℝ) := by
          have h := congrArg (fun w : unitInterval ↦ ((2 * m + 1 : ℕ) : ℝ) * (w : ℝ))
            (intervalRealizationHomeomorph_unitToIntervalRealization hm' u)
          simp only [intervalRealizationHomeomorph_apply_coe, Finset.mul_sum] at h
          rw [← hm'_cast, ← h]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [x]; field_simp
        have hx_lo : (m : ℝ) < ∑ i : Fin (2 * m + 2), x.1 i * (i : ℝ) := by
          rw [hx_sum]
          have h := mul_lt_mul_of_pos_left hu_gt (show (0 : ℝ) < 2 * (m : ℝ) + 1 by positivity)
          have hc : (2 * (m : ℝ) + 1) * ((m : ℝ) / (2 * (m : ℝ) + 1)) = (m : ℝ) := by field_simp
          linarith
        have hx_hi : ∑ i : Fin (2 * m + 2), x.1 i * (i : ℝ) < (m : ℝ) + 1 := by
          rw [hx_sum]
          have h := mul_lt_mul_of_pos_left hu_lt (show (0 : ℝ) < 2 * (m : ℝ) + 1 by positivity)
          have hc : (2 * (m : ℝ) + 1) * (((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) = (m : ℝ) + 1 := by
            field_simp
          linarith
        have hx_supp : ∀ a ∈ x.1.support, a.val = m ∨ a.val = m + 1 := by
          rcases intervalAsc_realization_decomp x with
              ⟨_, hsx⟩ | ⟨k, hk0_pos, hk1_nn, hk_sum, hk_sub, hsx⟩
          · exfalso
            rw [hsx, hm'_cast] at hx_hi
            linarith
          · rw [hsx] at hx_lo hx_hi
            have hk1_lt : x.1 k.succ < 1 := by linarith
            have hk_ge_r : (m : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hk_lt_r : (k.val : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hkm_eq : k.val = m := by
              have h1 : m < k.val + 1 := by exact_mod_cast hk_ge_r
              have h2 : k.val < m + 1 := by exact_mod_cast hk_lt_r
              omega
            intro a ha
            rcases Finset.mem_insert.mp (hk_sub ha) with rfl | ha'
            · exact Or.inl hkm_eq
            · rw [Finset.mem_singleton.mp ha']
              exact Or.inr (by simp [hkm_eq])
        let z := cubeToRectTriangulation (2 * m + 1) n y
        have hzfst : z.1.support.image Prod.fst = x.1.support := by
          rw [← support_fst_rectTriangulationProdHomeomorph,
            rectTriangulationProdHomeomorph_cubeToRectTriangulation]
        have himg : ((FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toSimplicialMap
            |>.realizationMap z).1.support = {x₀} := by
          rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
          refine Finset.Subset.antisymm (fun w hw ↦ ?_) ?_
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
            rw [Finset.mem_singleton, TriangulatedSphere.toSimplicialMap_apply,
              FaceSphere.toTriangulatedSphere_apply, FaceSphere.horizConcat_apply]
            have hp1_mem : p.1 ∈ x.1.support := hzfst ▸ Finset.mem_image_of_mem Prod.fst hp
            rcases hx_supp p.1 hp1_mem with hpm | hpm1
            · split_ifs with hle
              · rw [show (⟨p.1.val, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hpm,
                  g₁.apply_last_left]
              · omega
            · split_ifs with hle
              · omega
              · rw [show (⟨p.1.val - (m + 1), _⟩ : Fin (m + 1)) = 0 from
                  Fin.ext (by dsimp; omega), g₂.apply_zero_left]
          · obtain ⟨p, hp⟩ :=
              ((rectTriangulation (2 * m + 1) n).isRelLowerSet_faces (support_mem _ z)).1
            rw [Finset.singleton_subset_iff]
            have hp_eq :
                (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toSimplicialMap p = x₀ := by
              rw [TriangulatedSphere.toSimplicialMap_apply, FaceSphere.toTriangulatedSphere_apply,
                FaceSphere.horizConcat_apply]
              rcases hx_supp p.1 (hzfst ▸ Finset.mem_image_of_mem Prod.fst hp) with hpm | hpm1
              · split_ifs with hle
                · rw [show (⟨p.1.val, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hpm,
                    g₁.apply_last_left]
                · omega
              · split_ifs with hle
                · omega
                · rw [show (⟨p.1.val - (m + 1), _⟩ : Fin (m + 1)) = 0 from
                    Fin.ext (by dsimp; omega), g₂.apply_zero_left]
            exact Finset.mem_image.mpr ⟨p, hp, hp_eq⟩
        rw [TriangulatedSphere.toGenLoop_apply]
        exact Realization.eq_vertex_of_support_eq X _ himg
  let HΦ : C(unitInterval × I^(Fin 2), I^(Fin 2)) :=
    { toFun := fun s i ↦
        ⟨(1 - (s.1 : ℝ)) * (Φ s.2 i : ℝ) + (s.1 : ℝ) * (s.2 i : ℝ),
          unitInterval_convex_comb s.1 (Φ s.2 i) (s.2 i)⟩
      continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp
            (Φ.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))) _ }
  refine ⟨{
    toContinuousMap := T.1.comp HΦ
    map_zero_left := fun y ↦ by
      have h0 : HΦ (0, y) = Φ y := funext fun i ↦ Subtype.ext (by simp [HΦ])
      change T (HΦ (0, y)) = (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toGenLoop y
      rw [h0, hpt y]
    map_one_left := fun y ↦ by
      have h1 : HΦ (1, y) = y := funext fun i ↦ Subtype.ext (by simp [HΦ])
      change T (HΦ (1, y)) = T y
      rw [h1]
    prop' := fun t y hy ↦ by
      obtain ⟨i, hi⟩ := hy
      have hbd : HΦ (t, y) ∈ Cube.boundary (Fin 2) := by
        refine ⟨i, ?_⟩
        rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
        · rcases hi with hi0 | hi1
          · left
            have hΦ0 : Φ y 0 = 0 := by
              change horizReparam1D m (y 0) = 0; rw [hi0]; exact horizReparam1D_zero hm
            exact Subtype.ext (by simp [HΦ, hi0, hΦ0])
          · right
            have hΦ1 : Φ y 0 = 1 := by
              change horizReparam1D m (y 0) = 1; rw [hi1]; exact horizReparam1D_one hm
            exact Subtype.ext (by simp [HΦ, hi1, hΦ1])
        · rcases hi with hi0 | hi1
          · left; exact Subtype.ext (by simp [HΦ, Φ, hi0])
          · right; exact Subtype.ext (by simp [HΦ, Φ, hi1])
      change T (HΦ (t, y)) = (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toGenLoop y
      rw [GenLoop.boundary T (HΦ (t, y)) hbd,
        GenLoop.boundary (FaceSphere.horizConcat g₁ g₂).toTriangulatedSphere.toGenLoop y
          ⟨i, hi⟩] }⟩

/-- `faceGroupToPi2Fun` preserves group multiplication:
`Φ([g₁] · [g₂]) = Φ([g₁]) · Φ([g₂])`. -/
theorem faceGroupToPi2Fun_mul {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι)
    (x₀ : ι) (a b : FaceGroup X x₀) :
    faceGroupToPi2Fun X x₀ (a * b) =
      faceGroupToPi2Fun X x₀ a * faceGroupToPi2Fun X x₀ b := by
  refine FaceGroup.ind (fun {m₁ n₁} f₁ ↦ FaceGroup.ind (fun {m₂ n₂} f₂ ↦ ?_) b) a
  let M := m₁ + m₂ + 1
  let N := n₁ + n₂ + 1
  have hM : 0 < M := by omega
  have hN : 0 < N := by omega
  let g₁ : FaceSphere X x₀ M N :=
    (f₁.trivialExt (m₂ + 1) (n₂ + 1)).cast (by omega) (by omega)
  let g₂ : FaceSphere X x₀ M N :=
    (f₂.trivialExt (m₁ + 1) (n₁ + 1)).cast (by omega) (by omega)
  have hmk₁ : FaceGroup.mk f₁ = FaceGroup.mk g₁ := by
    dsimp only [g₁]
    rw [FaceGroup.mk_cast, FaceGroup.mk_eq_mk_iff]
    exact (ExtContiguityEquiv.of_trivialExt f₁ (m₂ + 1) (n₂ + 1)).symm
  have hmk₂ : FaceGroup.mk f₂ = FaceGroup.mk g₂ := by
    dsimp only [g₂]
    rw [FaceGroup.mk_cast, FaceGroup.mk_eq_mk_iff]
    exact (ExtContiguityEquiv.of_trivialExt f₂ (m₁ + 1) (n₁ + 1)).symm
  rw [hmk₁, hmk₂, FaceGroup.mk_mul_mk,
    FaceGroup.mk_eq_mk_iff.mpr (FaceSphere.extContiguityEquiv_mul_horizConcat g₁ g₂),
    faceGroupToPi2Fun_mk, faceGroupToPi2Fun_mk, faceGroupToPi2Fun_mk]
  refine Eq.trans ?_
    ((HomotopyGroup.mul_spec (N := Fin 2) (i := (0 : Fin 2))
      (p := g₂.toTriangulatedSphere.toGenLoop)
      (q := g₁.toTriangulatedSphere.toGenLoop)).symm.trans
      (@mul_comm (π_ 2 (Realization X) (X.vertex x₀)) _
        ⟦g₂.toTriangulatedSphere.toGenLoop⟧ ⟦g₁.toTriangulatedSphere.toGenLoop⟧))
  exact Quotient.sound (FaceSphere.homotopic_horizConcat_transAt hM hN g₁ g₂)

/-- `faceGroupToPi2Fun` bundled as a group homomorphism `FaceGroup X x₀ →* π_ 2 |X| x₀`. -/
def faceGroupToPi2Hom {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    FaceGroup X x₀ →* π_ 2 (Realization X) (X.vertex x₀) where
  toFun := faceGroupToPi2Fun X x₀
  map_one' := faceGroupToPi2Fun_one X x₀
  map_mul' := faceGroupToPi2Fun_mul X x₀

@[simp]
theorem faceGroupToPi2Hom_mk {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι}
    {x₀ : ι} {m n : ℕ} (g : FaceSphere X x₀ m n) :
    faceGroupToPi2Hom X x₀ (FaceGroup.mk g) = ⟦g.toTriangulatedSphere.toGenLoop⟧ := by
  change faceGroupToPi2Fun X x₀ (FaceGroup.mk g) = ⟦g.toTriangulatedSphere.toGenLoop⟧
  exact faceGroupToPi2Fun_mk g

/-! ### 3. Surjectivity, Injectivity, and the Canonical Group Isomorphism -/

/-- Digitalizing a triangulated sphere `g : (I_{m, n}, ∂I_{m, n}) → (X, x₀)` produces a face
sphere `[D_g]` whose image under `Φ` is `⟦|g|⟧`. -/
theorem faceGroupToPi2Fun_mk_digitalize {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : TriangulatedSphere X x₀ m n) :
    faceGroupToPi2Fun X x₀ (FaceGroup.mk (digitalize g)) = ⟦g.toGenLoop⟧ := by
  rw [faceGroupToPi2Fun_mk]
  refine Quotient.sound ?_
  have h1 : GenLoop.Homotopic (digitalize g).toTriangulatedSphere.toGenLoop
      g.compGamma.toGenLoop :=
    TriangulatedSphere.homotopic_toGenLoop_of_areContiguous
      (TriangulatedSphere.areContiguous_def.mp (areContiguous_compGamma_digitalize g).symm)
  exact h1.trans (homotopic_toGenLoop_compGamma g)

/-- Surjectivity of `Φ : FaceGroup X x₀ →* π_ 2 (Realization X) (X.vertex x₀)`. -/
theorem surjective_faceGroupToPi2Hom {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    Function.Surjective (faceGroupToPi2Hom X x₀) := by
  intro y
  refine Quotient.inductionOn y fun f ↦ ?_
  obtain ⟨m, _, g, _, hhom⟩ := exists_simplicialApproximation f
  refine ⟨FaceGroup.mk (digitalize g), ?_⟩
  change faceGroupToPi2Fun X x₀ (FaceGroup.mk (digitalize g)) = ⟦f⟧
  rw [faceGroupToPi2Fun_mk_digitalize]
  exact Quotient.sound hhom

/-- Injectivity of `Φ : FaceGroup X x₀ →* π_ 2 (Realization X) (X.vertex x₀)`. -/
theorem injective_faceGroupToPi2Hom {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    Function.Injective (faceGroupToPi2Hom X x₀) := by
  refine (injective_iff_map_eq_one (faceGroupToPi2Hom X x₀)).mpr fun a ↦ ?_
  refine FaceGroup.ind (fun {m n} g ↦ ?_) a
  intro hmap
  have hconst_loop :
      (FaceSphere.const X x₀ m n).toTriangulatedSphere.toGenLoop = GenLoop.const := by
    rw [FaceSphere.toTriangulatedSphere_const, TriangulatedSphere.toGenLoop_const]
  have hq :
      (⟦g.toTriangulatedSphere.toGenLoop⟧ : π_ 2 (Realization X) (X.vertex x₀)) =
        (⟦(FaceSphere.const X x₀ m n).toTriangulatedSphere.toGenLoop⟧ :
          π_ 2 (Realization X) (X.vertex x₀)) := by
    rw [← faceGroupToPi2Hom_mk, hmap, HomotopyGroup.one_def, ← hconst_loop]
  have hhom : GenLoop.Homotopic g.toTriangulatedSphere.toGenLoop
      (FaceSphere.const X x₀ m n).toTriangulatedSphere.toGenLoop :=
    Quotient.exact hq
  obtain ⟨k, hk, _, hpair⟩ := exists_subdivide_sameContiguityClassPair_of_homotopic hhom
  have hsub_ce :
      (g.toTriangulatedSphere.subdivide k hk).ContiguityEquiv
        ((FaceSphere.const X x₀ m n).toTriangulatedSphere.subdivide k hk) :=
    TriangulatedSphere.contiguityEquiv_iff_sameContiguityClassPair.mpr hpair
  have hconst_sub :
      (FaceSphere.const X x₀ m n).toTriangulatedSphere.subdivide k hk =
        TriangulatedSphere.const X x₀ (k * m) (k * n) := by
    ext p; simp
  rw [hconst_sub] at hsub_ce
  let gBar : FaceSphere X x₀ (k * m) (k * n) :=
    (g.trivialExt (m * (k - 1)) (n * (k - 1))).cast
      (subdivideMulEq k m hk) (subdivideMulEq k n hk)
  have hgBar_ce : gBar.toTriangulatedSphere.ContiguityEquiv
      (TriangulatedSphere.const X x₀ (k * m) (k * n)) :=
    (g.contiguityEquiv_subdivide_toTriangulatedSphere k hk).symm.trans hsub_ce
  have hdig_ce : (digitalize gBar.toTriangulatedSphere).ContiguityEquiv
      (FaceSphere.const X x₀ (2 * (k * m) + 1) (2 * (k * n) + 1)) := by
    simpa only [digitalize_const] using hgBar_ce.digitalize
  have hext_gBar : ExtContiguityEquiv g gBar :=
    (ExtContiguityEquiv.of_trivialExt g (m * (k - 1)) (n * (k - 1))).symm.trans
      (ExtContiguityEquiv.of_cast (subdivideMulEq k m hk) (subdivideMulEq k n hk) _).symm
  have hext_const :
      ExtContiguityEquiv g (FaceSphere.const X x₀ (2 * (k * m) + 1) (2 * (k * n) + 1)) :=
    hext_gBar.trans
      ((extContiguityEquiv_digitalize_toTriangulatedSphere gBar).symm.trans
        (ExtContiguityEquiv.of_contiguityEquiv hdig_ce))
  rw [← FaceGroup.mk_const (X := X) (x₀ := x₀) (2 * (k * m) + 1) (2 * (k * n) + 1),
    FaceGroup.mk_eq_mk_iff]
  exact hext_const

/-- The canonical group isomorphism `F(X, x₀) ≃* π₂(|X|, x₀)` between the combinatorial face
group of a based abstract simplicial complex `(X, x₀)` and the topological second homotopy group
of its spatial realization `|X|`. -/
def faceGroupMulEquivPi2 {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    FaceGroup X x₀ ≃* π_ 2 (Realization X) (X.vertex x₀) :=
  MulEquiv.ofBijective (faceGroupToPi2Hom X x₀)
    ⟨injective_faceGroupToPi2Hom X x₀, surjective_faceGroupToPi2Hom X x₀⟩

@[simp]
theorem faceGroupMulEquivPi2_mk {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι}
    {x₀ : ι} {m n : ℕ} (g : FaceSphere X x₀ m n) :
    faceGroupMulEquivPi2 X x₀ (FaceGroup.mk g) = ⟦g.toTriangulatedSphere.toGenLoop⟧ := by
  change faceGroupToPi2Hom X x₀ (FaceGroup.mk g) = ⟦g.toTriangulatedSphere.toGenLoop⟧
  exact faceGroupToPi2Hom_mk g

@[simp]
theorem faceGroupMulEquivPi2_symm_mk {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : TriangulatedSphere X x₀ m n) :
    (faceGroupMulEquivPi2 X x₀).symm ⟦f.toGenLoop⟧ = FaceGroup.mk (digitalize f) :=
  (faceGroupMulEquivPi2 X x₀).symm_apply_eq.mpr (faceGroupToPi2Fun_mk_digitalize f).symm

end

end Papers.arxiv_2503_23651
end
