module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles with $2π/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22696.Defs

/-!
# Convex Measure-Coverage, Region-Partition Gluing, and $k^2$-Subdivision of Similar Triangles

This module provides the geometric dissection engine for `arXiv:2512.22696v4`:

* `isTriangleDissection_of_convex_of_sum_volume_eq`: any finite collection of triangles with
  pairwise disjoint open interiors inside a compact convex set $S \subseteq \mathbb{R}^2$ whose
  areas sum to $\mathrm{volume.real}(S)$ covers $S$ and forms a triangle dissection of $S$.
* `disjoint_interior_convexHull_of_affineMap_le_of_le`: affine-hyperplane separation of open
  interiors of convex hulls.
* `tilesInto_of_convex_partition`, `tilesInto_of_binary_partition`,
  `tilesInto_of_ternary_partition`: gluing tilings across a finite convex region partition of $S$.
* `tilesInto_scaled_triangle`: every planar triangle $t$ with Euclidean side lengths
  $(k a, k b, k c)$ ($k \in \mathbb{N}, k > 0$) dissects into $k^2$ congruent triangles of side
  lengths $(a, b, c)$.
-/

public section

open MeasureTheory Module Set EuclideanGeometry
open scoped EuclideanGeometry Real Matrix

namespace Papers.arxiv_2512_22696

/-! ### Section 1: Convex Measure-Coverage and Region-Partition Gluing -/

/-- **Measure-coverage criterion for compact convex planar sets**: if `S ⊆ ℝ²` is a closed,
bounded, convex set and `T` is a nonempty finite collection of triangles in `S` with pairwise
disjoint open interiors whose areas sum to `volume.real S`, then `T` covers `S` and forms a
triangle dissection of `S`. -/
theorem isTriangleDissection_of_convex_of_sum_volume_eq
    {S : Set Plane} (hconv : Convex ℝ S) (hclosed : IsClosed S) (hbdd : Bornology.IsBounded S)
    {T : Finset (Affine.Triangle ℝ Plane)} (hT_ne : T.Nonempty)
    (hsub : ∀ t ∈ T, t.closedInterior ⊆ S)
    (hdisj : (T : Set (Affine.Triangle ℝ Plane)).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior))
    (hsum : ∑ t ∈ T, t.volume = volume.real S) :
    IsTriangleDissection S T := by
  refine ⟨hdisj, Subset.antisymm (iUnion₂_subset hsub) fun x hx ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hT_ne
  have hint_ne : (interior S).Nonempty := by
    have h0 : (interior t₀.closedInterior).Nonempty :=
      t₀.convexHull_eq_closedInterior ▸ t₀.nonempty_interior_convexHull
    exact h0.mono (interior_mono (hsub t₀ ht₀))
  have hcl_int : closure (interior S) = S := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint_ne, hclosed.closure_eq]
  let U : Set Plane := ⋃ t ∈ T, t.closedInterior
  have hU_closed : IsClosed U := isClosed_biUnion_finset fun t _ ↦ t.isClosed_closedInterior
  have hU_sub : U ⊆ S := iUnion₂_subset hsub
  by_contra hxU
  rw [← hcl_int] at hx
  obtain ⟨y, hy_compl, hy_open⟩ := mem_closure_iff.mp hx Uᶜ hU_closed.isOpen_compl hxU
  let V : Set Plane := interior S ∩ Uᶜ
  have hV_open : IsOpen V := isOpen_interior.inter hU_closed.isOpen_compl
  have hV_sub : V ⊆ S := inter_subset_left.trans interior_subset
  have hfin_S : volume S ≠ ⊤ := hbdd.measure_lt_top.ne
  have hV_pos : 0 < volume.real V := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hV_open.measure_pos volume ⟨y, hy_open, hy_compl⟩).ne'
      (ne_top_of_le_ne_top hfin_S (measure_mono hV_sub))
  have hUV_disj : Disjoint U V := disjoint_left.mpr fun _ hzU hzV ↦ hzV.2 hzU
  have hUV_meas : volume.real U + volume.real V = volume.real (U ∪ V) :=
    (measureReal_union hUV_disj hV_open.measurableSet
      (ne_top_of_le_ne_top hfin_S (measure_mono hU_sub))
      (ne_top_of_le_ne_top hfin_S (measure_mono hV_sub))).symm
  have hUV_le : volume.real (U ∪ V) ≤ volume.real S :=
    measureReal_mono (union_subset hU_sub hV_sub) hfin_S
  have hU_vol : volume.real U = volume.real S := by
    rw [← hsum]
    rw [measureReal_biUnion_finset₀
      (fun t₁ ht₁ t₂ ht₂ hne ↦ by
        have hsub' : t₁.closedInterior ∩ t₂.closedInterior ⊆
            frontier t₁.closedInterior ∪ frontier t₂.closedInterior := by
          rintro z ⟨hz₁, hz₂⟩
          by_cases h1 : z ∈ interior t₁.closedInterior
          · by_cases h2 : z ∈ interior t₂.closedInterior
            · exact (disjoint_left.mp (hdisj ht₁ ht₂ hne) h1 h2).elim
            · exact Or.inr ⟨t₂.isClosed_closedInterior.closure_eq.symm ▸ hz₂, h2⟩
          · exact Or.inl ⟨t₁.isClosed_closedInterior.closure_eq.symm ▸ hz₁, h1⟩
        refine measure_mono_null hsub' (measure_union_null ?_ ?_)
        · rw [← t₁.convexHull_eq_closedInterior]
          exact Affine.Triangle.volume_frontier_convexHull_eq_zero t₁
        · rw [← t₂.convexHull_eq_closedInterior]
          exact Affine.Triangle.volume_frontier_convexHull_eq_zero t₂)
      (fun t _ ↦ (Affine.Simplex.measurableSet_closedInterior t).nullMeasurableSet)
      (fun t _ ↦ t.isCompact_closedInterior.measure_lt_top.ne)]
    exact Finset.sum_congr rfl fun t _ ↦
      (Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin t).symm
  linarith

/-- **Hyperplane separation of convex-hull interiors**: if an affine functional `L` satisfies
`L ≤ c` on `V₁` with strict inequality at some vertex `v ∈ V₁`, and `c ≤ L` on `V₂`, then
`interior (convexHull ℝ V₁)` and `interior (convexHull ℝ V₂)` are disjoint. -/
theorem disjoint_interior_convexHull_of_affineMap_le_of_le
    {V₁ V₂ : Set Plane} (L : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (h₁ : ∀ v ∈ V₁, L v ≤ c) (h₁_lt : ∃ v ∈ V₁, L v < c)
    (h₂ : ∀ v ∈ V₂, c ≤ L v) :
    Disjoint (interior (convexHull ℝ V₁)) (interior (convexHull ℝ V₂)) := by
  obtain ⟨v₀, hv₀, hlt₀⟩ := h₁_lt
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hsub₁ : V₁ ⊆ L ⁻¹' Iic c := fun v hv ↦ h₁ v hv
  have hsub₂ : V₂ ⊆ L ⁻¹' Ici c := fun v hv ↦ h₂ v hv
  have hle₁ : ∀ y ∈ convexHull ℝ V₁, L y ≤ c :=
    convexHull_min hsub₁ ((convex_Iic c).affine_preimage L)
  have hge₂ : ∀ y ∈ convexHull ℝ V₂, c ≤ L y :=
    convexHull_min hsub₂ ((convex_Ici c).affine_preimage L)
  have hlt : L x < c :=
    Convex.lt_of_mem_interior_of_affineMap_le L hle₁ ⟨v₀, subset_convexHull ℝ V₁ hv₀, hlt₀⟩ hx₁
  have hge : c ≤ L x := hge₂ x (interior_subset hx₂)
  linarith

/-- **Convex region-partition gluing for `TilesInto`**: if a compact convex region `S` contains a
finite family of subregions `R : ι → Set Plane` with pairwise disjoint open interiors such that
each `R i` tiles into `N i` copies of `(a, b, c)` (with `∑ i, N i > 0` and each tile having volume
`√3 / 4 * (a * b)`), and `volume.real S = (∑ i, N i) * (√3 / 4 * (a * b))`, then
`TilesInto S (∑ i, N i) a b c`. -/
theorem tilesInto_of_convex_partition {ι : Type*} [Fintype ι]
    {S : Set Plane} (hconv : Convex ℝ S) (hclosed : IsClosed S) (hbdd : Bornology.IsBounded S)
    (R : ι → Set Plane) (N : ι → ℕ) {a b c : ℝ}
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < ∑ i : ι, N i)
    (hsub : ∀ i : ι, R i ⊆ S)
    (hdisj : (univ : Set ι).PairwiseDisjoint (fun i ↦ interior (R i)))
    (htile : ∀ i : ι, TilesInto (R i) (N i) a b c)
    (hvol_S : volume.real S = ((∑ i : ι, N i : ℕ) : ℝ) * (Real.sqrt 3 / 4 * (a * b))) :
    TilesInto S (∑ i : ι, N i) a b c := by
  classical
  have htile' : ∀ i : ι, ∃ D : Finset (Affine.Triangle ℝ Plane),
      IsTriangleDissection (R i) D ∧ D.card = N i ∧ ∀ t ∈ D, HasSideLengths t a b c :=
    fun i ↦ tilesInto_iff.mp (htile i)
  choose D hD_dissect hD_card hD_side using htile'
  have hpair_D : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint D := fun i _ j _ hne ↦
    Finset.disjoint_left.mpr fun t hti htj ↦ by
      obtain ⟨x, hx⟩ : (interior t.closedInterior).Nonempty :=
        t.convexHull_eq_closedInterior ▸ t.nonempty_interior_convexHull
      exact disjoint_left.mp (hdisj (mem_univ i) (mem_univ j) hne)
        (interior_mono ((hD_dissect i).subset_of_mem hti) hx)
        (interior_mono ((hD_dissect j).subset_of_mem htj) hx)
  let T := Finset.univ.biUnion D
  have hT_card : T.card = ∑ i : ι, N i := by
    rw [Finset.card_biUnion hpair_D]
    exact Finset.sum_congr rfl fun i _ ↦ hD_card i
  have hT_ne : T.Nonempty := Finset.card_pos.mp (hT_card.symm ▸ hN_pos)
  have hT_sub : ∀ t ∈ T, t.closedInterior ⊆ S := fun t ht ↦ by
    obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp ht
    exact ((hD_dissect i).subset_of_mem hti).trans (hsub i)
  have hT_disj : (T : Set (Affine.Triangle ℝ Plane)).PairwiseDisjoint
      (fun t ↦ interior t.closedInterior) := fun t₁ ht₁ t₂ ht₂ hne ↦ by
    obtain ⟨i₁, _, ht₁D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨i₂, _, ht₂D⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂)
    by_cases hieq : i₁ = i₂
    · subst hieq; exact (hD_dissect i₁).1 ht₁D ht₂D hne
    · exact (hdisj (mem_univ i₁) (mem_univ i₂) hieq).mono
        (interior_mono ((hD_dissect i₁).subset_of_mem ht₁D))
        (interior_mono ((hD_dissect i₂).subset_of_mem ht₂D))
  have hT_side : ∀ t ∈ T, HasSideLengths t a b c := fun t ht ↦ by
    obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp ht
    exact hD_side i t hti
  have hT_sum : ∑ t ∈ T, t.volume = volume.real S := by
    rw [Finset.sum_congr rfl (fun t ht ↦ hvol_tile t (hT_side t ht)),
      Finset.sum_const, hT_card, nsmul_eq_mul, hvol_S]
  exact tilesInto_iff.mpr ⟨T, isTriangleDissection_of_convex_of_sum_volume_eq hconv hclosed hbdd
    hT_ne hT_sub hT_disj hT_sum, hT_card, hT_side⟩

/-! ### Section 2: $k^2$-Subdivision of Any Scaled Copy of a Tile Triangle -/

private noncomputable def gridPt (t : Affine.Triangle ℝ Plane) (k : ℕ) (u w : ℝ) : Plane :=
  t.points 0 + (u / (k : ℝ)) • (t.points 1 - t.points 0) +
    (w / (k : ℝ)) • (t.points 2 - t.points 0)

private lemma gridPt_sub (t : Affine.Triangle ℝ Plane) (k : ℕ) (u₁ w₁ u₂ w₂ : ℝ) :
    gridPt t k u₁ w₁ - gridPt t k u₂ w₂ =
      ((u₁ - u₂) / (k : ℝ)) • (t.points 1 - t.points 0) +
        ((w₁ - w₂) / (k : ℝ)) • (t.points 2 - t.points 0) := by
  dsimp [gridPt]; rw [sub_div, sub_div]; module

private lemma gridPt_mem_closedInterior (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (huw : u + w ≤ k) :
    gridPt t k u w ∈ t.closedInterior := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let c : Fin 3 → ℝ := ![1 - (u + w) / k, u / k, w / k]
  have hc_sum : ∑ i : Fin 3, c i = 1 := by
    rw [Fin.sum_univ_three]
    change (1 - (u + w) / (k : ℝ)) + u / (k : ℝ) + w / (k : ℝ) = 1
    ring
  have hcomb : Finset.univ.affineCombination ℝ t.points c = gridPt t k u w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hc_sum, Fin.sum_univ_three]
    change (1 - (u + w) / (k : ℝ)) • t.points 0 + (u / (k : ℝ)) • t.points 1 +
      (w / (k : ℝ)) • t.points 2 = gridPt t k u w
    dsimp [gridPt]
    rw [add_div]; module
  rw [← hcomb, t.affineCombination_mem_closedInterior_iff hc_sum]
  have hc_nn : ∀ i : Fin 3, 0 ≤ c i := fun i ↦ by
    fin_cases i
    · exact sub_nonneg.mpr ((div_le_one hk_pos).mpr huw)
    · exact div_nonneg hu hk_pos.le
    · exact div_nonneg hw hk_pos.le
  exact fun i ↦ ⟨hc_nn i,
    Finset.single_le_sum (fun j _ ↦ hc_nn j) (Finset.mem_univ i) |>.trans_eq hc_sum⟩

private lemma areaForm_tri_ne_zero (t : Affine.Triangle ℝ Plane) :
    stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0) ≠ 0 :=
  (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (t.points 0) (t.points 1) (t.points 2)).mpr <|
    (show ![t.points 0, t.points 1, t.points 2] = t.points from
      funext fun i ↦ by fin_cases i <;> rfl) ▸ t.independent

private noncomputable def gridSubTri (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    (p : Fin k × Fin k) : Affine.Triangle ℝ Plane :=
  let u : ℝ := if p.1.1 + p.2.1 < k then (p.1.1 : ℝ) else ((k - 1 - p.1.1 : ℕ) : ℝ)
  let w : ℝ := if p.1.1 + p.2.1 < k then (p.2.1 : ℝ) else ((k - 1 - p.2.1 : ℕ) : ℝ)
  let p₀ : Plane := if p.1.1 + p.2.1 < k then gridPt t k u w else gridPt t k (u + 1) (w + 1)
  let p₁ : Plane := if p.1.1 + p.2.1 < k then gridPt t k (u + 1) w else gridPt t k u (w + 1)
  let p₂ : Plane := if p.1.1 + p.2.1 < k then gridPt t k u (w + 1) else gridPt t k (u + 1) w
  ⟨![p₀, p₁, p₂],
    (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p₀ p₁ p₂).mp <| by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      change stdPlaneOrientation.areaForm (p₁ - p₀) (p₂ - p₀) ≠ 0
      dsimp [p₀, p₁, p₂]
      split_ifs with hlt
      · have h1 : gridPt t k (u + 1) w - gridPt t k u w =
            (1 / (k : ℝ)) • (t.points 1 - t.points 0) := by
          rw [gridPt_sub, add_sub_cancel_left, sub_self, zero_div, zero_smul, add_zero]
        have h2 : gridPt t k u (w + 1) - gridPt t k u w =
            (1 / (k : ℝ)) • (t.points 2 - t.points 0) := by
          rw [gridPt_sub, add_sub_cancel_left, sub_self, zero_div, zero_smul, zero_add]
        rw [h1, h2]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_ne_zero (div_ne_zero one_ne_zero hk_ne)
          (mul_ne_zero (div_ne_zero one_ne_zero hk_ne) (areaForm_tri_ne_zero t))
      · have h1 : gridPt t k u (w + 1) - gridPt t k (u + 1) (w + 1) =
            (-1 / (k : ℝ)) • (t.points 1 - t.points 0) := by
          rw [gridPt_sub, sub_add_cancel_left, sub_self, zero_div, zero_smul, add_zero]
        have h2 : gridPt t k (u + 1) w - gridPt t k (u + 1) (w + 1) =
            (-1 / (k : ℝ)) • (t.points 2 - t.points 0) := by
          rw [gridPt_sub, sub_add_cancel_left, sub_self, zero_div, zero_smul, zero_add]
        rw [h1, h2]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hk_ne)
          (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hk_ne)
            (areaForm_tri_ne_zero t))⟩

private lemma gridSubTri_volume (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    (p : Fin k × Fin k) :
    (gridSubTri t hk p).volume = t.volume / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← (gridSubTri t hk p).abs_signedArea_toPolygon_eq_volume stdPlaneOrientation,
    ← t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation,
    Polygon.signedArea_three, Polygon.signedArea_three]
  let A := stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0)
  let u : ℝ := if p.1.1 + p.2.1 < k then (p.1.1 : ℝ) else ((k - 1 - p.1.1 : ℕ) : ℝ)
  let w : ℝ := if p.1.1 + p.2.1 < k then (p.2.1 : ℝ) else ((k - 1 - p.2.1 : ℕ) : ℝ)
  have h1 : gridPt t k (u + 1) w - gridPt t k u w =
      (1 / (k : ℝ)) • (t.points 1 - t.points 0) := by
    rw [gridPt_sub, add_sub_cancel_left, sub_self, zero_div, zero_smul, add_zero]
  have h2 : gridPt t k u (w + 1) - gridPt t k u w =
      (1 / (k : ℝ)) • (t.points 2 - t.points 0) := by
    rw [gridPt_sub, add_sub_cancel_left, sub_self, zero_div, zero_smul, zero_add]
  have h3 : gridPt t k u (w + 1) - gridPt t k (u + 1) (w + 1) =
      (-1 / (k : ℝ)) • (t.points 1 - t.points 0) := by
    rw [gridPt_sub, sub_add_cancel_left, sub_self, zero_div, zero_smul, add_zero]
  have h4 : gridPt t k (u + 1) w - gridPt t k (u + 1) (w + 1) =
      (-1 / (k : ℝ)) • (t.points 2 - t.points 0) := by
    rw [gridPt_sub, sub_add_cancel_left, sub_self, zero_div, zero_smul, zero_add]
  have harea : stdPlaneOrientation.areaForm
      ((gridSubTri t hk p).points 1 - (gridSubTri t hk p).points 0)
      ((gridSubTri t hk p).points 2 - (gridSubTri t hk p).points 0) =
      A / (k : ℝ) ^ 2 := by
    change stdPlaneOrientation.areaForm
      ((if p.1.1 + p.2.1 < k then gridPt t k (u + 1) w else gridPt t k u (w + 1)) -
        (if p.1.1 + p.2.1 < k then gridPt t k u w else gridPt t k (u + 1) (w + 1)))
      ((if p.1.1 + p.2.1 < k then gridPt t k u (w + 1) else gridPt t k (u + 1) w) -
        (if p.1.1 + p.2.1 < k then gridPt t k u w else gridPt t k (u + 1) (w + 1))) =
      A / (k : ℝ) ^ 2
    split_ifs with hlt
    · rw [h1, h2]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, A]; ring
    · rw [h3, h4]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, A]; ring
  change |2⁻¹ * stdPlaneOrientation.areaForm
    ((gridSubTri t hk p).points 1 - (gridSubTri t hk p).points 0)
    ((gridSubTri t hk p).points 2 - (gridSubTri t hk p).points 0)| = |2⁻¹ * A| / (k : ℝ) ^ 2
  rw [harea, show 2⁻¹ * (A / (k : ℝ) ^ 2) = (2⁻¹ * A) / (k : ℝ) ^ 2 by ring,
    abs_div, abs_of_pos (sq_pos_of_pos hk_pos)]

private lemma gridSubTri_hasSideLengths (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    {a b c : ℝ} (ht : HasSideLengths t (k * a) (k * b) (k * c)) (p : Fin k × Fin k) :
    HasSideLengths (gridSubTri t hk p) a b c := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h10 : dist ((gridSubTri t hk p).points 1) ((gridSubTri t hk p).points 0) =
      (k : ℝ)⁻¹ * dist (t.points 1) (t.points 0) := by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [gridSubTri]
    split_ifs
    · rw [gridPt_sub, add_sub_cancel_left, sub_self, zero_div, zero_smul, add_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hk_pos), one_div]
    · rw [gridPt_sub, sub_add_cancel_left, sub_self, zero_div, zero_smul, add_zero,
        norm_smul, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (div_pos one_pos hk_pos),
        one_div]
  have h20 : dist ((gridSubTri t hk p).points 2) ((gridSubTri t hk p).points 0) =
      (k : ℝ)⁻¹ * dist (t.points 2) (t.points 0) := by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [gridSubTri]
    split_ifs
    · rw [gridPt_sub, add_sub_cancel_left, sub_self, zero_div, zero_smul, zero_add,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hk_pos), one_div]
    · rw [gridPt_sub, sub_add_cancel_left, sub_self, zero_div, zero_smul, zero_add,
        norm_smul, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (div_pos one_pos hk_pos),
        one_div]
  have h12 : dist ((gridSubTri t hk p).points 1) ((gridSubTri t hk p).points 2) =
      (k : ℝ)⁻¹ * dist (t.points 1) (t.points 2) := by
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [gridSubTri]
    split_ifs
    · rw [gridPt_sub, add_sub_cancel_left, sub_add_cancel_left,
        show (1 / (k : ℝ)) • (t.points 1 - t.points 0) +
          (-1 / (k : ℝ)) • (t.points 2 - t.points 0) =
          (k : ℝ)⁻¹ • (t.points 1 - t.points 2) by rw [one_div, neg_div, ← one_div]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
    · rw [gridPt_sub, sub_add_cancel_left, add_sub_cancel_left,
        show (-1 / (k : ℝ)) • (t.points 1 - t.points 0) +
          (1 / (k : ℝ)) • (t.points 2 - t.points 0) =
          (-(k : ℝ)⁻¹) • (t.points 1 - t.points 2) by rw [one_div, neg_div]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hk_pos)]
  have hdist : ∀ i j : Fin 3,
      dist ((gridSubTri t hk p).points i) ((gridSubTri t hk p).points j) =
        (k : ℝ)⁻¹ * dist (t.points i) (t.points j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp
    · change dist ((gridSubTri t hk p).points 0) ((gridSubTri t hk p).points 1) =
        (k : ℝ)⁻¹ * dist (t.points 0) (t.points 1)
      rw [dist_comm, h10, dist_comm (t.points 1)]
    · change dist ((gridSubTri t hk p).points 0) ((gridSubTri t hk p).points 2) =
        (k : ℝ)⁻¹ * dist (t.points 0) (t.points 2)
      rw [dist_comm, h20, dist_comm (t.points 2)]
    · exact h10
    · simp
    · exact h12
    · exact h20
    · change dist ((gridSubTri t hk p).points 2) ((gridSubTri t hk p).points 1) =
        (k : ℝ)⁻¹ * dist (t.points 2) (t.points 1)
      rw [dist_comm, h12, dist_comm (t.points 1)]
    · simp
  rcases hasSideLengths_iff.mp ht with ⟨σ, ha, hb, hc⟩
  refine hasSideLengths_iff.mpr ⟨σ, ?_, ?_, ?_⟩
  · rw [hdist, ha, inv_mul_cancel_left₀ hk_ne]
  · rw [hdist, hb, inv_mul_cancel_left₀ hk_ne]
  · rw [hdist, hc, inv_mul_cancel_left₀ hk_ne]

private lemma gridSubTri_subset_closedInterior (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    (p : Fin k × Fin k) :
    (gridSubTri t hk p).closedInterior ⊆ t.closedInterior := by
  rw [← (gridSubTri t hk p).convexHull_eq_closedInterior, ← t.convexHull_eq_closedInterior]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨r, rfl⟩
  rw [t.convexHull_eq_closedInterior]
  dsimp [gridSubTri]
  split_ifs with hlt
  · have hle : (p.1.1 : ℝ) + (p.2.1 : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    fin_cases r
    · exact gridPt_mem_closedInterior t hk (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith)
    · exact gridPt_mem_closedInterior t hk (by positivity) (Nat.cast_nonneg _) (by linarith)
    · exact gridPt_mem_closedInterior t hk (Nat.cast_nonneg _) (by positivity) (by linarith)
  · have hi : p.1.1 ≤ k - 1 := Nat.le_sub_one_of_lt p.1.2
    have hj : p.2.1 ≤ k - 1 := Nat.le_sub_one_of_lt p.2.2
    have hsum : (k - 1 - p.1.1) + (k - 1 - p.2.1) + 2 ≤ k := by omega
    have hsum_r : ((k - 1 - p.1.1 : ℕ) : ℝ) + ((k - 1 - p.2.1 : ℕ) : ℝ) + 2 ≤ k := by
      exact_mod_cast hsum
    fin_cases r
    · exact gridPt_mem_closedInterior t hk (by positivity) (by positivity) (by linarith)
    · exact gridPt_mem_closedInterior t hk (Nat.cast_nonneg _) (by positivity) (by linarith)
    · exact gridPt_mem_closedInterior t hk (by positivity) (Nat.cast_nonneg _) (by linarith)

private noncomputable def baryL1 (t : Affine.Triangle ℝ Plane) (k : ℕ) : Plane →ᵃ[ℝ] ℝ :=
  let A := stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0)
  AffineMap.mk'
    (fun x ↦ -(k : ℝ) * A⁻¹ *
      stdPlaneOrientation.areaForm (t.points 2 - t.points 0) (x - t.points 0))
    ((-(k : ℝ) * A⁻¹) • stdPlaneOrientation.areaForm (t.points 2 - t.points 0))
    (t.points 0)
    (fun x ↦ by simp [smul_eq_mul, vsub_eq_sub])

private noncomputable def baryL2 (t : Affine.Triangle ℝ Plane) (k : ℕ) : Plane →ᵃ[ℝ] ℝ :=
  let A := stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0)
  AffineMap.mk'
    (fun x ↦ (k : ℝ) * A⁻¹ *
      stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (x - t.points 0))
    (((k : ℝ) * A⁻¹) • stdPlaneOrientation.areaForm (t.points 1 - t.points 0))
    (t.points 0)
    (fun x ↦ by simp [smul_eq_mul, vsub_eq_sub])

private noncomputable def baryL12 (t : Affine.Triangle ℝ Plane) (k : ℕ) : Plane →ᵃ[ℝ] ℝ :=
  let A := stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0)
  let ω₁ := stdPlaneOrientation.areaForm (t.points 2 - t.points 0)
  let ω₂ := stdPlaneOrientation.areaForm (t.points 1 - t.points 0)
  AffineMap.mk'
    (fun x ↦ baryL1 t k x + baryL2 t k x)
    ((-(k : ℝ) * A⁻¹) • ω₁ + ((k : ℝ) * A⁻¹) • ω₂)
    (t.points 0)
    (fun x ↦ by
      change (-(k : ℝ) * A⁻¹ * ω₁ (x - t.points 0) + (k : ℝ) * A⁻¹ * ω₂ (x - t.points 0)) =
        (-(k : ℝ) * A⁻¹ * ω₁ (x - t.points 0) + (k : ℝ) * A⁻¹ * ω₂ (x - t.points 0)) +
        (-(k : ℝ) * A⁻¹ * ω₁ (t.points 0 - t.points 0) +
          (k : ℝ) * A⁻¹ * ω₂ (t.points 0 - t.points 0))
      simp)

private lemma baryL1_gridPt (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k) (u w : ℝ) :
    baryL1 t k (gridPt t k u w) = u := by
  let A := stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0)
  have hA : A ≠ 0 := areaForm_tri_ne_zero t
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  change -(k : ℝ) * A⁻¹ * stdPlaneOrientation.areaForm (t.points 2 - t.points 0)
    (gridPt t k u w - t.points 0) = u
  have hsub : gridPt t k u w - t.points 0 =
      (u / (k : ℝ)) • (t.points 1 - t.points 0) + (w / (k : ℝ)) • (t.points 2 - t.points 0) := by
    dsimp [gridPt]; module
  rw [hsub, map_add, map_smul, map_smul, Orientation.areaForm_apply_self, smul_zero, add_zero,
    stdPlaneOrientation.areaForm_swap (t.points 2 - t.points 0) (t.points 1 - t.points 0),
    smul_eq_mul]
  change -(k : ℝ) * A⁻¹ * (u / (k : ℝ) * -A) = u
  field_simp

private lemma baryL2_gridPt (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k) (u w : ℝ) :
    baryL2 t k (gridPt t k u w) = w := by
  let A := stdPlaneOrientation.areaForm (t.points 1 - t.points 0) (t.points 2 - t.points 0)
  have hA : A ≠ 0 := areaForm_tri_ne_zero t
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  change (k : ℝ) * A⁻¹ * stdPlaneOrientation.areaForm (t.points 1 - t.points 0)
    (gridPt t k u w - t.points 0) = w
  have hsub : gridPt t k u w - t.points 0 =
      (u / (k : ℝ)) • (t.points 1 - t.points 0) + (w / (k : ℝ)) • (t.points 2 - t.points 0) := by
    dsimp [gridPt]; module
  rw [hsub, map_add, map_smul, map_smul, Orientation.areaForm_apply_self, smul_zero, zero_add,
    smul_eq_mul]
  change (k : ℝ) * A⁻¹ * (w / (k : ℝ) * A) = w
  field_simp

private lemma baryL12_gridPt (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k) (u w : ℝ) :
    baryL12 t k (gridPt t k u w) = u + w := by
  change baryL1 t k (gridPt t k u w) + baryL2 t k (gridPt t k u w) = u + w
  rw [baryL1_gridPt t hk, baryL2_gridPt t hk]

private lemma gridSubTri_baryL1_bounds (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    (p : Fin k × Fin k) :
    let u : ℝ := if p.1.1 + p.2.1 < k then (p.1.1 : ℝ) else ((k - 1 - p.1.1 : ℕ) : ℝ)
    (∀ r : Fin 3, u ≤ baryL1 t k ((gridSubTri t hk p).points r)) ∧
    (∀ r : Fin 3, baryL1 t k ((gridSubTri t hk p).points r) ≤ u + 1) ∧
    (∃ r : Fin 3, baryL1 t k ((gridSubTri t hk p).points r) < u + 1) := by
  intro u
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · fin_cases r <;> dsimp [gridSubTri, u] <;> split_ifs <;> rw [baryL1_gridPt t hk] <;> linarith
  · fin_cases r <;> dsimp [gridSubTri, u] <;> split_ifs <;> rw [baryL1_gridPt t hk] <;> linarith
  · by_cases hlt : p.1.1 + p.2.1 < k
    · refine ⟨0, ?_⟩
      change baryL1 t k (if p.1.1 + p.2.1 < k then gridPt t k u _ else _) < u + 1
      simp only [hlt, ↓reduceIte, baryL1_gridPt t hk]; linarith
    · refine ⟨1, ?_⟩
      change baryL1 t k (if p.1.1 + p.2.1 < k then _ else gridPt t k u _) < u + 1
      simp only [hlt, ↓reduceIte, baryL1_gridPt t hk]; linarith

private lemma gridSubTri_baryL2_bounds (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    (p : Fin k × Fin k) :
    let w : ℝ := if p.1.1 + p.2.1 < k then (p.2.1 : ℝ) else ((k - 1 - p.2.1 : ℕ) : ℝ)
    (∀ r : Fin 3, w ≤ baryL2 t k ((gridSubTri t hk p).points r)) ∧
    (∀ r : Fin 3, baryL2 t k ((gridSubTri t hk p).points r) ≤ w + 1) ∧
    (∃ r : Fin 3, baryL2 t k ((gridSubTri t hk p).points r) < w + 1) := by
  intro w
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · fin_cases r <;> dsimp [gridSubTri, w] <;> split_ifs <;> rw [baryL2_gridPt t hk] <;> linarith
  · fin_cases r <;> dsimp [gridSubTri, w] <;> split_ifs <;> rw [baryL2_gridPt t hk] <;> linarith
  · by_cases hlt : p.1.1 + p.2.1 < k
    · refine ⟨0, ?_⟩
      change baryL2 t k (if p.1.1 + p.2.1 < k then gridPt t k _ w else _) < w + 1
      simp only [hlt, ↓reduceIte, baryL2_gridPt t hk]; linarith
    · refine ⟨2, ?_⟩
      change baryL2 t k (if p.1.1 + p.2.1 < k then _ else gridPt t k _ w) < w + 1
      simp only [hlt, ↓reduceIte, baryL2_gridPt t hk]; linarith

private lemma gridSubTri_baryL12_up (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    {p : Fin k × Fin k} (hp : p.1.1 + p.2.1 < k) :
    (∀ r : Fin 3, baryL12 t k ((gridSubTri t hk p).points r) ≤ (p.1.1 : ℝ) + (p.2.1 : ℝ) + 1) ∧
    baryL12 t k ((gridSubTri t hk p).points 0) < (p.1.1 : ℝ) + (p.2.1 : ℝ) + 1 := by
  refine ⟨fun r ↦ ?_, ?_⟩
  · fin_cases r
    · change baryL12 t k (if p.1.1 + p.2.1 < k then gridPt t k _ _ else _) ≤ _
      simp only [hp, ↓reduceIte, baryL12_gridPt t hk]; linarith
    · change baryL12 t k (if p.1.1 + p.2.1 < k then gridPt t k _ _ else _) ≤ _
      simp only [hp, ↓reduceIte, baryL12_gridPt t hk]; linarith
    · change baryL12 t k (if p.1.1 + p.2.1 < k then gridPt t k _ _ else _) ≤ _
      simp only [hp, ↓reduceIte, baryL12_gridPt t hk]; linarith
  · change baryL12 t k (if p.1.1 + p.2.1 < k then gridPt t k _ _ else _) < _
    simp only [hp, ↓reduceIte, baryL12_gridPt t hk]; linarith

private lemma gridSubTri_baryL12_down (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    {p : Fin k × Fin k} (hp : ¬ (p.1.1 + p.2.1 < k)) :
    ∀ r : Fin 3,
      ((k - 1 - p.1.1 : ℕ) : ℝ) + ((k - 1 - p.2.1 : ℕ) : ℝ) + 1 ≤
        baryL12 t k ((gridSubTri t hk p).points r) := by
  intro r
  fin_cases r
  · change _ ≤ baryL12 t k (if p.1.1 + p.2.1 < k then _ else gridPt t k _ _)
    simp only [hp, ↓reduceIte, baryL12_gridPt t hk]; linarith
  · change _ ≤ baryL12 t k (if p.1.1 + p.2.1 < k then _ else gridPt t k _ _)
    simp only [hp, ↓reduceIte, baryL12_gridPt t hk]; linarith
  · change _ ≤ baryL12 t k (if p.1.1 + p.2.1 < k then _ else gridPt t k _ _)
    simp only [hp, ↓reduceIte, baryL12_gridPt t hk]; linarith

private lemma gridSubTri_disjoint_interior (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k) :
    Pairwise fun p q : Fin k × Fin k ↦
      Disjoint (interior (gridSubTri t hk p).closedInterior)
        (interior (gridSubTri t hk q).closedInterior) := by
  intro p q hpq
  let up : ℕ := if p.1.1 + p.2.1 < k then p.1.1 else k - 1 - p.1.1
  let wp : ℕ := if p.1.1 + p.2.1 < k then p.2.1 else k - 1 - p.2.1
  let uq : ℕ := if q.1.1 + q.2.1 < k then q.1.1 else k - 1 - q.1.1
  let wq : ℕ := if q.1.1 + q.2.1 < k then q.2.1 else k - 1 - q.2.1
  have hBp := gridSubTri_baryL1_bounds t hk p
  have hBq := gridSubTri_baryL1_bounds t hk q
  have hWp := gridSubTri_baryL2_bounds t hk p
  have hWq := gridSubTri_baryL2_bounds t hk q
  have hup_eq : (if p.1.1 + p.2.1 < k then (p.1.1 : ℝ) else ((k - 1 - p.1.1 : ℕ) : ℝ)) = up := by
    dsimp [up]; split_ifs <;> rfl
  have huq_eq : (if q.1.1 + q.2.1 < k then (q.1.1 : ℝ) else ((k - 1 - q.1.1 : ℕ) : ℝ)) = uq := by
    dsimp [uq]; split_ifs <;> rfl
  have hwp_eq : (if p.1.1 + p.2.1 < k then (p.2.1 : ℝ) else ((k - 1 - p.2.1 : ℕ) : ℝ)) = wp := by
    dsimp [wp]; split_ifs <;> rfl
  have hwq_eq : (if q.1.1 + q.2.1 < k then (q.2.1 : ℝ) else ((k - 1 - q.2.1 : ℕ) : ℝ)) = wq := by
    dsimp [wq]; split_ifs <;> rfl
  by_cases hu : up ≠ uq
  · rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hle : (up : ℝ) + 1 ≤ (uq : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
        (gridSubTri t hk p) (gridSubTri t hk q) (baryL1 t k) ((up : ℝ) + 1)
        (fun r ↦ by have := hBp.2.1 r; rwa [hup_eq] at this)
        (by obtain ⟨r, hr⟩ := hBp.2.2; exact ⟨r, by rwa [hup_eq] at hr⟩)
        (fun r ↦ by have := hBq.1 r; rw [huq_eq] at this; linarith)
    · have hle : (uq : ℝ) + 1 ≤ (up : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact (Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
        (gridSubTri t hk q) (gridSubTri t hk p) (baryL1 t k) ((uq : ℝ) + 1)
        (fun r ↦ by have := hBq.2.1 r; rwa [huq_eq] at this)
        (by obtain ⟨r, hr⟩ := hBq.2.2; exact ⟨r, by rwa [huq_eq] at hr⟩)
        (fun r ↦ by have := hBp.1 r; rw [hup_eq] at this; linarith)).symm
  · push Not at hu
    by_cases hw : wp ≠ wq
    · rcases lt_or_gt_of_ne hw with hlt | hgt
      · have hle : (wp : ℝ) + 1 ≤ (wq : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
          (gridSubTri t hk p) (gridSubTri t hk q) (baryL2 t k) ((wp : ℝ) + 1)
          (fun r ↦ by have := hWp.2.1 r; rwa [hwp_eq] at this)
          (by obtain ⟨r, hr⟩ := hWp.2.2; exact ⟨r, by rwa [hwp_eq] at hr⟩)
          (fun r ↦ by have := hWq.1 r; rw [hwq_eq] at this; linarith)
      · have hle : (wq : ℝ) + 1 ≤ (wp : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        exact (Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
          (gridSubTri t hk q) (gridSubTri t hk p) (baryL2 t k) ((wq : ℝ) + 1)
          (fun r ↦ by have := hWq.2.1 r; rwa [hwq_eq] at this)
          (by obtain ⟨r, hr⟩ := hWq.2.2; exact ⟨r, by rwa [hwq_eq] at hr⟩)
          (fun r ↦ by have := hWp.1 r; rw [hwp_eq] at this; linarith)).symm
    · push Not at hw
      have hdiff : (p.1.1 + p.2.1 < k ∧ ¬ (q.1.1 + q.2.1 < k)) ∨
          (¬ (p.1.1 + p.2.1 < k) ∧ q.1.1 + q.2.1 < k) := by
        by_cases hp : p.1.1 + p.2.1 < k <;> by_cases hq : q.1.1 + q.2.1 < k
        · exfalso; apply hpq
          dsimp [up, uq, wp, wq] at hu hw
          simp only [hp, hq, ↓reduceIte] at hu hw
          exact Prod.ext (Fin.ext hu) (Fin.ext hw)
        · exact Or.inl ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hq⟩
        · exfalso; apply hpq
          dsimp [up, uq, wp, wq] at hu hw
          simp only [hp, hq, ↓reduceIte] at hu hw
          have hp1 := p.1.2; have hp2 := p.2.2; have hq1 := q.1.2; have hq2 := q.2.2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rcases hdiff with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · have hup_p : (up : ℝ) = p.1.1 := by dsimp [up]; simp [hp]
        have hwp_p : (wp : ℝ) = p.2.1 := by dsimp [wp]; simp [hp]
        have huq_q : (uq : ℝ) = ((k - 1 - q.1.1 : ℕ) : ℝ) := by dsimp [uq]; simp [hq]
        have hwq_q : (wq : ℝ) = ((k - 1 - q.2.1 : ℕ) : ℝ) := by dsimp [wq]; simp [hq]
        have hUp := gridSubTri_baryL12_up t hk hp
        have hDown := gridSubTri_baryL12_down t hk hq
        refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
          (gridSubTri t hk p) (gridSubTri t hk q) (baryL12 t k) ((up : ℝ) + (wp : ℝ) + 1)
          (fun r ↦ by rw [hup_p, hwp_p]; exact hUp.1 r)
          ⟨0, by rw [hup_p, hwp_p]; exact hUp.2⟩
          (fun r ↦ by rw [hu, hw, huq_q, hwq_q]; exact hDown r)
      · have huq_q : (uq : ℝ) = q.1.1 := by dsimp [uq]; simp [hq]
        have hwq_q : (wq : ℝ) = q.2.1 := by dsimp [wq]; simp [hq]
        have hup_p : (up : ℝ) = ((k - 1 - p.1.1 : ℕ) : ℝ) := by dsimp [up]; simp [hp]
        have hwp_p : (wp : ℝ) = ((k - 1 - p.2.1 : ℕ) : ℝ) := by dsimp [wp]; simp [hp]
        have hUp := gridSubTri_baryL12_up t hk hq
        have hDown := gridSubTri_baryL12_down t hk hp
        refine (Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
          (gridSubTri t hk q) (gridSubTri t hk p) (baryL12 t k) ((uq : ℝ) + (wq : ℝ) + 1)
          (fun r ↦ by rw [huq_q, hwq_q]; exact hUp.1 r)
          ⟨0, by rw [huq_q, hwq_q]; exact hUp.2⟩
          (fun r ↦ by rw [← hu, ← hw, hup_p, hwp_p]; exact hDown r)).symm

/-- **$k^2$-subdivision of a similar triangle**: any planar triangle `t` with side lengths
`(k * a, k * b, k * c)` ($k \in \mathbb{N}, 0 < k$) tiles into $k^2$ congruent triangles of side
lengths `(a, b, c)`. -/
theorem tilesInto_scaled_triangle (t : Affine.Triangle ℝ Plane) {k : ℕ} (hk : 0 < k)
    {a b c : ℝ} (ht : HasSideLengths t (k * a) (k * b) (k * c)) :
    TilesInto t.closedInterior (k ^ 2) a b c := by
  classical
  have hdisj := gridSubTri_disjoint_interior t hk
  have hinj : Function.Injective (gridSubTri t hk) := fun p q heq ↦ by
    by_contra hne
    have hd : Disjoint (interior (gridSubTri t hk p).closedInterior)
        (interior (gridSubTri t hk q).closedInterior) := hdisj hne
    rw [heq, disjoint_self, ← (gridSubTri t hk q).convexHull_eq_closedInterior] at hd
    exact (gridSubTri t hk q).nonempty_interior_convexHull.ne_empty hd
  let D := Finset.univ.image (gridSubTri t hk)
  have hcard : D.card = k ^ 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hne : D.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact pow_pos hk 2)
  have hsub : ∀ s ∈ D, s.closedInterior ⊆ t.closedInterior := fun s hs ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact gridSubTri_subset_closedInterior t hk p
  have hD_disj : (D : Set (Affine.Triangle ℝ Plane)).PairwiseDisjoint
      (fun s ↦ interior s.closedInterior) := fun s₁ hs₁ s₂ hs₂ hne' ↦ by
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hs₂
    exact hdisj (fun he ↦ hne' (he ▸ rfl))
  have hsum : ∑ s ∈ D, s.volume = volume.real t.closedInterior := by
    rw [Finset.sum_image (fun p _ q _ he ↦ hinj he),
      Finset.sum_congr rfl (fun p _ ↦ gridSubTri_volume t hk p),
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, ← sq, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne')),
      Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin t]
  have hconv : Convex ℝ t.closedInterior :=
    t.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  refine tilesInto_iff.mpr ⟨D, isTriangleDissection_of_convex_of_sum_volume_eq hconv
    t.isClosed_closedInterior t.isCompact_closedInterior.isBounded hne hsub hD_disj hsum, hcard,
    fun s hs ↦ ?_⟩
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
  exact gridSubTri_hasSideLengths t hk ht p

/-! ### Section 3: Translation Invariance and Binary/Ternary Convex Gluing -/

/-- Translation of a planar region by `p₀ : Plane` preserves `TilesInto`. -/
theorem TilesInto.image_vadd {S : Set Plane} {N : ℕ} {a b c : ℝ}
    (h : TilesInto S N a b c) (p₀ : Plane) :
    TilesInto ((fun x ↦ p₀ + x) '' S) N a b c := by
  classical
  rcases tilesInto_iff.mp h with ⟨D, hD, hcard, hside⟩
  let e : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.vaddConst ℝ p₀
  have he_apply : ∀ x : Plane, e x = p₀ + x := fun x ↦ by
    change x +ᵥ p₀ = p₀ + x; simp [vadd_eq_add, add_comm]
  have he_img : (fun x ↦ p₀ + x) '' S = e '' S := by
    ext y; simp [he_apply]
  rw [he_img]
  have hinj : Function.Injective (fun t : Affine.Triangle ℝ Plane ↦
      t.map e.toAffineMap (fun _ _ h ↦ e.injective h)) := fun t₁ t₂ heq ↦
    Affine.Simplex.ext fun i ↦ e.injective
      (congrArg (fun t : Affine.Triangle ℝ Plane ↦ t.points i) heq)
  refine tilesInto_iff.mpr
    ⟨D.image (fun t ↦ t.map e.toAffineMap (fun _ _ h ↦ e.injective h)),
      hD.image_affineEquiv e, by rw [Finset.card_image_of_injective _ hinj, hcard],
      fun s hs ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rcases hasSideLengths_iff.mp (hside t ht) with ⟨σ, ha, hb, hc⟩
  refine hasSideLengths_iff.mpr ⟨σ, ?_, ?_, ?_⟩
  · change dist (e (t.points (σ 1))) (e (t.points (σ 2))) = a
    rw [he_apply, he_apply, dist_add_left, ha]
  · change dist (e (t.points (σ 2))) (e (t.points (σ 0))) = b
    rw [he_apply, he_apply, dist_add_left, hb]
  · change dist (e (t.points (σ 0))) (e (t.points (σ 1))) = c
    rw [he_apply, he_apply, dist_add_left, hc]

/-- **Binary convex partition gluing**: if a compact convex region `S` contains two subregions
`R₁, R₂ ⊆ S` with disjoint open interiors that tile into `N₁` and `N₂` copies of `(a, b, c)`
(with `0 < N₁ + N₂`), and `volume.real S = (N₁ + N₂) * (√3 / 4 * (a * b))`, then
`TilesInto S (N₁ + N₂) a b c`. -/
theorem tilesInto_of_binary_partition
    {S R₁ R₂ : Set Plane} (hconv : Convex ℝ S) (hclosed : IsClosed S)
    (hbdd : Bornology.IsBounded S) {N₁ N₂ : ℕ} {a b c : ℝ}
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < N₁ + N₂) (hsub₁ : R₁ ⊆ S) (hsub₂ : R₂ ⊆ S)
    (hdisj : Disjoint (interior R₁) (interior R₂))
    (ht₁ : TilesInto R₁ N₁ a b c) (ht₂ : TilesInto R₂ N₂ a b c)
    (hvol_S : volume.real S = ((N₁ + N₂ : ℕ) : ℝ) * (Real.sqrt 3 / 4 * (a * b))) :
    TilesInto S (N₁ + N₂) a b c := by
  have hsum_N : (∑ i : Fin 2, (![N₁, N₂] : Fin 2 → ℕ) i) = N₁ + N₂ := Fin.sum_univ_two _
  rw [← hsum_N]
  refine tilesInto_of_convex_partition hconv hclosed hbdd ![R₁, R₂] ![N₁, N₂] hvol_tile
    (by rwa [hsum_N]) (fun i ↦ by fin_cases i <;> assumption)
    (fun i _ j _ hne ↦ by
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hne rfl).elim)
    (fun i ↦ by fin_cases i <;> assumption)
    (by rwa [hsum_N])

/-- **Ternary convex partition gluing**: if a compact convex region `S` contains three subregions
`R₁, R₂, R₃ ⊆ S` with pairwise disjoint open interiors that tile into `N₁, N₂, N₃` copies of
`(a, b, c)` (with `0 < N₁ + N₂ + N₃`), and
`volume.real S = (N₁ + N₂ + N₃) * (√3 / 4 * (a * b))`, then
`TilesInto S (N₁ + N₂ + N₃) a b c`. -/
theorem tilesInto_of_ternary_partition
    {S R₁ R₂ R₃ : Set Plane} (hconv : Convex ℝ S) (hclosed : IsClosed S)
    (hbdd : Bornology.IsBounded S) {N₁ N₂ N₃ : ℕ} {a b c : ℝ}
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < N₁ + N₂ + N₃) (hsub₁ : R₁ ⊆ S) (hsub₂ : R₂ ⊆ S) (hsub₃ : R₃ ⊆ S)
    (hdisj₁₂ : Disjoint (interior R₁) (interior R₂))
    (hdisj₁₃ : Disjoint (interior R₁) (interior R₃))
    (hdisj₂₃ : Disjoint (interior R₂) (interior R₃))
    (ht₁ : TilesInto R₁ N₁ a b c) (ht₂ : TilesInto R₂ N₂ a b c) (ht₃ : TilesInto R₃ N₃ a b c)
    (hvol_S : volume.real S = ((N₁ + N₂ + N₃ : ℕ) : ℝ) * (Real.sqrt 3 / 4 * (a * b))) :
    TilesInto S (N₁ + N₂ + N₃) a b c := by
  have hsum_N : (∑ i : Fin 3, (![N₁, N₂, N₃] : Fin 3 → ℕ) i) = N₁ + N₂ + N₃ := by
    rw [Fin.sum_univ_three]; rfl
  rw [← hsum_N]
  refine tilesInto_of_convex_partition hconv hclosed hbdd ![R₁, R₂, R₃] ![N₁, N₂, N₃] hvol_tile
    (by rwa [hsum_N]) (fun i ↦ by fin_cases i <;> assumption)
    (fun i _ j _ hne ↦ by
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact hdisj₁₂
      · exact hdisj₁₃
      · exact hdisj₁₂.symm
      · exact (hne rfl).elim
      · exact hdisj₂₃
      · exact hdisj₁₃.symm
      · exact hdisj₂₃.symm
      · exact (hne rfl).elim)
    (fun i ↦ by fin_cases i <;> assumption)
    (by rwa [hsum_N])

end Papers.arxiv_2512_22696
