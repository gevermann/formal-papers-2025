module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.Defs
public import PaperLib.Analysis.Convex.UnboundedStraszewicz
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Convex Support Tools and Planar Supporting Lines (`arXiv:2512.03273`, Sections 2–3)

Formalizes `\label{l:expos}`, and shared convex-geometry
and recession-cone tools from Sections 2–3 of Imre Bárány and Jeck Lim, *"Balancing games on
unbounded sets"* (`arXiv:2512.03273`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_03273.mem_closure_exposedPoints_of_mem_extremePoints`.
- `Papers.arxiv_2512_03273.mem_closure_of_mem_exposedPoints_closure_convexHull`,
  `Papers.arxiv_2512_03273.mem_of_isClosed_of_mem_exposedPoints_closure_convexHull`.
- `Papers.arxiv_2512_03273.mem_recessionCone_of_ray_subset`,
  `Papers.arxiv_2512_03273.exists_norm_one_mem_recessionCone_of_not_isBounded`,
  `Papers.arxiv_2512_03273.exists_isMaxOn_of_recessionCone_lt_zero`,
  `Papers.arxiv_2512_03273.apply_ne_zero_of_mem_toExposed_of_isVClosed`,
  `Papers.arxiv_2512_03273.eq_sub_of_vadd_subsetSums_of_mem_toExposed`.
- `Papers.arxiv_2512_03273.supportingLine_inter_eq_segment_or_halfline`,
  `Papers.arxiv_2512_03273.exists_supportingSegment_of_normal`.

## Source correspondence

Formalizes Section 2 and Section 3 of
`main.tex` (`arXiv:2512.03273`), together with shared exposed-point
uniqueness and unbounded convex recession helpers used in planar and higher-dimensional proofs of
`\label{th:vclos}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset Filter Topology
open scoped Pointwise RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section GeneralTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unbounded Straszewicz lemma: every extreme point of a closed convex set `C` in a
finite-dimensional real normed space belongs to `closure (C.exposedPoints ℝ)`. -/
theorem mem_closure_exposedPoints_of_mem_extremePoints {C : Set E} (hCc : IsClosed C)
    (hC : Convex ℝ C) {x : E} (hx : x ∈ C.extremePoints ℝ) :
    x ∈ _root_.closure (C.exposedPoints ℝ) :=
  Convex.mem_closure_exposedPoints_of_mem_extremePoints_of_isClosed hC hCc hx

/-- Every exposed point of `closure (convexHull ℝ T)` in a finite-dimensional real normed space
lies in `closure T`. -/
theorem mem_closure_of_mem_exposedPoints_closure_convexHull {T : Set E} {x : E}
    (hx : x ∈ (_root_.closure (convexHull ℝ T)).exposedPoints ℝ) : x ∈ _root_.closure T :=
  Convex.exposedPoints_closure_convexHull_subset_closure T hx

/-- Every exposed point of `closure (convexHull ℝ T)` for a closed set `T` in a finite-dimensional
real normed space lies in `T`. -/
theorem mem_of_isClosed_of_mem_exposedPoints_closure_convexHull {T : Set E} (hTc : IsClosed T)
    {x : E} (hx : x ∈ (_root_.closure (convexHull ℝ T)).exposedPoints ℝ) : x ∈ T :=
  Convex.exposedPoints_closure_convexHull_subset hTc hx

omit [FiniteDimensional ℝ E] in
/-- A ray `t ↦ b + t • d` (`0 ≤ t`) contained in a closed convex set `C` places `d` in the
recession cone of `C`. -/
theorem mem_recessionCone_of_ray_subset {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    {b d : E} (hray : ∀ t : ℝ, 0 ≤ t → b + t • d ∈ C) : d ∈ Set.recessionCone ℝ C := by
  rw [Set.mem_recessionCone]; intro x hx s hs; rcases hs.eq_or_lt with rfl | hs_pos
  · simpa using hx
  · refine hCc.mem_of_tendsto (by simpa [one_div] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (b - x)).add_const (x + s • d))
      (Eventually.of_forall fun n ↦ ?_)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℝ) + 1)⁻¹ • (b - x) + (x + s • d) =
        ((n : ℝ) + 1)⁻¹ • (b + (((n : ℝ) + 1) * s) • d) + (1 - ((n : ℝ) + 1)⁻¹) • x by
      rw [smul_sub, smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn1.ne', one_mul,
        sub_smul, one_smul]; abel]
    exact hC (hray _ (mul_nonneg hn1.le hs_pos.le)) hx (by positivity)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))) (add_sub_cancel _ _)

omit [FiniteDimensional ℝ E] in
private lemma not_line_of_mem_extremePoints {C : Set E} (hC : Convex ℝ C) (hCc : IsClosed C)
    {x₀ : E} (hx₀ : x₀ ∈ C.extremePoints ℝ) (p₀ : E) {v : E} (hv0 : v ≠ 0) :
    ¬ ∀ t : ℝ, p₀ + t • v ∈ C := fun hline ↦ by
  have hp : x₀ + v ∈ C := by
    simpa using Set.mem_recessionCone.mp
      (mem_recessionCone_of_ray_subset hC hCc fun t _ ↦ hline t) x₀ hx₀.1 1 zero_le_one
  have hm : x₀ - v ∈ C := by
    simpa [sub_eq_add_neg] using Set.mem_recessionCone.mp (mem_recessionCone_of_ray_subset hC hCc
      fun t _ ↦ by simpa [neg_smul, ← smul_neg] using hline (-t)) x₀ hx₀.1 1 zero_le_one
  exact hv0 (add_eq_left.mp ((mem_extremePoints_iff_left.mp hx₀).2 (x₀ + v) hp (x₀ - v) hm
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_add, smul_sub]; module⟩))

/-- Every unbounded closed convex set containing `0` in a finite-dimensional real normed space
contains a unit vector in its recession cone. -/
theorem exists_norm_one_mem_recessionCone_of_not_isBounded {C : Set E}
    (hC : Convex ℝ C) (hCc : IsClosed C) (h0 : (0 : E) ∈ C) (hub : ¬ Bornology.IsBounded C) :
    ∃ u ∈ Set.recessionCone ℝ C, ‖u‖ = 1 := by
  have hy_ex : ∀ n : ℕ, ∃ y ∈ C, ((n : ℝ) + 1) < ‖y‖ := fun n ↦ by_contra fun hno ↦ by
    push Not at hno
    exact hub (Metric.isBounded_iff_subset_closedBall (0 : E) |>.mpr
      ⟨(n : ℝ) + 1, fun y hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hno y hy⟩)
  choose y hyC hynorm using hy_ex; let useq : ℕ → E := fun n ↦ (‖y n‖⁻¹ : ℝ) • y n
  obtain ⟨u, hu_sph, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (x := useq) fun n ↦ by
      have hpos : 0 < ‖y n‖ := lt_trans (by positivity) (hynorm n)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  refine ⟨u, mem_recessionCone_of_ray_subset hC hCc (b := 0) fun t ht ↦ ?_,
    by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph⟩
  rw [zero_add]; rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using h0
  · have hθ : Tendsto (fun n ↦ t / ‖y (φ n)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t)
        (fun _ ↦ div_nonneg ht_pos.le (norm_nonneg _)) fun n ↦ by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (le_trans (by exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le n)) (hynorm (φ n)).le))
            ht_pos.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hθ.eventually (Iic_mem_nhds zero_lt_one))
    have hlim : Tendsto (fun n ↦ (t / ‖y (φ (n + N))‖) • y (φ (n + N))) atTop (𝓝 (t • u)) := by
      rw [show (fun n ↦ (t / ‖y (φ (n + N))‖) • y (φ (n + N))) = fun n ↦ t • useq (φ (n + N)) by
        ext n; dsimp only [useq]; rw [div_eq_mul_inv, mul_smul]]
      exact tendsto_const_nhds.smul (hφ_lim.comp (tendsto_add_atTop_nat N))
    refine hCc.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hle1 : t / ‖y (φ (n + N))‖ ≤ 1 := hN (n + N) (Nat.le_add_left N n)
    simpa only [smul_zero, zero_add] using hC h0 (hyC (φ (n + N))) (sub_nonneg.mpr hle1)
      (div_nonneg ht_pos.le (norm_nonneg _)) (sub_add_cancel 1 _)

/-- A continuous linear functional strictly negative on every nonzero recession vector of a closed
convex set containing `0` attains its maximum on `C`. -/
theorem exists_isMaxOn_of_recessionCone_lt_zero {C : Set E} (hC : Convex ℝ C)
    (hCc : IsClosed C) (h0 : (0 : E) ∈ C) (φ : StrongDual ℝ E)
    (hneg : ∀ r ∈ Set.recessionCone ℝ C, r ≠ 0 → φ r < 0) :
    ∃ p₀ ∈ C, ∀ y ∈ C, φ y ≤ φ p₀ := by
  let C₀ : Set E := C ∩ {y | 0 ≤ φ y}
  have hC₀_bdd : Bornology.IsBounded C₀ := by_contra fun hub ↦ by
    obtain ⟨u, hu_rec, hu_norm⟩ := exists_norm_one_mem_recessionCone_of_not_isBounded
      (hC.inter ((convex_Ici 0).linear_preimage φ.toLinearMap))
      (hCc.inter (isClosed_le continuous_const φ.continuous)) ⟨h0, by simp⟩ hub
    have hu_ray (t : ℝ) (ht : 0 ≤ t) : t • u ∈ C₀ := by
      simpa [C₀] using Set.mem_recessionCone.mp hu_rec 0 ⟨h0, by simp⟩ t ht
    have hu_C := mem_recessionCone_of_ray_subset hC hCc (b := 0) fun t ht ↦ by
      simpa using (hu_ray t ht).1
    have hφ_nn : 0 ≤ φ u := by simpa using (hu_ray 1 zero_le_one).2
    linarith [hneg u hu_C fun h ↦ by simp [h] at hu_norm]
  obtain ⟨p₀, hp₀C₀, hp₀_max⟩ := (Metric.isCompact_of_isClosed_isBounded
    (hCc.inter (isClosed_le continuous_const φ.continuous)) hC₀_bdd).exists_isMaxOn
    ⟨0, ⟨h0, by simp⟩⟩ φ.continuous.continuousOn
  refine ⟨p₀, hp₀C₀.1, fun y hyC ↦ ?_⟩; by_cases hy0 : 0 ≤ φ y
  · exact hp₀_max ⟨hyC, hy0⟩
  · have h0le : φ 0 ≤ φ p₀ := hp₀_max ⟨h0, by simp⟩; simp at h0le; linarith [not_le.mp hy0]

/-- A functional uniquely exposing `x` in `closure (convexHull ℝ T)` for a closed `V`-closed
set `T` is nonzero on every nonzero `v ∈ V`. -/
theorem apply_ne_zero_of_mem_toExposed_of_isVClosed {V T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed V T) {l : StrongDual ℝ E} {x : E}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x)
    {v : E} (hv : v ∈ V) (hv0 : v ≠ 0) : l v ≠ 0 := by
  have hxT := mem_of_isClosed_of_mem_exposedPoints_closure_convexHull hTc
    (exposed_point_def.mpr ⟨hx.1, l, fun y hy ↦ ⟨hx.2 y hy, huniq y hy⟩⟩)
  intro hl0; rcases (isVClosed_iff.mp hT) x hxT v hv with hp | hm
  · exact hv0 (add_eq_left.mp (huniq (x + v)
      (subset_closure (subset_convexHull ℝ T hp)) (by simp [map_add, hl0])))
  · exact hv0 (sub_eq_self.mp (huniq (x - v)
      (subset_closure (subset_convexHull ℝ T hm)) (by simp [map_sub, hl0])))

/-- Uniqueness of the translation vector `t`: any `t` with `x ∈ t +ᵥ Convex.subsetSums V id` and
`t +ᵥ Convex.subsetSums V id ⊆ closure (convexHull ℝ T)` equals
`x - ∑ v ∈ V.filter (fun v ↦ 0 < l v), v`. -/
theorem eq_sub_of_vadd_subsetSums_of_mem_toExposed {V : Finset E} {T : Set E} (hTc : IsClosed T)
    (hT : IsVClosed (V : Set E) T) {l : StrongDual ℝ E} {x t : E}
    (hx : x ∈ l.toExposed (_root_.closure (convexHull ℝ T)))
    (huniq : ∀ y ∈ _root_.closure (convexHull ℝ T), l x ≤ l y → y = x)
    (hxt : x ∈ t +ᵥ Convex.subsetSums V id)
    (hsub : t +ᵥ Convex.subsetSums V id ⊆ _root_.closure (convexHull ℝ T)) :
    t = x - ∑ v ∈ V.filter (fun v ↦ 0 < l v), v := by
  classical
  obtain ⟨q, hq, htx⟩ := Set.mem_vadd_set.mp hxt
  obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp hq
  let Vpos : Finset E := V.filter (fun v ↦ 0 < l v)
  have hle_sum : ∑ v ∈ Vpos, l v ≤ ∑ v ∈ W, l v := by
    have h1 := hx.2 _ (hsub ⟨∑ v ∈ Vpos, v,
      Convex.mem_subsetSums_iff.mpr ⟨Vpos, Finset.filter_subset _ V, rfl⟩, rfl⟩)
    have h2 : l x = l t + ∑ v ∈ W, l v := by rw [← htx, vadd_eq_add, map_add, map_sum]; rfl
    dsimp only at h1; rw [vadd_eq_add, map_add, map_sum] at h1; linarith
  have hle0 : ∀ u ∈ W \ Vpos, l u ≤ 0 := fun u hu ↦ by_contra fun hpos ↦
    (Finset.mem_sdiff.mp hu).2
      (Finset.mem_filter.mpr ⟨hWV (Finset.mem_sdiff.mp hu).1, not_le.mp hpos⟩)
  have hW_diff0 : ∑ v ∈ W \ Vpos, l v = 0 := by
    have hW_split := (Finset.sum_inter_add_sum_sdiff W Vpos l).symm
    have hVpos_split : ∑ v ∈ Vpos, l v = ∑ v ∈ W ∩ Vpos, l v + ∑ v ∈ Vpos \ W, l v := by
      rw [Finset.inter_comm]; exact (Finset.sum_inter_add_sum_sdiff Vpos W l).symm
    linarith [Finset.sum_nonpos hle0, Finset.sum_nonneg fun v (hv : v ∈ Vpos \ W) ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2.le]
  have hVpos_sub_W : Vpos ⊆ W := fun v hv ↦ by_contra fun hvW ↦ by
    have hW_split := (Finset.sum_inter_add_sum_sdiff W Vpos l).symm
    have hVpos_split : ∑ v ∈ Vpos, l v = ∑ v ∈ W ∩ Vpos, l v + ∑ v ∈ Vpos \ W, l v := by
      rw [Finset.inter_comm]; exact (Finset.sum_inter_add_sum_sdiff Vpos W l).symm
    linarith [(Finset.mem_filter.mp hv).2, Finset.single_le_sum
      (fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2.le)
      (Finset.mem_sdiff.mpr ⟨hv, hvW⟩)]
  have hW_diff_zero : ∀ v ∈ W \ Vpos, v = 0 := fun v hv ↦ by_contra fun hv0 ↦ by
    have h2 := Finset.single_le_sum (f := fun u ↦ -l u) (fun u hu ↦ neg_nonneg.mpr (hle0 u hu)) hv
    rw [Finset.sum_neg_distrib, hW_diff0, neg_zero] at h2
    exact apply_ne_zero_of_mem_toExposed_of_isVClosed hTc hT hx huniq
      (hWV (Finset.mem_sdiff.mp hv).1) hv0 (by linarith [hle0 v hv])
  rw [vadd_eq_add, show ∑ v ∈ W, id v = ∑ v ∈ Vpos, v by
    simp only [id_eq]; rw [← Finset.sum_inter_add_sum_sdiff W Vpos (fun v ↦ v),
      Finset.sum_eq_zero hW_diff_zero, Finset.inter_eq_right.mpr hVpos_sub_W, add_zero]] at htx
  exact eq_sub_of_add_eq htx

omit [FiniteDimensional ℝ E] in
/-- Image of `closure (convexHull ℝ T)` under a continuous linear equivalence. -/
theorem closure_convexHull_image_equiv (e : E ≃L[ℝ] E) (T : Set E) :
    _root_.closure (convexHull ℝ (e '' T)) = e '' _root_.closure (convexHull ℝ T) := by
  rw [show (e : E → E) '' T = e.toLinearMap '' T from rfl, ← e.toLinearMap.image_convexHull T,
    show (e.toLinearMap : E → E) '' convexHull ℝ T = e.toHomeomorph '' convexHull ℝ T from rfl,
    show (e : E → E) '' _root_.closure (convexHull ℝ T) =
      e.toHomeomorph '' _root_.closure (convexHull ℝ T) from rfl, ← e.toHomeomorph.image_closure]

omit [FiniteDimensional ℝ E] in
/-- Image of `Convex.zonotope V id` under a linear equivalence. -/
theorem zonotope_image_equiv [DecidableEq E] (e : E ≃ₗ[ℝ] E) (V : Finset E) :
    Convex.zonotope (V.image e) id = e '' Convex.zonotope V id := by
  rw [show V.image e = V.map e.toEquiv.toEmbedding by
      ext x
      simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv],
    Convex.zonotope_map]
  exact (Convex.image_linearMap_zonotope e.toLinearMap V id).symm

end GeneralTools

/-! ### Fact `fact:lines` on `EuclideanSpace ℝ (Fin 2)` -/

section SupportingLines

private lemma inner_fin2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private def rot90 (x : E2) : E2 := !₂[-x 1, x 0]

private lemma norm_sq_fin2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2, sq, sq]

private lemma norm_sq_smul_eq_inner_rot90 (v w : E2) :
    (‖v‖ ^ 2) • w = ⟪w, v⟫ • v + ⟪w, rot90 v⟫ • rot90 v := by
  rw [norm_sq_fin2]; ext i
  fin_cases i <;> simp [PiLp.smul_apply, PiLp.add_apply, inner_fin2, rot90] <;> ring

private lemma sub_eq_smul_of_inner_eq_zero {n v w : E2} (hv0 : v ≠ 0) (hn0 : n ≠ 0)
    (hnv : ⟪n, v⟫ = 0) (hnw : ⟪n, w⟫ = 0) : w = (⟪w, v⟫ / ‖v‖ ^ 2) • v := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
  have hn_rot : (‖v‖ ^ 2) • n = ⟪n, rot90 v⟫ • rot90 v := by
    have h := norm_sq_smul_eq_inner_rot90 v n; rwa [hnv, zero_smul, zero_add] at h
  have hrot_ne : ⟪n, rot90 v⟫ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hn_rot; exact hn0 ((smul_eq_zero.mp hn_rot).resolve_left hv_sq)
  have hrot_w : ⟪w, rot90 v⟫ = 0 := by
    have hw_rot := congrArg (⟪w, ·⟫) hn_rot
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm, hnw, mul_zero] at hw_rot
    exact (mul_eq_zero.mp hw_rot.symm).resolve_left hrot_ne
  have hw_id := norm_sq_smul_eq_inner_rot90 v w; rw [hrot_w, zero_smul, add_zero] at hw_id
  have hdiv := congrArg ((‖v‖ ^ 2)⁻¹ • ·) hw_id
  rwa [smul_smul, inv_mul_cancel₀ hv_sq, one_smul, smul_smul, mul_comm, ← div_eq_mul_inv] at hdiv

private lemma eq_Icc_or_Ici_or_Iic_of_convex_isClosed {I : Set ℝ} (hIne : I.Nonempty)
    (hIc : IsClosed I) (hIconv : Convex ℝ I) (hIuniv : I ≠ Set.univ) :
    (∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b) ∨
      (∃ a : ℝ, I = Set.Ici a) ∨ (∃ b : ℝ, I = Set.Iic b) := by
  by_cases hbb : BddBelow I <;> by_cases hba : BddAbove I
  · exact Or.inl ⟨sInf I, sSup I,
      le_trans (csInf_le hbb hIne.some_mem) (le_csSup hba hIne.some_mem),
      Subset.antisymm (fun t ht ↦ ⟨csInf_le hbb ht, le_csSup hba ht⟩)
        (hIconv.ordConnected.out (hIc.csInf_mem hIne hbb) (hIc.csSup_mem hIne hba))⟩
  · refine Or.inr (Or.inl ⟨sInf I, Subset.antisymm (fun t ht ↦ csInf_le hbb ht) fun t ht ↦ ?_⟩)
    obtain ⟨u, huI, htu⟩ := not_bddAbove_iff.mp hba t
    exact hIconv.ordConnected.out (hIc.csInf_mem hIne hbb) huI ⟨ht, htu.le⟩
  · refine Or.inr (Or.inr ⟨sSup I, Subset.antisymm (fun t ht ↦ le_csSup hba ht) fun t ht ↦ ?_⟩)
    obtain ⟨u, huI, hut⟩ := not_bddBelow_iff.mp hbb t
    exact hIconv.ordConnected.out huI (hIc.csSup_mem hIne hba) ⟨hut.le, ht⟩
  · exfalso; apply hIuniv; ext t; simp only [Set.mem_univ, iff_true]
    obtain ⟨u, huI, hut⟩ := not_bddBelow_iff.mp hbb t
    obtain ⟨w, hwI, htw⟩ := not_bddAbove_iff.mp hba t
    exact hIconv.ordConnected.out huI hwI ⟨hut.le, htw.le⟩

/-- Planar supporting-line intersection dichotomy: if `T ⊂ ℝ²` is closed and `V`-closed,
`C = closure (convexHull ℝ T)` has an extreme point, `v ∈ V` is nonzero, and `L = {y | ⟪n, y⟫ = α}`
supports `C` parallel to `v` (`n ≠ 0`, `⟪n, v⟫ = 0`, `C ⊆ {y | ⟪n, y⟫ ≤ α}`, `(L ∩ C).Nonempty`),
then `L ∩ C` is either `segment ℝ b c` (`c - b = β • v`, `1 ≤ β`, `‖v‖ ≤ dist b c`) or a halfline
`(fun t : ℝ ↦ b + t • d) '' Set.Ici 0` with `d = v ∨ d = -v`. -/
theorem supportingLine_inter_eq_segment_or_halfline
    {V T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T) (hT : IsVClosed V T)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ V) (hv0 : v ≠ 0)
    {n : EuclideanSpace ℝ (Fin 2)} (hn0 : n ≠ 0) (hnv : ⟪n, v⟫ = 0) {α : ℝ}
    (hC_le : ∀ y ∈ _root_.closure (convexHull ℝ T), ⟪n, y⟫ ≤ α)
    (hne : ({y : EuclideanSpace ℝ (Fin 2) | ⟪n, y⟫ = α} ∩
      _root_.closure (convexHull ℝ T)).Nonempty) :
    (∃ b c : EuclideanSpace ℝ (Fin 2), ∃ β : ℝ, 1 ≤ β ∧ c - b = β • v ∧ ‖v‖ ≤ dist b c ∧
      {y : EuclideanSpace ℝ (Fin 2) | ⟪n, y⟫ = α} ∩ _root_.closure (convexHull ℝ T) =
        segment ℝ b c) ∨
    (∃ b d : EuclideanSpace ℝ (Fin 2), (d = v ∨ d = -v) ∧
      {y : EuclideanSpace ℝ (Fin 2) | ⟪n, y⟫ = α} ∩ _root_.closure (convexHull ℝ T) =
        (fun t : ℝ ↦ b + t • d) '' Set.Ici 0) := by
  let C : Set E2 := _root_.closure (convexHull ℝ T)
  have hC : Convex ℝ C := (convex_convexHull ℝ T).closure; have hCc : IsClosed C := isClosed_closure
  obtain ⟨p₀, hp₀L, hp₀C⟩ := hne; have hp₀_eq : ⟪n, p₀⟫ = α := hp₀L
  let γ : ℝ →ᵃ[ℝ] E2 := AffineMap.lineMap p₀ (p₀ + v)
  have hγ_apply (t : ℝ) : γ t = p₀ + t • v := by simp [γ, AffineMap.lineMap_apply_module]; module
  let I : Set ℝ := γ ⁻¹' C; obtain ⟨x₀, hx₀⟩ := hext
  have hI_univ : I ≠ Set.univ := fun huniv ↦
    not_line_of_mem_extremePoints hC hCc hx₀ p₀ hv0 fun t ↦ by
      rw [← hγ_apply t]; change t ∈ I; rw [huniv]; trivial
  have hLC_eq : {y : E2 | ⟪n, y⟫ = α} ∩ C = (fun t : ℝ ↦ p₀ + t • v) '' I := by
    ext y; constructor
    · rintro ⟨hyL, hyC⟩
      have hdecomp := sub_eq_smul_of_inner_eq_zero (w := y - p₀) hv0 hn0 hnv
        (by rw [inner_sub_right, show ⟪n, y⟫ = α from hyL, hp₀_eq, sub_self])
      have hEq : p₀ + (⟪y - p₀, v⟫ / ‖v‖ ^ 2) • v = y := by rw [← hdecomp, add_sub_cancel]
      exact ⟨⟪y - p₀, v⟫ / ‖v‖ ^ 2, by simpa [I, hγ_apply, hEq] using hyC, hEq⟩
    · rintro ⟨t, htI, rfl⟩
      exact ⟨by simp [inner_add_right, real_inner_smul_right, hnv, hp₀_eq],
        by simpa [I, hγ_apply] using htI⟩
  rcases eq_Icc_or_Ici_or_Iic_of_convex_isClosed ⟨0, by simpa [I, hγ_apply] using hp₀C⟩
    (hCc.preimage γ.continuous_of_finiteDimensional) (hC.affine_preimage γ) hI_univ with
    ⟨a, b, hab, hI⟩ | ⟨a, hI⟩ | ⟨b, hI⟩
  · left; let b' : E2 := p₀ + a • v; let c' : E2 := p₀ + b • v
    have hLC' : {y : E2 | ⟪n, y⟫ = α} ∩ C = (fun t ↦ p₀ + t • v) '' Icc a b := by
      change _ = _ '' (⇑γ ⁻¹' C) at hLC_eq; rwa [hI] at hLC_eq
    have hb'_ext : b' ∈ C.extremePoints ℝ := by
      rw [mem_extremePoints_iff_forall_segment]
      refine ⟨by dsimp [b']; rw [← hγ_apply a]; change a ∈ ⇑γ ⁻¹' C; rw [hI]; exact ⟨le_rfl, hab⟩,
        ?_⟩
      rintro x₁ hx₁ x₂ hx₂ ⟨r₁, r₂, hr₁, hr₂, hr12, hcomb⟩
      rcases hr₁.eq_or_lt with rfl | hr₁_pos
      · exact Or.inr (by
          rw [zero_smul, zero_add, show r₂ = 1 by linarith, one_smul] at hcomb; exact hcomb)
      · rcases hr₂.eq_or_lt with rfl | hr₂_pos
        · exact Or.inl (by
            rw [zero_smul, add_zero, show r₁ = 1 by linarith, one_smul] at hcomb; exact hcomb)
        · have hcomb_n : r₁ * ⟪n, x₁⟫ + r₂ * ⟪n, x₂⟫ = α := by
            have h := congrArg (⟪n, ·⟫) hcomb
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
            have hb'_n : ⟪n, b'⟫ = α := by
              simp [b', inner_add_right, real_inner_smul_right, hnv, hp₀_eq]
            linarith
          have hx_eq {z w : E2} (hz : z ∈ C) (hw : w ∈ C) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
              (hsum : r * ⟪n, z⟫ + s * ⟪n, w⟫ = α) (hrs : r + s = 1) : ⟪n, z⟫ = α :=
            by_contra fun hne ↦ by
              have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hC_le z hz) hne) hr
              have h2 := mul_le_mul_of_nonneg_left (hC_le w hw) hs.le
              linarith [show r * α + s * α = α by rw [← add_mul, hrs, one_mul]]
          obtain ⟨t₁, ht₁, rfl⟩ : x₁ ∈ (fun t ↦ p₀ + t • v) '' Icc a b :=
            hLC' ▸ ⟨hx_eq hx₁ hx₂ hr₁_pos hr₂_pos hcomb_n hr12, hx₁⟩
          obtain ⟨t₂, ht₂, rfl⟩ : x₂ ∈ (fun t ↦ p₀ + t • v) '' Icc a b :=
            hLC' ▸ ⟨hx_eq hx₂ hx₁ hr₂_pos hr₁_pos (by linarith) (by linarith), hx₂⟩
          have htsum : (r₁ * t₁ + r₂ * t₂ - a) • v = 0 := by
            rw [show r₁ • (p₀ + t₁ • v) + r₂ • (p₀ + t₂ • v) =
                (r₁ + r₂) • p₀ + (r₁ * t₁ + r₂ * t₂) • v by
              rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel,
              hr12, one_smul] at hcomb
            have hsub := sub_eq_zero.mpr hcomb; dsimp only [b'] at hsub
            rwa [add_sub_add_left_eq_sub, ← sub_smul] at hsub
          have hteq := sub_eq_zero.mp ((smul_eq_zero.mp htsum).resolve_right hv0)
          have ht₁_eq : t₁ = a := by_contra fun hne_t ↦ by
            have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne ht₁.1 (Ne.symm hne_t)) hr₁_pos
            have h2 := mul_le_mul_of_nonneg_left ht₂.1 hr₂_pos.le
            linarith [show r₁ * a + r₂ * a = a by rw [← add_mul, hr12, one_mul]]
          exact Or.inl (by simp [b', ht₁_eq])
    have ha1_mem : a + 1 ∈ Icc a b := by
      rcases (isVClosed_iff.mp hT) b'
        (Convex.extremePoints_closure_convexHull_subset hTc hb'_ext) v hv with hp | hm
      · rw [← hI]; simpa [I, hγ_apply, b', add_smul, add_assoc] using
          subset_closure (subset_convexHull ℝ T hp)
      · have hmI : a - 1 ∈ Icc a b := by
          rw [← hI]; simpa [I, hγ_apply, b', sub_smul, add_sub_assoc] using
            subset_closure (subset_convexHull ℝ T hm)
        linarith [hmI.1]
    have hβ : 1 ≤ b - a := by linarith [ha1_mem.2]
    have hdiff : c' - b' = (b - a) • v := by
      dsimp only [b', c']; rw [add_sub_add_left_eq_sub, ← sub_smul]
    have hdist : ‖v‖ ≤ dist b' c' := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact le_mul_of_one_le_left (norm_nonneg v) hβ
    have himg : (fun t : ℝ ↦ p₀ + t • v) '' Icc a b = segment ℝ b' c' := by
      ext y; constructor
      · rintro ⟨t, ⟨hat, htb⟩, rfl⟩; have hba_pos : 0 < b - a := by linarith
        refine ⟨(b - t) / (b - a), (t - a) / (b - a), div_nonneg (sub_nonneg.mpr htb) hba_pos.le,
          div_nonneg (sub_nonneg.mpr hat) hba_pos.le, by field_simp; ring, ?_⟩
        dsimp only [b', c']
        rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
          show (b - t) / (b - a) + (t - a) / (b - a) = 1 by field_simp; ring, one_smul,
          show (b - t) / (b - a) * a + (t - a) / (b - a) * b = t by field_simp; ring]
      · rintro ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
        refine ⟨r₁ * a + r₂ * b,
          ⟨by have := mul_le_mul_of_nonneg_left hab hr₂; linear_combination -a * hr12 + this,
           by have := mul_le_mul_of_nonneg_left hab hr₁; linear_combination b * hr12 + this⟩, by
          dsimp only [b', c']; rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm,
            ← add_smul, ← add_smul, hr12, one_smul]⟩
    exact ⟨b', c', b - a, hβ, hdiff, hdist, hLC'.trans himg⟩
  · change _ = _ '' (⇑γ ⁻¹' C) at hLC_eq; rw [hI] at hLC_eq
    right; refine ⟨p₀ + a • v, v, Or.inl rfl, hLC_eq.trans ?_⟩
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - a, sub_nonneg.mpr ht, by dsimp; rw [add_assoc, ← add_smul, add_sub_cancel]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨a + s, by change a ≤ a + s; linarith [show 0 ≤ s from hs],
        by dsimp; rw [add_assoc, ← add_smul]⟩
  · change _ = _ '' (⇑γ ⁻¹' C) at hLC_eq; rw [hI] at hLC_eq
    right; refine ⟨p₀ + b • v, -v, Or.inr rfl, hLC_eq.trans ?_⟩
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨b - t, sub_nonneg.mpr ht,
        by dsimp; rw [smul_neg, ← neg_smul, add_assoc, ← add_smul]; congr 2; ring⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨b - s, by change b - s ≤ b; linarith [show 0 ≤ s from hs],
        by dsimp; rw [smul_neg, ← neg_smul, add_assoc, ← add_smul, sub_eq_add_neg]⟩

/-- When neither `v` nor `-v` lies in the recession cone of `C = closure (convexHull ℝ T)` and
`!₂[v 1, -v 0]` attains a maximum on `C`, the supporting line cuts out a segment `[b, c]` with
`c - b = β • v` and `1 ≤ β`. -/
theorem exists_supportingSegment_of_normal
    {V T : Set (EuclideanSpace ℝ (Fin 2))} (hTc : IsClosed T) (hT : IsVClosed V T)
    (hext : ((_root_.closure (convexHull ℝ T)).extremePoints ℝ).Nonempty)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ V) (hv0 : v ≠ 0)
    (hv_not_rec : v ∉ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    (hnv_not_rec : -v ∉ Set.recessionCone ℝ (_root_.closure (convexHull ℝ T)))
    (hex_max : ∃ p₀ ∈ _root_.closure (convexHull ℝ T),
      ∀ y ∈ _root_.closure (convexHull ℝ T), ⟪!₂[v 1, -v 0], y⟫ ≤ ⟪!₂[v 1, -v 0], p₀⟫) :
    ∃ b c : EuclideanSpace ℝ (Fin 2), ∃ β : ℝ,
      b ∈ _root_.closure (convexHull ℝ T) ∧ c ∈ _root_.closure (convexHull ℝ T) ∧
      (∀ y ∈ _root_.closure (convexHull ℝ T), ⟪!₂[v 1, -v 0], y⟫ ≤ ⟪!₂[v 1, -v 0], b⟫) ∧
      ⟪!₂[v 1, -v 0], c⟫ = ⟪!₂[v 1, -v 0], b⟫ ∧ 1 ≤ β ∧ c - b = β • v := by
  have hn0 : !₂[v 1, -v 0] ≠ 0 := fun h ↦ hv0 (by
    have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h; simp at h0 h1
    ext i; fin_cases i <;> simp [h0, h1])
  obtain ⟨p₀, hp₀C, hp₀_max⟩ := hex_max
  rcases supportingLine_inter_eq_segment_or_halfline hTc hT hext hv hv0 hn0
    (by simp [inner_fin2]; ring) hp₀_max ⟨p₀, rfl, hp₀C⟩ with
    ⟨b, c, β, hβ, hdiff, -, hseg⟩ | ⟨b, d, hd, hhalf⟩
  · have hb := hseg ▸ left_mem_segment ℝ b c; have hc := hseg ▸ right_mem_segment ℝ b c
    exact ⟨b, c, β, hb.2, hc.2, fun y hy ↦ (hp₀_max y hy).trans_eq hb.1.symm,
      hc.1.trans hb.1.symm, hβ, hdiff⟩
  · exfalso
    have hrec := mem_recessionCone_of_ray_subset (convex_convexHull ℝ T).closure isClosed_closure
      fun t ht ↦ (hhalf ▸ Set.mem_image_of_mem _ ht).2
    rcases hd with rfl | rfl <;> contradiction

end SupportingLines

end Papers.arxiv_2512_03273
