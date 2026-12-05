module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2506_07252.HigherDimDefs

import Papers.arxiv_2506_07252.PlaneReductions
import Papers.arxiv_2506_07252.StripAndAngleReductions
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Face Dimension at Chord Endpoints (Definition 25, Proposition 26, Corollary 27)

This module formalizes the end of Section 3 of Kenderov, Mushkarov, and Nikolov
(`arXiv:2506.07252`, lines 1018–1105):

- **Definition 25**: relative interior in an affine subspace
  (`IsInteriorInSubspace`), the point-dimension `convexPointDim C A`, existence and uniqueness
  of the maximal subspace witnessing `convexPointDim C A` (`exists_witness_convexPointDim`,
  `existsUnique_witness_convexPointDim`), and the boundary/interior/extreme-point
  characterizations (`convexPointDim_eq_finrank_iff_mem_interior`,
  `convexPointDim_eq_zero_iff_mem_extremePoints`,
  `IsInteriorInSubspace.disjoint_interior_of_not_mem_interior`).
- **Exterior pullback from planar meeting**
  (`PlaneIso2D.isExteriorChordLocalMax_transfer_of_plane_meet`): lifting local maximality of `G`
  when the 2D planar slice meets the relative planar interior.
- **Proposition 26**: `convexPointDim C A* + convexPointDim C B* ≤ n` for
  exterior local maximizers (`prop_exterior_localMax_pointDim_le`) and `≤ n - 1` for interior
  local maximizers (`prop_interior_localMax_pointDim_le`).
- **Corollary 27**: extreme-point conclusion when `A*` lies in the relative interior of a
  supporting hyperplane (`cor_interior_localMax_facet_extremePoint`), and the codimension-2
  boundary-segment dichotomy (`cor_interior_localMax_codimTwo_boundary_segment`).
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Definition 25 and the convex point dimension `convexPointDim` -/

section PointDimension

/-- `A` belongs to the interior of `H ∩ C` in the subspace topology of `H`
(`kmn.tex`, Def. 25 `\label{dimlem}`, lines 1020–1022). -/
def IsInteriorInSubspace {n : ℕ} (C : Set (E n)) (A : E n)
    (H : AffineSubspace ℝ (E n)) : Prop :=
  ∃ hA : A ∈ H, (⟨A, hA⟩ : H) ∈ interior ((Subtype.val : H → E n) ⁻¹' C)

lemma isInteriorInSubspace_iff {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} :
    IsInteriorInSubspace C A H ↔
      ∃ hA : A ∈ H, (⟨A, hA⟩ : H) ∈ interior ((Subtype.val : H → E n) ⁻¹' C) :=
  Iff.rfl

lemma IsInteriorInSubspace.mem_subspace {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsInteriorInSubspace C A H) : A ∈ H :=
  h.1

lemma IsInteriorInSubspace.mem_set {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsInteriorInSubspace C A H) : A ∈ C :=
  (interior_subset h.2 : (⟨A, h.1⟩ : H) ∈ (Subtype.val : H → E n) ⁻¹' C)

lemma isInteriorInSubspace_iff_exists_ball {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} :
    IsInteriorInSubspace C A H ↔
      A ∈ H ∧ ∃ r > 0, ∀ X ∈ H, dist X A < r → X ∈ C := by
  constructor
  · rintro ⟨hA, hint⟩
    refine ⟨hA, ?_⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨r, hr, hball⟩
    exact ⟨r, hr, fun X hXH hdist ↦ hball (by simpa [Subtype.dist_eq] using hdist :
      (⟨X, hXH⟩ : H) ∈ Metric.ball (⟨A, hA⟩ : H) r)⟩
  · rintro ⟨hA, r, hr, hball⟩
    refine ⟨hA, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, ?_⟩)⟩
    intro x hx
    exact hball x.1 x.2 (by simpa [Subtype.dist_eq] using hx)

lemma IsInteriorInSubspace.exists_ball {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsInteriorInSubspace C A H) :
    ∃ r > 0, ∀ X ∈ H, dist X A < r → X ∈ C :=
  (isInteriorInSubspace_iff_exists_ball.mp h).2

lemma IsInteriorInSubspace.exists_segment {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsInteriorInSubspace C A H) {v : E n}
    (hv : v ∈ H.direction) :
    ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Set.Icc (-t) t, A + s • v ∈ C := by
  rcases h.exists_ball with ⟨r, hr, hball⟩
  by_cases hv0 : v = 0
  · refine ⟨1, one_pos, fun s _ ↦ ?_⟩
    simpa [hv0] using h.mem_set
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨r / (2 * ‖v‖), div_pos hr (mul_pos two_pos hnv), fun s hs ↦ ?_⟩
    have hmemH : A + s • v ∈ H := by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (H.direction.smul_mem s hv) h.mem_subspace
    have hdist : dist (A + s • v) A < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hmul : |s| * ‖v‖ ≤ r / (2 * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (abs_le.mpr hs) hnv.le
      rw [show r / (2 * ‖v‖) * ‖v‖ = r / 2 by field_simp [hnv.ne']] at hmul
      linarith
    exact hball _ hmemH hdist

lemma IsInteriorInSubspace.disjoint_interior_of_not_mem_interior {n : ℕ} {C : Set (E n)}
    (hC : Convex ℝ C) {A : E n} (hA_not : A ∉ interior C)
    {H : AffineSubspace ℝ (E n)} (hH : IsInteriorInSubspace C A H) :
    Disjoint (H : Set (E n)) (interior C) := by
  rw [Set.disjoint_iff]
  rintro X ⟨hXH, hXint⟩
  have hv : X - A ∈ H.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hXH hH.mem_subspace
  obtain ⟨t, ht, hseg⟩ := hH.exists_segment hv
  set s : ℝ := min t (1 / 2)
  have hs_pos : 0 < s := lt_min ht (by norm_num)
  have hY : A - s • (X - A) ∈ C := by
    rw [show A - s • (X - A) = A + (-s) • (X - A) by module]
    exact hseg (-s) ⟨by linarith [min_le_left t (1 / 2)], by linarith⟩
  have h1s : 1 + s ≠ 0 := by linarith
  have hA_eq : A = (s / (1 + s)) • X + (1 / (1 + s)) • (A - s • (X - A)) := by
    rw [show (s / (1 + s)) • X + (1 / (1 + s)) • (A - s • (X - A)) =
      (s / (1 + s) + 1 / (1 + s)) • A + (s / (1 + s) - s / (1 + s)) • (X - A) by module,
      sub_self, zero_smul, add_zero, show s / (1 + s) + 1 / (1 + s) = 1 by
        field_simp [h1s]; ring, one_smul]
  exact hA_not (hA_eq ▸ hC.combo_interior_self_mem_interior hXint hY
    (div_pos hs_pos (by linarith [hs_pos])) (div_nonneg zero_le_one (by linarith [hs_pos]))
    (by field_simp [h1s]; ring))

/-- Dimension of `A` with respect to `C`: maximal `k` for which there exists a `k`-dimensional
affine subspace `H` such that `A` belongs to the interior of `H ∩ C` in `H`
(`kmn.tex`, Def. 25 `\label{dimlem}`, lines 1020–1022). -/
noncomputable def convexPointDim {n : ℕ} (C : Set (E n)) (A : E n) : ℕ :=
  sSup {k : ℕ | ∃ H : AffineSubspace ℝ (E n),
    Module.finrank ℝ H.direction = k ∧ IsInteriorInSubspace C A H}

private lemma convexPointDim_set_bddAbove {n : ℕ} (C : Set (E n)) (A : E n) :
    BddAbove {k : ℕ | ∃ H : AffineSubspace ℝ (E n),
      Module.finrank ℝ H.direction = k ∧ IsInteriorInSubspace C A H} := by
  refine ⟨n, fun k ⟨H, hk, _⟩ ↦ ?_⟩
  rw [← hk]
  exact (Submodule.finrank_le H.direction).trans (by rw [finrank_euclideanSpace_fin])

lemma convexPointDim_le_finrank {n : ℕ} (C : Set (E n)) (A : E n) :
    convexPointDim C A ≤ n := by
  by_cases hne : ({k : ℕ | ∃ H : AffineSubspace ℝ (E n),
      Module.finrank ℝ H.direction = k ∧ IsInteriorInSubspace C A H}).Nonempty
  · refine csSup_le hne fun k ⟨H, hk, _⟩ ↦ ?_
    rw [← hk]
    exact (Submodule.finrank_le H.direction).trans (by rw [finrank_euclideanSpace_fin])
  · simp [convexPointDim, Set.not_nonempty_iff_eq_empty.mp hne]

lemma le_convexPointDim_of_isInteriorInSubspace {n : ℕ} {C : Set (E n)} {A : E n}
    {H : AffineSubspace ℝ (E n)} (h : IsInteriorInSubspace C A H) :
    Module.finrank ℝ H.direction ≤ convexPointDim C A :=
  le_csSup (convexPointDim_set_bddAbove C A) ⟨H, rfl, h⟩

private lemma feasible_shrink {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C) {A v : E n}
    (hA : A ∈ C) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hpos : A + t • v ∈ C) (hneg : A - t • v ∈ C) :
    A + s • v ∈ C ∧ A - s • v ∈ C := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hr1 : s / t ≤ 1 := (div_le_one ht).mpr hst
  have hr0 : 0 ≤ s / t := (div_pos hs ht).le
  have h1 : A + s • v = (1 - s / t) • A + (s / t) • (A + t • v) := by
    rw [show (1 - s / t) • A + (s / t) • (A + t • v) =
      ((1 - s / t) + s / t) • A + ((s / t) * t) • v by module,
      sub_add_cancel, one_smul, div_mul_cancel₀ _ ht.ne']
  have h2 : A - s • v = (1 - s / t) • A + (s / t) • (A - t • v) := by
    rw [show (1 - s / t) • A + (s / t) • (A - t • v) =
      ((1 - s / t) + s / t) • A - ((s / t) * t) • v by module,
      sub_add_cancel, one_smul, div_mul_cancel₀ _ ht.ne']
  exact ⟨h1 ▸ hC hA hpos (sub_nonneg.mpr hr1) hr0 (by ring),
    h2 ▸ hC hA hneg (sub_nonneg.mpr hr1) hr0 (by ring)⟩

private noncomputable def tangentSubmodule {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C)
    {A : E n} (hA : A ∈ C) : Submodule ℝ (E n) where
  carrier := {v : E n | ∃ t : ℝ, 0 < t ∧ A + t • v ∈ C ∧ A - t • v ∈ C}
  zero_mem' := ⟨1, one_pos, by simpa using hA, by simpa using hA⟩
  add_mem' {u v} hu hv := by
    rcases hu with ⟨t₁, ht₁, hu_pos, hu_neg⟩
    rcases hv with ⟨t₂, ht₂, hv_pos, hv_neg⟩
    set t : ℝ := min t₁ t₂ / 2
    have ht : 0 < t := half_pos (lt_min ht₁ ht₂)
    obtain ⟨hu1, hu2⟩ := feasible_shrink hC hA (by positivity : 0 < 2 * t)
      (by dsimp [t]; linarith [min_le_left t₁ t₂]) hu_pos hu_neg
    obtain ⟨hv1, hv2⟩ := feasible_shrink hC hA (by positivity : 0 < 2 * t)
      (by dsimp [t]; linarith [min_le_right t₁ t₂]) hv_pos hv_neg
    have hadd : A + t • (u + v) = (1 / 2 : ℝ) • (A + (2 * t) • u) +
        (1 / 2 : ℝ) • (A + (2 * t) • v) := by module
    have hsub : A - t • (u + v) = (1 / 2 : ℝ) • (A - (2 * t) • u) +
        (1 / 2 : ℝ) • (A - (2 * t) • v) := by module
    exact ⟨t, ht, hadd ▸ hC hu1 hv1 (by norm_num) (by norm_num) (by norm_num),
      hsub ▸ hC hu2 hv2 (by norm_num) (by norm_num) (by norm_num)⟩
  smul_mem' c {v} hv := by
    rcases hv with ⟨t, ht, hv_pos, hv_neg⟩
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hsm : (t / (-c)) • (c • v) = -(t • v) := by
        rw [smul_smul, show t / (-c) * c = -t by field_simp [hc.ne], neg_smul]
      exact ⟨t / (-c), div_pos ht (neg_pos.mpr hc),
        by rwa [hsm, ← sub_eq_add_neg], by rwa [hsm, sub_neg_eq_add]⟩
    · exact ⟨1, one_pos, by simpa using hA, by simpa using hA⟩
    · have hsm : (t / c) • (c • v) = t • v := by rw [smul_smul, div_mul_cancel₀ _ hc.ne']
      exact ⟨t / c, div_pos ht hc, by rwa [hsm], by rwa [hsm]⟩

private lemma direction_le_tangentSubmodule {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C)
    {A : E n} (hA : A ∈ C) {H : AffineSubspace ℝ (E n)} (hH : IsInteriorInSubspace C A H) :
    H.direction ≤ tangentSubmodule hC hA := by
  intro v hv
  obtain ⟨t, ht, hseg⟩ := hH.exists_segment hv
  exact ⟨t, ht, hseg t ⟨by linarith, le_rfl⟩,
    by simpa [sub_eq_add_neg, neg_smul] using hseg (-t) ⟨le_rfl, by linarith⟩⟩

private lemma isInteriorInSubspace_of_direction_le {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C)
    {A : E n} (hA : A ∈ C) {H : AffineSubspace ℝ (E n)} (hAH : A ∈ H)
    (hle : H.direction ≤ tangentSubmodule hC hA) :
    IsInteriorInSubspace C A H := by
  refine ⟨hAH, mem_interior_iff_mem_nhds.mpr ?_⟩
  let d := Module.finrank ℝ H.direction
  let b : Module.Basis (Fin d) ℝ H.direction := Module.finBasis ℝ H.direction
  choose t ht_pos ht_mem using fun i : Fin d ↦ hle (b i).2
  let f : H → ℝ := fun X ↦
    ∑ i : Fin d, |b.repr ⟨X.1 -ᵥ A, AffineSubspace.vsub_mem_direction X.2 hAH⟩ i| / t i
  have hf_cont : Continuous f := by
    have hcoord : ∀ i : Fin d, Continuous (fun X : H ↦
        |b.repr ⟨X.1 -ᵥ A, AffineSubspace.vsub_mem_direction X.2 hAH⟩ i| / t i) := fun i ↦ by
      let L : H.direction →ₗ[ℝ] ℝ := b.coord i
      have hL : Continuous L := L.continuous_of_finiteDimensional
      have hsub : Continuous (fun X : H ↦
          (⟨X.1 -ᵥ A, AffineSubspace.vsub_mem_direction X.2 hAH⟩ : H.direction)) :=
        Continuous.subtype_mk (continuous_subtype_val.vsub continuous_const) _
      simpa [L, b.coord_apply] using (hL.comp hsub).abs.div_const (t i)
    fun_prop
  have hf0 : f ⟨A, hAH⟩ = 0 := by
    have hzero : (⟨A - A, AffineSubspace.vsub_mem_direction hAH hAH⟩ : H.direction) = 0 :=
      Subtype.ext (sub_self A)
    dsimp [f]; rw [hzero, map_zero]; simp
  have hnhds : f ⁻¹' Set.Iio 1 ∈ 𝓝 (⟨A, hAH⟩ : H) :=
    (isOpen_Iio.preimage hf_cont).mem_nhds (by simp [hf0])
  refine Filter.mem_of_superset hnhds fun X hX ↦ ?_
  change X.1 ∈ C
  set v : H.direction := ⟨X.1 -ᵥ A, AffineSubspace.vsub_mem_direction X.2 hAH⟩
  set c : Fin d → ℝ := fun i ↦ b.repr v i
  set s : ℝ := ∑ i : Fin d, |c i| / t i
  have hs_lt : s < 1 := hX
  let p : Fin d → E n := fun i ↦
    if 0 ≤ c i then A + t i • (b i : E n) else A - t i • (b i : E n)
  have hpC : ∀ i : Fin d, p i ∈ C := fun i ↦ by
    dsimp [p]; split_ifs; exacts [(ht_mem i).1, (ht_mem i).2]
  let w : Fin (d + 1) → ℝ := Fin.cases (1 - s) (fun i ↦ |c i| / t i)
  let z : Fin (d + 1) → E n := Fin.cases A p
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w j := fun j _ ↦
    Fin.cases (sub_nonneg.mpr hs_lt.le) (fun i ↦ div_nonneg (abs_nonneg _) (ht_pos i).le) j
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin (d + 1))), w j = 1 := by
    rw [Fin.sum_univ_succ]; simp only [w, Fin.cases_zero, Fin.cases_succ]
    change (1 - s) + s = 1; ring
  have hzC : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), z j ∈ C := fun j _ ↦
    Fin.cases hA hpC j
  have hsum_mem : ∑ j : Fin (d + 1), w j • z j ∈ C := hC.sum_mem hw_nonneg hw_sum hzC
  have hv_sum : v.1 = ∑ i : Fin d, c i • (b i : E n) := by
    have h1 := congr_arg Subtype.val (b.sum_repr v)
    rw [Submodule.coe_sum] at h1
    simpa [c] using h1.symm
  have hterm : ∀ i : Fin d,
      (|c i| / t i) • p i = (|c i| / t i) • A + c i • (b i : E n) := fun i ↦ by
    dsimp [p]; split_ifs with hc
    · rw [abs_of_nonneg hc, smul_add, smul_smul, div_mul_cancel₀ _ (ht_pos i).ne']
    · have hc_neg : c i < 0 := lt_of_not_ge hc
      rw [abs_of_neg hc_neg, smul_sub, smul_smul,
        show (-c i / t i) * t i = -c i by field_simp [(ht_pos i).ne'], neg_smul, sub_neg_eq_add]
  have hcomb_eq : ∑ j : Fin (d + 1), w j • z j = X.1 := by
    rw [Fin.sum_univ_succ]
    simp only [w, z, Fin.cases_zero, Fin.cases_succ, hterm, Finset.sum_add_distrib,
      ← Finset.sum_smul]
    change (1 - s) • A + (s • A + ∑ i : Fin d, c i • (b i : E n)) = X.1
    rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul, ← hv_sum]
    change A + (X.1 -ᵥ A) = X.1
    rw [vsub_eq_sub, add_sub_cancel]
  rwa [← hcomb_eq]

lemma exists_witness_convexPointDim {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C)
    {A : E n} (hA : A ∈ C) :
    ∃ H : AffineSubspace ℝ (E n),
      Module.finrank ℝ H.direction = convexPointDim C A ∧ IsInteriorInSubspace C A H := by
  let H₀ := AffineSubspace.mk' A (tangentSubmodule hC hA)
  have hH₀_int : IsInteriorInSubspace C A H₀ :=
    isInteriorInSubspace_of_direction_le hC hA (AffineSubspace.self_mem_mk' _ _)
      (by rw [AffineSubspace.direction_mk'])
  have hle : convexPointDim C A ≤ Module.finrank ℝ H₀.direction := by
    refine csSup_le ⟨_, ⟨H₀, rfl, hH₀_int⟩⟩ fun k ⟨H, hk, hHint⟩ ↦ ?_
    rw [← hk]
    refine Submodule.finrank_mono ?_
    rw [AffineSubspace.direction_mk']
    exact direction_le_tangentSubmodule hC hA hHint
  exact ⟨H₀, le_antisymm (le_convexPointDim_of_isInteriorInSubspace hH₀_int) hle, hH₀_int⟩

lemma isInteriorInSubspace_iff_direction_le_witness {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C)
    {A : E n} (hA : A ∈ C) {H_w H : AffineSubspace ℝ (E n)}
    (hw_dim : Module.finrank ℝ H_w.direction = convexPointDim C A)
    (hw_int : IsInteriorInSubspace C A H_w) :
    IsInteriorInSubspace C A H ↔ A ∈ H ∧ H.direction ≤ H_w.direction := by
  have hle_tan : H_w.direction ≤ tangentSubmodule hC hA :=
    direction_le_tangentSubmodule hC hA hw_int
  have htan_dim : Module.finrank ℝ (tangentSubmodule hC hA) = convexPointDim C A := by
    have h1 : Module.finrank ℝ H_w.direction ≤ Module.finrank ℝ (tangentSubmodule hC hA) :=
      Submodule.finrank_mono hle_tan
    have h2 : Module.finrank ℝ (tangentSubmodule hC hA) ≤ convexPointDim C A := by
      have h := le_convexPointDim_of_isInteriorInSubspace
        (isInteriorInSubspace_of_direction_le hC hA (AffineSubspace.self_mem_mk' _ _)
          (by rw [AffineSubspace.direction_mk']))
      rwa [AffineSubspace.direction_mk'] at h
    omega
  have hw_eq_tan : H_w.direction = tangentSubmodule hC hA :=
    Submodule.eq_of_le_of_finrank_eq hle_tan (hw_dim.trans htan_dim.symm)
  constructor
  · intro hH
    exact ⟨hH.mem_subspace, hw_eq_tan.symm ▸ direction_le_tangentSubmodule hC hA hH⟩
  · rintro ⟨hAH, hle⟩
    exact isInteriorInSubspace_of_direction_le hC hA hAH (hw_eq_tan ▸ hle)

lemma existsUnique_witness_convexPointDim {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C)
    {A : E n} (hA : A ∈ C) :
    ∃! H : AffineSubspace ℝ (E n),
      Module.finrank ℝ H.direction = convexPointDim C A ∧ IsInteriorInSubspace C A H := by
  obtain ⟨H₀, hdim₀, hint₀⟩ := exists_witness_convexPointDim hC hA
  refine ⟨H₀, ⟨hdim₀, hint₀⟩, fun H ⟨hdim, hint⟩ ↦ ?_⟩
  have hle : H.direction ≤ H₀.direction :=
    ((isInteriorInSubspace_iff_direction_le_witness hC hA hdim₀ hint₀).mp hint).2
  exact AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hdim₀.symm))
    ⟨A, hint.mem_subspace, hint₀.mem_subspace⟩

lemma convexPointDim_eq_finrank_iff_mem_interior {n : ℕ} {C : Set (E n)}
    (hC : Convex ℝ C) {A : E n} (hA : A ∈ C) :
    convexPointDim C A = n ↔ A ∈ interior C := by
  constructor
  · intro hdim
    obtain ⟨H, hH_dim, hH_int⟩ := exists_witness_convexPointDim hC hA
    have hH_dir : H.direction = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [hH_dim, hdim, finrank_euclideanSpace_fin])
    have hH_top : H = ⊤ := AffineSubspace.ext_of_direction_eq
      (hH_dir.trans (AffineSubspace.direction_top ℝ (E n) (E n)).symm)
      ⟨A, hH_int.mem_subspace, trivial⟩
    obtain ⟨r, hr, hball⟩ := hH_int.exists_ball
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun X hX ↦ ?_⟩)
    exact hball X (hH_top ▸ trivial) hX
  · intro hA_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int)
    have htop_int : IsInteriorInSubspace C A (⊤ : AffineSubspace ℝ (E n)) :=
      isInteriorInSubspace_iff_exists_ball.mpr ⟨trivial, r, hr, fun X _ hX ↦ hball hX⟩
    have hge : n ≤ convexPointDim C A := by
      have h := le_convexPointDim_of_isInteriorInSubspace htop_int
      rwa [AffineSubspace.direction_top ℝ (E n) (E n), finrank_top,
        finrank_euclideanSpace_fin] at h
    exact le_antisymm (convexPointDim_le_finrank C A) hge

lemma convexPointDim_eq_zero_iff_mem_extremePoints {n : ℕ} {C : Set (E n)}
    (hC : Convex ℝ C) {A : E n} (hA : A ∈ C) :
    convexPointDim C A = 0 ↔ A ∈ C.extremePoints ℝ := by
  constructor
  · intro hdim
    refine mem_extremePoints.mpr ⟨hA, fun x hx y hy hA_seg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hA_seg
    by_cases hxy : x = y
    · subst hxy
      have hAx : x = A := by simpa [← add_smul, hab] using hcomb
      exact ⟨hAx, hAx⟩
    · exfalso
      have hv_ne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hy_eq : A + a • (y - x) = y := by
        calc A + a • (y - x) = (a • x + b • y) + a • (y - x) := by rw [hcomb]
          _ = (a + b) • y := by module
          _ = y := by rw [hab, one_smul]
      have hx_eq : A - b • (y - x) = x := by
        calc A - b • (y - x) = (a • x + b • y) - b • (y - x) := by rw [hcomb]
          _ = (a + b) • x := by module
          _ = x := by rw [hab, one_smul]
      set t : ℝ := min a b
      have ht : 0 < t := lt_min ha hb
      have hpos : A + t • (y - x) ∈ C := by
        have h1 : A + t • (y - x) = (1 - t / a) • A + (t / a) • y := by
          conv_rhs => rw [← hy_eq]
          rw [show (1 - t / a) • A + (t / a) • (A + a • (y - x)) =
            A + ((t / a) * a) • (y - x) by module, div_mul_cancel₀ _ ha.ne']
        exact h1 ▸ hC hA hy (sub_nonneg.mpr ((div_le_one ha).mpr (min_le_left a b)))
          (div_nonneg ht.le ha.le) (by ring)
      have hneg : A - t • (y - x) ∈ C := by
        have h1 : A - t • (y - x) = (1 - t / b) • A + (t / b) • x := by
          conv_rhs => rw [← hx_eq]
          rw [show (1 - t / b) • A + (t / b) • (A - b • (y - x)) =
            A - ((t / b) * b) • (y - x) by module, div_mul_cancel₀ _ hb.ne']
        exact h1 ▸ hC hA hx (sub_nonneg.mpr ((div_le_one hb).mpr (min_le_right a b)))
          (div_nonneg ht.le hb.le) (by ring)
      let H := AffineSubspace.mk' A (Submodule.span ℝ {y - x})
      have hHint : IsInteriorInSubspace C A H :=
        isInteriorInSubspace_of_direction_le hC hA (AffineSubspace.self_mem_mk' _ _)
          (by
            rw [AffineSubspace.direction_mk', Submodule.span_singleton_le_iff_mem]
            exact ⟨t, ht, hpos, hneg⟩)
      have h1 : 1 ≤ convexPointDim C A := by
        have h := le_convexPointDim_of_isInteriorInSubspace hHint
        rwa [AffineSubspace.direction_mk', finrank_span_singleton hv_ne] at h
      omega
  · intro hA_ext
    by_contra hne
    obtain ⟨H, hdim, hHint⟩ := exists_witness_convexPointDim hC hA
    have hdir_ne : H.direction ≠ ⊥ := fun h0 ↦ by
      rw [h0, finrank_bot] at hdim; exact hne hdim.symm
    obtain ⟨v, hv_dir, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
    obtain ⟨t, ht, hseg⟩ := hHint.exists_segment hv_dir
    have hplus : A + t • v ∈ C := hseg t ⟨by linarith, le_rfl⟩
    have hminus : A - t • v ∈ C := by
      simpa [sub_eq_add_neg, neg_smul] using hseg (-t) ⟨le_rfl, by linarith⟩
    have hA_open : A ∈ openSegment ℝ (A - t • v) (A + t • v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h_eq := (mem_extremePoints.mp hA_ext).2 (A - t • v) hminus (A + t • v) hplus hA_open
    have htv : t • v = 0 := add_left_cancel (by simpa using h_eq.2 : A + t • v = A + 0)
    exact hv_ne ((smul_eq_zero.mp htv).resolve_left ht.ne')

end PointDimension

/-! ### Exterior chord pullback from planar interior intersection -/

section ExteriorPullback

private lemma planeIso_toFun_smul_unitDir_zero {n : ℕ} {O : E n} (p : PlaneIso2D O) (r : ℝ) :
    p.toFun (r • unitDir 0) = O + r • p.e₁ := by
  rw [PlaneIso2D.toFun_def]
  simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
    Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_smul, add_zero]

private lemma ray_smul_mem_segment_bounds {C₂ : Set E2} {A B : E2} {φ tB k : ℝ}
    (hA_ray : A ∈ rayLine (0 : E2) φ) (hA_ne : A ≠ 0) (hB_eq : B = tB • A) (htB : tB < 1)
    (hseg : (rayLine (0 : E2) φ : Set E2) ∩ C₂ = segment ℝ A B) (hkC : k • A ∈ C₂) :
    tB ≤ k ∧ k ≤ 1 := by
  have hk_ray : k • A ∈ rayLine (0 : E2) φ := by
    rcases mem_rayLine_iff.mp hA_ray with ⟨s, hs⟩
    refine mem_rayLine_iff.mpr ⟨k * s, ?_⟩
    rw [zero_add, mul_smul, ← zero_add (s • unitDir φ), ← hs]
  have hmem := (Set.ext_iff.mp hseg (k • A)).mp ⟨hk_ray, hkC⟩
  rw [segment_eq_image] at hmem
  obtain ⟨u, hu, hu_eq⟩ := hmem
  dsimp only at hu_eq
  have hcoeff : ((1 - u) + u * tB) • A = k • A := by
    simpa [hB_eq, add_smul, smul_smul] using hu_eq
  have hzero : ((1 - u) + u * tB - k) • A = 0 := by rw [sub_smul, hcoeff, sub_self]
  have heq : 1 - u + u * tB = k := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hA_ne)
  exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

private lemma exteriorEndpoints_mem_frontier_fd {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (h0 : (0 : E2) ∉ C₂) {φ : ℝ} (hφ : φ ∈ exteriorChordDomain C₂ 0) :
    exteriorFarEndpoint C₂ 0 φ ∈ frontier C₂ ∧
      exteriorNearEndpoint C₂ 0 φ ∈ frontier C₂ := by
  obtain ⟨hAB, hseg, hB_seg⟩ := exteriorEndpoints_spec hφ
  set A := exteriorFarEndpoint C₂ 0 φ
  set B := exteriorNearEndpoint C₂ 0 φ
  have hA_C : A ∈ C₂ := (hseg ▸ left_mem_segment ℝ A B).2
  have hB_C : B ∈ C₂ := (hseg ▸ right_mem_segment ℝ A B).2
  have hA0 : A ≠ 0 := fun h ↦ h0 (h ▸ hA_C)
  have hB0 : B ≠ 0 := fun h ↦ h0 (h ▸ hB_C)
  have hA_ray : A ∈ rayLine (0 : E2) φ := (hseg ▸ left_mem_segment ℝ A B).1
  rw [segment_eq_image] at hB_seg
  obtain ⟨tB, htB, hB_eq⟩ := hB_seg
  dsimp only at hB_eq
  have htB_pos : 0 < tB :=
    lt_of_le_of_ne htB.1 (by rintro rfl; exact hB0 (by simpa using hB_eq.symm))
  have htB_lt1 : tB < 1 := lt_of_le_of_ne htB.2 (by rintro rfl; exact hAB (by simpa using hB_eq))
  have hB_smul : B = tB • A := by simpa using hB_eq.symm
  refine ⟨hC₂_closed.frontier_eq ▸ ⟨hA_C, fun hA_int ↦ ?_⟩,
    hC₂_closed.frontier_eq ▸ ⟨hB_C, fun hB_int ↦ ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA_int)
    set δ := ε / (2 * ‖A‖)
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hA0))
    have hmem : (1 + δ) • A ∈ C₂ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (1 + δ) • A - A = δ • A by module,
        norm_smul, Real.norm_of_nonneg hδ.le,
        show δ * ‖A‖ = ε / 2 by dsimp [δ]; field_simp [norm_ne_zero_iff.mpr hA0]]
      linarith)
    linarith [(ray_smul_mem_segment_bounds hA_ray hA0 hB_smul htB_lt1 hseg hmem).2]
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hB_int)
    set δ := min (tB / 2) (ε / (2 * ‖A‖))
    have hδ : 0 < δ :=
      lt_min (half_pos htB_pos) (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hA0)))
    have hmem : (tB - δ) • A ∈ C₂ := hball (by
      rw [Metric.mem_ball, dist_eq_norm,
        show (tB - δ) • A - B = (-δ) • A by rw [hB_smul]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
      have hmul := (le_div_iff₀ (mul_pos two_pos (norm_pos_iff.mpr hA0))).mp
        (min_le_right (tB / 2) (ε / (2 * ‖A‖)))
      linarith)
    linarith [(ray_smul_mem_segment_bounds hA_ray hA0 hB_smul htB_lt1 hseg hmem).1]

/-- Pullback of exterior chord local maximality onto a 2-plane `p` when
`segment (p.coord A*) (p.coord B*)` meets `interior (p.toFun ⁻¹' C)` (without requiring
`interior C` to meet `segment A* B*`). -/
lemma PlaneIso2D.isExteriorChordLocalMax_transfer_of_plane_meet {n : ℕ} {C : Set (E n)}
    {O A_star B_star : E n} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∉ C)
    (hmax : IsExteriorChordLocalMax C O A_star B_star) (hAB : A_star ≠ B_star)
    (p : PlaneIso2D O) (he₁ : p.e₁ = ‖A_star - O‖⁻¹ • (A_star - O))
    (hmeet₂ : (segment ℝ (p.coord A_star) (p.coord B_star) ∩ interior (p.toFun ⁻¹' C)).Nonempty) :
    let C₂ := p.toFun ⁻¹' C
    (0 : E2) ∉ C₂ ∧ (interior C₂).Nonempty ∧
    (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0) ∧
    exteriorFarEndpoint C₂ 0 0 = p.coord A_star ∧
    exteriorNearEndpoint C₂ 0 0 = p.coord B_star ∧
    IsLocalMax (exteriorChordLength C₂ 0) 0 := by
  intro C₂
  obtain ⟨hchord_star, U, V, hU, hV, hAU, hBV, hge⟩ := isExteriorChordLocalMax_iff.mp hmax
  obtain ⟨hA_fr, hB_fr, hB_seg, hseg_chord⟩ := isExteriorChord_iff.mp hchord_star
  obtain ⟨hAO, hBO⟩ := hchord_star.ne_origin hC_closed hO
  set rA := dist O A_star
  set rB := dist O B_star
  have hrA_norm : rA = ‖A_star - O‖ := by dsimp [rA]; rw [dist_eq_norm, norm_sub_rev]
  have hA_eq : A_star = O + rA • p.e₁ := by
    rw [he₁, smul_smul, hrA_norm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)),
      one_smul, add_sub_cancel]
  have hpA : p.toFun (rA • unitDir 0) = A_star :=
    (planeIso_toFun_smul_unitDir_zero p rA).trans hA_eq.symm
  have hxA : p.coord A_star = rA • unitDir 0 := by
    conv_lhs => rw [← hpA]
    exact p.coord_toFun _
  have hrB_pos : 0 < rB := dist_pos.mpr hBO.symm
  obtain ⟨t, ht, hBt⟩ := segment_eq_image ℝ O A_star ▸ hB_seg
  dsimp only at hBt
  have ht0 : t ≠ 0 := by rintro rfl; apply hBO; simpa using hBt.symm
  have ht1 : t ≠ 1 := by rintro rfl; apply hAB; simpa using hBt
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hBO_vec : B_star - O = t • (A_star - O) := by rw [← hBt]; module
  have hrB_eq : rB = t * rA := by
    dsimp [rB, rA]
    rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul, Real.norm_of_nonneg ht_pos.le,
      dist_eq_norm, norm_sub_rev]
  have hrBA : rB < rA := by rw [hrB_eq]; nlinarith [dist_pos.mpr hAO.symm]
  have hpB : p.toFun (rB • unitDir 0) = B_star := by
    rw [planeIso_toFun_smul_unitDir_zero, hrB_eq, mul_smul,
      show rA • p.e₁ = A_star - O by rw [hA_eq, add_sub_cancel_left], ← hBO_vec, add_sub_cancel]
  have hxB : p.coord B_star = rB • unitDir 0 := by
    conv_lhs => rw [← hpB]
    exact p.coord_toFun _
  have hC₂_closed := p.preimage_isClosed hC_closed
  have hC₂_conv := p.preimage_convex hC_conv
  have h0_not : (0 : E2) ∉ C₂ := by simpa [C₂, p.toFun_zero] using hO
  have hC₂_int : (interior C₂).Nonempty := ⟨hmeet₂.some, hmeet₂.some_mem.2⟩
  have hmap0 : (rayLine (0 : E2) 0).map p.toAffineMap =
      AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) := by
    rw [planeIso_map_rayLine]
    have hunit : p.toFun (unitDir 0) - O = p.e₁ := by
      rw [PlaneIso2D.toFun_def]; simp [unitDir_apply_zero, unitDir_apply_one]
    congr 1; rw [hunit, show A_star - O = rA • p.e₁ by rw [hA_eq, add_sub_cancel_left]]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 rA (by linarith [hrB_pos])) p.e₁).symm
  have hseg0 : (rayLine (0 : E2) 0 : Set E2) ∩ C₂ =
      segment ℝ (rA • unitDir 0) (rB • unitDir 0) := by
    ext x
    have h1 : x ∈ (rayLine (0 : E2) 0 : Set E2) ↔
        p.toFun x ∈ (AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) : Set (E n)) := by
      rw [← hmap0]; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ p.injective_toFun hyx ▸ hy⟩
    have h2 : p.toFun x ∈ (AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) : Set (E n)) ∩ C ↔
        p.toFun x ∈ segment ℝ A_star B_star := Set.ext_iff.mp hseg_chord (p.toFun x)
    have h3 : p.toFun x ∈ segment ℝ A_star B_star ↔
        x ∈ segment ℝ (rA • unitDir 0) (rB • unitDir 0) := by
      rw [← hpA, ← hpB, ← p.preimage_segment]; rfl
    exact (and_congr_left fun _ ↦ h1).trans (h2.trans h3)
  have hmeet_r : (segment ℝ (rA • unitDir 0) (rB • unitDir 0) ∩ interior C₂).Nonempty := by
    simpa [← hxA, ← hxB] using hmeet₂
  obtain ⟨h0_dom, hfar0, hnear0, hcontA, hcontB⟩ :=
    zero_mem_interior_exteriorChordDomain hC₂_closed hC₂_conv h0_not hrB_pos hrBA hseg0 hmeet_r
  refine ⟨h0_not, hC₂_int, h0_dom, hfar0.trans hxA.symm, hnear0.trans hxB.symm, ?_⟩
  have h0_len : exteriorChordLength C₂ 0 0 = dist A_star B_star := by
    rw [exteriorChordLength_eq_dist h0_not (interior_subset h0_dom), hfar0, hnear0,
      ← p.dist_toFun, hpA, hpB]
  have hcA : ContinuousAt (fun φ ↦ p.toFun (exteriorFarEndpoint C₂ 0 φ)) 0 :=
    p.continuous_toFun.continuousAt.comp hcontA
  have hcB : ContinuousAt (fun φ ↦ p.toFun (exteriorNearEndpoint C₂ 0 φ)) 0 :=
    p.continuous_toFun.continuousAt.comp hcontB
  have hU' : U ∈ 𝓝 (p.toFun (exteriorFarEndpoint C₂ 0 0)) := by
    rw [hfar0, hpA]; exact hU.mem_nhds hAU
  have hV' : V ∈ 𝓝 (p.toFun (exteriorNearEndpoint C₂ 0 0)) := by
    rw [hnear0, hpB]; exact hV.mem_nhds hBV
  filter_upwards [mem_interior_iff_mem_nhds.mp h0_dom,
    hcA.preimage_mem_nhds hU', hcB.preimage_mem_nhds hV'] with φ hφ hUφ hVφ
  obtain ⟨_, hseg, hB_segφ⟩ := exteriorEndpoints_spec hφ
  obtain ⟨hA_fr2, hB_fr2⟩ := exteriorEndpoints_mem_frontier_fd hC₂_closed h0_not hφ
  set Aφ := exteriorFarEndpoint C₂ 0 φ
  set Bφ := exteriorNearEndpoint C₂ 0 φ
  have hAφ_C : p.toFun Aφ ∈ C :=
    (hC_closed.frontier_eq ▸ p.toFun_mem_frontier_of_mem_frontier hC_closed hA_fr2).1
  have hAφ_ne0 : Aφ ≠ 0 := fun h ↦ hO (by rw [← p.toFun_zero, ← h]; exact hAφ_C)
  obtain ⟨tA, htA⟩ := mem_rayLine_iff.mp (hseg ▸ left_mem_segment ℝ Aφ Bφ).1
  have htA0 : tA ≠ 0 := by rintro rfl; exact hAφ_ne0 (by simpa using htA)
  have hmap_eq : (rayLine (0 : E2) φ).map p.toAffineMap =
      AffineSubspace.mk' O (Submodule.span ℝ {p.toFun Aφ - O}) := by
    rw [planeIso_map_rayLine]
    have hAφ_sub : p.toFun Aφ - O = tA • (p.toFun (unitDir φ) - O) := by
      have h1 : Aφ = tA • unitDir φ := by simpa using htA
      rw [h1]
      simp only [PlaneIso2D.toFun_def, PiLp.smul_apply, smul_eq_mul]
      module
    congr 1; rw [hAφ_sub]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 tA htA0) _).symm
  have hseg_n : (AffineSubspace.mk' O (Submodule.span ℝ {p.toFun Aφ - O}) : Set (E n)) ∩ C =
      segment ℝ (p.toFun Aφ) (p.toFun Bφ) := by
    rw [← hmap_eq, ← p.image_segment Aφ Bφ, ← hseg]
    ext Z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxC⟩; exact ⟨x, ⟨hx, hxC⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxC⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxC⟩
  have hB_seg_n : p.toFun Bφ ∈ segment ℝ O (p.toFun Aφ) := by
    have hmem : p.toFun Bφ ∈ p.toFun '' segment ℝ 0 Aφ := ⟨Bφ, hB_segφ, rfl⟩
    rwa [p.image_segment, p.toFun_zero] at hmem
  have hchord : IsExteriorChord C O (p.toFun Aφ) (p.toFun Bφ) := isExteriorChord_iff.mpr
    ⟨p.toFun_mem_frontier_of_mem_frontier hC_closed hA_fr2,
      p.toFun_mem_frontier_of_mem_frontier hC_closed hB_fr2, hB_seg_n, hseg_n⟩
  rw [exteriorChordLength_eq_dist h0_not hφ, ← p.dist_toFun, h0_len]
  exact hge _ _ hchord hUφ hVφ

end ExteriorPullback

/-! ### Proposition 26 and Corollary 27 -/

section Prop26AndCor27

private lemma convex_ray_param_bound {n : ℕ} {C : Set (E n)} (hC : Convex ℝ C) {O v : E n}
    (hM : O + (1 : ℝ) • v ∈ C) {q s : ℝ} (hq : O + q • v ∉ C) (hs : O + s • v ∈ C) :
    (1 < q → s < q) ∧ (q < 1 → q < s) := by
  refine ⟨fun h1q ↦ by_contra fun hge ↦ ?_, fun hq1 ↦ by_contra fun hle ↦ ?_⟩
  · push Not at hge
    have hden : s - 1 ≠ 0 := by linarith
    have hcomb : O + q • v = ((s - q) / (s - 1)) • (O + (1 : ℝ) • v) +
        ((q - 1) / (s - 1)) • (O + s • v) := by
      rw [show ((s - q) / (s - 1)) • (O + (1 : ℝ) • v) + ((q - 1) / (s - 1)) • (O + s • v) =
        ((s - q) / (s - 1) + (q - 1) / (s - 1)) • O +
        ((s - q) / (s - 1) + (q - 1) / (s - 1) * s) • v by module,
        show (s - q) / (s - 1) + (q - 1) / (s - 1) = 1 by field_simp [hden]; ring,
        show (s - q) / (s - 1) + (q - 1) / (s - 1) * s = q by field_simp [hden]; ring,
        one_smul]
    exact hq (hcomb ▸ hC hM hs (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) (by field_simp [hden]; ring))
  · push Not at hle
    have hden : 1 - s ≠ 0 := by linarith
    have hcomb : O + q • v = ((q - s) / (1 - s)) • (O + (1 : ℝ) • v) +
        ((1 - q) / (1 - s)) • (O + s • v) := by
      rw [show ((q - s) / (1 - s)) • (O + (1 : ℝ) • v) + ((1 - q) / (1 - s)) • (O + s • v) =
        ((q - s) / (1 - s) + (1 - q) / (1 - s)) • O +
        ((q - s) / (1 - s) + (1 - q) / (1 - s) * s) • v by module,
        show (q - s) / (1 - s) + (1 - q) / (1 - s) = 1 by field_simp [hden]; ring,
        show (q - s) / (1 - s) + (1 - q) / (1 - s) * s = q by field_simp [hden]; ring,
        one_smul]
    exact hq (hcomb ▸ hC hM hs (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) (by field_simp [hden]; ring))

private lemma ray_not_interior_of_ext {n : ℕ} {C : Set (E n)} {O v : E n} (hv : v ≠ 0)
    {s sig : ℝ} (hsig : |sig| = 1) (hext : ∀ t' > 0, O + (s + sig * t') • v ∉ C) :
    O + s • v ∉ interior C := fun hint ↦ by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  set t' := ρ / (2 * ‖v‖)
  have ht' : 0 < t' := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hv))
  have hm : O + (s + sig * t') • v ∈ C := hball (by
    rw [Metric.mem_ball, dist_eq_norm,
      show O + (s + sig * t') • v - (O + s • v) = (sig * t') • v by module,
      norm_smul, Real.norm_eq_abs, abs_mul, hsig, one_mul, abs_of_pos ht',
      show t' * ‖v‖ = ρ / 2 by dsimp [t']; field_simp [norm_ne_zero_iff.mpr hv]]
    linarith)
  exact hext t' ht' hm

/-- An exterior local maximizer `[A*, B*]` on a closed convex set with nonempty interior has
distinct endpoints (`A* ≠ B*`). -/
lemma exterior_localMax_ne_endpoints {n : ℕ} {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    {O A_star B_star : E n} (hO : O ∉ C)
    (hmax : IsExteriorChordLocalMax C O A_star B_star) : A_star ≠ B_star := by
  intro heq; subst heq
  obtain ⟨hchord, U, V, hU, hV, hAU, hBV, hge⟩ := isExteriorChordLocalMax_iff.mp hmax
  obtain ⟨hA_fr, _, _, hseg_chord⟩ := isExteriorChord_iff.mp hchord
  have hAO : A_star ≠ O := (hchord.ne_origin hC_closed hO).1
  obtain ⟨M₀, hM₀_int⟩ := hC_int
  have hA_C : A_star ∈ C := (hC_closed.frontier_eq ▸ hA_fr).1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hU.inter hV).mem_nhds ⟨hAU, hBV⟩)
  have hAO_pos : 0 < ‖A_star - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAO)
  set δ : ℝ := min (1 / 4) (r / (4 * ‖A_star - O‖))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr (mul_pos (by norm_num) hAO_pos))
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_norm : δ * ‖A_star - O‖ ≤ r / 4 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hAO_pos)).mp
      (min_le_right (1 / 4) (r / (4 * ‖A_star - O‖)))
    linarith
  have hoff_not : ∀ {c : ℝ}, c ≠ 1 → O + c • (A_star - O) ∉ C := fun {c} hc hmem ↦ by
    have hline : O + c • (A_star - O) ∈
        (AffineSubspace.mk' O (Submodule.span ℝ {A_star - O}) : Set (E n)) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    have hseg := (Set.ext_iff.mp hseg_chord _).mp ⟨hline, hmem⟩
    rw [segment_same, Set.mem_singleton_iff] at hseg
    have h0 : (c - 1) • (A_star - O) = 0 := by
      have h1 : O + c • (A_star - O) - A_star = (c - 1) • (A_star - O) := by module
      rw [hseg, sub_self] at h1; exact h1.symm
    exact hc (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hAO)))
  obtain ⟨η₁, hη₁, hball₁⟩ :=
    Metric.mem_nhds_iff.mp (hC_closed.isOpen_compl.mem_nhds (hoff_not (c := 1 + δ) (by linarith)))
  obtain ⟨η₂, hη₂, hball₂⟩ :=
    Metric.mem_nhds_iff.mp (hC_closed.isOpen_compl.mem_nhds (hoff_not (c := 1 - δ) (by linarith)))
  set η : ℝ := min (r / 4) (min η₁ η₂ / 2)
  have hη : 0 < η := lt_min (by linarith) (half_pos (lt_min hη₁ hη₂))
  have hMA_pos : 0 < ‖M₀ - A_star‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hA_fr.2 (h ▸ hM₀_int))
  set ε : ℝ := min (1 / 2) (η / (2 * ‖M₀ - A_star‖))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (mul_pos two_pos hMA_pos))
  set M : E n := (1 - ε) • A_star + ε • M₀
  have hM_int : M ∈ interior C := hC_conv.combo_self_interior_mem_interior hA_C hM₀_int
    (by linarith [min_le_left (1 / 2 : ℝ) (η / (2 * ‖M₀ - A_star‖))]) hε_pos (by ring)
  have hM_dist : ‖M - A_star‖ < η := by
    rw [show M - A_star = ε • (M₀ - A_star) by dsimp [M]; module,
      norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hmul := (le_div_iff₀ (mul_pos two_pos hMA_pos)).mp
      (min_le_right (1 / 2) (η / (2 * ‖M₀ - A_star‖)))
    linarith
  have hM_C : M ∈ C := interior_subset hM_int
  have hMO : M ≠ O := fun h ↦ hO (h ▸ hM_C)
  have hPpos_not : O + (1 + δ) • (M - O) ∉ C := hball₁ (by
    rw [Metric.mem_ball, dist_eq_norm,
      show O + (1 + δ) • (M - O) - (O + (1 + δ) • (A_star - O)) =
        (1 + δ) • (M - A_star) by module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1 : η ≤ η₁ / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (by norm_num))
    nlinarith)
  have hPneg_not : O + (1 - δ) • (M - O) ∉ C := hball₂ (by
    rw [Metric.mem_ball, dist_eq_norm,
      show O + (1 - δ) • (M - O) - (O + (1 - δ) • (A_star - O)) =
        (1 - δ) • (M - A_star) by module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1 : η ≤ η₂ / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num))
    nlinarith)
  set S : Set ℝ := {s : ℝ | O + s • (M - O) ∈ C}
  have hS_closed : IsClosed S :=
    hC_closed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hM_one : O + (1 : ℝ) • (M - O) ∈ C := by simpa using hM_C
  have hS_ne : S.Nonempty := ⟨1, hM_one⟩
  have hS_upper : ∀ s ∈ S, s < 1 + δ := fun s hs ↦
    (convex_ray_param_bound hC_conv hM_one hPpos_not hs).1 (by linarith)
  have hS_lower : ∀ s ∈ S, 1 - δ < s := fun s hs ↦
    (convex_ray_param_bound hC_conv hM_one hPneg_not hs).2 (by linarith)
  have hS_bddA : BddAbove S := ⟨1 + δ, fun s hs ↦ (hS_upper s hs).le⟩
  have hS_bddB : BddBelow S := ⟨1 - δ, fun s hs ↦ (hS_lower s hs).le⟩
  set sMax := sSup S
  set sMin := sInf S
  have hsMax_mem : sMax ∈ S := hS_closed.csSup_mem hS_ne hS_bddA
  have hsMin_mem : sMin ∈ S := hS_closed.csInf_mem hS_ne hS_bddB
  have hM_open : ∀ᶠ s in 𝓝 (1 : ℝ), s ∈ S :=
    Filter.Eventually.mono
      ((isOpen_interior.preimage
        (continuous_const.add (continuous_id.smul continuous_const) :
          Continuous (fun s : ℝ ↦ O + s • (M - O)))).mem_nhds
        (by simpa using hM_int)) fun s hs ↦
          show O + s • (M - O) ∈ C from interior_subset (by exact hs)
  obtain ⟨τ, hτ, hτ_ball⟩ := Metric.eventually_nhds_iff.mp hM_open
  have hsMax_gt : 1 < sMax := by
    have hm : 1 + τ / 2 ∈ S := hτ_ball (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hτ)]; linarith)
    linarith [le_csSup hS_bddA hm]
  have hsMin_lt : sMin < 1 := by
    have hm : 1 - τ / 2 ∈ S := hτ_ball (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hτ)]; linarith)
    linarith [csInf_le hS_bddB hm]
  have hsMin_pos : 0 < sMin := by linarith [hS_lower sMin hsMin_mem]
  have hsMax_lt : sMax < 1 + δ := hS_upper sMax hsMax_mem
  have hsMin_gt : 1 - δ < sMin := hS_lower sMin hsMin_mem
  set A := O + sMax • (M - O)
  set B := O + sMin • (M - O)
  have hAB_ne : A ≠ B := fun h ↦ by
    have h0 : (sMax - sMin) • (M - O) = 0 := by
      have h1 : A - B = (sMax - sMin) • (M - O) := by dsimp [A, B]; module
      rw [h, sub_self] at h1; exact h1.symm
    rcases smul_eq_zero.mp h0 with hnum | hvec
    · linarith
    · exact hMO (sub_eq_zero.mp hvec)
  have hdist_ball : ∀ {s : ℝ}, 0 < s → |s - 1| ≤ δ → O + s • (M - O) ∈ Metric.ball A_star r :=
    fun {s} hs_pos hs_abs ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show O + s • (M - O) - A_star = (s - 1) • (A_star - O) + s • (M - A_star) by module]
      have h1 := norm_add_le ((s - 1) • (A_star - O)) (s • (M - A_star))
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hs_pos.le] at h1
      have h2 : |s - 1| * ‖A_star - O‖ ≤ δ * ‖A_star - O‖ :=
        mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)
      have h3 : η ≤ r / 4 := min_le_left _ _
      have hs_lt2 : s < 2 := by linarith [(abs_le.mp hs_abs).2]
      nlinarith [hδ_norm]
  have hA_ball : A ∈ Metric.ball A_star r :=
    hdist_ball (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hB_ball : B ∈ Metric.ball A_star r :=
    hdist_ball hsMin_pos (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hA_fr2 : A ∈ frontier C := hC_closed.frontier_eq ▸ ⟨hsMax_mem,
    ray_not_interior_of_ext (sub_ne_zero.mpr hMO) (sig := 1) (by norm_num)
      fun t' ht' hm ↦ by
        have h1 : sMax + t' ∈ S := by
          change O + (sMax + t') • (M - O) ∈ C
          simpa [one_mul] using hm
        linarith [le_csSup hS_bddA h1]⟩
  have hB_fr2 : B ∈ frontier C := hC_closed.frontier_eq ▸ ⟨hsMin_mem,
    ray_not_interior_of_ext (sub_ne_zero.mpr hMO) (sig := -1) (by norm_num)
      fun t' ht' hm ↦ by
        have h1 : sMin - t' ∈ S := by
          change O + (sMin - t') • (M - O) ∈ C
          simpa [sub_eq_add_neg, neg_one_mul] using hm
        linarith [csInf_le hS_bddB h1]⟩
  have hB_seg2 : B ∈ segment ℝ O A := by
    refine ⟨1 - sMin / sMax, sMin / sMax,
      sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
      div_nonneg hsMin_pos.le (by linarith), by ring, ?_⟩
    dsimp [A, B]; rw [show (1 - sMin / sMax) • O + (sMin / sMax) • (O + sMax • (M - O)) =
      O + ((sMin / sMax) * sMax) • (M - O) by module, div_mul_cancel₀ _ (by linarith)]
  have hline_eq : (AffineSubspace.mk' O (Submodule.span ℝ {A - O}) : Set (E n)) ∩ C =
      segment ℝ A B := by
    have hspan : Submodule.span ℝ {A - O} = Submodule.span ℝ {M - O} := by
      rw [show A - O = sMax • (M - O) by dsimp [A]; abel]
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 sMax (by linarith)) _
    ext Z; constructor
    · rintro ⟨hZl, hZC⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hspan, Submodule.mem_span_singleton,
        vsub_eq_sub] at hZl
      rcases hZl with ⟨s, hs⟩
      have hZ_eq : Z = O + s • (M - O) := eq_add_of_sub_eq' hs.symm
      have hs_S : s ∈ S := by change O + s • (M - O) ∈ C; rwa [← hZ_eq]
      have hs_le : s ≤ sMax := le_csSup hS_bddA hs_S
      have hs_ge : sMin ≤ s := csInf_le hS_bddB hs_S
      have hden : 0 < sMax - sMin := by linarith
      refine ⟨1 - (sMax - s) / (sMax - sMin), (sMax - s) / (sMax - sMin),
        sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
        div_nonneg (by linarith) hden.le, by ring, ?_⟩
      rw [hZ_eq]; dsimp [A, B]
      rw [show (1 - (sMax - s) / (sMax - sMin)) • (O + sMax • (M - O)) +
        ((sMax - s) / (sMax - sMin)) • (O + sMin • (M - O)) =
        O + ((1 - (sMax - s) / (sMax - sMin)) * sMax +
          (sMax - s) / (sMax - sMin) * sMin) • (M - O) by module]
      congr 2; field_simp [hden.ne']; ring
    · intro hZ_seg
      refine ⟨?_, hC_conv.segment_subset hsMax_mem hsMin_mem hZ_seg⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hspan, Submodule.mem_span_singleton,
        vsub_eq_sub]
      rcases hZ_seg with ⟨a, b, _, _, hab, rfl⟩
      refine ⟨a * sMax + b * sMin, ?_⟩
      dsimp [A, B]
      rw [show a • (O + sMax • (M - O)) + b • (O + sMin • (M - O)) - O =
        (a + b - 1) • O + (a * sMax + b * sMin) • (M - O) by module, hab, sub_self, zero_smul,
        zero_add]
  have hle := hge A B (isExteriorChord_iff.mpr ⟨hA_fr2, hB_fr2, hB_seg2, hline_eq⟩)
    (hball hA_ball).1 (hball hB_ball).2
  rw [dist_self] at hle
  exact hAB_ne (dist_le_zero.mp hle)

private lemma planeIso_toFun_add_smul {n : ℕ} {O : E n} (p : PlaneIso2D O)
    (x y : E2) (t : ℝ) :
    p.toFun (x + t • y) = p.toFun x + t • (p.toFun y - O) := by
  simp only [PlaneIso2D.toFun_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  module

private lemma planeIso_toFun_add_smul_sub {n : ℕ} {O : E n} (p : PlaneIso2D O)
    (x y : E2) (t : ℝ) :
    p.toFun (x + t • (y - x)) = p.toFun x + t • (p.toFun y - p.toFun x) := by
  simp only [PlaneIso2D.toFun_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  module

private lemma planeIso_ofUnitAndVec_setup {n : ℕ} {O A B e₁ k : E n} (he₁ : ‖e₁‖ = 1)
    (hk_not : k ∉ Submodule.span ℝ {e₁}) {rA sB : ℝ}
    (hA : A = O + rA • e₁) (hB : B = O + sB • e₁) :
    let p := PlaneIso2D.ofUnitAndVec O e₁ k he₁ hk_not
    let v := p.coord (O + k)
    p.toFun !₂[rA, 0] = A ∧ p.toFun !₂[sB, 0] = B ∧
    p.coord A = !₂[rA, 0] ∧ p.coord B = !₂[sB, 0] ∧
    p.toFun v = O + k ∧ v ≠ 0 ∧ v 1 ≠ 0 := by
  intro p v
  have hp_smul : ∀ r : ℝ, p.toFun !₂[r, 0] = O + r • e₁ := fun r ↦ by
    have h1 : !₂[r, 0] = r • unitDir 0 := by
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
    rw [h1, planeIso_toFun_smul_unitDir_zero, PlaneIso2D.ofUnitAndVec_e₁]
  have hpA : p.toFun !₂[rA, 0] = A := (hp_smul rA).trans hA.symm
  have hpB : p.toFun !₂[sB, 0] = B := (hp_smul sB).trans hB.symm
  have hOhp : O + k ∈ p.plane := PlaneIso2D.add_mem_ofUnitAndVec_plane O e₁ k he₁ hk_not
  have hpv : p.toFun v = O + k := (p.mem_plane_iff.mp hOhp).symm
  have hk_ne : k ≠ 0 := fun h0 ↦ hk_not (h0 ▸ Submodule.zero_mem _)
  have hv_ne : v ≠ 0 := fun h0 ↦ hk_ne (add_left_cancel (by
    simpa [h0, p.toFun_zero] using hpv.symm : O + k = O + 0))
  have hv1 : v 1 ≠ 0 := fun h1 ↦ hk_not (Submodule.mem_span_singleton.mpr ⟨v 0, by
    have h2 : p.toFun v - O = v 0 • p.e₁ + v 1 • p.e₂ := by rw [PlaneIso2D.toFun_def]; module
    rw [hpv, add_sub_cancel_left, h1, zero_smul, add_zero, PlaneIso2D.ofUnitAndVec_e₁] at h2
    exact h2.symm⟩)
  exact ⟨hpA, hpB, by conv_lhs => rw [← hpA]; exact p.coord_toFun _,
    by conv_lhs => rw [← hpB]; exact p.coord_toFun _, hpv, hv_ne, hv1⟩

private lemma not_mem_span_dir {n : ℕ} {O A B h : E n} {H : AffineSubspace ℝ (E n)}
    (hAH : A ∈ H) (hBH : B ∉ H) (hh_ne : h ≠ 0)
    {c : ℝ} (hBA : B - A = c • (A - O)) (hh_dir : h ∈ H.direction) :
    h ∉ Submodule.span ℝ {‖A - O‖⁻¹ • (A - O)} := fun hmem ↦ by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have ht0 : t ≠ 0 := by rintro rfl; exact hh_ne (by simpa using ht.symm)
  have hAO_ne : A - O ≠ 0 := fun h0 ↦ hh_ne (by rw [← ht, h0, smul_zero, smul_zero])
  have hAO_dir : A - O ∈ H.direction := by
    have h1 : A - O = (‖A - O‖ / t) • h := by
      rw [← ht, smul_smul, show ‖A - O‖ / t * t = ‖A - O‖ by field_simp [ht0],
        smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hAO_ne), one_smul]
    exact h1 ▸ H.direction.smul_mem _ hh_dir
  have hB_mem : B ∈ H := by
    rw [eq_add_of_sub_eq hBA]
    exact AffineSubspace.vadd_mem_of_mem_direction (H.direction.smul_mem c hAO_dir) hAH
  exact hBH hB_mem

private lemma param_mem_segment_of_exteriorChord {n : ℕ} {C : Set (E n)} {O A B : E n}
    (hAO : A ≠ O) {u : ℝ} (hBu : (1 - u) • O + u • A = B)
    (hseg : (AffineSubspace.mk' O (Submodule.span ℝ {A - O}) : Set (E n)) ∩ C = segment ℝ A B)
    {r : ℝ} (hrC : O + r • (A - O) ∈ C) :
    (u ≤ 1 → u ≤ r ∧ r ≤ 1) := by
  intro hu1
  have hline : O + r • (A - O) ∈
      (AffineSubspace.mk' O (Submodule.span ℝ {A - O}) : Set (E n)) := by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  have hmem := (Set.ext_iff.mp hseg _).mp ⟨hline, hrC⟩
  rw [segment_eq_image] at hmem
  obtain ⟨w, hw, hw_eq⟩ := hmem
  dsimp only at hw_eq
  have hvec : r • (A - O) = (1 - w + w * u) • (A - O) := by
    have h1 := congr_arg (· - O) hw_eq
    rw [add_sub_cancel_left] at h1
    rw [← h1, ← hBu]; module
  have hdiff0 : (r - (1 - w + w * u)) • (A - O) = 0 := by rw [sub_smul, hvec, sub_self]
  have heq : r = 1 - w + w * u :=
    sub_eq_zero.mp ((smul_eq_zero.mp hdiff0).resolve_right (sub_ne_zero.mpr hAO))
  exact ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩

private lemma parallel_strip_setup {n : ℕ} {C : Set (E n)} {O A B e₁ h : E n}
    {H₁ H₂ : AffineSubspace ℝ (E n)} (he₁ : ‖e₁‖ = 1) (hh_not : h ∉ Submodule.span ℝ {e₁})
    {rA sB : ℝ} (hA : A = O + rA • e₁) (hB : B = O + sB • e₁)
    (hH₁ : IsInteriorInSubspace C A H₁) (hH₂ : IsInteriorInSubspace C B H₂)
    (hh₁ : h ∈ H₁.direction) (hh₂ : h ∈ H₂.direction) :
    let p := PlaneIso2D.ofUnitAndVec O e₁ h he₁ hh_not
    let v := p.coord (O + h)
    let C₂ := p.toFun ⁻¹' C
    p.coord A = !₂[rA, 0] ∧ p.coord B = !₂[sB, 0] ∧ v ≠ 0 ∧ v 1 ≠ 0 ∧
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∃ t₂ : ℝ, 0 < t₂ ∧
      (∀ t ∈ Set.Icc (-t₁) t₁, !₂[rA, 0] + t • v ∈ C₂) ∧
      (∀ t ∈ Set.Icc (-t₂) t₂, !₂[sB, 0] + t • v ∈ C₂) := by
  intro p v C₂
  obtain ⟨hpA, hpB, hxA, hxB, hpv, hv_ne, hv1⟩ := planeIso_ofUnitAndVec_setup he₁ hh_not hA hB
  obtain ⟨t₁, ht₁, hseg₁⟩ := hH₁.exists_segment hh₁
  obtain ⟨t₂, ht₂, hseg₂⟩ := hH₂.exists_segment hh₂
  refine ⟨hxA, hxB, hv_ne, hv1, t₁, ht₁, t₂, ht₂, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change p.toFun (!₂[rA, 0] + t • v) ∈ C
    rw [planeIso_toFun_add_smul, hpA, hpv, add_sub_cancel_left]; exact hseg₁ t ht
  · change p.toFun (!₂[sB, 0] + t • v) ∈ C
    rw [planeIso_toFun_add_smul, hpB, hpv, add_sub_cancel_left]; exact hseg₂ t ht

/-- **Proposition 26(i)** (`\label{p5}`, `kmn.tex` lines 1031–1037):
if `C ⊂ E n` is closed and convex with nonempty interior, `O ∉ C`, and `[A*, B*]` is a local
maximizer for the exterior chord length `G([AB]) = |AB|`, then
`convexPointDim C A* + convexPointDim C B* ≤ n`. -/
theorem prop_exterior_localMax_pointDim_le {n : ℕ} {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    {O A_star B_star : E n} (hO : O ∉ C)
    (hmax : IsExteriorChordLocalMax C O A_star B_star) :
    convexPointDim C A_star + convexPointDim C B_star ≤ n := by
  have hAB : A_star ≠ B_star := exterior_localMax_ne_endpoints hC_closed hC_conv hC_int hO hmax
  obtain ⟨hchord, _, _, _, _⟩ := isExteriorChordLocalMax_iff.mp hmax
  obtain ⟨hA_fr, hB_fr, hB_seg, hseg_chord⟩ := isExteriorChord_iff.mp hchord
  obtain ⟨hAO, hBO⟩ := hchord.ne_origin hC_closed hO
  obtain ⟨H₁, hdim₁, hH₁⟩ := exists_witness_convexPointDim hC_conv (hC_closed.frontier_eq ▸ hA_fr).1
  obtain ⟨H₂, hdim₂, hH₂⟩ := exists_witness_convexPointDim hC_conv (hC_closed.frontier_eq ▸ hB_fr).1
  obtain ⟨u, hu, hBu⟩ := segment_eq_image ℝ O A_star ▸ hB_seg
  dsimp only at hBu
  have hu0 : u ≠ 0 := by rintro rfl; apply hBO; simpa using hBu.symm
  have hu1 : u ≠ 1 := by rintro rfl; apply hAB; simpa using hBu
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
  have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
  have hBA_vec : B_star - A_star = -(1 - u) • (A_star - O) := by rw [← hBu]; module
  have hB_not_H₁ : B_star ∉ H₁ := fun hBH₁ ↦ by
    have hv : B_star - A_star ∈ H₁.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hBH₁ hH₁.mem_subspace
    obtain ⟨t, ht, hseg⟩ := hH₁.exists_segment hv
    set s := min t (1 / 2)
    have hs : 0 < s := lt_min ht (by norm_num)
    have hA'_C : O + (1 + s * (1 - u)) • (A_star - O) ∈ C := by
      rw [show O + (1 + s * (1 - u)) • (A_star - O) = A_star + (-s) • (B_star - A_star) by
        rw [hBA_vec]; module]
      exact hseg (-s) ⟨by linarith [min_le_left t (1 / 2)], by linarith⟩
    have hb := (param_mem_segment_of_exteriorChord hAO hBu hseg_chord hA'_C hu_lt1.le).2
    nlinarith [sub_pos.mpr hu_lt1]
  have hA_not_H₂ : A_star ∉ H₂ := fun hAH₂ ↦ by
    have hv : A_star - B_star ∈ H₂.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hAH₂ hH₂.mem_subspace
    obtain ⟨t, ht, hseg⟩ := hH₂.exists_segment hv
    set s := min t (u / (2 * (1 - u)))
    have hs : 0 < s := lt_min ht (div_pos hu_pos (mul_pos two_pos (sub_pos.mpr hu_lt1)))
    have hB'_C : O + (u - s * (1 - u)) • (A_star - O) ∈ C := by
      rw [show O + (u - s * (1 - u)) • (A_star - O) = B_star + (-s) • (A_star - B_star) by
        rw [show A_star - B_star = (1 - u) • (A_star - O) by rw [← hBu]; module, ← hBu]; module]
      exact hseg (-s) ⟨by linarith [min_le_left t (u / (2 * (1 - u)))], by linarith⟩
    have hb := (param_mem_segment_of_exteriorChord hAO hBu hseg_chord hB'_C hu_lt1.le).1
    nlinarith [sub_pos.mpr hu_lt1]
  have hinf_bot : H₁.direction ⊓ H₂.direction = ⊥ := by
    rw [eq_bot_iff]; intro h ⟨hh₁, hh₂⟩
    by_contra hh_ne
    set e₁ : E n := ‖A_star - O‖⁻¹ • (A_star - O)
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO))]
    have hh_not := not_mem_span_dir hH₁.mem_subspace hB_not_H₁ hh_ne hBA_vec hh₁
    set rA := dist O A_star
    set rB := dist O B_star
    have hrA_norm : rA = ‖A_star - O‖ := by dsimp [rA]; rw [dist_eq_norm, norm_sub_rev]
    have hA_eq : A_star = O + rA • e₁ := by
      rw [hrA_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)),
        one_smul, add_sub_cancel]
    have hBO_vec : B_star - O = u • (A_star - O) := by rw [← hBu]; module
    have hrB_eq : rB = u * rA := by
      dsimp [rB, rA]
      rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul, Real.norm_of_nonneg hu_pos.le,
        dist_eq_norm, norm_sub_rev]
    have hrBA : rB < rA := by rw [hrB_eq]; nlinarith [dist_pos.mpr hAO.symm]
    have hB_eq : B_star = O + rB • e₁ := by
      rw [hrB_eq, mul_smul, show rA • e₁ = A_star - O by rw [hA_eq, add_sub_cancel_left],
        ← hBO_vec, add_sub_cancel]
    obtain ⟨hxA, hxB, hv_ne, hv1, t₁, ht₁, t₂, ht₂, hsegA2, hsegB2⟩ :=
      parallel_strip_setup he₁ hh_not hA_eq hB_eq hH₁ hH₂ hh₁ hh₂
    set p := PlaneIso2D.ofUnitAndVec O e₁ h he₁ hh_not
    have hM_int : !₂[(rA + rB) / 2, 0] ∈ interior (p.toFun ⁻¹' C) :=
      trapezoid_midpoint_mem_interior (p.preimage_convex hC_conv) hrBA.ne' hv1 ht₁ ht₂ hsegA2 hsegB2
    have hM_seg : !₂[(rA + rB) / 2, 0] ∈ segment ℝ (p.coord A_star) (p.coord B_star) := by
      rw [hxA, hxB]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i
      · simp; ring
      · simp
    obtain ⟨h0_not, _, h0_dom, hfar, hnear, hmax₂⟩ :=
      p.isExteriorChordLocalMax_transfer_of_plane_meet hC_closed hC_conv hO hmax hAB
        (PlaneIso2D.ofUnitAndVec_e₁ O e₁ h he₁ hh_not) ⟨_, hM_seg, hM_int⟩
    exact exterior_segments_no_localMax h0_not hrBA h0_dom (hfar.trans hxA) (hnear.trans hxB)
      ⟨_, (by rw [← hxA, ← hxB]; exact hM_seg), hM_int⟩ hv_ne ht₁ ht₂ hsegA2 hsegB2 hmax₂
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H₁.direction H₂.direction
  rw [hdim₁, hdim₂, hinf_bot, finrank_bot, add_zero] at hsum
  calc convexPointDim C A_star + convexPointDim C B_star
      = Module.finrank ℝ ↥(H₁.direction ⊔ H₂.direction) := hsum.symm
    _ ≤ Module.finrank ℝ (E n) := Submodule.finrank_le _
    _ = n := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)

/-- **Proposition 26(ii)** (`\label{p5}`, `kmn.tex` lines 1039–1044):
if `C ⊂ E n` is closed and convex, `O ∈ interior C`, and `[A*, B*]` is a local maximizer for the
interior chord length `F([AB]) = |AB|`, then `convexPointDim C A* + convexPointDim C B* ≤ n - 1`. -/
theorem prop_interior_localMax_pointDim_le {n : ℕ} {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {O A_star B_star : E n}
    (hO : O ∈ interior C) (hmax : IsInteriorChordLocalMax C O A_star B_star) :
    convexPointDim C A_star + convexPointDim C B_star ≤ n - 1 := by
  obtain ⟨hchord, _, _, _, _⟩ := isInteriorChordLocalMax_iff.mp hmax
  obtain ⟨hAB, hAO, hBO⟩ := hchord.ne_endpoints hO
  obtain ⟨hA_fr, hB_fr, hO_seg⟩ := isInteriorChord_iff.mp hchord
  obtain ⟨H₁, hdim₁, hH₁⟩ := exists_witness_convexPointDim hC_conv (hC_closed.frontier_eq ▸ hA_fr).1
  obtain ⟨H₂, hdim₂, hH₂⟩ := exists_witness_convexPointDim hC_conv (hC_closed.frontier_eq ▸ hB_fr).1
  have hB_not_H₁ : B_star ∉ H₁ := fun hBH₁ ↦
    Set.disjoint_left.mp (hH₁.disjoint_interior_of_not_mem_interior hC_conv hA_fr.2)
      (H₁.convex.segment_subset hH₁.mem_subspace hBH₁ hO_seg) hO
  have hA_not_H₂ : A_star ∉ H₂ := fun hAH₂ ↦
    Set.disjoint_left.mp (hH₂.disjoint_interior_of_not_mem_interior hC_conv hB_fr.2)
      (H₂.convex.segment_subset hAH₂ hH₂.mem_subspace hO_seg) hO
  obtain ⟨a, b, ha, hb, hab, hO_comb⟩ := hO_seg
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun h ↦ by
    have hb1 : b = 1 := by linarith
    rw [← h, zero_smul, zero_add, hb1, one_smul] at hO_comb; exact hBO hO_comb
  have hb_pos : 0 < b := lt_of_le_of_ne hb fun h ↦ by
    have ha1 : a = 1 := by linarith
    rw [← h, zero_smul, add_zero, ha1, one_smul] at hO_comb; exact hAO hO_comb
  have hBO_vec : B_star - O = (-(a / b)) • (A_star - O) := by
    have h1 : b • (B_star - O) = -(a • (A_star - O)) := by
      calc b • (B_star - O) = (a • A_star + b • B_star) - a • A_star - b • O := by module
        _ = (a + b) • O - a • A_star - b • O := by rw [hO_comb, hab, one_smul]
        _ = -(a • (A_star - O)) := by module
    have h3 := congr_arg (b⁻¹ • ·) h1
    rw [inv_smul_smul₀ hb_pos.ne', smul_neg, smul_smul] at h3
    rw [h3]; module
  have hBA_vec : B_star - A_star = (-(1 / b)) • (A_star - O) := by
    rw [show B_star - A_star = (B_star - O) - (A_star - O) by abel, hBO_vec,
      show (-(a / b)) • (A_star - O) - (A_star - O) = (-(a / b) - 1) • (A_star - O) by module]
    congr 1; field_simp [hb_pos.ne']; linarith
  set e₁ : E n := ‖A_star - O‖⁻¹ • (A_star - O)
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO))]
  set rA := dist O A_star
  set rB := dist O B_star
  have hrA_pos : 0 < rA := dist_pos.mpr hAO.symm
  have hrB_pos : 0 < rB := dist_pos.mpr hBO.symm
  have hrA_norm : rA = ‖A_star - O‖ := by dsimp [rA]; rw [dist_eq_norm, norm_sub_rev]
  have hA_eq : A_star = O + rA • e₁ := by
    rw [hrA_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAO)),
      one_smul, add_sub_cancel]
  have hrB_eq : rB = (a / b) * rA := by
    dsimp [rB, rA]
    rw [dist_eq_norm, norm_sub_rev, hBO_vec, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos ha_pos hb_pos), dist_eq_norm, norm_sub_rev]
  have hB_eq : B_star = O + (-rB) • e₁ := by
    rw [hrB_eq, show (-(a / b * rA)) • e₁ = (-(a / b)) • (rA • e₁) by module,
      show rA • e₁ = A_star - O by rw [hA_eq, add_sub_cancel_left], ← hBO_vec, add_sub_cancel]
  have hinf_bot : H₁.direction ⊓ H₂.direction = ⊥ := by
    rw [eq_bot_iff]; intro h ⟨hh₁, hh₂⟩
    by_contra hh_ne
    have hh_not := not_mem_span_dir hH₁.mem_subspace hB_not_H₁ hh_ne hBA_vec hh₁
    obtain ⟨hxA, hxB, hv_ne, _, t₁, ht₁, t₂, ht₂, hsegA2, hsegB2⟩ :=
      parallel_strip_setup he₁ hh_not hA_eq hB_eq hH₁ hH₂ hh₁ hh₂
    set p := PlaneIso2D.ofUnitAndVec O e₁ h he₁ hh_not
    obtain ⟨h0_int, hfin, hfwd, hbwd, hmax₂⟩ :=
      p.isInteriorChordLocalMax_transfer hC_closed hC_conv hO hmax
        (PlaneIso2D.ofUnitAndVec_e₁ O e₁ h he₁ hh_not)
    exact interior_segments_no_localMax (p.preimage_isClosed hC_closed) (p.preimage_convex hC_conv)
      h0_int hrA_pos (neg_lt_zero.mpr hrB_pos) hfin (hfwd.trans hxA) (hbwd.trans hxB)
      hv_ne ht₁ ht₂ hsegA2 hsegB2 hmax₂
  have hdisj_H : Disjoint (H₁ : Set (E n)) (H₂ : Set (E n)) := by
    rw [Set.disjoint_iff]
    rintro Ept ⟨hEH₁, hEH₂⟩
    have hE_not : Ept - O ∉ Submodule.span ℝ {e₁} := fun hmem ↦ by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      have hAO_eq : A_star - O = rA • e₁ := by rw [hA_eq, add_sub_cancel_left]
      have hEA : Ept - A_star = (t - rA) • e₁ := by
        rw [show Ept - A_star = (Ept - O) - (A_star - O) by abel, ← ht, hAO_eq, sub_smul]
      have htrA : t - rA ≠ 0 := fun h0 ↦ hA_not_H₂ (by
        have hEA0 : Ept = A_star := sub_eq_zero.mp (by rw [hEA, h0, zero_smul])
        exact hEA0 ▸ hEH₂)
      have hBA_e1 : B_star - A_star = (-(rA + rB)) • e₁ := by
        rw [show B_star - A_star = (B_star - O) - (A_star - O) by abel,
          show B_star - O = (-rB) • e₁ by rw [hB_eq, add_sub_cancel_left], hAO_eq]
        module
      have hBA_dir : B_star - A_star ∈ H₁.direction := by
        have hEA_dir : Ept - A_star ∈ H₁.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hEH₁ hH₁.mem_subspace
        have h1 : (-(rA + rB)) • e₁ = (-(rA + rB) / (t - rA)) • ((t - rA) • e₁) := by
          conv_rhs => rw [smul_smul, div_mul_cancel₀ _ htrA]
        rw [show B_star - A_star = (-(rA + rB) / (t - rA)) • (Ept - A_star) by
          rw [hBA_e1, hEA, h1]]
        exact H₁.direction.smul_mem _ hEA_dir
      exact hB_not_H₁ (by
        rw [← add_sub_cancel A_star B_star, add_comm]
        exact AffineSubspace.vadd_mem_of_mem_direction hBA_dir hH₁.mem_subspace)
    set p := PlaneIso2D.ofUnitAndVec O e₁ (Ept - O) he₁ hE_not
    set E₂ := p.coord Ept
    obtain ⟨hpA, hpB, hxA, hxB, hpE, _, hE₂1⟩ :=
      planeIso_ofUnitAndVec_setup he₁ hE_not hA_eq hB_eq
    have hpE' : p.toFun E₂ = Ept := by simpa [E₂, add_sub_cancel] using hpE
    have hE₂1' : E₂ 1 ≠ 0 := by simpa [E₂, add_sub_cancel] using hE₂1
    have hv₁_dir : Ept - A_star ∈ H₁.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hEH₁ hH₁.mem_subspace
    have hv₂_dir : Ept - B_star ∈ H₂.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hEH₂ hH₂.mem_subspace
    obtain ⟨t₁, ht₁, hseg₁⟩ := hH₁.exists_segment hv₁_dir
    obtain ⟨t₂, ht₂, hseg₂⟩ := hH₂.exists_segment hv₂_dir
    set C₂ := p.toFun ⁻¹' C
    have hsegA2 : ∀ t ∈ Set.Icc (-t₁) t₁, !₂[rA, 0] + t • (E₂ - !₂[rA, 0]) ∈ C₂ := fun t ht ↦ by
      change p.toFun (!₂[rA, 0] + t • (E₂ - !₂[rA, 0])) ∈ C
      rw [planeIso_toFun_add_smul_sub, hpA, hpE']; exact hseg₁ t ht
    have hsegB2 : ∀ t ∈ Set.Icc (-t₂) t₂, !₂[-rB, 0] + t • (E₂ - !₂[-rB, 0]) ∈ C₂ := fun t ht ↦ by
      change p.toFun (!₂[-rB, 0] + t • (E₂ - !₂[-rB, 0])) ∈ C
      rw [planeIso_toFun_add_smul_sub, hpB, hpE']; exact hseg₂ t ht
    obtain ⟨h0_int, hfin, hfwd, hbwd, hmax₂⟩ :=
      p.isInteriorChordLocalMax_transfer hC_closed hC_conv hO hmax
        (PlaneIso2D.ofUnitAndVec_e₁ O e₁ (Ept - O) he₁ hE_not)
    exact interior_angle_no_localMax (p.preimage_isClosed hC_closed) (p.preimage_convex hC_conv)
      h0_int hrA_pos (neg_lt_zero.mpr hrB_pos) hfin (hfwd.trans hxA) (hbwd.trans hxB)
      hE₂1' ht₁ ht₂ hsegA2 hsegB2 hmax₂
  have hnot_mem : B_star - A_star ∉ H₁.direction ⊔ H₂.direction := fun hmem ↦ by
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hmem
    have hE₁ : A_star + v₁ ∈ H₁ := by
      rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction hv₁ hH₁.mem_subspace
    have hE₂ : B_star - v₂ ∈ H₂ := by
      rw [sub_eq_add_neg, add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (H₂.direction.neg_mem hv₂) hH₂.mem_subspace
    have heq : A_star + v₁ = B_star - v₂ := by
      rw [show B_star - v₂ = B_star - A_star + A_star - v₂ by abel, ← hsum]; abel
    exact Set.disjoint_left.mp hdisj_H hE₁ (heq ▸ hE₂)
  have hne_top : H₁.direction ⊔ H₂.direction ≠ ⊤ := fun htop ↦
    hnot_mem (htop ▸ Submodule.mem_top)
  have hlt_n : Module.finrank ℝ ↥(H₁.direction ⊔ H₂.direction) < n :=
    lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top))
      (by rw [finrank_top, finrank_euclideanSpace_fin])
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H₁.direction H₂.direction
  rw [hdim₁, hdim₂, hinf_bot, finrank_bot, add_zero] at hsum
  omega

/-- **Corollary 27** (`kmn.tex`, lines 1089–1101):
if `C ⊂ E n` is closed and convex, `O ∈ interior C`, `[A*, B*]` is a local maximizer for the
interior chord length `F([AB]) = |AB|`, and `A*` belongs to the relative interior of `C ∩ H_A` for a
supporting hyperplane `H_A`, then `B*` is an extreme point of `C`. -/
theorem cor_interior_localMax_facet_extremePoint {n : ℕ} {C : Set (E n)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {O A_star B_star : E n}
    (hO : O ∈ interior C) (hmax : IsInteriorChordLocalMax C O A_star B_star)
    {H_A : AffineSubspace ℝ (E n)} (hH_sup : IsSupportingHyperplane C A_star H_A)
    (hH_int : IsInteriorInSubspace C A_star H_A) :
    B_star ∈ C.extremePoints ℝ := by
  have hdim_sub : Module.finrank ℝ H_A.direction = n - 1 := by
    have h := hH_sup.finrank_direction; omega
  have hle_A : n - 1 ≤ convexPointDim C A_star :=
    hdim_sub ▸ le_convexPointDim_of_isInteriorInSubspace hH_int
  have hle_sum := prop_interior_localMax_pointDim_le hC_closed hC_conv hO hmax
  have hdim_B : convexPointDim C B_star = 0 := by omega
  have hB_C : B_star ∈ C :=
    (hC_closed.frontier_eq ▸ (isInteriorChord_iff.mp (isInteriorChordLocalMax_iff.mp hmax).1).2.1).1
  exact (convexPointDim_eq_zero_iff_mem_extremePoints hC_conv hB_C).mp hdim_B

/-- **Remark after Corollary 27** (`kmn.tex`, lines 1103–1104):
if `C ⊂ E n` (`n ≥ 2`) is closed and convex, `O ∈ interior C`, `[A*, B*]` is a local maximizer for
`F([AB]) = |AB|`, and `d_C(A*) = n - 2`, then either `B*` is an extreme point of `C` or `B*` lies on
a non-degenerate segment contained in `frontier C`. -/
theorem cor_interior_localMax_codimTwo_boundary_segment {n : ℕ} (hn : 2 ≤ n)
    {C : Set (E n)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {O A_star B_star : E n} (hO : O ∈ interior C)
    (hmax : IsInteriorChordLocalMax C O A_star B_star)
    (hdim : convexPointDim C A_star = n - 2) :
    B_star ∈ C.extremePoints ℝ ∨
      ∃ v : E n, v ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Set.Icc (-t) t, B_star + s • v ∈ frontier C := by
  have hle_sum := prop_interior_localMax_pointDim_le hC_closed hC_conv hO hmax
  have hn_sub : (n - 2) + 1 = n - 1 := by omega
  have hB_le : convexPointDim C B_star ≤ 1 := by omega
  have hB_fr : B_star ∈ frontier C :=
    (isInteriorChord_iff.mp (isInteriorChordLocalMax_iff.mp hmax).1).2.1
  have hB_C : B_star ∈ C := (hC_closed.frontier_eq ▸ hB_fr).1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB_le with h0 | h1
  · exact Or.inl ((convexPointDim_eq_zero_iff_mem_extremePoints hC_conv hB_C).mp h0)
  · right
    obtain ⟨H, hH_dim, hH_int⟩ := exists_witness_convexPointDim hC_conv hB_C
    have hdir_ne : H.direction ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hH_dim; omega
    obtain ⟨v, hv_dir, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
    obtain ⟨t, ht, hseg⟩ := hH_int.exists_segment hv_dir
    have hdisj := hH_int.disjoint_interior_of_not_mem_interior hC_conv hB_fr.2
    refine ⟨v, hv_ne, t, ht, fun s hs ↦ ?_⟩
    have hmemC : B_star + s • v ∈ C := hseg s hs
    have hmemH : B_star + s • v ∈ (H : Set (E n)) := by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (H.direction.smul_mem s hv_dir)
        hH_int.mem_subspace
    exact hC_closed.frontier_eq ▸ ⟨hmemC, Set.disjoint_left.mp hdisj hmemH⟩

end Prop26AndCor27

end Papers.arxiv_2506_07252
