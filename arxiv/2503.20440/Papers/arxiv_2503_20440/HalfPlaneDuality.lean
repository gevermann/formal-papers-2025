module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phapaengmuang Sukkasem, Supanut Chaidee,
   Watit Khokthong, "An Algorithm for Illuminating $n$ Nonoverlapping Circular Discs' Boundaries
   on the Plane with Application to Tree Stem Illumination Problem", arXiv:2503.20440,
   https://arxiv.org/abs/2503.20440, DOI:
   https://doi.org/10.2306/scienceasia1513-1874.2025.s018. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Papers.arxiv_2503_20440.SlabIllumination

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Half-Plane Facet–Vertex Duality (`arXiv:2503.20440`)

This module develops elementary two-dimensional facet–vertex duality for bounded intersections of
six closed half-planes in `Plane` admitting an interior point, used to prove Lemma 3 and the
4-gon to 6-gon classification of Theorem 2 in `FeasiblePolygon.lean`.

## Main definitions

* `halfPlaneAffine`: the affine functional `x ↦ ⟪x, n⟫ - c` on `Plane`.
* `activeFacetIndices`: the set of indices `i : Fin 6` whose face `{x ∈ F | ⟪x, n i⟫ = c i}` is
  nontrivial (a 1-dimensional edge of `F`).

## Main results

* `inter_activeFacetIndices_eq`: removing inactive half-planes leaves `F` unchanged.
* `ncard_extremePoints_eq_ncard_activeFacets`: the number of extreme points of `F` equals the
  number of active facets.
* `no_recession_ray` and `three_le_ncard_activeFacets`: boundedness excludes recession rays and
  forces at least 3 active facets.
* `affineIndependent_of_three_extremePoints`: any three distinct extreme points of a set in `Plane`
  are affinely independent.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_20440

noncomputable section

/-- The affine functional `x ↦ ⟪x, n⟫ - c` on `Plane`. -/
def halfPlaneAffine (n : Plane) (c : ℝ) : Plane →ᵃ[ℝ] ℝ where
  toFun x := ⟪x, n⟫ - c
  linear := (innerSL ℝ n).toLinearMap
  map_vadd' p v := by
    simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_add_left,
      real_inner_comm n v]
    ring

@[simp]
theorem halfPlaneAffine_apply (n : Plane) (c : ℝ) (x : Plane) :
    halfPlaneAffine n c x = ⟪x, n⟫ - c := by rfl

/-- The set of active (1-dimensional facet-defining) half-plane indices among `Fin 6` for a
system `(n, c)` cutting out `F = {x | ∀ i, ⟪x, n i⟫ ≤ c i}`. -/
def activeFacetIndices (n : Fin 6 → Plane) (c : Fin 6 → ℝ) : Set (Fin 6) :=
  {i : Fin 6 | ({x : Plane | (∀ j : Fin 6, ⟪x, n j⟫ ≤ c j) ∧ ⟪x, n i⟫ = c i}).Nontrivial}

theorem mem_activeFacetIndices_iff {n : Fin 6 → Plane} {c : Fin 6 → ℝ} {i : Fin 6} :
    i ∈ activeFacetIndices n c ↔
      ({x : Plane | (∀ j : Fin 6, ⟪x, n j⟫ ≤ c j) ∧ ⟪x, n i⟫ = c i}).Nontrivial := by rfl

/-- Removing any non-active half-plane from a subsystem `S` cutting out `F` preserves `F`. -/
private theorem erase_inactive_preserves_inter {n : Fin 6 → Plane} {c : Fin 6 → ℝ} {o : Plane}
    (ho : ∀ i, ⟪o, n i⟫ < c i) (hnorm : ∀ i, ‖n i‖ = 1)
    {S : Finset (Fin 6)}
    (hS : {x : Plane | ∀ i ∈ S, ⟪x, n i⟫ ≤ c i} = {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i})
    {j : Fin 6} (hj_inact : j ∉ activeFacetIndices n c) :
    {x : Plane | ∀ i ∈ S.erase j, ⟪x, n i⟫ ≤ c i} = {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := by
  apply Set.Subset.antisymm
  · rw [← hS]
    intro z hz
    rw [Set.mem_ofPred_eq] at hz ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hkS, hkz⟩ := hnot
    have hkj : k = j := by
      by_contra hne
      exact not_lt.mpr (hz k (Finset.mem_erase.mpr ⟨hne, hkS⟩)) hkz
    rw [hkj] at hkz
    have hden : 0 < ⟪z, n j⟫ - ⟪o, n j⟫ := by linarith [ho j]
    set t := (c j - ⟪o, n j⟫) / (⟪z, n j⟫ - ⟪o, n j⟫)
    have ht0 : 0 < t := div_pos (by linarith [ho j]) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    set m : Plane := (1 - t) • o + t • z
    have hmj : ⟪m, n j⟫ = c j := by
      simp only [m, inner_add_left, real_inner_smul_left]
      have hmul : t * (⟪z, n j⟫ - ⟪o, n j⟫) = c j - ⟪o, n j⟫ := div_mul_cancel₀ _ hden.ne'
      linarith
    have hmi_lt : ∀ i ∈ S.erase j, ⟪m, n i⟫ < c i := by
      intro i hi
      simp only [m, inner_add_left, real_inner_smul_left]
      have hzi : ⟪z, n i⟫ ≤ c i := hz i hi
      have hoi : ⟪o, n i⟫ < c i := ho i
      nlinarith
    have hmF : ∀ i : Fin 6, ⟪m, n i⟫ ≤ c i := by
      have hmS : m ∈ {x : Plane | ∀ i ∈ S, ⟪x, n i⟫ ≤ c i} := by
        intro i hi
        by_cases hij : i = j
        · rw [hij, hmj]
        · exact (hmi_lt i (Finset.mem_erase.mpr ⟨hij, hi⟩)).le
      have hmF' : m ∈ {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := hS ▸ hmS
      exact hmF'
    set w := rot90 (n j)
    have hw_ne : w ≠ 0 := rot90_ne_zero (by
      intro h0
      have := hnorm j
      rw [h0, norm_zero] at this
      norm_num at this)
    have hw_orth : ⟪w, n j⟫ = 0 := inner_rot90_left (n j)
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S.erase j, ⟪m + ε • w, n i⟫ ≤ c i := by
      by_cases hemp : (S.erase j).Nonempty
      · set M : ℝ := (S.erase j).inf' hemp (fun i ↦ (c i - ⟪m, n i⟫) / (|⟪w, n i⟫| + 1))
        have hM_pos : 0 < M := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          exact div_pos (sub_pos.mpr (hmi_lt i hi)) (by linarith [abs_nonneg ⟪w, n i⟫])
        refine ⟨M, hM_pos, fun i hi ↦ ?_⟩
        rw [inner_add_left, real_inner_smul_left]
        have hM_le : M ≤ (c i - ⟪m, n i⟫) / (|⟪w, n i⟫| + 1) := Finset.inf'_le _ hi
        have hden_pos : 0 < |⟪w, n i⟫| + 1 := by linarith [abs_nonneg ⟪w, n i⟫]
        have hmul : M * (|⟪w, n i⟫| + 1) ≤ c i - ⟪m, n i⟫ := (le_div_iff₀ hden_pos).mp hM_le
        have hle_abs : M * ⟪w, n i⟫ ≤ M * |⟪w, n i⟫| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hM_pos.le
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ⟨1, zero_lt_one, by simp [hemp]⟩
    obtain ⟨ε, hε_pos, hε⟩ := hex_eps
    have hm2F : ∀ i : Fin 6, ⟪m + ε • w, n i⟫ ≤ c i := by
      have hm2S : m + ε • w ∈ {x : Plane | ∀ i ∈ S, ⟪x, n i⟫ ≤ c i} := by
        intro i hi
        by_cases hij : i = j
        · rw [hij, inner_add_left, real_inner_smul_left, hmj, hw_orth, mul_zero, add_zero]
        · exact hε i (Finset.mem_erase.mpr ⟨hij, hi⟩)
      have hm2F' : m + ε • w ∈ {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := hS ▸ hm2S
      exact hm2F'
    have hm2j : ⟪m + ε • w, n j⟫ = c j := by
      rw [inner_add_left, real_inner_smul_left, hmj, hw_orth, mul_zero, add_zero]
    have hne_pts : m ≠ m + ε • w := by
      intro heq
      have h0 : ε • w = 0 := by
        have := congrArg (· - m) heq
        simpa using this.symm
      exact hw_ne ((smul_eq_zero.mp h0).resolve_left hε_pos.ne')
    exact hj_inact ⟨m, ⟨hmF, hmj⟩, m + ε • w, ⟨hm2F, hm2j⟩, hne_pts⟩
  · rw [← hS]
    intro x hx i hi
    exact hx i (Finset.mem_of_mem_erase hi)

/-- A 6-half-plane intersection with an interior point `o` equals the intersection over its active
(facet-defining) indices alone. -/
theorem inter_activeFacetIndices_eq {n : Fin 6 → Plane} {c : Fin 6 → ℝ} {o : Plane}
    (ho : ∀ i, ⟪o, n i⟫ < c i) (hnorm : ∀ i, ‖n i‖ = 1) :
    {x : Plane | ∀ i ∈ activeFacetIndices n c, ⟪x, n i⟫ ≤ c i} =
      {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := by
  classical
  set A : Finset (Fin 6) := Finset.univ.filter (· ∈ activeFacetIndices n c)
  have hmemA : ∀ i, i ∈ A ↔ i ∈ activeFacetIndices n c := fun i ↦ by simp [A]
  suffices h : ∀ k : ℕ, ∀ S : Finset (Fin 6), (S \ A).card = k →
      {x : Plane | ∀ i ∈ S, ⟪x, n i⟫ ≤ c i} = {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} →
      {x : Plane | ∀ i ∈ A, ⟪x, n i⟫ ≤ c i} = {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} by
    have hfin := h (Finset.univ \ A).card Finset.univ rfl (by ext x; simp)
    convert hfin using 1
    ext x
    simp [hmemA]
  intro k
  induction k with
  | zero =>
    intro S hcard hS
    have hsub : S ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    apply Set.Subset.antisymm
    · rw [← hS]
      intro x hx i hi
      exact hx i (hsub hi)
    · intro x hx i _
      exact hx i
  | succ k ih =>
    intro S hcard hS
    have hne : (S \ A).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hjS, hjA⟩ := Finset.mem_sdiff.mp hj
    have hj_inact : j ∉ activeFacetIndices n c := fun h ↦ hjA ((hmemA j).mpr h)
    have hS' := erase_inactive_preserves_inter ho hnorm hS hj_inact
    have hcard' : (S.erase j \ A).card = k := by
      have heq : S.erase j \ A = (S \ A).erase j := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hjS, hjA⟩)]
      omega
    exact ih (S.erase j) hcard' hS'

/-- The extreme points of a nondegenerate closed real interval `Set.Icc a b` (`a < b`) are `{a, b}`.
-/
private theorem extremePoints_Icc_real {a b : ℝ} (hab : a < b) :
    (Set.Icc a b).extremePoints ℝ = {a, b} := by
  ext x
  simp only [mem_extremePoints, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hax, hxb⟩, hext⟩
    by_contra hne
    push Not at hne
    have hlt1 : a < x := lt_of_le_of_ne hax (Ne.symm hne.1)
    have hlt2 : x < b := lt_of_le_of_ne hxb hne.2
    have hopen : x ∈ openSegment ℝ a b := by
      refine ⟨(b - x) / (b - a), (x - a) / (b - a),
        div_pos (sub_pos.mpr hlt2) (sub_pos.mpr hab),
        div_pos (sub_pos.mpr hlt1) (sub_pos.mpr hab), ?_, ?_⟩
      · field_simp [(sub_pos.mpr hab).ne']; ring
      · simp only [smul_eq_mul]; field_simp [(sub_pos.mpr hab).ne']; ring
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
    exact hne.1 (hext a ha_mem b hb_mem hopen).1.symm
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, hab.le⟩, fun y hy z hz hopen ↦ ?_⟩
      rcases hopen with ⟨t₁, t₂, ht₁, ht₂, hsum, heq⟩
      simp only [smul_eq_mul] at heq
      have hzero : t₁ * (y - x) + t₂ * (z - x) = 0 := by linear_combination heq - x * hsum
      constructor
      · by_contra hne
        have hlt : x < y := lt_of_le_of_ne hy.1 (Ne.symm hne)
        linarith [mul_pos ht₁ (sub_pos.mpr hlt), mul_nonneg ht₂.le (sub_nonneg.mpr hz.1)]
      · by_contra hne
        have hlt : x < z := lt_of_le_of_ne hz.1 (Ne.symm hne)
        linarith [mul_nonneg ht₁.le (sub_nonneg.mpr hy.1), mul_pos ht₂ (sub_pos.mpr hlt)]
    · refine ⟨⟨hab.le, le_rfl⟩, fun y hy z hz hopen ↦ ?_⟩
      rcases hopen with ⟨t₁, t₂, ht₁, ht₂, hsum, heq⟩
      simp only [smul_eq_mul] at heq
      have hzero : t₁ * (x - y) + t₂ * (x - z) = 0 := by linear_combination x * hsum - heq
      constructor
      · by_contra hne
        have hlt : y < x := lt_of_le_of_ne hy.2 hne
        linarith [mul_pos ht₁ (sub_pos.mpr hlt), mul_nonneg ht₂.le (sub_nonneg.mpr hz.2)]
      · by_contra hne
        have hlt : z < x := lt_of_le_of_ne hz.2 hne
        linarith [mul_nonneg ht₁.le (sub_nonneg.mpr hy.2), mul_pos ht₂ (sub_pos.mpr hlt)]

/-- Every active facet `E i = {x ∈ F | ⟪x, n i⟫ = c i}` contains exactly 2 extreme points of `F`.
-/
private theorem card_extremePoints_on_activeFacet {n : Fin 6 → Plane} {c : Fin 6 → ℝ}
    (hnorm : ∀ i, ‖n i‖ = 1)
    (hP : Cslib.Polyhedra.IsPolytope {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i})
    {i : Fin 6} (hi : i ∈ activeFacetIndices n c) :
    (hP.finite_extremePoints.toFinset.filter fun v ↦ ⟪v, n i⟫ = c i).card = 2 := by
  classical
  set F : Set Plane := {x : Plane | ∀ j : Fin 6, ⟪x, n j⟫ ≤ c j}
  set E : Set Plane := {x ∈ F | ⟪x, n i⟫ = c i}
  have hF_eq : F = {x : Plane | ∀ ℓ ∈ Set.range (fun j : Fin 6 ↦ halfPlaneAffine (n j) (c j)),
      ℓ x ≤ 0} := by
    ext x
    simp [F]
  have hface : Cslib.Polyhedra.IsPolytopeFace F E := by
    have hE_eq : E = {x ∈ F | ∀ ℓ ∈ ({halfPlaneAffine (n i) (c i)} : Set (Plane →ᵃ[ℝ] ℝ)),
        ℓ x = 0} := by
      ext x
      simp [E, sub_eq_zero]
    rw [hE_eq]
    exact Cslib.Polyhedra.isPolytopeFace_of_eq_zero (Set.finite_range _) hF_eq hP.convex
      (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
  have hE_poly : Cslib.Polyhedra.IsPolytope E := hface.isPolytope hP
  have hE_ext : E.extremePoints ℝ = F.extremePoints ℝ ∩ E := hface.extremePoints_eq
  obtain ⟨p₀, hp₀_raw, p₁, hp₁_raw, hpne⟩ := hi
  have hp₀ : p₀ ∈ E := hp₀_raw
  have hp₁ : p₁ ∈ E := hp₁_raw
  set w : Plane := rot90 (n i)
  have hw_norm : ‖w‖ = 1 := by rw [norm_rot90, hnorm i]
  have hw_orth : ⟪w, n i⟫ = 0 := inner_rot90_left (n i)
  let φ : ℝ →ᵃ[ℝ] Plane :=
    { toFun := fun t ↦ p₀ + t • w
      linear := LinearMap.smulRight LinearMap.id w
      map_vadd' := fun a b ↦ by
        simp only [vadd_eq_add, LinearMap.smulRight_apply, LinearMap.id_apply]
        module }
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    have hsub : (t₁ - t₂) • w = 0 := by
      have : p₀ + t₁ • w - (p₀ + t₂ • w) = 0 := sub_eq_zero.mpr h
      simpa [sub_smul] using this
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (by
      intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm))
  have hφ_surj : ∀ x ∈ E, ∃ t : ℝ, φ t = x := by
    intro x hx
    refine ⟨⟪x - p₀, w⟫, ?_⟩
    have horth : ⟪x - p₀, n i⟫ = 0 := by rw [inner_sub_left, hx.2, hp₀.2, sub_self]
    have hdet : det2 (n i) w ≠ 0 := by
      rw [det2_eq_inner_rot90, real_inner_self_eq_norm_sq, hw_norm, one_pow]
      norm_num
    have hsub : x - p₀ = ⟪x - p₀, w⟫ • w := by
      apply eq_of_inner_eq_of_det2_ne_zero hdet
      · rw [horth, real_inner_smul_left, hw_orth, mul_zero]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
    change p₀ + ⟪x - p₀, w⟫ • w = x
    rw [← hsub]
    abel
  set I : Set ℝ := φ ⁻¹' E
  have hI_img : φ '' I = E := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hx; obtain ⟨t, rfl⟩ := hφ_surj x hx; exact ⟨t, hx, rfl⟩
  have hI_conv : Convex ℝ I := hE_poly.convex.affine_preimage φ
  have hI_closed : IsClosed I := hE_poly.isClosed.preimage (by
    change Continuous fun t : ℝ ↦ p₀ + t • w
    exact continuous_const.add (continuous_id.smul continuous_const))
  have hI_bdd : Bornology.IsBounded I := by
    obtain ⟨R, hR⟩ := hE_poly.isBounded.subset_closedBall p₀
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun t ht ↦ ?_⟩
    have hdist := hR ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hdist ⊢
    have hnorm_t : ‖φ t - p₀‖ = ‖t‖ := by
      change ‖p₀ + t • w - p₀‖ = ‖t‖
      rw [add_sub_cancel_left, norm_smul, hw_norm, mul_one]
    simpa [hnorm_t] using hdist
  have h0_mem : (0 : ℝ) ∈ I := by
    change φ 0 ∈ E
    simpa [φ] using hp₀
  have hI_ne : I.Nonempty := ⟨0, h0_mem⟩
  obtain ⟨t₁, ht₁⟩ := hφ_surj p₁ hp₁
  have ht₁_mem : t₁ ∈ I := by
    change φ t₁ ∈ E
    rw [ht₁]
    exact hp₁
  have ht₁_ne : t₁ ≠ 0 := by
    intro h0
    apply hpne
    rw [← ht₁, h0]
    simp [φ]
  set a := sInf I
  set b := sSup I
  have hbdd_below : BddBelow I := hI_bdd.bddBelow
  have hbdd_above : BddAbove I := hI_bdd.bddAbove
  have ha_mem : a ∈ I := hI_closed.csInf_mem hI_ne hbdd_below
  have hb_mem : b ∈ I := hI_closed.csSup_mem hI_ne hbdd_above
  have hI_eq_Icc : I = Set.Icc a b := by
    apply Set.Subset.antisymm
    · intro t ht
      exact ⟨csInf_le hbdd_below ht, le_csSup hbdd_above ht⟩
    · exact hI_conv.ordConnected.out ha_mem hb_mem
  have hab : a < b := by
    have h0_le : a ≤ 0 := csInf_le hbdd_below h0_mem
    have h0_ge : 0 ≤ b := le_csSup hbdd_above h0_mem
    have h1_le : a ≤ t₁ := csInf_le hbdd_below ht₁_mem
    have h1_ge : t₁ ≤ b := le_csSup hbdd_above ht₁_mem
    rcases lt_or_gt_of_ne ht₁_ne with hlt | hgt <;> linarith
  have hE_ext_eq : E.extremePoints ℝ = {φ a, φ b} := by
    have hpre : φ '' (I.extremePoints ℝ) = (φ '' I).extremePoints ℝ := by
      ext y
      constructor
      · rintro ⟨t, ⟨htI, htext⟩, rfl⟩
        refine ⟨⟨t, htI, rfl⟩, fun y₁ hy₁ y₂ hy₂ hopen ↦ ?_⟩
        rcases hy₁ with ⟨t₁', ht₁', rfl⟩
        rcases hy₂ with ⟨t₂', ht₂', rfl⟩
        rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hcsum, hceq⟩
        have hopen_t : t ∈ openSegment ℝ t₁' t₂' := by
          refine ⟨c₁, c₂, hc₁, hc₂, hcsum, hφ_inj ?_⟩
          have haff_comb : φ (c₁ • t₁' + c₂ • t₂') = c₁ • φ t₁' + c₂ • φ t₂' := by
            change p₀ + (c₁ * t₁' + c₂ * t₂') • w = c₁ • (p₀ + t₁' • w) + c₂ • (p₀ + t₂' • w)
            calc p₀ + (c₁ * t₁' + c₂ * t₂') • w
                = (c₁ + c₂) • p₀ + (c₁ * t₁' + c₂ * t₂') • w := by rw [hcsum, one_smul]
              _ = c₁ • (p₀ + t₁' • w) + c₂ • (p₀ + t₂' • w) := by module
          rw [haff_comb, hceq]
        exact congrArg φ (htext ht₁' ht₂' hopen_t)
      · rintro ⟨⟨t, htI, rfl⟩, hyext⟩
        refine ⟨t, ⟨htI, fun t₁' ht₁' t₂' ht₂' hopen ↦ ?_⟩, rfl⟩
        rcases hopen with ⟨c₁, c₂, hc₁, hc₂, hcsum, hceq⟩
        have hopen_y : φ t ∈ openSegment ℝ (φ t₁') (φ t₂') := by
          refine ⟨c₁, c₂, hc₁, hc₂, hcsum, ?_⟩
          rw [← hceq]
          change c₁ • (p₀ + t₁' • w) + c₂ • (p₀ + t₂' • w) = p₀ + (c₁ * t₁' + c₂ * t₂') • w
          calc c₁ • (p₀ + t₁' • w) + c₂ • (p₀ + t₂' • w)
              = (c₁ + c₂) • p₀ + (c₁ * t₁' + c₂ * t₂') • w := by module
            _ = p₀ + (c₁ * t₁' + c₂ * t₂') • w := by rw [hcsum, one_smul]
        exact hφ_inj (hyext ⟨t₁', ht₁', rfl⟩ ⟨t₂', ht₂', rfl⟩ hopen_y)
    rw [← hI_img, ← hpre, hI_eq_Icc, extremePoints_Icc_real hab, Set.image_pair]
  have hfilt_eq : (hP.finite_extremePoints.toFinset.filter fun v ↦ ⟪v, n i⟫ = c i) =
      ({φ a, φ b} : Finset Plane) := by
    ext v
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    have hiff : v ∈ F.extremePoints ℝ ∧ ⟪v, n i⟫ = c i ↔ v ∈ F.extremePoints ℝ ∩ E := by
      constructor
      · rintro ⟨hv, hveq⟩
        exact ⟨hv, hv.1, hveq⟩
      · rintro ⟨hv, _, hveq⟩
        exact ⟨hv, hveq⟩
    rw [hiff, ← hE_ext, hE_ext_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hfilt_eq, Finset.card_pair (hφ_inj.ne hab.ne)]

/-- Every extreme point `v` of `F` lies on at least 2 active facets. -/
private theorem two_le_ncard_activeFacets_at_extremePoint {n : Fin 6 → Plane} {c : Fin 6 → ℝ}
    {o : Plane} (ho : ∀ i, ⟪o, n i⟫ < c i) (hnorm : ∀ i, ‖n i‖ = 1)
    {v : Plane}
    (hv : v ∈ ({x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i}).extremePoints ℝ) :
    2 ≤ ({i : Fin 6 | i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ = c i}).ncard := by
  classical
  set F : Set Plane := {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i}
  set Av : Finset (Fin 6) :=
    Finset.univ.filter fun i : Fin 6 ↦ i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ = c i
  have hcard_eq : ({i : Fin 6 | i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ = c i}).ncard = Av.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext i; simp [Av]
  rw [hcard_eq]
  have hF_eq : F = {x : Plane | ∀ i ∈ activeFacetIndices n c, ⟪x, n i⟫ ≤ c i} :=
    (inter_activeFacetIndices_eq ho hnorm).symm
  by_contra hlt
  push Not at hlt
  have hex_w : ∃ w : Plane, w ≠ 0 ∧ ∀ i ∈ Av, ⟪w, n i⟫ = 0 := by
    by_cases hemp : Av.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hemp
      have hsub : Av ⊆ {i₀} := by
        intro j hj
        rw [Finset.mem_singleton]
        by_contra hne
        have h2 : 2 ≤ Av.card := by
          have : ({i₀, j} : Finset (Fin 6)) ⊆ Av := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
          calc 2 = ({i₀, j} : Finset (Fin 6)).card := (Finset.card_pair (Ne.symm hne)).symm
            _ ≤ Av.card := Finset.card_le_card this
        omega
      refine ⟨rot90 (n i₀), rot90_ne_zero (by
        intro h0; have := hnorm i₀; rw [h0, norm_zero] at this; norm_num at this), fun i hi ↦ ?_⟩
      have heq : i = i₀ := Finset.mem_singleton.mp (hsub hi)
      rw [heq, inner_rot90_left]
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨mkPlane 1 0, ?_, by simp [hemp]⟩
      intro h0
      have := congrArg (fun p : Plane ↦ p 0) h0
      simp at this
  obtain ⟨w, hw_ne, hw_orth⟩ := hex_w
  set A_rest : Finset (Fin 6) :=
    Finset.univ.filter fun i : Fin 6 ↦ i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ < c i
  have hstrict : ∀ i ∈ A_rest, ⟪v, n i⟫ < c i := fun i hi ↦ (Finset.mem_filter.mp hi).2.2
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      (∀ i ∈ A_rest, ⟪v + ε • w, n i⟫ ≤ c i ∧ ⟪v - ε • w, n i⟫ ≤ c i) := by
    by_cases hemp : A_rest.Nonempty
    · set M : ℝ := A_rest.inf' hemp (fun i ↦ (c i - ⟪v, n i⟫) / (|⟪w, n i⟫| + 1))
      have hM_pos : 0 < M := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact div_pos (sub_pos.mpr (hstrict i hi)) (by linarith [abs_nonneg ⟪w, n i⟫])
      refine ⟨M, hM_pos, fun i hi ↦ ?_⟩
      have hM_le : M ≤ (c i - ⟪v, n i⟫) / (|⟪w, n i⟫| + 1) := Finset.inf'_le _ hi
      have hden_pos : 0 < |⟪w, n i⟫| + 1 := by linarith [abs_nonneg ⟪w, n i⟫]
      have hmul : M * (|⟪w, n i⟫| + 1) ≤ c i - ⟪v, n i⟫ := (le_div_iff₀ hden_pos).mp hM_le
      have habs1 : M * ⟪w, n i⟫ ≤ M * |⟪w, n i⟫| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hM_pos.le
      have habs2 : -(M * ⟪w, n i⟫) ≤ M * |⟪w, n i⟫| := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs ⟪w, n i⟫) hM_pos.le
        linarith
      constructor
      · rw [inner_add_left, real_inner_smul_left]; nlinarith
      · rw [inner_sub_left, real_inner_smul_left]; nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1, zero_lt_one, by simp [hemp]⟩
  obtain ⟨ε, hε_pos, hε⟩ := hex_eps
  have hmem_pm : v + ε • w ∈ F ∧ v - ε • w ∈ F := by
    rw [hF_eq]
    constructor
    · intro i hiA
      rcases lt_or_eq_of_le (hv.1 i) with hlt_i | heq_i
      · exact (hε i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA, hlt_i⟩)).1
      · have hiAv : i ∈ Av := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA, heq_i⟩
        rw [inner_add_left, real_inner_smul_left, hw_orth i hiAv, mul_zero, add_zero, heq_i]
    · intro i hiA
      rcases lt_or_eq_of_le (hv.1 i) with hlt_i | heq_i
      · exact (hε i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA, hlt_i⟩)).2
      · have hiAv : i ∈ Av := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA, heq_i⟩
        rw [inner_sub_left, real_inner_smul_left, hw_orth i hiAv, mul_zero, sub_zero, heq_i]
  have hopen : v ∈ openSegment ℝ (v + ε • w) (v - ε • w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq := hv.2 hmem_pm.1 hmem_pm.2 hopen
  have h0 : ε • w = 0 := by
    have := congrArg (· - v) heq
    simpa using this
  exact hw_ne ((smul_eq_zero.mp h0).resolve_left hε_pos.ne')

/-- Three distinct unit vectors in the open half-plane `{w | ⟪d, w⟫ > 0}` have one vector equal to
a strictly positive linear combination of the other two, with the outer two linearly independent. -/
private theorem positive_combination_of_three_unit_in_halfPlane {d u₁ u₂ u₃ : Plane}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1)
    (hne12 : u₁ ≠ u₂) (hne23 : u₂ ≠ u₃) (hne13 : u₁ ≠ u₃)
    (hd1 : 0 < ⟪d, u₁⟫) (hd2 : 0 < ⟪d, u₂⟫) (hd3 : 0 < ⟪d, u₃⟫) :
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ det2 u₂ u₃ ≠ 0 ∧ u₁ = α • u₂ + β • u₃) ∨
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ det2 u₁ u₃ ≠ 0 ∧ u₂ = α • u₁ + β • u₃) ∨
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ det2 u₁ u₂ ≠ 0 ∧ u₃ = α • u₁ + β • u₂) := by
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hd1; exact lt_irrefl 0 hd1
  have hd_sq : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hdet_dr : det2 d (rot90 d) = ‖d‖ ^ 2 := by
    rw [det2_eq_inner_rot90, real_inner_self_eq_norm_sq, norm_rot90]
  have hdet_dr_ne : det2 d (rot90 d) ≠ 0 := by rw [hdet_dr]; exact hd_sq.ne'
  let slope (u : Plane) : ℝ := ⟪rot90 d, u⟫ / ⟪d, u⟫
  have hdecomp : ∀ u : Plane, 0 < ⟪d, u⟫ →
      u = (⟪d, u⟫ / ‖d‖ ^ 2) • (d + slope u • rot90 d) := by
    intro u hdu
    have hcr := cramer_plane hdet_dr_ne u
    have h1 : det2 u (rot90 d) = ⟪d, u⟫ := det2_rot90_right u d
    have h2 : det2 d u = ⟪rot90 d, u⟫ := det2_eq_inner_rot90 d u
    rw [h1, h2, hdet_dr] at hcr
    conv_lhs => rw [hcr]
    rw [smul_add, smul_smul]
    have hcoef : ⟪d, u⟫ / ‖d‖ ^ 2 * slope u = ⟪rot90 d, u⟫ / ‖d‖ ^ 2 := by
      dsimp only [slope]
      field_simp [hdu.ne', hd_sq.ne']
    rw [hcoef]
  have hslope_ne : ∀ u v : Plane, ‖u‖ = 1 → ‖v‖ = 1 → 0 < ⟪d, u⟫ → 0 < ⟪d, v⟫ →
      u ≠ v → slope u ≠ slope v := by
    intro u v hu hv hdu hdv huv hs
    apply huv
    have hscale : v = (⟪d, v⟫ / ⟪d, u⟫) • u := by
      calc v = (⟪d, v⟫ / ‖d‖ ^ 2) • (d + slope v • rot90 d) := hdecomp v hdv
        _ = (⟪d, v⟫ / ⟪d, u⟫ * (⟪d, u⟫ / ‖d‖ ^ 2)) • (d + slope u • rot90 d) := by
          rw [hs]; congr 1; field_simp [hdu.ne', hd_sq.ne']
        _ = (⟪d, v⟫ / ⟪d, u⟫) • ((⟪d, u⟫ / ‖d‖ ^ 2) • (d + slope u • rot90 d)) := by
          rw [smul_smul]
        _ = (⟪d, v⟫ / ⟪d, u⟫) • u := by rw [← hdecomp u hdu]
    have hnorm_eq : ⟪d, v⟫ / ⟪d, u⟫ = 1 := by
      have hnv := congrArg norm hscale
      rw [hv, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (div_nonneg hdv.le hdu.le)] at hnv
      exact hnv.symm
    rw [hscale, hnorm_eq, one_smul]
  have hmid : ∀ a b c : Plane, 0 < ⟪d, a⟫ → 0 < ⟪d, b⟫ → 0 < ⟪d, c⟫ →
      slope a < slope b → slope b < slope c →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ det2 a c ≠ 0 ∧ b = α • a + β • c := by
    intro a b c hda hdb hdc hab hbc
    have hac : 0 < slope c - slope a := by linarith
    let lam := (slope c - slope b) / (slope c - slope a)
    let mu := (slope b - slope a) / (slope c - slope a)
    have hlam : 0 < lam := div_pos (sub_pos.mpr hbc) hac
    have hmu : 0 < mu := div_pos (sub_pos.mpr hab) hac
    have hsum : lam + mu = 1 := by
      dsimp only [lam, mu]
      rw [← add_div, div_eq_one_iff_eq hac.ne']
      ring
    have hcomb_s : lam * slope a + mu * slope c = slope b := by
      dsimp only [lam, mu]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hac.ne']
      ring
    refine ⟨lam * (⟪d, b⟫ / ⟪d, a⟫), mu * (⟪d, b⟫ / ⟪d, c⟫),
      mul_pos hlam (div_pos hdb hda), mul_pos hmu (div_pos hdb hdc), ?_, ?_⟩
    · calc det2 a c
          = det2 ((⟪d, a⟫ / ‖d‖ ^ 2) • (d + slope a • rot90 d))
              ((⟪d, c⟫ / ‖d‖ ^ 2) • (d + slope c • rot90 d)) := by
            nth_rw 1 [hdecomp a hda]; nth_rw 1 [hdecomp c hdc]
        _ = (⟪d, a⟫ / ‖d‖ ^ 2) * ((⟪d, c⟫ / ‖d‖ ^ 2) * ((slope c - slope a) * ‖d‖ ^ 2)) := by
            rw [det2_smul_left, det2_smul_right, det2_add_left, det2_add_right, det2_add_right,
              det2_self, det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right,
              det2_self, det2_comm (rot90 d) d, hdet_dr]
            ring
        _ ≠ 0 := mul_ne_zero (div_ne_zero hda.ne' hd_sq.ne')
            (mul_ne_zero (div_ne_zero hdc.ne' hd_sq.ne') (mul_ne_zero hac.ne' hd_sq.ne'))
    · have hc1 : lam * (⟪d, b⟫ / ⟪d, a⟫) * (⟪d, a⟫ / ‖d‖ ^ 2) =
          (⟪d, b⟫ / ‖d‖ ^ 2) * lam := by field_simp [hda.ne', hd_sq.ne']
      have hc2 : mu * (⟪d, b⟫ / ⟪d, c⟫) * (⟪d, c⟫ / ‖d‖ ^ 2) =
          (⟪d, b⟫ / ‖d‖ ^ 2) * mu := by field_simp [hdc.ne', hd_sq.ne']
      calc b = (⟪d, b⟫ / ‖d‖ ^ 2) • (d + slope b • rot90 d) := hdecomp b hdb
        _ = (⟪d, b⟫ / ‖d‖ ^ 2) •
              (lam • (d + slope a • rot90 d) + mu • (d + slope c • rot90 d)) := by
            congr 1
            calc d + slope b • rot90 d
                = (lam + mu) • d + (lam * slope a + mu * slope c) • rot90 d := by
                  rw [hsum, one_smul, hcomb_s]
              _ = lam • (d + slope a • rot90 d) + mu • (d + slope c • rot90 d) := by module
        _ = (lam * (⟪d, b⟫ / ⟪d, a⟫) * (⟪d, a⟫ / ‖d‖ ^ 2)) • (d + slope a • rot90 d) +
              (mu * (⟪d, b⟫ / ⟪d, c⟫) * (⟪d, c⟫ / ‖d‖ ^ 2)) • (d + slope c • rot90 d) := by
            rw [smul_add, smul_smul, smul_smul, hc1, hc2]
        _ = (lam * (⟪d, b⟫ / ⟪d, a⟫)) • ((⟪d, a⟫ / ‖d‖ ^ 2) • (d + slope a • rot90 d)) +
              (mu * (⟪d, b⟫ / ⟪d, c⟫)) • ((⟪d, c⟫ / ‖d‖ ^ 2) • (d + slope c • rot90 d)) := by
            rw [smul_smul, smul_smul]
        _ = (lam * (⟪d, b⟫ / ⟪d, a⟫)) • a + (mu * (⟪d, b⟫ / ⟪d, c⟫)) • c := by
            rw [← hdecomp a hda, ← hdecomp c hdc]
  have hs12 : slope u₁ ≠ slope u₂ := hslope_ne u₁ u₂ hu₁ hu₂ hd1 hd2 hne12
  have hs23 : slope u₂ ≠ slope u₃ := hslope_ne u₂ u₃ hu₂ hu₃ hd2 hd3 hne23
  have hs13 : slope u₁ ≠ slope u₃ := hslope_ne u₁ u₃ hu₁ hu₃ hd1 hd3 hne13
  rcases lt_or_gt_of_ne hs12 with h12 | h21
  · rcases lt_or_gt_of_ne hs23 with h23 | h32
    · exact Or.inr (Or.inl (hmid u₁ u₂ u₃ hd1 hd2 hd3 h12 h23))
    · rcases lt_or_gt_of_ne hs13 with h13 | h31
      · exact Or.inr (Or.inr (hmid u₁ u₃ u₂ hd1 hd3 hd2 h13 h32))
      · obtain ⟨α, β, hα, hβ, hdet, heq⟩ := hmid u₃ u₁ u₂ hd3 hd1 hd2 h31 h12
        exact Or.inl ⟨β, α, hβ, hα, by rw [det2_comm]; exact neg_ne_zero.mpr hdet,
          by rw [heq, add_comm]⟩
  · rcases lt_or_gt_of_ne hs13 with h13 | h31
    · exact Or.inl (hmid u₂ u₁ u₃ hd2 hd1 hd3 h21 h13)
    · rcases lt_or_gt_of_ne hs23 with h23 | h32
      · obtain ⟨α, β, hα, hβ, hdet, heq⟩ := hmid u₂ u₃ u₁ hd2 hd3 hd1 h23 h31
        exact Or.inr (Or.inr ⟨β, α, hβ, hα, by rw [det2_comm]; exact neg_ne_zero.mpr hdet,
          by rw [heq, add_comm]⟩)
      · obtain ⟨α, β, hα, hβ, hdet, heq⟩ := hmid u₃ u₂ u₁ hd3 hd2 hd1 h32 h21
        exact Or.inr (Or.inl ⟨β, α, hβ, hα, by rw [det2_comm]; exact neg_ne_zero.mpr hdet,
          by rw [heq, add_comm]⟩)

/-- Every extreme point `v` of `F` lies on at most 2 active facets. -/
private theorem ncard_activeFacets_at_extremePoint_le_two {n : Fin 6 → Plane} {c : Fin 6 → ℝ}
    {o : Plane} (ho : ∀ i, ⟪o, n i⟫ < c i) (hnorm : ∀ i, ‖n i‖ = 1)
    (hinj : Function.Injective n) (v : Plane) :
    ({i : Fin 6 | i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ = c i}).ncard ≤ 2 := by
  classical
  set Av : Finset (Fin 6) :=
    Finset.univ.filter fun i : Fin 6 ↦ i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ = c i
  have hcard_eq : ({i : Fin 6 | i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ = c i}).ncard = Av.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext i; simp [Av]
  rw [hcard_eq]
  by_contra hgt
  push Not at hgt
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, hne12, hne13, hne23⟩ := Finset.two_lt_card.mp hgt
  have hA1 := (Finset.mem_filter.mp hi₁).2
  have hA2 := (Finset.mem_filter.mp hi₂).2
  have hA3 := (Finset.mem_filter.mp hi₃).2
  set d : Plane := v - o
  have hd_pos : ∀ i : Fin 6, ⟪v, n i⟫ = c i → 0 < ⟪d, n i⟫ := fun i hi ↦ by
    simp only [d, inner_sub_left, hi]
    linarith [ho i]
  have hkill : ∀ a b k : Fin 6, k ∈ activeFacetIndices n c →
      ⟪v, n a⟫ = c a → ⟪v, n b⟫ = c b → ⟪v, n k⟫ = c k →
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ det2 (n a) (n b) ≠ 0 ∧ n k = α • n a + β • n b) →
      False := by
    rintro a b k hk ha hb hk_eq ⟨α, β, hα, hβ, hdet, hcomb⟩
    have hsub : ∀ x : Plane, (∀ j : Fin 6, ⟪x, n j⟫ ≤ c j) → ⟪x, n k⟫ = c k → x = v := by
      intro x hxF hxk
      have h0 : ⟪x - v, n k⟫ = 0 := by rw [inner_sub_left, hxk, hk_eq, sub_self]
      rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right] at h0
      have hle_a : ⟪x - v, n a⟫ ≤ 0 := by rw [inner_sub_left, ha]; linarith [hxF a]
      have hle_b : ⟪x - v, n b⟫ ≤ 0 := by rw [inner_sub_left, hb]; linarith [hxF b]
      have hza : ⟪x - v, n a⟫ = 0 := by nlinarith
      have hzb : ⟪x - v, n b⟫ = 0 := by nlinarith
      have hzero : x - v = 0 := eq_of_inner_eq_of_det2_ne_zero hdet
        (by rw [hza, inner_zero_left]) (by rw [hzb, inner_zero_left])
      exact sub_eq_zero.mp hzero
    obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := hk
    exact hxne ((hsub x₁ hx₁.1 hx₁.2).trans (hsub x₂ hx₂.1 hx₂.2).symm)
  rcases positive_combination_of_three_unit_in_halfPlane (hnorm i₁) (hnorm i₂) (hnorm i₃)
      (hinj.ne hne12) (hinj.ne hne23) (hinj.ne hne13)
      (hd_pos i₁ hA1.2) (hd_pos i₂ hA2.2) (hd_pos i₃ hA3.2) with h1 | h2 | h3
  · exact hkill i₂ i₃ i₁ hA1.1 hA2.2 hA3.2 hA1.2 h1
  · exact hkill i₁ i₃ i₂ hA2.1 hA1.2 hA3.2 hA2.2 h2
  · exact hkill i₁ i₂ i₃ hA3.1 hA1.2 hA2.2 hA3.2 h3

/-- Facet–vertex double counting: for a bounded 6-half-plane polytope with an interior point and
pairwise distinct unit normals, the number of extreme points equals the number of active facets. -/
theorem ncard_extremePoints_eq_ncard_activeFacets {n : Fin 6 → Plane} {c : Fin 6 → ℝ}
    {o : Plane} (ho : ∀ i, ⟪o, n i⟫ < c i) (hnorm : ∀ i, ‖n i‖ = 1)
    (hinj : Function.Injective n)
    (hP : Cslib.Polyhedra.IsPolytope {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i}) :
    (({x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i}).extremePoints ℝ).ncard =
      (activeFacetIndices n c).ncard := by
  classical
  set V : Finset Plane := hP.finite_extremePoints.toFinset
  set A : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ i ∈ activeFacetIndices n c
  have hV_ncard : (({x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i}).extremePoints ℝ).ncard = V.card :=
    Set.ncard_eq_toFinset_card _ hP.finite_extremePoints
  have hA_ncard : (activeFacetIndices n c).ncard = A.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext i; simp [A]
  rw [hV_ncard, hA_ncard]
  have hrow : ∀ v ∈ V, (A.filter fun i ↦ ⟪v, n i⟫ = c i).card = 2 := by
    intro v hv
    have hv' : v ∈ ({x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i}).extremePoints ℝ :=
      hP.finite_extremePoints.mem_toFinset.mp hv
    have hcard_eq : (A.filter fun i ↦ ⟪v, n i⟫ = c i).card =
        ({i : Fin 6 | i ∈ activeFacetIndices n c ∧ ⟪v, n i⟫ = c i}).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1; ext i; simp [A]
    rw [hcard_eq]
    exact le_antisymm
      (ncard_activeFacets_at_extremePoint_le_two ho hnorm hinj v)
      (two_le_ncard_activeFacets_at_extremePoint ho hnorm hv')
  have hcol : ∀ i ∈ A, (V.filter fun v ↦ ⟪v, n i⟫ = c i).card = 2 := by
    intro i hi
    exact card_extremePoints_on_activeFacet hnorm hP (Finset.mem_filter.mp hi).2
  have hsum_v :
      ∑ v ∈ V, ∑ i ∈ A, (if ⟪v, n i⟫ = c i then (1 : ℕ) else 0) = V.card * 2 := by
    calc ∑ v ∈ V, ∑ i ∈ A, (if ⟪v, n i⟫ = c i then (1 : ℕ) else 0)
        = ∑ v ∈ V, (A.filter fun i ↦ ⟪v, n i⟫ = c i).card := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _v ∈ V, 2 := Finset.sum_congr rfl hrow
      _ = V.card * 2 := by simp
  have hsum_i :
      ∑ i ∈ A, ∑ v ∈ V, (if ⟪v, n i⟫ = c i then (1 : ℕ) else 0) = A.card * 2 := by
    calc ∑ i ∈ A, ∑ v ∈ V, (if ⟪v, n i⟫ = c i then (1 : ℕ) else 0)
        = ∑ i ∈ A, (V.filter fun v ↦ ⟪v, n i⟫ = c i).card := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ _i ∈ A, 2 := Finset.sum_congr rfl hcol
      _ = A.card * 2 := by simp
  have heq : V.card * 2 = A.card * 2 := by
    rw [← hsum_v, Finset.sum_comm, hsum_i]
  omega

/-- A bounded intersection of half-planes containing `o` admits no nonzero recession ray `w`
with `⟪w, n i⟫ ≤ 0` for all `i ∈ activeFacetIndices n c`. -/
theorem no_recession_ray {n : Fin 6 → Plane} {c : Fin 6 → ℝ} {o : Plane}
    (ho : ∀ i, ⟪o, n i⟫ < c i) (hnorm : ∀ i, ‖n i‖ = 1)
    (hbdd : Bornology.IsBounded {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i})
    {w : Plane} (hw : w ≠ 0)
    (hray : ∀ i ∈ activeFacetIndices n c, ⟪w, n i⟫ ≤ 0) : False := by
  have hF_eq := (inter_activeFacetIndices_eq ho hnorm).symm
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall o
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set t := (max R 0 + 1) / ‖w‖
  have ht_pos : 0 < t := div_pos (by linarith [le_max_right R 0]) hw_pos
  have hmem : o + t • w ∈ {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i} := by
    rw [hF_eq]
    intro i hi
    rw [inner_add_left, real_inner_smul_left]
    have hmul : t * ⟪w, n i⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hray i hi)
    linarith [ho i]
  have hle := hR hmem
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht_pos.le] at hle
  have hval : t * ‖w‖ = max R 0 + 1 := div_mul_cancel₀ _ hw_pos.ne'
  linarith [le_max_left R 0]

/-- Any bounded 6-half-plane intersection with an interior point has at least 3 active facets. -/
theorem three_le_ncard_activeFacets {n : Fin 6 → Plane} {c : Fin 6 → ℝ} {o : Plane}
    (ho : ∀ i, ⟪o, n i⟫ < c i) (hnorm : ∀ i, ‖n i‖ = 1)
    (hbdd : Bornology.IsBounded {x : Plane | ∀ i : Fin 6, ⟪x, n i⟫ ≤ c i}) :
    3 ≤ (activeFacetIndices n c).ncard := by
  classical
  set A : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ i ∈ activeFacetIndices n c
  have hA_ncard : (activeFacetIndices n c).ncard = A.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext i; simp [A]
  rw [hA_ncard]
  by_contra hlt
  push Not at hlt
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    refine no_recession_ray ho hnorm hbdd (w := mkPlane 1 0) (fun h ↦ by
      have := congrArg (fun p : Plane ↦ p 0) h; simp at this) fun i hi ↦ ?_
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hA0] at hiA
    exact absurd hiA (Finset.notMem_empty i)
  · obtain ⟨i₀, hA1⟩ := Finset.card_eq_one.mp h1
    refine no_recession_ray ho hnorm hbdd (w := -n i₀) (fun h ↦ by
      have := hnorm i₀; rw [neg_eq_zero.mp h, norm_zero] at this; norm_num at this) fun i hi ↦ ?_
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hA1, Finset.mem_singleton] at hiA
    rw [hiA, inner_neg_left, real_inner_self_eq_norm_sq, hnorm i₀]
    norm_num
  · obtain ⟨i₁, i₂, _, hA2⟩ := Finset.card_eq_two.mp h2
    by_cases hopp : n i₁ + n i₂ = 0
    · refine no_recession_ray ho hnorm hbdd (w := rot90 (n i₁)) (rot90_ne_zero fun h ↦ by
        have := hnorm i₁; rw [h, norm_zero] at this; norm_num at this) fun i hi ↦ ?_
      have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hA2, Finset.mem_insert, Finset.mem_singleton] at hiA
      rcases hiA with hiA | hiA
      · rw [hiA, inner_rot90_left]
      · have hni₂ : n i₂ = -n i₁ := eq_neg_of_add_eq_zero_right hopp
        rw [hiA, hni₂, inner_neg_right, inner_rot90_left, neg_zero]
    · refine no_recession_ray ho hnorm hbdd (w := -(n i₁ + n i₂)) (neg_ne_zero.mpr hopp)
        fun i hi ↦ ?_
      have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hA2, Finset.mem_insert, Finset.mem_singleton] at hiA
      have hcs : |⟪n i₁, n i₂⟫| ≤ 1 := by
        simpa [hnorm i₁, hnorm i₂] using abs_real_inner_le_norm (n i₁) (n i₂)
      have hge : -1 ≤ ⟪n i₁, n i₂⟫ := (abs_le.mp hcs).1
      rcases hiA with hiA | hiA
      · rw [hiA, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hnorm i₁,
          real_inner_comm (n i₁) (n i₂)]
        linarith
      · rw [hiA, inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, hnorm i₂]
        linarith

/-- Any three pairwise distinct extreme points of a set in `Plane` are affinely independent. -/
theorem affineIndependent_of_three_extremePoints {S : Set Plane} {a b c : Plane}
    (ha : a ∈ S.extremePoints ℝ) (hb : b ∈ S.extremePoints ℝ) (hc : c ∈ S.extremePoints ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_det2_ne_zero]
  intro hdet
  have hdet' : (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0 = 0 := by
    rwa [det2_eq_coords] at hdet
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hv : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hcol : ∃ t : ℝ, c - a = t • (b - a) := by
    by_cases h0 : (b - a) 0 ≠ 0
    · refine ⟨(c - a) 0 / (b - a) 0, ?_⟩
      ext k
      fin_cases k
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
        exact (div_mul_cancel₀ _ h0).symm
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        linarith
    · push Not at h0
      have h1 : (b - a) 1 ≠ 0 := by
        intro h1; apply hu; ext k; fin_cases k <;> simp [h0, h1]
      refine ⟨(c - a) 1 / (b - a) 1, ?_⟩
      ext k
      fin_cases k
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
        rw [div_mul_eq_mul_div, eq_div_iff h1]
        linarith
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        exact (div_mul_cancel₀ _ h1).symm
  obtain ⟨t, ht⟩ := hcol
  have ht_ne0 : t ≠ 0 := by
    intro h0; rw [h0, zero_smul] at ht; exact hv ht
  have ht_ne1 : t ≠ 1 := by
    intro h1; rw [h1, one_smul] at ht
    apply hbc
    have h0 := congrArg (· + a) ht
    simpa using h0.symm
  rcases lt_or_gt_of_ne ht_ne0 with ht_neg | ht_pos
  · have hopen : a ∈ openSegment ℝ b c := by
      refine ⟨-t / (1 - t), 1 / (1 - t), div_pos (by linarith) (by linarith),
        div_pos one_pos (by linarith), ?_, ?_⟩
      · rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
      · have hc_eq : c = a + t • (b - a) := by rw [← ht]; abel
        rw [hc_eq]
        have hden : (1 - t : ℝ) ≠ 0 := by linarith
        have h1 : (1 / (1 - t)) * (1 - t) = 1 := one_div_mul_cancel hden
        have h2 : (-t / (1 - t)) + (1 / (1 - t)) * t = 0 := by
          field_simp [hden]; ring
        calc (-t / (1 - t)) • b + (1 / (1 - t)) • (a + t • (b - a))
            = ((-t / (1 - t)) + (1 / (1 - t)) * t) • b +
              ((1 / (1 - t)) * (1 - t)) • a := by module
          _ = (0 : ℝ) • b + (1 : ℝ) • a := by rw [h2, h1]
          _ = a := by simp
    exact hab.symm (ha.2 hb.1 hc.1 hopen)
  · rcases lt_or_gt_of_ne ht_ne1 with ht_lt1 | ht_gt1
    · have hopen : c ∈ openSegment ℝ a b := by
        refine ⟨1 - t, t, by linarith, ht_pos, by ring, ?_⟩
        have hc_eq : c = a + t • (b - a) := by rw [← ht]; abel
        rw [hc_eq]
        module
      exact hac (hc.2 ha.1 hb.1 hopen)
    · have hopen : b ∈ openSegment ℝ a c := by
        refine ⟨1 - 1 / t, 1 / t, sub_pos.mpr ((div_lt_one ht_pos).mpr ht_gt1),
          div_pos one_pos ht_pos, by ring, ?_⟩
        have hc_eq : c = a + t • (b - a) := by rw [← ht]; abel
        rw [hc_eq]
        have ht0 : t ≠ 0 := ht_pos.ne'
        have hinv : 1 / t * t = 1 := one_div_mul_cancel ht0
        calc (1 - 1 / t) • a + (1 / t) • (a + t • (b - a))
            = (1 - 1 / t * t) • a + (1 / t * t) • b := by module
          _ = (0 : ℝ) • a + (1 : ℝ) • b := by rw [hinv, sub_self]
          _ = b := by simp
      exact hab (hb.2 ha.1 hc.1 hopen)

end

end Papers.arxiv_2503_20440
