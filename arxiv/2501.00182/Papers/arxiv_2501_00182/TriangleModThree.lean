module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleMeasure
public import Papers.arxiv_2501_00182.TriangleStrip

/-!
# Whole-Plane Uniform-Measure Pushforward and Criterion for `Λ = 4 + 3m`

This module formalizes the full `Λ = 4 + 3m` (`m ∈ ℤ` and expanding `m ∈ ℕ`) uniform-density
measure pushforward and necessity/sufficiency criterion from Section 3 of Irina L. Nizhnik,
*Deterministic diffusion in dynamical systems with a tiled phase space* (`arXiv:2501.00182v1`, lines
174–177), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `triCellStepMod3`, `triCellStepMod3_def`: Exact `(4 + 3m)^2`-branch discrete Perron–Frobenius
  cell step for arbitrary `m : ℤ`.
* `map_withDensity_triMap_mod_three`: Whole-plane `Measure.map (triMap (4 + 3m))` pushforward on
  any nonnegative piecewise-constant triangle density `triScalarDensity α`.
* `triMap_measure_invariant_of_mod_three`: Stationary Lebesgue measure invariance
  `Measure.map (triMap (4 + 3 * m)) volume = volume` for every `m : ℤ`.
* `triMap_preserves_uniform_measure_iff`, `triMap_expanding_preserves_uniform_measure_iff`:
  Necessity and sufficiency of `Λ = 4 + 3m` (`m ∈ ℤ`, and `m : ℕ` for expanding `1 < Λ`) for
  `Measure.map (triMap Λ)` to preserve piecewise-constant uniform tile densities.
* `triMap_preserves_tiling_and_measure_of_mod_three`: Combined center-fixing, vertex-grid,
  open-tile partition alignment, single-tile uniform-density pushforward, and whole-plane Lebesgue
  invariance for every `Λ = 4 + 3m` (`m : ℤ`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory
open scoped BigOperators

private lemma mod_three_ne_zero'' (m : ℤ) : (4 + 3 * (m : ℝ)) ≠ 0 := by
  intro h
  have : (4 + 3 * m : ℤ) = 0 := by exact_mod_cast h
  omega

private lemma continuous_dilateFrom (c : ℝ × ℝ) (Λ : ℝ) : Continuous (dilateFrom c Λ) := by
  have heq : dilateFrom c Λ = fun x : ℝ × ℝ ↦
      (c.1 + Λ * (x.1 - c.1), c.2 + Λ * (x.2 - c.2)) := by
    ext x <;> rw [dilateFrom_def]
  rw [heq]
  exact (continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_const))).prodMk
    (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const)))

private lemma triMap_dilated_eq_dilateFrom_image (Λ : ℝ) (idx : TriIndex) :
    triMap Λ '' triInterior idx = dilateFrom (triCenter idx) Λ '' triInterior idx := by
  ext y; constructor <;> rintro ⟨x, hx, rfl⟩
  · exact ⟨x, hx, (triMap_eq_on_triInterior Λ idx hx).symm⟩
  · exact ⟨x, hx, triMap_eq_on_triInterior Λ idx hx⟩

private lemma dilateFrom_image_eq_preimage (c : ℝ × ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (A : Set (ℝ × ℝ)) :
    dilateFrom c Λ '' A = dilateFrom c Λ⁻¹ ⁻¹' A := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rwa [Set.mem_preimage, dilateFrom_inv_comp c hΛ x]
  · intro hy; exact ⟨dilateFrom c Λ⁻¹ y, hy, dilateFrom_comp_inv c hΛ y⟩

/-- Exact `|4 + 3m|^2`-branch discrete Perron–Frobenius cell step induced on tile weights
`α : TriIndex → ℝ` under `triMap (4 + 3m)` (`m : ℤ`). -/
def triCellStepMod3 (m : ℤ) (α : TriIndex → ℝ) (idx' : TriIndex) : ℝ :=
  (1 / (4 + 3 * (m : ℝ)) ^ 2) * ∑ idx ∈ triPreimagesMod3 m idx', α idx

theorem triCellStepMod3_def (m : ℤ) (α : TriIndex → ℝ) (idx' : TriIndex) :
    triCellStepMod3 m α idx' =
      (1 / (4 + 3 * (m : ℝ)) ^ 2) * ∑ idx ∈ triPreimagesMod3 m idx', α idx := by
  dsimp [triCellStepMod3]

private lemma volume_preimage_triMap_null {Λ : ℝ} (hΛ : Λ ≠ 0) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) (hvol : volume B = 0) :
    volume (triMap Λ ⁻¹' B) = 0 := by
  have hsub : triMap Λ ⁻¹' B ⊆
      (⋃ pq : ℤ × ℤ, dilateFrom (triCenter (.up, pq.1, pq.2)) Λ ⁻¹' B) ∪
      (⋃ pq : ℤ × ℤ, dilateFrom (triCenter (.down, pq.1, pq.2)) Λ ⁻¹' B) := by
    intro x hx
    rcases hloc : locateTri x with ⟨k, p, q⟩
    have hmap : triMap Λ x = dilateFrom (triCenter (k, p, q)) Λ x := by
      rw [triMap_def, tileCenter2D_def, hloc]
    have hx' : dilateFrom (triCenter (k, p, q)) Λ x ∈ B := by rw [← hmap]; exact hx
    cases k
    · left; exact Set.mem_iUnion.mpr ⟨(p, q), hx'⟩
    · right; exact Set.mem_iUnion.mpr ⟨(p, q), hx'⟩
  refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun pq ↦ ?_)
    (measure_iUnion_null fun pq ↦ ?_))
  · have hmeas := measurable_dilateFrom (triCenter (.up, pq.1, pq.2)) Λ
    rw [← Measure.map_apply hmeas hB, volume_map_dilate _ hΛ, smul_apply, hvol, smul_zero]
  · have hmeas := measurable_dilateFrom (triCenter (.down, pq.1, pq.2)) Λ
    rw [← Measure.map_apply hmeas hB, volume_map_dilate _ hΛ, smul_apply, hvol, smul_zero]

private lemma dilate_mod3_preimage_subset_triTile {m : ℤ} {idx idx' : TriIndex}
    (hidx : idx ∈ triPreimagesMod3 m idx') {t : Set (ℝ × ℝ)} (ht : t ⊆ triInterior idx') :
    dilateFrom (triCenter idx) (4 + 3 * (m : ℝ)) ⁻¹' t ⊆ triTile idx := by
  have hΛ : (4 + 3 * (m : ℝ)) ≠ 0 := mod_three_ne_zero'' m
  have hsub := (mem_triPreimagesMod3 m idx idx').mp hidx
  intro x hx
  have hy : dilateFrom (triCenter idx) (4 + 3 * (m : ℝ)) x ∈ triMap (4 + 3 * (m : ℝ)) ''
      triInterior idx := hsub (ht hx)
  rw [triMap_dilated_eq_dilateFrom_image, dilateFrom_image_eq_preimage _ hΛ] at hy
  rw [Set.mem_preimage, dilateFrom_inv_comp _ hΛ x] at hy
  exact triInterior_subset_triTile idx hy

private lemma lintegral_triMap_preimage_interior (m : ℤ) {α : TriIndex → ℝ}
    (hα_nonneg : ∀ idx, 0 ≤ α idx) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (idx' : TriIndex) :
    (∫⁻ x in triMap (4 + 3 * (m : ℝ)) ⁻¹' (s ∩ triInterior idx'),
        ENNReal.ofReal (triScalarDensity α x) ∂volume) =
      ENNReal.ofReal (triCellStepMod3 m α idx') * volume (s ∩ triInterior idx') := by
  let Λ : ℝ := 4 + 3 * (m : ℝ)
  have hΛ : Λ ≠ 0 := mod_three_ne_zero'' m
  let t : Set (ℝ × ℝ) := s ∩ triInterior idx'
  have ht_sub : t ⊆ triInterior idx' := Set.inter_subset_right
  have ht_meas : MeasurableSet t := hs.inter (measurableSet_triInterior idx')
  let A : Set (ℝ × ℝ) := triMap Λ ⁻¹' t
  let B : Set (ℝ × ℝ) :=
    ⋃ idx ∈ triPreimagesMod3 m idx', dilateFrom (triCenter idx) Λ ⁻¹' t
  have hA_meas : MeasurableSet A := measurable_triMap Λ ht_meas
  have hB_meas : MeasurableSet B :=
    Finset.measurableSet_biUnion _ fun idx _ ↦ measurable_dilateFrom (triCenter idx) Λ ht_meas
  have hBA : B ⊆ A := by
    intro x hx
    simp only [B, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨idx, hidx, hxt⟩
    have hsub := (mem_triPreimagesMod3 m idx idx').mp hidx
    have hy : dilateFrom (triCenter idx) Λ x ∈ triMap Λ '' triInterior idx := hsub (ht_sub hxt)
    rw [triMap_dilated_eq_dilateFrom_image, dilateFrom_image_eq_preimage _ hΛ] at hy
    rw [Set.mem_preimage, dilateFrom_inv_comp _ hΛ x] at hy
    have hloc : locateTri x = idx :=
      (eq_locateTri_of_mem_triTile (triInterior_subset_triTile idx hy)).symm
    change triMap Λ x ∈ t
    rw [triMap_def, tileCenter2D_def, hloc]
    exact hxt
  have hU_compl_vol : volume
      ((⋃ pq : ℤ × ℤ, triInterior (.up, pq.1, pq.2)) ∪
       (⋃ pq : ℤ × ℤ, triInterior (.down, pq.1, pq.2)))ᶜ = 0 := by
    have hsub : ((⋃ pq : ℤ × ℤ, triInterior (.up, pq.1, pq.2)) ∪
        (⋃ pq : ℤ × ℤ, triInterior (.down, pq.1, pq.2)))ᶜ ⊆
        (⋃ pq : ℤ × ℤ, triTile (.up, pq.1, pq.2) \ triInterior (.up, pq.1, pq.2)) ∪
        (⋃ pq : ℤ × ℤ, triTile (.down, pq.1, pq.2) \ triInterior (.down, pq.1, pq.2)) := by
      intro x hx
      rcases hloc : locateTri x with ⟨k, p, q⟩
      have hxt : x ∈ triTile (k, p, q) := by rw [← hloc]; exact mem_triTile_locateTri x
      have hxi : x ∉ triInterior (k, p, q) := by
        intro hi; apply hx
        cases k
        · left; exact Set.mem_iUnion.mpr ⟨(p, q), hi⟩
        · right; exact Set.mem_iUnion.mpr ⟨(p, q), hi⟩
      cases k
      · left; exact Set.mem_iUnion.mpr ⟨(p, q), hxt, hxi⟩
      · right; exact Set.mem_iUnion.mpr ⟨(p, q), hxt, hxi⟩
    refine measure_mono_null hsub (measure_union_null
      (measure_iUnion_null fun pq ↦ volume_triTile_diff_triInterior _)
      (measure_iUnion_null fun pq ↦ volume_triTile_diff_triInterior _))
  have hdiff_sub : A \ B ⊆
      ((⋃ pq : ℤ × ℤ, triInterior (.up, pq.1, pq.2)) ∪
       (⋃ pq : ℤ × ℤ, triInterior (.down, pq.1, pq.2)))ᶜ := by
    intro x ⟨hxA, hxB⟩ hxU
    apply hxB
    simp only [Set.mem_union, Set.mem_iUnion] at hxU
    have ⟨idx₀, hidx₀⟩ : ∃ idx₀ : TriIndex, x ∈ triInterior idx₀ := by
      rcases hxU with ⟨pq, hx⟩ | ⟨pq, hx⟩
      · exact ⟨(.up, pq.1, pq.2), hx⟩
      · exact ⟨(.down, pq.1, pq.2), hx⟩
    have hloc : locateTri x = idx₀ :=
      (eq_locateTri_of_mem_triTile (triInterior_subset_triTile idx₀ hidx₀)).symm
    have hmap_eq : triMap Λ x = dilateFrom (triCenter idx₀) Λ x := by
      rw [triMap_def, tileCenter2D_def, hloc]
    have hyt : triMap Λ x ∈ t := hxA
    have hy_int' : triMap Λ x ∈ triInterior idx' := ht_sub hyt
    have hy_img : triMap Λ x ∈ triMap Λ '' triInterior idx₀ := ⟨x, hidx₀, rfl⟩
    have hmem : idx₀ ∈ triPreimagesMod3 m idx' := by
      rw [mem_triPreimagesMod3]
      rcases triInterior_subset_or_disjoint_dilated m idx₀ idx' with hsub | hdisj
      · exact hsub
      · exact False.elim ((Set.disjoint_left.mp hdisj) hy_int' hy_img)
    simp only [B, Set.mem_iUnion, exists_prop]
    refine ⟨idx₀, hmem, ?_⟩
    change dilateFrom (triCenter idx₀) Λ x ∈ t
    rw [← hmap_eq]; exact hyt
  have hdiff_null : volume (A \ B) = 0 := measure_mono_null hdiff_sub hU_compl_vol
  have hsplit_A : A = B ∪ (A \ B) := (Set.union_sdiff_cancel hBA).symm
  have hdisj_AB : Disjoint B (A \ B) := disjoint_sdiff_self_right
  have hnull_diff :
      (∫⁻ x in A \ B, ENNReal.ofReal (triScalarDensity α x) ∂volume) = 0 :=
    setLIntegral_measure_zero _ _ hdiff_null
  have hAE : (∫⁻ x in A, ENNReal.ofReal (triScalarDensity α x) ∂volume) =
      ∫⁻ x in B, ENNReal.ofReal (triScalarDensity α x) ∂volume := by
    conv_lhs => rw [hsplit_A]
    rw [lintegral_union (hAB := hdisj_AB) (hB := hA_meas.diff hB_meas), hnull_diff, add_zero]
  have hdisj_B :
      Set.PairwiseDisjoint (triPreimagesMod3 m idx' : Set TriIndex)
        (fun idx ↦ dilateFrom (triCenter idx) Λ ⁻¹' t) := by
    intro idx₁ h₁ idx₂ h₂ hne
    rw [Finset.mem_coe] at h₁ h₂
    exact (triTile_pairwiseDisjoint hne).mono
      (dilate_mod3_preimage_subset_triTile h₁ ht_sub)
      (dilate_mod3_preimage_subset_triTile h₂ ht_sub)
  have hm_B : ∀ idx ∈ triPreimagesMod3 m idx',
      MeasurableSet (dilateFrom (triCenter idx) Λ ⁻¹' t) := fun idx _ ↦
    measurable_dilateFrom (triCenter idx) Λ ht_meas
  have hbranch : ∀ idx ∈ triPreimagesMod3 m idx',
      (∫⁻ x in dilateFrom (triCenter idx) Λ ⁻¹' t,
          ENNReal.ofReal (triScalarDensity α x) ∂volume) =
        ENNReal.ofReal (α idx) * (ENNReal.ofReal (1 / Λ ^ 2) * volume t) := by
    intro idx hidx
    have hsub := dilate_mod3_preimage_subset_triTile hidx ht_sub
    have hcongr : Set.EqOn
        (fun x ↦ ENNReal.ofReal (triScalarDensity α x))
        (fun _ ↦ ENNReal.ofReal (α idx))
        (dilateFrom (triCenter idx) Λ ⁻¹' t) := fun x hx ↦ by
      dsimp only
      rw [triScalarDensity_def, ← eq_locateTri_of_mem_triTile (hsub hx)]
    rw [setLIntegral_congr_fun (hm_B idx hidx) hcongr, setLIntegral_const,
      ← Measure.map_apply (measurable_dilateFrom (triCenter idx) Λ) ht_meas,
      volume_map_dilate (triCenter idx) hΛ, smul_apply, smul_eq_mul]
  rw [hAE]
  change (∫⁻ x in ⋃ idx ∈ triPreimagesMod3 m idx', dilateFrom (triCenter idx) Λ ⁻¹' t,
      ENNReal.ofReal (triScalarDensity α x) ∂volume) = _
  rw [lintegral_biUnion_finset (hd := hdisj_B) (hm := hm_B),
    Finset.sum_congr rfl hbranch, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun idx _ ↦ hα_nonneg idx),
    ← mul_assoc, mul_comm (ENNReal.ofReal (∑ idx ∈ triPreimagesMod3 m idx', α idx))
      (ENNReal.ofReal (1 / Λ ^ 2)),
    ← ENNReal.ofReal_mul (by positivity)]
  rfl

/-- Whole-plane Lebesgue measure pushforward under `triMap (4 + 3m)` for every `m : ℤ`
(`arXiv:2501.00182v1`, Section 3, lines 174–177): for any nonnegative tile-level density
`α : TriIndex → ℝ`, `Measure.map (triMap (4 + 3m))` maps
`volume.withDensity (ofReal ∘ triScalarDensity α)` to
`volume.withDensity (ofReal ∘ triScalarDensity (triCellStepMod3 m α))`. -/
theorem map_withDensity_triMap_mod_three (m : ℤ) {α : TriIndex → ℝ}
    (hα_nonneg : ∀ idx, 0 ≤ α idx) :
    Measure.map (triMap (4 + 3 * (m : ℝ)))
        (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (triScalarDensity (triCellStepMod3 m α) x)) := by
  classical
  let Λ : ℝ := 4 + 3 * (m : ℝ)
  have hΛ : Λ ≠ 0 := mod_three_ne_zero'' m
  have hmeas_map := measurable_triMap Λ
  let U_int : Set (ℝ × ℝ) :=
    (⋃ pq : ℤ × ℤ, triInterior (.up, pq.1, pq.2)) ∪
    (⋃ pq : ℤ × ℤ, triInterior (.down, pq.1, pq.2))
  have hU_meas : MeasurableSet U_int :=
    MeasurableSet.union
      (MeasurableSet.iUnion fun pq ↦ measurableSet_triInterior _)
      (MeasurableSet.iUnion fun pq ↦ measurableSet_triInterior _)
  have hU_compl_vol : volume U_intᶜ = 0 := by
    have hsub : U_intᶜ ⊆
        (⋃ pq : ℤ × ℤ, triTile (.up, pq.1, pq.2) \ triInterior (.up, pq.1, pq.2)) ∪
        (⋃ pq : ℤ × ℤ, triTile (.down, pq.1, pq.2) \ triInterior (.down, pq.1, pq.2)) := by
      intro x hx
      rcases hloc : locateTri x with ⟨k, p, q⟩
      have hxt : x ∈ triTile (k, p, q) := by rw [← hloc]; exact mem_triTile_locateTri x
      have hxi : x ∉ triInterior (k, p, q) := by
        intro hi; apply hx
        cases k
        · left; exact Set.mem_iUnion.mpr ⟨(p, q), hi⟩
        · right; exact Set.mem_iUnion.mpr ⟨(p, q), hi⟩
      cases k
      · left; exact Set.mem_iUnion.mpr ⟨(p, q), hxt, hxi⟩
      · right; exact Set.mem_iUnion.mpr ⟨(p, q), hxt, hxi⟩
    refine measure_mono_null hsub (measure_union_null
      (measure_iUnion_null fun pq ↦ volume_triTile_diff_triInterior _)
      (measure_iUnion_null fun pq ↦ volume_triTile_diff_triInterior _))
  ext s hs
  rw [Measure.map_apply hmeas_map hs,
    withDensity_apply _ (hmeas_map hs), withDensity_apply _ hs]
  let s₀ : Set (ℝ × ℝ) := s ∩ U_int
  have hs_diff_meas : MeasurableSet (s \ U_int) := hs.diff hU_meas
  have hs_diff_vol : volume (s \ U_int) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hU_compl_vol
  have hs_split : s = s₀ ∪ (s \ U_int) := (Set.inter_union_sdiff s U_int).symm
  have hs_disj : Disjoint s₀ (s \ U_int) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hpre_split : triMap Λ ⁻¹' s = (triMap Λ ⁻¹' s₀) ∪ (triMap Λ ⁻¹' (s \ U_int)) := by
    rw [← Set.preimage_union, ← hs_split]
  have hpre_disj : Disjoint (triMap Λ ⁻¹' s₀) (triMap Λ ⁻¹' (s \ U_int)) :=
    hs_disj.preimage (triMap Λ)
  have hnull_lhs :
      (∫⁻ x in triMap Λ ⁻¹' (s \ U_int), ENNReal.ofReal (triScalarDensity α x) ∂volume) = 0 :=
    setLIntegral_measure_zero _ _ (volume_preimage_triMap_null hΛ hs_diff_meas hs_diff_vol)
  have hnull_rhs :
      (∫⁻ x in s \ U_int,
        ENNReal.ofReal (triScalarDensity (triCellStepMod3 m α) x) ∂volume) = 0 :=
    setLIntegral_measure_zero _ _ hs_diff_vol
  rw [hpre_split,
    lintegral_union (hAB := hpre_disj) (hB := hmeas_map hs_diff_meas),
    hnull_lhs, add_zero]
  conv_rhs =>
    rw [hs_split, lintegral_union (hAB := hs_disj) (hB := hs_diff_meas), hnull_rhs, add_zero]
  have hs₀_decomp : s₀ =
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.up, pq.1, pq.2)) ∪
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.down, pq.1, pq.2)) := by
    ext x
    simp only [s₀, U_int, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hxs, ⟨pq, hx⟩ | ⟨pq, hx⟩⟩
      · left; exact ⟨pq, hxs, hx⟩
      · right; exact ⟨pq, hxs, hx⟩
    · rintro (⟨pq, hxs, hx⟩ | ⟨pq, hxs, hx⟩)
      · exact ⟨hxs, Or.inl ⟨pq, hx⟩⟩
      · exact ⟨hxs, Or.inr ⟨pq, hx⟩⟩
  have hdisj_int : ∀ k : TriKind, Pairwise (fun pq₁ pq₂ : ℤ × ℤ ↦
      Disjoint (s ∩ triInterior (k, pq₁.1, pq₁.2)) (s ∩ triInterior (k, pq₂.1, pq₂.2))) := by
    intro k pq₁ pq₂ hne
    have hidx : (k, pq₁.1, pq₁.2) ≠ (k, pq₂.1, pq₂.2) := by
      intro h; apply hne
      exact Prod.ext (congrArg (fun z : TriIndex ↦ z.2.1) h)
        (congrArg (fun z : TriIndex ↦ z.2.2) h)
    exact (triTile_pairwiseDisjoint hidx).mono
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
  have hdisj_ud : Disjoint
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.up, pq.1, pq.2))
      (⋃ pq : ℤ × ℤ, s ∩ triInterior (.down, pq.1, pq.2)) := by
    rw [Set.disjoint_iUnion_left]
    intro pq₁
    rw [Set.disjoint_iUnion_right]
    intro pq₂
    exact (triTile_pairwiseDisjoint (by intro h; cases h)).mono
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
      (Set.inter_subset_right.trans (triInterior_subset_triTile _))
  have hm_down : MeasurableSet (⋃ pq : ℤ × ℤ, s ∩ triInterior (.down, pq.1, pq.2)) :=
    MeasurableSet.iUnion fun pq ↦ hs.inter (measurableSet_triInterior _)
  have hpre_s₀ : triMap Λ ⁻¹' s₀ =
      (⋃ pq : ℤ × ℤ, triMap Λ ⁻¹' (s ∩ triInterior (.up, pq.1, pq.2))) ∪
      (⋃ pq : ℤ × ℤ, triMap Λ ⁻¹' (s ∩ triInterior (.down, pq.1, pq.2))) := by
    rw [hs₀_decomp, Set.preimage_union, Set.preimage_iUnion, Set.preimage_iUnion]
  have hdisj_pre_ud : Disjoint
      (⋃ pq : ℤ × ℤ, triMap Λ ⁻¹' (s ∩ triInterior (.up, pq.1, pq.2)))
      (⋃ pq : ℤ × ℤ, triMap Λ ⁻¹' (s ∩ triInterior (.down, pq.1, pq.2))) := by
    simpa [Set.preimage_iUnion] using hdisj_ud.preimage (triMap Λ)
  have hm_pre_down : MeasurableSet
      (⋃ pq : ℤ × ℤ, triMap Λ ⁻¹' (s ∩ triInterior (.down, pq.1, pq.2))) :=
    MeasurableSet.iUnion fun pq ↦ hmeas_map (hs.inter (measurableSet_triInterior _))
  rw [hpre_s₀,
    lintegral_union (hAB := hdisj_pre_ud) (hB := hm_pre_down),
    lintegral_iUnion (fun pq ↦ hmeas_map (hs.inter (measurableSet_triInterior _)))
      (fun a b hab ↦ (hdisj_int .up hab).preimage (triMap Λ)),
    lintegral_iUnion (fun pq ↦ hmeas_map (hs.inter (measurableSet_triInterior _)))
      (fun a b hab ↦ (hdisj_int .down hab).preimage (triMap Λ))]
  conv_rhs =>
    rw [hs₀_decomp, lintegral_union (hAB := hdisj_ud) (hB := hm_down),
      lintegral_iUnion (fun pq ↦ hs.inter (measurableSet_triInterior _)) (hdisj_int .up),
      lintegral_iUnion (fun pq ↦ hs.inter (measurableSet_triInterior _)) (hdisj_int .down)]
  have hrhs_term : ∀ (k : TriKind) (pq : ℤ × ℤ),
      (∫⁻ x in s ∩ triInterior (k, pq.1, pq.2),
        ENNReal.ofReal (triScalarDensity (triCellStepMod3 m α) x) ∂volume) =
      ENNReal.ofReal (triCellStepMod3 m α (k, pq.1, pq.2)) *
        volume (s ∩ triInterior (k, pq.1, pq.2)) := fun k pq ↦ by
    have hcongr : Set.EqOn
        (fun x ↦ ENNReal.ofReal (triScalarDensity (triCellStepMod3 m α) x))
        (fun _ ↦ ENNReal.ofReal (triCellStepMod3 m α (k, pq.1, pq.2)))
        (s ∩ triInterior (k, pq.1, pq.2)) := fun x hx ↦ by
      dsimp only
      rw [triScalarDensity_def, ← eq_locateTri_of_mem_triTile (triInterior_subset_triTile _ hx.2)]
    rw [setLIntegral_congr_fun (hs.inter (measurableSet_triInterior _)) hcongr,
      setLIntegral_const]
  congr 1
  · refine tsum_congr fun pq ↦ ?_
    rw [hrhs_term, lintegral_triMap_preimage_interior m hα_nonneg hs (.up, pq.1, pq.2)]
  · refine tsum_congr fun pq ↦ ?_
    rw [hrhs_term, lintegral_triMap_preimage_interior m hα_nonneg hs (.down, pq.1, pq.2)]

/-- Stationary uniform Lebesgue measure invariance under `triMap (4 + 3m)` for every `m : ℤ`:
`Measure.map (triMap (4 + 3 * m)) volume = volume`. -/
theorem triMap_measure_invariant_of_mod_three (m : ℤ) :
    Measure.map (triMap (4 + 3 * (m : ℝ))) volume = volume := by
  have h1 : (fun x : ℝ × ℝ ↦ ENNReal.ofReal (triScalarDensity (fun _ ↦ 1) x)) = fun _ ↦ 1 := by
    ext x; simp [triScalarDensity_def]
  have h2 : triCellStepMod3 m (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext idx'
    rw [triCellStepMod3_def, Finset.sum_const, nsmul_eq_mul, mul_one, card_triPreimagesMod3]
    have hcard : ((Int.natAbs (4 + 3 * m) ^ 2 : ℕ) : ℝ) = (4 + 3 * (m : ℝ)) ^ 2 := by
      rw [Nat.cast_pow, ← Int.cast_natCast (Int.natAbs (4 + 3 * m)), ← Int.cast_pow, Int.natAbs_sq]
      push_cast; rfl
    rw [hcard]
    have hΛ : (4 + 3 * (m : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mod_three_ne_zero'' m)
    rw [one_div, inv_mul_cancel₀ hΛ]
  have hpush := map_withDensity_triMap_mod_three m (α := fun _ ↦ 1) (fun _ ↦ zero_le_one)
  rw [h2, h1] at hpush
  simpa [withDensity_one] using hpush

private lemma triInterior_halfspace_witness {idx : TriIndex} {x : ℝ × ℝ}
    (hx : x ∉ triInterior idx) :
    ∃ (f : ℝ × ℝ → ℝ) (s : ℝ), Continuous f ∧ (s = 1 ∨ s = -1) ∧
      0 ≤ f x ∧ (∀ z ∈ triInterior idx, f z < 0) ∧
      (∀ z : ℝ × ℝ, ∀ d : ℝ, f (z.1, z.2 + d) = f z + s * d) := by
  rcases idx with ⟨k, p, q⟩
  set c := triCenter (k, p, q)
  cases k
  · rw [mem_triInterior_up] at hx
    dsimp only at hx
    by_cases h1 : -triThirdHeight < x.2 - c.2
    · by_cases h2 : (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight
      · have h3 : 2 * triThirdHeight ≤ (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) := by
          by_contra hlt; exact hx ⟨h1, h2, not_le.mp hlt⟩
        refine ⟨fun z ↦ (z.2 - c.2) + 3 * triThirdHeight * (z.1 - c.1) - 2 * triThirdHeight,
          1, ?_, Or.inl rfl, by linarith, fun z hz ↦ ?_, fun z d ↦ by ring⟩
        · exact ((continuous_snd.sub continuous_const).add
            (continuous_const.mul (continuous_fst.sub continuous_const))).sub continuous_const
        · rw [mem_triInterior_up] at hz; dsimp only at hz; linarith [hz.2.2]
      · have h2' := not_lt.mp h2
        refine ⟨fun z ↦ (z.2 - c.2) - 3 * triThirdHeight * (z.1 - c.1) - 2 * triThirdHeight,
          1, ?_, Or.inl rfl, by linarith, fun z hz ↦ ?_, fun z d ↦ by ring⟩
        · exact ((continuous_snd.sub continuous_const).sub
            (continuous_const.mul (continuous_fst.sub continuous_const))).sub continuous_const
        · rw [mem_triInterior_up] at hz; dsimp only at hz; linarith [hz.2.1]
    · have h1' := not_lt.mp h1
      refine ⟨fun z ↦ -triThirdHeight - (z.2 - c.2),
        -1, continuous_const.sub (continuous_snd.sub continuous_const),
        Or.inr rfl, by linarith, fun z hz ↦ ?_, fun z d ↦ by ring⟩
      rw [mem_triInterior_up] at hz; dsimp only at hz; linarith [hz.1]
  · rw [mem_triInterior_down] at hx
    dsimp only at hx
    by_cases h1 : x.2 - c.2 < triThirdHeight
    · by_cases h2 : -2 * triThirdHeight < (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1)
      · have h3 : (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) ≤ -2 * triThirdHeight := by
          by_contra hlt; exact hx ⟨h1, h2, not_le.mp hlt⟩
        refine ⟨fun z ↦ -2 * triThirdHeight - ((z.2 - c.2) - 3 * triThirdHeight * (z.1 - c.1)),
          -1, ?_, Or.inr rfl, by linarith, fun z hz ↦ ?_, fun z d ↦ by ring⟩
        · exact continuous_const.sub ((continuous_snd.sub continuous_const).sub
            (continuous_const.mul (continuous_fst.sub continuous_const)))
        · rw [mem_triInterior_down] at hz; dsimp only at hz; linarith [hz.2.2]
      · have h2' := not_lt.mp h2
        refine ⟨fun z ↦ -2 * triThirdHeight - ((z.2 - c.2) + 3 * triThirdHeight * (z.1 - c.1)),
          -1, ?_, Or.inr rfl, by linarith, fun z hz ↦ ?_, fun z d ↦ by ring⟩
        · exact continuous_const.sub ((continuous_snd.sub continuous_const).add
            (continuous_const.mul (continuous_fst.sub continuous_const)))
        · rw [mem_triInterior_down] at hz; dsimp only at hz; linarith [hz.2.1]
    · have h1' := not_lt.mp h1
      refine ⟨fun z ↦ (z.2 - c.2) - triThirdHeight,
        1, (continuous_snd.sub continuous_const).sub continuous_const,
        Or.inl rfl, by linarith, fun z hz ↦ ?_, fun z d ↦ by ring⟩
      rw [mem_triInterior_down] at hz; dsimp only at hz; linarith [hz.1]

/-- Necessity and sufficiency of `Λ = 4 + 3m` (`m ∈ ℤ`) for `triMap Λ` to transform every
uniform tile-density measure into another uniform tile-density measure (`main.tex`, lines
174–177). -/
theorem triMap_preserves_uniform_measure_iff (Λ : ℝ) :
    (∀ α : TriIndex → ℝ, (∀ idx, 0 ≤ α idx) →
      ∃ β : TriIndex → ℝ, (∀ idx, 0 ≤ β idx) ∧
        Measure.map (triMap Λ)
            (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity β x))) ↔
      ∃ m : ℤ, Λ = 4 + 3 * (m : ℝ) := by
  constructor
  · intro hall
    have hΛ : Λ ≠ 0 := by
      intro hzero
      subst hzero
      let α : TriIndex → ℝ := fun k ↦ if k = (.up, 0, 0) then 1 else 0
      obtain ⟨β, _, heq⟩ := hall α (fun k ↦ by dsimp [α]; split_ifs <;> norm_num)
      let c := triCenter (.up, 0, 0)
      have hs : MeasurableSet ({c} : Set (ℝ × ℝ)) := MeasurableSet.singleton c
      have hsingle := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {c}) heq
      have hvol_c : volume ({c} : Set (ℝ × ℝ)) = 0 := by
        have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
        have hset : ({c} : Set (ℝ × ℝ)) = ({c.1} : Set ℝ) ×ˢ ({c.2} : Set ℝ) := by
          ext p; simp [Prod.ext_iff]
        rw [hset, hprod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hrhs : volume.withDensity
          (fun x ↦ ENNReal.ofReal (triScalarDensity β x)) {c} = 0 := by
        rw [withDensity_apply _ hs, setLIntegral_measure_zero _ _ hvol_c]
      have hsub : triTile (.up, 0, 0) ⊆ triMap 0 ⁻¹' {c} := fun x hx ↦ by
        have hloc : locateTri x = (.up, 0, 0) := (eq_locateTri_of_mem_triTile hx).symm
        change triMap 0 x = c
        rw [triMap_def, tileCenter2D_def, hloc, dilateFrom_def]
        ext <;> simp [c]
      have hlhs : ENNReal.ofReal triHeight ≤
          Measure.map (triMap 0)
            (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) {c} := by
        rw [Measure.map_apply (measurable_triMap 0) hs,
          withDensity_apply _ ((measurable_triMap 0) hs)]
        calc ENNReal.ofReal triHeight
            = volume (triTile (.up, 0, 0)) := (volume_triTile (.up, 0, 0)).symm
          _ = ∫⁻ _ in triTile (.up, 0, 0), (1 : ENNReal) ∂volume := (setLIntegral_const _ 1).trans
              (one_mul _) |>.symm
          _ = ∫⁻ x in triTile (.up, 0, 0),
                ENNReal.ofReal (triScalarDensity α x) ∂volume := by
              refine setLIntegral_congr_fun (measurableSet_triTile (.up, 0, 0)) fun x hx ↦ ?_
              rw [triScalarDensity_def, ← eq_locateTri_of_mem_triTile hx]
              simp [α]
          _ ≤ ∫⁻ x in triMap 0 ⁻¹' {c},
                ENNReal.ofReal (triScalarDensity α x) ∂volume := lintegral_mono_set hsub
      rw [hsingle, hrhs] at hlhs
      have hpos : (0 : ENNReal) < ENNReal.ofReal triHeight :=
        ENNReal.ofReal_pos.mpr (by rw [triHeight_def]; positivity)
      exact absurd (lt_of_lt_of_le hpos hlhs) (lt_irrefl 0)
    refine (triMap_preserves_tiling_iff Λ).mp ⟨hΛ, fun idx idx' ↦ ?_⟩
    let α : TriIndex → ℝ := fun k ↦ if k = idx then 1 else 0
    obtain ⟨β, hβ_nn, heq⟩ := hall α (fun k ↦ by dsimp [α]; split_ifs <;> norm_num)
    let A : Set (ℝ × ℝ) := triMap Λ '' triInterior idx
    have hA_eq : A = dilateFrom (triCenter idx) Λ⁻¹ ⁻¹' triInterior idx := by
      dsimp [A]
      rw [triMap_dilated_eq_dilateFrom_image, dilateFrom_image_eq_preimage _ hΛ]
    have hA_open : IsOpen A := by
      rw [hA_eq]; exact (isOpen_triInterior idx).preimage (continuous_dilateFrom _ _)
    have hid_t : ∀ t : Set (ℝ × ℝ), MeasurableSet t → t ⊆ triInterior idx' →
        ENNReal.ofReal (1 / Λ ^ 2) * volume (t ∩ A) =
          ENNReal.ofReal (β idx') * volume t := fun t ht ht_sub ↦ by
      have hcongr_lhs : ∀ x : ℝ × ℝ,
          ENNReal.ofReal (triScalarDensity α x) =
            (triTile idx).indicator (fun _ ↦ (1 : ENNReal)) x := fun x ↦ by
        rw [triScalarDensity_def]
        by_cases hx : x ∈ triTile idx
        · have hloc : locateTri x = idx := (eq_locateTri_of_mem_triTile hx).symm
          simp [α, hloc, Set.indicator_of_mem hx]
        · have hne : locateTri x ≠ idx := fun h ↦ hx (h ▸ mem_triTile_locateTri x)
          simp [α, hne, Set.indicator_of_notMem hx]
      have hlhs_eval :
          Measure.map (triMap Λ)
              (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) t =
            ENNReal.ofReal (1 / Λ ^ 2) * volume (t ∩ A) := by
        rw [Measure.map_apply (measurable_triMap Λ) ht,
          withDensity_apply _ ((measurable_triMap Λ) ht)]
        have hind :
            (∫⁻ x in triMap Λ ⁻¹' t, ENNReal.ofReal (triScalarDensity α x) ∂volume) =
              ∫⁻ x in (triMap Λ ⁻¹' t) ∩ triTile idx, (1 : ENNReal) ∂volume := by
          calc (∫⁻ x in triMap Λ ⁻¹' t, ENNReal.ofReal (triScalarDensity α x) ∂volume)
              = ∫⁻ x in triMap Λ ⁻¹' t,
                  (triTile idx).indicator (fun _ ↦ (1 : ENNReal)) x ∂volume := by
                refine setLIntegral_congr_fun ((measurable_triMap Λ) ht) fun x _ ↦ hcongr_lhs x
            _ = ∫⁻ x in (triMap Λ ⁻¹' t) ∩ triTile idx, (1 : ENNReal) ∂volume := by
                rw [setLIntegral_indicator (measurableSet_triTile idx), Set.inter_comm]
        rw [hind, setLIntegral_const, one_mul,
          ← Measure.restrict_apply ((measurable_triMap Λ) ht),
          ← Measure.map_apply (measurable_triMap Λ) ht,
          map_restrict_triMap_tile idx hΛ, smul_apply,
          Measure.restrict_apply ht, smul_eq_mul]
      have hrhs_eval :
          volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity β x)) t =
            ENNReal.ofReal (β idx') * volume t := by
        rw [withDensity_apply _ ht]
        have hcongr_rhs : Set.EqOn
            (fun x ↦ ENNReal.ofReal (triScalarDensity β x))
            (fun _ ↦ ENNReal.ofReal (β idx')) t := fun x hx ↦ by
          dsimp only
          rw [triScalarDensity_def,
            ← eq_locateTri_of_mem_triTile (triInterior_subset_triTile idx' (ht_sub hx))]
        rw [setLIntegral_congr_fun ht hcongr_rhs, setLIntegral_const]
      rw [← hlhs_eval, ← hrhs_eval, heq]
    by_cases hβ0 : β idx' = 0
    · right
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hopen : IsOpen (triInterior idx' ∩ A) := (isOpen_triInterior idx').inter hA_open
      have hvol_pos : 0 < volume (triInterior idx' ∩ A) := hopen.measure_pos volume ⟨y, hy⟩
      have hev := hid_t (triInterior idx' ∩ A) hopen.measurableSet Set.inter_subset_left
      have hinter_self : (triInterior idx' ∩ A) ∩ A = triInterior idx' ∩ A := by
        ext z; simp only [Set.mem_inter_iff]; tauto
      rw [hinter_self, hβ0, ENNReal.ofReal_zero, zero_mul] at hev
      have hc_pos : (0 : ENNReal) < ENNReal.ofReal (1 / Λ ^ 2) :=
        ENNReal.ofReal_pos.mpr (div_pos one_pos (sq_pos_of_ne_zero hΛ))
      have hmul_pos : 0 < ENNReal.ofReal (1 / Λ ^ 2) * volume (triInterior idx' ∩ A) :=
        ENNReal.mul_pos hc_pos.ne' hvol_pos.ne'
      rw [hev] at hmul_pos
      exact lt_irrefl 0 hmul_pos
    · left
      have hβ_pos : 0 < β idx' := lt_of_le_of_ne (hβ_nn idx') (Ne.symm hβ0)
      have hev := hid_t (triInterior idx' \ A)
        ((measurableSet_triInterior idx').diff hA_open.measurableSet) Set.sdiff_subset
      have hinter_empty : (triInterior idx' \ A) ∩ A = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]; tauto
      rw [hinter_empty, measure_empty, mul_zero] at hev
      have hdiff_zero : volume (triInterior idx' \ A) = 0 := by
        by_contra hne0
        have hpos : 0 < volume (triInterior idx' \ A) := pos_iff_ne_zero.mpr hne0
        have hmul_pos : 0 < ENNReal.ofReal (β idx') * volume (triInterior idx' \ A) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hβ_pos).ne' hpos.ne'
        rw [← hev] at hmul_pos
        exact lt_irrefl 0 hmul_pos
      by_contra hnot_sub
      rw [Set.not_subset] at hnot_sub
      rcases hnot_sub with ⟨x, hx_int, hx_nA⟩
      have hu_nint : dilateFrom (triCenter idx) Λ⁻¹ x ∉ triInterior idx := by
        intro hu
        have hx_inA : x ∈ A := by rw [hA_eq]; exact hu
        exact hx_nA hx_inA
      obtain ⟨f, s, hf_cont, _, hf_nn, hf_lt, hf_vert⟩ := triInterior_halfspace_witness hu_nint
      let g : ℝ × ℝ → ℝ := fun y ↦ f (dilateFrom (triCenter idx) Λ⁻¹ y)
      have hg_cont : Continuous g := hf_cont.comp (continuous_dilateFrom (triCenter idx) Λ⁻¹)
      let κ : ℝ := s * Λ⁻¹
      have hκ_ne : κ ≠ 0 := by
        refine mul_ne_zero ?_ (inv_ne_zero hΛ)
        rcases ‹s = 1 ∨ s = -1› with rfl | rfl <;> norm_num
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_triInterior idx') x hx_int
      let δ : ℝ := if 0 < κ then r / 2 else -(r / 2)
      let y : ℝ × ℝ := (x.1, x.2 + δ)
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
        have hsub : y.2 - x.2 = δ := by dsimp [y]; ring
        rw [hsub]
        have habs : |δ| = r / 2 := by
          dsimp [δ]; split_ifs <;> simp [abs_of_pos (half_pos hr_pos)]
        rw [habs, max_eq_right (half_pos hr_pos).le]
        exact half_lt_self hr_pos
      have hy_int : y ∈ triInterior idx' := hr_ball hy_ball
      have hκδ_pos : 0 < κ * δ := by
        dsimp [δ]
        split_ifs with hκp
        · exact mul_pos hκp (half_pos hr_pos)
        · have hκn : κ < 0 := lt_of_le_of_ne (not_lt.mp hκp) hκ_ne
          exact mul_pos_of_neg_of_neg hκn (neg_neg_of_pos (half_pos hr_pos))
      have hdil_y : dilateFrom (triCenter idx) Λ⁻¹ y =
          ((dilateFrom (triCenter idx) Λ⁻¹ x).1,
           (dilateFrom (triCenter idx) Λ⁻¹ x).2 + Λ⁻¹ * δ) := by
        ext
        · rw [dilateFrom_def, dilateFrom_def]
        · rw [dilateFrom_def, dilateFrom_def]; dsimp [y]; ring
      have hgy_pos : 0 < g y := by
        dsimp [g]
        rw [hdil_y, hf_vert]
        have hassoc : s * (Λ⁻¹ * δ) = κ * δ := by dsimp [κ]; ring
        linarith
      let U : Set (ℝ × ℝ) := triInterior idx' ∩ {z : ℝ × ℝ | 0 < g z}
      have hU_open : IsOpen U :=
        (isOpen_triInterior idx').inter (isOpen_lt continuous_const hg_cont)
      have hU_sub : U ⊆ triInterior idx' \ A := fun z ⟨hz1, hz2⟩ ↦ by
        refine ⟨hz1, fun hzA ↦ ?_⟩
        rw [hA_eq, Set.mem_preimage] at hzA
        exact absurd (hf_lt _ hzA) (not_lt.mpr hz2.le)
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y, hy_int, hgy_pos⟩
      have hle := (measure_mono hU_sub).trans hdiff_zero.le
      exact absurd (lt_of_lt_of_le hU_pos hle) (lt_irrefl 0)
  · rintro ⟨m, rfl⟩ α hα
    refine ⟨triCellStepMod3 m α, fun idx' ↦ ?_, map_withDensity_triMap_mod_three m hα⟩
    rw [triCellStepMod3_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun idx _ ↦ hα idx)

/-- Expanding (`1 < Λ`) specialization of `triMap_preserves_uniform_measure_iff` (`main.tex`,
lines 174–177): `triMap Λ` transforms arbitrary uniform tile-density measures into uniform
tile-density measures iff `Λ = 4 + 3m` for a natural number `m : ℕ` (`Λ ≥ 4`). -/
theorem triMap_expanding_preserves_uniform_measure_iff {Λ : ℝ} (hΛ : 1 < Λ) :
    (∀ α : TriIndex → ℝ, (∀ idx, 0 ≤ α idx) →
      ∃ β : TriIndex → ℝ, (∀ idx, 0 ≤ β idx) ∧
        Measure.map (triMap Λ)
            (volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity α x))) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (triScalarDensity β x))) ↔
      ∃ m : ℕ, Λ = 4 + 3 * (m : ℝ) := by
  rw [triMap_preserves_uniform_measure_iff Λ]
  constructor
  · rintro ⟨m, hm⟩
    have hm_nn : 0 ≤ m := by
      have : (1 : ℝ) < 4 + 3 * (m : ℝ) := hm ▸ hΛ
      have : (1 : ℤ) < 4 + 3 * m := by exact_mod_cast this
      omega
    lift m to ℕ using hm_nn
    exact ⟨m, by simpa using hm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(m : ℤ), by push_cast; rfl⟩

/-- Combined tiling and uniform-measure preservation theorem for `triMap (4 + 3m)` (`m : ℤ`):
fixes every tile center, preserves grid vertices, aligns open dilated tiles with the partition,
pushes forward uniform measure on every tile `triTile idx` to uniform density `1 / (4 + 3m)^2` on
the dilated triangle `triMap (4 + 3m) '' triInterior idx`, and preserves whole-plane Lebesgue
measure. -/
theorem triMap_preserves_tiling_and_measure_of_mod_three (m : ℤ) :
    (∀ idx : TriIndex, triMap (4 + 3 * (m : ℝ)) (triCenter idx) = triCenter idx) ∧
    (∀ idx : TriIndex, ∀ v ∈ triVertices idx,
      isTriGridVertex (dilateFrom (triCenter idx) (4 + 3 * (m : ℝ)) v)) ∧
    (∀ idx idx' : TriIndex,
      triInterior idx' ⊆ triMap (4 + 3 * (m : ℝ)) '' triInterior idx ∨
        Disjoint (triInterior idx') (triMap (4 + 3 * (m : ℝ)) '' triInterior idx)) ∧
    (∀ idx : TriIndex,
      Measure.map (triMap (4 + 3 * (m : ℝ))) (volume.restrict (triTile idx)) =
        ENNReal.ofReal (1 / (4 + 3 * (m : ℝ)) ^ 2) •
          volume.restrict (triMap (4 + 3 * (m : ℝ)) '' triInterior idx)) ∧
    Measure.map (triMap (4 + 3 * (m : ℝ))) volume = volume :=
  ⟨(triMap_dilates_vertices_of_mod_three m).1,
   (triMap_dilates_vertices_of_mod_three m).2,
   fun idx idx' ↦ triInterior_subset_or_disjoint_dilated m idx idx',
   fun idx ↦ map_restrict_triMap_tile idx (mod_three_ne_zero'' m),
   triMap_measure_invariant_of_mod_three m⟩

end Papers.arxiv_2501_00182

end
