module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13519.HorocycleDensity

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Height
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
/-!
# Dal'bo's Horocycle Orbit Classification and Geodesic Re-Entry Non-Minimality

This module completes the formalization of Sections 2.4 and 2.5 (Corollary 2.6) of Amadou Sy and
Masseye Gaye, *R\'ecurrence ou non minimalit\'e des adh\'erences des orbites irr\'eguli\`eres du
flot horocyclique de finesse infinie* (`arXiv:2512.13519`), establishing Dal'bo's classification
of horocycle orbits on `T¹(Γ \ ℍ)` for non-elementary discrete subgroups `Γ ≤ PSL(2, ℝ)` and the
non-minimality criterion for irregular orbit closures with nonempty geodesic re-entry sets.

## Main declarations

* `Papers.«arxiv-2512.13519».isDenseHorocycleOrbit_iff`: `h_ℝ(u)` is dense in `Ω_h` if and only if
  `g • ∞ ∈ Λ_h(Γ)` (Section 2.4).
* `Papers.«arxiv-2512.13519».not_isHorocycleMinimal_closure_of_nonempty_geodesicReentrySet`:
  Corollary 2.6 — if `u` has an irregular horocycle orbit and `geodesicReentrySet Γ u` is
  nonempty, then `closure (horocycleOrbit Γ u)` is not `h_ℝ`-minimal.
* `Papers.«arxiv-2512.13519».isClosedNonPeriodicHorocycleOrbit_iff`: `h_ℝ(u)` is closed and
  non-periodic if and only if `g • ∞ ∈ Λ_d(Γ)` (Section 2.4).
* `Papers.«arxiv-2512.13519».isIrregularHorocycleOrbit_iff`: `h_ℝ(u)` is irregular (neither
  closed nor dense in `Ω_h`) if and only if `g • ∞ ∈ Λ_irr(Γ)` (Section 2.4).

## Source correspondence

* `minimal-ou-recurrencearxiv---copie.tex`:
  - Section 2.4 (`lines 207–215`): `isDenseHorocycleOrbit_iff`,
    `isClosedNonPeriodicHorocycleOrbit_iff`, `isIrregularHorocycleOrbit_iff`.
  - Section 2.5, Corollary 2.6 (`\label{tunv}`, `lines 232–239`):
    `not_isHorocycleMinimal_closure_of_nonempty_geodesicReentrySet`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_apply
  upperRightHom_smul_coe upperRightHom_smul_infty mk_smul_infty_eq_infty_iff
  mk_smul_infty_eq_coe_iff)
open Matrix.SpecialLinearGroup (dilation dilation_zero dilation_add dilation_inv coe_dilation)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero geodesicLine_mul_dilation
  dilation_smul_infty exists_eq_upperRightHom_mul_dilation
  exists_coe_smul_eq_mul_add_of_smul_infty upperRightHom_smul)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519


/-! ### Geodesic Re-Entry Non-Minimality (Corollary 2.6) and Remaining Classification Cases -/

/-- Helper for Corollary 2.6: if `Γ ≤ PSL(2, ℝ)` is non-elementary and discrete, `u ∈ Ω_h`
does not have a dense horocycle orbit, and `geodesicReentrySet Γ u` is nonempty, then
`closure (horocycleOrbit Γ u)` is not `h_ℝ`-minimal. -/
theorem not_isHorocycleMinimal_closure_of_not_dense (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) {u : UnitTangentSurface Γ}
    (hu : u ∈ nonWanderingHorocycle Γ) (hnot_dense : ¬ IsDenseHorocycleOrbit Γ u)
    (hre : (geodesicReentrySet Γ u).Nonempty) :
    ¬ IsHorocycleMinimal Γ (closure (horocycleOrbit Γ u)) := by
  classical
  intro hmin
  obtain ⟨_, _, _, hdense⟩ := isHorocycleMinimal_iff_closure_horocycleOrbit_eq.mp hmin
  obtain ⟨t₀, ht₀_ne, ht₀_mem⟩ := hre
  have hshift_cl : ∀ w ∈ closure (horocycleOrbit Γ u),
      surfaceGeodesicFlow Γ t₀ w ∈ closure (horocycleOrbit Γ u) := by
    have hgeod_cont : Continuous (surfaceGeodesicFlow Γ t₀) :=
      (continuous_surfaceGeodesicFlow Γ).comp (continuous_const.prodMk continuous_id)
    have hsub : surfaceGeodesicFlow Γ t₀ '' horocycleOrbit Γ u ⊆
        horocycleOrbit Γ (surfaceGeodesicFlow Γ t₀ u) := by
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Real.exp (-t₀) * s, (surfaceGeodesicFlow_surfaceHorocycleFlow Γ t₀ s u).symm⟩
    intro w hw
    have hmem := image_closure_subset_closure_image hgeod_cont ⟨w, hw, rfl⟩
    have hcl_sub : closure (surfaceGeodesicFlow Γ t₀ '' horocycleOrbit Γ u) ⊆
        closure (horocycleOrbit Γ (surfaceGeodesicFlow Γ t₀ u)) := closure_mono hsub
    rw [hdense (surfaceGeodesicFlow Γ t₀ u) ht₀_mem] at hcl_sub
    exact hcl_sub hmem
  have hnat_mem (k : ℕ) :
      surfaceGeodesicFlow Γ ((k : ℝ) * t₀) u ∈ closure (horocycleOrbit Γ u) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, surfaceGeodesicFlow_zero]
      exact subset_closure (self_mem_horocycleOrbit Γ u)
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, surfaceGeodesicFlow_add]
      exact hshift_cl _ ih
  obtain ⟨gu, rfl⟩ := unitTangentProj_surjective Γ u
  have hneg_re : ∀ N : ℕ, ∃ γ : Γ,
      busemannCocycle (gu • (∞ : OnePoint ℝ)) ((γ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
        UpperHalfPlane.I < -(N : ℝ) := by
    intro N
    rcases lt_or_gt_of_ne ht₀_ne with ht₀_neg | ht₀_pos
    · obtain ⟨k, hk⟩ := exists_nat_gt ((N : ℝ) / (-t₀))
      have hk_pos : 0 < k := by
        by_contra hk0
        simp only [not_lt, Nat.le_zero] at hk0
        subst hk0
        simp only [Nat.cast_zero] at hk
        have : (0 : ℝ) ≤ (N : ℝ) / (-t₀) :=
          div_nonneg (Nat.cast_nonneg N) (neg_nonneg.mpr ht₀_neg.le)
        linarith
      have hkt : (k : ℝ) * t₀ < -(N : ℝ) := by
        have h1 : (N : ℝ) < (k : ℝ) * (-t₀) := (div_lt_iff₀ (neg_pos.mpr ht₀_neg)).mp hk
        linarith
      have hmem_k : unitTangentProj Γ (geodesicFlow ((k : ℝ) * t₀) gu) ∈
          closure (horocycleOrbit Γ (unitTangentProj Γ gu)) := by
        rw [← surfaceGeodesicFlow_unitTangentProj]
        exact hnat_mem k
      obtain ⟨γ, _, hbus⟩ := (mem_closure_horocycleOrbit_iff Γ rfl rfl).mp hmem_k
      have hbus' : Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I)
          atTop (𝓝 ((k : ℝ) * t₀)) := by
        rw [geodesicFlow_smul_infty, geodesicLine_geodesicFlow_zero] at hbus
        have htarget : busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I
            (geodesicLine gu ((k : ℝ) * t₀)) =
            busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0) +
              (k : ℝ) * t₀ := by
          rw [← busemannCocycle_add _ _ (geodesicLine gu 0), busemannCocycle_geodesicLine]
        rw [htarget] at hbus
        have hdiff := hbus.sub_const
          (busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0))
        simp only [add_sub_cancel_left] at hdiff
        refine hdiff.congr fun n ↦ ?_
        have hadd := busemannCocycle_add (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I (geodesicLine gu 0)
        linarith
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hbus'.eventually (Iio_mem_nhds hkt))
      exact ⟨γ n, hn n le_rfl⟩
    · have hshift_inv : ∀ w ∈ closure (horocycleOrbit Γ (unitTangentProj Γ gu)),
          surfaceGeodesicFlow Γ (-t₀) w ∈ closure (horocycleOrbit Γ (unitTangentProj Γ gu)) := by
        have hgeod_cont : Continuous (surfaceGeodesicFlow Γ (-t₀)) :=
          (continuous_surfaceGeodesicFlow Γ).comp (continuous_const.prodMk continuous_id)
        have h_u_mem : unitTangentProj Γ gu ∈
            closure (horocycleOrbit Γ (surfaceGeodesicFlow Γ t₀ (unitTangentProj Γ gu))) := by
          rw [hdense _ ht₀_mem]
          exact subset_closure (self_mem_horocycleOrbit Γ _)
        have hsub : surfaceGeodesicFlow Γ (-t₀) ''
            horocycleOrbit Γ (surfaceGeodesicFlow Γ t₀ (unitTangentProj Γ gu)) ⊆
            horocycleOrbit Γ (unitTangentProj Γ gu) := by
          rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
          refine ⟨Real.exp t₀ * s, ?_⟩
          have h1 := surfaceGeodesicFlow_surfaceHorocycleFlow Γ (-t₀) s
            (surfaceGeodesicFlow Γ t₀ (unitTangentProj Γ gu))
          rw [neg_neg, ← surfaceGeodesicFlow_add, add_neg_cancel, surfaceGeodesicFlow_zero] at h1
          exact h1.symm
        intro w hw
        rw [← hdense _ ht₀_mem] at hw
        exact closure_mono hsub (image_closure_subset_closure_image hgeod_cont ⟨w, hw, rfl⟩)
      have hneg_nat (k : ℕ) :
          surfaceGeodesicFlow Γ (-((k : ℝ) * t₀)) (unitTangentProj Γ gu) ∈
            closure (horocycleOrbit Γ (unitTangentProj Γ gu)) := by
        induction k with
        | zero => simp [subset_closure (self_mem_horocycleOrbit Γ _)]
        | succ k ih =>
          push_cast
          rw [add_mul, one_mul, neg_add, surfaceGeodesicFlow_add]
          exact hshift_inv _ ih
      obtain ⟨k, hk⟩ := exists_nat_gt ((N : ℝ) / t₀)
      have hk_pos : 0 < k := by
        by_contra hk0
        simp only [not_lt, Nat.le_zero] at hk0
        subst hk0
        simp only [Nat.cast_zero] at hk
        have : (0 : ℝ) ≤ (N : ℝ) / t₀ := div_nonneg (Nat.cast_nonneg N) ht₀_pos.le
        linarith
      have hkt : -((k : ℝ) * t₀) < -(N : ℝ) := by
        have h1 : (N : ℝ) < (k : ℝ) * t₀ := (div_lt_iff₀ ht₀_pos).mp hk
        linarith
      have hmem_k : unitTangentProj Γ (geodesicFlow (-((k : ℝ) * t₀)) gu) ∈
          closure (horocycleOrbit Γ (unitTangentProj Γ gu)) := by
        rw [← surfaceGeodesicFlow_unitTangentProj]
        exact hneg_nat k
      obtain ⟨γ, _, hbus⟩ := (mem_closure_horocycleOrbit_iff Γ rfl rfl).mp hmem_k
      have hbus' : Tendsto (fun n ↦ busemannCocycle (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I)
          atTop (𝓝 (-((k : ℝ) * t₀))) := by
        rw [geodesicFlow_smul_infty, geodesicLine_geodesicFlow_zero] at hbus
        have htarget : busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I
            (geodesicLine gu (-((k : ℝ) * t₀))) =
            busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0) +
              (-((k : ℝ) * t₀)) := by
          rw [← busemannCocycle_add _ _ (geodesicLine gu 0), busemannCocycle_geodesicLine]
        rw [htarget] at hbus
        have hdiff := hbus.sub_const
          (busemannCocycle (gu • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gu 0))
        simp only [add_sub_cancel_left] at hdiff
        refine hdiff.congr fun n ↦ ?_
        have hadd := busemannCocycle_add (gu • (∞ : OnePoint ℝ))
          ((γ n : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I (geodesicLine gu 0)
        linarith
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hbus'.eventually (Iio_mem_nhds hkt))
      exact ⟨γ n, hn n le_rfl⟩
  choose γ hγ_lt using hneg_re
  have h_im_top : Tendsto
      (fun N : ℕ ↦ (gu⁻¹ • ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_gt (max (B - Real.log ((gu⁻¹ • UpperHalfPlane.I).im)) 1)
    refine eventually_atTop.mpr ⟨M, fun N hNM ↦ ?_⟩
    have hlt := hγ_lt N
    have hsmul : busemannCocycle (gu • (∞ : OnePoint ℝ))
        ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I =
        Real.log ((gu⁻¹ • UpperHalfPlane.I).im) -
          Real.log ((gu⁻¹ • ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im) := by
      have h1 : busemannCocycle (gu • (∞ : OnePoint ℝ))
          (gu • (gu⁻¹ • ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)))
          (gu • (gu⁻¹ • UpperHalfPlane.I)) =
          busemannCocycle ∞ (gu⁻¹ • ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I))
            (gu⁻¹ • UpperHalfPlane.I) :=
        busemannCocycle_smul gu ∞ _ _
      rw [smul_inv_smul, smul_inv_smul, busemannCocycle_infty] at h1
      rw [h1, Real.log_div (gu⁻¹ • UpperHalfPlane.I).im_pos.ne'
        (gu⁻¹ • ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im_pos.ne']
    rw [hsmul] at hlt
    have hlog_gt : (N : ℝ) + Real.log ((gu⁻¹ • UpperHalfPlane.I).im) <
        Real.log ((gu⁻¹ • ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im) := by
      linarith
    have hexp_lt := Real.exp_lt_exp.mpr hlog_gt
    rw [Real.exp_log (gu⁻¹ • ((γ N : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im_pos] at hexp_lt
    have hNM' : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNM
    have hN_gt_B : B < (N : ℝ) + Real.log ((gu⁻¹ • UpperHalfPlane.I).im) := by
      have h1 := lt_of_le_of_lt (le_max_left _ 1) hM
      linarith
    have hN_le_exp : (N : ℝ) + Real.log ((gu⁻¹ • UpperHalfPlane.I).im) ≤
        Real.exp ((N : ℝ) + Real.log ((gu⁻¹ • UpperHalfPlane.I).im)) := by
      linarith [Real.add_one_le_exp ((N : ℝ) + Real.log ((gu⁻¹ • UpperHalfPlane.I).im))]
    linarith
  have h_horo : gu • (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ := by
    refine ⟨(mem_nonWanderingHorocycle_iff Γ gu).mp hu, fun O hO ↦ ?_⟩
    obtain ⟨g', hg', R, hR, rfl⟩ := (isOpenHoroballAt_def _ _).mp hO
    have hfix : (gu⁻¹ * g') • (∞ : OnePoint ℝ) = ∞ := by
      rw [mul_smul, hg', inv_smul_smul]
    obtain ⟨μ, hμ, _, hc⟩ := exists_coe_smul_eq_mul_add_of_smul_infty hfix
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h_im_top.eventually (eventually_gt_atTop (μ * R)))
    let f : ℕ → ℍ := fun k ↦ ((γ (k + M) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
    have hf_mem (k : ℕ) : f k ∈ (g' • horoballAtInfty R) ∩
        Set.range (fun α : Γ ↦ (α : PSL(2, ℝ)) • UpperHalfPlane.I) := by
      refine ⟨?_, ⟨(γ (k + M))⁻¹, rfl⟩⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, mem_horoballAtInfty_iff]
      have hw_im : (gu⁻¹ • f k).im = μ * (g'⁻¹ • f k).im := by
        have h1 := congrArg Complex.im (hc (g'⁻¹ • f k))
        rw [← mul_smul, mul_inv_cancel_right] at h1
        simpa using h1
      have hgt := hM (k + M) (Nat.le_add_left M k)
      rw [hw_im] at hgt
      exact (mul_lt_mul_iff_right₀ hμ).mp hgt
    have hf_inf : (Set.range f).Infinite := by
      intro hfin
      have hbdd : BddAbove ((fun z : ℍ ↦ (gu⁻¹ • z).im) '' Set.range f) :=
        (hfin.image _).bddAbove
      obtain ⟨C, hC⟩ := hbdd
      obtain ⟨k, hk⟩ := eventually_atTop.mp (h_im_top.eventually (eventually_gt_atTop C))
      exact not_lt.mpr (hC ⟨f k, ⟨k, rfl⟩, rfl⟩) (hk (k + M) (Nat.le_add_right k M))
    exact hf_inf.mono (Set.range_subset_iff.mpr hf_mem)
  exact hnot_dense ((isDenseHorocycleOrbit_iff Γ hne gu).mpr h_horo)

/-- **Non-minimality for irregular orbits with nonempty geodesic re-entry set (Corollary 2.6)**:
if `Γ ≤ PSL(2, ℝ)` is non-elementary and discrete, `u` has an irregular horocycle orbit, and
`geodesicReentrySet Γ u` is nonempty, then `closure (horocycleOrbit Γ u)` is not
`h_ℝ`-minimal. -/
theorem not_isHorocycleMinimal_closure_of_nonempty_geodesicReentrySet (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) {u : UnitTangentSurface Γ}
    (hirr : IsIrregularHorocycleOrbit Γ u) (hre : (geodesicReentrySet Γ u).Nonempty) :
    ¬ IsHorocycleMinimal Γ (closure (horocycleOrbit Γ u)) :=
  not_isHorocycleMinimal_closure_of_not_dense Γ hne hirr.1 hirr.2.2 hre

/-- **Closed non-periodic horocycle orbits correspond to discrete limit points (Section 2.4)**:
for a non-elementary discrete subgroup `Γ ≤ PSL(2, ℝ)` and `u = unitTangentProj Γ g ∈ Ω_h`,
`horocycleOrbit Γ u` is closed and non-periodic if and only if `g • ∞ ∈ Λ_d(Γ)`. -/
theorem isClosedNonPeriodicHorocycleOrbit_iff (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hne : IsNonElementary Γ) {g : PSL(2, ℝ)}
    (hu : unitTangentProj Γ g ∈ nonWanderingHorocycle Γ) :
    IsClosedNonPeriodicHorocycleOrbit Γ (unitTangentProj Γ g) ↔
      g • (∞ : OnePoint ℝ) ∈ discreteLimitSet Γ := by
  classical
  have := continuousSMul_psl_onePoint
  refine ⟨fun hcl ↦ ?_, isClosedNonPeriodicHorocycleOrbit_of_mem_discreteLimitSet Γ⟩
  have hlim : g • (∞ : OnePoint ℝ) ∈ limitSet Γ :=
    (mem_nonWanderingHorocycle_iff Γ g).mp hu
  have hnot_dense : ¬ IsDenseHorocycleOrbit Γ (unitTangentProj Γ g) := by
    intro hdense
    have hcl_eq := hdense.2
    rw [hcl.1.closure_eq] at hcl_eq
    exact horocycleOrbit_ne_nonWanderingHorocycle Γ g hcl_eq
  by_contra hnot_d
  rw [mem_discreteLimitSet_iff, not_and] at hnot_d
  have hnot_all := hnot_d hlim
  push Not at hnot_all
  obtain ⟨O, hO, hO_inf⟩ := hnot_all
  have hO_inv : IsOpenHoroballAt (∞ : OnePoint ℝ) (g⁻¹ • O) := by
    have h1 : g⁻¹ • (g • (∞ : OnePoint ℝ)) = ∞ := inv_smul_smul g ∞
    rw [← h1]
    exact (isOpenHoroballAt_smul_iff g⁻¹ (g • ∞) O).mpr hO
  obtain ⟨R, hR, hO_eq⟩ := isOpenHoroballAt_infty_iff.mp hO_inv
  let S : Set ℍ := O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)
  have hS_inf : S.Infinite := hO_inf
  let emb : ℕ ↪ S := hS_inf.natEmbedding
  choose γ hγ using fun n : ℕ ↦ (emb n).2.2
  have hγ_inj : Function.Injective γ := by
    intro m n hmn
    apply emb.injective
    ext1
    rw [← hγ m, ← hγ n, hmn]
  have hγ_im (n : ℕ) : R < (g⁻¹ • ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)).im := by
    have hmem : (γ n : PSL(2, ℝ)) • UpperHalfPlane.I ∈ O := by
      have h1 : ((emb n : S) : ℍ) ∈ O := (emb n).2.1
      rwa [← hγ n] at h1
    have hmem' : g⁻¹ • ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I) ∈ g⁻¹ • O :=
      Set.smul_mem_smul_set hmem
    rwa [hO_eq, mem_horoballAtInfty_iff] at hmem'
  by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦
      (g⁻¹ • ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)).im)
  · exfalso
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨y_star, hy_mem, φ, hφ_mono, hy_lim⟩ :=
      isCompact_Icc.tendsto_subseq (x := fun n ↦
        (g⁻¹ • ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)).im) fun n ↦
        ⟨(hγ_im n).le, hB ⟨n, rfl⟩⟩
    have hy_pos : 0 < y_star := lt_of_lt_of_le hR hy_mem.1
    let α : ℕ → Γ := fun k ↦ (γ (φ k))⁻¹
    have hα_inj : Function.Injective α := fun a b hab ↦
      hφ_mono.injective (hγ_inj (inv_injective hab))
    have hα_im (k : ℕ) :
        (g⁻¹ • ((α k : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im =
          (g⁻¹ • ((γ (φ k) : PSL(2, ℝ)) • UpperHalfPlane.I)).im := by
      simp [α]
    let h_conj : ℕ → PSL(2, ℝ) := fun k ↦ g⁻¹ * (γ (φ k) : PSL(2, ℝ))
    choose M_mat hM_mat using fun k : ℕ ↦ QuotientGroup.mk_surjective (h_conj k)
    have hM_im (k : ℕ) :
        (M_mat k 1 0) ^ 2 + (M_mat k 1 1) ^ 2 =
          ((g⁻¹ • ((α k : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)).im)⁻¹ := by
      have h1 : (h_conj k) • UpperHalfPlane.I =
          g⁻¹ • ((α k : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) := by
        dsimp [h_conj, α]
        simp [mul_smul]
      have h2 : ((h_conj k) • UpperHalfPlane.I).im =
          ((M_mat k 1 0) ^ 2 + (M_mat k 1 1) ^ 2)⁻¹ := by
        rw [← hM_mat k, ← UpperHalfPlane.coe_im, UpperHalfPlane.pslMk_smul,
          UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, Complex.div_im,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, Complex.add_im,
          Complex.mul_im, add_zero, Complex.normSq_apply]
        have hdet := (M_mat k).fin_two_mul_sub_mul_eq_one
        rw [← sub_div, hdet, sq, sq, one_div, add_comm]
      rw [← h1, h2, inv_inv]
    have hcd_lim : Tendsto (fun k ↦ (M_mat k 1 0) ^ 2 + (M_mat k 1 1) ^ 2)
        atTop (𝓝 y_star⁻¹) := by
      have h1 := ((continuousAt_inv₀ hy_pos.ne').tendsto).comp hy_lim
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hM_im k, hα_im k]
    have hcd_bdd : ∀ k : ℕ,
        (M_mat k 1 0, M_mat k 1 1) ∈
          Metric.closedBall (0 : ℝ) (Real.sqrt R⁻¹ + 1) ×ˢ
            Metric.closedBall (0 : ℝ) (Real.sqrt R⁻¹ + 1) := by
      intro k
      have hsum_le : (M_mat k 1 0) ^ 2 + (M_mat k 1 1) ^ 2 ≤ R⁻¹ := by
        rw [hM_im k, hα_im k]
        exact inv_anti₀ hR (hγ_im (φ k)).le
      have hc_le : |M_mat k 1 0| ≤ Real.sqrt R⁻¹ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M_mat k 1 1)])
      have hd_le : |M_mat k 1 1| ≤ Real.sqrt R⁻¹ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (M_mat k 1 0)])
      simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨⟨c_star, d_star⟩, _, ψ, hψ_mono, hcd_sub⟩ :=
      ((isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)).tendsto_subseq hcd_bdd
    have hc_sub : Tendsto (fun j ↦ M_mat (ψ j) 1 0) atTop (𝓝 c_star) :=
      (continuous_fst.tendsto _).comp hcd_sub
    have hd_sub : Tendsto (fun j ↦ M_mat (ψ j) 1 1) atTop (𝓝 d_star) :=
      (continuous_snd.tendsto _).comp hcd_sub
    have hcd_sq : c_star ^ 2 + d_star ^ 2 = y_star⁻¹ :=
      tendsto_nhds_unique ((hc_sub.pow 2).add (hd_sub.pow 2))
        (hcd_lim.comp hψ_mono.tendsto_atTop)
    have h_conj_inv_eq (k : ℕ) : (h_conj k)⁻¹ = (((M_mat k)⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [QuotientGroup.mk_inv, hM_mat k]
    have hM_inv_10 (k : ℕ) : ((M_mat k)⁻¹ : SL(2, ℝ)) 1 0 = -M_mat k 1 0 := by simp
    have hM_inv_00 (k : ℕ) : ((M_mat k)⁻¹ : SL(2, ℝ)) 0 0 = M_mat k 1 1 := by simp
    let η_star : OnePoint ℝ :=
      if c_star = 0 then ∞ else ((d_star / (-c_star) : ℝ) : OnePoint ℝ)
    have hh_conj_lim : Tendsto (fun j ↦ (h_conj (ψ j))⁻¹ • (∞ : OnePoint ℝ)) atTop (𝓝 η_star) := by
      by_cases hc0 : c_star = 0
      · have hd_ne : d_star ≠ 0 := by
          intro hd0
          rw [hc0, hd0] at hcd_sq
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hcd_sq
          exact inv_ne_zero hy_pos.ne' hcd_sq.symm
        simp only [η_star, hc0, ↓reduceIte]
        rw [tendsto_nhds]
        intro U hU hinfU
        have hU_compl_comp : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' Uᶜ) := by
          refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff
            (s := ((↑) : ℝ → OnePoint ℝ) ⁻¹' Uᶜ)).mpr ?_
          have himg : ((↑) : ℝ → OnePoint ℝ) '' (((↑) : ℝ → OnePoint ℝ) ⁻¹' Uᶜ) = Uᶜ := by
            ext p
            induction p using OnePoint.rec with
            | infty => simp [hinfU]
            | coe x => simp
          rw [himg]
          exact hU.isClosed_compl.isCompact
        obtain ⟨R₀, hR₀⟩ := hU_compl_comp.isBounded.subset_closedBall (0 : ℝ)
        let R₁ := max R₀ 1
        have hR₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
        have hd_abs : Tendsto (fun j ↦ |M_mat (ψ j) 1 1|) atTop (𝓝 |d_star|) :=
          continuous_abs.continuousAt.tendsto.comp hd_sub
        have hc_abs : Tendsto (fun j ↦ |M_mat (ψ j) 1 0|) atTop (𝓝 0) := by
          simpa [Function.comp_def, hc0] using continuous_abs.continuousAt.tendsto.comp hc_sub
        filter_upwards [hd_abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hd_ne))),
          hc_abs.eventually
            (Iio_mem_nhds (by positivity : (0 : ℝ) < (|d_star| / 2) / R₁))] with j hdj hcj
        by_contra hnotU
        rcases eq_or_ne (M_mat (ψ j) 1 0) 0 with hcj0 | hcjne
        · have hfix : (h_conj (ψ j))⁻¹ • (∞ : OnePoint ℝ) = ∞ := by
            rw [h_conj_inv_eq (ψ j)]
            exact (mk_smul_infty_eq_infty_iff ((M_mat (ψ j))⁻¹)).mpr (by simp [hM_inv_10, hcj0])
          exact hnotU (show (h_conj (ψ j))⁻¹ • (∞ : OnePoint ℝ) ∈ U by rw [hfix]; exact hinfU)
        · have h10ne : ((M_mat (ψ j))⁻¹ : SL(2, ℝ)) 1 0 ≠ 0 := by
            rw [hM_inv_10]
            exact neg_ne_zero.mpr hcjne
          have hval : (h_conj (ψ j))⁻¹ • (∞ : OnePoint ℝ) =
              ((M_mat (ψ j) 1 1 / (-M_mat (ψ j) 1 0) : ℝ) : OnePoint ℝ) := by
            rw [h_conj_inv_eq (ψ j)]
            have h1 := (mk_smul_infty_eq_coe_iff (A := (M_mat (ψ j))⁻¹)).mpr
              ⟨h10ne, (div_mul_cancel₀ _ h10ne).symm⟩
            simpa [hM_inv_00, hM_inv_10] using h1
          change (h_conj (ψ j))⁻¹ • (∞ : OnePoint ℝ) ∉ U at hnotU
          rw [hval] at hnotU
          have hball := Metric.mem_closedBall.mp (hR₀ hnotU)
          rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_neg] at hball
          have h11_le : |M_mat (ψ j) 1 1| ≤ R₁ * |M_mat (ψ j) 1 0| :=
            (div_le_iff₀ (abs_pos.mpr hcjne)).mp (hball.trans (le_max_left R₀ 1))
          have hmul_lt : R₁ * |M_mat (ψ j) 1 0| < |d_star| / 2 := by
            have := (mul_lt_mul_iff_left₀ hR₁).mpr hcj
            have hcancel : R₁ * ((|d_star| / 2) / R₁) = |d_star| / 2 :=
              mul_div_cancel₀ _ hR₁.ne'
            linarith
          linarith
      · simp only [η_star, hc0, ↓reduceIte]
        have hnegc : Tendsto (fun j ↦ -M_mat (ψ j) 1 0) atTop (𝓝 (-c_star)) := hc_sub.neg
        have hdiv : Tendsto (fun j ↦ M_mat (ψ j) 1 1 / (-M_mat (ψ j) 1 0))
            atTop (𝓝 (d_star / (-c_star))) :=
          hd_sub.div hnegc (neg_ne_zero.mpr hc0)
        have hcoe_div := (OnePoint.continuous_coe.tendsto _).comp hdiv
        have hne_ev : ∀ᶠ j in atTop, M_mat (ψ j) 1 0 ≠ 0 :=
          hc_sub.eventually_ne hc0
        refine hcoe_div.congr' ?_
        filter_upwards [hne_ev] with j hcjne
        have h10ne : ((M_mat (ψ j))⁻¹ : SL(2, ℝ)) 1 0 ≠ 0 := by
          rw [hM_inv_10]
          exact neg_ne_zero.mpr hcjne
        dsimp only [Function.comp_apply]
        rw [h_conj_inv_eq (ψ j)]
        have h1 := (mk_smul_infty_eq_coe_iff (A := (M_mat (ψ j))⁻¹)).mpr
          ⟨h10ne, (div_mul_cancel₀ _ h10ne).symm⟩
        simpa [hM_inv_00, hM_inv_10] using h1.symm
    have hα_inf : Tendsto (fun j ↦ (α (ψ j) : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))
        atTop (𝓝 η_star) := by
      refine hh_conj_lim.congr fun j ↦ ?_
      dsimp only [h_conj, α]
      rw [Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_smul]
    let L : ℝ := -Real.log y_star
    have hα_bus : Tendsto (fun j ↦ busemannCocycle (g • (∞ : OnePoint ℝ))
        ((α (ψ j) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine g 0)) atTop (𝓝 L) := by
      have hlog :=
        ((Real.continuousOn_log.continuousAt (compl_singleton_mem_nhds hy_pos.ne')).tendsto.comp
          (hy_lim.comp hψ_mono.tendsto_atTop)).neg
      refine hlog.congr fun j ↦ ?_
      dsimp only [Function.comp_apply]
      have h1 : geodesicLine g 0 = g • UpperHalfPlane.I := geodesicLine_zero g
      have h3 : busemannCocycle (g • (∞ : OnePoint ℝ))
          ((α (ψ j) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (g • UpperHalfPlane.I) =
          busemannCocycle ∞ (g⁻¹ • ((α (ψ j) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I))
            UpperHalfPlane.I := by
        simpa [smul_inv_smul] using busemannCocycle_smul g ∞
          (g⁻¹ • ((α (ψ j) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)) UpperHalfPlane.I
      rw [h1, h3, busemannCocycle_infty, UpperHalfPlane.I_im, one_div, Real.log_inv,
        ← hα_im (ψ j)]
    have hex_σ : ∃ σ : PSL(2, ℝ), σ • (∞ : OnePoint ℝ) = η_star := by
      induction η_star using OnePoint.rec with
      | infty => exact ⟨1, one_smul _ _⟩
      | coe x =>
        refine ⟨upperRightHom x * TauCeti.pslS, ?_⟩
        rw [mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty, upperRightHom_smul_coe, zero_add]
    obtain ⟨σ, hσ_inf⟩ := hex_σ
    let t_gv : ℝ := L - busemannCocycle η_star UpperHalfPlane.I (geodesicLine σ 0)
    let gv : PSL(2, ℝ) := σ * ((dilation t_gv : SL(2, ℝ)) : PSL(2, ℝ))
    have hgv_inf : gv • (∞ : OnePoint ℝ) = η_star := by
      rw [mul_smul, dilation_smul_infty, hσ_inf]
    have hgv_bus : busemannCocycle (gv • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine gv 0) =
        L := by
      have h1 : geodesicLine gv 0 = geodesicLine σ t_gv := by
        dsimp [gv]
        rw [geodesicLine_mul_dilation, add_zero]
      rw [hgv_inf, h1, ← hσ_inf, ← busemannCocycle_add _ _ (geodesicLine σ 0),
        busemannCocycle_geodesicLine]
      dsimp [t_gv]
      rw [hσ_inf]
      ring
    have hgv_cl : unitTangentProj Γ gv ∈ closure (horocycleOrbit Γ (unitTangentProj Γ g)) := by
      rw [mem_closure_horocycleOrbit_iff Γ rfl rfl]
      exact ⟨fun j ↦ α (ψ j), hgv_inf ▸ hα_inf, hgv_bus ▸ hα_bus⟩
    rw [hcl.1.closure_eq] at hgv_cl
    obtain ⟨s₀, hs₀⟩ := hgv_cl
    dsimp only at hs₀
    rw [surfaceHorocycleFlow_unitTangentProj, unitTangentProj_eq_iff, horocycleFlow_def] at hs₀
    obtain ⟨γ₀, hγ₀⟩ := hs₀
    have hγ₀_inf : (γ₀ : PSL(2, ℝ)) • η_star = g • (∞ : OnePoint ℝ) := by
      have h1 := congrArg (fun k : PSL(2, ℝ) ↦ k • (∞ : OnePoint ℝ)) hγ₀
      rw [mul_smul, hgv_inf, mul_smul, upperRightHom_smul_infty] at h1
      exact h1
    let t₀ : ℝ := L - busemannCocycle (g • (∞ : OnePoint ℝ))
      ((γ₀ : PSL(2, ℝ)) • UpperHalfPlane.I) (geodesicLine g 0)
    let β_seq : ℕ → Γ := fun j ↦ γ₀ * α (ψ j)
    have hβ_inj : Function.Injective β_seq := fun a b hab ↦
      hψ_mono.injective (hα_inj (mul_left_cancel hab))
    have hβ_inf : Tendsto (fun j ↦ (β_seq j : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))
        atTop (𝓝 ((geodesicFlow t₀ g) • (∞ : OnePoint ℝ))) := by
      have h1 := ((continuous_const_smul (γ₀ : PSL(2, ℝ))).tendsto η_star).comp hα_inf
      have hlim_eq : (γ₀ : PSL(2, ℝ)) • η_star = (geodesicFlow t₀ g) • (∞ : OnePoint ℝ) := by
        rw [hγ₀_inf, geodesicFlow_smul_infty]
      rw [hlim_eq] at h1
      refine h1.congr fun j ↦ ?_
      dsimp only [Function.comp_apply, β_seq]
      simp [mul_smul]
    have hβ_bus : Tendsto (fun j ↦ busemannCocycle (g • (∞ : OnePoint ℝ))
        ((β_seq j : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine g 0))
        atTop (𝓝 (busemannCocycle ((geodesicFlow t₀ g) • (∞ : OnePoint ℝ))
          UpperHalfPlane.I (geodesicLine (geodesicFlow t₀ g) 0))) := by
      have hterm (j : ℕ) :
          busemannCocycle (g • (∞ : OnePoint ℝ))
            ((β_seq j : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine g 0) =
          busemannCocycle ((α (ψ j) : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))
            ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I +
          busemannCocycle (g • (∞ : OnePoint ℝ))
            ((α (ψ j) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine g 0) := by
        have hadd := busemannCocycle_add (g • (∞ : OnePoint ℝ))
          ((β_seq j : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
          ((α (ψ j) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) (geodesicLine g 0)
        have hsmul := busemannCocycle_smul (α (ψ j) : PSL(2, ℝ))
          (g • (∞ : OnePoint ℝ))
          ((β_seq j : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
          ((α (ψ j) : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I)
        have hpt1 : (α (ψ j) : PSL(2, ℝ)) • ((β_seq j : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) =
            (γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I := by
          dsimp [β_seq]
          simp [mul_smul]
        rw [hpt1, smul_inv_smul] at hsmul
        linarith
      have hfirst :
          Tendsto (fun j ↦ busemannCocycle ((α (ψ j) : PSL(2, ℝ)) • (g • (∞ : OnePoint ℝ)))
            ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I) atTop
          (𝓝 (-busemannCocycle (g • (∞ : OnePoint ℝ))
            ((γ₀ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I)) := by
        have h1 := ((continuous_busemannCocycle_left
          ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I).tendsto
          η_star).comp hα_inf
        have heq : busemannCocycle η_star
            ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I =
            -busemannCocycle (g • (∞ : OnePoint ℝ))
              ((γ₀ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I := by
          have h2 := busemannCocycle_smul (γ₀ : PSL(2, ℝ))
            η_star ((γ₀ : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I
          rw [hγ₀_inf, smul_inv_smul,
            busemannCocycle_symm (g • (∞ : OnePoint ℝ)) UpperHalfPlane.I
              ((γ₀ : PSL(2, ℝ)) • UpperHalfPlane.I)] at h2
          exact h2.symm
        rwa [heq] at h1
      have htarget : busemannCocycle ((geodesicFlow t₀ g) • (∞ : OnePoint ℝ))
          UpperHalfPlane.I (geodesicLine (geodesicFlow t₀ g) 0) =
          -busemannCocycle (g • (∞ : OnePoint ℝ))
            ((γ₀ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I + L := by
        rw [geodesicFlow_smul_infty, geodesicLine_geodesicFlow_zero,
          ← busemannCocycle_add _ _ (geodesicLine g 0), busemannCocycle_geodesicLine]
        have hcoc := busemannCocycle_add (g • (∞ : OnePoint ℝ))
          ((γ₀ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I (geodesicLine g 0)
        dsimp [t₀]
        linarith
      rw [htarget]
      exact (hfirst.add hα_bus).congr fun j ↦ (hterm j).symm
    by_cases ht₀ : t₀ = 0
    · rw [ht₀, geodesicFlow_zero] at hβ_inf hβ_bus
      obtain ⟨s_seq, hs_lim⟩ := exists_horocycleFlow_mul_tendsto Γ g g β_seq hβ_inf hβ_bus
      have hrec : IsRecurrentHorocycleOrbit Γ (unitTangentProj Γ g) := by
        refine ⟨s_seq, ?_, ?_⟩
        · rw [tendsto_atTop]
          intro B
          by_contra hnot
          have hfreq : ∃ᶠ j in atTop, |s_seq j| ≤ B := by
            by_contra hnf
            rw [Filter.not_frequently] at hnf
            exact hnot (hnf.mono fun j hj ↦ (not_le.mp hj).le)
          obtain ⟨τ, hτ_mono, hτ_le⟩ := extraction_of_frequently_atTop hfreq
          have hb_nonneg : 0 ≤ B := le_trans (abs_nonneg _) (hτ_le 0)
          obtain ⟨s_lim, _, ρ, hρ_mono, hs_sub⟩ :=
            isCompact_Icc.tendsto_subseq (x := fun m ↦ s_seq (τ m)) fun m ↦
              abs_le.mp (hτ_le m)
          have hhoro_cont : Continuous (fun s : ℝ ↦ horocycleFlow s g) :=
            continuous_horocycleFlow.comp (continuous_id.prodMk continuous_const)
          have hhoro_lim : Tendsto (fun k ↦ horocycleFlow (s_seq (τ (ρ k))) g)
              atTop (𝓝 (horocycleFlow s_lim g)) :=
            (hhoro_cont.tendsto s_lim).comp hs_sub
          have hprod_sub := hs_lim.comp (hτ_mono.comp hρ_mono).tendsto_atTop
          let g_lim : PSL(2, ℝ) := g * (horocycleFlow s_lim g)⁻¹
          have hβ_psl : Tendsto (fun k ↦ (β_seq (τ (ρ k)) : PSL(2, ℝ)))
              atTop (𝓝 g_lim) := by
            have h1 := hprod_sub.mul (continuous_inv.tendsto _ |>.comp hhoro_lim)
            refine h1.congr fun k ↦ ?_
            dsimp only [Function.comp_apply]
            rw [mul_inv_cancel_right]
          have hratio_psl : Tendsto
              (fun k ↦ (((β_seq (τ (ρ (k + 1))))⁻¹ * β_seq (τ (ρ k)) : Γ) : PSL(2, ℝ)))
              atTop (𝓝 1) := by
            have h1 := ((continuous_inv.tendsto g_lim).comp
              (hβ_psl.comp (tendsto_add_atTop_nat 1))).mul hβ_psl
            rw [inv_mul_cancel] at h1
            refine h1.congr fun k ↦ ?_
            simp [Subgroup.coe_mul]
          have hratio_sub : Tendsto
              (fun k ↦ (β_seq (τ (ρ (k + 1))))⁻¹ * β_seq (τ (ρ k)))
              atTop (𝓝 (1 : Γ)) :=
            tendsto_subtype_rng.mpr hratio_psl
          obtain ⟨K, hK⟩ := eventually_atTop.mp
            (hratio_sub.eventually (isOpen_discrete _ |>.mem_nhds rfl))
          have h1 := inv_mul_eq_one.mp (hK K le_rfl).symm
          have heq_idx := (hτ_mono.comp hρ_mono).injective (hβ_inj h1)
          omega
        · have hproj := ((continuous_unitTangentProj Γ).tendsto g).comp hs_lim
          refine hproj.congr fun j ↦ ?_
          dsimp only [Function.comp_apply]
          rw [unitTangentProj_smul, surfaceHorocycleFlow_unitTangentProj]
      exact not_isRecurrentHorocycleOrbit_of_isClosedNonPeriodic Γ hcl hrec
    · have hβ_bus_I : Tendsto (fun j ↦ busemannCocycle (g • (∞ : OnePoint ℝ))
          ((β_seq j : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I) atTop (𝓝 t₀) := by
        rw [geodesicFlow_smul_infty, geodesicLine_geodesicFlow_zero] at hβ_bus
        have htarget : busemannCocycle (g • (∞ : OnePoint ℝ)) UpperHalfPlane.I
            (geodesicLine g t₀) =
            busemannCocycle (g • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine g 0) + t₀ := by
          rw [← busemannCocycle_add _ _ (geodesicLine g 0), busemannCocycle_geodesicLine]
        rw [htarget] at hβ_bus
        have hdiff := hβ_bus.sub_const
          (busemannCocycle (g • (∞ : OnePoint ℝ)) UpperHalfPlane.I (geodesicLine g 0))
        simp only [add_sub_cancel_left] at hdiff
        refine hdiff.congr fun j ↦ ?_
        have hadd := busemannCocycle_add (g • (∞ : OnePoint ℝ))
          ((β_seq j : PSL(2, ℝ))⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I (geodesicLine g 0)
        linarith
      have ht₀_re : t₀ ∈ geodesicReentrySet Γ (unitTangentProj Γ g) :=
        (mem_geodesicReentrySet_iff Γ rfl t₀).mpr
          ⟨ht₀, 1, β_seq, by simpa using hβ_inf, by simpa using hβ_bus_I⟩
      have hmin : IsHorocycleMinimal Γ (closure (horocycleOrbit Γ (unitTangentProj Γ g))) := by
        rw [hcl.1.closure_eq]
        exact isHorocycleMinimal_of_isClosed_horocycleOrbit hcl.1
      exact not_isHorocycleMinimal_closure_of_not_dense Γ hne hu hnot_dense ⟨t₀, ht₀_re⟩ hmin
  · exfalso
    have hhoro_lim : g • (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ := by
      refine ⟨hlim, fun O' hO' ↦ ?_⟩
      have hO'_inv : IsOpenHoroballAt (∞ : OnePoint ℝ) (g⁻¹ • O') := by
        have h1 : g⁻¹ • (g • (∞ : OnePoint ℝ)) = ∞ := inv_smul_smul g ∞
        rw [← h1]
        exact (isOpenHoroballAt_smul_iff g⁻¹ (g • ∞) O').mpr hO'
      obtain ⟨R', hR', hO'_eq⟩ := isOpenHoroballAt_infty_iff.mp hO'_inv
      have hex_idx : ∀ k : ℕ, ∃ n : ℕ,
          max R' (k : ℝ) < (g⁻¹ • ((γ n : PSL(2, ℝ)) • UpperHalfPlane.I)).im := by
        intro k
        by_contra hnot
        push Not at hnot
        exact hbdd ⟨max R' (k : ℝ), by rintro _ ⟨n, rfl⟩; exact hnot n⟩
      choose idx hidx using hex_idx
      let f : ℕ → ℍ := fun k ↦ (γ (idx k) : PSL(2, ℝ)) • UpperHalfPlane.I
      have hf_mem (k : ℕ) : f k ∈ O' ∩
          Set.range (fun α : Γ ↦ (α : PSL(2, ℝ)) • UpperHalfPlane.I) := by
        refine ⟨?_, ⟨γ (idx k), rfl⟩⟩
        have hmem : g⁻¹ • f k ∈ g⁻¹ • O' := by
          rw [hO'_eq, mem_horoballAtInfty_iff]
          exact lt_of_le_of_lt (le_max_left R' (k : ℝ)) (hidx k)
        exact Set.smul_mem_smul_set_iff.mp hmem
      have hf_inf : (Set.range f).Infinite := by
        intro hfin
        obtain ⟨C, hC⟩ := ((hfin.image (fun z : ℍ ↦ (g⁻¹ • z).im))).bddAbove
        obtain ⟨k, hk⟩ := exists_nat_gt C
        have hle := hC ⟨f k, ⟨k, rfl⟩, rfl⟩
        have hgt := lt_of_le_of_lt (le_max_right R' (k : ℝ)) (hidx k)
        linarith
      exact hf_inf.mono (Set.range_subset_iff.mpr hf_mem)
    exact hnot_dense ((isDenseHorocycleOrbit_iff Γ hne g).mpr hhoro_lim)

/-- **Irregular horocycle orbits correspond to irregular limit points (Section 2.4)**: for a
non-elementary discrete subgroup `Γ ≤ PSL(2, ℝ)` and `g : PSL(2, ℝ)`,
`horocycleOrbit Γ (unitTangentProj Γ g)` is irregular (neither closed nor dense in `Ω_h`) if and
only if `g • ∞ ∈ Λ_irr(Γ)`. -/
theorem isIrregularHorocycleOrbit_iff (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (hne : IsNonElementary Γ) (g : PSL(2, ℝ)) :
    IsIrregularHorocycleOrbit Γ (unitTangentProj Γ g) ↔
      g • (∞ : OnePoint ℝ) ∈ irregularLimitSet Γ := by
  rw [isIrregularHorocycleOrbit_def, mem_nonWanderingHorocycle_iff, mem_irregularLimitSet_iff,
    isDenseHorocycleOrbit_iff Γ hne g]
  refine ⟨fun ⟨hlim, hnot_cl, hnot_h⟩ ↦ ⟨hlim, hnot_h, fun hd ↦ hnot_cl
    (isClosedNonPeriodicHorocycleOrbit_of_mem_discreteLimitSet Γ hd).1, fun hp ↦
    hnot_cl (isClosed_horocycleOrbit_of_isPeriodic ((isPeriodicHorocycleOrbit_iff Γ g).mpr hp))⟩,
    fun ⟨hlim, hnot_h, hnot_d, hnot_p⟩ ↦ ⟨hlim, fun hcl ↦ ?_, hnot_h⟩⟩
  exact hnot_d ((isClosedNonPeriodicHorocycleOrbit_iff Γ hne
    ((mem_nonWanderingHorocycle_iff Γ g).mpr hlim)).mp ⟨hcl, fun hper ↦
      hnot_p ((isPeriodicHorocycleOrbit_iff Γ g).mp hper)⟩)

end Papers.arxiv_2512_13519
