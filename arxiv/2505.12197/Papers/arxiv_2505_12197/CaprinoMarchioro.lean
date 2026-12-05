module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Marco Marin, Emeric Roulley,
   "Filamentation near monotone zonal vortex caps", arXiv:2505.12197,
   https://arxiv.org/abs/2505.12197. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12197/README.md.
-/

public import Papers.arxiv_2505_12197.BiotSavart

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Caprino–Marchioro `L¹`-Stability of Monotone Zonal Profiles

Unconditional proof of Theorem 1.2 (`\label{thm stab CM}`, Caprino–Marchioro 1988, Thm. 1.1):
nonlinear `L¹`-Lyapunov stability of monotone zonal profiles in `L^p(𝕊²)` (`p > 2`) for general
Lagrangian `BarotropicSolution`s on the rotating unit sphere, together with its specialization to
monotone zonal vortex caps (`zonalVortexCap_isL1LyapunovStable`).

## Main declarations

* `Papers.arxiv_2505_12197.sq_measure_le_integral_abs_coordThree_sub`: quadratic lower bound
  `σ(E)² / (16π) ≤ ∫_E |x₃ - z₀| dσ` for any measurable set `E ⊆ 𝕊²` and `z₀ ∈ ℝ`.
* `Papers.arxiv_2505_12197.caprino_marchioro_l1_stability_absVort`: `L¹`-Lyapunov stability
  for absolute vorticity `ζ(t, ·)` near any monotone zonal profile `x ↦ f(x₃)` in `L^p(𝕊²)`
  (`p > 2`).
* `Papers.arxiv_2505_12197.caprino_marchioro_l1_stability`: Theorem 1.2,
  `L¹`-Lyapunov stability for relative vorticity `ω(t, ·) = ζ(t, ·) + 2γ x₃`.
* `Papers.arxiv_2505_12197.zonalVortexCap_exists_monotone_coordThree`: representation of a
  monotone zonal vortex cap profile as `x ↦ f(x₃)` for a bounded measurable monotone `f : ℝ → ℝ`.
* `Papers.arxiv_2505_12197.zonalVortexCap_l1_stability_barotropic`,
  `Papers.arxiv_2505_12197.zonalVortexCap_isL1LyapunovStable`: `L¹`-Lyapunov stability of
  monotone zonal vortex caps for `BarotropicSolution` and `VortexCapSolution`.
* `Papers.arxiv_2505_12197.BarotropicSolution.toRotatingFrame`,
  `Papers.arxiv_2505_12197.BarotropicSolution.toRotatingFrame_zonal_l1_eq`,
  `Papers.arxiv_2505_12197.exists_strictMono_relVort_not_monotone_absVort`: exact rotating-frame
  conjugacy, zonal `L¹`-distance invariance, and a witness separating relative vs. absolute
  vorticity monotonicity.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology InnerProductSpace

/-! ### 1. Band-Measure Quadratic Lower Bound on `𝕊²` -/

private lemma abs_coordThree_le_one (x : UnitSphere2) :
    |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
  have h := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)
  rw [Real.norm_eq_abs] at h
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  linarith

private lemma coordThree_mem_Icc (x : UnitSphere2) :
    (x : EuclideanSpace ℝ (Fin 3)) 2 ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_coordThree_le_one x)

private lemma sphereSurfaceMeasure_strip_le (z₀ r : ℝ) :
    sphereSurfaceMeasure {x : UnitSphere2 | |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| < r} ≤
      ENNReal.ofReal (4 * Real.pi * r) := by
  have hmeas_eval : Measurable (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) := by
    fun_prop
  have hpre :
      {x : UnitSphere2 | |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| < r} =
        (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹'
          Set.Ioo (z₀ - r) (z₀ + r) := by
    ext x
    change |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| < r ↔ _
    rw [Set.mem_preimage, Set.mem_Ioo, abs_sub_lt_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, ← Measure.map_apply hmeas_eval measurableSet_Ioo,
    map_coordThree_sphereSurfaceMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo]
  calc
    ENNReal.ofReal (2 * Real.pi) * volume (Set.Ioo (z₀ - r) (z₀ + r) ∩ Set.Ioo (-1 : ℝ) 1)
      ≤ ENNReal.ofReal (2 * Real.pi) * volume (Set.Ioo (z₀ - r) (z₀ + r)) :=
        mul_le_mul_of_nonneg_left (measure_mono (μ := volume) Set.inter_subset_left) zero_le
    _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((z₀ + r) - (z₀ - r)) := by
        rw [Real.volume_Ioo]
    _ = ENNReal.ofReal (4 * Real.pi * r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Quadratic band-measure lower bound `σ(E)² / (16π) ≤ ∫_E |x₃ - z₀| dσ(x)` for any measurable
set `E ⊆ UnitSphere2` and any horizontal level `z₀ : ℝ`. -/
theorem sq_measure_le_integral_abs_coordThree_sub {E : Set UnitSphere2} (hE : MeasurableSet E)
    (z₀ : ℝ) :
    ((sphereSurfaceMeasure E).toReal) ^ 2 / (16 * Real.pi) ≤
      ∫ x in E, |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| ∂sphereSurfaceMeasure := by
  set μE : ℝ := (sphereSurfaceMeasure E).toReal
  set r : ℝ := μE / (8 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_nonneg : 0 ≤ r := by positivity
  by_cases hr0 : r = 0
  · have hμE0 : μE = 0 := (div_eq_zero_iff.mp hr0).resolve_right (by positivity)
    rw [hμE0]; norm_num
    exact integral_nonneg fun _ ↦ abs_nonneg _
  · let S : Set UnitSphere2 :=
      {x : UnitSphere2 | |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| < r}
    have hS : MeasurableSet S :=
      measurableSet_lt (by fun_prop : Continuous fun x : UnitSphere2 ↦
        |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀|).measurable measurable_const
    have hS_le : (sphereSurfaceMeasure S).toReal ≤ 4 * Real.pi * r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (sphereSurfaceMeasure_strip_le z₀ r)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hES_ge : μE / 2 ≤ (sphereSurfaceMeasure (E \ S)).toReal := by
      have hsub : sphereSurfaceMeasure E ≤ sphereSurfaceMeasure (E \ S) + sphereSurfaceMeasure S :=
        le_trans (measure_mono fun x hx ↦ by by_cases hxS : x ∈ S <;> tauto) (measure_union_le _ _)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsub
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
      have h4r : 4 * Real.pi * r = μE / 2 := by dsimp only [r]; field_simp [hpi.ne']; ring
      linarith
    have hint_E : IntegrableOn (fun x : UnitSphere2 ↦ |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀|)
        E sphereSurfaceMeasure :=
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hstep1 : r * (sphereSurfaceMeasure (E \ S)).toReal ≤
        ∫ x in E \ S, |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| ∂sphereSurfaceMeasure := by
      rw [← mul_comm (sphereSurfaceMeasure (E \ S)).toReal r, ← smul_eq_mul,
        ← Measure.real_def, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        (hint_E.mono_set Set.sdiff_subset) (hE.diff hS) fun _ hx ↦ not_lt.mp hx.2
    have hstep2 :
        (∫ x in E \ S, |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| ∂sphereSurfaceMeasure) ≤
          ∫ x in E, |(x : EuclideanSpace ℝ (Fin 3)) 2 - z₀| ∂sphereSurfaceMeasure :=
      setIntegral_mono_set hint_E (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    have hstep0 : μE ^ 2 / (16 * Real.pi) ≤ r * (sphereSurfaceMeasure (E \ S)).toReal := by
      have heq : μE ^ 2 / (16 * Real.pi) = r * (μE / 2) := by
        dsimp only [r]; field_simp [hpi.ne']; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hES_ge hr_nonneg
    exact le_trans hstep0 (le_trans hstep1 hstep2)

/-! ### 2. Single-Level Rearrangement Inequality for Monotone Zonal Profiles -/

private lemma abs_sub_measure_toReal_le_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (U V : Set α) :
    |(μ U).toReal - (μ V).toReal| ≤ (μ (symmDiff U V)).toReal := by
  have hone : ∀ A B : Set α, (μ A).toReal - (μ B).toReal ≤ (μ (symmDiff A B)).toReal :=
    fun A B ↦ by
      have hm : μ A ≤ μ B + μ (symmDiff A B) :=
        le_trans (measure_mono fun x hx ↦ by
          by_cases h : x ∈ B
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hx, h⟩)) (measure_union_le _ _)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hm
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
      linarith
  exact abs_sub_le_iff.mpr ⟨hone U V, by rw [symmDiff_comm]; exact hone V U⟩

private lemma single_level_rearrangement {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_mono : Monotone f) {g : UnitSphere2 → ℝ} (hg_meas : Measurable g) (s : ℝ) :
    ((sphereSurfaceMeasure
        (symmDiff {x : UnitSphere2 | s < f ((x : EuclideanSpace ℝ (Fin 3)) 2)}
          {x : UnitSphere2 | s < g x})).toReal) ^ 2 / (16 * Real.pi) ≤
      (∫ x : UnitSphere2,
        (x : EuclideanSpace ℝ (Fin 3)) 2 *
          ({x : UnitSphere2 | s < f ((x : EuclideanSpace ℝ (Fin 3)) 2)}.indicator
              (fun _ ↦ (1 : ℝ)) x -
            {x : UnitSphere2 | s < g x}.indicator (fun _ ↦ (1 : ℝ)) x)
        ∂sphereSurfaceMeasure) +
      |(sphereSurfaceMeasure
          {x : UnitSphere2 | s < f ((x : EuclideanSpace ℝ (Fin 3)) 2)}).toReal -
        (sphereSurfaceMeasure {x : UnitSphere2 | s < g x}).toReal| := by
  classical
  let A : Set UnitSphere2 := {x : UnitSphere2 | s < f ((x : EuclideanSpace ℝ (Fin 3)) 2)}
  let B : Set UnitSphere2 := {x : UnitSphere2 | s < g x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hf_meas.comp (by fun_prop))
  have hB : MeasurableSet B := measurableSet_lt measurable_const hg_meas
  let S : Set ℝ := {z ∈ Set.Icc (-1 : ℝ) 1 | s < f z}
  have hS_bdd : BddBelow S := ⟨-1, fun _ hz ↦ hz.1.1⟩
  let z₀ : ℝ := if S.Nonempty then sInf S else 1
  have hz₀_abs : |z₀| ≤ 1 := by
    refine abs_le.mpr ?_
    by_cases hne : S.Nonempty
    · have ⟨w, hw⟩ := hne
      simp only [z₀, hne, ↓reduceIte]
      exact ⟨le_csInf hne fun _ hz ↦ hz.1.1, le_trans (csInf_le hS_bdd hw) hw.1.2⟩
    · simp [z₀, hne]
  have hz₀_le : ∀ x ∈ A, z₀ ≤ (x : EuclideanSpace ℝ (Fin 3)) 2 := by
    intro x hx
    have hxS : (x : EuclideanSpace ℝ (Fin 3)) 2 ∈ S := ⟨coordThree_mem_Icc x, hx⟩
    have hne : S.Nonempty := ⟨_, hxS⟩
    simpa [z₀, hne] using csInf_le hS_bdd hxS
  have hle_z₀ : ∀ x ∉ A, (x : EuclideanSpace ℝ (Fin 3)) 2 ≤ z₀ := by
    intro x hx
    by_cases hne : S.Nonempty
    · simp only [z₀, hne, ↓reduceIte]
      refine le_csInf hne fun z hz ↦ ?_
      by_contra hlt
      push Not at hlt
      have hfx : f ((x : EuclideanSpace ℝ (Fin 3)) 2) ≤ s := not_lt.mp hx
      linarith [hf_mono hlt.le, hfx, hz.2]
    · simp only [z₀, hne, ↓reduceIte]
      exact (coordThree_mem_Icc x).2
  have hpt : ∀ x : UnitSphere2,
      ((x : EuclideanSpace ℝ (Fin 3)) 2 - z₀) *
          (A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x) =
        (symmDiff A B).indicator (fun y ↦ |(y : EuclideanSpace ℝ (Fin 3)) 2 - z₀|) x := by
    intro x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · have hnot : x ∉ symmDiff A B := by simp [symmDiff, hxA, hxB]
      simp [hxA, hxB, hnot]
    · have hmem : x ∈ symmDiff A B := Or.inl ⟨hxA, hxB⟩
      simp [hxA, hxB, hmem, abs_of_nonneg (sub_nonneg.mpr (hz₀_le x hxA))]
    · have hmem : x ∈ symmDiff A B := Or.inr ⟨hxB, hxA⟩
      simp [hxA, hxB, hmem, abs_of_nonpos (sub_nonpos.mpr (hle_z₀ x hxA))]
    · have hnot : x ∉ symmDiff A B := by simp [symmDiff, hxA, hxB]
      simp [hxA, hxB, hnot]
  have hstep1 := sq_measure_le_integral_abs_coordThree_sub (hA.symmDiff hB) z₀
  rw [← integral_indicator (hA.symmDiff hB)] at hstep1
  have h1A_int : Integrable (A.indicator (fun _ : UnitSphere2 ↦ (1 : ℝ))) sphereSurfaceMeasure :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hA
  have h1B_int : Integrable (B.indicator (fun _ : UnitSphere2 ↦ (1 : ℝ))) sphereSurfaceMeasure :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hB
  have hdiff_int : Integrable
      (fun x : UnitSphere2 ↦ A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x)
      sphereSurfaceMeasure := h1A_int.sub h1B_int
  have hx2_diff_int : Integrable
      (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2 *
        (A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x))
      sphereSurfaceMeasure :=
    hdiff_int.bdd_mul (c := (1 : ℝ)) (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_coordThree_le_one x)
  have hsplit :
      (∫ x : UnitSphere2,
        (symmDiff A B).indicator (fun y ↦ |(y : EuclideanSpace ℝ (Fin 3)) 2 - z₀|) x
        ∂sphereSurfaceMeasure) =
      (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 *
        (A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x)
        ∂sphereSurfaceMeasure) -
      z₀ * ((sphereSurfaceMeasure A).toReal - (sphereSurfaceMeasure B).toReal) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hpt x).symm)]
    have hsub_eq :
        (fun x : UnitSphere2 ↦ ((x : EuclideanSpace ℝ (Fin 3)) 2 - z₀) *
          (A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x)) =
        fun x : UnitSphere2 ↦
          (x : EuclideanSpace ℝ (Fin 3)) 2 *
            (A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x) -
          z₀ * (A.indicator (fun _ ↦ (1 : ℝ)) x - B.indicator (fun _ ↦ (1 : ℝ)) x) := by
      ext x; ring
    rw [hsub_eq, integral_sub hx2_diff_int (hdiff_int.const_mul z₀), integral_const_mul,
      integral_sub h1A_int h1B_int, integral_indicator_const (1 : ℝ) hA,
      integral_indicator_const (1 : ℝ) hB, Measure.real_def, Measure.real_def,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hz0_bound :
      -(z₀ * ((sphereSurfaceMeasure A).toReal - (sphereSurfaceMeasure B).toReal)) ≤
        |(sphereSurfaceMeasure A).toReal - (sphereSurfaceMeasure B).toReal| := by
    have h1 := neg_le_abs (z₀ * ((sphereSurfaceMeasure A).toReal - (sphereSurfaceMeasure B).toReal))
    rw [abs_mul] at h1
    nlinarith [abs_nonneg ((sphereSurfaceMeasure A).toReal - (sphereSurfaceMeasure B).toReal)]
  linarith [hstep1, hsplit, hz0_bound]

/-! ### 3. Truncation, Tail Estimates, and Layer-Cake Fubini Identities -/

private def truncR (R u : ℝ) : ℝ := max (-R) (min R u)

private def tailR (R u : ℝ) : ℝ := max 0 (|u| - R)

private lemma tailR_nonneg (R u : ℝ) : 0 ≤ tailR R u := le_max_left _ _

private lemma tailR_le_abs {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : tailR R u ≤ |u| :=
  max_le (abs_nonneg u) (by linarith)

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total c a with h | h
    · rw [max_eq_right h]; linarith [le_max_right c b, le_abs_self (a - b)]
    · rw [max_eq_left h]; linarith [le_max_left c b, abs_nonneg (a - b)]
  · rcases le_total c b with h | h
    · rw [max_eq_right h]; linarith [le_max_right c a, neg_le_abs (a - b)]
    · rw [max_eq_left h]; linarith [le_max_left c a, abs_nonneg (a - b)]

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total c b with h | h
    · rw [min_eq_left h]; linarith [min_le_left c a, abs_nonneg (a - b)]
    · rw [min_eq_right h]; linarith [min_le_right c a, le_abs_self (a - b)]
  · rcases le_total c a with h | h
    · rw [min_eq_left h]; linarith [min_le_left c b, abs_nonneg (a - b)]
    · rw [min_eq_right h]; linarith [min_le_right c b, neg_le_abs (a - b)]

private lemma abs_sub_truncR {R : ℝ} (hR : 0 ≤ R) (u : ℝ) :
    |u - truncR R u| = tailR R u := by
  dsimp only [truncR, tailR]
  by_cases h1 : u ≤ -R
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  · push Not at h1
    by_cases h2 : u ≤ R
    · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]
      exact (max_eq_left (by linarith [abs_le.mpr ⟨h1.le, h2⟩])).symm
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith),
        abs_of_pos (by linarith), max_eq_right (by linarith)]

private lemma abs_tailR_sub_tailR_le (R u v : ℝ) : |tailR R u - tailR R v| ≤ |u - v| := by
  have h1 := abs_max_sub_max_le 0 (|u| - R) (|v| - R)
  have h2 : |(|u| - R) - (|v| - R)| = |(|u| - |v|)| := by ring_nf
  exact le_trans h1 (h2 ▸ abs_abs_sub_abs_le_abs_sub u v)

private lemma abs_truncR_sub_truncR_le (R u v : ℝ) : |truncR R u - truncR R v| ≤ |u - v| :=
  le_trans (abs_max_sub_max_le (-R) _ _) (abs_min_sub_min_le R u v)

private lemma mul_tailR_le_ite_sq {R : ℝ} (hR : 0 ≤ R) (u : ℝ) :
    R * tailR R u ≤ if R < |u| then u ^ 2 else 0 := by
  dsimp only [tailR]
  split_ifs with h
  · rw [max_eq_right (by linarith)]; nlinarith [sq_abs u, sq_nonneg (|u| - R)]
  · push Not at h; rw [max_eq_left (by linarith), mul_zero]

private lemma truncR_mono (R : ℝ) : Monotone (truncR R) := fun _ _ h ↦
  max_le_max_left (-R) (min_le_min_left R h)

private lemma integral_Ioo_ite_lt {R : ℝ} (u : ℝ) :
    (∫ s in Set.Ioo (-R) R, if s < u then (1 : ℝ) else 0) = truncR R u + R := by
  have hrew : (fun s : ℝ ↦ if s < u then (1 : ℝ) else 0) =
      (Set.Iio u).indicator (fun _ ↦ (1 : ℝ)) := by
    ext s; by_cases hs : s < u <;> simp [hs]
  rw [hrew, integral_indicator measurableSet_Iio, setIntegral_const, Measure.real_def,
    Measure.restrict_apply measurableSet_Iio, smul_eq_mul, mul_one]
  have hinter : Set.Iio u ∩ Set.Ioo (-R) R = Set.Ioo (-R) (min R u) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, lt_min_iff]; tauto
  rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal']
  dsimp only [truncR]
  rcases le_total (-R) (min R u) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

private lemma truncR_sub_eq_integral {R : ℝ} (u v : ℝ) :
    truncR R u - truncR R v =
      ∫ s in Set.Ioo (-R) R,
        ((if s < u then (1 : ℝ) else 0) - (if s < v then (1 : ℝ) else 0)) := by
  have hint : ∀ w : ℝ, IntegrableOn (fun s : ℝ ↦ if s < w then (1 : ℝ) else 0)
      (Set.Ioo (-R) R) volume := fun w ↦ by
    have hrew : (fun s : ℝ ↦ if s < w then (1 : ℝ) else 0) =
        (Set.Iio w).indicator (fun _ ↦ (1 : ℝ)) := by
      ext s; by_cases hs : s < w <;> simp [hs]
    rw [hrew]
    exact (integrableOn_const (hs := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator
      measurableSet_Iio
  rw [integral_sub (hint u) (hint v), integral_Ioo_ite_lt u, integral_Ioo_ite_lt v]; ring

private lemma abs_truncR_sub_eq_integral {R : ℝ} (u v : ℝ) :
    |truncR R u - truncR R v| =
      ∫ s in Set.Ioo (-R) R,
        |(if s < u then (1 : ℝ) else 0) - (if s < v then (1 : ℝ) else 0)| := by
  have hone : ∀ a b : ℝ, b ≤ a →
      |truncR R a - truncR R b| =
        ∫ s in Set.Ioo (-R) R,
          |(if s < a then (1 : ℝ) else 0) - (if s < b then (1 : ℝ) else 0)| := fun a b hba ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (truncR_mono R hba)), truncR_sub_eq_integral a b]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    by_cases hsa : s < a <;> by_cases hsb : s < b
    · simp [hsa, hsb]
    · simp [hsa, hsb]
    · exact absurd (lt_of_lt_of_le hsb hba) hsa
    · simp [hsa, hsb]
  rcases le_total v u with hvu | huv
  · exact hone u v hvu
  · rw [abs_sub_comm, hone v u huv]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ abs_sub_comm _ _

private lemma integrable_Ioo_prod {R : ℝ} {Φ : ℝ × UnitSphere2 → ℝ} (hΦ_meas : Measurable Φ)
    {C : ℝ} (hΦ_bdd : ∀ p, |Φ p| ≤ C) :
    Integrable Φ ((volume.restrict (Set.Ioo (-R) R)).prod sphereSurfaceMeasure) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-R) R)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact Integrable.of_bound hΦ_meas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd p)

private lemma integral_symmDiff_eq_integral_abs_truncR {R : ℝ}
    {u v : UnitSphere2 → ℝ} (hu : Measurable u) (hv : Measurable v) :
    IntegrableOn
      (fun s : ℝ ↦ (sphereSurfaceMeasure
        (symmDiff {x : UnitSphere2 | s < u x} {x : UnitSphere2 | s < v x})).toReal)
      (Set.Ioo (-R) R) volume ∧
    (∫ s in Set.Ioo (-R) R, (sphereSurfaceMeasure
        (symmDiff {x : UnitSphere2 | s < u x} {x : UnitSphere2 | s < v x})).toReal) =
      ∫ x : UnitSphere2, |truncR R (u x) - truncR R (v x)| ∂sphereSurfaceMeasure := by
  let Φ : ℝ × UnitSphere2 → ℝ := fun p ↦
    |(if p.1 < u p.2 then (1 : ℝ) else 0) - (if p.1 < v p.2 then (1 : ℝ) else 0)|
  have hΦ_meas : Measurable Φ :=
    continuous_abs.measurable.comp
      ((Measurable.ite (measurableSet_lt measurable_fst (hu.comp measurable_snd))
        measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_fst (hv.comp measurable_snd))
        measurable_const measurable_const))
  have hΦ_int : Integrable Φ ((volume.restrict (Set.Ioo (-R) R)).prod sphereSurfaceMeasure) :=
    integrable_Ioo_prod hΦ_meas (C := 1) fun p ↦ by dsimp only [Φ]; split_ifs <;> norm_num
  have hslice_s : ∀ s : ℝ,
      (∫ x : UnitSphere2, Φ (s, x) ∂sphereSurfaceMeasure) =
        (sphereSurfaceMeasure
          (symmDiff {x : UnitSphere2 | s < u x} {x : UnitSphere2 | s < v x})).toReal := by
    intro s
    have hpt : (fun x : UnitSphere2 ↦ Φ (s, x)) =
        (symmDiff {x : UnitSphere2 | s < u x} {x : UnitSphere2 | s < v x}).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext x; dsimp only [Φ]
      by_cases hxA : s < u x <;> by_cases hxB : s < v x
      · have hnot : x ∉ symmDiff {y | s < u y} {y | s < v y} := by simp [symmDiff, hxA, hxB]
        simp [hxA, hxB, hnot]
      · have hmem : x ∈ symmDiff {y | s < u y} {y | s < v y} := Or.inl ⟨hxA, hxB⟩
        simp [hxA, hxB, hmem]
      · have hmem : x ∈ symmDiff {y | s < u y} {y | s < v y} := Or.inr ⟨hxB, hxA⟩
        simp [hxA, hxB, hmem]
      · have hnot : x ∉ symmDiff {y | s < u y} {y | s < v y} := by simp [symmDiff, hxA, hxB]
        simp [hxA, hxB, hnot]
    rw [hpt, integral_indicator_const (1 : ℝ)
      ((measurableSet_lt measurable_const hu).symmDiff (measurableSet_lt measurable_const hv)),
      Measure.real_def, smul_eq_mul, mul_one]
  refine ⟨hΦ_int.integral_prod_left.congr (Filter.Eventually.of_forall hslice_s), ?_⟩
  have hswap := integral_integral_swap (f := fun s x ↦ Φ (s, x)) hΦ_int
  simp_rw [hslice_s] at hswap
  rw [hswap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (abs_truncR_sub_eq_integral (u x) (v x)).symm)

private lemma integral_coordThree_level_eq_integral_truncR {R : ℝ}
    {u v : UnitSphere2 → ℝ} (hu : Measurable u) (hv : Measurable v) :
    IntegrableOn
      (fun s : ℝ ↦ ∫ x : UnitSphere2,
        (x : EuclideanSpace ℝ (Fin 3)) 2 *
          ({x : UnitSphere2 | s < u x}.indicator (fun _ ↦ (1 : ℝ)) x -
            {x : UnitSphere2 | s < v x}.indicator (fun _ ↦ (1 : ℝ)) x)
        ∂sphereSurfaceMeasure)
      (Set.Ioo (-R) R) volume ∧
    (∫ s in Set.Ioo (-R) R, ∫ x : UnitSphere2,
        (x : EuclideanSpace ℝ (Fin 3)) 2 *
          ({x : UnitSphere2 | s < u x}.indicator (fun _ ↦ (1 : ℝ)) x -
            {x : UnitSphere2 | s < v x}.indicator (fun _ ↦ (1 : ℝ)) x)
        ∂sphereSurfaceMeasure) =
      ∫ x : UnitSphere2,
        (x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (u x) - truncR R (v x))
        ∂sphereSurfaceMeasure := by
  let Φ : ℝ × UnitSphere2 → ℝ := fun p ↦
    (p.2 : EuclideanSpace ℝ (Fin 3)) 2 *
      ((if p.1 < u p.2 then (1 : ℝ) else 0) - (if p.1 < v p.2 then (1 : ℝ) else 0))
  have hΦ_meas : Measurable Φ :=
    (by fun_prop : Measurable fun p : ℝ × UnitSphere2 ↦ (p.2 : EuclideanSpace ℝ (Fin 3)) 2).mul
      ((Measurable.ite (measurableSet_lt measurable_fst (hu.comp measurable_snd))
        measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_fst (hv.comp measurable_snd))
        measurable_const measurable_const))
  have hΦ_int : Integrable Φ ((volume.restrict (Set.Ioo (-R) R)).prod sphereSurfaceMeasure) :=
    integrable_Ioo_prod hΦ_meas (C := 1) fun p ↦ by
      dsimp only [Φ]; rw [abs_mul]
      have h1 : |(if p.1 < u p.2 then (1 : ℝ) else 0) -
          (if p.1 < v p.2 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      nlinarith [abs_coordThree_le_one p.2, abs_nonneg ((p.2 : EuclideanSpace ℝ (Fin 3)) 2)]
  have hslice_s : ∀ s : ℝ,
      (∫ x : UnitSphere2, Φ (s, x) ∂sphereSurfaceMeasure) =
        ∫ x : UnitSphere2,
          (x : EuclideanSpace ℝ (Fin 3)) 2 *
            ({x : UnitSphere2 | s < u x}.indicator (fun _ ↦ (1 : ℝ)) x -
              {x : UnitSphere2 | s < v x}.indicator (fun _ ↦ (1 : ℝ)) x)
          ∂sphereSurfaceMeasure := fun s ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Φ]; by_cases h1 : s < u x <;> by_cases h2 : s < v x <;> simp [h1, h2])
  refine ⟨hΦ_int.integral_prod_left.congr (Filter.Eventually.of_forall hslice_s), ?_⟩
  have hswap := integral_integral_swap (f := fun s x ↦ Φ (s, x)) hΦ_int
  simp_rw [hslice_s] at hswap
  rw [hswap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Φ]; rw [integral_const_mul, ← truncR_sub_eq_integral (u x) (v x)])

private lemma sq_integral_Ioo_le {R : ℝ} (hR : 0 < R) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Ioo (-R) R) volume)
    (hF2 : IntegrableOn (fun s ↦ (F s) ^ 2) (Set.Ioo (-R) R) volume) :
    (∫ s in Set.Ioo (-R) R, F s) ^ 2 ≤ (2 * R) * ∫ s in Set.Ioo (-R) R, (F s) ^ 2 := by
  set I : ℝ := ∫ s in Set.Ioo (-R) R, F s
  set J : ℝ := ∫ s in Set.Ioo (-R) R, (F s) ^ 2
  set c : ℝ := I / (2 * R)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Set.Ioo (-R) R) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hsub_int : IntegrableOn (fun s : ℝ ↦ (F s) ^ 2 - (2 * c) * F s) (Set.Ioo (-R) R) volume :=
    hF2.sub (hF.const_mul (2 * c))
  have hnonneg : 0 ≤ ∫ s in Set.Ioo (-R) R, (F s - c) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp :
      (∫ s in Set.Ioo (-R) R, (F s - c) ^ 2) = J - 2 * c * I + c ^ 2 * (2 * R) := by
    have hpt : (fun s : ℝ ↦ (F s - c) ^ 2) = fun s : ℝ ↦ ((F s) ^ 2 - (2 * c) * F s) + c ^ 2 := by
      ext s; ring
    rw [hpt, integral_add hsub_int hconst_int, integral_sub hF2 (hF.const_mul (2 * c)),
      integral_const_mul, setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  have h2R : (0 : ℝ) < 2 * R := by linarith
  have hval : J - 2 * c * I + c ^ 2 * (2 * R) = J - I ^ 2 / (2 * R) := by
    dsimp only [c]; field_simp [h2R.ne']; ring
  exact (div_le_iff₀ h2R).mp (by linarith) |>.trans_eq (mul_comm J (2 * R))

/-! ### 4. Quantitative `L¹` Stability Bound and `L^2` Tail Vanishing -/

private lemma measurePreserving_integral_comp {φ : UnitSphere2 → UnitSphere2}
    (hφ : MeasurePreserving φ sphereSurfaceMeasure sphereSurfaceMeasure)
    {h : UnitSphere2 → ℝ} (hh : Measurable h) :
    (∫ x : UnitSphere2, h (φ x) ∂sphereSurfaceMeasure) =
      ∫ y : UnitSphere2, h y ∂sphereSurfaceMeasure := by
  have hmap := integral_map (μ := sphereSurfaceMeasure)
    hφ.measurable.aemeasurable hh.aestronglyMeasurable
  rw [hφ.map_eq] at hmap
  exact hmap.symm

private lemma l1_stability_quant_monotone {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_mono : Monotone f)
    (hf_int : Integrable (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      sphereSurfaceMeasure)
    {ζ₀ g : UnitSphere2 → ℝ} (hζ₀_meas : Measurable ζ₀) (hg_meas : Measurable g)
    (hζ₀_int : Integrable ζ₀ sphereSurfaceMeasure)
    (hg_int : Integrable g sphereSurfaceMeasure)
    {φ : UnitSphere2 → UnitSphere2}
    (hφ : MeasurePreserving φ sphereSurfaceMeasure sphereSurfaceMeasure)
    (hcomp : ∀ x : UnitSphere2, g (φ x) = ζ₀ x)
    (hang : (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * g x ∂sphereSurfaceMeasure) =
      ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * ζ₀ x ∂sphereSurfaceMeasure)
    {R : ℝ} (hR : 0 < R) :
    (∫ x : UnitSphere2, |g x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) ≤
      Real.sqrt (32 * Real.pi * R *
        (3 * (∫ x : UnitSphere2, |ζ₀ x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)|
            ∂sphereSurfaceMeasure) +
          2 * (∫ x : UnitSphere2, tailR R (f ((x : EuclideanSpace ℝ (Fin 3)) 2))
            ∂sphereSurfaceMeasure))) +
      2 * (∫ x : UnitSphere2, tailR R (f ((x : EuclideanSpace ℝ (Fin 3)) 2))
        ∂sphereSurfaceMeasure) +
      (∫ x : UnitSphere2, |ζ₀ x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) := by
  let ζs : UnitSphere2 → ℝ := fun x ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2)
  have hζs_meas : Measurable ζs := hf_meas.comp (by fun_prop)
  set δ₀ : ℝ := ∫ x : UnitSphere2, |ζ₀ x - ζs x| ∂sphereSurfaceMeasure
  set TR : ℝ := ∫ x : UnitSphere2, tailR R (ζs x) ∂sphereSurfaceMeasure
  have hdiff0_int : Integrable (fun x : UnitSphere2 ↦ |ζ₀ x - ζs x|) sphereSurfaceMeasure :=
    (hζ₀_int.sub hf_int).abs
  have htail_meas : ∀ {u : UnitSphere2 → ℝ}, Measurable u → Measurable (fun x ↦ tailR R (u x)) :=
    fun hu ↦ measurable_const.max ((continuous_abs.measurable.comp hu).sub measurable_const)
  have htail_int : ∀ {u : UnitSphere2 → ℝ}, Measurable u → Integrable u sphereSurfaceMeasure →
      Integrable (fun x ↦ tailR R (u x)) sphereSurfaceMeasure := fun hu hint ↦
    Integrable.mono' hint.abs (htail_meas hu).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (tailR_nonneg R _)]
        exact tailR_le_abs hR.le _)
  have htail_ζs_int := htail_int hζs_meas hf_int
  have htail_ζ₀_int := htail_int hζ₀_meas hζ₀_int
  have htail_g_int := htail_int hg_meas hg_int
  have htail_g_le : (∫ x : UnitSphere2, tailR R (g x) ∂sphereSurfaceMeasure) ≤ TR + δ₀ := by
    have heq : (∫ x : UnitSphere2, tailR R (g x) ∂sphereSurfaceMeasure) =
        ∫ x : UnitSphere2, tailR R (ζ₀ x) ∂sphereSurfaceMeasure := by
      rw [← measurePreserving_integral_comp hφ (htail_meas hg_meas)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hcomp x])
    rw [heq, ← integral_add htail_ζs_int hdiff0_int]
    exact integral_mono htail_ζ₀_int (htail_ζs_int.add hdiff0_int) fun x ↦ by
      linarith [le_abs_self (tailR R (ζ₀ x) -
        tailR R (ζs x)), abs_tailR_sub_tailR_le R (ζ₀ x) (ζs x)]
  let F : ℝ → ℝ := fun s ↦
    (sphereSurfaceMeasure
      (symmDiff {x : UnitSphere2 | s < ζs x} {x : UnitSphere2 | s < g x})).toReal
  let F₀ : ℝ → ℝ := fun s ↦
    (sphereSurfaceMeasure
      (symmDiff {x : UnitSphere2 | s < ζs x} {x : UnitSphere2 | s < ζ₀ x})).toReal
  let G : ℝ → ℝ := fun s ↦
    ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 *
      ({x : UnitSphere2 | s < ζs x}.indicator (fun _ ↦ (1 : ℝ)) x -
        {x : UnitSphere2 | s < g x}.indicator (fun _ ↦ (1 : ℝ)) x) ∂sphereSurfaceMeasure
  obtain ⟨hF_int, hF_eq⟩ := integral_symmDiff_eq_integral_abs_truncR (R := R) hζs_meas hg_meas
  obtain ⟨hF₀_int, hF₀_eq⟩ := integral_symmDiff_eq_integral_abs_truncR (R := R) hζs_meas hζ₀_meas
  obtain ⟨hG_int, hG_eq⟩ := integral_coordThree_level_eq_integral_truncR (R := R) hζs_meas hg_meas
  have hF_sq_int : IntegrableOn (fun s ↦ (F s) ^ 2) (Set.Ioo (-R) R) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-R) R)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (hF_int.aestronglyMeasurable.pow 2) ((4 * Real.pi) ^ 2)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : F s ≤ 4 * Real.pi := by
      calc
        F s ≤ (sphereSurfaceMeasure Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
        _ = 4 * Real.pi := by
          rw [sphereSurfaceMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := sphereSurfaceMeasure
      (symmDiff {x : UnitSphere2 | s < ζs x} {x : UnitSphere2 | s < g x}))]
  have hpt_sq : ∀ s : ℝ, (F s) ^ 2 ≤ 16 * Real.pi * (G s + F₀ s) := by
    intro s
    have hB_eq : sphereSurfaceMeasure {x : UnitSphere2 | s < g x} =
        sphereSurfaceMeasure {x : UnitSphere2 | s < ζ₀ x} := by
      have hpre : φ ⁻¹' {x : UnitSphere2 | s < g x} = {x : UnitSphere2 | s < ζ₀ x} := by
        ext x; simp [hcomp x]
      rw [← hpre]
      exact (hφ.measure_preimage
        (measurableSet_lt measurable_const hg_meas).nullMeasurableSet).symm
    have h1 := single_level_rearrangement hf_meas hf_mono hg_meas s
    have h2 : |(sphereSurfaceMeasure {x : UnitSphere2 | s < ζs x}).toReal -
        (sphereSurfaceMeasure {x : UnitSphere2 | s < g x}).toReal| ≤ F₀ s := by
      rw [hB_eq]; exact abs_sub_measure_toReal_le_symmDiff sphereSurfaceMeasure _ _
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Real.pi)).mp
      (le_trans h1 (by linarith)) |>.trans_eq (mul_comm _ _)
  have hint_sq :
      (∫ s in Set.Ioo (-R) R, (F s) ^ 2) ≤
        16 * Real.pi * ((∫ s in Set.Ioo (-R) R, G s) + ∫ s in Set.Ioo (-R) R, F₀ s) := by
    rw [← integral_add hG_int hF₀_int, ← integral_const_mul]
    exact integral_mono hF_sq_int ((hG_int.add hF₀_int).const_mul (16 * Real.pi)) hpt_sq
  have hF₀_le : (∫ s in Set.Ioo (-R) R, F₀ s) ≤ δ₀ := by
    rw [hF₀_eq]
    have htrunc_int : Integrable (fun x : UnitSphere2 ↦ |truncR R (ζs x) - truncR R (ζ₀ x)|)
        sphereSurfaceMeasure :=
      Integrable.mono' hdiff0_int
        (continuous_abs.measurable.comp
          ((measurable_const.max (measurable_const.min hζs_meas)).sub
            (measurable_const.max (measurable_const.min hζ₀_meas)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_sub_comm (ζ₀ x)]
          exact abs_truncR_sub_truncR_le R (ζs x) (ζ₀ x))
    exact integral_mono htrunc_int hdiff0_int fun x ↦ by
      rw [abs_sub_comm (ζ₀ x)]; exact abs_truncR_sub_truncR_le R (ζs x) (ζ₀ x)
  have hG_le : (∫ s in Set.Ioo (-R) R, G s) ≤ 2 * δ₀ + 2 * TR := by
    rw [hG_eq]
    have hmul_int : ∀ {u : UnitSphere2 → ℝ}, Integrable u sphereSurfaceMeasure →
        Integrable (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2 * u x)
          sphereSurfaceMeasure := fun hu ↦
      hu.bdd_mul (c := (1 : ℝ)) (by fun_prop)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_coordThree_le_one x)
    have hmul_sub : ∀ {u v : UnitSphere2 → ℝ}, Integrable u sphereSurfaceMeasure →
        Integrable v sphereSurfaceMeasure →
        Integrable (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2 * (u x - v x))
          sphereSurfaceMeasure := fun hu hv ↦ hmul_int (hu.sub hv)
    have htr_int : ∀ {u : UnitSphere2 → ℝ}, Measurable u →
        Integrable (fun x : UnitSphere2 ↦ truncR R (u x)) sphereSurfaceMeasure := fun hu ↦
      Integrable.of_bound (measurable_const.max (measurable_const.min hu)).aestronglyMeasurable R
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    have htr_ζs_int := htr_int hζs_meas
    have htr_g_int := htr_int hg_meas
    have h0 : (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (ζ₀ x - g x)
        ∂sphereSurfaceMeasure) = 0 := by
      have hrew : (fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2 * (ζ₀ x - g x)) =
          fun x : UnitSphere2 ↦ (x : EuclideanSpace ℝ (Fin 3)) 2 * ζ₀ x -
            (x : EuclideanSpace ℝ (Fin 3)) 2 * g x := by ext x; ring
      rw [hrew, integral_sub (hmul_int hζ₀_int) (hmul_int hg_int), hang, sub_self]
    have hdecomp :
        (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (ζs x) - truncR R (g x))
          ∂sphereSurfaceMeasure) =
        (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (ζs x - ζ₀ x)
          ∂sphereSurfaceMeasure) +
        (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (ζs x) - ζs x)
          ∂sphereSurfaceMeasure) +
        (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (g x - truncR R (g x))
          ∂sphereSurfaceMeasure) := by
      have h12 : Integrable (fun x : UnitSphere2 ↦
          (x : EuclideanSpace ℝ (Fin 3)) 2 * (ζs x - ζ₀ x) +
          (x : EuclideanSpace ℝ (Fin 3)) 2 * (ζ₀ x - g x)) sphereSurfaceMeasure :=
        (hmul_sub hf_int hζ₀_int).add (hmul_sub hζ₀_int hg_int)
      have h34 : Integrable (fun x : UnitSphere2 ↦
          (x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (ζs x) - ζs x) +
          (x : EuclideanSpace ℝ (Fin 3)) 2 * (g x - truncR R (g x))) sphereSurfaceMeasure :=
        (hmul_sub htr_ζs_int hf_int).add (hmul_sub hg_int htr_g_int)
      have hpt : (fun x : UnitSphere2 ↦
          (x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (ζs x) - truncR R (g x))) =
        fun x : UnitSphere2 ↦ ((x : EuclideanSpace ℝ (Fin 3)) 2 * (ζs x - ζ₀ x) +
            (x : EuclideanSpace ℝ (Fin 3)) 2 * (ζ₀ x - g x)) +
          ((x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (ζs x) - ζs x) +
            (x : EuclideanSpace ℝ (Fin 3)) 2 * (g x - truncR R (g x))) := by ext x; ring
      rw [hpt, integral_add h12 h34,
        integral_add (hmul_sub hf_int hζ₀_int) (hmul_sub hζ₀_int hg_int),
        integral_add (hmul_sub htr_ζs_int hf_int) (hmul_sub hg_int htr_g_int),
        h0, add_zero]; ring
    have hb1 : (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (ζs x - ζ₀ x)
        ∂sphereSurfaceMeasure) ≤ δ₀ :=
      integral_mono (hmul_int (hf_int.sub hζ₀_int)) hdiff0_int fun x ↦ by
        have h := le_abs_self ((x : EuclideanSpace ℝ (Fin 3)) 2 * (ζs x - ζ₀ x))
        rw [abs_mul, abs_sub_comm] at h
        nlinarith [abs_coordThree_le_one x, abs_nonneg (ζ₀ x - ζs x)]
    have hb2 : (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (ζs x) - ζs x)
        ∂sphereSurfaceMeasure) ≤ TR :=
      integral_mono (hmul_int (htr_ζs_int.sub hf_int)) htail_ζs_int fun x ↦ by
        have h := le_abs_self ((x : EuclideanSpace ℝ (Fin 3)) 2 * (truncR R (ζs x) - ζs x))
        rw [abs_mul, abs_sub_comm, abs_sub_truncR hR.le] at h
        nlinarith [abs_coordThree_le_one x, tailR_nonneg R (ζs x)]
    have hb3 : (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (g x - truncR R (g x))
        ∂sphereSurfaceMeasure) ≤ ∫ x : UnitSphere2, tailR R (g x) ∂sphereSurfaceMeasure :=
      integral_mono (hmul_int (hg_int.sub htr_g_int)) htail_g_int fun x ↦ by
        have h := le_abs_self ((x : EuclideanSpace ℝ (Fin 3)) 2 * (g x - truncR R (g x)))
        rw [abs_mul, abs_sub_truncR hR.le] at h
        nlinarith [abs_coordThree_le_one x, tailR_nonneg R (g x)]
    linarith [hdecomp, hb1, hb2, hb3, htail_g_le]
  have htrunc_le :
      (∫ x : UnitSphere2, |truncR R (ζs x) - truncR R (g x)| ∂sphereSurfaceMeasure) ≤
        Real.sqrt (32 * Real.pi * R * (3 * δ₀ + 2 * TR)) := by
    have hsq : (∫ x : UnitSphere2, |truncR R (ζs x) - truncR R (g x)| ∂sphereSurfaceMeasure) ^ 2 ≤
        32 * Real.pi * R * (3 * δ₀ + 2 * TR) := by
      rw [← hF_eq]
      have h1 : (∫ s in Set.Ioo (-R) R, (F s) ^ 2) ≤ 16 * Real.pi * (3 * δ₀ + 2 * TR) :=
        le_trans hint_sq (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      calc
        (∫ s in Set.Ioo (-R) R, F s) ^ 2
          ≤ (2 * R) * ∫ s in Set.Ioo (-R) R, (F s) ^ 2 := sq_integral_Ioo_le hR hF_int hF_sq_int
        _ ≤ (2 * R) * (16 * Real.pi * (3 * δ₀ + 2 * TR)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 32 * Real.pi * R * (3 * δ₀ + 2 * TR) := by ring
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have htrunc_abs_int : Integrable (fun x : UnitSphere2 ↦ |truncR R (ζs x) - truncR R (g x)|)
      sphereSurfaceMeasure :=
    Integrable.of_bound
      (continuous_abs.measurable.comp
        ((measurable_const.max (measurable_const.min hζs_meas)).sub
          (measurable_const.max (measurable_const.min hg_meas)))).aestronglyMeasurable
      (2 * R) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        have h1 : -R ≤ truncR R (ζs x) ∧ truncR R (ζs x) ≤ R :=
          ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        have h2 : -R ≤ truncR R (g x) ∧ truncR R (g x) ≤ R :=
          ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        constructor <;> linarith)
  have h12_int : Integrable
      (fun x : UnitSphere2 ↦ |truncR R (ζs x) - truncR R (g x)| + tailR R (ζs x))
      sphereSurfaceMeasure := htrunc_abs_int.add htail_ζs_int
  have htri : (∫ x : UnitSphere2, |g x - ζs x| ∂sphereSurfaceMeasure) ≤
      (∫ x : UnitSphere2, |truncR R (ζs x) - truncR R (g x)| ∂sphereSurfaceMeasure) +
        TR + ∫ x : UnitSphere2, tailR R (g x) ∂sphereSurfaceMeasure := by
    rw [← integral_add htrunc_abs_int htail_ζs_int, ← integral_add h12_int htail_g_int]
    refine integral_mono (hg_int.sub hf_int).abs (h12_int.add htail_g_int) fun x ↦ ?_
    dsimp only [Pi.add_apply]
    rw [← abs_sub_truncR hR.le (ζs x), ← abs_sub_truncR hR.le (g x)]
    have h1 := abs_sub_le (g x) (truncR R (g x)) (ζs x)
    have h2 := abs_sub_le (truncR R (g x)) (truncR R (ζs x)) (ζs x)
    rw [abs_sub_comm (truncR R (g x)) (truncR R (ζs x)),
      abs_sub_comm (truncR R (ζs x)) (ζs x)] at h2
    linarith
  linarith [htri, htrunc_le, htail_g_le]

private lemma integrable_of_Lp_sphere {p : ℝ} (hp : 2 < p) {u : UnitSphere2 → ℝ}
    (hu_Lp : eLpNorm u (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) :
    Integrable u sphereSurfaceMeasure := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmem : MemLp u (ENNReal.ofReal p) sphereSurfaceMeasure := lt_top_iff_ne_top.mpr hu_Lp
  exact memLp_one_iff_integrable.mp (hmem.mono_exponent hp1)

private lemma integrable_sq_of_Lp_sphere {p : ℝ} (hp : 2 < p) {u : UnitSphere2 → ℝ}
    (hu_Lp : eLpNorm u (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) :
    Integrable (fun x : UnitSphere2 ↦ (u x) ^ 2) sphereSurfaceMeasure := by
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp.le
  have hmem : MemLp u (ENNReal.ofReal p) sphereSurfaceMeasure := lt_top_iff_ne_top.mpr hu_Lp
  exact (hmem.mono_exponent hp2).integrable_sq

private lemma tendsto_mul_integral_tailR_zero {p : ℝ} (hp : 2 < p) {u : UnitSphere2 → ℝ}
    (hu_meas : Measurable u) (hu_Lp : eLpNorm u (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
        ∫ x : UnitSphere2, tailR ((n : ℝ) + 1) (u x) ∂sphereSurfaceMeasure)
      atTop (𝓝 (0 : ℝ)) := by
  have hsq_int : Integrable (fun x : UnitSphere2 ↦ (u x) ^ 2) sphereSurfaceMeasure :=
    integrable_sq_of_Lp_sphere hp hu_Lp
  have hu_int : Integrable u sphereSurfaceMeasure := integrable_of_Lp_sphere hp hu_Lp
  have habs_meas : Measurable (fun x : UnitSphere2 ↦ |u x|) :=
    continuous_abs.measurable.comp hu_meas
  let F : ℕ → UnitSphere2 → ℝ := fun n x ↦
    if ((n : ℝ) + 1) < |u x| then (u x) ^ 2 else 0
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
    Measurable.ite (measurableSet_lt measurable_const habs_meas)
      (hu_meas.pow_const 2) measurable_const
  have hF_tendsto : Tendsto (fun n : ℕ ↦ ∫ x : UnitSphere2, F n x ∂sphereSurfaceMeasure)
      atTop (𝓝 (0 : ℝ)) := by
    have h0 : (∫ _ : UnitSphere2, (0 : ℝ) ∂sphereSurfaceMeasure) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (u x) ^ 2)
      (fun n ↦ (hF_meas n).aestronglyMeasurable) hsq_int (fun n ↦ Filter.Eventually.of_forall
        fun x ↦ by dsimp only [F]; split_ifs <;> simp [sq_nonneg]) ?_
    refine Filter.Eventually.of_forall fun x ↦
      tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |u x|) fun n hn ↦ ?_
    dsimp only [F]
    have hle : |u x| ≤ (n : ℝ) + 1 := by
      linarith [Nat.le_ceil |u x|, (Nat.cast_le (α := ℝ)).mpr hn]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)
  refine squeeze_zero
    (fun n ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ tailR_nonneg _ _))
    (fun n ↦ ?_) hF_tendsto
  rw [← integral_const_mul]
  have htail_int : Integrable (fun x : UnitSphere2 ↦ tailR ((n : ℝ) + 1) (u x))
      sphereSurfaceMeasure :=
    Integrable.mono' hu_int.abs
      (measurable_const.max (habs_meas.sub measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (tailR_nonneg _ _)]
        exact tailR_le_abs (by positivity) _)
  have hFn_int : Integrable (F n) sphereSurfaceMeasure :=
    Integrable.mono' hsq_int (hF_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [F]; split_ifs <;> simp [sq_nonneg])
  exact integral_mono (htail_int.const_mul _) hFn_int fun x ↦
    mul_tailR_le_ite_sq (by positivity) (u x)

/-! ### 5. Caprino–Marchioro `L¹`-Stability (`Theorem 1.2`) -/

private lemma caprino_marchioro_l1_stability_absVort_monotone {p : ℝ} (hp : 2 < p)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mono : Monotone f)
    (hf_Lp : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ζ₀ g : UnitSphere2 → ℝ},
      Measurable ζ₀ → Measurable g →
      Integrable ζ₀ sphereSurfaceMeasure → Integrable g sphereSurfaceMeasure →
      (∃ φ : UnitSphere2 → UnitSphere2,
        MeasurePreserving φ sphereSurfaceMeasure sphereSurfaceMeasure ∧
        ∀ x : UnitSphere2, g (φ x) = ζ₀ x) →
      (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * g x ∂sphereSurfaceMeasure) =
        (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * ζ₀ x ∂sphereSurfaceMeasure) →
      (∫ x : UnitSphere2, |ζ₀ x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)|
        ∂sphereSurfaceMeasure) < δ →
      (∫ x : UnitSphere2, |g x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)|
        ∂sphereSurfaceMeasure) < ε / 2 := by
  let ζs : UnitSphere2 → ℝ := fun x ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2)
  have hζs_meas : Measurable ζs := hf_meas.comp (by fun_prop)
  have hζs_int : Integrable ζs sphereSurfaceMeasure := integrable_of_Lp_sphere hp hf_Lp
  set η : ℝ := min (ε / 16) ((ε / 4) ^ 2 / (128 * Real.pi))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_mul_integral_tailR_zero hp hζs_meas hf_Lp))
    η (lt_min (by positivity) (by positivity))
  set R : ℝ := (N : ℝ) + 1
  have hR_ge_one : 1 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  set TR : ℝ := ∫ x : UnitSphere2, tailR R (ζs x) ∂sphereSurfaceMeasure
  have hTR_nonneg : 0 ≤ TR := integral_nonneg fun _ ↦ tailR_nonneg _ _
  have hRTR_lt : R * TR < η := by
    have h1 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hR_pos.le hTR_nonneg)] at h1
  set δ : ℝ := min (ε / 8) ((ε / 4) ^ 2 / (192 * Real.pi * R))
  refine ⟨δ, lt_min (by positivity) (by positivity),
    fun {ζ₀ g} hζ₀_m hg_m hζ₀_i hg_i ⟨φ, hφ, hcomp⟩ hang hδ₀ ↦ ?_⟩
  have hquant := l1_stability_quant_monotone hf_meas hf_mono hζs_int hζ₀_m hg_m hζ₀_i hg_i
    hφ hcomp hang hR_pos
  set δ₀ : ℝ := ∫ x : UnitSphere2, |ζ₀ x - ζs x| ∂sphereSurfaceMeasure
  have hδ₀_lt_eps : δ₀ < ε / 8 := lt_of_lt_of_le hδ₀ (min_le_left _ _)
  have hTR_lt_eps : 2 * TR < ε / 8 := by
    have h1 : TR < ε / 16 := lt_of_lt_of_le (by nlinarith) (min_le_left _ _)
    linarith
  have hterm1 : 32 * Real.pi * R * (3 * δ₀) < (ε / 4) ^ 2 / 2 := by
    have h1 : δ₀ < (ε / 4) ^ 2 / (192 * Real.pi * R) := lt_of_lt_of_le hδ₀ (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 192 * Real.pi * R)).mp h1
    linarith
  have hterm2 : 32 * Real.pi * R * (2 * TR) < (ε / 4) ^ 2 / 2 := by
    have h1 : R * TR < (ε / 4) ^ 2 / (128 * Real.pi) := lt_of_lt_of_le hRTR_lt (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 128 * Real.pi)).mp h1
    linarith
  have hsqrt_lt : Real.sqrt (32 * Real.pi * R * (3 * δ₀ + 2 * TR)) < ε / 4 := by
    calc
      Real.sqrt (32 * Real.pi * R * (3 * δ₀ + 2 * TR))
        < Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_lt_sqrt (by
          have hδ₀_nn : 0 ≤ δ₀ := integral_nonneg fun _ ↦ abs_nonneg _
          positivity) (by linarith)
      _ = ε / 4 := Real.sqrt_sq (by positivity)
  linarith

private lemma eLpNorm_two_gamma_coordThree_ne_top_local (γ : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x : UnitSphere2 ↦ 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2) p
      sphereSurfaceMeasure ≠ ⊤ :=
  (MemLp.of_bound (by fun_prop : Measurable fun x : UnitSphere2 ↦
      2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2).aestronglyMeasurable
    (2 * |γ|) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_coordThree_le_one x, abs_nonneg γ])).eLpNorm_ne_top

private lemma eLpNorm_absVort0_ne_top_of_vort0 {γ : ℝ} (sol : BarotropicSolution γ) {p : ℝ}
    (hp : 2 < p)
    (hLp : eLpNorm sol.vort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) :
    eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ := by
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have heq : sol.absVort0 =
      sol.vort0 - fun x : UnitSphere2 ↦ 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2 := by
    ext x; dsimp only [Pi.sub_apply]; rw [BarotropicSolution.vort0_def]; ring
  rw [heq]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hLp, eLpNorm_two_gamma_coordThree_ne_top_local γ (ENNReal.ofReal p)⟩)
    (eLpNorm_sub_le h1le)

/-- Nonlinear `L¹`-Lyapunov stability for absolute vorticity `ζ(t, ·)` near any monotone zonal
profile `x ↦ f(x₃)` in `L^p(𝕊²)` (`p > 2`) (Caprino–Marchioro 1988, Thm. 1.1; Theorem 1.2
`\label{thm stab CM}` in `main.tex`). -/
theorem caprino_marchioro_l1_stability_absVort {γ : ℝ} {p : ℝ} (hp : 2 < p)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mono : Monotone f ∨ Antitone f)
    (hf_Lp : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ sol : BarotropicSolution γ,
      eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ →
      (∫ x : UnitSphere2, |sol.absVort0 x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)|
        ∂sphereSurfaceMeasure) < δ →
      (∀ t ≥ 0, (∫ x : UnitSphere2, |sol.absVort t x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)|
        ∂sphereSurfaceMeasure) < ε) ∧
      sSup ((fun t ↦ ∫ x : UnitSphere2,
        |sol.absVort t x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) ''
        Set.Ici (0 : ℝ)) < ε := by
  have hmain : ∃ δ > 0, ∀ sol : BarotropicSolution γ,
      eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ →
      (∫ x : UnitSphere2, |sol.absVort0 x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)|
        ∂sphereSurfaceMeasure) < δ →
      ∀ t ≥ 0, (∫ x : UnitSphere2, |sol.absVort t x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)|
        ∂sphereSurfaceMeasure) < ε / 2 := by
    rcases hf_mono with hmono | hanti
    · obtain ⟨δ, hδ_pos, hδ⟩ :=
        caprino_marchioro_l1_stability_absVort_monotone hp hf_meas hmono hf_Lp hε
      refine ⟨δ, hδ_pos, fun sol hLp hinit t ht ↦ ?_⟩
      have hLp_t : eLpNorm (sol.absVort t) (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ := by
        rwa [sol.eLpNorm_absVort_eq (ENNReal.ofReal p) ht]
      exact hδ sol.measurable_absVort0 (sol.measurable_absVort t ht)
        (integrable_of_Lp_sphere hp hLp) (integrable_of_Lp_sphere hp hLp_t)
        ⟨sol.flow t, sol.measurePreserving_flow t ht, sol.absVort_flow_eq t ht⟩
        (integral_coordThree_mul_absVort_eq sol hp hLp ht) hinit
    · have hLp_neg :
          eLpNorm (fun x : UnitSphere2 ↦ -f ((x : EuclideanSpace ℝ (Fin 3)) 2))
            (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ := by
        change eLpNorm (-(fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2)))
          (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤
        rwa [eLpNorm_neg]
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        caprino_marchioro_l1_stability_absVort_monotone hp hf_meas.neg hanti.neg hLp_neg hε
      refine ⟨δ, hδ_pos, fun sol hLp hinit t ht ↦ ?_⟩
      have hLp_t : eLpNorm (sol.absVort t) (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ := by
        rwa [sol.eLpNorm_absVort_eq (ENNReal.ofReal p) ht]
      have hang_neg :
          (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (-sol.absVort t x)
              ∂sphereSurfaceMeasure) =
            ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * (-sol.absVort0 x)
              ∂sphereSurfaceMeasure := by
        simp_rw [mul_neg, integral_neg]
        rw [integral_coordThree_mul_absVort_eq sol hp hLp ht]
      have hres := hδ (ζ₀ := fun x ↦ -sol.absVort0 x) (g := fun x ↦ -sol.absVort t x)
        sol.measurable_absVort0.neg (sol.measurable_absVort t ht).neg
        (integrable_of_Lp_sphere hp hLp).neg (integrable_of_Lp_sphere hp hLp_t).neg
        ⟨sol.flow t, sol.measurePreserving_flow t ht, fun x ↦ by rw [sol.absVort_flow_eq t ht x]⟩
        hang_neg (by
          refine lt_of_eq_of_lt (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)) hinit
          dsimp only [Pi.neg_apply]; rw [← abs_neg]; congr 1; ring)
      exact lt_of_eq_of_lt
        (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Pi.neg_apply]; rw [← abs_neg]; congr 1; ring))
        hres
  obtain ⟨δ, hδ_pos, hδ⟩ := hmain
  refine ⟨δ, hδ_pos, fun sol hLp hinit ↦ ?_⟩
  have hhalf := hδ sol hLp hinit
  refine ⟨fun t ht ↦ lt_trans (hhalf t ht) (half_lt_self hε), ?_⟩
  have hle : sSup ((fun t ↦ ∫ x : UnitSphere2,
      |sol.absVort t x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) ''
      Set.Ici (0 : ℝ)) ≤ ε / 2 :=
    csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (hhalf t ht).le
  linarith

/-- Theorem 1.2 (`\label{thm stab CM}`, Caprino–Marchioro 1988, Thm. 1.1): nonlinear `L¹`-Lyapunov
stability of monotone zonal absolute vorticity profiles `ω_⋆(x) = f(x₃) + 2γ x₃` in `L^p(𝕊²)`
(`p > 2`) for general Lagrangian `BarotropicSolution`s on the rotating unit sphere. -/
theorem caprino_marchioro_l1_stability {γ : ℝ} {p : ℝ} (hp : 2 < p)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mono : Monotone f ∨ Antitone f)
    (hf_Lp : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ sol : BarotropicSolution γ,
      eLpNorm sol.vort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ →
      (∫ x : UnitSphere2,
        |sol.vort0 x - (f ((x : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) < δ →
      (∀ t ≥ 0, (∫ x : UnitSphere2,
        |sol.vort t x - (f ((x : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) < ε) ∧
      sSup ((fun t ↦ ∫ x : UnitSphere2,
        |sol.vort t x - (f ((x : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) ''
        Set.Ici (0 : ℝ)) < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    caprino_marchioro_l1_stability_absVort (γ := γ) hp hf_meas hf_mono hf_Lp hε
  refine ⟨δ, hδ_pos, fun sol hLp hinit ↦ ?_⟩
  have hdiff0 : ∀ x : UnitSphere2,
      sol.vort0 x - (f ((x : EuclideanSpace ℝ (Fin 3)) 2) +
        2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2) =
      sol.absVort0 x - f ((x : EuclideanSpace ℝ (Fin 3)) 2) := fun x ↦ by
    rw [BarotropicSolution.vort0_def]; ring
  have hdiff : ∀ t (x : UnitSphere2),
      sol.vort t x - (f ((x : EuclideanSpace ℝ (Fin 3)) 2) +
        2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2) =
      sol.absVort t x - f ((x : EuclideanSpace ℝ (Fin 3)) 2) := fun t x ↦ by
    rw [BarotropicSolution.vort_def]; ring
  simp_rw [hdiff0] at hinit
  simp_rw [hdiff]
  exact hδ sol (eLpNorm_absVort0_ne_top_of_vort0 sol hp hLp) hinit

/-! ### 6. Monotone Zonal Vortex Caps -/

private def capZoneInterval (cap : ZonalVortexCap) (k : Fin cap.numZones) : Set ℝ :=
  if k.1 + 1 = cap.numZones then
    Set.Icc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc))
  else
    Set.Ioc (Real.cos (cap.theta k.succ)) (Real.cos (cap.theta k.castSucc))

private lemma capZoneInterval_anti {cap : ZonalVortexCap} {j k : Fin cap.numZones} (hjk : j < k)
    {z w : ℝ} (hz : z ∈ capZoneInterval cap j) (hw : w ∈ capZoneInterval cap k) :
    w < z := by
  have hj_ne : j.1 + 1 ≠ cap.numZones := by omega
  have hcos_le : Real.cos (cap.theta k.castSucc) ≤ Real.cos (cap.theta j.succ) := by
    have h1 : 0 ≤ cap.theta j.succ := by
      rw [← cap.theta_zero]; exact cap.strictMono_theta.monotone (Fin.zero_le _)
    have h2 : cap.theta k.castSucc ≤ Real.pi := by
      rw [← cap.theta_last]; exact cap.strictMono_theta.monotone (Fin.le_last _)
    have hle : cap.theta j.succ ≤ cap.theta k.castSucc :=
      cap.strictMono_theta.monotone (by change j.1 + 1 ≤ k.1; exact hjk)
    exact Real.antitoneOn_cos ⟨h1, le_trans hle h2⟩ ⟨le_trans h1 hle, h2⟩ hle
  have hz' : Real.cos (cap.theta j.succ) < z := by
    simp only [capZoneInterval, hj_ne, ↓reduceIte] at hz; exact hz.1
  have hw' : w ≤ Real.cos (cap.theta k.castSucc) := by
    dsimp only [capZoneInterval] at hw; split_ifs at hw <;> exact hw.2
  linarith

private lemma capZoneInterval_exists (cap : ZonalVortexCap) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ k : Fin cap.numZones, z ∈ capZoneInterval cap k := by
  have hN_pos : 0 < cap.numZones := by linarith [cap.two_le_numZones]
  let klast : Fin cap.numZones := ⟨cap.numZones - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
  have hklast_eq : klast.1 + 1 = cap.numZones := Nat.sub_add_cancel hN_pos
  have hcos_last : Real.cos (cap.theta klast.succ) = -1 := by
    have hsucc : klast.succ = Fin.last cap.numZones := Fin.ext hklast_eq
    rw [hsucc, cap.theta_last, Real.cos_pi]
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · refine ⟨klast, ?_⟩
    simp only [capZoneInterval, hklast_eq, ↓reduceIte, hcos_last]
    exact ⟨le_rfl, Real.neg_one_le_cos _⟩
  · classical
    let S : Finset (Fin cap.numZones) :=
      Finset.univ.filter (fun k : Fin cap.numZones ↦ Real.cos (cap.theta k.succ) < z)
    have hS_ne : S.Nonempty := ⟨klast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
    let k : Fin cap.numZones := S.min' hS_ne
    have hk_lt : Real.cos (cap.theta k.succ) < z :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hk_le : z ≤ Real.cos (cap.theta k.castSucc) := by
      by_cases hk0 : k.1 = 0
      · have hk_zero : k.castSucc = 0 := Fin.ext hk0
        rw [hk_zero, cap.theta_zero, Real.cos_zero]; exact hz.2
      · let kprev : Fin cap.numZones := ⟨k.1 - 1, by omega⟩
        have hnot : ¬ Real.cos (cap.theta kprev.succ) < z := fun h ↦
          not_le.mpr (show kprev < k by change k.1 - 1 < k.1; omega)
            (Finset.min'_le S kprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hsucc_eq : kprev.succ = k.castSucc := Fin.ext (by change k.1 - 1 + 1 = k.1; omega)
        rw [hsucc_eq] at hnot
        exact not_lt.mp hnot
    refine ⟨k, ?_⟩
    dsimp only [capZoneInterval]
    split_ifs <;> exact ⟨by linarith, hk_le⟩

/-- Every strictly monotone (or strictly antitone) zonal vortex cap profile `cap.profile` is given
by `x ↦ f (x₃)` for a bounded measurable monotone (or antitone) function `f : ℝ → ℝ`. -/
theorem zonalVortexCap_exists_monotone_coordThree (cap : ZonalVortexCap)
    (h : StrictMono cap.omega ∨ StrictAnti cap.omega) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (Monotone f ∨ Antitone f) ∧
      (∀ z : ℝ, |f z| ≤ ∑ k : Fin cap.numZones, |cap.omega k|) ∧
      ∀ x : UnitSphere2, cap.profile x = f ((x : EuclideanSpace ℝ (Fin 3)) 2) := by
  let g : ℝ → ℝ := fun z ↦
    ∑ k : Fin cap.numZones, Set.indicator (capZoneInterval cap k) (fun _ ↦ cap.omega k) z
  let f : ℝ → ℝ := fun z ↦ g (truncR 1 z)
  have hg_eval : ∀ {z : ℝ} {k : Fin cap.numZones}, z ∈ capZoneInterval cap k → g z = cap.omega k :=
    fun {z k} hz ↦ by
      dsimp only [g]
      rw [Finset.sum_eq_single k]
      · simp [hz]
      · intro j _ hjk
        have hnot : z ∉ capZoneInterval cap j := fun hzj ↦ by
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact lt_irrefl z (capZoneInterval_anti hlt hzj hz)
          · exact lt_irrefl z (capZoneInterval_anti hgt hz hzj)
        simp [hnot]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  have hf_meas : Measurable f := by
    have hg_meas : Measurable g := Finset.measurable_sum _ fun k _ ↦ by
      dsimp only [capZoneInterval]
      split_ifs
      · exact measurable_const.indicator measurableSet_Icc
      · exact measurable_const.indicator measurableSet_Ioc
    exact hg_meas.comp (measurable_const.max (measurable_const.min measurable_id))
  have hf_mono : Monotone f ∨ Antitone f := by
    have hidx : ∀ {z₁ z₂ : ℝ}, z₁ ≤ z₂ →
        ∀ {k₁ k₂ : Fin cap.numZones},
          truncR 1 z₁ ∈ capZoneInterval cap k₁ →
          truncR 1 z₂ ∈ capZoneInterval cap k₂ → k₂ ≤ k₁ := by
      intro z₁ z₂ hz k₁ k₂ hk₁ hk₂
      by_contra hlt; push Not at hlt
      linarith [capZoneInterval_anti hlt hk₁ hk₂, truncR_mono 1 hz]
    have htr_mem : ∀ z : ℝ, truncR 1 z ∈ Set.Icc (-1 : ℝ) 1 := fun z ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rcases h with hsm | hsa
    · refine Or.inr fun z₁ z₂ hz ↦ ?_
      obtain ⟨k₁, hk₁⟩ := capZoneInterval_exists cap (htr_mem z₁)
      obtain ⟨k₂, hk₂⟩ := capZoneInterval_exists cap (htr_mem z₂)
      dsimp only [f]; rw [hg_eval hk₁, hg_eval hk₂]
      exact hsm.monotone (hidx hz hk₁ hk₂)
    · refine Or.inl fun z₁ z₂ hz ↦ ?_
      obtain ⟨k₁, hk₁⟩ := capZoneInterval_exists cap (htr_mem z₁)
      obtain ⟨k₂, hk₂⟩ := capZoneInterval_exists cap (htr_mem z₂)
      dsimp only [f]; rw [hg_eval hk₁, hg_eval hk₂]
      exact hsa.antitone (hidx hz hk₁ hk₂)
  have hf_bdd : ∀ z : ℝ, |f z| ≤ ∑ k : Fin cap.numZones, |cap.omega k| := fun z ↦ by
    dsimp only [f, g]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
    by_cases hk : truncR 1 z ∈ capZoneInterval cap k <;> simp [hk]
  have hf_eq : ∀ x : UnitSphere2, cap.profile x = f ((x : EuclideanSpace ℝ (Fin 3)) 2) := fun x ↦ by
    have hx_mem := coordThree_mem_Icc x
    have htr : truncR 1 ((x : EuclideanSpace ℝ (Fin 3)) 2) = (x : EuclideanSpace ℝ (Fin 3)) 2 := by
      dsimp only [truncR]; rw [min_eq_right hx_mem.2, max_eq_right hx_mem.1]
    dsimp only [f, g]
    rw [htr, ZonalVortexCap.profile_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [capZoneInterval]; split_ifs <;> rfl
  exact ⟨f, hf_meas, hf_mono, hf_bdd, hf_eq⟩

/-- Nonlinear `L¹`-Lyapunov stability of any monotone zonal vortex cap for general
`BarotropicSolution`s with initial absolute vorticity in `L^p(𝕊²)` (`p > 2`). -/
theorem zonalVortexCap_l1_stability_barotropic {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ) {p : ℝ} (hp : 2 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ sol : BarotropicSolution γ,
      eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ →
      (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ →
      (∀ t ≥ 0, (∫ x : UnitSphere2, |sol.absVort t x - cap.profile x|
        ∂sphereSurfaceMeasure) < ε) ∧
      sSup ((fun t ↦ ∫ x : UnitSphere2,
        |sol.absVort t x - cap.profile x| ∂sphereSurfaceMeasure) '' Set.Ici (0 : ℝ)) < ε := by
  obtain ⟨f, hf_meas, hf_mono, hf_bdd, hf_eq⟩ :=
    zonalVortexCap_exists_monotone_coordThree cap (cap.strictMono_or_strictAnti_of_isMonotone hmono)
  have hf_Lp : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ :=
    (MemLp.of_bound (hf_meas.comp (by fun_prop)).aestronglyMeasurable
      (∑ k : Fin cap.numZones, |cap.omega k|)
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)).eLpNorm_ne_top
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    caprino_marchioro_l1_stability_absVort (γ := γ) hp hf_meas hf_mono hf_Lp hε
  refine ⟨δ, hδ_pos, fun sol hLp hinit ↦ ?_⟩
  simp_rw [hf_eq] at hinit ⊢
  exact hδ sol hLp hinit

/-- Every monotone zonal vortex cap satisfies the `L¹`-Lyapunov stability property
`IsL1LyapunovStable γ cap` for vortex cap solutions (`Theorem \ref{thm stab CM}`). -/
theorem zonalVortexCap_isL1LyapunovStable {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ) :
    IsL1LyapunovStable γ cap := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    zonalVortexCap_l1_stability_barotropic hmono (p := 3) (by norm_num) hε
  refine ⟨δ, hδ_pos, fun sol hinit t ht ↦ ?_⟩
  let bsol : BarotropicSolution γ := sol.toBarotropicSolution
  have hLp : eLpNorm bsol.absVort0 (ENNReal.ofReal 3) sphereSurfaceMeasure ≠ ⊤ :=
    (MemLp.of_bound bsol.measurable_absVort0.aestronglyMeasurable
      (∑ k : Fin sol.numRegions, |sol.omega k|)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        change |sol.absVort 0 x| ≤ _
        rw [VortexCapSolution.absVort_def]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
        by_cases hk : x ∈ sol.region 0 k <;> simp [hk])).eLpNorm_ne_top
  exact (hδ bsol hLp hinit).1 t ht

/-! ### 7. Rotating-Frame Conjugacy and Absolute vs. Relative Vorticity Monotonicity -/

private def rotZ (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![
        Real.cos α * y 0 - Real.sin α * y 1, Real.sin α * y 0 + Real.cos α * y 1, y 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  (f.isometryOfInner fun y z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [star_trivial]
    change (Real.cos α * z 0 - Real.sin α * z 1) * (Real.cos α * y 0 - Real.sin α * y 1) +
        (Real.sin α * z 0 + Real.cos α * z 1) * (Real.sin α * y 0 + Real.cos α * y 1) +
        z 2 * y 2 = z 0 * y 0 + z 1 * y 1 + z 2 * y 2
    linear_combination (Real.sin_sq_add_cos_sq α) * (z 0 * y 0 + z 1 * y 1)
  ).toLinearIsometryEquiv rfl

private lemma rotZ_neg_apply (α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    rotZ (-α) (rotZ α y) = y := by
  ext i; fin_cases i
  · change Real.cos (-α) * (Real.cos α * y 0 - Real.sin α * y 1) -
        Real.sin (-α) * (Real.sin α * y 0 + Real.cos α * y 1) = y 0
    rw [Real.cos_neg, Real.sin_neg]; linear_combination (Real.sin_sq_add_cos_sq α) * y 0
  · change Real.sin (-α) * (Real.cos α * y 0 - Real.sin α * y 1) +
        Real.cos (-α) * (Real.sin α * y 0 + Real.cos α * y 1) = y 1
    rw [Real.cos_neg, Real.sin_neg]; linear_combination (Real.sin_sq_add_cos_sq α) * y 1
  · rfl

private lemma rotZ_crossProduct (α : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (crossProduct (rotZ α u).ofLp (rotZ α v).ofLp) =
      rotZ α (WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)) := by
  ext i; fin_cases i
  · change (Real.sin α * u 0 + Real.cos α * u 1) * v 2 -
        u 2 * (Real.sin α * v 0 + Real.cos α * v 1) =
      Real.cos α * (u 1 * v 2 - u 2 * v 1) - Real.sin α * (u 2 * v 0 - u 0 * v 2); ring
  · change u 2 * (Real.cos α * v 0 - Real.sin α * v 1) -
        (Real.cos α * u 0 - Real.sin α * u 1) * v 2 =
      Real.sin α * (u 1 * v 2 - u 2 * v 1) + Real.cos α * (u 2 * v 0 - u 0 * v 2); ring
  · change (Real.cos α * u 0 - Real.sin α * u 1) * (Real.sin α * v 0 + Real.cos α * v 1) -
        (Real.sin α * u 0 + Real.cos α * u 1) * (Real.cos α * v 0 - Real.sin α * v 1) =
      u 0 * v 1 - u 1 * v 0
    linear_combination (Real.sin_sq_add_cos_sq α) * (u 0 * v 1 - u 1 * v 0)

private def sphereIsoEquiv (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    UnitSphere2 ≃ᵐ UnitSphere2 where
  toEquiv :=
    { toFun := Subtype.map R fun _ hy ↦ by simpa using hy
      invFun := Subtype.map R.symm fun _ hy ↦ by simpa using hy
      left_inv := fun _ ↦ Subtype.ext (R.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (R.apply_symm_apply _) }
  measurable_toFun := (R.continuous.subtype_map fun _ hy ↦ by simpa using hy).measurable
  measurable_invFun := (R.symm.continuous.subtype_map fun _ hy ↦ by simpa using hy).measurable

private lemma sphereIsoEquiv_mp (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (sphereIsoEquiv R) sphereSurfaceMeasure sphereSurfaceMeasure :=
  linearIsometryEquiv_measurePreserving R

private lemma biotSavartSphere_rotZ (α : ℝ) (ω : UnitSphere2 → ℝ) (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ ω (sphereIsoEquiv (rotZ (-α)) y)) (sphereIsoEquiv (rotZ α) x) =
      rotZ α (biotSavartSphere ω x) := by
  simp only [biotSavartSphere_def, map_smul]
  rw [← (sphereIsoEquiv_mp (rotZ α)).integral_comp']
  change -(1 / (2 * Real.pi)) • _ = -(1 / (2 * Real.pi)) • (rotZ α).toContinuousLinearEquiv _
  rw [← (rotZ α).toContinuousLinearEquiv.integral_comp_comm]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change (ω (sphereIsoEquiv (rotZ (-α)) (sphereIsoEquiv (rotZ α) y)) /
      ‖rotZ α x.1 - rotZ α y.1‖ ^ 2) •
        WithLp.toLp 2 (crossProduct (rotZ α x.1).ofLp (rotZ α y.1).ofLp) =
    rotZ α ((ω y / ‖x.1 - y.1‖ ^ 2) • WithLp.toLp 2 (crossProduct x.1.ofLp y.1.ofLp))
  rw [show sphereIsoEquiv (rotZ (-α)) (sphereIsoEquiv (rotZ α) y) = y from
    Subtype.ext (rotZ_neg_apply α y.1), ← map_sub, (rotZ α).norm_map, rotZ_crossProduct, map_smul]

private lemma exists_sphereChart1_of_ne_poles {x : UnitSphere2}
    (hx : ¬ (x.1 0 = 0 ∧ x.1 1 = 0)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ φ : ℝ, sphereChart1 θ φ = x := by
  set a := x.1 0; set b := x.1 1; set c := x.1 2
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) (show ‖x.1‖ = 1 by simp)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hr_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    exact hx ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])⟩
  have hc : -1 < c ∧ c < 1 := ⟨by nlinarith, by nlinarith⟩
  set θ := Real.arccos c
  have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨Real.arccos_pos.mpr hc.2, Real.arccos_lt_pi.mpr hc.1⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hs2 : Real.sin θ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by linarith)]; linarith
  set u := a / Real.sin θ; set v := b / Real.sin θ
  have huv : u ^ 2 + v ^ 2 = 1 := by dsimp only [u, v]; field_simp [hs.ne']; linarith
  have hu : -1 ≤ u ∧ u ≤ 1 := ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
  let φ := if 0 ≤ v then Real.arccos u else -Real.arccos u
  refine ⟨θ, hθ, φ, ?_⟩; ext i; fin_cases i
  · change Real.sin θ * Real.cos φ = a
    rw [show Real.cos φ = u by dsimp only [φ]; split_ifs <;> simp [Real.cos_arccos hu.1 hu.2]]
    dsimp only [u]; field_simp [hs.ne']
  · change Real.sin θ * Real.sin φ = b
    rw [show Real.sin φ = v by
      have hsq : 1 - u ^ 2 = v ^ 2 := by linarith
      dsimp only [φ]; split_ifs with hv
      · rw [Real.sin_arccos, hsq, Real.sqrt_sq hv]
      · rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs,
          abs_of_neg (not_le.mp hv), neg_neg]]
    dsimp only [v]; field_simp [hs.ne']
  · change Real.cos θ = c; exact Real.cos_arccos hc.1.le hc.2.le

private lemma biotSavartSphere_coordThree (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ y.1 2) x =
      WithLp.toLp 2 ![-(1 / 2 : ℝ) * x.1 1, (1 / 2 : ℝ) * x.1 0, 0] := by
  by_cases hpole : x.1 0 = 0 ∧ x.1 1 = 0
  · rw [show WithLp.toLp 2 ![-(1 / 2 : ℝ) * x.1 1, (1 / 2 : ℝ) * x.1 0, 0] = 0 by
      ext i; fin_cases i <;> simp [hpole.1, hpole.2], biotSavartSphere_def]
    set F : UnitSphere2 → EuclideanSpace ℝ (Fin 3) := fun y ↦
      (y.1 2 / ‖x.1 - y.1‖ ^ 2) • WithLp.toLp 2 (crossProduct x.1.ofLp y.1.ofLp)
    have hJ : (∫ y, F y ∂sphereSurfaceMeasure) = -(∫ y, F y ∂sphereSurfaceMeasure) := by
      rw [← integral_neg]; conv_lhs => rw [← (sphereIsoEquiv_mp reflXY).integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hJx : reflXY x.1 = x.1 := by ext i; fin_cases i <;> simp [reflXY_apply, hpole.1, hpole.2]
      have hnorm : ‖x.1 - reflXY y.1‖ = ‖x.1 - y.1‖ := by
        conv_lhs => rw [← hJx]
        rw [← map_sub, reflXY.norm_map]
      have hcross : WithLp.toLp 2 (crossProduct x.1.ofLp (reflXY y.1).ofLp) =
          -(WithLp.toLp 2 (crossProduct x.1.ofLp y.1.ofLp)) := by
        ext i; fin_cases i <;> simp [crossProduct, reflXY_apply, hpole.1, hpole.2]
      change ((reflXY y.1) 2 / ‖x.1 - reflXY y.1‖ ^ 2) •
          WithLp.toLp 2 (crossProduct x.1.ofLp (reflXY y.1).ofLp) = _
      rw [hnorm, hcross, smul_neg]; rfl
    rw [show (∫ y, F y ∂sphereSurfaceMeasure) = 0 by
      ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hJ
      simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢; linarith, smul_zero]
  · obtain ⟨θ, hθ, φ, rfl⟩ := exists_sphereChart1_of_ne_poles hpole
    have htop : eLpNorm (fun y : UnitSphere2 ↦ y.1 2) ∞ sphereSurfaceMeasure ≠ ⊤ :=
      (MemLp.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_coordThree_le_one y)).eLpNorm_ne_top
    rw [biotSavartSphere_eq_orthoGradChart (by fun_prop) htop hθ φ, orthoGradChart_def]
    simp_rw [streamFunction_coordThree, sphereChart1_coe_two]
    rw [deriv_const, show deriv (fun θ' : ℝ ↦ -(1 / 2 : ℝ) * Real.cos θ') θ =
        (1 / 2 : ℝ) * Real.sin θ by
      have h := ((Real.hasDerivAt_cos θ).const_mul (-(1 / 2 : ℝ))).deriv; linarith,
      mul_zero, neg_zero, zero_smul, zero_add]
    ext i; fin_cases i
    · change (1 / 2 : ℝ) * Real.sin θ * (-Real.sin φ) =
        -(1 / 2 : ℝ) * (Real.sin θ * Real.sin φ); ring
    · change (1 / 2 : ℝ) * Real.sin θ * Real.cos φ = (1 / 2 : ℝ) * (Real.sin θ * Real.cos φ); ring
    · change (1 / 2 : ℝ) * Real.sin θ * 0 = 0; ring

private lemma biotSavartSphere_coriolis (γ : ℝ) (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ 2 * γ * y.1 2) x =
      WithLp.toLp 2 ![-γ * x.1 1, γ * x.1 0, 0] := by
  rw [biotSavartSphere_const_mul, biotSavartSphere_coordThree]; ext i; fin_cases i <;> simp <;> ring

private lemma hasDerivAt_rotZ_mul {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {γ t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s ↦ rotZ (γ * s) (u s))
      (rotZ (γ * t) v +
        WithLp.toLp 2 ![-γ * (rotZ (γ * t) (u t)) 1, γ * (rotZ (γ * t) (u t)) 0, 0]) t := by
  have hpi_u := hasDerivAt_pi.mp <| (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hu
  have hlin : HasDerivAt (fun s ↦ γ * s) γ t := by simpa using (hasDerivAt_id t).const_mul γ
  have hcos := (Real.hasDerivAt_cos (γ * t)).comp t hlin
  have hsin := (Real.hasDerivAt_sin (γ * t)).comp t hlin
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i ↦ ?_)
  set c := Real.cos (γ * t); set s := Real.sin (γ * t); fin_cases i
  · exact ((hcos.mul (hpi_u 0)).sub (hsin.mul (hpi_u 1))).congr_deriv (by
      change (-s * γ) * u t 0 + c * v 0 - (c * γ * u t 1 + s * v 1) =
        (c * v 0 - s * v 1) + (-γ * (s * u t 0 + c * u t 1)); ring)
  · exact ((hsin.mul (hpi_u 0)).add (hcos.mul (hpi_u 1))).congr_deriv (by
      change c * γ * u t 0 + s * v 0 + ((-s * γ) * u t 1 + c * v 1) =
        (s * v 0 + c * v 1) + γ * (c * u t 0 - s * u t 1); ring)
  · exact (hpi_u 2).congr_deriv (by change v 2 = v 2 + 0; ring)

/-- Exact rotating-frame conjugacy mapping any non-rotating (`γ = 0`) `BarotropicSolution 0`
with `L^p` (`p > 2`) initial vorticity to a `BarotropicSolution γ` via rigid rotation `rotZ (γt)`
around the vertical axis (`\eqref{barotropic model}`). -/
def BarotropicSolution.toRotatingFrame (sol : BarotropicSolution 0) (γ : ℝ) {p : ℝ} (hp : 2 < p)
    (hLp : eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) :
    BarotropicSolution γ where
  absVort0 := sol.absVort0
  measurable_absVort0 := sol.measurable_absVort0
  gauss_initial := sol.gauss_initial
  flow := fun t x ↦ sphereIsoEquiv (rotZ (γ * t)) (sol.flow t x)
  flow_zero := fun x ↦ Subtype.ext (by
    ext i; fin_cases i <;> simp only [sphereIsoEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Subtype.map, sol.flow_zero, mul_zero, rotZ] <;> change _ = x.1 _ <;> simp)
  continuousOn_flow := by
    have hrot : Continuous (fun q : ℝ × UnitSphere2 ↦ sphereIsoEquiv (rotZ (γ * q.1)) q.2) := by
      refine Continuous.subtype_mk ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)) _
      fin_cases i
      · change Continuous fun q : ℝ × UnitSphere2 ↦
          Real.cos (γ * q.1) * q.2.1 0 - Real.sin (γ * q.1) * q.2.1 1; fun_prop
      · change Continuous fun q : ℝ × UnitSphere2 ↦
          Real.sin (γ * q.1) * q.2.1 0 + Real.cos (γ * q.1) * q.2.1 1; fun_prop
      · change Continuous fun q : ℝ × UnitSphere2 ↦ q.2.1 2; fun_prop
    exact hrot.comp_continuousOn (continuous_fst.continuousOn.prodMk sol.continuousOn_flow)
  measurePreserving_flow := fun t ht ↦ (sphereIsoEquiv_mp _).comp (sol.measurePreserving_flow t ht)
  bijective_flow := fun t ht ↦ (sphereIsoEquiv _).bijective.comp (sol.bijective_flow t ht)
  absVort := fun t x ↦ sol.absVort t (sphereIsoEquiv (rotZ (-(γ * t))) x)
  measurable_absVort := fun t ht ↦ (sol.measurable_absVort t ht).comp (sphereIsoEquiv _).measurable
  absVort_flow_eq := fun t ht x ↦ by
    rw [show sphereIsoEquiv (rotZ (-(γ * t))) (sphereIsoEquiv (rotZ (γ * t)) (sol.flow t x)) =
      sol.flow t x from Subtype.ext (rotZ_neg_apply (γ * t) _)]; exact sol.absVort_flow_eq t ht x
  hasDerivAt_flow := fun t ht x ↦ by
    have h0 := sol.hasDerivAt_flow t ht x; simp only [mul_zero, zero_mul, add_zero] at h0
    have h1_Lp : eLpNorm (fun y : UnitSphere2 ↦ sol.absVort t (sphereIsoEquiv (rotZ (-(γ * t))) y))
        (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ := by
      change eLpNorm (sol.absVort t ∘ sphereIsoEquiv (rotZ (-(γ * t)))) _ _ ≠ ⊤
      rw [eLpNorm_comp_measurePreserving (sol.measurable_absVort t ht).aestronglyMeasurable
        (sphereIsoEquiv_mp (rotZ (-(γ * t)))), sol.eLpNorm_absVort_eq _ ht]; exact hLp
    have h2_Lp : eLpNorm (fun y : UnitSphere2 ↦ 2 * γ * y.1 2)
        (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ := (MemLp.of_bound (by fun_prop) (2 * |γ|)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_of_le_one_right (by positivity) (abs_coordThree_le_one y))).eLpNorm_ne_top
    rw [biotSavartSphere_add_of_Lp
        (ω₁ := fun y ↦ sol.absVort t (sphereIsoEquiv (rotZ (-(γ * t))) y))
        ((sol.measurable_absVort t ht).comp (sphereIsoEquiv (rotZ (-(γ * t)))).measurable)
        (by fun_prop) hp h1_Lp h2_Lp,
      biotSavartSphere_rotZ, biotSavartSphere_coriolis]
    exact hasDerivAt_rotZ_mul (γ := γ) h0

/-- Exact zonal `L¹`-distance invariance under the rotating-frame conjugacy
`BarotropicSolution.toRotatingFrame`. -/
theorem BarotropicSolution.toRotatingFrame_zonal_l1_eq (sol : BarotropicSolution 0) (γ : ℝ)
    {p : ℝ} (hp : 2 < p)
    (hLp : eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) (t : ℝ) (f : ℝ → ℝ) :
    (∫ x : UnitSphere2,
      |(sol.toRotatingFrame γ hp hLp).vort t x -
        (f ((x : EuclideanSpace ℝ (Fin 3)) 2) + 2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2)|
      ∂sphereSurfaceMeasure) =
    ∫ x : UnitSphere2,
      |sol.vort t x - f ((x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure := by
  rw [← (sphereIsoEquiv_mp (rotZ (-(γ * t)))).integral_comp'
    (g := fun y : UnitSphere2 ↦ |sol.vort t y - f (y.1 2)|)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [BarotropicSolution.vort_def, BarotropicSolution.vort_def]
  change |sol.absVort t _ + 2 * γ * x.1 2 - (f (x.1 2) + 2 * γ * x.1 2)| =
    |sol.absVort t _ + 2 * 0 * x.1 2 - f (x.1 2)|
  congr 1; ring

/-- Explicit witness (`γ = 2`, `f(z) = z² - 1/3`) showing that strict monotonicity of the relative
vorticity profile `ω_⋆(x) = f(x₃) + 2γ x₃` on `[-1, 1]` does not imply monotonicity (nor
antitonicity) of the absolute vorticity profile `ζ_⋆(x) = f(x₃)`, even under the Gauss zero-mean
constraint. -/
theorem exists_strictMono_relVort_not_monotone_absVort :
    ∃ (γ : ℝ) (f : ℝ → ℝ),
      Continuous f ∧
      SatisfiesGaussConstraint (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2)) ∧
      StrictMonoOn (fun z : ℝ ↦ f z + 2 * γ * z) (Set.Icc (-1 : ℝ) 1) ∧
      ¬ MonotoneOn f (Set.Icc (-1 : ℝ) 1) ∧ ¬ AntitoneOn f (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨2, fun z ↦ z ^ 2 - 1 / 3, by fun_prop, ?_, ?_, ?_, ?_⟩
  · change ∫ x : UnitSphere2, (x.1 2 ^ 2 - 1 / 3) ∂sphereSurfaceMeasure = 0
    rw [integral_zonal_coordThree (g := fun z : ℝ ↦ z ^ 2 - 1 / 3) (by fun_prop),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_pow, intervalIntegral.integral_const]; norm_num
  · intro a ha b hb hab; dsimp only; nlinarith [ha.1, hb.1]
  · intro h; have := h (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num); norm_num at this
  · intro h; have := h (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num); norm_num at this

end Papers.arxiv_2505_12197
