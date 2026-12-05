module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries
public import Papers.arxiv_2511_18025.CSDP

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# CSDP Generalizations of Pure DP and ADP (Lemma 1 and Appendix A)

This module formalizes Lemma 1 and Appendix A of Luo, Zhang, Xu, Chen, and Huang,
*Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`), under standard Lean axioms:

1. **Time-slice independence (`HasIndependentSlices`)**:
   Factorization `sliceMarginal_of_hasIndependentSlices`, invariance of other slices under
   conditioning `condDatabasePMF_map_eval_of_ne_of_hasIndependentSlices`, fresh-data global CSDP
   `franMechanism_fresh_isCSDP_of_indep`, and explicit product/uniform database priors
   `independentProductPMF` and `uniformDatabasePMF`.
2. **Generalization of pure DP (Lemma 1, Part 1)**:
   Slot-$t$, single-slot, and independent-slice equivalences `isCSDPAt_slice_iff_isPureDP`,
   `isCSDP_slice_iff_isPureDP_of_subsingleton`, and `isCSDP_slice_iff_isPureDP`, plus the
   scope/boundary illustration `lemma1_independent_past_slice_counterexample` clarifying why
   global `IsCSDP` in Definition 6 quantifies over all time slots `t` rather than a single slot
   `IsCSDPAt 1`, and why `isCSDP_slice_iff_isPureDP` states its single-slice mechanism and
   full-support hypotheses explicitly.
3. **Generalization of ADP (Lemma 1, Part 2 and Appendix A)**:
   Reduction between temporal-only `IsCSDP` and `IsADP` (`isCSDP_of_forall_isADP_temporal`,
   `isADP_of_isCSDP_temporal`, `isCSDP_temporal_iff_forall_isADP`,
   `isCSDP_temporal_sup_of_isADP`), product factorization `condSliceToZero_eq_pi_condSourceZeroPMF`
   under `HasIndependentSources`, and the resulting TV leakage bound
   `isCSDP_temporal_of_hasIndependentSources_tv`.
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Lemma 1: Generalizations of DP and ADP (Section IV.B and Appendix A) -/

section Lemma1

/-- Time-slice independence of a joint database distribution $\pi$: the joint PMF factors as a
product of single-slot PMFs over $u : \mathrm{Fin}\,T$. -/
def HasIndependentSlices {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) : Prop :=
  ∃ π_slice : Fin T → PMF (Fin s → 𝒳), ∀ X, π X = ∏ u : Fin T, π_slice u (X u)

/-- Unfolding formula for `HasIndependentSlices`. -/
lemma hasIndependentSlices_def {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) :
    HasIndependentSlices π =
      (∃ π_slice : Fin T → PMF (Fin s → 𝒳), ∀ X, π X = ∏ u : Fin T, π_slice u (X u)) := by rfl

/-- Characterization of `HasIndependentSlices`. -/
@[simp, grind =]
lemma hasIndependentSlices_iff {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) :
    HasIndependentSlices π ↔
      ∃ π_slice : Fin T → PMF (Fin s → 𝒳), ∀ X, π X = ∏ u : Fin T, π_slice u (X u) := Iff.rfl

private lemma pmf_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, p a = 1 := by
  exact (tsum_fintype fun a ↦ p a).symm.trans p.tsum_coe

/-- When $\pi$ factors across time slices via `π_slice`, `sliceMarginal π t` equals `π_slice t`. -/
lemma sliceMarginal_of_hasIndependentSlices {𝒳 : Type*} [Finite 𝒳] {s T : ℕ}
    {π : PMF (Fin T → Fin s → 𝒳)} {π_slice : Fin T → PMF (Fin s → 𝒳)}
    (hIndep : ∀ X, π X = ∏ u : Fin T, π_slice u (X u)) (t : Fin T) :
    sliceMarginal π t = π_slice t := by
  classical
  let _ := Fintype.ofFinite 𝒳
  ext x_t
  rw [sliceMarginal_apply_sum]
  let w : Fin T → (Fin s → 𝒳) → ℝ≥0∞ :=
    fun u x ↦ if u = t then (if x = x_t then π_slice t x_t else 0) else π_slice u x
  have hterm : ∀ X : Fin T → Fin s → 𝒳,
      {Y | Y t = x_t}.indicator π X = ∏ u : Fin T, w u (X u) := fun X ↦ by
    by_cases hX : X t = x_t
    · rw [Set.indicator_of_mem hX, hIndep]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases hu : u = t
      · subst hu; simp [w, hX]
      · simp [w, hu]
    · rw [Set.indicator_of_notMem hX]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [w, hX])).symm
  simp_rw [hterm, ← Fintype.prod_sum w]
  have hprod : ∀ u : Fin T, (∑ x : Fin s → 𝒳, w u x) = if u = t then π_slice t x_t else 1 := by
    intro u
    by_cases hu : u = t
    · subst hu; simp [w]
    · simp [w, hu, pmf_sum_eq_one]
  simp [hprod]

/-- Under time-slice independence, conditioning on a different slot $t' \neq t$ leaves the
marginal distribution at slot $t$ unchanged. -/
theorem condDatabasePMF_map_eval_of_ne_of_hasIndependentSlices {𝒳 : Type*} [Finite 𝒳]
    {s T : ℕ} {π : PMF (Fin T → Fin s → 𝒳)} (hIndep : HasIndependentSlices π)
    {t t' : Fin T} (hne : t ≠ t') (x_t' : Fin s → 𝒳) (hx' : sliceMarginal π t' x_t' ≠ 0) :
    (condDatabasePMF π t' x_t' hx').map (fun X ↦ X t) = sliceMarginal π t := by
  classical
  let _ := Fintype.ofFinite 𝒳
  obtain ⟨π_slice, hfac⟩ := hIndep
  have ht_eq := sliceMarginal_of_hasIndependentSlices hfac t
  have ht'_eq := sliceMarginal_of_hasIndependentSlices hfac t'
  have hm_ne_zero : π_slice t' x_t' ≠ 0 := ht'_eq ▸ hx'
  have hm_ne_top : π_slice t' x_t' ≠ ⊤ := (π_slice t').apply_ne_top x_t'
  ext y
  rw [PMF.map_apply, tsum_fintype, ht_eq]
  let w : Fin T → (Fin s → 𝒳) → ℝ≥0∞ := fun u x ↦
    if u = t' then (if x = x_t' then π_slice t' x_t' else 0)
    else if u = t then (if x = y then π_slice t y else 0)
    else π_slice u x
  trans (∑ X : Fin T → Fin s → 𝒳, (∏ u : Fin T, w u (X u)) * (π_slice t' x_t')⁻¹)
  · refine Finset.sum_congr rfl fun X _ ↦ ?_
    split_ifs with h
    · have hXt : X t = y := h.symm
      by_cases hXt' : X t' = x_t'
      · rw [condDatabasePMF_apply_of_eq _ _ _ _ hXt', ht'_eq, hfac, div_eq_mul_inv]
        congr 1
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        by_cases hu' : u = t'
        · subst hu'; simp [w, hXt']
        · by_cases hu : u = t
          · subst hu; simp [w, hu', hXt]
          · simp [w, hu', hu]
      · rw [condDatabasePMF_apply_of_ne _ _ _ _ hXt',
          Finset.prod_eq_zero (Finset.mem_univ t') (by simp [w, hXt']), zero_mul]
    · have hXt : X t ≠ y := Ne.symm h
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [w, hne, hXt]), zero_mul]
  rw [← Finset.sum_mul, ← Fintype.prod_sum w]
  have hprod : ∀ u : Fin T, (∑ x : Fin s → 𝒳, w u x) =
      if u = t' then π_slice t' x_t' else if u = t then π_slice t y else 1 := fun u ↦ by
    by_cases hu' : u = t'
    · subst hu'; simp [w]
    · by_cases hu : u = t
      · subst hu; simp [w, hu']
      · simp [w, hu', hu, pmf_sum_eq_one]
  simp_rw [hprod]
  have hmul :
      (∏ u : Fin T, if u = t' then π_slice t' x_t' else if u = t then π_slice t y else 1) =
        π_slice t' x_t' * π_slice t y := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t')]
    simp only [↓reduceIte]
    congr 1
    rw [← Finset.mul_prod_erase (Finset.univ.erase t') _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)]
    have he1 : ∀ u ∈ (Finset.univ.erase t').erase t,
        (if u = t' then π_slice t' x_t' else if u = t then π_slice t y else 1) = 1 := fun u hu ↦ by
      have h1 : u ≠ t := (Finset.mem_erase.mp hu).1
      have h2 : u ≠ t' := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      simp [h1, h2]
    rw [Finset.prod_congr rfl he1, Finset.prod_const_one, mul_one]
    simp [hne]
  rw [hmul, mul_comm (π_slice t' x_t'), mul_assoc, ENNReal.mul_inv_cancel hm_ne_zero hm_ne_top,
    mul_one]

/-- Fresh-data FRAN satisfies global $(\varepsilon_C, \Lambda)$-CSDP whenever every distribution
in $\Lambda$ is independent across time slices. -/
theorem franMechanism_fresh_isCSDP_of_indep {𝒳 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C) (hf : HasL1Sensitivity HammingDistOne f Δ)
    (t : Fin T) (h0 : ∀ _ : Fin s, 0 ≤ t.1) (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hΛ : ∀ π ∈ Λ, HasIndependentSlices π) :
    IsCSDP (franMechanism f Δ ε_C t (fun _ ↦ 0) h0) ε_C Λ := by
  rw [isCSDP_iff]
  intro π hπ t' x_t' x'_t' hHam hx hx'
  by_cases ht : t' = t
  · subst ht
    exact (isCSDPAt_iff _ _ _ _).mp
      (franMechanism_fresh_isCSDPAt f hΔ hε hf t' h0 Λ) π hπ x_t' x'_t' hHam hx hx'
  · have hM (u : Fin s → 𝒳) (hu : sliceMarginal π t' u ≠ 0) :
        condMechanismOutput π (franMechanism f Δ ε_C t (fun _ ↦ 0) h0) t' u hu =
          (sliceMarginal π t).toMeasure.bind (laplaceMechanism f Δ ε_C) := by
      have hfun : franAgedSnapshot (𝒳 := 𝒳) t (fun _ ↦ 0) h0 = fun X ↦ X t :=
        funext (franAgedSnapshot_zero t h0)
      rw [franMechanism_def, condMechanismOutput_map_bind π t' u hu
        (franAgedSnapshot t (fun _ ↦ 0) h0) (measurable_franAgedSnapshot t (fun _ ↦ 0) h0)
        (laplaceMechanism f Δ ε_C) (measurable_of_countable _), hfun,
        condDatabasePMF_map_eval_of_ne_of_hasIndependentSlices (hΛ π hπ) (Ne.symm ht) u hu]
    rw [hM x_t' hx, hM x'_t' hx']
    have _ : IsProbabilityMeasure ((sliceMarginal π t).toMeasure.bind (laplaceMechanism f Δ ε_C)) :=
      isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (ae_of_all _ fun _ ↦ isProbabilityMeasure_laplaceMechanism f hΔ hε _)
    exact isApproxIndistinguishable_refl _ hε.le le_rfl

private lemma independentProductPMF_sum {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) :
    ∑ X : Fin T → Fin s → 𝒳, ∏ u : Fin T, ∏ i : Fin s, p u i (X u i) = 1 := by
  rw [← Fintype.prod_sum (fun u (x : Fin s → 𝒳) ↦ ∏ i : Fin s, p u i (x i))]
  refine Finset.prod_eq_one fun u _ ↦ ?_
  rw [← Fintype.prod_sum (fun i (a : 𝒳) ↦ p u i a)]
  exact Finset.prod_eq_one fun i _ ↦ pmf_sum_eq_one (p u i)

/-- Concrete product distribution over independent single-entry marginals `p u i : PMF 𝒳`. -/
noncomputable def independentProductPMF {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) : PMF (Fin T → Fin s → 𝒳) :=
  PMF.ofFintype (fun X ↦ ∏ u : Fin T, ∏ i : Fin s, p u i (X u i))
    (independentProductPMF_sum p)

/-- Unfolding formula for `independentProductPMF`. -/
lemma independentProductPMF_def {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) :
    (⇑(independentProductPMF p) : (Fin T → Fin s → 𝒳) → ℝ≥0∞) =
      fun X ↦ ∏ u : Fin T, ∏ i : Fin s, p u i (X u i) := by rfl

/-- Pointwise evaluation formula for `independentProductPMF`. -/
@[simp, grind =]
lemma independentProductPMF_apply {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) (X : Fin T → Fin s → 𝒳) :
    independentProductPMF p X = ∏ u : Fin T, ∏ i : Fin s, p u i (X u i) := by rfl

/-- `independentProductPMF` has independent time slices. -/
lemma hasIndependentSlices_independentProductPMF {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) : HasIndependentSlices (independentProductPMF p) := by
  refine ⟨fun u ↦ PMF.ofFintype (fun x : Fin s → 𝒳 ↦ ∏ i : Fin s, p u i (x i)) (by
    rw [← Fintype.prod_sum (fun i (a : 𝒳) ↦ p u i a)]
    exact Finset.prod_eq_one fun i _ ↦ pmf_sum_eq_one (p u i)), fun _ ↦ rfl⟩

/-- Time-$t$ marginal of `independentProductPMF p` factors as the product of `p t i`. -/
lemma sliceMarginal_independentProductPMF {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) (t : Fin T) (x_t : Fin s → 𝒳) :
    sliceMarginal (independentProductPMF p) t x_t = ∏ i : Fin s, p t i (x_t i) := by
  let π_slice : Fin T → PMF (Fin s → 𝒳) := fun u ↦
    PMF.ofFintype (fun x : Fin s → 𝒳 ↦ ∏ i : Fin s, p u i (x i)) (by
      rw [← Fintype.prod_sum (fun i (a : 𝒳) ↦ p u i a)]
      exact Finset.prod_eq_one fun i _ ↦ pmf_sum_eq_one (p u i))
  have hfac : ∀ X : Fin T → Fin s → 𝒳,
      independentProductPMF p X = ∏ u : Fin T, π_slice u (X u) := fun _ ↦ rfl
  rw [sliceMarginal_of_hasIndependentSlices hfac t]
  rfl

/-- Positivity of single-entry marginals implies full time-$t$ marginal support for
`independentProductPMF p`. -/
lemma sliceMarginal_independentProductPMF_ne_zero {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) (hp : ∀ u i a, p u i a ≠ 0) (t : Fin T)
    (x_t : Fin s → 𝒳) : sliceMarginal (independentProductPMF p) t x_t ≠ 0 := by
  rw [sliceMarginal_independentProductPMF, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ hp t i (x_t i)

private lemma uniformEntry_sum (𝒳 : Type*) [Fintype 𝒳] [Nonempty 𝒳] :
    ∑ _ : 𝒳, (Fintype.card 𝒳 : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Uniform independent database distribution over a finite nonempty alphabet $\mathcal{X}$. -/
noncomputable def uniformDatabasePMF {𝒳 : Type*} [Fintype 𝒳] [Nonempty 𝒳] {s T : ℕ} :
    PMF (Fin T → Fin s → 𝒳) :=
  independentProductPMF fun _ _ ↦ PMF.ofFintype (fun _ : 𝒳 ↦ (Fintype.card 𝒳 : ℝ≥0∞)⁻¹)
    (uniformEntry_sum 𝒳)

/-- Unfolding formula for `uniformDatabasePMF`. -/
lemma uniformDatabasePMF_def {𝒳 : Type*} [Fintype 𝒳] [Nonempty 𝒳] {s T : ℕ} :
    (⇑(uniformDatabasePMF (𝒳 := 𝒳) (s := s) (T := T)) : (Fin T → Fin s → 𝒳) → ℝ≥0∞) =
      fun _ ↦ ∏ _ : Fin T, ∏ _ : Fin s, (Fintype.card 𝒳 : ℝ≥0∞)⁻¹ := by rfl

/-- Pointwise evaluation formula for `uniformDatabasePMF`. -/
@[simp, grind =]
lemma uniformDatabasePMF_apply {𝒳 : Type*} [Fintype 𝒳] [Nonempty 𝒳] {s T : ℕ}
    (X : Fin T → Fin s → 𝒳) :
    uniformDatabasePMF X = ((Fintype.card 𝒳 : ℝ≥0∞)⁻¹) ^ (T * s) := by
  change (∏ _ : Fin T, ∏ _ : Fin s, (Fintype.card 𝒳 : ℝ≥0∞)⁻¹) = _
  simp [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

/-- `uniformDatabasePMF` has independent time slices. -/
lemma hasIndependentSlices_uniformDatabasePMF {𝒳 : Type*} [Fintype 𝒳] [Nonempty 𝒳]
    {s T : ℕ} : HasIndependentSlices (uniformDatabasePMF (𝒳 := 𝒳) (s := s) (T := T)) :=
  hasIndependentSlices_independentProductPMF _

/-- `uniformDatabasePMF` has strictly positive slice marginals at every slot $t$ and snapshot
$x_t$. -/
lemma sliceMarginal_uniformDatabasePMF_ne_zero {𝒳 : Type*} [Fintype 𝒳] [Nonempty 𝒳]
    {s T : ℕ} (t : Fin T) (x_t : Fin s → 𝒳) :
    sliceMarginal (uniformDatabasePMF (𝒳 := 𝒳) (s := s) (T := T)) t x_t ≠ 0 :=
  sliceMarginal_independentProductPMF_ne_zero _ (fun _ _ _ ↦ by simp [ENNReal.natCast_ne_top]) t x_t

/-- Conditioning a mechanism $M(X) = M_0(X_t)$ on $X_t = x_t$ recovers $M_0(x_t)$ directly. -/
theorem condMechanismOutput_slice {𝒳 Y : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ}
    (π : PMF (Fin T → Fin s → 𝒳)) (M₀ : (Fin s → 𝒳) → Measure Y) (t : Fin T)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    condMechanismOutput π (fun X ↦ M₀ (X t)) t x_t hx = M₀ x_t := by
  have hg : Measurable (fun X : Fin T → Fin s → 𝒳 ↦ X t) := measurable_pi_apply t
  have hM₀ : Measurable M₀ := measurable_of_countable M₀
  rw [condMechanismOutput_map_bind π t x_t hx (fun X ↦ X t) hg M₀ hM₀,
    condDatabasePMF_map_eval_self, PMF.toMeasure_pure, Measure.dirac_bind hM₀]

/-- **Lemma 1, Part 1 (slot-$t$ form)**: for any slice mechanism $M(X) = M_0(X_t)$ and any
family $\Lambda$ containing a distribution with full time-$t$ support,
$(\varepsilon_S, \Lambda)$-`IsCSDPAt t` is equivalent to pure $\varepsilon_S$-DP of $M_0$ under
`HammingDistOne`. -/
theorem isCSDPAt_slice_iff_isPureDP {𝒳 Y : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} (t : Fin T)
    (M₀ : (Fin s → 𝒳) → Measure Y) (ε_S : ℝ) (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hFull : ∃ π ∈ Λ, ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0) :
    IsCSDPAt t (fun X ↦ M₀ (X t)) ε_S Λ ↔ IsPureDPAdj HammingDistOne M₀ ε_S := by
  rw [isCSDPAt_iff, isPureDPAdj_iff]
  constructor
  · intro h x_t x'_t hHam
    obtain ⟨π, hπ, hSupp⟩ := hFull
    have hInd := h π hπ x_t x'_t hHam (hSupp x_t) (hSupp x'_t)
    rwa [condMechanismOutput_slice, condMechanismOutput_slice] at hInd
  · intro hDP π _ x_t x'_t hHam hx hx'
    rw [condMechanismOutput_slice, condMechanismOutput_slice]
    exact hDP hHam

/-- **Lemma 1, Part 1 (single-slot horizon)**: when `[Subsingleton (Fin T)]` ($T = 1$),
$(\varepsilon_S, \Lambda)$-CSDP of $M(X) = M_0(X_t)$ is equivalent to pure $\varepsilon_S$-DP of
$M_0$ whenever $\Lambda$ contains a full-support distribution. -/
theorem isCSDP_slice_iff_isPureDP_of_subsingleton {𝒳 Y : Type*} [Countable 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ}
    [Subsingleton (Fin T)] (t : Fin T) (M₀ : (Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hFull : ∃ π ∈ Λ, ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0) :
    IsCSDP (fun X ↦ M₀ (X t)) ε_S Λ ↔ IsPureDPAdj HammingDistOne M₀ ε_S := by
  rw [isCSDP_iff_forall_isCSDPAt]
  refine ⟨fun h ↦ (isCSDPAt_slice_iff_isPureDP t M₀ ε_S Λ hFull).mp (h t), fun hDP t' ↦ ?_⟩
  obtain rfl : t' = t := Subsingleton.elim t' t
  exact (isCSDPAt_slice_iff_isPureDP t' M₀ ε_S Λ hFull).mpr hDP

/-- **Lemma 1, Part 1 (independent distributions)**: if every $\pi \in \Lambda$ has independent
time slices, $\Lambda$ has a full time-$t$ support witness, $M_0$ outputs finite measures, and
$\varepsilon_S \ge 0$, then $(\varepsilon_S, \Lambda)$-CSDP of $M(X) = M_0(X_t)$ is equivalent to
pure $\varepsilon_S$-DP of $M_0$ under `HammingDistOne`. -/
theorem isCSDP_slice_iff_isPureDP {𝒳 Y : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} (t : Fin T)
    (M₀ : (Fin s → 𝒳) → Measure Y) (hMfin : ∀ x, IsFiniteMeasure (M₀ x))
    {ε_S : ℝ} (hε : 0 ≤ ε_S) (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hIndep : ∀ π ∈ Λ, HasIndependentSlices π)
    (hFull : ∃ π ∈ Λ, ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0) :
    IsCSDP (fun X ↦ M₀ (X t)) ε_S Λ ↔ IsPureDPAdj HammingDistOne M₀ ε_S := by
  let _ := Fintype.ofFinite 𝒳
  rw [isCSDP_iff_forall_isCSDPAt]
  constructor
  · intro h
    exact (isCSDPAt_slice_iff_isPureDP t M₀ ε_S Λ hFull).mp (h t)
  · intro hDP t'
    by_cases ht : t' = t
    · subst ht; exact (isCSDPAt_slice_iff_isPureDP t' M₀ ε_S Λ hFull).mpr hDP
    · rw [isCSDPAt_iff]
      intro π hπ x_t' x'_t' hHam hx hx'
      have hM (u : Fin s → 𝒳) (hu : sliceMarginal π t' u ≠ 0) :
          condMechanismOutput π (fun X ↦ M₀ (X t)) t' u hu =
            (sliceMarginal π t).toMeasure.bind M₀ := by
        rw [condMechanismOutput_map_bind π t' u hu (fun X ↦ X t) (measurable_pi_apply t) M₀
          (measurable_of_countable _),
          condDatabasePMF_map_eval_of_ne_of_hasIndependentSlices (hIndep π hπ) (Ne.symm ht) u hu]
      rw [hM x_t' hx, hM x'_t' hx']
      have _ : IsFiniteMeasure ((sliceMarginal π t).toMeasure.bind M₀) := by
        refine ⟨?_⟩
        rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable,
          lintegral_countable', tsum_fintype]
        simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        refine ENNReal.sum_lt_top.mpr fun x _ ↦ ?_
        exact ENNReal.mul_lt_top (measure_lt_top (M₀ x) _)
          ((sliceMarginal π t).apply_ne_top x).lt_top
      exact isApproxIndistinguishable_refl _ hε le_rfl

/-- **Scope/boundary illustration for Lemma 1, Part 1**: for $T = 2$, $s = 1$, $\mathcal{X} =
\mathrm{Bool}$, under the uniform independent prior $\pi_{\mathrm{unif}}$, the past-slice
mechanism $M(X) = \delta_{X_0}$ satisfies single-slot `IsCSDPAt 1` at privacy budget $0$, yet
fails $\varepsilon$-pure DP under `ExactTimeNeighboring 0` and global `IsCSDP` under
$\{\pi_{\mathrm{unif}}\}$ for every $\varepsilon \in \mathbb{R}$. This illustrates why global
`IsCSDP` in Definition 6 quantifies over all time slots $t$ (cannot be inferred from `IsCSDPAt 1`
alone) and why `isCSDP_slice_iff_isPureDP` states its single-slice mechanism and full-support
hypotheses explicitly. -/
theorem lemma1_independent_past_slice_counterexample :
    let π_unif : PMF (Fin 2 → Fin 1 → Bool) := uniformDatabasePMF
    let M : (Fin 2 → Fin 1 → Bool) → Measure (Fin 1 → Bool) := fun X ↦ Measure.dirac (X 0)
    (∀ (x₁ x'₁ : Fin 1 → Bool), HammingDistOne x₁ x'₁ →
      ∀ (hx : sliceMarginal π_unif 1 x₁ ≠ 0) (hx' : sliceMarginal π_unif 1 x'₁ ≠ 0),
        IsApproxIndistinguishable 0 0
          (condMechanismOutput π_unif M 1 x₁ hx)
          (condMechanismOutput π_unif M 1 x'₁ hx')) ∧
      IsCSDPAt 1 M 0 {π_unif} ∧
      (∀ ε : ℝ, ¬ IsPureDPAdj (ExactTimeNeighboring 0) M ε) ∧
      (∀ ε : ℝ, ¬ IsCSDP M ε {π_unif}) := by
  intro π_unif M
  have hCSDP1 : IsCSDPAt 1 M 0 {π_unif} := by
    rw [isCSDPAt_iff]
    intro π hπ x₁ x'₁ _ hx hx'
    rcases hπ with rfl
    have hM (u : Fin 1 → Bool) (hu : sliceMarginal π_unif 1 u ≠ 0) :
        condMechanismOutput π_unif M 1 u hu =
          (sliceMarginal π_unif 0).toMeasure.bind Measure.dirac := by
      rw [condMechanismOutput_map_bind π_unif 1 u hu (fun X ↦ X 0) (measurable_pi_apply 0)
        Measure.dirac Measure.measurable_dirac,
        condDatabasePMF_map_eval_of_ne_of_hasIndependentSlices
          hasIndependentSlices_uniformDatabasePMF (by decide) u hu]
    rw [hM x₁ hx, hM x'₁ hx', Measure.bind_dirac]
    exact isApproxIndistinguishable_zero_zero_refl _
  have hNoDP : ∀ ε : ℝ, ¬ IsPureDPAdj (ExactTimeNeighboring 0) M ε := by
    intro ε hDP
    let X : Fin 2 → Fin 1 → Bool := fun _ _ ↦ true
    let X' : Fin 2 → Fin 1 → Bool := Function.update X 0 (fun _ ↦ false)
    have hHam : HammingDistOne (X 0) (X' 0) :=
      (hammingDistOne_iff _ _).mpr ⟨0, by simp [X, X'], fun i hi ↦ absurd (Fin.eq_zero i) hi⟩
    have hExact : ExactTimeNeighboring 0 X X' := exactTimeNeighboring_update_slice X 0 hHam
    let E : Set (Fin 1 → Bool) := {fun _ ↦ true}
    have hInd := ((isPureDPAdj_iff _ _ _).mp hDP hExact).approxIndistinguishableReal
      (MeasurableSet.singleton (fun _ : Fin 1 ↦ true))
    have h1 : (M X).real E ≤ Real.exp ε * (M X').real E := by simpa [add_zero] using hInd.1
    have hne : X' 0 ∉ E := fun h ↦ Bool.false_ne_true (congrFun h 0)
    have hmem : X 0 ∈ E := rfl
    have hX0 : (M X).real E = 1 := by
      rw [measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_of_mem hmem]
      simp
    have hX'0 : (M X').real E = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_of_notMem hne]
      simp
    rw [hX0, hX'0, mul_zero] at h1
    linarith
  have hNoCSDP : ∀ ε : ℝ, ¬ IsCSDP M ε {π_unif} := by
    intro ε hCSDP
    let x₀ : Fin 1 → Bool := fun _ ↦ true
    let x'₀ : Fin 1 → Bool := fun _ ↦ false
    have hHam : HammingDistOne x₀ x'₀ :=
      (hammingDistOne_iff _ _).mpr ⟨0, by simp [x₀, x'₀], fun i hi ↦ absurd (Fin.eq_zero i) hi⟩
    have hInd := (isCSDP_iff _ _ _).mp hCSDP π_unif rfl 0 x₀ x'₀ hHam
      (sliceMarginal_uniformDatabasePMF_ne_zero 0 x₀)
      (sliceMarginal_uniformDatabasePMF_ne_zero 0 x'₀)
    rw [condMechanismOutput_slice, condMechanismOutput_slice] at hInd
    have h1 : (M (fun _ ↦ x₀)).real {x₀} ≤ Real.exp ε * (M (fun _ ↦ x'₀)).real {x₀} := by
      simpa [M, add_zero] using (hInd.approxIndistinguishableReal (MeasurableSet.singleton x₀)).1
    have hne : x'₀ ≠ x₀ := fun h ↦ Bool.false_ne_true (congrFun h 0)
    have hX0 : (M (fun _ ↦ x₀)).real {x₀} = 1 := by
      rw [measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_of_mem rfl]
      simp
    have hX'0 : (M (fun _ ↦ x'₀)).real {x₀} = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_of_notMem hne]
      simp
    rw [hX0, hX'0, mul_zero] at h1
    linarith
  exact ⟨fun x₁ x'₁ hHam hx hx' ↦ (isCSDPAt_iff _ _ _ _).mp hCSDP1 π_unif rfl x₁ x'₁ hHam hx hx',
    hCSDP1, hNoDP, hNoCSDP⟩

/-! #### Lemma 1, Part 2: Temporal-only correlations and ADP reduction -/

/-- Source-level independence of a joint database distribution $\pi$: the joint PMF factors as a
product of single-source trajectory PMFs $\pi_{\mathrm{src}}^{(i)}$ over $i : \mathrm{Fin}\,s$. -/
def HasIndependentSources {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) : Prop :=
  ∃ π_src : Fin s → PMF (Fin T → 𝒳), ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i)

/-- Unfolding formula for `HasIndependentSources`. -/
lemma hasIndependentSources_def {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) :
    HasIndependentSources π =
      (∃ π_src : Fin s → PMF (Fin T → 𝒳),
        ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i)) := by rfl

/-- Characterization of `HasIndependentSources`. -/
@[simp, grind =]
lemma hasIndependentSources_iff {𝒳 : Type*} {s T : ℕ} (π : PMF (Fin T → Fin s → 𝒳)) :
    HasIndependentSources π ↔
      ∃ π_src : Fin s → PMF (Fin T → 𝒳),
        ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i) := Iff.rfl

/-- `independentProductPMF p` has independent sources. -/
lemma hasIndependentSources_independentProductPMF {𝒳 : Type*} [Fintype 𝒳] {s T : ℕ}
    (p : Fin T → Fin s → PMF 𝒳) : HasIndependentSources (independentProductPMF p) := by
  refine ⟨fun i ↦ PMF.ofFintype (fun seq : Fin T → 𝒳 ↦ ∏ u : Fin T, p u i (seq u)) (by
    rw [← Fintype.prod_sum (fun u (a : 𝒳) ↦ p u i a)]
    exact Finset.prod_eq_one fun u _ ↦ pmf_sum_eq_one (p u i)), fun X ↦ ?_⟩
  rw [independentProductPMF_apply, Finset.prod_comm]
  rfl

/-- Conditional distribution of the initial snapshot $X_0$ given $X_t = x_t$ under a prior $\pi$
with full time-$t$ marginal support. -/
noncomputable def condSliceToZero {𝒳 : Type*} [MeasurableSpace 𝒳] {s T : ℕ} [NeZero T]
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (hSupp : ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0)
    (x_t : Fin s → 𝒳) : Measure (Fin s → 𝒳) :=
  ((condDatabasePMF π t x_t (hSupp x_t)).map (fun X ↦ X 0)).toMeasure

/-- Unfolding formula for `condSliceToZero`. -/
lemma condSliceToZero_def {𝒳 : Type*} [MeasurableSpace 𝒳] {s T : ℕ} [NeZero T]
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (hSupp : ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0) :
    condSliceToZero π t hSupp =
      fun x_t ↦ ((condDatabasePMF π t x_t (hSupp x_t)).map (fun X ↦ X 0)).toMeasure := by rfl

/-- Evaluation formula for `condSliceToZero`. -/
@[simp, grind =]
lemma condSliceToZero_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {s T : ℕ} [NeZero T]
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (hSupp : ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0)
    (x_t : Fin s → 𝒳) :
    condSliceToZero π t hSupp x_t =
      ((condDatabasePMF π t x_t (hSupp x_t)).map (fun X ↦ X 0)).toMeasure := by rfl

/-- `condSliceToZero π t hSupp x_t` is a probability measure. -/
scoped instance isProbabilityMeasure_condSliceToZero {𝒳 : Type*} [MeasurableSpace 𝒳]
    {s T : ℕ} [NeZero T] (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (hSupp : ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0) (x_t : Fin s → 𝒳) :
    IsProbabilityMeasure (condSliceToZero π t hSupp x_t) := by
  rw [condSliceToZero_apply]
  infer_instance

/-- Marginal PMF of a single source's trajectory at time slot $t$. -/
noncomputable def sourceSliceMarginal {𝒳 : Type*} {T : ℕ} (σ : PMF (Fin T → 𝒳))
    (t : Fin T) : PMF 𝒳 :=
  σ.map (fun seq ↦ seq t)

/-- Unfolding formula for `sourceSliceMarginal`. -/
lemma sourceSliceMarginal_def {𝒳 : Type*} {T : ℕ} (σ : PMF (Fin T → 𝒳)) (t : Fin T) :
    sourceSliceMarginal σ t = σ.map (fun seq ↦ seq t) := by rfl

/-- Pointwise evaluation formula for `sourceSliceMarginal`. -/
@[simp, grind =]
lemma sourceSliceMarginal_apply {𝒳 : Type*} {T : ℕ} (σ : PMF (Fin T → 𝒳)) (t : Fin T)
    (a : 𝒳) :
    sourceSliceMarginal σ t a = ∑' seq : Fin T → 𝒳, {s | s t = a}.indicator σ seq := by
  classical
  rw [sourceSliceMarginal_def, PMF.map_apply]
  refine tsum_congr fun seq ↦ ?_
  by_cases h : seq t = a
  · simp [h]
  · simp [h, Ne.symm h]

private lemma condSourceZeroPMF_sum {𝒳 : Type*} [Fintype 𝒳] {T : ℕ} [NeZero T]
    (σ : PMF (Fin T → 𝒳)) (t : Fin T) (a : 𝒳) (ha : sourceSliceMarginal σ t a ≠ 0) :
    ∑ y : 𝒳,
      (∑ seq : Fin T → 𝒳, {s | s 0 = y ∧ s t = a}.indicator σ seq) /
        sourceSliceMarginal σ t a = 1 := by
  classical
  have ha_top : sourceSliceMarginal σ t a ≠ ⊤ := (sourceSliceMarginal σ t).apply_ne_top a
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum :
      (∑ y : 𝒳, ∑ seq : Fin T → 𝒳, {s | s 0 = y ∧ s t = a}.indicator σ seq) =
        sourceSliceMarginal σ t a := by
    rw [Finset.sum_comm]
    have hinner : ∀ seq : Fin T → 𝒳,
        (∑ y : 𝒳, {s | s 0 = y ∧ s t = a}.indicator σ seq) =
          {s | s t = a}.indicator σ seq := fun seq ↦ by
      by_cases hseq : seq t = a
      · rw [Set.indicator_of_mem hseq]
        refine (Finset.sum_eq_single (seq 0) (fun y _ hy ↦ ?_) (by simp)).trans ?_
        · rw [Set.indicator_of_notMem]
          exact fun h ↦ hy h.1.symm
        · rw [Set.indicator_of_mem]
          exact ⟨rfl, hseq⟩
      · rw [Set.indicator_of_notMem hseq]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [Set.indicator_of_notMem]
        exact fun h ↦ hseq h.2
    trans sourceSliceMarginal σ t a
    · rw [sourceSliceMarginal_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun seq _ ↦ hinner seq
    · rfl
  rw [hsum, ENNReal.mul_inv_cancel ha ha_top]

/-- Conditional distribution of a single source's initial value $X^{(i)}_0$ given
$X^{(i)}_t = a$. -/
noncomputable def condSourceZeroPMF {𝒳 : Type*} [Fintype 𝒳] {T : ℕ} [NeZero T]
    (σ : PMF (Fin T → 𝒳)) (t : Fin T) (a : 𝒳) (ha : sourceSliceMarginal σ t a ≠ 0) :
    PMF 𝒳 :=
  PMF.ofFintype
    (fun y ↦ (∑ seq : Fin T → 𝒳, {s | s 0 = y ∧ s t = a}.indicator σ seq) /
      sourceSliceMarginal σ t a)
    (condSourceZeroPMF_sum σ t a ha)

/-- Unfolding formula for `condSourceZeroPMF`. -/
lemma condSourceZeroPMF_def {𝒳 : Type*} [Fintype 𝒳] {T : ℕ} [NeZero T]
    (σ : PMF (Fin T → 𝒳)) (t : Fin T) (a : 𝒳) (ha : sourceSliceMarginal σ t a ≠ 0) :
    (⇑(condSourceZeroPMF σ t a ha) : 𝒳 → ℝ≥0∞) =
      fun y ↦ (∑ seq : Fin T → 𝒳, {s | s 0 = y ∧ s t = a}.indicator σ seq) /
        sourceSliceMarginal σ t a := by rfl

/-- Pointwise evaluation formula for `condSourceZeroPMF`. -/
@[simp, grind =]
lemma condSourceZeroPMF_apply {𝒳 : Type*} [Fintype 𝒳] {T : ℕ} [NeZero T]
    (σ : PMF (Fin T → 𝒳)) (t : Fin T) (a : 𝒳) (ha : sourceSliceMarginal σ t a ≠ 0)
    (y : 𝒳) :
    condSourceZeroPMF σ t a ha y =
      (∑ seq : Fin T → 𝒳, {s | s 0 = y ∧ s t = a}.indicator σ seq) /
        sourceSliceMarginal σ t a := by rfl

private lemma prod_div_eq_div_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ≥0∞)
    (hg0 : ∀ i ∈ s, g i ≠ 0) (hgtop : ∀ i ∈ s, g i ≠ ⊤) :
    (∏ i ∈ s, f i / g i) = (∏ i ∈ s, f i) / (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hg0_i : g i ≠ 0 := hg0 i (Finset.mem_insert_self i s)
    have hgtop_i : g i ≠ ⊤ := hgtop i (Finset.mem_insert_self i s)
    have hg0_s : ∀ j ∈ s, g j ≠ 0 := fun j hj ↦ hg0 j (Finset.mem_insert_of_mem hj)
    have hgtop_s : ∀ j ∈ s, g j ≠ ⊤ := fun j hj ↦ hgtop j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      ih hg0_s hgtop_s, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hg0_i) (Or.inl hgtop_i)]
    ring

/-- Under `HasIndependentSources π`, `sliceMarginal π t x_t` factors as the product of the
single-source marginals `sourceSliceMarginal (π_src i) t (x_t i)`. -/
lemma sliceMarginal_of_hasIndependentSources {𝒳 : Type*} [Finite 𝒳] {s T : ℕ}
    {π : PMF (Fin T → Fin s → 𝒳)} {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i)) (t : Fin T)
    (x_t : Fin s → 𝒳) :
    sliceMarginal π t x_t = ∏ i : Fin s, sourceSliceMarginal (π_src i) t (x_t i) := by
  classical
  let _ := Fintype.ofFinite 𝒳
  rw [sliceMarginal_apply_sum]
  let e : (Fin T → Fin s → 𝒳) ≃ (Fin s → Fin T → 𝒳) :=
    ⟨fun X i u ↦ X u i, fun Y u i ↦ Y i u, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : (∑ X : Fin T → Fin s → 𝒳, {Y | Y t = x_t}.indicator π X) =
      ∑ Y : Fin s → Fin T → 𝒳,
        ∏ i : Fin s, {seq | seq t = x_t i}.indicator (π_src i) (Y i) := by
    refine Fintype.sum_equiv e _ _ fun X ↦ ?_
    by_cases hX : X t = x_t
    · rw [Set.indicator_of_mem hX, hIndep]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : e X i t = x_t i := congrFun hX i
      rw [Set.indicator_of_mem hi]
      rfl
    · rw [Set.indicator_of_notMem hX]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, X t i ≠ x_t i := by
        by_contra hAll; push Not at hAll; exact hX (funext hAll)
      refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
      rw [Set.indicator_of_notMem]
      simpa [e] using hi₀
  rw [hsum, ← Fintype.prod_sum fun i seq ↦ {seq' | seq' t = x_t i}.indicator (π_src i) seq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sourceSliceMarginal_apply, tsum_fintype]

/-- Full time-$t$ support of `π` under `HasIndependentSources` implies full time-$t$ support of
every single source `π_src i`. -/
lemma sourceSliceMarginal_ne_zero_of_hasIndependentSources {𝒳 : Type*} [Finite 𝒳]
    {s T : ℕ} {π : PMF (Fin T → Fin s → 𝒳)} {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i)) (t : Fin T)
    (hSupp : ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0) (i : Fin s) (a : 𝒳) :
    sourceSliceMarginal (π_src i) t a ≠ 0 := by
  let _ := Fintype.ofFinite 𝒳
  have hx := hSupp (fun _ ↦ a)
  rw [sliceMarginal_of_hasIndependentSources hIndep t (fun _ ↦ a), Finset.prod_ne_zero_iff] at hx
  exact hx i (Finset.mem_univ i)

/-- **Product factorization of `condSliceToZero` under `HasIndependentSources`** (Appendix A):
when sources evolve independently, conditioning $X_0$ on $X_t = x_t$ equals `Measure.pi` of the
single-source conditional distributions `condSourceZeroPMF`. -/
theorem condSliceToZero_eq_pi_condSourceZeroPMF {𝒳 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T : ℕ} [NeZero T] (π : PMF (Fin T → Fin s → 𝒳))
    (t : Fin T) (hSupp : ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0)
    {π_src : Fin s → PMF (Fin T → 𝒳)}
    (hIndep : ∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i))
    (hSrcSupp : ∀ i a, sourceSliceMarginal (π_src i) t a ≠ 0 :=
      sourceSliceMarginal_ne_zero_of_hasIndependentSources hIndep t hSupp)
    (x_t : Fin s → 𝒳) :
    condSliceToZero π t hSupp x_t =
      Measure.pi fun i : Fin s ↦
        (condSourceZeroPMF (π_src i) t (x_t i) (hSrcSupp i (x_t i))).toMeasure := by
  classical
  have hpmf : ∀ x₀ : Fin s → 𝒳,
      ((condDatabasePMF π t x_t (hSupp x_t)).map (fun X ↦ X 0)) x₀ =
        ∏ i : Fin s, condSourceZeroPMF (π_src i) t (x_t i) (hSrcSupp i (x_t i)) (x₀ i) := by
    intro x₀
    rw [PMF.map_apply, tsum_fintype]
    let e : (Fin T → Fin s → 𝒳) ≃ (Fin s → Fin T → 𝒳) :=
      ⟨fun X i u ↦ X u i, fun Y u i ↦ Y i u, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hnum : (∑ X : Fin T → Fin s → 𝒳,
        if x₀ = X 0 then {Y | Y t = x_t}.indicator π X else 0) =
        ∑ Y : Fin s → Fin T → 𝒳,
          ∏ i : Fin s, {seq | seq 0 = x₀ i ∧ seq t = x_t i}.indicator (π_src i) (Y i) := by
      refine Fintype.sum_equiv e _ _ fun X ↦ ?_
      by_cases hX0 : X 0 = x₀
      · by_cases hXt : X t = x_t
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hX0.symm h),
            Set.indicator_of_mem hXt, hIndep]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h0i : e X i 0 = x₀ i := congrFun hX0 i
          have hti : e X i t = x_t i := congrFun hXt i
          rw [Set.indicator_of_mem]
          · rfl
          · exact ⟨h0i, hti⟩
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hX0.symm h),
            Set.indicator_of_notMem hXt]
          obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, X t i ≠ x_t i := by
            by_contra hAll; push Not at hAll; exact hXt (funext hAll)
          refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
          rw [Set.indicator_of_notMem]
          exact fun h ↦ hi₀ h.2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hX0)]
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, X 0 i ≠ x₀ i := by
          by_contra hAll; push Not at hAll; exact hX0 (funext hAll)
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
        rw [Set.indicator_of_notMem]
        exact fun h ↦ hi₀ h.1
    trans (∑ X : Fin T → Fin s → 𝒳,
        if x₀ = X 0 then {Y | Y t = x_t}.indicator π X else 0) * (sliceMarginal π t x_t)⁻¹
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      split_ifs with hX0
      · by_cases hXt : X t = x_t <;> simp [hXt, div_eq_mul_inv]
      · simp
    rw [← div_eq_mul_inv, hnum, ← Fintype.prod_sum (fun i seq ↦
        {s' | s' 0 = x₀ i ∧ s' t = x_t i}.indicator (π_src i) seq),
      sliceMarginal_of_hasIndependentSources hIndep t x_t,
      ← prod_div_eq_div_prod Finset.univ _ _
        (fun i _ ↦ hSrcSupp i (x_t i))
        (fun i _ ↦ (sourceSliceMarginal (π_src i) t).apply_ne_top (x_t i))]
    rfl
  rw [condSliceToZero_apply]
  refine (Measure.pi_eq fun E _ ↦ ?_).symm
  rw [PMF.toMeasure_apply_fintype]
  have hleft : (∑ x₀ : Fin s → 𝒳,
      (Set.univ.pi E).indicator
        ⇑((condDatabasePMF π t x_t (hSupp x_t)).map (fun X ↦ X 0)) x₀) =
      ∑ x₀ : Fin s → 𝒳, ∏ i : Fin s,
        (if x₀ i ∈ E i then
          condSourceZeroPMF (π_src i) t (x_t i) (hSrcSupp i (x_t i)) (x₀ i) else 0) := by
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    by_cases hx₀ : x₀ ∈ Set.univ.pi E
    · rw [Set.indicator_of_mem hx₀, hpmf x₀]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [hx₀ i (Set.mem_univ i)]
    · rw [Set.indicator_of_notMem hx₀]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx₀
      rcases hx₀ with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hleft, ← Fintype.prod_sum (fun i a ↦
    if a ∈ E i then condSourceZeroPMF (π_src i) t (x_t i) (hSrcSupp i (x_t i)) a else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_fintype]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ E i <;> simp [ha]

/-- Conditional output of `fun X ↦ M₀ (X 0)` equals `(condSliceToZero π t hSupp x_t).bind M₀`. -/
lemma condMechanismOutput_eval_zero {𝒳 Y : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} [NeZero T]
    (π : PMF (Fin T → Fin s → 𝒳)) (M₀ : (Fin s → 𝒳) → Measure Y) (t : Fin T)
    (hSupp : ∀ x_t : Fin s → 𝒳, sliceMarginal π t x_t ≠ 0) (x_t : Fin s → 𝒳) :
    condMechanismOutput π (fun X ↦ M₀ (X 0)) t x_t (hSupp x_t) =
      (condSliceToZero π t hSupp x_t).bind M₀ := by
  rw [condMechanismOutput_map_bind π t x_t (hSupp x_t) (fun X ↦ X 0) (measurable_pi_apply 0) M₀
    (measurable_of_countable _), condSliceToZero_apply]

/-- **Lemma 1, Part 2 (sufficiency)**: if `M₀` satisfies `(ε t)`-ADP at every time slot $t$
with `ε t ≤ ε_S` under every prior $\pi \in \Lambda$, then `fun X ↦ M₀ (X 0)` satisfies
$(\varepsilon_S, \Lambda)$-CSDP. -/
theorem isCSDP_of_forall_isADP_temporal {𝒳 Y : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} [NeZero T]
    (M₀ : (Fin s → 𝒳) → Measure Y) {ε_S : ℝ} (ε : Fin T → ℝ)
    (hε : ∀ t, ε t ≤ ε_S) (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hSupp : ∀ π ∈ Λ, ∀ (t : Fin T) (x_t : Fin s → 𝒳), sliceMarginal π t x_t ≠ 0)
    (hADP : ∀ π (hπ : π ∈ Λ) (t : Fin T),
      IsADP HammingDistOne (condSliceToZero π t (hSupp π hπ t)) M₀ (ε t)) :
    IsCSDP (fun X ↦ M₀ (X 0)) ε_S Λ := by
  rw [isCSDP_iff]
  intro π hπ t x_t x'_t hHam hx hx'
  rw [condMechanismOutput_eval_zero π M₀ t (hSupp π hπ t) x_t,
    condMechanismOutput_eval_zero π M₀ t (hSupp π hπ t) x'_t]
  exact ((isPureDPAdj_iff _ _ _).mp ((isADP_iff _ _ _ _).mp (hADP π hπ t)) hHam).mono
    (hε t) le_rfl

/-- **Lemma 1, Part 2 (necessity)**: if `fun X ↦ M₀ (X 0)` satisfies
$(\varepsilon_S, \Lambda)$-CSDP, then for every $\pi \in \Lambda$ and every $t : \mathrm{Fin}\,T$,
$M_0$ satisfies $(\varepsilon_S, t)$-ADP with respect to `condSliceToZero π t`. -/
theorem isADP_of_isCSDP_temporal {𝒳 Y : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} [NeZero T]
    (M₀ : (Fin s → 𝒳) → Measure Y) {ε_S : ℝ} (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hSupp : ∀ π ∈ Λ, ∀ (t : Fin T) (x_t : Fin s → 𝒳), sliceMarginal π t x_t ≠ 0)
    (hCSDP : IsCSDP (fun X ↦ M₀ (X 0)) ε_S Λ) :
    ∀ π (hπ : π ∈ Λ) (t : Fin T),
      IsADP HammingDistOne (condSliceToZero π t (hSupp π hπ t)) M₀ ε_S := by
  intro π hπ t
  rw [isADP_iff, isPureDPAdj_iff]
  intro x_t x'_t hHam
  rw [← condMechanismOutput_eval_zero π M₀ t (hSupp π hπ t) x_t,
    ← condMechanismOutput_eval_zero π M₀ t (hSupp π hπ t) x'_t]
  exact (isCSDP_iff _ _ _).mp hCSDP π hπ t x_t x'_t hHam (hSupp π hπ t x_t) (hSupp π hπ t x'_t)

/-- **Lemma 1, Part 2 (equivalence)**: `IsCSDP (fun X ↦ M₀ (X 0)) ε_S Λ` holds if and only if
$M_0$ satisfies $(\varepsilon_S, t)$-ADP for every $\pi \in \Lambda$ and $t : \mathrm{Fin}\,T$. -/
theorem isCSDP_temporal_iff_forall_isADP {𝒳 Y : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} [NeZero T]
    (M₀ : (Fin s → 𝒳) → Measure Y) (ε_S : ℝ) (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hSupp : ∀ π ∈ Λ, ∀ (t : Fin T) (x_t : Fin s → 𝒳), sliceMarginal π t x_t ≠ 0) :
    IsCSDP (fun X ↦ M₀ (X 0)) ε_S Λ ↔
      ∀ π (hπ : π ∈ Λ) (t : Fin T),
        IsADP HammingDistOne (condSliceToZero π t (hSupp π hπ t)) M₀ ε_S :=
  ⟨isADP_of_isCSDP_temporal M₀ Λ hSupp,
    isCSDP_of_forall_isADP_temporal M₀ (fun _ ↦ ε_S) (fun _ ↦ le_rfl) Λ hSupp⟩

/-- **Lemma 1, Part 2 ($\varepsilon_S = \max_t \varepsilon(t)$)**: given slot-wise ADP budgets
$\varepsilon(t)$ over $t : \mathrm{Fin}\,T$ ($T > 0$), `fun X ↦ M₀ (X 0)` satisfies
$(\max_t \varepsilon(t), \Lambda)$-CSDP. -/
theorem isCSDP_temporal_sup_of_isADP {𝒳 Y : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} [NeZero T]
    (M₀ : (Fin s → 𝒳) → Measure Y) (ε : Fin T → ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hSupp : ∀ π ∈ Λ, ∀ (t : Fin T) (x_t : Fin s → 𝒳), sliceMarginal π t x_t ≠ 0)
    (hADP : ∀ π (hπ : π ∈ Λ) (t : Fin T),
      IsADP HammingDistOne (condSliceToZero π t (hSupp π hπ t)) M₀ (ε t)) :
    IsCSDP (fun X ↦ M₀ (X 0)) (Finset.univ.sup' Finset.univ_nonempty ε) Λ :=
  isCSDP_of_forall_isADP_temporal M₀ ε
    (fun t ↦ Finset.le_sup' ε (Finset.mem_univ t)) Λ hSupp hADP

/-- End-to-end Appendix A temporal-only bound combining `condSliceToZero_eq_pi_condSourceZeroPMF`
and `adp_leakage_level_pi`: if every $\pi \in \Lambda$ has independent sources with single-user
lag-$t$ TV distance at most $\Delta(t)$ and $M_0$ is $\varepsilon_C$-pure DP, then
`fun X ↦ M₀ (X 0)` satisfies $(\max_t \ln(1 + \Delta(t)(e^{\varepsilon_C} - 1)), \Lambda)$-CSDP. -/
theorem isCSDP_temporal_of_hasIndependentSources_tv {𝒳 Y : Type*} [Fintype 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s T : ℕ} [NeZero T]
    {M₀ : (Fin s → 𝒳) → Measure Y} (hMprob : ∀ x, IsProbabilityMeasure (M₀ x))
    {ε_C : ℝ} (hε : 0 ≤ ε_C) (hDP : IsDifferentiallyPrivate M₀ ε_C 0)
    (Δ : Fin T → ℝ) (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hSupp : ∀ π ∈ Λ, ∀ (t : Fin T) (x_t : Fin s → 𝒳), sliceMarginal π t x_t ≠ 0)
    (hIndep : ∀ π ∈ Λ, ∃ π_src : Fin s → PMF (Fin T → 𝒳),
      (∀ X, π X = ∏ i : Fin s, π_src i (fun u ↦ X u i)) ∧
      ∀ (t : Fin T) (hSrcSupp : ∀ i a, sourceSliceMarginal (π_src i) t a ≠ 0)
        (i : Fin s) (u u' : 𝒳),
        probTvDist
          (condSourceZeroPMF (π_src i) t u (hSrcSupp i u)).toMeasure
          (condSourceZeroPMF (π_src i) t u' (hSrcSupp i u')).toMeasure ≤ Δ t) :
    IsCSDP (fun X ↦ M₀ (X 0))
      (Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ Real.log (1 + Δ t * (Real.exp ε_C - 1))) Λ := by
  refine isCSDP_temporal_sup_of_isADP M₀
    (fun t ↦ Real.log (1 + Δ t * (Real.exp ε_C - 1))) Λ hSupp fun π hπ t ↦ ?_
  obtain ⟨π_src, hfac, hTV⟩ := hIndep π hπ
  let hSrcSupp := sourceSliceMarginal_ne_zero_of_hasIndependentSources hfac t (hSupp π hπ t)
  let condUser : Fin s → 𝒳 → Measure 𝒳 := fun i u ↦
    (condSourceZeroPMF (π_src i) t u (hSrcSupp i u)).toMeasure
  have hPi : condSliceToZero π t (hSupp π hπ t) =
      fun x_t ↦ Measure.pi fun i ↦ condUser i (x_t i) :=
    funext (condSliceToZero_eq_pi_condSourceZeroPMF π t (hSupp π hπ t) hfac hSrcSupp)
  have hADP_adj := adp_leakage_level_pi condUser (fun _ _ ↦ inferInstance)
    (measurable_of_countable M₀) hMprob hε hDP (hTV t hSrcSupp)
  rw [hPi, isADP_iff, isPureDPAdj_iff]
  intro x_t x'_t hx
  exact (isPureDPAdj_iff _ _ _).mp ((isADP_iff _ _ _ _).mp hADP_adj) hx.adjacentDatasets

end Lemma1

end Papers.arxiv_2511_18025
