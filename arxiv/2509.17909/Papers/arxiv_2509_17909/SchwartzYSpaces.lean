module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalWavelet

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Test Spaces `𝓢(𝕐)` and `𝓢₊(𝕐)`: Flat Embeddings, Truncation, and Radial Weights

This module provides the functional-analytic and calculus infrastructure on `schwartzYSubmodule`,
`schwartzYPlusSubmodule`, and `SchwartzMap.psiSubmodule ℝ` for Section 4.1 of `arXiv:2509.17909v1`
under standard Lean axioms:

* `schwartzYPlusToYCLM`: canonical continuous linear inclusion
  `schwartzYPlusSubmodule →L[ℂ] schwartzYSubmodule`.
* `schwartzYToPlusCLM`: continuous linear truncation
  `schwartzYSubmodule →L[ℂ] schwartzYPlusSubmodule` restricting functions flat along `{ξ = 0}` to
  `{ξ ≥ 0}`.
* `rpowMulYCLM`: continuous linear multiplication `Φ ↦ (p ↦ |p.2|^r * Φ p)` on
  `schwartzYSubmodule` for every real exponent `r : ℝ`.
* Vertical mean-value flatness bounds (`vertical_mvt_bound`), `psiSubmodule` flatness bounds
  (`psi_poly_decay_bound`, `psi_pow_mul_bound`), and Schwartz Fourier integration-by-parts
  bounds (`integral_mul_cexp_bound_of_schwartz`).

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 2.1 (`𝓢(𝕐)` and half-plane test functions) and Section 4.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform LineDeriv NNReal RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Flat-submodule bridge (`𝓢₊(𝕐)` ↔ `𝓢(𝕐)`) -/

/-- Canonical continuous linear embedding `schwartzYPlusSubmodule →L[ℂ] schwartzYSubmodule`. -/
def schwartzYPlusToYCLM : schwartzYPlusSubmodule →L[ℂ] schwartzYSubmodule :=
  have hle : schwartzYPlusSubmodule ≤ schwartzYSubmodule := by
    rw [schwartzYPlusSubmodule_def, schwartzYSubmodule_def]
    exact SchwartzMap.flatSubmodule_mono fun p (hp : p.2 = 0) ↦ hp.le
  { toFun := fun F ↦ ⟨(F : 𝓢(ℝ × ℝ, ℂ)), hle F.2⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_subtype_val.subtype_mk _ }

@[simp]
theorem schwartzYPlusToYCLM_apply_coe (F : schwartzYPlusSubmodule) :
    ((schwartzYPlusToYCLM F : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) = (F : 𝓢(ℝ × ℝ, ℂ)) := by
  rw [schwartzYPlusToYCLM]; rfl

private theorem hasFDerivAt_indicator_upperHalf {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : ℝ × ℝ → G}
    (hdiff : Differentiable ℝ h) (h0 : ∀ x : ℝ, h (x, 0) = 0)
    (h1 : ∀ x : ℝ, fderiv ℝ h (x, 0) = 0) (p : ℝ × ℝ) :
    HasFDerivAt (Set.indicator {q : ℝ × ℝ | 0 ≤ q.2} h)
      (Set.indicator {q : ℝ × ℝ | 0 ≤ q.2} (fderiv ℝ h) p) p := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2}
  change HasFDerivAt (S.indicator h) (S.indicator (fderiv ℝ h) p) p
  by_cases hp_pos : 0 < p.2
  · rw [Set.indicator_of_mem (show p ∈ S from hp_pos.le)]
    exact (hdiff p).hasFDerivAt.congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds hp_pos)
        fun _ hq ↦ Set.indicator_of_mem (show _ ∈ S from le_of_lt hq) h
  · by_cases hp_neg : p.2 < 0
    · rw [Set.indicator_of_notMem (show p ∉ S from not_le.mpr hp_neg)]
      exact (hasFDerivAt_const (0 : G) p).congr_of_eventuallyEq <|
        Filter.eventually_of_mem ((isOpen_lt continuous_snd continuous_const).mem_nhds hp_neg)
          fun _ hq ↦ Set.indicator_of_notMem (show _ ∉ S from not_le.mpr hq) h
    · have hp0 : p.2 = 0 := le_antisymm (not_lt.mp hp_pos) (not_lt.mp hp_neg)
      rcases p with ⟨x, ξ⟩
      change ξ = 0 at hp0
      subst hp0
      have hp_mem : (x, (0 : ℝ)) ∈ S := by simp [S]
      have hfd := (hdiff (x, 0)).hasFDerivAt
      rw [h1 x] at hfd
      have hlittle : h =o[𝓝 (x, (0 : ℝ))] (fun q ↦ q - (x, (0 : ℝ))) := by
        simpa only [h0 x, sub_zero, zero_apply] using hfd.isLittleO
      have hbig : S.indicator h =O[𝓝 (x, (0 : ℝ))] h :=
        Asymptotics.IsBigO.of_bound 1 (.of_forall fun q ↦ by
          rw [one_mul]; by_cases hq : q ∈ S <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hq])
      rw [Set.indicator_of_mem hp_mem, h1 x, hasFDerivAt_iff_isLittleO]
      have hres := hbig.trans_isLittleO hlittle
      simpa only [Set.indicator_of_mem hp_mem, h0 x, sub_zero, zero_apply] using hres

private theorem iteratedFDeriv_indicator_upperHalf_aux {F : 𝓢(ℝ × ℝ, ℂ)}
    (hF : F ∈ schwartzYSubmodule) (n : ℕ) :
    iteratedFDeriv ℝ n (Set.indicator {q : ℝ × ℝ | 0 ≤ q.2} (F : ℝ × ℝ → ℂ)) =
      Set.indicator {q : ℝ × ℝ | 0 ≤ q.2} (iteratedFDeriv ℝ n F) ∧
    Differentiable ℝ
      (iteratedFDeriv ℝ n (Set.indicator {q : ℝ × ℝ | 0 ≤ q.2} (F : ℝ × ℝ → ℂ))) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2}
  have hF' := mem_schwartzYSubmodule_iff.mp hF
  have hstep : ∀ m : ℕ, Differentiable ℝ (S.indicator (iteratedFDeriv ℝ m F)) := fun m p ↦
    (hasFDerivAt_indicator_upperHalf
      ((F.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top m))
      (fun x ↦ hF' m x) (fun x ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, hF' (m + 1) x, map_zero])
      p).differentiableAt
  induction n with
  | zero =>
    have hEq : iteratedFDeriv ℝ 0 (S.indicator (F : ℝ × ℝ → ℂ)) =
        S.indicator (iteratedFDeriv ℝ 0 F) := by
      ext p m; by_cases hp : p ∈ S <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hp, iteratedFDeriv_zero_apply]
    exact ⟨hEq, hEq ▸ hstep 0⟩
  | succ n ih =>
    have hEq : iteratedFDeriv ℝ (n + 1) (S.indicator (F : ℝ × ℝ → ℂ)) =
        S.indicator (iteratedFDeriv ℝ (n + 1) F) := by
      ext p m
      have hfd := (hasFDerivAt_indicator_upperHalf
        ((F.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n))
        (fun x ↦ hF' n x) (fun x ↦ by
          rw [fderiv_iteratedFDeriv, Function.comp_apply, hF' (n + 1) x, map_zero]) p).fderiv
      rw [iteratedFDeriv_succ_apply_left, ih.1, hfd]
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, iteratedFDeriv_succ_apply_left]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
        simp
    exact ⟨hEq, hEq ▸ hstep (n + 1)⟩

private def yToPlusSchwartz (F : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ) where
  toFun := Set.indicator {q : ℝ × ℝ | 0 ≤ q.2} (F : 𝓢(ℝ × ℝ, ℂ))
  smooth' := contDiff_of_differentiable_iteratedFDeriv fun m _ ↦
    (iteratedFDeriv_indicator_upperHalf_aux F.2 m).2
  decay' k n := by
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2}
    refine ⟨SchwartzMap.seminorm ℂ k n (F : 𝓢(ℝ × ℝ, ℂ)), fun p ↦ ?_⟩
    rw [(iteratedFDeriv_indicator_upperHalf_aux F.2 n).1]
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]; exact (F : 𝓢(ℝ × ℝ, ℂ)).le_seminorm ℂ k n p
    · rw [Set.indicator_of_notMem hp, norm_zero, mul_zero]; exact apply_nonneg _ _

private theorem yToPlusSchwartz_mem (F : schwartzYSubmodule) :
    yToPlusSchwartz F ∈ schwartzYPlusSubmodule := by
  rw [mem_schwartzYPlusSubmodule_iff]
  intro n p hp
  change iteratedFDeriv ℝ n (Set.indicator {q : ℝ × ℝ | 0 ≤ q.2} (F : ℝ × ℝ → ℂ)) p = 0
  rw [(iteratedFDeriv_indicator_upperHalf_aux F.2 n).1]
  rcases lt_or_eq_of_le hp with hlt | heq
  · exact Set.indicator_of_notMem (show p ∉ {q : ℝ × ℝ | 0 ≤ q.2} from not_le.mpr hlt) _
  · have hp_eq : p = (p.1, 0) := Prod.ext rfl heq
    rw [Set.indicator_of_mem (show p ∈ {q : ℝ × ℝ | 0 ≤ q.2} from heq.ge), hp_eq]
    exact mem_schwartzYSubmodule_iff.mp F.2 n p.1

/-- Continuous linear truncation `schwartzYSubmodule →L[ℂ] schwartzYPlusSubmodule` restricting a
function flat on `{ξ = 0}` to the closed upper half-plane `{ξ ≥ 0}`. -/
def schwartzYToPlusCLM : schwartzYSubmodule →L[ℂ] schwartzYPlusSubmodule :=
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2}
  let L : schwartzYSubmodule →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
    { toFun := yToPlusSchwartz
      map_add' := fun _ _ ↦ by ext p; exact congrFun (Set.indicator_add S _ _) p
      map_smul' := fun c _ ↦ by ext p; exact congrFun (Set.indicator_const_smul S c _) p }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ)
        (f := schwartzYSubmodule.subtype) .subtypeVal)
      (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ) L fun p ↦ ⟨{p}, 1, fun F ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul, SeminormFamily.comp_apply, Seminorm.comp_apply,
      Seminorm.comp_apply, SchwartzMap.schwartzSeminormFamily_apply, Submodule.coe_subtype]
    refine SchwartzMap.seminorm_le_bound ℂ p.1 p.2 (L F) (apply_nonneg _ _) fun q ↦ ?_
    change ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (S.indicator (F : ℝ × ℝ → ℂ)) q‖ ≤ _
    rw [(iteratedFDeriv_indicator_upperHalf_aux F.2 p.2).1]
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq]; exact (F : 𝓢(ℝ × ℝ, ℂ)).le_seminorm ℂ p.1 p.2 q
    · rw [Set.indicator_of_notMem hq, norm_zero, mul_zero]; exact apply_nonneg _ _
  { toFun := fun F ↦ ⟨L F, yToPlusSchwartz_mem F⟩
    map_add' := fun F₁ F₂ ↦ Subtype.ext (L.map_add F₁ F₂)
    map_smul' := fun c F ↦ Subtype.ext (L.map_smul c F)
    cont := hcont.subtype_mk _ }

@[simp]
theorem schwartzYToPlusCLM_apply_coe (F : schwartzYSubmodule) (p : ℝ × ℝ) :
    ((schwartzYToPlusCLM F : schwartzYPlusSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      if 0 < p.2 then (F : 𝓢(ℝ × ℝ, ℂ)) p else 0 := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2}
  change S.indicator (F : 𝓢(ℝ × ℝ, ℂ)) p = _
  by_cases hp : 0 < p.2
  · rw [Set.indicator_of_mem (show p ∈ S from hp.le), ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    rcases eq_or_lt_of_le (not_lt.mp hp) with h0 | hneg
    · have hp_eq : p = (p.1, 0) := Prod.ext rfl h0
      have hmem : (F : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 = 0} := by
        rw [← schwartzYSubmodule_def]; exact F.2
      rw [Set.indicator_of_mem (show p ∈ S from h0.ge), hp_eq]
      exact SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem rfl
    · exact Set.indicator_of_notMem (show p ∉ S from not_le.mpr hneg) _

@[simp]
theorem schwartzYToPlusCLM_comp_toY (F : schwartzYPlusSubmodule) :
    schwartzYToPlusCLM (schwartzYPlusToYCLM F) = F := by
  ext p
  rw [schwartzYToPlusCLM_apply_coe, schwartzYPlusToYCLM_apply_coe]
  by_cases hp : 0 < p.2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hmem : (F : 𝓢(ℝ × ℝ, ℂ)) ∈ SchwartzMap.flatSubmodule ℂ {q : ℝ × ℝ | q.2 ≤ 0} := by
      rw [← schwartzYPlusSubmodule_def]; exact F.2
    exact (SchwartzMap.apply_eq_zero_of_mem_flatSubmodule hmem (not_lt.mp hp)).symm

/-! ### 2. Flatness, vertical MVT, and `psiSubmodule` bounds -/

private theorem norm_iteratedFDeriv_le_seminorm_mul_pow_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : 𝓢(E, ℂ)} (hf : ∀ m : ℕ, iteratedFDeriv ℝ m f 0 = 0)
    (j r : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ SchwartzMap.seminorm ℂ 0 (j + r) f * ‖x‖ ^ r := by
  induction r generalizing j x with
  | zero => simpa using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x
  | succ r ih =>
    have hmvt := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (C := SchwartzMap.seminorm ℂ 0 (j + (r + 1)) f * ‖x‖ ^ r)
      (fun z _ ↦ (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) z)
      (fun z hz ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        have hzy : ‖z‖ ≤ ‖x‖ := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hz
        exact (ih (j + 1) z).trans (by rw [Nat.add_assoc, Nat.add_comm 1 r]; gcongr))
      (Metric.mem_closedBall_self (norm_nonneg x))
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    rw [hf j, sub_zero, sub_zero, mul_assoc, ← pow_succ] at hmvt
    exact hmvt

theorem norm_iteratedDeriv_le_seminorm_mul_pow_zero {f : 𝓢(ℝ, ℂ)}
    (hf : f ∈ SchwartzMap.psiSubmodule ℝ) (j r : ℕ) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ SchwartzMap.seminorm ℂ 0 (j + r) f * |x| ^ r := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← Real.norm_eq_abs]
  exact norm_iteratedFDeriv_le_seminorm_mul_pow_zero
    (SchwartzMap.mem_psiSubmodule_iff.mp hf) j r x

/-- Vertical mean-value flatness bound on `schwartzYSubmodule`:
`|x|^k * ‖iteratedFDeriv ℝ a Φ (x, ξ)‖ ≤ seminorm k (a + N) Φ * |ξ|^N`. -/
theorem vertical_mvt_bound {Φ : 𝓢(ℝ × ℝ, ℂ)} (hΦ : Φ ∈ schwartzYSubmodule)
    (k a N : ℕ) (x ξ : ℝ) :
    |x| ^ k * ‖iteratedFDeriv ℝ a Φ (x, ξ)‖ ≤
      SchwartzMap.seminorm ℂ k (a + N) Φ * |ξ| ^ N := by
  induction N generalizing a ξ with
  | zero =>
    rw [add_zero, pow_zero, mul_one]
    have hx_le : |x| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx_le k)
      (norm_nonneg _)).trans (Φ.le_seminorm ℂ k a (x, ξ))
  | succ N ih =>
    let g : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin a ↦ ℝ × ℝ) ℂ :=
      fun η ↦ (|x| ^ k : ℝ) • iteratedFDeriv ℝ a Φ (x, η)
    have hg_diff : Differentiable ℝ g := fun η ↦
      (((Φ.smooth ⊤).differentiable_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top a)).comp
        (differentiable_const x |>.prodMk differentiable_id) η).const_smul (|x| ^ k)
    have hg0 : g 0 = 0 := by
      simp [g, mem_schwartzYSubmodule_iff.mp hΦ a x]
    have hmvt := (convex_Icc (min ξ 0) (max ξ 0)).norm_image_sub_le_of_norm_fderiv_le
      (C := SchwartzMap.seminorm ℂ k (a + (N + 1)) Φ * |ξ| ^ N)
      (fun η _ ↦ hg_diff η)
      (fun η hη ↦ by
        have hηξ : |η| ≤ |ξ| := by
          rcases le_total ξ 0 with h | h
          · rw [min_eq_left h, max_eq_right h] at hη
            rw [abs_of_nonpos h, abs_of_nonpos hη.2]; linarith [hη.1]
          · rw [min_eq_right h, max_eq_left h] at hη
            rw [abs_of_nonneg h, abs_of_nonneg hη.1]; linarith [hη.2]
        have hfd : fderiv ℝ g η = (|x| ^ k : ℝ) •
            ((fderiv ℝ (iteratedFDeriv ℝ a Φ) (x, η)).comp
              (ContinuousLinearMap.inr ℝ ℝ ℝ)) := by
          have h1 : HasFDerivAt (fun y : ℝ ↦ (x, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) η :=
            ((hasFDerivAt_const x η).prodMk (hasFDerivAt_id η)).congr_fderiv
              (ContinuousLinearMap.ext fun y ↦ by simp)
          have h2 : HasFDerivAt (iteratedFDeriv ℝ a Φ) (fderiv ℝ (iteratedFDeriv ℝ a Φ) (x, η))
              (x, η) :=
            ((Φ.smooth ⊤).differentiable_iteratedFDeriv
              (mod_cast ENat.natCast_lt_top a) (x, η)).hasFDerivAt
          exact ((h2.comp η h1).const_smul (|x| ^ k : ℝ)).fderiv
        rw [hfd, norm_smul, Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) k)]
        have hcomp_le : ‖(fderiv ℝ (iteratedFDeriv ℝ a Φ) (x, η)).comp
            (ContinuousLinearMap.inr ℝ ℝ ℝ)‖ ≤ ‖iteratedFDeriv ℝ (a + 1) Φ (x, η)‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [fderiv_iteratedFDeriv]
          dsimp only [Function.comp_apply]
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ)
        calc |x| ^ k * ‖(fderiv ℝ (iteratedFDeriv ℝ a Φ) (x, η)).comp
              (ContinuousLinearMap.inr ℝ ℝ ℝ)‖
            ≤ |x| ^ k * ‖iteratedFDeriv ℝ (a + 1) Φ (x, η)‖ :=
              mul_le_mul_of_nonneg_left hcomp_le (pow_nonneg (abs_nonneg x) k)
          _ ≤ SchwartzMap.seminorm ℂ k (a + 1 + N) Φ * |η| ^ N := ih (a + 1) η
          _ ≤ SchwartzMap.seminorm ℂ k (a + (N + 1)) Φ * |ξ| ^ N := by
              rw [show a + 1 + N = a + (N + 1) by omega]; gcongr)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    have hg_norm : ‖g ξ‖ = |x| ^ k * ‖iteratedFDeriv ℝ a Φ (x, ξ)‖ := by
      simp [g, norm_smul, Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) k)]
    rw [hg0, sub_zero, sub_zero, hg_norm, Real.norm_eq_abs, mul_assoc, ← pow_succ] at hmvt
    exact hmvt

/-- Decay bound `(1 + w²) * ‖Q w‖ ≤ 10 * sup_{Iic(2, m)} Q * |w|^m` for
`Q ∈ SchwartzMap.psiSubmodule ℝ`. -/
theorem psi_poly_decay_bound {Q : 𝓢(ℝ, ℂ)} (hQ : Q ∈ SchwartzMap.psiSubmodule ℝ)
    (m : ℕ) (w : ℝ) :
    (1 + w ^ 2) * ‖Q w‖ ≤
      10 * ((Finset.Iic (2, m)).sup (schwartzSeminormFamily ℂ ℝ ℂ) Q) * |w| ^ m := by
  let S := (Finset.Iic (2, m)).sup (schwartzSeminormFamily ℂ ℝ ℂ) Q
  have hS : 0 ≤ S := apply_nonneg _ _
  by_cases hw : |w| ≤ 1
  · have h1w : 1 + w ^ 2 ≤ 2 := by
      have hw2 : w ^ 2 ≤ 1 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
      linarith
    have hQm : ‖Q w‖ ≤ SchwartzMap.seminorm ℂ 0 m Q * |w| ^ m := by
      simpa using norm_iteratedDeriv_le_seminorm_mul_pow_zero hQ 0 m w
    have hsem : SchwartzMap.seminorm ℂ 0 m Q ≤ S := Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le 2, le_rfl⟩))) Q
    calc (1 + w ^ 2) * ‖Q w‖ ≤ 2 * (SchwartzMap.seminorm ℂ 0 m Q * |w| ^ m) :=
          mul_le_mul h1w hQm (norm_nonneg _) zero_le_two
      _ ≤ 2 * (S * |w| ^ m) := by gcongr
      _ ≤ 10 * S * |w| ^ m := by nlinarith [pow_nonneg (abs_nonneg w) m]
  · have hgt : 1 < |w| := lt_of_not_ge hw
    have h1w : 1 + w ^ 2 ≤ (1 + |w|) ^ 2 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
    have hsup := Q.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2, m)) (k := 2) (n := 0)
      le_rfl (Nat.zero_le m) w
    simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at hsup
    have hsup' : (1 + |w|) ^ 2 * ‖Q w‖ ≤ 4 * S := by
      refine hsup.trans_eq ?_
      dsimp [S]
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      congr 2
    have hwm : 1 ≤ |w| ^ m := one_le_pow₀ hgt.le
    calc (1 + w ^ 2) * ‖Q w‖ ≤ (1 + |w|) ^ 2 * ‖Q w‖ :=
          mul_le_mul_of_nonneg_right h1w (norm_nonneg _)
      _ ≤ 4 * S := hsup'
      _ ≤ 4 * S * |w| ^ m := le_mul_of_one_le_right (by positivity) hwm
      _ ≤ 10 * S * |w| ^ m := by nlinarith [pow_nonneg (abs_nonneg w) m]

/-- Weighted Schwartz decay bound `(1 + w²) * |w|^N * ‖Q w‖ ≤ 2^{N+2} * sup_{Iic(N+2, 0)} Q`. -/
theorem psi_pow_mul_bound (Q : 𝓢(ℝ, ℂ)) (N : ℕ) (w : ℝ) :
    (1 + w ^ 2) * |w| ^ N * ‖Q w‖ ≤
      2 ^ (N + 2) * ((Finset.Iic (N + 2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) Q) := by
  have h1w : 1 + w ^ 2 ≤ (1 + |w|) ^ 2 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
  have hwN : |w| ^ N ≤ (1 + |w|) ^ N := pow_le_pow_left₀ (abs_nonneg _) (by linarith) N
  have hprod : (1 + w ^ 2) * |w| ^ N ≤ (1 + |w|) ^ (N + 2) := by
    rw [add_comm N 2, pow_add]; exact mul_le_mul h1w hwN (by positivity) (by positivity)
  have hsup0 := Q.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N + 2, 0)) (k := N + 2) (n := 0)
    le_rfl le_rfl w
  simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at hsup0
  have hsup : (1 + |w|) ^ (N + 2) * ‖Q w‖ ≤
      2 ^ (N + 2) * ((Finset.Iic (N + 2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) Q) := by
    refine hsup0.trans_eq ?_
    congr 2
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans hsup

/-! ### 3. Multiplication by `|ξ|^r` on `schwartzYSubmodule` (`rpowMulYCLM`) -/

private theorem hasFDerivAt_zero_of_isBigO_sq {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    {x₀ : E} (hf0 : f x₀ = 0) (C : ℝ)
    (hbig : ∀ y : E, ‖y - x₀‖ ≤ 1 → ‖f y‖ ≤ C * ‖y - x₀‖ ^ 2) :
    HasFDerivAt f (0 : E →L[ℝ] G) x₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hC0 : 0 < max 0 C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds x₀ (lt_min zero_lt_one (div_pos hc hC0))] with y hy
  have hy_lt : ‖y - x₀‖ < min 1 (c / (max 0 C + 1)) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  rw [hf0, sub_zero, zero_apply, sub_zero]
  calc ‖f y‖ ≤ C * ‖y - x₀‖ ^ 2 := hbig y (hy_lt.le.trans (min_le_left ..))
    _ ≤ (max 0 C + 1) * (‖y - x₀‖ * ‖y - x₀‖) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 C]) (by positivity)
    _ ≤ (max 0 C + 1) * (c / (max 0 C + 1) * ‖y - x₀‖) := by
        gcongr; exact hy_lt.le.trans (min_le_right ..)
    _ = c * ‖y - x₀‖ := by field_simp [hC0.ne']

private theorem rpowDerivCoeff_pos (j : ℕ) (r : ℝ) :
    ∃ c : ℝ, ∀ x : ℝ, 0 < x →
      iteratedDeriv j (fun y : ℝ ↦ ((y ^ r : ℝ) : ℂ)) x = (c : ℂ) * ((x ^ (r - j) : ℝ) : ℂ) := by
  induction j generalizing r with
  | zero => exact ⟨1, fun x _ ↦ by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih r
    refine ⟨c * (r - j), fun x hx ↦ ?_⟩
    have hev : iteratedDeriv j (fun y : ℝ ↦ ((y ^ r : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (c : ℂ) * ((y ^ (r - j) : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact hc y hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdr := (Real.hasDerivAt_rpow_const (p := r - j) (Or.inl hx.ne')).ofReal_comp
    have hd : HasDerivAt (fun y : ℝ ↦ (c : ℂ) * ((y ^ (r - j) : ℝ) : ℂ))
        ((c : ℂ) * (((r - j) * x ^ (r - j - 1) : ℝ) : ℂ)) x := hdr.const_mul (c : ℂ)
    rw [hd.deriv, Nat.cast_succ]; push_cast; ring_nf

private theorem rpowDerivCoeff_neg (j : ℕ) (r : ℝ) :
    ∃ c : ℝ, ∀ x : ℝ, x < 0 →
      iteratedDeriv j (fun y : ℝ ↦ (((-y) ^ r : ℝ) : ℂ)) x =
        (c : ℂ) * ((((-x) ^ (r - j) : ℝ) : ℂ)) := by
  induction j generalizing r with
  | zero => exact ⟨1, fun x _ ↦ by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih r
    refine ⟨-(c * (r - j)), fun x hx ↦ ?_⟩
    have hev : iteratedDeriv j (fun y : ℝ ↦ (((-y) ^ r : ℝ) : ℂ)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (c : ℂ) * ((((-y) ^ (r - j) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy; exact hc y hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have hdr := ((Real.hasDerivAt_rpow_const (p := r - j)
      (Or.inl (neg_pos.mpr hx).ne')).comp x hneg).ofReal_comp
    have hd : HasDerivAt (fun y : ℝ ↦ (c : ℂ) * ((((-y) ^ (r - j) : ℝ) : ℂ)))
        ((c : ℂ) * ((((r - j) * (-x) ^ (r - j - 1) * -1 : ℝ) : ℂ))) x := hdr.const_mul (c : ℂ)
    rw [hd.deriv, Nat.cast_succ]; push_cast; ring_nf

private theorem contDiffAt_absRpowC {ξ : ℝ} (hξ : ξ ≠ 0) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) ξ := by
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hev : (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) =ᶠ[𝓝 ξ]
        fun η : ℝ ↦ (((-η) ^ r : ℝ) : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hneg] with η hη; rw [abs_of_neg hη]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hneg).ne').comp ξ
        contDiff_id.neg.contDiffAt)).congr_of_eventuallyEq hev
  · have hev : (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) =ᶠ[𝓝 ξ]
        fun η : ℝ ↦ ((η ^ r : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with η hη; rw [abs_of_pos hη]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      (Real.contDiffAt_rpow_const_of_ne hpos.ne')).congr_of_eventuallyEq hev

private theorem norm_iteratedFDeriv_absRpowC_snd_le (j : ℕ) (r : ℝ) :
    ∃ C ≥ 0, ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ ((|q.2| ^ r : ℝ) : ℂ)) p‖ ≤
        C * |p.2| ^ r * |p.2|⁻¹ ^ j := by
  obtain ⟨cp, hcp⟩ := rpowDerivCoeff_pos j r
  obtain ⟨cn, hcn⟩ := rpowDerivCoeff_neg j r
  refine ⟨max |cp| |cn|, le_trans (abs_nonneg cp) (le_max_left _ _), fun p hp ↦ ?_⟩
  let g : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let s : Set ℝ := ({0} : Set ℝ)ᶜ
  have hs_open : IsOpen s := isClosed_singleton.isOpen_compl
  have hgs_open : IsOpen (g ⁻¹' s) := hs_open.preimage g.continuous
  have hcd : ContDiffOn ℝ ∞ (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) s := fun η hη ↦
    (contDiffAt_absRpowC hη r).contDiffWithinAt
  have hcomp := g.iteratedFDerivWithin_comp_right (i := j) hcd hs_open.uniqueDiffOn
    hgs_open.uniqueDiffOn hp (mod_cast le_top)
  dsimp only [g] at hcomp
  have hp_mem : ContinuousLinearMap.snd ℝ ℝ ℝ p ∈ s := hp
  rw [iteratedFDerivWithin_of_isOpen j hgs_open hp,
    iteratedFDerivWithin_of_isOpen j hs_open hp_mem] at hcomp
  change iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ ((|q.2| ^ r : ℝ) : ℂ)) p = _ at hcomp
  rw [hcomp]
  have hg1 : ‖g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    simp [g, Prod.norm_def]
  have hprod : ∏ _ : Fin j, ‖g‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hg1
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ j (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) p.2‖ * ∏ _ : Fin j, ‖g‖
      ≤ ‖iteratedFDeriv ℝ j (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) p.2‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedDeriv j (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) p.2‖ := by
        rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    _ ≤ max |cp| |cn| * |p.2| ^ r * |p.2|⁻¹ ^ j := by
        have hpos : 0 < |p.2| := abs_pos.mpr hp
        have hrpow : |p.2| ^ (r - j) = |p.2| ^ r * |p.2|⁻¹ ^ j := by
          rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]
        rcases lt_or_gt_of_ne hp with hneg | hgt
        · have hev : (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) =ᶠ[𝓝 p.2]
              fun η : ℝ ↦ (((-η) ^ r : ℝ) : ℂ) := by
            filter_upwards [isOpen_Iio.mem_nhds hneg] with η hη; rw [abs_of_neg hη]
          rw [hev.iteratedDeriv_eq, hcn p.2 hneg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hneg).le _),
            ← abs_of_neg hneg, hrpow]
          calc |cn| * (|p.2| ^ r * |p.2|⁻¹ ^ j)
              = |cn| * |p.2| ^ r * |p.2|⁻¹ ^ j := by ring
            _ ≤ max |cp| |cn| * |p.2| ^ r * |p.2|⁻¹ ^ j := by
                have hlr : |cn| ≤ max |cp| |cn| := le_max_right _ _
                gcongr
        · have hev : (fun η : ℝ ↦ ((|η| ^ r : ℝ) : ℂ)) =ᶠ[𝓝 p.2]
              fun η : ℝ ↦ ((η ^ r : ℝ) : ℂ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt] with η hη; rw [abs_of_pos hη]
          rw [hev.iteratedDeriv_eq, hcp p.2 hgt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hgt.le _)]
          have h_eq : |cp| * p.2 ^ (r - j) = |cp| * |p.2| ^ r * |p.2|⁻¹ ^ j := by
            conv_lhs => rw [← abs_of_pos hgt]
            rw [hrpow]; ring
          rw [h_eq]
          have hll : |cp| ≤ max |cp| |cn| := le_max_left _ _
          gcongr

private def rpowMulFun (r : ℝ) (Φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((|p.2| ^ r : ℝ) : ℂ) * Φ p

private theorem rpowMulFun_prod_small (r : ℝ) (k n : ℕ) :
    ∃ C ≥ 0, ∀ (Φ : 𝓢(ℝ × ℝ, ℂ)), Φ ∈ schwartzYSubmodule → ∀ x ξ : ℝ, ξ ≠ 0 → |ξ| ≤ 1 →
      |x| ^ k * ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖ ≤
        C * |ξ| ^ 2 *
          (((Finset.range (n + 1)).sup fun j ↦
            SchwartzMap.seminorm ℂ k (n - j + (n + Nat.ceil |r| + 2))) Φ) := by
  let M : ℕ := Nat.ceil |r|
  choose Cj hCj0 hCj using fun j ↦ norm_iteratedFDeriv_absRpowC_snd_le j r
  let C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cj j
  refine ⟨C, Finset.sum_nonneg fun j _ ↦ by have := hCj0 j; positivity,
    fun Φ hΦ x ξ hξ hξ1 ↦ ?_⟩
  let s : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≠ 0}
  have hs_open : IsOpen s := isClosed_singleton.isOpen_compl.preimage continuous_snd
  have hcd1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ ((|q.2| ^ r : ℝ) : ℂ)) s := fun q hq ↦
    ((contDiffAt_absRpowC hq r).comp q
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt).contDiffWithinAt
  have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := ∞) (n := n)
    hcd1 (Φ.smooth ⊤).contDiffOn hs_open.uniqueDiffOn (show (x, ξ) ∈ s from hξ) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n hs_open (show (x, ξ) ∈ s from hξ)] at hle
  change ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖ ≤ _ at hle
  refine (mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg x) k)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [iteratedFDerivWithin_of_isOpen j hs_open (show (x, ξ) ∈ s from hξ),
    iteratedFDerivWithin_of_isOpen (n - j) hs_open (show (x, ξ) ∈ s from hξ)]
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 := hCj j (x, ξ) hξ
  have h2 := vertical_mvt_bound hΦ k (n - j) (n + M + 2) x ξ
  have hsem : SchwartzMap.seminorm ℂ k (n - j + (n + M + 2)) Φ ≤
      ((Finset.range (n + 1)).sup fun i ↦
        SchwartzMap.seminorm ℂ k (n - i + (n + M + 2))) Φ :=
    Seminorm.le_def.mp (Finset.le_sup (f := fun i ↦
      SchwartzMap.seminorm ℂ k (n - i + (n + M + 2))) hj) Φ
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have h_pow : |ξ| ^ r * |ξ|⁻¹ ^ j * |ξ| ^ (n + M + 2) ≤ |ξ| ^ 2 := by
    have hinv : |ξ|⁻¹ ^ j = |ξ| ^ (-(j : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hξ_pos.le]
    have hnat : |ξ| ^ (n + M + 2) = |ξ| ^ ((n + M + 2 : ℕ) : ℝ) := (Real.rpow_natCast ..).symm
    rw [hinv, hnat, ← Real.rpow_add hξ_pos, ← Real.rpow_add hξ_pos]
    have hexp : (2 : ℝ) ≤ r + -(j : ℝ) + ((n + M + 2 : ℕ) : ℝ) := by
      have hr : -(M : ℝ) ≤ r := by
        have := (abs_le.mp (Nat.le_ceil |r|)).1; linarith
      have hjr : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le
      push_cast; linarith
    calc |ξ| ^ (r + -(j : ℝ) + ((n + M + 2 : ℕ) : ℝ))
        ≤ |ξ| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hξ_pos hξ1 hexp
      _ = |ξ| ^ 2 := by norm_cast
  calc |x| ^ k * ((n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦
          ((|q.2| ^ r : ℝ) : ℂ)) (x, ξ)‖ * ‖iteratedFDeriv ℝ (n - j) (Φ : ℝ × ℝ → ℂ) (x, ξ)‖)
      = (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦
          ((|q.2| ^ r : ℝ) : ℂ)) (x, ξ)‖ *
          (|x| ^ k * ‖iteratedFDeriv ℝ (n - j) Φ (x, ξ)‖) := by ring
    _ ≤ (n.choose j : ℝ) * (Cj j * |ξ| ^ r * |ξ|⁻¹ ^ j) *
          (SchwartzMap.seminorm ℂ k (n - j + (n + M + 2)) Φ * |ξ| ^ (n + M + 2)) := by
          have := hCj0 j
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (by positivity)
            (by positivity)
    _ = (n.choose j : ℝ) * Cj j * (|ξ| ^ r * |ξ|⁻¹ ^ j * |ξ| ^ (n + M + 2)) *
          SchwartzMap.seminorm ℂ k (n - j + (n + M + 2)) Φ := by ring
    _ ≤ (n.choose j : ℝ) * Cj j * |ξ| ^ 2 *
          ((Finset.range (n + 1)).sup fun i ↦
            SchwartzMap.seminorm ℂ k (n - i + (n + M + 2))) Φ := by
          have := hCj0 j; gcongr
    _ = _ := by ring

private theorem rpowMulFun_smooth_and_flat (r : ℝ) {Φ : 𝓢(ℝ × ℝ, ℂ)}
    (hΦ : Φ ∈ schwartzYSubmodule) (n : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ n (rpowMulFun r Φ)) ∧
      (∀ x : ℝ, iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, 0) = 0) := by
  let s : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≠ 0}
  have h_diff_ne (m : ℕ) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ m (rpowMulFun r Φ)) p :=
    (((contDiffAt_absRpowC hp r).comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt).mul
      (Φ.smooth ⊤).contDiffAt).differentiableAt_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top m)
  have h_has_zero (m : ℕ) (hm0 : ∀ x : ℝ, iteratedFDeriv ℝ m (rpowMulFun r Φ) (x, 0) = 0)
      (x : ℝ) : HasFDerivAt (iteratedFDeriv ℝ m (rpowMulFun r Φ))
        (0 : (ℝ × ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℂ) (x, 0) := by
    obtain ⟨C, hC0, hC⟩ := rpowMulFun_prod_small r 0 m
    let Sm : ℝ := ((Finset.range (m + 1)).sup fun j ↦
      SchwartzMap.seminorm ℂ 0 (m - j + (m + Nat.ceil |r| + 2))) Φ
    refine hasFDerivAt_zero_of_isBigO_sq (hm0 x) (Sm * C) fun ⟨y, η⟩ hy ↦ ?_
    have hη1 : |η| ≤ 1 := by
      have hmax := (le_max_right |y - x| |η - 0|).trans hy
      simpa [Real.norm_eq_abs] using hmax
    have hη_sq : |η| ^ 2 ≤ ‖((y, η) : ℝ × ℝ) - (x, 0)‖ ^ 2 := by
      have : |η| ≤ ‖((y, η) : ℝ × ℝ) - (x, 0)‖ := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg η) this 2
    by_cases hη0 : η = 0
    · subst hη0; rw [hm0 y, norm_zero]
      exact mul_nonneg (mul_nonneg (apply_nonneg _ _) hC0) (sq_nonneg _)
    · have hpt := hC Φ hΦ y η hη0 hη1
      simp only [pow_zero, one_mul] at hpt
      calc ‖iteratedFDeriv ℝ m (rpowMulFun r Φ) (y, η)‖
          ≤ C * |η| ^ 2 * Sm := hpt
        _ = Sm * C * |η| ^ 2 := by ring
        _ ≤ Sm * C * ‖((y, η) : ℝ × ℝ) - (x, 0)‖ ^ 2 := by
            have : 0 ≤ Sm * C := mul_nonneg (apply_nonneg _ _) hC0
            gcongr
  induction n with
  | zero =>
    have h0 (x : ℝ) : iteratedFDeriv ℝ 0 (rpowMulFun r Φ) (x, 0) = 0 := by
      ext v
      simp [iteratedFDeriv_zero_apply, rpowMulFun,
        mem_schwartzYSubmodule_iff.mp hΦ 0 x |> fun h ↦ by
          simpa [iteratedFDeriv_zero_apply] using congrArg (fun L ↦ L Fin.elim0) h]
    exact ⟨fun ⟨x, ξ⟩ ↦ if hξ : ξ = 0 then hξ ▸ (h_has_zero 0 h0 x).differentiableAt
      else h_diff_ne 0 hξ, h0⟩
  | succ n ih =>
    have h0 (x : ℝ) : iteratedFDeriv ℝ (n + 1) (rpowMulFun r Φ) (x, 0) = 0 := by
      ext v
      rw [iteratedFDeriv_succ_apply_left, (h_has_zero n ih.2 x).fderiv]
      simp
    exact ⟨fun ⟨x, ξ⟩ ↦ if hξ : ξ = 0 then hξ ▸ (h_has_zero (n + 1) h0 x).differentiableAt
      else h_diff_ne (n + 1) hξ, h0⟩

private theorem rpowMulFun_uniform_bound (r : ℝ) (k n : ℕ) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (Φ : 𝓢(ℝ × ℝ, ℂ)), Φ ∈ schwartzYSubmodule → ∀ p : ℝ × ℝ,
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) p‖ ≤
          C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) Φ) := by
  let M : ℕ := Nat.ceil |r|
  obtain ⟨Cs, hCs0, hCs⟩ := rpowMulFun_prod_small r k n
  obtain ⟨Cs0, hCs00, hCs0'⟩ := rpowMulFun_prod_small r 0 n
  choose Cj hCj0 hCj using fun j ↦ norm_iteratedFDeriv_absRpowC_snd_le j r
  let Is : Finset (ℕ × ℕ) := (Finset.range (n + 1)).biUnion fun j ↦
    {(k, n - j + (n + M + 2)), (0, n - j + (n + M + 2)), (k + M, n - j)}
  let Cl : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * Cj j
  let C : ℝ := 2 ^ k * (Cs + Cs0) + Cl
  have hC0 : 0 ≤ C := by
    have hCl : 0 ≤ Cl := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCj0 j)
    positivity
  refine ⟨Is, C, hC0, fun Φ hΦ ⟨x, ξ⟩ ↦ ?_⟩
  let S := Is.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) Φ
  have hS : 0 ≤ S := apply_nonneg _ _
  by_cases hξ0 : ξ = 0
  · subst hξ0
    rw [(rpowMulFun_smooth_and_flat r hΦ n).2 x, norm_zero, mul_zero]
    exact mul_nonneg hC0 hS
  by_cases hξ1 : |ξ| ≤ 1
  · have h_norm : ‖((x, ξ) : ℝ × ℝ)‖ ^ k ≤ (2 ^ k : ℝ) * (|x| ^ k + 1) := by
      have h1 : ‖((x, ξ) : ℝ × ℝ)‖ ≤ |x| + 1 := by
        simp only [Prod.norm_def, Real.norm_eq_abs]
        exact max_le (by linarith) (by linarith [abs_nonneg x])
      calc ‖((x, ξ) : ℝ × ℝ)‖ ^ k ≤ (|x| + 1) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
        _ ≤ (2 ^ k : ℝ) * (|x| ^ k + 1) := by
            rcases le_total |x| 1 with hx | hx
            · calc (|x| + 1) ^ k ≤ (1 + 1) ^ k := by gcongr
                _ = 2 ^ k * 1 := by norm_num
                _ ≤ 2 ^ k * (|x| ^ k + 1) := by gcongr; linarith [pow_nonneg (abs_nonneg x) k]
            · calc (|x| + 1) ^ k ≤ (|x| + |x|) ^ k := by gcongr
                _ = 2 ^ k * |x| ^ k := by rw [← two_mul, mul_pow]
                _ ≤ 2 ^ k * (|x| ^ k + 1) := by gcongr; linarith
    have hsup1 : ((Finset.range (n + 1)).sup fun j ↦
        SchwartzMap.seminorm ℂ k (n - j + (n + M + 2))) Φ ≤ S :=
      Seminorm.finset_sup_apply_le hS fun j hj ↦
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
          (b := (k, n - j + (n + M + 2)))
          (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)) Φ).trans_eq'
          (by rw [SchwartzMap.schwartzSeminormFamily_apply])
    have hsup0 : ((Finset.range (n + 1)).sup fun j ↦
        SchwartzMap.seminorm ℂ 0 (n - j + (n + M + 2))) Φ ≤ S :=
      Seminorm.finset_sup_apply_le hS fun j hj ↦
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
          (b := (0, n - j + (n + M + 2)))
          (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)) Φ).trans_eq'
          (by rw [SchwartzMap.schwartzSeminormFamily_apply])
    have hξ2 : |ξ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ξ) hξ1
    have h1 : |x| ^ k * ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖ ≤ Cs * S :=
      calc |x| ^ k * ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖
          ≤ Cs * |ξ| ^ 2 * ((Finset.range (n + 1)).sup fun j ↦
              SchwartzMap.seminorm ℂ k (n - j + (n + M + 2))) Φ := hCs Φ hΦ x ξ hξ0 hξ1
        _ ≤ Cs * 1 * S := by gcongr
        _ = Cs * S := by ring
    have h2 : ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖ ≤ Cs0 * S := by
      have h0 := hCs0' Φ hΦ x ξ hξ0 hξ1
      simp only [pow_zero, one_mul] at h0
      calc ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖
          ≤ Cs0 * |ξ| ^ 2 * ((Finset.range (n + 1)).sup fun j ↦
              SchwartzMap.seminorm ℂ 0 (n - j + (n + M + 2))) Φ := h0
        _ ≤ Cs0 * 1 * S := by gcongr
        _ = Cs0 * S := by ring
    calc ‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖
        ≤ 2 ^ k * (|x| ^ k + 1) * ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖ := by gcongr
      _ = 2 ^ k * (|x| ^ k * ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖ +
            ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖) := by ring
      _ ≤ 2 ^ k * (Cs * S + Cs0 * S) := by gcongr
      _ ≤ C * S := by
          dsimp [C]
          have hCl : 0 ≤ Cl := Finset.sum_nonneg fun j _ ↦ by have := hCj0 j; positivity
          nlinarith
  · have hgt : 1 < |ξ| := lt_of_not_ge hξ1
    let s : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≠ 0}
    have hs_open : IsOpen s := isClosed_singleton.isOpen_compl.preimage continuous_snd
    have hcd1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ ((|q.2| ^ r : ℝ) : ℂ)) s := fun q hq ↦
      ((contDiffAt_absRpowC hq r).comp q
        (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffAt).contDiffWithinAt
    have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := ∞) (n := n)
      hcd1 (Φ.smooth ⊤).contDiffOn hs_open.uniqueDiffOn (show (x, ξ) ∈ s from hξ0) (mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen n hs_open (show (x, ξ) ∈ s from hξ0)] at hle
    change ‖iteratedFDeriv ℝ n (rpowMulFun r Φ) (x, ξ)‖ ≤ _ at hle
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun j : ℕ ↦ (n.choose j : ℝ) * Cj j * S)
      fun j hj ↦ ?_).trans ?_
    · rw [iteratedFDerivWithin_of_isOpen j hs_open (show (x, ξ) ∈ s from hξ0),
        iteratedFDerivWithin_of_isOpen (n - j) hs_open (show (x, ξ) ∈ s from hξ0)]
      have h1 := hCj j (x, ξ) hξ0
      have h_pow : |ξ| ^ r * |ξ|⁻¹ ^ j ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ M := by
        have hr_le : |ξ| ^ r ≤ |ξ| ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le (le_trans (le_abs_self r) (Nat.le_ceil |r|))
        have hinv : |ξ|⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hgt.le)
        have hnorm : |ξ| ≤ ‖((x, ξ) : ℝ × ℝ)‖ := by
          simp [Prod.norm_def, Real.norm_eq_abs]
        calc |ξ| ^ r * |ξ|⁻¹ ^ j ≤ |ξ| ^ (M : ℝ) * 1 := by gcongr
          _ = |ξ| ^ M := by rw [mul_one, Real.rpow_natCast]
          _ ≤ ‖((x, ξ) : ℝ × ℝ)‖ ^ M := pow_le_pow_left₀ (abs_nonneg ξ) hnorm M
      have hΦ_le : ‖((x, ξ) : ℝ × ℝ)‖ ^ (k + M) * ‖iteratedFDeriv ℝ (n - j) Φ (x, ξ)‖ ≤ S :=
        (Φ.le_seminorm ℂ (k + M) (n - j) (x, ξ)).trans (by
          rw [← SchwartzMap.schwartzSeminormFamily_apply]
          exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ)
            (b := (k + M, n - j)) (Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩)) Φ)
      calc ‖((x, ξ) : ℝ × ℝ)‖ ^ k * ((n.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ ((|q.2| ^ r : ℝ) : ℂ)) (x, ξ)‖ *
            ‖iteratedFDeriv ℝ (n - j) (Φ : ℝ × ℝ → ℂ) (x, ξ)‖)
          = (n.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦ ((|q.2| ^ r : ℝ) : ℂ)) (x, ξ)‖ *
              (‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖iteratedFDeriv ℝ (n - j) Φ (x, ξ)‖) := by ring
        _ ≤ (n.choose j : ℝ) * (Cj j * |ξ| ^ r * |ξ|⁻¹ ^ j) *
              (‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖iteratedFDeriv ℝ (n - j) Φ (x, ξ)‖) := by
              have h1' : ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ ↦
                  ((|q.2| ^ r : ℝ) : ℂ)) (x, ξ)‖ ≤ Cj j * |ξ| ^ r * |ξ|⁻¹ ^ j := h1
              gcongr
        _ ≤ (n.choose j : ℝ) * Cj j * ‖((x, ξ) : ℝ × ℝ)‖ ^ M *
              (‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖iteratedFDeriv ℝ (n - j) Φ (x, ξ)‖) := by
              have := hCj0 j
              calc _ = (n.choose j : ℝ) * Cj j * (|ξ| ^ r * |ξ|⁻¹ ^ j) *
                  (‖((x, ξ) : ℝ × ℝ)‖ ^ k * ‖iteratedFDeriv ℝ (n - j) Φ (x, ξ)‖) := by ring
                _ ≤ _ := by gcongr
        _ = (n.choose j : ℝ) * Cj j *
              (‖((x, ξ) : ℝ × ℝ)‖ ^ (k + M) * ‖iteratedFDeriv ℝ (n - j) Φ (x, ξ)‖) := by
              rw [pow_add]; ring
        _ ≤ (n.choose j : ℝ) * Cj j * S := by have := hCj0 j; gcongr
    · rw [← Finset.sum_mul]
      change Cl * S ≤ C * S
      have hprod : 0 ≤ (2 : ℝ) ^ k * (Cs + Cs0) :=
        mul_nonneg (by positivity) (add_nonneg hCs0 hCs00)
      gcongr; dsimp [C]; linarith

/-- Continuous linear multiplication on `schwartzYSubmodule` by `p ↦ |p.2|^r` for any `r : ℝ`. -/
def rpowMulYCLM (r : ℝ) : schwartzYSubmodule →L[ℂ] schwartzYSubmodule :=
  let toSch (Φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ) :=
    { toFun := rpowMulFun r (Φ : 𝓢(ℝ × ℝ, ℂ))
      smooth' := contDiff_of_differentiable_iteratedFDeriv fun m _ ↦
        (rpowMulFun_smooth_and_flat r Φ.2 m).1
      decay' := fun k n ↦ by
        obtain ⟨I, C, _, hC⟩ := rpowMulFun_uniform_bound r k n
        exact ⟨C * (I.sup (schwartzSeminormFamily ℂ (ℝ × ℝ) ℂ) (Φ : 𝓢(ℝ × ℝ, ℂ))), hC _ Φ.2⟩ }
  let L : schwartzYSubmodule →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
    { toFun := toSch
      map_add' := fun Φ₁ Φ₂ ↦ by
        ext ⟨x, ξ⟩
        change rpowMulFun r ((Φ₁ + Φ₂ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) (x, ξ) =
          rpowMulFun r (Φ₁ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ) + rpowMulFun r (Φ₂ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)
        simp [rpowMulFun, mul_add]
      map_smul' := fun c Φ ↦ by
        ext ⟨x, ξ⟩
        change rpowMulFun r ((c • Φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) (x, ξ) =
          c * rpowMulFun r (Φ : 𝓢(ℝ × ℝ, ℂ)) (x, ξ)
        simp [rpowMulFun, mul_left_comm] }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded
      (Topology.IsInducing.withSeminorms (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ)
        (f := schwartzYSubmodule.subtype) .subtypeVal)
      (schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ) L fun ⟨k, n⟩ ↦ ?_
    obtain ⟨I, C, hC0, hC⟩ := rpowMulFun_uniform_bound r k n
    refine ⟨I, ⟨C, hC0⟩, fun Φ ↦ ?_⟩
    simp only [Seminorm.comp_apply, SchwartzMap.schwartzSeminormFamily_apply,
      ← SeminormFamily.finset_sup_comp]
    exact SchwartzMap.seminorm_le_bound ℂ k n (L Φ) (mul_nonneg hC0 (apply_nonneg _ _))
      (hC _ Φ.2)
  { toFun := fun Φ ↦ ⟨L Φ, mem_schwartzYSubmodule_iff.mpr fun n x ↦
      (rpowMulFun_smooth_and_flat r Φ.2 n).2 x⟩
    map_add' := fun Φ₁ Φ₂ ↦ Subtype.ext (L.map_add Φ₁ Φ₂)
    map_smul' := fun c Φ ↦ Subtype.ext (L.map_smul c Φ)
    cont := hcont.subtype_mk _ }

@[simp]
theorem rpowMulYCLM_apply_coe (r : ℝ) (Φ : schwartzYSubmodule) (p : ℝ × ℝ) :
    ((rpowMulYCLM r Φ : schwartzYSubmodule) : 𝓢(ℝ × ℝ, ℂ)) p =
      ((|p.2| ^ r : ℝ) : ℂ) * (Φ : 𝓢(ℝ × ℝ, ℂ)) p := by
  rw [rpowMulYCLM]; rfl

/-! ### 4. Derivative and Fourier integration-by-parts helpers -/

/-- Evaluation of `(lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) 1 ^ k) f` as `iteratedDeriv k f`. -/
theorem iterate_lineDerivOp_one_apply (f : 𝓢(ℝ, ℂ)) (k : ℕ) (w : ℝ) :
    (((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ k) f) w =
      iteratedDeriv k (f : ℝ → ℂ) w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : ⇑(((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ k) f) =
        iteratedDeriv k (f : ℝ → ℂ) := funext ih
    rw [hfun, iteratedDeriv_succ, fderiv_apply_one_eq_deriv]

/-- Iterated differentiation preserves `SchwartzMap.psiSubmodule ℝ`. -/
theorem iterate_lineDerivOp_one_mem_psi {f : 𝓢(ℝ, ℂ)}
    (hf : f ∈ SchwartzMap.psiSubmodule ℝ) (k : ℕ) :
    ((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ k) f ∈ SchwartzMap.psiSubmodule ℝ := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, LineDeriv.lineDerivOpCLM_apply]
    exact SchwartzMap.lineDerivOp_mem_flatSubmodule ih 1

/-- Composition of iterated derivatives:
`iteratedDeriv c (iteratedDeriv b f) = iteratedDeriv (b + c) f`. -/
theorem iteratedDeriv_comp_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℝ → E) (c b : ℕ) :
    iteratedDeriv c (iteratedDeriv b f) = iteratedDeriv (b + c) f := by
  induction c generalizing b with
  | zero => simp
  | succ c ih =>
    rw [iteratedDeriv_succ', ← iteratedDeriv_succ, ih (b + 1)]
    congr 1; omega

/-- Derivative norm scaling under conjugation and dilation:
`‖iteratedDeriv c (y ↦ star (f (ξ * y))) w‖ = |ξ|^c * ‖iteratedDeriv c f (ξ * w)‖`. -/
theorem norm_iteratedDeriv_star_comp_mul {f : 𝓢(ℝ, ℂ)} (c : ℕ) (ξ w : ℝ) :
    ‖iteratedDeriv c (fun y : ℝ ↦ star (f (ξ * y))) w‖ =
      |ξ| ^ c * ‖iteratedDeriv c (f : ℝ → ℂ) (ξ * w)‖ := by
  have hstar : ∀ (n : ℕ) (g : ℝ → ℂ) (u : ℝ), ContDiff ℝ n g →
      iteratedDeriv n (fun y ↦ star (g y)) u = star (iteratedDeriv n g u) := by
    intro n; induction n with
    | zero => intro g u _; simp
    | succ n ih =>
      intro g u hg
      have hev : iteratedDeriv n (fun y ↦ star (g y)) = fun y ↦ star (iteratedDeriv n g y) :=
        funext fun y ↦ ih g y (hg.of_le (Nat.cast_le.mpr (Nat.le_succ n)))
      rw [iteratedDeriv_succ, hev]
      have hd_g : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g u) u := by
        rw [iteratedDeriv_succ]
        exact (hg.differentiable_iteratedDeriv n (mod_cast Nat.lt_succ_self n) u).hasDerivAt
      exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hd_g).deriv
  have h1 : (fun y : ℝ ↦ star (f (ξ * y))) = fun y : ℝ ↦ star ((fun z : ℝ ↦ f (ξ * z)) y) := rfl
  rw [h1, hstar c (fun z : ℝ ↦ f (ξ * z)) w ((f.smooth c).comp (contDiff_const.mul contDiff_id)),
    norm_star, congrFun (iteratedDeriv_comp_const_smul (f.smooth c) ξ) w, norm_smul,
    Real.norm_eq_abs, abs_pow]

/-- Fourier integration-by-parts decay bound for a Schwartz function `σ : 𝓢(ℝ, ℂ)`:
`‖x‖^k * ‖∫ w, σ w * exp(i x w)‖ ≤ ∫ w, ‖iteratedDeriv k σ w‖`. -/
theorem integral_mul_cexp_bound_of_schwartz (σ : 𝓢(ℝ, ℂ)) (k : ℕ) (x : ℝ) :
    |x| ^ k * ‖∫ w : ℝ, σ w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤
      ∫ w : ℝ, ‖iteratedDeriv k (σ : ℝ → ℂ) w‖ := by
  have hline (m : ℕ) : (∂_{(1 : ℝ)})^[m] σ =
      ((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ m) σ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp,
        LineDeriv.lineDerivOpCLM_apply]
  have hinv := SchwartzMap.fourierInv_iterate_lineDerivOp_apply σ (1 : ℝ) k (x / (2 * Real.pi))
  rw [hline k] at hinv
  have h_eval1 : 𝓕⁻ σ (x / (2 * Real.pi)) =
      ∫ w : ℝ, σ w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm (σ w)]
    congr 2; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have h_coeff : (-(2 * Real.pi * Complex.I) * ⟪x / (2 * Real.pi), (1 : ℝ)⟫) =
      -Complex.I * (x : ℂ) := by
    simp only [RCLike.inner_apply, conj_trivial, one_mul]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [h_eval1, h_coeff, smul_eq_mul] at hinv
  have hnorm_lhs : ‖(-Complex.I * (x : ℂ)) ^ k *
      ∫ w : ℝ, σ w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ =
      |x| ^ k * ‖∫ w : ℝ, σ w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ := by
    rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  have hint_eq : Integrable (fun w : ℝ ↦ ‖iteratedDeriv k (σ : ℝ → ℂ) w‖) volume := by
    have hfun : (fun w : ℝ ↦ ‖iteratedDeriv k (σ : ℝ → ℂ) w‖) =
        fun w : ℝ ↦ ‖((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ k) σ w‖ :=
      funext fun w ↦ by rw [iterate_lineDerivOp_one_apply]
    rw [hfun]
    exact (((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ k) σ).integrable.norm
  rw [← hnorm_lhs, ← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) hint_eq (.of_forall fun w ↦ ?_))
  dsimp only
  rw [smul_eq_mul, norm_mul,
    show (((2 * Real.pi * ⟪w, x / (2 * Real.pi)⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * ⟪w, x / (2 * Real.pi)⟫ : ℝ) : ℂ) by ring,
    Complex.norm_exp_I_mul_ofReal, one_mul, iterate_lineDerivOp_one_apply]

end Papers.arxiv_2509_17909
