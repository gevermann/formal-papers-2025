module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Papers.arxiv_2511_05783.Definitions
public import Papers.arxiv_2511_05783.PeriodicHolderReflection
public import Papers.arxiv_2511_05783.RegularizedInitialData
public import TauCeti.Analysis.Holder.Bilinear
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.Parabolic.Holder.Schauder
import TauCeti.Analysis.PDE.Parabolic.Holder.Smooth
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Uniform Interior Parabolic Schauder Estimate for Regularized Cylindrical Solutions

This module establishes a uniform-in-`ε` interior parabolic `C^{2, 1/2}` Schauder estimate on
interior boxes `[a, b] × [t₁, T] ⊂ (a', b') × (t₁', T]` for classical solutions `v` of the
gauge-transformed regularized cylindrical equation `v_t - A_ε v_{xx} - C_ε v = 0`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2511_05783.boxCutoff`: smooth space-time cutoff in `ParabolicC2HolderSpace`
  equal to `1` on an open neighborhood of `[a, b] × [t₁, T]` and vanishing on an open neighborhood
  of the complement of `(a', b') × (t₁', T]`.
- `Papers.arxiv_2511_05783.clampIcc`, `Papers.arxiv_2511_05783.clampedGaugeA`,
  `Papers.arxiv_2511_05783.clampedGaugeC`,
  `Papers.arxiv_2511_05783.exists_uniform_clampedGaugeA_lower`,
  `Papers.arxiv_2511_05783.exists_uniform_clampedGauge_norm_bound`: clamped uniform-in-`ε`
  parabolic Hölder extensions of the gauge coefficients `A_ε`, `C_ε` away from `x = 0`.
- `Papers.arxiv_2511_05783.norm_mulHolder_le_of_box_bounds`,
  `Papers.arxiv_2511_05783.box_holder_value`,
  `Papers.arxiv_2511_05783.box_holder_spatialFDeriv`: elementary 1D space-time interpolation
  yielding uniform `1/2`-Hölder bounds on `v` and `v_x` inside the cutoff support.
- `Papers.arxiv_2511_05783.exists_uniform_interior_parabolicC2Holder_bound`,
  `Papers.arxiv_2511_05783.uniform_interior_equicontinuity_of_bound`: uniform-in-`ε` interior
  `ParabolicC2HolderSpace` bound for `χ v` and resulting uniform equicontinuity of `v`, `v_x`,
  `v_{xx}`, `v_t` on `[a, b] × [t₁, T]`.
-/

public section

open Filter Metric Real Set Topology TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2511_05783

/-! ### Private Algebraic and Geometric Utilities -/

private theorem dist_le_rpow_half_of_le_one {X : Type*} [MetricSpace X] {p q : X}
    (hd : dist p q ≤ 1) : dist p q ≤ (dist p q) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have hsq : (dist p q) ^ 2 ≤ dist p q := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq)

private theorem slab_eq_slabMk {T : ℝ} (p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :
    p = slabMk (e1OfReal (p.1.space 0)) (slabTime p) := by
  apply Subtype.ext
  exact ParabolicSpaceTime.ext
    (by rw [space_slabMk, ← realOfE1_apply, e1OfReal_realOfE1])
    (by rw [time_slabMk, coe_slabTime])

-- Keep nested operator-space typeclass search shallow.
private noncomputable local instance instNACG_E1L :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := inferInstance
private noncomputable local instance instNS_E1L :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := inferInstance
private noncomputable local instance instNACG_E1LL :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
  inferInstance
private noncomputable local instance instNS_E1LL :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
  inferInstance

private noncomputable def evalE1 : (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (e1OfReal 1)

private noncomputable def evalE1₂ :
    (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  evalE1.comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (e1OfReal 1))

private theorem norm_evalE1_le_one : ‖evalE1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa [evalE1] using L.le_opNorm (e1OfReal 1)

private theorem norm_evalE1₂_le_one : ‖evalE1₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ by
    have h1 : ‖B (e1OfReal 1) (e1OfReal 1)‖ ≤ ‖B (e1OfReal 1)‖ * ‖e1OfReal 1‖ :=
      (B (e1OfReal 1)).le_opNorm _
    simpa [evalE1₂, evalE1] using h1.trans (by simpa using B.le_opNorm (e1OfReal 1))

private theorem norm_compLeftL_evalE1_le {T : ℝ}
    (f : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T)
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :
    ‖HolderSpace.compLeftL evalE1 f‖ ≤ ‖f‖ := by
  have h1 : ‖HolderSpace.compLeftL evalE1 f‖ ≤ ‖evalE1‖ * ‖f‖ :=
    ((HolderSpace.compLeftL evalE1).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (HolderSpace.norm_compLeftL_le evalE1) (norm_nonneg f))
  exact h1.trans (by simpa using mul_le_mul_of_nonneg_right norm_evalE1_le_one (norm_nonneg f))

private theorem norm_compLeftL_evalE1₂_le {T : ℝ}
    (f : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T)
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :
    ‖HolderSpace.compLeftL evalE1₂ f‖ ≤ ‖f‖ := by
  have h1 : ‖HolderSpace.compLeftL evalE1₂ f‖ ≤ ‖evalE1₂‖ * ‖f‖ :=
    ((HolderSpace.compLeftL evalE1₂).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (HolderSpace.norm_compLeftL_le evalE1₂) (norm_nonneg f))
  exact h1.trans (by simpa using mul_le_mul_of_nonneg_right norm_evalE1₂_le_one (norm_nonneg f))

private theorem norm_mulCLM_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y ↦ by
    simp [Real.norm_eq_abs]

private theorem continuous_slab_x (T : ℝ) :
    Continuous (fun p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T ↦ p.1.space 0) := by
  simpa only [Function.comp_def, e1LinearIsometryEquiv_apply] using
    (e1LinearIsometryEquiv.continuous.comp ParabolicSpaceTime.continuous_space).comp
      continuous_subtype_val

private theorem continuous_slab_t (T : ℝ) :
    Continuous (fun p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T ↦ p.1.time) :=
  ParabolicSpaceTime.continuous_time.comp continuous_subtype_val

/-! ### Step 1: Smooth Space-Time Box Cutoff -/

private theorem parabolicC2Holder_const_derivs_of_eqOn {T : ℝ≥0} {hT : (0 : ℝ) < T}
    {χ : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT}
    {V : Set (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T)} (hV_open : IsOpen V) (c : ℝ)
    (hV_eq : EqOn χ
      (ParabolicC2HolderSpace.const (α := halfNN) (E := EuclideanSpace ℝ (Fin 1)) (hab := hT) c) V)
    {p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T} (hpV : p ∈ V) :
    χ p = c ∧
    ParabolicC2HolderSpace.spatialFDerivL χ p = 0 ∧
    ParabolicC2HolderSpace.spatialSecondFDerivL χ p = 0 ∧
    ParabolicC2HolderSpace.timeDerivL χ p = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hV_eq hpV, ParabolicC2HolderSpace.const_apply]
  · rw [ParabolicC2HolderSpace.eqOn_spatialFDerivL_of_eqOn hV_open hV_eq hpV,
      ParabolicC2HolderSpace.spatialFDerivL_const, FunLike.coe_zero, Pi.zero_apply]
  · rw [ParabolicC2HolderSpace.eqOn_spatialSecondFDerivL_of_eqOn hV_open hV_eq hpV,
      ParabolicC2HolderSpace.spatialSecondFDerivL_const, HolderSpace.zero_apply]
  · rw [ParabolicC2HolderSpace.eqOn_timeDerivL_of_eqOn hV_open hV_eq hpV,
      ParabolicC2HolderSpace.timeDerivL_const, HolderSpace.zero_apply]

private theorem exists_parabolic_prod_of_plateaus {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a_out b_out t_out : ℝ} {η₁ η₂ : ℝ → ℝ}
    (hη₁_cd : ContDiff ℝ (⊤ : ℕ∞) η₁) (hη₁_supp : ∀ r ∉ Ioo a_out b_out, η₁ r = 0)
    (hη₂_cd : ContDiff ℝ (⊤ : ℕ∞) η₂) (hη₂_supp : ∀ r ∉ Ioo t_out ((T : ℝ) + 1), η₂ r = 0) :
    ∃ χ : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT,
      ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T, χ p = η₁ (p.1.space 0) * η₂ p.1.time := by
  let f : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun z ↦ η₁ (z.1 0) * η₂ z.2
  have h3le : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)
  have hf_cd : ContDiff ℝ 3 f := by
    simpa only [f, Function.comp_def, e1LinearIsometryEquiv_apply] using
      ((hη₁_cd.of_le h3le).comp (e1LinearIsometryEquiv.contDiff.comp contDiff_fst)).mul
        ((hη₂_cd.of_le h3le).comp contDiff_snd)
  have hf_supp : HasCompactSupport f := by
    set R := max |a_out| |b_out|
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).prod
        (isCompact_Icc (a := t_out) (b := (T : ℝ) + 1))) fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    have h1 : z.1 0 ∈ Ioo a_out b_out := by
      by_contra hnot; exact left_ne_zero_of_mul hz (hη₁_supp _ hnot)
    have h2 : z.2 ∈ Ioo t_out ((T : ℝ) + 1) := by
      by_contra hnot; exact right_ne_zero_of_mul hz (hη₂_supp _ hnot)
    refine ⟨?_, Ioo_subset_Icc_self h2⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_e1]
    have haR : -R ≤ a_out := by linarith [neg_abs_le a_out, le_max_left |a_out| |b_out|]
    have hbR : b_out ≤ R := (le_abs_self b_out).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨_, _, hcomp⟩ :=
    ParabolicC2HolderSpace.exists_norm_le_comp_coords (α := halfNN) halfNN_le_one hf_cd hf_supp
  obtain ⟨χ, hχ_eq, _⟩ := hcomp (0, 0) 0 T hT
  exact ⟨χ, fun p ↦ by simpa [f] using hχ_eq p⟩

private theorem exists_boxCutoff_aux {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha'a : a' < a) (_hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (_ht₁T : t₁ < T) :
    ∃ χ : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT,
      (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
        p.1.space 0 ∈ Icc a b → p.1.time ∈ Icc t₁ T →
          χ p = 1 ∧
          ParabolicC2HolderSpace.spatialFDerivL χ p = 0 ∧
          ParabolicC2HolderSpace.spatialSecondFDerivL χ p = 0 ∧
          ParabolicC2HolderSpace.timeDerivL χ p = 0) ∧
      (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
        ¬(p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time) →
          χ p = 0 ∧
          ParabolicC2HolderSpace.spatialFDerivL χ p = 0 ∧
          ParabolicC2HolderSpace.spatialSecondFDerivL χ p = 0 ∧
          ParabolicC2HolderSpace.timeDerivL χ p = 0) ∧
      χ.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = 0 := by
  set a_out := (2 * a' + a) / 3; set a_in := (a' + 2 * a) / 3
  set b_in := (2 * b + b') / 3; set b_out := (b + 2 * b') / 3
  set t_out := (2 * t₁' + t₁) / 3; set t_in := (t₁' + 2 * t₁) / 3
  have ha_gap : 0 < a_in - a_out := by dsimp [a_in, a_out]; linarith
  have hb_gap : 0 < b_out - b_in := by dsimp [b_in, b_out]; linarith
  have ht_gap : 0 < t_in - t_out := by dsimp [t_in, t_out]; linarith
  obtain ⟨η₁, hη₁_cd, hη₁_0, hη₁_1, hη₁_supp, hη₁_plat, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := a_out) (b := b_out) (lt_min ha_gap hb_gap)
  obtain ⟨η₂, hη₂_cd, hη₂_0, hη₂_1, hη₂_supp, hη₂_plat, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := t_out) (b := (T : ℝ) + 1) (lt_min ht_gap zero_lt_one)
  obtain ⟨χ, hχ_val⟩ := exists_parabolic_prod_of_plateaus hT hη₁_cd hη₁_supp hη₂_cd hη₂_supp
  set V : Set (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :=
    {p | p.1.space 0 ∈ Ioo a_in b_in ∧ t_in < p.1.time}
  have hV_open : IsOpen V :=
    (isOpen_Ioo.preimage (continuous_slab_x T)).inter (isOpen_Ioi.preimage (continuous_slab_t T))
  have hV_eq : EqOn χ
      (ParabolicC2HolderSpace.const (α := halfNN) (E := EuclideanSpace ℝ (Fin 1)) (hab := hT)
        (1 : ℝ)) V := fun p hp ↦ by
    rw [hχ_val, ParabolicC2HolderSpace.const_apply,
      hη₁_plat _ ⟨by linarith [hp.1.1, min_le_left (a_in - a_out) (b_out - b_in)],
        by linarith [hp.1.2, min_le_right (a_in - a_out) (b_out - b_in)]⟩,
      hη₂_plat _ ⟨by linarith [hp.2, min_le_left (t_in - t_out) (1 : ℝ)],
        by linarith [(mem_slab.mp p.2).2, min_le_right (t_in - t_out) (1 : ℝ)]⟩, mul_one]
  set U : Set (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :=
    {p | p.1.space 0 < a_out ∨ b_out < p.1.space 0 ∨ p.1.time < t_out}
  have hU_open : IsOpen U :=
    (isOpen_Iio.preimage (continuous_slab_x T)).union
      ((isOpen_Ioi.preimage (continuous_slab_x T)).union
        (isOpen_Iio.preimage (continuous_slab_t T)))
  have hU_eq : EqOn χ
      (ParabolicC2HolderSpace.const (α := halfNN) (E := EuclideanSpace ℝ (Fin 1)) (hab := hT)
        (0 : ℝ)) U := fun p hp ↦ by
    rw [hχ_val, ParabolicC2HolderSpace.const_apply]
    rcases hp with h | h | h
    · rw [hη₁_supp _ (fun hm ↦ by linarith [hm.1]), zero_mul]
    · rw [hη₁_supp _ (fun hm ↦ by linarith [hm.2]), zero_mul]
    · rw [hη₂_supp _ (fun hm ↦ by linarith [hm.1]), mul_zero]
  refine ⟨χ, fun p ↦ ?_, fun p hx ht ↦ ?_, fun p hnot ↦ ?_, ?_⟩
  · rw [hχ_val]
    exact ⟨mul_nonneg (hη₁_0 _) (hη₂_0 _),
      by nlinarith [hη₁_1 (p.1.space 0), hη₂_0 p.1.time, hη₂_1 p.1.time]⟩
  · have hpV : p ∈ V :=
      ⟨⟨by dsimp [a_in]; linarith [hx.1], by dsimp [b_in]; linarith [hx.2]⟩,
        by dsimp [t_in]; linarith [ht.1]⟩
    exact parabolicC2Holder_const_derivs_of_eqOn hV_open 1 hV_eq hpV
  · have hpU : p ∈ U := by
      by_cases h1 : p.1.space 0 ∈ Ioo a' b'
      · right; right; have : p.1.time ≤ t₁' := not_lt.mp fun hgt ↦ hnot ⟨h1, hgt⟩
        dsimp [t_out]; linarith
      · simp only [mem_Ioo, not_and_or, not_lt] at h1
        rcases h1 with hle | hge
        · left; dsimp [a_out]; linarith
        · right; left; dsimp [b_out]; linarith
    exact parabolicC2Holder_const_derivs_of_eqOn hU_open 0 hU_eq hpU
  · refine CkHolderSpace.ext fun x ↦ ?_
    rw [ParabolicC2HolderSpace.spatialTrace_apply, CkHolderSpace.coe_zero, Pi.zero_apply]
    have hpU : slabMk x ⟨0, left_mem_Icc.2 hT.le⟩ ∈ U := by
      right; right; simp only [time_slabMk]; dsimp [t_out]; linarith
    rw [hU_eq hpU, ParabolicC2HolderSpace.const_apply]

/-- Smooth space-time cutoff on `slab 0 T` equal to `1` on `[a, b] × [t₁, T]` (with vanishing
derivatives there) and vanishing together with its derivatives outside `(a', b') × (t₁', T]`. -/
noncomputable def boxCutoff {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (ht₁T : t₁ < T) :
    ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT :=
  (exists_boxCutoff_aux hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T).choose

theorem boxCutoff_mem_Icc {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (ht₁T : t₁ < T)
    (p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :
    boxCutoff hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T p ∈ Icc (0 : ℝ) 1 :=
  (exists_boxCutoff_aux hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T).choose_spec.1 p

theorem boxCutoff_eq_one_and_derivs_zero {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (ht₁T : t₁ < T)
    {p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T}
    (hx : p.1.space 0 ∈ Icc a b) (ht : p.1.time ∈ Icc t₁ T) :
    let χ := boxCutoff hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T
    χ p = 1 ∧
    ParabolicC2HolderSpace.spatialFDerivL χ p = 0 ∧
    ParabolicC2HolderSpace.spatialSecondFDerivL χ p = 0 ∧
    ParabolicC2HolderSpace.timeDerivL χ p = 0 :=
  (exists_boxCutoff_aux hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T).choose_spec.2.1 p hx ht

theorem boxCutoff_eq_zero_and_derivs_zero {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (ht₁T : t₁ < T)
    {p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T}
    (hnot : ¬(p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time)) :
    let χ := boxCutoff hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T
    χ p = 0 ∧
    ParabolicC2HolderSpace.spatialFDerivL χ p = 0 ∧
    ParabolicC2HolderSpace.spatialSecondFDerivL χ p = 0 ∧
    ParabolicC2HolderSpace.timeDerivL χ p = 0 :=
  (exists_boxCutoff_aux hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T).choose_spec.2.2.1 p hnot

theorem boxCutoff_spatialTrace_zero {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (ht₁T : t₁ < T) :
    (boxCutoff hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T).spatialTrace
      ⟨0, left_mem_Icc.2 hT.le⟩ = 0 :=
  (exists_boxCutoff_aux hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T).choose_spec.2.2.2

/-! ### Step 2: Clamped Uniform-in-`ε` Coefficients -/

/-- The `1`-Lipschitz clamping projection onto `[lo, hi]`. -/
def clampIcc (lo hi x : ℝ) : ℝ :=
  max lo (min hi x)

theorem clampIcc_def (lo hi : ℝ) :
    clampIcc lo hi = fun x ↦ max lo (min hi x) := by rfl

@[simp]
theorem clampIcc_apply (lo hi x : ℝ) :
    clampIcc lo hi x = max lo (min hi x) := by rfl

theorem clampIcc_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clampIcc lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clampIcc_eq_self {lo hi x : ℝ} (hx : x ∈ Icc lo hi) :
    clampIcc lo hi x = x := by
  rw [clampIcc_apply, min_eq_right hx.2, max_eq_right hx.1]

theorem abs_clampIcc_sub_le (lo hi x y : ℝ) :
    |clampIcc lo hi x - clampIcc lo hi y| ≤ |x - y| := by
  have hmin : |min hi x - min hi y| ≤ |x - y| := by
    rcases le_total hi x with hx | hx <;> rcases le_total hi y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  have hmax : ∀ u v : ℝ, |max lo u - max lo v| ≤ |u - v| := fun u v ↦ by
    rcases le_total lo u with hu | hu <;> rcases le_total lo v with hv | hv
    · simp [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hu, max_eq_left hv]
  exact (hmax _ _).trans hmin

private theorem holderWith_halfNN_of_dist_le' {X : Type*} [MetricSpace X] {f : X → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ p q : X, dist (f p) (f q) ≤ C * (dist p q) ^ (1 / 2 : ℝ)) :
    HolderWith ⟨C, hC⟩ halfNN f := by
  intro p q
  rw [edist_dist, edist_dist]
  have h1 := ENNReal.ofReal_le_ofReal (hf p q)
  let c : ℝ≥0 := ⟨C, hC⟩
  have hC_eq : ENNReal.ofReal C = (c : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC
  rw [ENNReal.ofReal_mul hC, hC_eq,
    ← ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := p) (y := q)) (by norm_num)] at h1
  simpa [c, coe_halfNN] using h1

private theorem clampedHolder_exists {T a' b' t₁' M L : ℝ} (ha'b' : a' ≤ b') (ht₁'T : t₁' ≤ T)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (F : ℝ → ℝ → ℝ)
    (hbdd : ∀ x ∈ Icc a' b', ∀ t ∈ Icc t₁' T, |F x t| ≤ M)
    (hlip : ∀ x₁ ∈ Icc a' b', ∀ t₁ ∈ Icc t₁' T, ∀ x₂ ∈ Icc a' b', ∀ t₂ ∈ Icc t₁' T,
      |F x₁ t₁ - F x₂ t₂| ≤ L * (|x₁ - x₂| + |t₁ - t₂|)) :
    ∃ g : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ,
      (∀ p, g p = F (clampIcc a' b' (p.1.space 0)) (clampIcc t₁' T p.1.time)) ∧
      ‖g‖ ≤ 3 * M + 2 * L := by
  let raw : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T → ℝ := fun p ↦
    F (clampIcc a' b' (p.1.space 0)) (clampIcc t₁' T p.1.time)
  have hraw_bdd : ∀ p, ‖raw p‖ ≤ M := fun p ↦ by
    rw [Real.norm_eq_abs]
    exact hbdd _ (clampIcc_mem_Icc ha'b' _) _ (clampIcc_mem_Icc ht₁'T _)
  have hraw_hw : HolderWith ⟨2 * L + 2 * M, by positivity⟩ halfNN raw := by
    refine holderWith_halfNN_of_dist_le' (by positivity) fun p q ↦ ?_
    have hcxp := clampIcc_mem_Icc ha'b' (p.1.space 0)
    have hcxq := clampIcc_mem_Icc ha'b' (q.1.space 0)
    have hctp := clampIcc_mem_Icc ht₁'T p.1.time
    have hctq := clampIcc_mem_Icc ht₁'T q.1.time
    have hd_eq : dist p q = |p.1.space 0 - q.1.space 0| + √|p.1.time - q.1.time| := by
      rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_e1]
    rw [Real.dist_eq]
    rcases le_total (dist p q) 1 with hd | hd
    · have hsp : |clampIcc a' b' (p.1.space 0) - clampIcc a' b' (q.1.space 0)| ≤ dist p q :=
        (abs_clampIcc_sub_le _ _ _ _).trans (by rw [hd_eq]; linarith [Real.sqrt_nonneg |p.1.time -
          q.1.time|])
      have htm : |clampIcc t₁' T p.1.time - clampIcc t₁' T q.1.time| ≤ dist p q :=
        (abs_clampIcc_sub_le _ _ _ _).trans
          (by simpa [Subtype.dist_eq] using
            ParabolicSpaceTime.abs_time_sub_le_dist_of_dist_le_one p.1 q.1 hd)
      have hdpow := dist_le_rpow_half_of_le_one hd
      calc |raw p - raw q|
          ≤ L * (|clampIcc a' b' (p.1.space 0) - clampIcc a' b' (q.1.space 0)| +
              |clampIcc t₁' T p.1.time - clampIcc t₁' T q.1.time|) :=
            hlip _ hcxp _ hctp _ hcxq _ hctq
        _ ≤ 2 * L * dist p q := by nlinarith
        _ ≤ 2 * L * (dist p q) ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ (2 * L + 2 * M) * (dist p q) ^ (1 / 2 : ℝ) := by
            nlinarith [rpow_nonneg (dist_nonneg (x := p) (y := q)) (1 / 2 : ℝ)]
    · have h1le : (1 : ℝ) ≤ (dist p q) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd (by norm_num)
      have htri : |raw p - raw q| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hbdd _ hcxp _ hctp, hbdd _ hcxq _ hctq])
      nlinarith [rpow_nonneg (dist_nonneg (x := p) (y := q)) (1 / 2 : ℝ)]
  let bcf : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨raw, hraw_hw.continuous halfNN_pos⟩ (2 * M) fun p q ↦ by
      rw [dist_eq_norm]
      have hp := hraw_bdd p; have hq := hraw_bdd q
      rw [Real.norm_eq_abs] at hp hq
      exact (norm_sub_le _ _).trans (by dsimp; linarith)
  let g := HolderSpace.ofBoundedContinuousFunction bcf ⟨_, hraw_hw⟩
  have hg_apply : ∀ p, g p = raw p := fun p ↦ HolderSpace.ofBoundedContinuousFunction_apply bcf _ p
  have hg_fun : (g : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T → ℝ) = raw := funext hg_apply
  have hnorm := HolderSpace.norm_le_of_norm_le_of_holderWith (f := g) hM
    (fun p ↦ by rw [hg_apply]; exact hraw_bdd p) (by rw [hg_fun]; exact hraw_hw)
  change ‖g‖ ≤ M + (2 * L + 2 * M) at hnorm
  exact ⟨g, hg_apply, by linarith⟩

private theorem uniform_bounded_lipschitz_of_contDiffOn {a' b' t₁' T : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U)
    (hK : (Icc a' b' ×ˢ Icc t₁' T) ×ˢ Icc (0 : ℝ) 1 ⊆ U)
    (hF : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ F z.2 z.1.1 z.1.2) U) :
    ∃ M ≥ 0, ∃ L ≥ 0, ∀ ε ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc a' b', ∀ t ∈ Icc t₁' T, |F ε x t| ≤ M) ∧
      (∀ x₁ ∈ Icc a' b', ∀ t₁ ∈ Icc t₁' T, ∀ x₂ ∈ Icc a' b', ∀ t₂ ∈ Icc t₁' T,
        |F ε x₁ t₁ - F ε x₂ t₂| ≤ L * (|x₁ - x₂| + |t₁ - t₂|)) := by
  set K : Set ((ℝ × ℝ) × ℝ) := (Icc a' b' ×ˢ Icc t₁' T) ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hK_conv : Convex ℝ K := ((convex_Icc a' b').prod (convex_Icc t₁' T)).prod (convex_Icc 0 1)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hF.continuousOn.mono hK)
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hK)
  refine ⟨max M₀ 0, le_max_right _ _, max L₀ 0, le_max_right _ _, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · exact fun x hx t ht ↦ (hM₀ ((x, t), ε) ⟨⟨hx, ht⟩, hε⟩).trans (le_max_left _ _)
  · intro x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂
    have hmvt := hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (f := fun w : (ℝ × ℝ) × ℝ ↦ F w.2 w.1.1 w.1.2)
      (fun z hz ↦
        (hF.differentiableOn one_ne_zero z (hK hz)).differentiableAt (hU.mem_nhds (hK hz)))
      (fun z hz ↦ (hL₀ z hz).trans (le_max_left L₀ 0))
      (show ((x₂, t₂), ε) ∈ K from ⟨⟨hx₂, ht₂⟩, hε⟩)
      (show ((x₁, t₁), ε) ∈ K from ⟨⟨hx₁, ht₁⟩, hε⟩)
    have hnorm : ‖(((x₁, t₁), ε) : (ℝ × ℝ) × ℝ) - ((x₂, t₂), ε)‖ ≤ |x₁ - x₂| + |t₁ - t₂| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, Prod.norm_def]
      exact max_le (max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))) (by positivity)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hnorm (le_max_right _ _))

private def gaugeOpenDom (k : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | 0 < z.1.1 ∧ 0 < 1 + k * z.1.2}

private theorem isOpen_gaugeOpenDom (k : ℝ) : IsOpen (gaugeOpenDom k) :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_fst))))

private theorem contDiffOn_box_l {L₀ k γ : ℝ} :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ movingBoundary L₀ k γ z.1.2) (gaugeOpenDom k) :=
  contDiffOn_const.mul
    ((contDiffOn_const.add (contDiffOn_const.mul
      (contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _)))).rpow_const_of_ne
      fun _ hz ↦ ne_of_gt hz.2)

private theorem contDiffOn_box_p {α L₀ k γ : ℝ} (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ movingBoundary L₀ k γ z.1.2 ^ (α - 2))
      (gaugeOpenDom k) :=
  contDiffOn_box_l.rpow_const_of_ne fun _ hz ↦ (mul_pos hL₀ (rpow_pos_of_pos hz.2 γ)).ne'

private theorem contDiffOn_box_q {k γ : ℝ} :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ k * γ / (1 + k * z.1.2)) (gaugeOpenDom k) :=
  contDiffOn_const.div
    (contDiffOn_const.add (contDiffOn_const.mul
      (contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _))))
    fun _ hz ↦ ne_of_gt hz.2

private theorem contDiffOn_box_r {L₀ k γ : ℝ} (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ z.2 / movingBoundary L₀ k γ z.1.2) (gaugeOpenDom k) :=
  contDiffOn_snd.div contDiffOn_box_l fun _ hz ↦ (mul_pos hL₀ (rpow_pos_of_pos hz.2 γ)).ne'

private theorem contDiffOn_box_S {L₀ k γ : ℝ} (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1
      (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 ^ 2 + (z.2 / movingBoundary L₀ k γ z.1.2) ^ 2)
      (gaugeOpenDom k) :=
  ((contDiffOn_fst.comp contDiffOn_fst (mapsTo_univ _ _)).pow 2).add ((contDiffOn_box_r hL₀).pow 2)

private theorem box_S_ne_zero {L₀ k γ : ℝ} {z : (ℝ × ℝ) × ℝ} (hz : z ∈ gaugeOpenDom k) :
    z.1.1 ^ 2 + (z.2 / movingBoundary L₀ k γ z.1.2) ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_pos hz.1) (sq_nonneg _)).ne'

private theorem uniform_bound_lip_gaugeA {α L₀ k γ a' b' t₁' T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ht₁' : 0 < t₁') :
    ∃ M ≥ 0, ∃ L ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∀ x ∈ Icc a' b', ∀ t ∈ Icc t₁' T, |gaugeA α L₀ k γ ε x t| ≤ M) ∧
      (∀ x₁ ∈ Icc a' b', ∀ t₁ ∈ Icc t₁' T, ∀ x₂ ∈ Icc a' b', ∀ t₂ ∈ Icc t₁' T,
        |gaugeA α L₀ k γ ε x₁ t₁ - gaugeA α L₀ k γ ε x₂ t₂| ≤
          L * (|x₁ - x₂| + |t₁ - t₂|)) := by
  have hcd : ContDiffOn ℝ 1
      (fun z : (ℝ × ℝ) × ℝ ↦ gaugeA α L₀ k γ z.2 z.1.1 z.1.2) (gaugeOpenDom k) := by
    have hfun : (fun z : (ℝ × ℝ) × ℝ ↦ gaugeA α L₀ k γ z.2 z.1.1 z.1.2) =
        fun z ↦ movingBoundary L₀ k γ z.1.2 ^ (α - 2) *
          (z.1.1 ^ 2 + (z.2 / movingBoundary L₀ k γ z.1.2) ^ 2) ^ (α / 2) :=
      funext fun z ↦ by rw [gaugeA_apply, cylRegDiff_apply]
    rw [hfun]
    exact (contDiffOn_box_p (α := α) (γ := γ) hL₀).mul
      ((contDiffOn_box_S (γ := γ) hL₀).rpow_const_of_ne (p := α / 2) fun _ hz ↦ box_S_ne_zero hz)
  have hsub : (Icc a' b' ×ˢ Icc t₁' T) ×ˢ Icc (0 : ℝ) 1 ⊆ gaugeOpenDom k :=
    fun _ hz ↦ ⟨lt_of_lt_of_le ha' hz.1.1.1, by nlinarith [hz.1.2.1]⟩
  obtain ⟨M, hM, L, hL, hall⟩ :=
    uniform_bounded_lipschitz_of_contDiffOn (isOpen_gaugeOpenDom k) hsub hcd
  exact ⟨M, hM, L, hL, fun ε hε ↦ hall ε ⟨hε.1.le, hε.2⟩⟩

private noncomputable def gaugeCMain (α L₀ k γ ε x t : ℝ) : ℝ :=
  let l := movingBoundary L₀ k γ t
  let p := l ^ (α - 2)
  let q := k * γ / (1 + k * t)
  let r := ε / l
  let S := x ^ 2 + r ^ 2
  let ψ := q / (2 * (2 - α) * p)
  let ψ' := ((2 - α) * q - k / (1 + k * t)) * ψ
  let ΦtMain := (α / 2) * q * r ^ 2 / S - ψ' * S ^ (1 - α / 2) +
    (q ^ 2 / (2 * p)) * (r ^ 2 * S ^ (-α / 2))
  let t1 := -(p * α / 2) * S ^ (α / 2 - 2) * (r ^ 2 + (α - 1) * x ^ 2) - q / 2
  let t2 := (p * α ^ 2 / 4) * x ^ 2 * S ^ (α / 2 - 2) - (q ^ 2 / (4 * p)) * x ^ 2 * S ^ (-α / 2)
  t1 + t2 - ΦtMain

private noncomputable def gaugeCRem (α L₀ k γ t : ℝ) : ℝ :=
  let l := movingBoundary L₀ k γ t
  let p := l ^ (α - 2)
  let q := k * γ / (1 + k * t)
  let ψ := q / (2 * (2 - α) * p)
  let ψ' := ((2 - α) * q - k / (1 + k * t)) * ψ
  (q ^ 2 / (2 * p) - ψ') * p

private theorem gaugeC_eq_main_add_rem {α L₀ k γ ε x t : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    gaugeC α L₀ k γ ε x t =
      gaugeCMain α L₀ k γ ε x t + ε ^ (2 - α) * gaugeCRem α L₀ k γ t := by
  have hl : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  have hrpow : (ε / movingBoundary L₀ k γ t) ^ (2 - α) =
      ε ^ (2 - α) * movingBoundary L₀ k γ t ^ (α - 2) := by
    rw [div_rpow hε hl.le, div_eq_mul_inv, ← rpow_neg hl.le]
    congr 2; ring
  have hC : gaugeC α L₀ k γ ε x t = _ := congrFun (congrFun (gaugeC_def α L₀ k γ ε) x) t
  rw [hC, gaugeCMain, gaugeCRem]
  dsimp only
  rw [hrpow]
  ring

private theorem contDiffOn_gaugeCMain {α L₀ k γ : ℝ} (hα1 : α < 1) (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ gaugeCMain α L₀ k γ z.2 z.1.1 z.1.2)
      (gaugeOpenDom k) := by
  have h2α : 2 - α ≠ 0 := by linarith
  have hp_ne : ∀ z ∈ gaugeOpenDom k, movingBoundary L₀ k γ z.1.2 ^ (α - 2) ≠ 0 :=
    fun _ hz ↦ (rpow_pos_of_pos (mul_pos hL₀ (rpow_pos_of_pos hz.2 γ)) _).ne'
  have hx : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ z.1.1) (gaugeOpenDom k) :=
    contDiffOn_fst.comp contDiffOn_fst (mapsTo_univ _ _)
  have ht : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2) (gaugeOpenDom k) :=
    contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _)
  have hp := contDiffOn_box_p (α := α) (k := k) (γ := γ) hL₀
  have hq := contDiffOn_box_q (k := k) (γ := γ)
  have hr := contDiffOn_box_r (k := k) (γ := γ) hL₀
  have hS := contDiffOn_box_S (k := k) (γ := γ) hL₀
  have hS_ne : ∀ z ∈ gaugeOpenDom k,
      z.1.1 ^ 2 + (z.2 / movingBoundary L₀ k γ z.1.2) ^ 2 ≠ 0 := fun _ hz ↦ box_S_ne_zero hz
  have hkdiv : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ k / (1 + k * z.1.2)) (gaugeOpenDom k) :=
    (contDiffOn_const (c := k)).div
      ((contDiffOn_const (c := (1 : ℝ))).add ((contDiffOn_const (c := k)).mul ht))
      fun _ hz ↦ ne_of_gt hz.2
  have hψ := hq.div ((contDiffOn_const (c := 2 * (2 - α))).mul hp)
    fun z hz ↦ mul_ne_zero (mul_ne_zero two_ne_zero h2α) (hp_ne z hz)
  have hψ' := (((contDiffOn_const (c := 2 - α)).mul hq).sub hkdiv).mul hψ
  have hS1 := hS.rpow_const_of_ne (p := α / 2 - 2) hS_ne
  have hS2 := hS.rpow_const_of_ne (p := -α / 2) hS_ne
  have hS3 := hS.rpow_const_of_ne (p := 1 - α / 2) hS_ne
  have ht1 := (((((hp.mul (contDiffOn_const (c := α))).div_const 2).neg).mul hS1).mul
    ((hr.pow 2).add ((contDiffOn_const (c := α - 1)).mul (hx.pow 2)))).sub (hq.div_const 2)
  have ht2 := ((((hp.mul (contDiffOn_const (c := α ^ 2))).div_const 4).mul (hx.pow 2)).mul hS1).sub
    ((((hq.pow 2).div ((contDiffOn_const (c := (4 : ℝ))).mul hp)
      fun z hz ↦ mul_ne_zero four_ne_zero (hp_ne z hz)).mul (hx.pow 2)).mul hS2)
  have hΦ := (((((contDiffOn_const (c := α / 2)).mul hq).mul (hr.pow 2)).div hS hS_ne).sub
    (hψ'.mul hS3)).add
    (((hq.pow 2).div ((contDiffOn_const (c := (2 : ℝ))).mul hp)
      fun z hz ↦ mul_ne_zero two_ne_zero (hp_ne z hz)).mul ((hr.pow 2).mul hS2))
  exact (ht1.add ht2).sub hΦ

private theorem contDiffOn_gaugeCRem {α L₀ k γ : ℝ} (hα1 : α < 1) (hL₀ : 0 < L₀) :
    ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ gaugeCRem α L₀ k γ z.1.2) (gaugeOpenDom k) := by
  have h2α : 2 - α ≠ 0 := by linarith
  have hp_ne : ∀ z ∈ gaugeOpenDom k, movingBoundary L₀ k γ z.1.2 ^ (α - 2) ≠ 0 :=
    fun _ hz ↦ (rpow_pos_of_pos (mul_pos hL₀ (rpow_pos_of_pos hz.2 γ)) _).ne'
  have ht : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ z.1.2) (gaugeOpenDom k) :=
    contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _)
  have hp := contDiffOn_box_p (α := α) (k := k) (γ := γ) hL₀
  have hq := contDiffOn_box_q (k := k) (γ := γ)
  have hkdiv : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × ℝ ↦ k / (1 + k * z.1.2)) (gaugeOpenDom k) :=
    (contDiffOn_const (c := k)).div
      ((contDiffOn_const (c := (1 : ℝ))).add ((contDiffOn_const (c := k)).mul ht))
      fun _ hz ↦ ne_of_gt hz.2
  have hψ := hq.div ((contDiffOn_const (c := 2 * (2 - α))).mul hp)
    fun z hz ↦ mul_ne_zero (mul_ne_zero two_ne_zero h2α) (hp_ne z hz)
  have hψ' := (((contDiffOn_const (c := 2 - α)).mul hq).sub hkdiv).mul hψ
  exact (((hq.pow 2).div ((contDiffOn_const (c := (2 : ℝ))).mul hp)
    fun z hz ↦ mul_ne_zero two_ne_zero (hp_ne z hz)).sub hψ').mul hp

private theorem uniform_bound_lip_gaugeC {α L₀ k γ a' b' t₁' T : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ht₁' : 0 < t₁') :
    ∃ M ≥ 0, ∃ L ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∀ x ∈ Icc a' b', ∀ t ∈ Icc t₁' T, |gaugeC α L₀ k γ ε x t| ≤ M) ∧
      (∀ x₁ ∈ Icc a' b', ∀ t₁ ∈ Icc t₁' T, ∀ x₂ ∈ Icc a' b', ∀ t₂ ∈ Icc t₁' T,
        |gaugeC α L₀ k γ ε x₁ t₁ - gaugeC α L₀ k γ ε x₂ t₂| ≤
          L * (|x₁ - x₂| + |t₁ - t₂|)) := by
  have hsub : (Icc a' b' ×ˢ Icc t₁' T) ×ˢ Icc (0 : ℝ) 1 ⊆ gaugeOpenDom k :=
    fun _ hz ↦ ⟨lt_of_lt_of_le ha' hz.1.1.1, by nlinarith [hz.1.2.1]⟩
  obtain ⟨M₁, hM₁, L₁, hL₁, hall₁⟩ :=
    uniform_bounded_lipschitz_of_contDiffOn (isOpen_gaugeOpenDom k) hsub
      (contDiffOn_gaugeCMain (α := α) (L₀ := L₀) (k := k) (γ := γ) hα1 hL₀)
  obtain ⟨M₂, hM₂, L₂, hL₂, hall₂⟩ :=
    uniform_bounded_lipschitz_of_contDiffOn (F := fun _ _ t ↦ gaugeCRem α L₀ k γ t)
      (isOpen_gaugeOpenDom k) hsub
      (contDiffOn_gaugeCRem (α := α) (L₀ := L₀) (k := k) (γ := γ) hα1 hL₀)
  refine ⟨M₁ + M₂, by linarith, L₁ + L₂, by linarith, fun ε hε ↦ ?_⟩
  have hεpow_nn : 0 ≤ ε ^ (2 - α) := rpow_nonneg hε.1.le _
  have hεpow_le : ε ^ (2 - α) ≤ 1 := rpow_le_one hε.1.le hε.2 (by linarith)
  obtain ⟨hb₁, hl₁⟩ := hall₁ ε ⟨hε.1.le, hε.2⟩
  obtain ⟨hb₂, hl₂⟩ := hall₂ ε ⟨hε.1.le, hε.2⟩
  refine ⟨fun x hx t ht ↦ ?_, fun x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ ↦ ?_⟩
  · rw [gaugeC_eq_main_add_rem hL₀ hk hε.1.le (le_trans ht₁'.le ht.1)]
    have h2 : |ε ^ (2 - α) * gaugeCRem α L₀ k γ t| ≤ M₂ := by
      rw [abs_mul, abs_of_nonneg hεpow_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hεpow_le).trans (hb₂ x hx t ht)
    exact (abs_add_le _ _).trans (by linarith [hb₁ x hx t ht])
  · rw [gaugeC_eq_main_add_rem hL₀ hk hε.1.le (le_trans ht₁'.le ht₁.1),
      gaugeC_eq_main_add_rem hL₀ hk hε.1.le (le_trans ht₁'.le ht₂.1)]
    have hEq :
        gaugeCMain α L₀ k γ ε x₁ t₁ + ε ^ (2 - α) * gaugeCRem α L₀ k γ t₁ -
          (gaugeCMain α L₀ k γ ε x₂ t₂ + ε ^ (2 - α) * gaugeCRem α L₀ k γ t₂) =
        (gaugeCMain α L₀ k γ ε x₁ t₁ - gaugeCMain α L₀ k γ ε x₂ t₂) +
          ε ^ (2 - α) * (gaugeCRem α L₀ k γ t₁ - gaugeCRem α L₀ k γ t₂) := by ring
    rw [hEq]
    have h2 : |ε ^ (2 - α) * (gaugeCRem α L₀ k γ t₁ - gaugeCRem α L₀ k γ t₂)| ≤
        L₂ * (|x₁ - x₂| + |t₁ - t₂|) := by
      rw [abs_mul, abs_of_nonneg hεpow_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hεpow_le).trans
        (hl₂ x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂)
    exact (abs_add_le _ _).trans (by linarith [hl₁ x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂])

private theorem clampedGaugeA_exists {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ g : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ,
      ∀ p, g p = gaugeA α L₀ k γ ε (clampIcc a' b' (p.1.space 0)) (clampIcc t₁' T p.1.time) := by
  obtain ⟨M, hM, L, hL, hall⟩ :=
    uniform_bound_lip_gaugeA (α := α) (γ := γ) (b' := b') (T := T) hL₀ hk ha' ht₁'
  obtain ⟨hb, hl⟩ := hall ε hε
  obtain ⟨g, hg, _⟩ := clampedHolder_exists ha'b'.le ht₁'T.le hM hL (gaugeA α L₀ k γ ε) hb hl
  exact ⟨g, hg⟩

private theorem clampedGaugeC_exists {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ g : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ,
      ∀ p, g p = gaugeC α L₀ k γ ε (clampIcc a' b' (p.1.space 0)) (clampIcc t₁' T p.1.time) := by
  obtain ⟨M, hM, L, hL, hall⟩ :=
    uniform_bound_lip_gaugeC (α := α) (γ := γ) (b' := b') (T := T) hα1 hL₀ hk ha' ht₁'
  obtain ⟨hb, hl⟩ := hall ε hε
  obtain ⟨g, hg, _⟩ := clampedHolder_exists ha'b'.le ht₁'T.le hM hL (gaugeC α L₀ k γ ε) hb hl
  exact ⟨g, hg⟩

/-- The clamped `1/2`-Hölder extension of `gaugeA α L₀ k γ ε` from `[a', b'] × [t₁', T]` to
`slab 0 T`. -/
noncomputable def clampedGaugeA {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
  (clampedGaugeA_exists (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε).choose

/-- The clamped `1/2`-Hölder extension of `gaugeC α L₀ k γ ε` from `[a', b'] × [t₁', T]` to
`slab 0 T`. -/
noncomputable def clampedGaugeC {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
  (clampedGaugeC_exists (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε).choose

@[simp]
theorem clampedGaugeA_apply {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :
    clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε p =
      gaugeA α L₀ k γ ε (clampIcc a' b' (p.1.space 0)) (clampIcc t₁' T p.1.time) :=
  (clampedGaugeA_exists (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε).choose_spec p

@[simp]
theorem clampedGaugeC_apply {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :
    clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε p =
      gaugeC α L₀ k γ ε (clampIcc a' b' (p.1.space 0)) (clampIcc t₁' T p.1.time) :=
  (clampedGaugeC_exists (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε).choose_spec p

theorem clampedGaugeA_eq_on_box {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T}
    (hx : p.1.space 0 ∈ Icc a' b') (ht : p.1.time ∈ Icc t₁' T) :
    clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε p =
      gaugeA α L₀ k γ ε (p.1.space 0) p.1.time := by
  rw [clampedGaugeA_apply, clampIcc_eq_self hx, clampIcc_eq_self ht]

theorem clampedGaugeC_eq_on_box {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T}
    (hx : p.1.space 0 ∈ Icc a' b') (ht : p.1.time ∈ Icc t₁' T) :
    clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε p =
      gaugeC α L₀ k γ ε (p.1.space 0) p.1.time := by
  rw [clampedGaugeC_apply, clampIcc_eq_self hx, clampIcc_eq_self ht]

/-- Uniform-in-`ε` ellipticity lower bound for `clampedGaugeA` on `slab 0 T`. -/
theorem exists_uniform_clampedGaugeA_lower {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    (ha' : 0 < a') (ha'b' : a' < b') (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) :
    ∃ lam₀ > 0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
        lam₀ ≤ clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε p := by
  have hlT : 0 < movingBoundary L₀ k γ T := movingBoundary_pos hL₀ hk T.coe_nonneg
  refine ⟨movingBoundary L₀ k γ T ^ (α - 2) * a' ^ α,
    mul_pos (rpow_pos_of_pos hlT _) (rpow_pos_of_pos ha' _), fun ε hε p ↦ ?_⟩
  rw [clampedGaugeA_apply, gaugeA_apply, cylRegDiff_apply]
  set x := clampIcc a' b' (p.1.space 0)
  set t := clampIcc t₁' T p.1.time
  have hx := clampIcc_mem_Icc ha'b'.le (p.1.space 0)
  have ht := clampIcc_mem_Icc ht₁'T.le p.1.time
  have hlt : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk (le_trans ht₁'.le ht.1)
  have hle : movingBoundary L₀ k γ t ≤ movingBoundary L₀ k γ T := by
    rw [movingBoundary_def, movingBoundary_def]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by nlinarith [ht.1]) (by nlinarith [ht.2]) hγ.le) hL₀.le
  have hp := rpow_le_rpow_of_nonpos hlt hle (by linarith : α - 2 ≤ 0)
  have hS : a' ^ α ≤ (x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2) ^ (α / 2) := by
    have hsq : a' ^ 2 ≤ x ^ 2 + (ε / movingBoundary L₀ k γ t) ^ 2 := by
      nlinarith [hx.1, sq_nonneg (ε / movingBoundary L₀ k γ t)]
    have hpow := rpow_le_rpow (sq_nonneg a') hsq (by linarith : 0 ≤ α / 2)
    have ha_eq : (a' ^ 2) ^ (α / 2) = a' ^ α := by
      rw [show a' ^ (2 : ℕ) = a' ^ (2 : ℝ) by norm_cast, ← rpow_mul ha'.le]; ring_nf
    linarith
  exact mul_le_mul hp hS (rpow_nonneg ha'.le _) (rpow_nonneg hlt.le _)

/-- Uniform-in-`ε` `HolderSpace` norm bound for both `clampedGaugeA` and `clampedGaugeC`. -/
theorem exists_uniform_clampedGauge_norm_bound {α L₀ k γ a' b' t₁' : ℝ} {T : ℝ≥0}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) :
    ∃ K_coeff : ℝ≥0, ∀ ε (hε : ε ∈ Ioc (0 : ℝ) 1),
      ‖clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε‖ ≤ K_coeff ∧
      ‖clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε‖ ≤ K_coeff := by
  obtain ⟨MA, hMA, LA, hLA, hallA⟩ :=
    uniform_bound_lip_gaugeA (α := α) (γ := γ) (b' := b') (T := T) hL₀ hk ha' ht₁'
  obtain ⟨MC, hMC, LC, hLC, hallC⟩ :=
    uniform_bound_lip_gaugeC (α := α) (γ := γ) (b' := b') (T := T) hα1 hL₀ hk ha' ht₁'
  let K : ℝ≥0 := ⟨max (3 * MA + 2 * LA) (3 * MC + 2 * LC),
    le_trans (by linarith) (le_max_left _ _)⟩
  refine ⟨K, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hbA, hlA⟩ := hallA ε hε
    obtain ⟨g, hg, hgnorm⟩ :=
      clampedHolder_exists ha'b'.le ht₁'T.le hMA hLA (gaugeA α L₀ k γ ε) hbA hlA
    have heq : clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε = g :=
      HolderSpace.ext fun p ↦ by rw [clampedGaugeA_apply, hg]
    exact heq ▸ hgnorm.trans (le_max_left _ _)
  · obtain ⟨hbC, hlC⟩ := hallC ε hε
    obtain ⟨g, hg, hgnorm⟩ :=
      clampedHolder_exists ha'b'.le ht₁'T.le hMC hLC (gaugeC α L₀ k γ ε) hbC hlC
    have heq : clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε = g :=
      HolderSpace.ext fun p ↦ by rw [clampedGaugeC_apply, hg]
    exact heq ▸ hgnorm.trans (le_max_right _ _)

/-! ### Step 3: Elementary 1D Space-Time Interpolation on a Box -/

private theorem abs_sub_le_norm_mul_rpow_half {X : Type*} [MetricSpace X]
    (f : HolderSpace halfNN X ℝ) (p q : X) :
    |f p - f q| ≤ ‖f‖ * (dist p q) ^ (1 / 2 : ℝ) := by
  have hhw := f.holderWith p q
  rw [edist_dist, edist_dist, Real.dist_eq] at hhw
  have hnn : (nnHolderNorm halfNN (f : X → ℝ) : ℝ) ≤ ‖f‖ := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
    linarith [norm_nonneg f.toBoundedContinuousFunction]
  have hd_nn : 0 ≤ dist p q := dist_nonneg
  have h1 : ENNReal.ofReal |f p - f q| ≤
      ENNReal.ofReal ((nnHolderNorm halfNN (f : X → ℝ) : ℝ) * (dist p q) ^ (1 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg hd_nn (by norm_num)]
    simpa [coe_halfNN] using hhw
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1).trans
    (mul_le_mul_of_nonneg_right hnn (rpow_nonneg hd_nn _))

/-- If `η : HolderSpace halfNN (slab 0 T) ℝ` vanishes outside `(a', b') × (t₁', T]`, and `g`
satisfies pointwise and `1/2`-Hölder bounds on `[a', b'] × [t₁', T]`, then the product `η * g`
has `HolderSpace` norm bounded by `‖η‖ * (2 * M_g + H_g)`. -/
theorem norm_mulHolder_le_of_box_bounds {T : ℝ≥0} {a' b' t₁' M_g H_g : ℝ}
    (hMg : 0 ≤ M_g) (hHg : 0 ≤ H_g)
    (η g : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ)
    (hη : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      ¬(p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time) → η p = 0)
    (hg_bdd : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T → |g p| ≤ M_g)
    (hg_hol : ∀ p q : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      q.1.space 0 ∈ Icc a' b' → q.1.time ∈ Icc t₁' T →
      |g p - g q| ≤ H_g * (dist p q) ^ (1 / 2 : ℝ)) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ η g‖ ≤ ‖η‖ * (2 * M_g + H_g) := by
  set prod := (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ η g
  have hprod_apply : ∀ p, prod p = η p * g p := fun p ↦ by
    simp [prod, ContinuousLinearMap.compHolder₂_apply]
  have hη_nn : 0 ≤ ‖η‖ := norm_nonneg η
  have hbdd : ∀ p, ‖prod p‖ ≤ ‖η‖ * M_g := fun p ↦ by
    rw [Real.norm_eq_abs, hprod_apply]
    by_cases hp : p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time
    · rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using η.norm_apply_le p)
        (hg_bdd p (Ioo_subset_Icc_self hp.1) ⟨hp.2.le, (mem_slab.mp p.2).2⟩) (abs_nonneg _) hη_nn
    · rw [hη p hp, zero_mul, abs_zero]; exact mul_nonneg hη_nn hMg
  have hhw : HolderWith ⟨‖η‖ * (M_g + H_g), by positivity⟩ halfNN prod := by
    refine holderWith_halfNN_of_dist_le' (by positivity) fun p q ↦ ?_
    rw [Real.dist_eq, hprod_apply, hprod_apply]
    have hd_nn : 0 ≤ (dist p q) ^ (1 / 2 : ℝ) := rpow_nonneg dist_nonneg _
    by_cases hp : p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time
    · have hpx := Ioo_subset_Icc_self hp.1
      have hpt : p.1.time ∈ Icc t₁' T := ⟨hp.2.le, (mem_slab.mp p.2).2⟩
      by_cases hq : q.1.space 0 ∈ Ioo a' b' ∧ t₁' < q.1.time
      · have hEq : η p * g p - η q * g q = (η p - η q) * g p + η q * (g p - g q) := by ring
        rw [hEq]
        have h1 : |(η p - η q) * g p| ≤ ‖η‖ * (dist p q) ^ (1 / 2 : ℝ) * M_g := by
          rw [abs_mul]
          exact mul_le_mul (abs_sub_le_norm_mul_rpow_half η p q) (hg_bdd p hpx hpt)
            (abs_nonneg _) (mul_nonneg hη_nn hd_nn)
        have h2 : |η q * (g p - g q)| ≤ ‖η‖ * (H_g * (dist p q) ^ (1 / 2 : ℝ)) := by
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using η.norm_apply_le q)
            (hg_hol p q hpx hpt (Ioo_subset_Icc_self hq.1) ⟨hq.2.le, (mem_slab.mp q.2).2⟩)
            (abs_nonneg _) hη_nn
        exact (abs_add_le _ _).trans (by linarith)
      · rw [hη q hq, zero_mul, sub_zero,
          show η p * g p = (η p - η q) * g p by rw [hη q hq, sub_zero], abs_mul]
        have h1 := mul_le_mul (abs_sub_le_norm_mul_rpow_half η p q) (hg_bdd p hpx hpt)
          (abs_nonneg _) (mul_nonneg hη_nn hd_nn)
        nlinarith [mul_nonneg hη_nn hd_nn]
    · by_cases hq : q.1.space 0 ∈ Ioo a' b' ∧ t₁' < q.1.time
      · rw [show η p * g p - η q * g q = (η p - η q) * g q by rw [hη p hp]; ring, abs_mul]
        have h1 := mul_le_mul (abs_sub_le_norm_mul_rpow_half η p q)
          (hg_bdd q (Ioo_subset_Icc_self hq.1) ⟨hq.2.le, (mem_slab.mp q.2).2⟩)
          (abs_nonneg _) (mul_nonneg hη_nn hd_nn)
        nlinarith [mul_nonneg hη_nn hd_nn]
      · simp only [hη p hp, hη q hq, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hη_nn (by linarith)) hd_nn
  have hnorm := HolderSpace.norm_le_of_norm_le_of_holderWith (f := prod)
    (mul_nonneg hη_nn hMg) hbdd hhw
  change ‖prod‖ ≤ ‖η‖ * M_g + ‖η‖ * (M_g + H_g) at hnorm
  linarith

private theorem hasDerivAt_v_space {T : ℝ≥0} {hT : (0 : ℝ) < T}
    (v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ v (slabMk (e1OfReal ξ) t))
      (ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal x) t) (e1OfReal 1)) x := by
  rw [e1OfReal_one_eq_single]
  exact hasDerivAt_comp_e1OfReal (v.hasSpatialFDerivAt t (e1OfReal x))

private theorem hasDerivAt_vx_space {T : ℝ≥0} {hT : (0 : ℝ) < T}
    (v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal ξ) t)
        (e1OfReal 1))
      (ParabolicC2HolderSpace.spatialSecondFDerivL v (slabMk (e1OfReal x) t)
        (e1OfReal 1) (e1OfReal 1)) x := by
  rw [e1OfReal_one_eq_single]
  have h1 : HasDerivAt (fun ξ : ℝ ↦ ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal ξ) t))
      (ParabolicC2HolderSpace.spatialSecondFDerivL v (slabMk (e1OfReal x) t)
        (EuclideanSpace.single 0 1)) x :=
    hasDerivAt_comp_e1OfReal (v.hasSpatialSecondFDerivAt t (e1OfReal x))
  exact (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x h1

private theorem abs_sub_le_of_hasDerivWithinAt {f f' : ℝ → ℝ} {lo hi M : ℝ}
    (hf : ∀ x ∈ Icc lo hi, HasDerivWithinAt f (f' x) (Icc lo hi) x)
    (hbd : ∀ x ∈ Icc lo hi, |f' x| ≤ M) {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    |f x - f y| ≤ M * |x - y| := by
  simpa [Real.norm_eq_abs] using (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using hbd z hz) hy hx

private theorem abs_v_time_sub_le {T : ℝ≥0} {hT : (0 : ℝ) < T}
    (v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    {a' b' t₁' M : ℝ} (ht₁' : 0 ≤ t₁')
    (hvt : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.timeDerivL v p| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a' b') {s₁ s₂ : Icc (0 : ℝ) T}
    (hs₁ : (s₁ : ℝ) ∈ Icc t₁' T) (hs₂ : (s₂ : ℝ) ∈ Icc t₁' T) :
    |v (slabMk (e1OfReal x) s₁) - v (slabMk (e1OfReal x) s₂)| ≤ M * |(s₁ : ℝ) - s₂| := by
  have hsub : Icc t₁' (T : ℝ) ⊆ Icc (0 : ℝ) T := fun s hs ↦ ⟨le_trans ht₁' hs.1, hs.2⟩
  let f' : ℝ → ℝ := fun s ↦
    ParabolicC2HolderSpace.timeDerivL v
      (slabMk (e1OfReal x) ⟨clampIcc 0 T s, clampIcc_mem_Icc hT.le s⟩)
  have hfeq : ∀ s (hs : s ∈ Icc t₁' (T : ℝ)),
      (⟨clampIcc 0 T s, clampIcc_mem_Icc hT.le s⟩ : Icc (0 : ℝ) T) = ⟨s, hsub hs⟩ :=
    fun s hs ↦ Subtype.ext (clampIcc_eq_self (hsub hs))
  have h := abs_sub_le_of_hasDerivWithinAt
    (f := ParabolicC2HolderSpace.timeExtension hT.le v (e1OfReal x)) (f' := f')
    (fun s hs ↦ by
      dsimp only [f']
      rw [hfeq s hs]
      exact (v.hasTimeDerivWithinAt (e1OfReal x) ⟨s, hsub hs⟩).mono hsub)
    (fun s hs ↦ by
      dsimp only [f']
      rw [hfeq s hs]
      exact hvt (slabMk (e1OfReal x) ⟨s, hsub hs⟩) (by simpa using hx) (by simpa using hs))
    hs₁ hs₂
  simpa [ParabolicC2HolderSpace.timeExtension_of_mem hT.le v (e1OfReal x)] using h

/-- Uniform local `1/2`-Hölder bound for `v` on `[a', b'] × [t₁', T]`. -/
theorem box_holder_value {T : ℝ≥0} {hT : (0 : ℝ) < T}
    (v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    {a' b' t₁' M : ℝ} (hM : 0 ≤ M) (ht₁' : 0 ≤ t₁')
    (hv : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T → |v p| ≤ M)
    (hvx : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ M)
    (hvt : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.timeDerivL v p| ≤ M)
    (p q : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T)
    (hpx : p.1.space 0 ∈ Icc a' b') (hpt : p.1.time ∈ Icc t₁' T)
    (hqx : q.1.space 0 ∈ Icc a' b') (hqt : q.1.time ∈ Icc t₁' T) :
    |v p - v q| ≤ 2 * M * (dist p q) ^ (1 / 2 : ℝ) := by
  set xp := p.1.space 0; set xq := q.1.space 0; set tp := slabTime p; set tq := slabTime q
  have htp_mem : (tp : ℝ) ∈ Icc t₁' T := by simpa only [tp, coe_slabTime] using hpt
  have htq_mem : (tq : ℝ) ∈ Icc t₁' T := by simpa only [tq, coe_slabTime] using hqt
  rcases le_total (dist p q) 1 with hd | hd
  · have hd_eq : dist p q = |xp - xq| + √|(tp : ℝ) - tq| := by
      rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_e1, coe_slabTime, coe_slabTime]
    have hsp_le : |xp - xq| ≤ dist p q := by rw [hd_eq]; linarith [Real.sqrt_nonneg |(tp : ℝ) - tq|]
    have htm_le : |(tp : ℝ) - tq| ≤ dist p q := by
      simpa only [tp, tq, Subtype.dist_eq, coe_slabTime] using
        ParabolicSpaceTime.abs_time_sub_le_dist_of_dist_le_one p.1 q.1 hd
    have hdx : |v (slabMk (e1OfReal xp) tp) - v (slabMk (e1OfReal xq) tp)| ≤ M * |xp - xq| :=
      abs_sub_le_of_hasDerivWithinAt (fun ξ _ ↦ (hasDerivAt_v_space v tp ξ).hasDerivWithinAt)
        (fun ξ hξ ↦ hvx _ (by simpa using hξ) (by simpa using htp_mem)) hpx hqx
    have hdt : |v (slabMk (e1OfReal xq) tp) - v (slabMk (e1OfReal xq) tq)| ≤ M * |(tp : ℝ) - tq| :=
      abs_v_time_sub_le v ht₁' hvt hqx htp_mem htq_mem
    conv_lhs => rw [slab_eq_slabMk p, slab_eq_slabMk q]
    have htri : |v (slabMk (e1OfReal xp) tp) - v (slabMk (e1OfReal xq) tq)| ≤
        |v (slabMk (e1OfReal xp) tp) - v (slabMk (e1OfReal xq) tp)| +
          |v (slabMk (e1OfReal xq) tp) - v (slabMk (e1OfReal xq) tq)| :=
      (abs_sub_le _ (v (slabMk (e1OfReal xq) tp)) _)
    have hdpow := dist_le_rpow_half_of_le_one hd
    calc _ ≤ M * |xp - xq| + M * |(tp : ℝ) - tq| := by linarith
      _ ≤ 2 * M * dist p q := by nlinarith
      _ ≤ 2 * M * (dist p q) ^ (1 / 2 : ℝ) := by gcongr
  · have h1le : (1 : ℝ) ≤ (dist p q) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd (by norm_num)
    have htri : |v p - v q| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hv p hpx hpt, hv q hqx hqt])
    nlinarith

private theorem abs_vx_time_sub_le {T : ℝ≥0} {hT : (0 : ℝ) < T}
    (v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    {a' b' t₁' M : ℝ} (ha'b' : a' < b') (hM : 0 ≤ M) (ht₁' : 0 ≤ t₁')
    (hvx : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ M)
    (hvxx : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ M)
    (hvt : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.timeDerivL v p| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a' b') {s₁ s₂ : Icc (0 : ℝ) T}
    (hs₁ : (s₁ : ℝ) ∈ Icc t₁' T) (hs₂ : (s₂ : ℝ) ∈ Icc t₁' T) :
    |ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal x) s₁) (e1OfReal 1) -
      ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal x) s₂) (e1OfReal 1)| ≤
      max 4 (4 / (b' - a')) * M * √|(s₁ : ℝ) - s₂| := by
  set K₁ := max 4 (4 / (b' - a'))
  have hba : 0 < b' - a' := sub_pos.mpr ha'b'
  by_cases hseq : (s₁ : ℝ) = s₂
  · cases Subtype.ext hseq; simp
  · set δ := √|(s₁ : ℝ) - s₂|
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hseq))
    have hδ_sq : δ ^ 2 = |(s₁ : ℝ) - s₂| := Real.sq_sqrt (abs_nonneg _)
    rcases le_or_gt δ ((b' - a') / 2) with hδle | hδgt
    · let w : ℝ → ℝ := fun ξ ↦ v (slabMk (e1OfReal ξ) s₁) - v (slabMk (e1OfReal ξ) s₂)
      let w' : ℝ → ℝ := fun ξ ↦
        ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal ξ) s₁) (e1OfReal 1) -
        ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal ξ) s₂) (e1OfReal 1)
      let w'' : ℝ → ℝ := fun ξ ↦
        ParabolicC2HolderSpace.spatialSecondFDerivL v (slabMk (e1OfReal ξ) s₁)
          (e1OfReal 1) (e1OfReal 1) -
        ParabolicC2HolderSpace.spatialSecondFDerivL v (slabMk (e1OfReal ξ) s₂)
          (e1OfReal 1) (e1OfReal 1)
      have hw_d : ∀ ξ, HasDerivAt w (w' ξ) ξ := fun ξ ↦
        (hasDerivAt_v_space v s₁ ξ).sub (hasDerivAt_v_space v s₂ ξ)
      have hw'_d : ∀ ξ, HasDerivAt w' (w'' ξ) ξ := fun ξ ↦
        (hasDerivAt_vx_space v s₁ ξ).sub (hasDerivAt_vx_space v s₂ ξ)
      have hw_b : ∀ ξ ∈ Icc a' b', |w ξ| ≤ M * |(s₁ : ℝ) - s₂| := fun ξ hξ ↦
        abs_v_time_sub_le v ht₁' hvt hξ hs₁ hs₂
      have hw''_b : ∀ ξ ∈ Icc a' b', |w'' ξ| ≤ 2 * M := fun ξ hξ ↦
        (abs_sub _ _).trans (by
          linarith [hvxx (slabMk (e1OfReal ξ) s₁) (by simpa using hξ) (by simpa using hs₁),
            hvxx (slabMk (e1OfReal ξ) s₂) (by simpa using hξ) (by simpa using hs₂)])
      have h4M : |w' x| ≤ 4 * M * δ := by
        rcases le_or_gt (x + δ) b' with hright | hleft
        · have hx' : x + δ ∈ Icc a' b' := ⟨by linarith [hx.1], hright⟩
          obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope w w' (by linarith : x < x + δ)
            (fun ξ _ ↦ (hw_d ξ).continuousAt.continuousWithinAt) (fun ξ _ ↦ hw_d ξ)
          have hc_box : c ∈ Icc a' b' := ⟨by linarith [hx.1, hc.1], by linarith [hc.2]⟩
          have hdiff := abs_sub_le_of_hasDerivWithinAt
            (fun ξ _ ↦ (hw'_d ξ).hasDerivWithinAt) hw''_b hx hc_box
          have hxc : |x - c| ≤ δ := by rw [abs_of_nonpos (by linarith [hc.1])]; linarith [hc.2]
          have hwc : |w' c| ≤ 2 * M * δ := by
            rw [hce, show x + δ - x = δ by ring, abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos]
            calc |w (x + δ) - w x| ≤ |w (x + δ)| + |w x| := abs_sub _ _
              _ ≤ M * |(s₁ : ℝ) - s₂| + M * |(s₁ : ℝ) - s₂| := add_le_add (hw_b _ hx') (hw_b _ hx)
              _ = 2 * M * δ * δ := by rw [← hδ_sq]; ring
          calc |w' x| ≤ |w' x - w' c| + |w' c| := by
                simpa [sub_add_cancel] using abs_add_le (w' x - w' c) (w' c)
            _ ≤ 4 * M * δ := by nlinarith
        · have hx' : x - δ ∈ Icc a' b' := ⟨by linarith [hleft, hδle], by linarith [hx.2]⟩
          obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope w w' (by linarith : x - δ < x)
            (fun ξ _ ↦ (hw_d ξ).continuousAt.continuousWithinAt) (fun ξ _ ↦ hw_d ξ)
          have hc_box : c ∈ Icc a' b' := ⟨by linarith [hx'.1, hc.1], by linarith [hx.2, hc.2]⟩
          have hdiff := abs_sub_le_of_hasDerivWithinAt
            (fun ξ _ ↦ (hw'_d ξ).hasDerivWithinAt) hw''_b hx hc_box
          have hxc : |x - c| ≤ δ := by rw [abs_of_nonneg (by linarith [hc.2])]; linarith [hc.1]
          have hwc : |w' c| ≤ 2 * M * δ := by
            rw [hce, show x - (x - δ) = δ by ring, abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos]
            calc |w x - w (x - δ)| ≤ |w x| + |w (x - δ)| := abs_sub _ _
              _ ≤ M * |(s₁ : ℝ) - s₂| + M * |(s₁ : ℝ) - s₂| := add_le_add (hw_b _ hx) (hw_b _ hx')
              _ = 2 * M * δ * δ := by rw [← hδ_sq]; ring
          calc |w' x| ≤ |w' x - w' c| + |w' c| := by
                simpa [sub_add_cancel] using abs_add_le (w' x - w' c) (w' c)
            _ ≤ 4 * M * δ := by nlinarith
      exact h4M.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left 4 _) hM) hδ_pos.le)
    · have htri : |ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal x) s₁) (e1OfReal 1) -
          ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal x) s₂) (e1OfReal 1)| ≤ 2 * M :=
        (abs_sub _ _).trans (by
          linarith [hvx (slabMk (e1OfReal x) s₁) (by simpa using hx) (by simpa using hs₁),
            hvx (slabMk (e1OfReal x) s₂) (by simpa using hx) (by simpa using hs₂)])
      have h2le : (2 : ℝ) ≤ (4 / (b' - a')) * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hba]; linarith
      have h2leK : (2 : ℝ) ≤ K₁ * δ :=
        h2le.trans (mul_le_mul_of_nonneg_right (le_max_right 4 _) hδ_pos.le)
      calc _ ≤ 2 * M := htri
        _ ≤ K₁ * M * δ := by nlinarith

/-- Uniform local `1/2`-Hölder bound for `v_x` on `[a', b'] × [t₁', T]`. -/
theorem box_holder_spatialFDeriv {T : ℝ≥0} {hT : (0 : ℝ) < T}
    (v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    {a' b' t₁' M : ℝ} (ha'b' : a' < b') (hM : 0 ≤ M) (ht₁' : 0 ≤ t₁')
    (hvx : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ M)
    (hvxx : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ M)
    (hvt : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
      |ParabolicC2HolderSpace.timeDerivL v p| ≤ M)
    (p q : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T)
    (hpx : p.1.space 0 ∈ Icc a' b') (hpt : p.1.time ∈ Icc t₁' T)
    (hqx : q.1.space 0 ∈ Icc a' b') (hqt : q.1.time ∈ Icc t₁' T) :
    |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1) -
      ParabolicC2HolderSpace.spatialFDerivL v q (e1OfReal 1)| ≤
      (1 + max 4 (4 / (b' - a'))) * M * (dist p q) ^ (1 / 2 : ℝ) := by
  set K₁ := max 4 (4 / (b' - a'))
  have hK₁_ge : 4 ≤ K₁ := le_max_left _ _
  set xp := p.1.space 0; set xq := q.1.space 0; set tp := slabTime p; set tq := slabTime q
  have htp_mem : (tp : ℝ) ∈ Icc t₁' T := by simpa only [tp, coe_slabTime] using hpt
  have htq_mem : (tq : ℝ) ∈ Icc t₁' T := by simpa only [tq, coe_slabTime] using hqt
  rcases le_total (dist p q) 1 with hd | hd
  · have hd_eq : dist p q = |xp - xq| + √|(tp : ℝ) - tq| := by
      rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_e1, coe_slabTime, coe_slabTime]
    have hsp_le : |xp - xq| ≤ dist p q := by rw [hd_eq]; linarith [Real.sqrt_nonneg |(tp : ℝ) - tq|]
    have htm_le : √|(tp : ℝ) - tq| ≤ dist p q := by rw [hd_eq]; linarith [abs_nonneg (xp - xq)]
    have hdx : |ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal xp) tp) (e1OfReal 1) -
        ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal xq) tp) (e1OfReal 1)| ≤
        M * |xp - xq| :=
      abs_sub_le_of_hasDerivWithinAt (fun ξ _ ↦ (hasDerivAt_vx_space v tp ξ).hasDerivWithinAt)
        (fun ξ hξ ↦ hvxx _ (by simpa using hξ) (by simpa using htp_mem)) hpx hqx
    have hdt : |ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal xq) tp) (e1OfReal 1) -
        ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal xq) tq) (e1OfReal 1)| ≤
        K₁ * M * √|(tp : ℝ) - tq| :=
      abs_vx_time_sub_le v ha'b' hM ht₁' hvx hvxx hvt hqx htp_mem htq_mem
    conv_lhs => rw [slab_eq_slabMk p, slab_eq_slabMk q]
    have htri := abs_sub_le
      (ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal xp) tp) (e1OfReal 1))
      (ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal xq) tp) (e1OfReal 1))
      (ParabolicC2HolderSpace.spatialFDerivL v (slabMk (e1OfReal xq) tq) (e1OfReal 1))
    have hdpow := dist_le_rpow_half_of_le_one hd
    have hK₁M : 0 ≤ K₁ * M := by nlinarith
    calc _ ≤ M * |xp - xq| + K₁ * M * √|(tp : ℝ) - tq| := by linarith
      _ ≤ M * dist p q + K₁ * M * dist p q :=
          add_le_add (mul_le_mul_of_nonneg_left hsp_le hM) (mul_le_mul_of_nonneg_left htm_le hK₁M)
      _ = (1 + K₁) * M * dist p q := by ring
      _ ≤ (1 + K₁) * M * (dist p q) ^ (1 / 2 : ℝ) := by gcongr
  · have h1le : (1 : ℝ) ≤ (dist p q) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd (by norm_num)
    have htri : |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1) -
        ParabolicC2HolderSpace.spatialFDerivL v q (e1OfReal 1)| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hvx p hpx hpt, hvx q hqx hqt])
    have h2K : 2 * M ≤ (1 + K₁) * M := by nlinarith
    exact htri.trans (h2K.trans (le_mul_of_one_le_right (by nlinarith) h1le))

/-! ### Step 4: Main Uniform Interior Parabolic Schauder Estimate & Equicontinuity -/

private theorem gauge_pde_on_top {α L₀ k γ a' b' t₁' ε : ℝ} {T : ℝ≥0} {hT : (0 : ℝ) < T}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha' : 0 < a') (ha'b' : a' < b')
    (ht₁' : 0 < t₁') (ht₁'T : t₁' < T) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT)
    (hpde : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Ioo a' b' → p.1.time ∈ Ioo t₁' T →
      ParabolicC2HolderSpace.timeDerivL v p -
        gaugeA α L₀ k γ ε (p.1.space 0) p.1.time *
          ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1) -
        gaugeC α L₀ k γ ε (p.1.space 0) p.1.time * v p = 0)
    {p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T}
    (hx : p.1.space 0 ∈ Ioo a' b') (ht : t₁' < p.1.time) :
    ParabolicC2HolderSpace.timeDerivL v p -
      clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε p *
        ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1) -
      clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε p * v p = 0 := by
  set A := clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε
  set C := clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε
  have htT : p.1.time ≤ T := (mem_slab.mp p.2).2
  rcases lt_or_eq_of_le htT with hlt | heqT
  · rw [clampedGaugeA_eq_on_box hL₀ hk ha' ha'b' ht₁' ht₁'T hε (Ioo_subset_Icc_self hx) ⟨ht.le,
    htT⟩,
      clampedGaugeC_eq_on_box hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε (Ioo_subset_Icc_self hx) ⟨ht.le,
        htT⟩]
    exact hpde p hx ⟨ht, hlt⟩
  · let R : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T → ℝ := fun q ↦
      ParabolicC2HolderSpace.timeDerivL v q -
        A q * evalE1₂ (ParabolicC2HolderSpace.spatialSecondFDerivL v q) - C q * v q
    have hR_cont : Continuous R :=
      ((ParabolicC2HolderSpace.timeDerivL v).continuous.sub
        (A.continuous.mul
          (evalE1₂.continuous.comp (ParabolicC2HolderSpace.spatialSecondFDerivL v).continuous))).sub
        (C.continuous.mul (ParabolicC2HolderSpace.valueL v).continuous)
    let tn : ℕ → ℝ := fun n ↦ (T : ℝ) - ((T : ℝ) - t₁') / ((n : ℝ) + 2)
    have htn_mem : ∀ n : ℕ, tn n ∈ Ioo t₁' (T : ℝ) := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < ((T : ℝ) - t₁') / ((n : ℝ) + 2) := div_pos (by linarith) hn
      have hdiv_lt : ((T : ℝ) - t₁') / ((n : ℝ) + 2) < (T : ℝ) - t₁' := by
        rw [div_lt_iff₀ hn]; nlinarith
      exact ⟨by dsimp [tn]; linarith, by dsimp [tn]; linarith⟩
    let pn : ℕ → slab (E := EuclideanSpace ℝ (Fin 1)) 0 T := fun n ↦
      slabMk p.1.space ⟨tn n, le_trans ht₁'.le (htn_mem n).1.le, (htn_mem n).2.le⟩
    have hpn_tendsto : Tendsto pn atTop (𝓝 p) := by
      have htn_t : Tendsto tn atTop (𝓝 (T : ℝ)) := by
        have hdiv : Tendsto (fun n : ℕ ↦ ((T : ℝ) - t₁') / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa [tn] using (tendsto_const_nhds (x := (T : ℝ))).sub hdiv
      have hsub_t : Tendsto (fun n : ℕ ↦
          (⟨tn n, le_trans ht₁'.le (htn_mem n).1.le, (htn_mem n).2.le⟩ : Icc (0 : ℝ) T))
          atTop (𝓝 (slabTime p)) := by
        rw [tendsto_subtype_rng, coe_slabTime, heqT]; exact htn_t
      simpa only [pn, Function.comp_def, slabMk_space_slabTime] using
        ParabolicSpaceTime.continuous_slabMk.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := p.1.space)).prodMk_nhds hsub_t)
    have hR_zero : ∀ n : ℕ, R (pn n) = 0 := fun n ↦ by
      dsimp only [R, evalE1₂, evalE1, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply]
      rw [clampedGaugeA_eq_on_box hL₀ hk ha' ha'b' ht₁' ht₁'T hε
          (by simpa [pn] using Ioo_subset_Icc_self hx)
          (by simpa [pn] using Ioo_subset_Icc_self (htn_mem n)),
        clampedGaugeC_eq_on_box hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε
          (by simpa [pn] using Ioo_subset_Icc_self hx)
          (by simpa [pn] using Ioo_subset_Icc_self (htn_mem n))]
      exact hpde (pn n) (by simpa [pn] using hx) (by simpa [pn] using htn_mem n)
    have hR_t0 : Tendsto (R ∘ pn) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hR_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
    have hR0 : R p = 0 := tendsto_nhds_unique ((hR_cont.tendsto p).comp hpn_tendsto) hR_t0
    simpa [R, evalE1₂, evalE1] using hR0

/-- Uniform-in-`ε` interior parabolic Schauder estimate: on any interior subbox
`[a, b] × [t₁, T] ⊂ (a', b') × (t₁', T] ⊂ (0, 1) × (0, T]`, solutions `v` of the gauge-transformed
equation with `C^{2,1}` pointwise bounds `≤ M` on `[a', b'] × [t₁', T]` have uniformly bounded
localized `ParabolicC2HolderSpace` norm `‖χ v‖ ≤ C`, independent of `ε ∈ (0, 1]` and `v`. -/
theorem exists_uniform_interior_parabolicC2Holder_bound
    {α L₀ k γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha' : 0 < a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (ht₁T : t₁ < T)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ χ : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT,
        (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
          p.1.space 0 ∈ Icc a b → p.1.time ∈ Icc t₁ T → χ p = 1) ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1,
          ∀ v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT,
            (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
              p.1.space 0 ∈ Ioo a' b' → p.1.time ∈ Ioo t₁' T →
              ParabolicC2HolderSpace.timeDerivL v p -
                gaugeA α L₀ k γ ε (p.1.space 0) p.1.time *
                  ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1) -
                gaugeC α L₀ k γ ε (p.1.space 0) p.1.time * v p = 0) →
            (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
              p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
              |v p| ≤ M ∧
              |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ M ∧
              |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ M ∧
              |ParabolicC2HolderSpace.timeDerivL v p| ≤ M) →
            ‖(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ v‖ ≤ C := by
  have ha'b' : a' < b' := lt_trans ha'a (lt_trans hab hbb')
  have ht₁'T : t₁' < T := lt_trans ht₁'t₁ ht₁T
  set χ := boxCutoff hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T
  obtain ⟨lam₀, hlam₀, hA_lower⟩ :=
    exists_uniform_clampedGaugeA_lower (α := α) (γ := γ) hα0 hα1 hL₀ hk hγ ha' ha'b' ht₁' ht₁'T
  obtain ⟨K_coeff, hK_coeff⟩ :=
    exists_uniform_clampedGauge_norm_bound (α := α) (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T
  obtain ⟨C_sch, hC_sch, hsch⟩ :=
    ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL
      (ι := Fin 1) halfNN_pos halfNN_lt_one (Lam := (K_coeff : ℝ)) hlam₀ K_coeff T
  set K₁ : ℝ := max 4 (4 / (b' - a'))
  set C_rhs : ℝ :=
    (‖χ‖ + (K_coeff : ℝ) * ‖χ‖) * (4 * M) + (2 * (K_coeff : ℝ) * (24 * ‖χ‖)) * ((3 + K₁) * M)
  have hK₁_nn : 0 ≤ K₁ := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨C_sch * C_rhs, by positivity, χ,
    fun p hx ht ↦ (boxCutoff_eq_one_and_derivs_zero hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T hx ht).1,
    fun ε hε v hpde hbds ↦ ?_⟩
  set A := clampedGaugeA (α := α) (γ := γ) hL₀ hk ha' ha'b' ht₁' ht₁'T hε
  set C := clampedGaugeC (γ := γ) hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε
  set w := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ v
  have hAK : ‖A‖ ≤ K_coeff := (hK_coeff ε hε).1
  have hCK : ‖C‖ ≤ K_coeff := (hK_coeff ε hε).2
  have hw_trace : w.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = 0 :=
    CkHolderSpace.ext fun x ↦ by
      have hχ0 : χ (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩) = 0 := by
        simpa [ParabolicC2HolderSpace.spatialTrace_apply] using
          congrArg (fun f ↦ f x) (boxCutoff_spatialTrace_zero hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T)
      simp [w, ParabolicC2HolderSpace.spatialTrace_apply, hχ0]
  have hw_sch := hsch T hT le_rfl (fun _ _ ↦ A) 0 C
    (fun p ξ ↦ by
      rw [toQuadraticForm'_fin1, norm_e1_sq]
      exact mul_le_mul_of_nonneg_right (hA_lower ε hε p) (sq_nonneg _))
    (fun p ξ ↦ by
      rw [toQuadraticForm'_fin1, norm_e1_sq]
      have hAp : |A p| ≤ ‖A‖ := by simpa [Real.norm_eq_abs] using A.norm_apply_le p
      exact mul_le_mul_of_nonneg_right ((le_abs_self (A p)).trans (hAp.trans hAK)) (sq_nonneg _))
    (fun _ _ ↦ hAK) (fun _ ↦ by simp) hCK w
  rw [hw_trace, norm_zero, add_zero] at hw_sch
  let χxx := HolderSpace.compLeftL evalE1₂ (ParabolicC2HolderSpace.spatialSecondFDerivL χ)
  let χx := HolderSpace.compLeftL evalE1
    (ParabolicC2HolderSpace.spatialFDerivHolderL halfNN_le_one χ)
  let vxH := HolderSpace.compLeftL evalE1
    (ParabolicC2HolderSpace.spatialFDerivHolderL halfNN_le_one v)
  let η₀ := ParabolicC2HolderSpace.timeDerivL χ - (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ A χxx
  let η₁ := (-2 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ A χx
  have hPw_eq :
      ParabolicC2HolderSpace.euclideanParabolicOperatorL halfNN_le_one (fun _ _ ↦ A) 0 C w =
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ η₀
            (ParabolicC2HolderSpace.valueHolderL halfNN_le_one v) +
          (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ η₁ vxH := by
    ext p
    simp only [w, ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, Fin.sum_univ_one,
      Pi.zero_apply, HolderSpace.zero_apply, zero_mul, add_zero, ← e1OfReal_one_eq_single,
      ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂,
      ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
      HolderSpace.add_apply, HolderSpace.sub_apply, HolderSpace.smul_apply,
      ContinuousLinearMap.compHolder₂_apply, ParabolicC2HolderSpace.valueHolderL_apply,
      HolderSpace.compLeftL_apply, ParabolicC2HolderSpace.spatialFDerivHolderL_apply,
      η₀, η₁, χxx, χx, vxH, evalE1₂, evalE1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    have hpde_term : χ p * (ParabolicC2HolderSpace.timeDerivL v p -
        A p * ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1) -
        C p * v p) = 0 := by
      by_cases hp : p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time
      · rw [gauge_pde_on_top hα1 hL₀ hk ha' ha'b' ht₁' ht₁'T hε v hpde hp.1 hp.2, mul_zero]
      · rw [(boxCutoff_eq_zero_and_derivs_zero hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T hp).1, zero_mul]
    linear_combination hpde_term
  have hη₀_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      ¬(p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time) → η₀ p = 0 := fun p hp ↦ by
    obtain ⟨_, _, hxx0, ht0⟩ :=
      boxCutoff_eq_zero_and_derivs_zero hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T hp
    simp [η₀, χxx, evalE1₂, evalE1, χ, hxx0, ht0]
  have hη₁_zero : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      ¬(p.1.space 0 ∈ Ioo a' b' ∧ t₁' < p.1.time) → η₁ p = 0 := fun p hp ↦ by
    obtain ⟨_, hx0, _, _⟩ :=
      boxCutoff_eq_zero_and_derivs_zero hT ha'a hab hbb' ht₁' ht₁'t₁ ht₁T hp
    simp [η₁, χx, evalE1, χ, ParabolicC2HolderSpace.spatialFDerivHolderL_apply, hx0]
  have hη₀_norm : ‖η₀‖ ≤ ‖χ‖ + (K_coeff : ℝ) * ‖χ‖ := by
    have h2 : ‖χxx‖ ≤ ‖χ‖ :=
      (norm_compLeftL_evalE1₂_le _).trans (ParabolicC2HolderSpace.norm_spatialSecondFDerivL_le χ)
    have h3 : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ A χxx‖ ≤ (K_coeff : ℝ) * ‖χ‖ := by
      have ha := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le A χxx
      have hA1 := mul_le_mul norm_mulCLM_le_one hAK (norm_nonneg _) zero_le_one
      have hb := mul_le_mul hA1 h2 (norm_nonneg _) (by positivity)
      linarith
    exact (norm_sub_le _ _).trans (by linarith [ParabolicC2HolderSpace.norm_timeDerivL_le χ])
  have hη₁_norm : ‖η₁‖ ≤ 2 * (K_coeff : ℝ) * (24 * ‖χ‖) := by
    have h2 : ‖χx‖ ≤ 24 * ‖χ‖ :=
      (norm_compLeftL_evalE1_le _).trans
        (ParabolicC2HolderSpace.norm_spatialFDerivHolderL_le_mul halfNN_le_one χ)
    have h3 : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ A χx‖ ≤ (K_coeff : ℝ) * (24 * ‖χ‖) := by
      have ha := (ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le A χx
      have hA1 := mul_le_mul norm_mulCLM_le_one hAK (norm_nonneg _) zero_le_one
      have hb := mul_le_mul hA1 h2 (norm_nonneg _) (by positivity)
      linarith
    rw [show ‖η₁‖ = 2 * ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ A χx‖ by simp [η₁, norm_smul]]
    linarith
  have hterm0 : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ η₀
      (ParabolicC2HolderSpace.valueHolderL halfNN_le_one v)‖ ≤
      (‖χ‖ + (K_coeff : ℝ) * ‖χ‖) * (4 * M) := by
    have h := norm_mulHolder_le_of_box_bounds (a' := a') (b' := b') (t₁' := t₁')
      (M_g := M) (H_g := 2 * M) hM (by positivity) η₀
      (ParabolicC2HolderSpace.valueHolderL halfNN_le_one v) hη₀_zero
      (fun p hx ht ↦ by simpa using (hbds p hx ht).1)
      (fun p q hpx hpt hqx hqt ↦ by
        simpa using box_holder_value v hM ht₁'.le
          (fun r hrx hrt ↦ (hbds r hrx hrt).1)
          (fun r hrx hrt ↦ (hbds r hrx hrt).2.1)
          (fun r hrx hrt ↦ (hbds r hrx hrt).2.2.2) p q hpx hpt hqx hqt)
    rw [show 2 * M + 2 * M = 4 * M by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right hη₀_norm (by positivity))
  have hterm1 : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ η₁ vxH‖ ≤
      (2 * (K_coeff : ℝ) * (24 * ‖χ‖)) * ((3 + K₁) * M) := by
    have h := norm_mulHolder_le_of_box_bounds (a' := a') (b' := b') (t₁' := t₁')
      (M_g := M) (H_g := (1 + K₁) * M) hM (by positivity) η₁ vxH hη₁_zero
      (fun p hx ht ↦ by
        simpa [vxH, evalE1, ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using
          (hbds p hx ht).2.1)
      (fun p q hpx hpt hqx hqt ↦ by
        simpa [vxH, evalE1, ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using
          box_holder_spatialFDeriv v ha'b' hM ht₁'.le
            (fun r hrx hrt ↦ (hbds r hrx hrt).2.1)
            (fun r hrx hrt ↦ (hbds r hrx hrt).2.2.1)
            (fun r hrx hrt ↦ (hbds r hrx hrt).2.2.2) p q hpx hpt hqx hqt)
    rw [show 2 * M + (1 + K₁) * M = (3 + K₁) * M by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right hη₁_norm (by positivity))
  exact hw_sch.trans (mul_le_mul_of_nonneg_left
    (by rw [hPw_eq]; exact (norm_add_le _ _).trans (by linarith)) hC_sch)

/-- Corollary: uniform interior boundedness and parabolic `1/2`-Hölder equicontinuity of `v`,
`v_x`, `v_{xx}`, and `v_t` on `[a, b] × [t₁, T]`, independent of `ε ∈ (0, 1]`. -/
theorem uniform_interior_equicontinuity_of_bound
    {α L₀ k γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {a' a b b' t₁' t₁ : ℝ} (ha' : 0 < a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b')
    (ht₁' : 0 < t₁') (ht₁'t₁ : t₁' < t₁) (ht₁T : t₁ < T)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1,
        ∀ v : ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT,
          (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
            p.1.space 0 ∈ Ioo a' b' → p.1.time ∈ Ioo t₁' T →
            ParabolicC2HolderSpace.timeDerivL v p -
              gaugeA α L₀ k γ ε (p.1.space 0) p.1.time *
                ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1) -
              gaugeC α L₀ k γ ε (p.1.space 0) p.1.time * v p = 0) →
          (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
            p.1.space 0 ∈ Icc a' b' → p.1.time ∈ Icc t₁' T →
            |v p| ≤ M ∧
            |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ M ∧
            |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ M ∧
            |ParabolicC2HolderSpace.timeDerivL v p| ≤ M) →
          (∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
            p.1.space 0 ∈ Icc a b → p.1.time ∈ Icc t₁ T →
            |v p| ≤ C ∧
            |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1)| ≤ C ∧
            |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1)| ≤ C ∧
            |ParabolicC2HolderSpace.timeDerivL v p| ≤ C) ∧
          (∀ p q : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
            p.1.space 0 ∈ Icc a b → p.1.time ∈ Icc t₁ T →
            q.1.space 0 ∈ Icc a b → q.1.time ∈ Icc t₁ T →
            |v p - v q| ≤ C * (dist p q) ^ (1 / 2 : ℝ) ∧
            |ParabolicC2HolderSpace.spatialFDerivL v p (e1OfReal 1) -
              ParabolicC2HolderSpace.spatialFDerivL v q (e1OfReal 1)| ≤
              C * (dist p q) ^ (1 / 2 : ℝ) ∧
            |ParabolicC2HolderSpace.spatialSecondFDerivL v p (e1OfReal 1) (e1OfReal 1) -
              ParabolicC2HolderSpace.spatialSecondFDerivL v q (e1OfReal 1) (e1OfReal 1)| ≤
              C * (dist p q) ^ (1 / 2 : ℝ) ∧
            |ParabolicC2HolderSpace.timeDerivL v p - ParabolicC2HolderSpace.timeDerivL v q| ≤
              C * (dist p q) ^ (1 / 2 : ℝ)) := by
  set a_mid := (a' + a) / 2; set b_mid := (b + b') / 2; set t₁_mid := (t₁' + t₁) / 2
  have ha'm : a' < a_mid := by dsimp [a_mid]; linarith
  have habm : a_mid < b_mid := by dsimp [a_mid, b_mid]; linarith
  have hbm' : b_mid < b' := by dsimp [b_mid]; linarith
  have ht₁'m : t₁' < t₁_mid := by dsimp [t₁_mid]; linarith
  have htmT : t₁_mid < T := by dsimp [t₁_mid]; linarith
  obtain ⟨C₁, hC₁, χ', hχ'1, hbound'⟩ :=
    exists_uniform_interior_parabolicC2Holder_bound hα0 hα1 hL₀ hk hγ hT
      ha' ha'm habm hbm' ht₁' ht₁'m htmT hM
  refine ⟨24 * C₁, by positivity, fun ε hε v hpde hbds ↦ ?_⟩
  let w := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ halfNN_le_one χ' v
  have hw_norm : ‖w‖ ≤ C₁ := by dsimp only [w]; exact hbound' ε hε v hpde hbds
  set V : Set (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :=
    {p | p.1.space 0 ∈ Ioo a_mid b_mid ∧ t₁_mid < p.1.time}
  have hV_open : IsOpen V :=
    (isOpen_Ioo.preimage (continuous_slab_x T)).inter (isOpen_Ioi.preimage (continuous_slab_t T))
  have hV_eq : EqOn w v V := fun p hp ↦ by
    simp [w, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      hχ'1 p (Ioo_subset_Icc_self hp.1) ⟨hp.2.le, (mem_slab.mp p.2).2⟩]
  have hV_mem : ∀ p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T,
      p.1.space 0 ∈ Icc a b → p.1.time ∈ Icc t₁ T → p ∈ V :=
    fun _ hx ht ↦ ⟨⟨by dsimp [a_mid]; linarith [hx.1], by dsimp [b_mid]; linarith [hx.2]⟩,
      by dsimp [t₁_mid]; linarith [ht.1]⟩
  have hV_x := ParabolicC2HolderSpace.eqOn_spatialFDerivL_of_eqOn hV_open hV_eq
  have hV_xx := ParabolicC2HolderSpace.eqOn_spatialSecondFDerivL_of_eqOn hV_open hV_eq
  have hV_t := ParabolicC2HolderSpace.eqOn_timeDerivL_of_eqOn hV_open hV_eq
  let w0 := ParabolicC2HolderSpace.valueHolderL halfNN_le_one w
  let wx := HolderSpace.compLeftL evalE1
    (ParabolicC2HolderSpace.spatialFDerivHolderL halfNN_le_one w)
  let wxx := HolderSpace.compLeftL evalE1₂ (ParabolicC2HolderSpace.spatialSecondFDerivL w)
  let wt := ParabolicC2HolderSpace.timeDerivL w
  have hw0_n : ‖w0‖ ≤ 24 * C₁ :=
    (ParabolicC2HolderSpace.norm_valueHolderL_le_mul halfNN_le_one w).trans (by linarith)
  have hwx_n : ‖wx‖ ≤ 24 * C₁ :=
    (norm_compLeftL_evalE1_le _).trans
      ((ParabolicC2HolderSpace.norm_spatialFDerivHolderL_le_mul halfNN_le_one w).trans
        (by linarith))
  have hwxx_n : ‖wxx‖ ≤ 24 * C₁ :=
    (norm_compLeftL_evalE1₂_le _).trans
      (((ParabolicC2HolderSpace.norm_spatialSecondFDerivL_le w).trans hw_norm).trans (by linarith))
  have hwt_n : ‖wt‖ ≤ 24 * C₁ :=
    ((ParabolicC2HolderSpace.norm_timeDerivL_le w).trans hw_norm).trans (by linarith)
  refine ⟨fun p hx ht ↦ ?_, fun p q hpx hpt hqx hqt ↦ ?_⟩
  · have hpV := hV_mem p hx ht
    have h0 : |w0 p| ≤ ‖w0‖ := by simpa [Real.norm_eq_abs] using w0.norm_apply_le p
    have h1 : |wx p| ≤ ‖wx‖ := by simpa [Real.norm_eq_abs] using wx.norm_apply_le p
    have h2 : |wxx p| ≤ ‖wxx‖ := by simpa [Real.norm_eq_abs] using wxx.norm_apply_le p
    have h3 : |wt p| ≤ ‖wt‖ := by simpa [Real.norm_eq_abs] using wt.norm_apply_le p
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hV_eq hpV]; exact le_trans (by simpa [w0] using h0) hw0_n
    · rw [← hV_x hpV]
      exact le_trans (by simpa [wx, evalE1, ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using
        h1) hwx_n
    · rw [← hV_xx hpV]; exact le_trans (by simpa [wxx, evalE1₂, evalE1] using h2) hwxx_n
    · rw [← hV_t hpV]; exact le_trans (by simpa [wt] using h3) hwt_n
  · have hpV := hV_mem p hpx hpt
    have hqV := hV_mem q hqx hqt
    have hd_nn : 0 ≤ (dist p q) ^ (1 / 2 : ℝ) := rpow_nonneg dist_nonneg _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hV_eq hpV, ← hV_eq hqV]
      exact le_trans (by simpa [w0] using abs_sub_le_norm_mul_rpow_half w0 p q)
        (mul_le_mul_of_nonneg_right hw0_n hd_nn)
    · rw [← hV_x hpV, ← hV_x hqV]
      exact le_trans (by simpa [wx, evalE1, ParabolicC2HolderSpace.spatialFDerivHolderL_apply] using
        abs_sub_le_norm_mul_rpow_half wx p q) (mul_le_mul_of_nonneg_right hwx_n hd_nn)
    · rw [← hV_xx hpV, ← hV_xx hqV]
      exact le_trans (by simpa [wxx, evalE1₂, evalE1] using
        abs_sub_le_norm_mul_rpow_half wxx p q) (mul_le_mul_of_nonneg_right hwxx_n hd_nn)
    · rw [← hV_t hpV, ← hV_t hqV]
      exact le_trans (by simpa [wt] using abs_sub_le_norm_mul_rpow_half wt p q)
        (mul_le_mul_of_nonneg_right hwt_n hd_nn)

end Papers.arxiv_2511_05783
