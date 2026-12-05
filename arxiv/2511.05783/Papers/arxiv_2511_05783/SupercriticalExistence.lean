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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2511_05783.CompatibleInitialData
public import Papers.arxiv_2511_05783.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Papers.arxiv_2511_05783.ParabolicLimitTools
import Papers.arxiv_2511_05783.PeriodicHolderReflection
import Papers.arxiv_2511_05783.RegularizedEstimates
import Papers.arxiv_2511_05783.RegularizedInitialData
import TauCeti.Analysis.PDE.Parabolic.Holder.Two
import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

/-!
# Global Existence for Supercritical Degenerate Non-Cylindrical Parabolic Equations

This module passes the regularized global solutions `y^ε` of `RegularizedEstimates` to the limit
`ε → 0⁺` via Arzelà–Ascoli compactness, Cantor diagonal extraction, interior `C^{2,1}` convergence,
and the direct energy-dissipation constructor `isSystemSolution_of_classical_bounds`, establishing
unconditional global existence of `IsSystemSolution` for the compatible initial profile `limitInit`
and for initial data dominating any critical Sturm–Liouville eigenmode.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_05783.exists_systemSolution_limitInit`:
  unconditional global existence of a solution `IsSystemSolution α L₀ k γ y₀ y` with initial datum
  `limitInit α L₀ k γ M₀` for all `0 ≤ α < 1`, `0 < L₀`, `0 < k`, `0 < γ`, `0 < M₀`.
- `Papers.arxiv_2511_05783.exists_systemSolution_ge_abs_eigenmode`:
  existence of a compatible continuous initial profile `g` dominating `|φ(· / L₀)|` together with a
  global solution `IsSystemSolution α L₀ k γ y₀ y`.
-/

public section

namespace Papers.arxiv_2511_05783

open Filter MeasureTheory Real Set Topology TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal

/-! ### Part 1: Uniform Convergence Algebra and Exhaustion Boxes -/

private theorem tendstoUniformlyOn_comp_subseq {K : Set (ℝ × ℝ)} {f : ℕ → ℝ × ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {τ : ℕ → ℕ} (hτ : StrictMono τ) (hf : TendstoUniformlyOn f F atTop K) :
    TendstoUniformlyOn (fun k ↦ f (τ k)) F atTop K :=
  fun u hu ↦ hτ.tendsto_atTop.eventually (hf u hu)

private theorem tendstoUniformlyOn_of_shift {K : Set (ℝ × ℝ)} {f : ℕ → ℝ × ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} (k₀ : ℕ) (h : TendstoUniformlyOn (fun j ↦ f (k₀ + j)) F atTop K) :
    TendstoUniformlyOn f F atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  refine eventually_atTop.mpr ⟨k₀ + N, fun k hk p hp ↦ ?_⟩
  have h1 := hN (k - k₀) (by omega) p hp
  rwa [Nat.add_sub_cancel' (by omega)] at h1

private theorem tendstoUniformlyOn_const_seq {K : Set (ℝ × ℝ)} (f : ℝ × ℝ → ℝ) :
    TendstoUniformlyOn (fun _ : ℕ ↦ f) f atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private theorem tendstoUniformlyOn_add {K : Set (ℝ × ℝ)} {f g : ℕ → ℝ × ℝ → ℝ}
    {F G : ℝ × ℝ → ℝ} (hf : TendstoUniformlyOn f F atTop K)
    (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun k p ↦ f k p + g k p) (fun p ↦ F p + G p) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with k hfk hgk p hp
  have h1 := hfk p hp
  have h2 := hgk p hp
  rw [Real.dist_eq] at h1 h2 ⊢
  have htri : |F p + G p - (f k p + g k p)| ≤ |F p - f k p| + |G p - g k p| := by
    rw [show F p + G p - (f k p + g k p) = (F p - f k p) + (G p - g k p) by ring]
    exact abs_add_le _ _
  linarith

private theorem tendstoUniformlyOn_const_mul {K : Set (ℝ × ℝ)} (c : ℝ) {f : ℕ → ℝ × ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} (hf : TendstoUniformlyOn f F atTop K) :
    TendstoUniformlyOn (fun k p ↦ c * f k p) (fun p ↦ c * F p) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [hf (ε / (|c| + 1)) (div_pos hε hc)] with k hfk p hp
  have h1 := hfk p hp
  rw [Real.dist_eq] at h1 ⊢
  rw [← mul_sub, abs_mul]
  calc
    |c| * |F p - f k p| ≤ (|c| + 1) * |F p - f k p| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left h1 hc
    _ = ε := mul_div_cancel₀ ε hc.ne'

private theorem tendstoUniformlyOn_mul_of_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {f g : ℕ → ℝ × ℝ → ℝ} {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hf : TendstoUniformlyOn f F atTop K) (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun k p ↦ f k p * g k p) (fun p ↦ F p * G p) atTop K := by
  obtain ⟨M₁₀, hM₁₀⟩ := hK.exists_bound_of_continuousOn hF
  obtain ⟨M₂₀, hM₂₀⟩ := hK.exists_bound_of_continuousOn hG
  let M₁ : ℝ := max M₁₀ 0
  let M₂ : ℝ := max M₂₀ 0
  have hM₁ : ∀ p ∈ K, |F p| ≤ M₁ := fun p hp ↦ (hM₁₀ p hp).trans (le_max_left _ _)
  have hM₂ : ∀ p ∈ K, |G p| ≤ M₂ := fun p hp ↦ (hM₂₀ p hp).trans (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  let D : ℝ := M₁ + M₂ + 2
  have hD : 0 < D := by dsimp [D]; linarith
  let δ : ℝ := min 1 (ε / (2 * D))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hf δ hδ, hg δ hδ] with k hfk hgk p hp
  have h1 : |F p - f k p| < δ := by simpa [Real.dist_eq] using hfk p hp
  have h2 : |G p - g k p| < δ := by simpa [Real.dist_eq] using hgk p hp
  have hgk_bd : |g k p| ≤ M₂ + 1 := by
    have htri := abs_sub_abs_le_abs_sub (g k p) (G p)
    rw [abs_sub_comm] at htri
    linarith [hM₂ p hp, h2.trans_le (min_le_left _ _)]
  have hsplit : F p * G p - f k p * g k p = F p * (G p - g k p) + (F p - f k p) * g k p := by
    ring
  rw [Real.dist_eq, hsplit]
  have hδ2 : δ ≤ ε / (2 * D) := min_le_right _ _
  have hterm1 : |F p * (G p - g k p)| < M₁ * (ε / (2 * D)) + ε / (2 * D) := by
    rw [abs_mul]
    have ha : |F p| * |G p - g k p| ≤ M₁ * δ :=
      mul_le_mul (hM₁ p hp) h2.le (abs_nonneg _) hM₁_nn
    have hb : M₁ * δ ≤ M₁ * (ε / (2 * D)) := mul_le_mul_of_nonneg_left hδ2 hM₁_nn
    linarith [div_pos hε (show 0 < 2 * D by positivity)]
  have hterm2 : |(F p - f k p) * g k p| ≤ (ε / (2 * D)) * (M₂ + 1) := by
    rw [abs_mul]
    exact mul_le_mul (h1.le.trans hδ2) hgk_bd (abs_nonneg _) (by positivity)
  have hsum : (M₁ * (ε / (2 * D)) + ε / (2 * D)) + (ε / (2 * D)) * (M₂ + 1) = ε / 2 := by
    dsimp [D]
    field_simp [hD.ne']
    ring
  calc
    |F p * (G p - g k p) + (F p - f k p) * g k p|
      ≤ |F p * (G p - g k p)| + |(F p - f k p) * g k p| := abs_add_le _ _
    _ < (M₁ * (ε / (2 * D)) + ε / (2 * D)) + (ε / (2 * D)) * (M₂ + 1) :=
      add_lt_add_of_lt_of_le hterm1 hterm2
    _ = ε / 2 := hsum
    _ < ε := half_lt_self hε

private noncomputable def epsSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem epsSeq_mem (n : ℕ) : epsSeq n ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨by unfold epsSeq; positivity, ?_⟩
  unfold epsSeq
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem tendsto_epsSeq : Tendsto epsSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def horizonNN (m : ℕ) : ℝ≥0 := ⟨(m : ℝ) + 1, by positivity⟩

private theorem coe_horizonNN (m : ℕ) : (horizonNN m : ℝ) = (m : ℝ) + 1 := rfl

private theorem horizonNN_pos (m : ℕ) : (0 : ℝ) < horizonNN m := by
  change (0 : ℝ) < (m : ℝ) + 1
  positivity

private noncomputable def boxA (m : ℕ) : ℝ := 1 / ((m : ℝ) + 3)

private noncomputable def boxB (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 3)

private noncomputable def boxT1 (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)

private def globalBox (m : ℕ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((m : ℝ) + 1)

private noncomputable def interiorBox (m : ℕ) : Set (ℝ × ℝ) :=
  Icc (boxA m) (boxB m) ×ˢ Icc (boxT1 m) ((m : ℝ) + 1)

private theorem interiorBox_params (m : ℕ) :
    0 < boxA m ∧ boxA m < boxB m ∧ boxB m < 1 ∧ 0 < boxT1 m ∧ boxT1 m < (horizonNN m : ℝ) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : 0 < boxA m := by unfold boxA; positivity
  have h2 : boxA m < boxB m := by
    unfold boxA boxB
    have hlt : (2 : ℝ) / ((m : ℝ) + 3) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith [show (2 : ℝ) / ((m : ℝ) + 3) = 1 / ((m : ℝ) + 3) + 1 / ((m : ℝ) + 3) by ring]
  have h3 : boxB m < 1 := by unfold boxB; unfold boxA at h1; linarith
  have h4 : 0 < boxT1 m := by unfold boxT1; positivity
  have h5 : boxT1 m < (horizonNN m : ℝ) := by
    unfold boxT1
    rw [coe_horizonNN]
    have hlt : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem exists_interiorBox_mem {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    ∃ m : ℕ, x ∈ Ioo (boxA m) (boxB m) ∧ t ∈ Ioo (boxT1 m) ((m : ℝ) + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (1 / x) (1 / (1 - x))) (max (1 / t) t))
  have hm1 : 1 / x < (m : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hm
  have hm2 : 1 / (1 - x) < (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm
  have hm3 : 1 / t < (m : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm
  have hm4 : t < (m : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  refine ⟨m, ⟨?_, ?_⟩, ⟨?_, by linarith⟩⟩
  · unfold boxA
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hx.1).mp hm1
    nlinarith [hx.1]
  · unfold boxB
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h1 := (div_lt_iff₀ h1x).mp hm2
    have hlt : 1 / ((m : ℝ) + 3) < 1 - x := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · unfold boxT1
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ ht).mp hm3
    nlinarith

private noncomputable def tClamp (m : ℕ) (t : ℝ) : Icc (0 : ℝ) (horizonNN m) :=
  ⟨max 0 (min ((m : ℝ) + 1) t), le_max_left _ _,
    max_le (by rw [coe_horizonNN]; positivity) (min_le_left _ _)⟩

private theorem tClamp_coe_of_mem {m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ((m : ℝ) + 1)) :
    (tClamp m t : ℝ) = t := by
  simp [tClamp, min_eq_right ht.2, max_eq_right ht.1]

private theorem continuous_tClamp (m : ℕ) : Continuous (tClamp m) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private noncomputable def vTuple {α L₀ k γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (M₀ : ℝ) (m n : ℕ) : Fin 4 → ℝ × ℝ → ℝ := fun i p ↦
  let sol := regSolOn hα0 hα1 hL₀ hk hγ (epsSeq_mem n).1 M₀ (horizonNN_pos m)
  let q : slab (E := EuclideanSpace ℝ (Fin 1)) 0 (horizonNN m) :=
    slabMk (e1OfReal p.1) (tClamp m p.2)
  match i with
  | ⟨0, _⟩ => sol q
  | ⟨1, _⟩ => ParabolicC2HolderSpace.spatialFDerivL sol q (e1OfReal 1)
  | ⟨2, _⟩ => ParabolicC2HolderSpace.spatialSecondFDerivL sol q (e1OfReal 1) (e1OfReal 1)
  | ⟨3, _⟩ => ParabolicC2HolderSpace.timeDerivL sol q

private theorem continuousOn_vTuple {α L₀ k γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (M₀ : ℝ) (m n : ℕ) (i : Fin 4) :
    ContinuousOn (vTuple hα0 hα1 hL₀ hk hγ M₀ m n i) (interiorBox m) := by
  let sol := regSolOn hα0 hα1 hL₀ hk hγ (epsSeq_mem n).1 M₀ (horizonNN_pos m)
  have he1 : Continuous e1OfReal := by
    convert e1LinearIsometryEquiv.symm.continuous
    exact funext fun x ↦ (e1LinearIsometryEquiv_symm_apply x).symm
  have hmap : Continuous (fun p : ℝ × ℝ ↦
      slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal p.1) (tClamp m p.2)) :=
    (continuous_slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ))).comp
      ((he1.comp continuous_fst).prodMk ((continuous_tClamp m).comp continuous_snd))
  fin_cases i
  · exact ((ParabolicC2HolderSpace.valueL sol).continuous.comp hmap).continuousOn
  · exact ((((ContinuousLinearMap.apply ℝ ℝ (e1OfReal 1)).continuous).comp
      (ParabolicC2HolderSpace.spatialFDerivL sol).continuous).comp hmap).continuousOn
  · exact ((((ContinuousLinearMap.apply ℝ ℝ (e1OfReal 1)).continuous).comp
      (((ContinuousLinearMap.apply ℝ _ (e1OfReal 1)).continuous).comp
        (ParabolicC2HolderSpace.spatialSecondFDerivL sol).continuous)).comp hmap).continuousOn
  · exact ((ParabolicC2HolderSpace.timeDerivL sol).continuous.comp hmap).continuousOn

private theorem slab_dist_le_prod {m : ℕ} {p q : ℝ × ℝ}
    (hp : p ∈ interiorBox m) (hq : q ∈ interiorBox m) :
    dist (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal p.1) (tClamp m p.2))
      (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal q.1) (tClamp m q.2)) ≤
      dist p q + Real.sqrt (dist p q) := by
  have hp0 : p.2 ∈ Icc (0 : ℝ) ((m : ℝ) + 1) :=
    ⟨(interiorBox_params m).2.2.2.1.le.trans hp.2.1, hp.2.2⟩
  have hq0 : q.2 ∈ Icc (0 : ℝ) ((m : ℝ) + 1) :=
    ⟨(interiorBox_params m).2.2.2.1.le.trans hq.2.1, hq.2.2⟩
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, space_slabMk,
    time_slabMk, time_slabMk, dist_e1, e1OfReal_apply, e1OfReal_apply,
    tClamp_coe_of_mem hp0, tClamp_coe_of_mem hq0]
  have hx : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  have ht : |p.2 - q.2| ≤ dist p q := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_right _ _
  exact add_le_add hx (Real.sqrt_le_sqrt ht)

/-! ### Part 2: Continuity of `gaugeFactor` and Its `C^{2,1}` Partial Derivatives -/

private theorem continuousOn_gaugeFactor_c21 {α L₀ k γ ε a b t₁ T : ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (ha : 0 < a) (ht₁ : 0 ≤ t₁) :
    let K := Icc a b ×ˢ Icc t₁ T
    ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactor α L₀ k γ ε p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactorDx α L₀ k γ ε p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactorDxx α L₀ k γ ε p.1 p.2) K ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactorDt α L₀ k γ ε p.1 p.2) K := by
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc t₁ T
  have h2α_pos : 0 ≤ 2 - α := by linarith
  have h2α_ne : (2 : ℝ) - α ≠ 0 := by linarith
  have h1kt_pos : ∀ p ∈ K, 0 < 1 + k * p.2 := fun p hp ↦ by
    have : 0 ≤ k * p.2 := mul_nonneg hk.le (ht₁.trans hp.2.1)
    linarith
  have hl_pos : ∀ p ∈ K, 0 < movingBoundary L₀ k γ p.2 := fun p hp ↦
    movingBoundary_pos hL₀ hk (ht₁.trans hp.2.1)
  have hp_pos : ∀ p ∈ K, 0 < movingBoundary L₀ k γ p.2 ^ (α - 2) := fun p hp ↦
    rpow_pos_of_pos (hl_pos p hp) _
  have hS_pos : ∀ p ∈ K, 0 < p.1 ^ 2 + (ε / movingBoundary L₀ k γ p.2) ^ 2 := fun p hp ↦ by
    have hx : 0 < p.1 := ha.trans_le hp.1.1
    positivity
  have h1kt_c : ContinuousOn (fun p : ℝ × ℝ ↦ 1 + k * p.2) K := by fun_prop
  have hl_c : ContinuousOn (fun p : ℝ × ℝ ↦ movingBoundary L₀ k γ p.2) K :=
    continuousOn_const.mul (h1kt_c.rpow_const fun p hp ↦ Or.inl (h1kt_pos p hp).ne')
  have hp_c : ContinuousOn (fun p : ℝ × ℝ ↦ movingBoundary L₀ k γ p.2 ^ (α - 2)) K :=
    hl_c.rpow_const fun p hp ↦ Or.inl (hl_pos p hp).ne'
  have hq_c : ContinuousOn (fun p : ℝ × ℝ ↦ k * γ / (1 + k * p.2)) K :=
    continuousOn_const.div h1kt_c fun p hp ↦ (h1kt_pos p hp).ne'
  have hr_c : ContinuousOn (fun p : ℝ × ℝ ↦ ε / movingBoundary L₀ k γ p.2) K :=
    continuousOn_const.div hl_c fun p hp ↦ (hl_pos p hp).ne'
  have hS_c : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 + (ε / movingBoundary L₀ k γ p.2) ^ 2) K :=
    (continuous_fst.continuousOn.pow 2).add (hr_c.pow 2)
  have hSr_c : ContinuousOn (fun p : ℝ × ℝ ↦ (ε / movingBoundary L₀ k γ p.2) ^ (2 - α)) K :=
    (continuous_rpow_const h2α_pos).comp_continuousOn hr_c
  have hψ_c : ContinuousOn
      (fun p : ℝ × ℝ ↦
        k * γ / (1 + k * p.2) / (2 * (2 - α) * movingBoundary L₀ k γ p.2 ^ (α - 2))) K :=
    hq_c.div (continuousOn_const.mul hp_c) fun p hp ↦
      mul_ne_zero (mul_ne_zero two_ne_zero h2α_ne) (hp_pos p hp).ne'
  have hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactor α L₀ k γ ε p.1 p.2) K := by
    have h1 := hS_c.rpow_const (p := -α / 4) fun p hp ↦ Or.inl (hS_pos p hp).ne'
    have h2 := Real.continuous_exp.comp_continuousOn ((hψ_c.neg).mul ((hS_c.rpow_const
      (p := 1 - α / 2) fun p hp ↦ Or.inl (hS_pos p hp).ne').sub hSr_c))
    exact (h1.mul h2).congr fun _ _ ↦ by simp [gaugeFactor_apply]
  have hΦx_c : ContinuousOn
      (fun p : ℝ × ℝ ↦
        -α * p.1 / (2 * (p.1 ^ 2 + (ε / movingBoundary L₀ k γ p.2) ^ 2)) -
          (k * γ / (1 + k * p.2) / (2 * movingBoundary L₀ k γ p.2 ^ (α - 2))) * p.1 *
            (p.1 ^ 2 + (ε / movingBoundary L₀ k γ p.2) ^ 2) ^ (-α / 2)) K := by
    have ht1 := ((continuousOn_const (c := -α)).mul continuous_fst.continuousOn).div
      ((continuousOn_const (c := (2 : ℝ))).mul hS_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hS_pos p hp).ne'
    have ht2 := ((hq_c.div ((continuousOn_const (c := (2 : ℝ))).mul hp_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hp_pos p hp).ne').mul continuous_fst.continuousOn).mul
      (hS_c.rpow_const (p := -α / 2) fun p hp ↦ Or.inl (hS_pos p hp).ne')
    exact ht1.sub ht2
  have hgx_c : ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactorDx α L₀ k γ ε p.1 p.2) K :=
    (hΦx_c.mul hg_c).congr fun _ _ ↦ by simp [gaugeFactorDx_apply]
  have hgxx_c : ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactorDxx α L₀ k γ ε p.1 p.2) K := by
    have hΦxx1 := ((continuousOn_const (c := α)).mul
      ((continuous_fst.continuousOn.pow 2).sub (hr_c.pow 2))).div
      ((continuousOn_const (c := (2 : ℝ))).mul (hS_c.pow 2))
      fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hS_pos p hp).ne')
    have hΦxx2 := (hq_c.div ((continuousOn_const (c := (2 : ℝ))).mul hp_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hp_pos p hp).ne').mul
      ((hS_c.rpow_const (p := -α / 2) fun p hp ↦ Or.inl (hS_pos p hp).ne').sub
        (((continuousOn_const (c := α)).mul (continuous_fst.continuousOn.pow 2)).mul
          (hS_c.rpow_const (p := -α / 2 - 1) fun p hp ↦ Or.inl (hS_pos p hp).ne')))
    exact (((hΦxx1.sub hΦxx2).add (hΦx_c.pow 2)).mul hg_c).congr fun _ _ ↦ by
      simp [gaugeFactorDxx_apply]
  have hgt_c : ContinuousOn (fun p : ℝ × ℝ ↦ gaugeFactorDt α L₀ k γ ε p.1 p.2) K := by
    have hψ'_c := ((((continuousOn_const (c := 2 - α)).mul hq_c).sub
      ((continuousOn_const (c := k)).div h1kt_c fun p hp ↦ (h1kt_pos p hp).ne'))).mul hψ_c
    have h1 := (((continuousOn_const (c := α / 2)).mul hq_c).mul (hr_c.pow 2)).div hS_c
      fun p hp ↦ (hS_pos p hp).ne'
    have h2 := hψ'_c.mul ((hS_c.rpow_const (p := 1 - α / 2)
      fun p hp ↦ Or.inl (hS_pos p hp).ne').sub hSr_c)
    have h3 := ((hq_c.pow 2).div ((continuousOn_const (c := (2 : ℝ))).mul hp_c)
      fun p hp ↦ mul_ne_zero two_ne_zero (hp_pos p hp).ne').mul
      (((hr_c.pow 2).mul (hS_c.rpow_const (p := -α / 2)
        fun p hp ↦ Or.inl (hS_pos p hp).ne')).sub hSr_c)
    exact (((h1.sub h2).add h3).mul hg_c).congr fun _ _ ↦ by simp [gaugeFactorDt_apply]
  exact ⟨hg_c, hgx_c, hgxx_c, hgt_c⟩

/-! ### Part 3: Diagonal Subsequence Extraction -/

private theorem exists_diagonal_subseq_regSol {α L₀ k γ M₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ m : ℕ,
      (∃ U : ℝ × ℝ → ℝ, ContinuousOn U (globalBox m) ∧
        TendstoUniformlyOn
          (fun j p ↦ regCylSol hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀ p.1 p.2)
          U atTop (globalBox m)) ∧
      (∃ V : Fin 4 → ℝ × ℝ → ℝ, (∀ i, ContinuousOn (V i) (interiorBox m)) ∧
        ∀ i, TendstoUniformlyOn (fun j ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) i)
          (V i) atTop (interiorBox m)) := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun m σ ↦
    (∃ U : ℝ × ℝ → ℝ, ContinuousOn U (globalBox m) ∧
      TendstoUniformlyOn
        (fun j p ↦ regCylSol hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀ p.1 p.2)
        U atTop (globalBox m)) ∧
    (∃ V : Fin 4 → ℝ × ℝ → ℝ, (∀ i, ContinuousOn (V i) (interiorBox m)) ∧
      ∀ i, TendstoUniformlyOn (fun j ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) i)
        (V i) atTop (interiorBox m))
  obtain ⟨B, _, hbd⟩ := regSol_bounds_and_right_barrier hα0 hα1 hL₀ hk hγ hM₀
  refine exists_diagonal_subseq (P := P) ?_ ?_ ?_
  · intro m σ τ hτ ⟨⟨U, hUc, hUu⟩, ⟨V, hVc, hVu⟩⟩
    exact ⟨⟨U, hUc, tendstoUniformlyOn_comp_subseq hτ hUu⟩,
      ⟨V, hVc, fun i ↦ tendstoUniformlyOn_comp_subseq hτ (hVu i)⟩⟩
  · intro m σ k₀ ⟨⟨U, hUc, hUu⟩, ⟨V, hVc, hVu⟩⟩
    exact ⟨⟨U, hUc, tendstoUniformlyOn_of_shift k₀ hUu⟩,
      ⟨V, hVc, fun i ↦ tendstoUniformlyOn_of_shift k₀ (hVu i)⟩⟩
  · intro m σ _
    have hTm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨τ₁, U, hτ₁, hUc, hUu⟩ := exists_subseq_tendstoUniformlyOn_box
      (a := 0) (b := 1) (c := 0) (d := (m : ℝ) + 1)
      (f := fun j p ↦ regCylSol hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀ p.1 p.2)
      (fun j ↦ regCylSol_continuousOn hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀ hTm)
      ⟨B, fun j p hp ↦ by
        have hl : 0 < movingBoundary L₀ k γ p.2 := movingBoundary_pos hL₀ hk hp.2.1
        have hξ : movingBoundary L₀ k γ p.2 * p.1 ∈ Icc (0 : ℝ) (movingBoundary L₀ k γ p.2) :=
          ⟨mul_nonneg hl.le hp.1.1, mul_le_of_le_one_right hl.le hp.1.2⟩
        have h1 := hbd (epsSeq (σ j)) (epsSeq_mem (σ j)) p.2 hp.2.1 _ hξ
        have heq : regCylSol hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀ p.1 p.2 =
            regSol hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀
              (movingBoundary L₀ k γ p.2 * p.1) p.2 := by
          rw [regSol_apply, mul_div_cancel_left₀ _ hl.ne']
        rw [heq, abs_of_nonneg h1.1]
        exact h1.2.1⟩
      (fun η hη ↦ by
        obtain ⟨δ, hδ, heq⟩ := regCylSol_uniform_equicontinuous hα0 hα1 hL₀ hk hγ hM₀ hTm η hη
        exact ⟨δ, hδ, fun j p hp q hq hdist ↦
          heq (epsSeq (σ j)) (epsSeq_mem (σ j)) p hp q hq hdist⟩)
    obtain ⟨ha, hab, hb, ht₁, ht₁T⟩ := interiorBox_params m
    obtain ⟨C, hC, hInt⟩ := regSolOn_interior_equicontinuous hα0 hα1 hL₀ hk hγ hM₀
      (horizonNN_pos m) ha hab hb ht₁ ht₁T
    obtain ⟨τ₂, V, hτ₂, hVc, hVu⟩ := exists_subseq_tendstoUniformlyOn_box_tuple
      (m := 4) (a := boxA m) (b := boxB m) (c := boxT1 m) (d := (m : ℝ) + 1)
      (f := fun j ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m ((σ ∘ τ₁) j))
      (fun j i ↦ continuousOn_vTuple hα0 hα1 hL₀ hk hγ M₀ m ((σ ∘ τ₁) j) i)
      (fun i ↦ ⟨C, fun j p hp ↦ by
        have hp0 : p.2 ∈ Icc (0 : ℝ) ((m : ℝ) + 1) := ⟨ht₁.le.trans hp.2.1, hp.2.2⟩
        have hq := (hInt (epsSeq ((σ ∘ τ₁) j)) (epsSeq_mem ((σ ∘ τ₁) j))).1
          (slabMk (e1OfReal p.1) (tClamp m p.2))
          (by rw [space_slabMk, e1OfReal_apply]; exact hp.1)
          (by rw [time_slabMk, tClamp_coe_of_mem hp0, coe_horizonNN]; exact hp.2)
        fin_cases i
        · exact hq.1
        · exact hq.2.1
        · exact hq.2.2.1
        · exact hq.2.2.2⟩)
      (fun i η hη ↦ by
        let r : ℝ := (η / (C + 1)) ^ 2
        have hr : 0 < r := sq_pos_of_pos (div_pos hη (by linarith))
        let δ : ℝ := min (r / 2) ((r / 2) ^ 2)
        refine ⟨δ, lt_min (half_pos hr) (sq_pos_of_pos (half_pos hr)), fun j p hp q hq hdist ↦ ?_⟩
        have hp0 : p.2 ∈ Icc (0 : ℝ) ((m : ℝ) + 1) := ⟨ht₁.le.trans hp.2.1, hp.2.2⟩
        have hq0 : q.2 ∈ Icc (0 : ℝ) ((m : ℝ) + 1) := ⟨ht₁.le.trans hq.2.1, hq.2.2⟩
        have hhold := (hInt (epsSeq ((σ ∘ τ₁) j)) (epsSeq_mem ((σ ∘ τ₁) j))).2
          (slabMk (e1OfReal p.1) (tClamp m p.2)) (slabMk (e1OfReal q.1) (tClamp m q.2))
          (by rw [space_slabMk, e1OfReal_apply]; exact hp.1)
          (by rw [time_slabMk, tClamp_coe_of_mem hp0, coe_horizonNN]; exact hp.2)
          (by rw [space_slabMk, e1OfReal_apply]; exact hq.1)
          (by rw [time_slabMk, tClamp_coe_of_mem hq0, coe_horizonNN]; exact hq.2)
        have hslab_lt :
            dist (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal p.1) (tClamp m p.2))
              (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal q.1) (tClamp m q.2)) <
              r := by
          have h1 : dist p q < r / 2 := hdist.trans_le (min_le_left _ _)
          have h2 : Real.sqrt (dist p q) < r / 2 := by
            rw [Real.sqrt_lt' (half_pos hr)]
            exact hdist.trans_le (min_le_right _ _)
          linarith [slab_dist_le_prod hp hq]
        have hrpow_lt :
            (dist (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal p.1) (tClamp m p.2))
              (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal q.1) (tClamp m q.2))) ^
                (1 / 2 : ℝ) < η / (C + 1) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (div_pos hη (by linarith))]
          exact hslab_lt
        have hmul_lt :
            C * (dist (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal p.1) (tClamp m p.2))
              (slabMk (a := (0 : ℝ)) (b := (horizonNN m : ℝ)) (e1OfReal q.1) (tClamp m q.2))) ^
                (1 / 2 : ℝ) < η := by
          calc
            C * _ ≤ (C + 1) * _ :=
              mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg dist_nonneg _)
            _ < (C + 1) * (η / (C + 1)) := mul_lt_mul_of_pos_left hrpow_lt (by linarith)
            _ = η := mul_div_cancel₀ η (by linarith)
        fin_cases i
        · exact hhold.1.trans_lt hmul_lt
        · exact hhold.2.1.trans_lt hmul_lt
        · exact hhold.2.2.1.trans_lt hmul_lt
        · exact hhold.2.2.2.trans_lt hmul_lt)
    refine ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, ?_, ?_⟩
    · exact ⟨U, hUc, tendstoUniformlyOn_comp_subseq hτ₂ hUu⟩
    · exact ⟨V, hVc, hVu⟩

/-! ### Part 4: Interior `C^{2,1}` Convergence and Chain-Rule Pullback -/

private theorem hasDerivAt_vTuple {α L₀ k γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (hk : 0 < k) (hγ : 0 < γ) (M₀ : ℝ) (m n : ℕ)
    {x t : ℝ} (ht : t ∈ Ioo (boxT1 m) ((m : ℝ) + 1)) :
    HasDerivAt (fun ξ ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m n 0 (ξ, t))
      (vTuple hα0 hα1 hL₀ hk hγ M₀ m n 1 (x, t)) x ∧
    HasDerivAt (fun ξ ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m n 1 (ξ, t))
      (vTuple hα0 hα1 hL₀ hk hγ M₀ m n 2 (x, t)) x ∧
    HasDerivAt (fun s ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m n 0 (x, s))
      (vTuple hα0 hα1 hL₀ hk hγ M₀ m n 3 (x, t)) t := by
  let sol := regSolOn hα0 hα1 hL₀ hk hγ (epsSeq_mem n).1 M₀ (horizonNN_pos m)
  have ht0 : 0 < t := (interiorBox_params m).2.2.2.1.trans ht.1
  have ht_icc : t ∈ Icc (0 : ℝ) ((m : ℝ) + 1) := ⟨ht0.le, ht.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · have hraw := hasDerivAt_comp_e1OfReal (sol.hasSpatialFDerivAt (tClamp m t) (e1OfReal x))
    rw [← e1OfReal_one_eq_single] at hraw
    exact hraw
  · have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (e1OfReal 1)).hasFDerivAt).comp (e1OfReal x)
      (sol.hasSpatialSecondFDerivAt (tClamp m t) (e1OfReal x))
    have hraw := hasDerivAt_comp_e1OfReal hcomp
    rw [← e1OfReal_one_eq_single] at hraw
    exact hraw
  · have htd := (sol.hasTimeDerivWithinAt (e1OfReal x) (tClamp m t)).hasDerivAt
      (Icc_mem_nhds (by simpa [tClamp_coe_of_mem ht_icc] using ht0)
        (by simpa [tClamp_coe_of_mem ht_icc, coe_horizonNN] using ht.2))
    rw [tClamp_coe_of_mem ht_icc] at htd
    have hev : (fun s ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m n 0 (x, s)) =ᶠ[𝓝 t]
        ParabolicC2HolderSpace.timeExtension (horizonNN_pos m).le sol (e1OfReal x) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
      have hs_icc : s ∈ Icc (0 : ℝ) ((m : ℝ) + 1) :=
        ⟨(interiorBox_params m).2.2.2.1.le.trans hs.1.le, hs.2.le⟩
      have h1 := (ParabolicC2HolderSpace.timeExtension_of_mem (horizonNN_pos m).le sol
        (e1OfReal x) (tClamp m s)).symm
      simpa [vTuple, sol, tClamp_coe_of_mem hs_icc] using h1
    exact htd.congr_of_eventuallyEq hev

private theorem interior_c21_convergence {α L₀ k γ M₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (m : ℕ)
    {u : ℝ → ℝ → ℝ}
    (hu_eq : ∀ p ∈ interiorBox m,
      Tendsto (fun j ↦ regCylSol hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀ p.1 p.2)
        atTop (𝓝 (u p.1 p.2)))
    {V : Fin 4 → ℝ × ℝ → ℝ} (hVc : ∀ i, ContinuousOn (V i) (interiorBox m))
    (hVu : ∀ i, TendstoUniformlyOn (fun j ↦ vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) i)
      (V i) atTop (interiorBox m)) :
    let uSeq : ℕ → ℝ → ℝ → ℝ := fun j ↦ regCylSol hα0 hα1 hL₀ hk hγ (epsSeq_mem (σ j)).1 M₀
    ∀ x ∈ Ioo (boxA m) (boxB m), ∀ t ∈ Ioo (boxT1 m) ((m : ℝ) + 1),
      ContDiffAt ℝ 2 (fun ξ ↦ u ξ t) x ∧
      DifferentiableAt ℝ (Function.uncurry u) (x, t) ∧
      (∀ j, ContDiffAt ℝ 2 (fun ξ ↦ uSeq j ξ t) x ∧
        DifferentiableAt ℝ (Function.uncurry (uSeq j)) (x, t)) ∧
      Tendsto (fun j ↦ deriv (fun ξ ↦ uSeq j ξ t) x) atTop (𝓝 (deriv (fun ξ ↦ u ξ t) x)) ∧
      Tendsto (fun j ↦ deriv (fun ξ ↦ deriv (fun ζ ↦ uSeq j ζ t) ξ) x) atTop
        (𝓝 (deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x)) ∧
      Tendsto (fun j ↦ deriv (fun s ↦ uSeq j x s) t) atTop (𝓝 (deriv (fun s ↦ u x s) t)) := by
  intro uSeq
  obtain ⟨ha, _, hb, ht₁, _⟩ := interiorBox_params m
  set K : Set (ℝ × ℝ) := interiorBox m
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let ε : ℕ → ℝ := fun j ↦ epsSeq (σ j)
  have hε_mem : ∀ j, ε j ∈ Ioc (0 : ℝ) 1 := fun j ↦ epsSeq_mem (σ j)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_epsSeq.comp hσ.tendsto_atTop
  obtain ⟨hg_unif, hgx_unif, hgxx_unif, hgt_unif⟩ := gaugeFactor_c21_tendstoUniformlyOn
    (α := α) (L₀ := L₀) (k := k) (γ := γ) (a := boxA m) (b := boxB m) (t₁ := boxT1 m)
    (T := (m : ℝ) + 1) hα1 hL₀ hk ha ht₁.le hε_mem hε_lim
  obtain ⟨hg0_c, hgx0_c, hgxx0_c, hgt0_c⟩ := continuousOn_gaugeFactor_c21
    (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := 0) (a := boxA m) (b := boxB m)
    (t₁ := boxT1 m) (T := (m : ℝ) + 1) hα1 hL₀ hk ha ht₁.le
  let u0 : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    gaugeFactor α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 0 p
  let u1 : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    gaugeFactorDx α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 0 p +
    gaugeFactor α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 1 p
  let u2 : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    gaugeFactorDxx α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 0 p +
    2 * (gaugeFactorDx α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 1 p) +
    gaugeFactor α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 2 p
  let ut : ℕ → ℝ × ℝ → ℝ := fun j p ↦
    gaugeFactorDt α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 0 p +
    gaugeFactor α L₀ k γ (ε j) p.1 p.2 * vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 3 p
  let U0 : ℝ × ℝ → ℝ := fun p ↦ gaugeFactor α L₀ k γ 0 p.1 p.2 * V 0 p
  let U1 : ℝ × ℝ → ℝ := fun p ↦
    gaugeFactorDx α L₀ k γ 0 p.1 p.2 * V 0 p + gaugeFactor α L₀ k γ 0 p.1 p.2 * V 1 p
  let U2 : ℝ × ℝ → ℝ := fun p ↦
    gaugeFactorDxx α L₀ k γ 0 p.1 p.2 * V 0 p +
    2 * (gaugeFactorDx α L₀ k γ 0 p.1 p.2 * V 1 p) +
    gaugeFactor α L₀ k γ 0 p.1 p.2 * V 2 p
  let Ut : ℝ × ℝ → ℝ := fun p ↦
    gaugeFactorDt α L₀ k γ 0 p.1 p.2 * V 0 p + gaugeFactor α L₀ k γ 0 p.1 p.2 * V 3 p
  have hg_unif' : TendstoUniformlyOn (fun j p ↦ gaugeFactor α L₀ k γ (ε j) p.1 p.2)
      (fun p ↦ gaugeFactor α L₀ k γ 0 p.1 p.2) atTop K := by
    simp only [gaugeFactorZero_apply] at hg_unif
    exact hg_unif
  have hu0_unif : TendstoUniformlyOn u0 U0 atTop K :=
    tendstoUniformlyOn_mul_of_compact hK_comp hg0_c (hVc 0) hg_unif' (hVu 0)
  have hu1_unif : TendstoUniformlyOn u1 U1 atTop K :=
    tendstoUniformlyOn_add
      (tendstoUniformlyOn_mul_of_compact hK_comp hgx0_c (hVc 0) hgx_unif (hVu 0))
      (tendstoUniformlyOn_mul_of_compact hK_comp hg0_c (hVc 1) hg_unif' (hVu 1))
  have hu2_unif : TendstoUniformlyOn u2 U2 atTop K :=
    tendstoUniformlyOn_add
      (tendstoUniformlyOn_add
        (tendstoUniformlyOn_mul_of_compact hK_comp hgxx0_c (hVc 0) hgxx_unif (hVu 0))
        (tendstoUniformlyOn_const_mul 2
          (tendstoUniformlyOn_mul_of_compact hK_comp hgx0_c (hVc 1) hgx_unif (hVu 1))))
      (tendstoUniformlyOn_mul_of_compact hK_comp hg0_c (hVc 2) hg_unif' (hVu 2))
  have hut_unif : TendstoUniformlyOn ut Ut atTop K :=
    tendstoUniformlyOn_add
      (tendstoUniformlyOn_mul_of_compact hK_comp hgt0_c (hVc 0) hgt_unif (hVu 0))
      (tendstoUniformlyOn_mul_of_compact hK_comp hg0_c (hVc 3) hg_unif' (hVu 3))
  have hU1_c : ContinuousOn U1 K := (hgx0_c.mul (hVc 0)).add (hg0_c.mul (hVc 1))
  have hU2_c : ContinuousOn U2 K :=
    ((hgxx0_c.mul (hVc 0)).add (continuousOn_const.mul (hgx0_c.mul (hVc 1)))).add
      (hg0_c.mul (hVc 2))
  have hu0_eq_uSeq : ∀ j, ∀ p ∈ K, u0 j p = uSeq j p.1 p.2 := fun j p hp ↦ by
    have hp0 : p.2 ∈ Icc (0 : ℝ) (horizonNN m : ℝ) := by
      rw [coe_horizonNN]; exact ⟨ht₁.le.trans hp.2.1, hp.2.2⟩
    have h1 := regGaugeSol_eq_regSolOn hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀ (horizonNN_pos m)
      (x := p.1) hp0
    have hcl : (⟨p.2, hp0⟩ : Icc (0 : ℝ) (horizonNN m)) = tClamp m p.2 := by
      ext; exact (tClamp_coe_of_mem ⟨ht₁.le.trans hp.2.1, hp.2.2⟩).symm
    dsimp only [u0, uSeq, vTuple, ε]
    rw [regCylSol_apply, h1, hcl]
  have hU0_eq_u : ∀ p ∈ K, U0 p = u p.1 p.2 := fun p hp ↦ by
    have h1 : Tendsto (fun j ↦ u0 j p) atTop (𝓝 (U0 p)) := hu0_unif.tendsto_at hp
    have h2 : Tendsto (fun j ↦ u0 j p) atTop (𝓝 (u p.1 p.2)) :=
      (hu_eq p hp).congr fun j ↦ (hu0_eq_uSeq j p hp).symm
    exact tendsto_nhds_unique h1 h2
  have hderivs : ∀ j, ∀ x ∈ Ioo (boxA m) (boxB m), ∀ t ∈ Ioo (boxT1 m) ((m : ℝ) + 1),
      HasDerivAt (fun ξ ↦ u0 j (ξ, t)) (u1 j (x, t)) x ∧
      HasDerivAt (fun ξ ↦ u1 j (ξ, t)) (u2 j (x, t)) x ∧
      HasDerivAt (fun s ↦ u0 j (x, s)) (ut j (x, t)) t := fun j x _ t ht ↦ by
    have ht0 : 0 ≤ t := ht₁.le.trans ht.1.le
    obtain ⟨hv1, hv2, hvt⟩ := hasDerivAt_vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) ht
    have hgx := hasDerivAt_gaugeFactor_x (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε j)
      (x := x) (t := t) hα1 hL₀ hk (hε_mem j).1 ht0
    have hgxx := hasDerivAt_gaugeFactorDx_x (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε j)
      (x := x) (t := t) hα1 hL₀ hk (hε_mem j).1 ht0
    have hgt := hasDerivAt_gaugeFactor_t (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε j)
      (x := x) (t := t) hα1 hL₀ hk (hε_mem j).1 ht0
    refine ⟨hgx.mul hv1, ?_, hgt.mul hvt⟩
    convert (hgxx.mul hv1).add (hgx.mul hv2) using 1
    ring
  have hlim := c21_limit_on_box
    (fun j x hx t ht ↦ (hderivs j x hx t ht).1)
    (fun j x hx t ht ↦ (hderivs j x hx t ht).2.1)
    (fun j x hx t ht ↦ (hderivs j x hx t ht).2.2)
    hU1_c hU2_c hu0_unif hu1_unif hu2_unif hut_unif
  have hconst_c21 : ∀ j, ∀ x ∈ Ioo (boxA m) (boxB m), ∀ t ∈ Ioo (boxT1 m) ((m : ℝ) + 1),
      ContDiffAt ℝ 2 (fun ξ ↦ u0 j (ξ, t)) x ∧ DifferentiableAt ℝ (u0 j) (x, t) := by
    intro j
    obtain ⟨hgj_c, hgxj_c, hgxxj_c, _⟩ := continuousOn_gaugeFactor_c21
      (α := α) (L₀ := L₀) (k := k) (γ := γ) (ε := ε j) (a := boxA m) (b := boxB m)
      (t₁ := boxT1 m) (T := (m : ℝ) + 1) hα1 hL₀ hk ha ht₁.le
    have hu1j_c : ContinuousOn (u1 j) K :=
      (hgxj_c.mul (continuousOn_vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 0)).add
        (hgj_c.mul (continuousOn_vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 1))
    have hu2j_c : ContinuousOn (u2 j) K :=
      ((hgxxj_c.mul (continuousOn_vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 0)).add
        (continuousOn_const.mul
          (hgxj_c.mul (continuousOn_vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 1)))).add
        (hgj_c.mul (continuousOn_vTuple hα0 hα1 hL₀ hk hγ M₀ m (σ j) 2))
    have hc := c21_limit_on_box
      (fun _ x hx t ht ↦ (hderivs j x hx t ht).1)
      (fun _ x hx t ht ↦ (hderivs j x hx t ht).2.1)
      (fun _ x hx t ht ↦ (hderivs j x hx t ht).2.2)
      hu1j_c hu2j_c (tendstoUniformlyOn_const_seq (u0 j)) (tendstoUniformlyOn_const_seq (u1 j))
      (tendstoUniformlyOn_const_seq (u2 j)) (tendstoUniformlyOn_const_seq (ut j))
    exact fun x hx t ht ↦ ⟨(hc x hx t ht).2.2.1, (hc x hx t ht).2.2.2.2⟩
  intro x hx t ht
  have hp_mem : (x, t) ∈ K := ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self ht⟩
  have hu_nhds : Function.uncurry u =ᶠ[𝓝 (x, t)] U0 :=
    Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩) fun p hp ↦
      (hU0_eq_u p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).symm
  have hu_x_nhds : (fun ξ ↦ u ξ t) =ᶠ[𝓝 x] fun ξ ↦ U0 (ξ, t) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦
      (hU0_eq_u (ξ, t) ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩).symm
  have hu_t_nhds : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ U0 (x, s) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      (hU0_eq_u (x, s) ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hs⟩).symm
  have hU_pt := hlim x hx t ht
  have hux_eq : deriv (fun ξ ↦ u ξ t) x = U1 (x, t) := by
    rw [hu_x_nhds.deriv_eq, hU_pt.1.deriv]
  have huxx_eq : deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x = U2 (x, t) := by
    have hev : (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) =ᶠ[𝓝 x] fun ξ ↦ U1 (ξ, t) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦ ?_
      have hξ_eq : (fun ζ ↦ u ζ t) =ᶠ[𝓝 ξ] fun ζ ↦ U0 (ζ, t) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hξ.1 hξ.2) fun ζ hζ ↦
          (hU0_eq_u (ζ, t) ⟨Ioo_subset_Icc_self hζ, Ioo_subset_Icc_self ht⟩).symm
      dsimp only
      rw [hξ_eq.deriv_eq, (hlim ξ hξ t ht).1.deriv]
    rw [hev.deriv_eq, hU_pt.2.1.deriv]
  have hut_eq : deriv (fun s ↦ u x s) t = Ut (x, t) := by
    rw [hu_t_nhds.deriv_eq, hU_pt.2.2.2.1.deriv]
  have huSeq_x_eq : ∀ j, deriv (fun ξ ↦ uSeq j ξ t) x = u1 j (x, t) := fun j ↦ by
    have hev : (fun ξ ↦ uSeq j ξ t) =ᶠ[𝓝 x] fun ξ ↦ u0 j (ξ, t) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦
        (hu0_eq_uSeq j (ξ, t) ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩).symm
    rw [hev.deriv_eq, (hderivs j x hx t ht).1.deriv]
  have huSeq_xx_eq : ∀ j, deriv (fun ξ ↦ deriv (fun ζ ↦ uSeq j ζ t) ξ) x = u2 j (x, t) := fun j ↦ by
    have hev : (fun ξ ↦ deriv (fun ζ ↦ uSeq j ζ t) ξ) =ᶠ[𝓝 x] fun ξ ↦ u1 j (ξ, t) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦ ?_
      have hξ_eq : (fun ζ ↦ uSeq j ζ t) =ᶠ[𝓝 ξ] fun ζ ↦ u0 j (ζ, t) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hξ.1 hξ.2) fun ζ hζ ↦
          (hu0_eq_uSeq j (ζ, t) ⟨Ioo_subset_Icc_self hζ, Ioo_subset_Icc_self ht⟩).symm
      dsimp only
      rw [hξ_eq.deriv_eq, (hderivs j ξ hξ t ht).1.deriv]
    rw [hev.deriv_eq, (hderivs j x hx t ht).2.1.deriv]
  have huSeq_t_eq : ∀ j, deriv (fun s ↦ uSeq j x s) t = ut j (x, t) := fun j ↦ by
    have hev : (fun s ↦ uSeq j x s) =ᶠ[𝓝 t] fun s ↦ u0 j (x, s) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        (hu0_eq_uSeq j (x, s) ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hs⟩).symm
    rw [hev.deriv_eq, (hderivs j x hx t ht).2.2.deriv]
  refine ⟨hU_pt.2.2.1.congr_of_eventuallyEq hu_x_nhds,
    hU_pt.2.2.2.2.congr_of_eventuallyEq hu_nhds, fun j ↦ ?_, ?_, ?_, ?_⟩
  · have hxj : (fun ξ ↦ uSeq j ξ t) =ᶠ[𝓝 x] fun ξ ↦ u0 j (ξ, t) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun ξ hξ ↦
        (hu0_eq_uSeq j (ξ, t) ⟨Ioo_subset_Icc_self hξ, Ioo_subset_Icc_self ht⟩).symm
    have hpj : Function.uncurry (uSeq j) =ᶠ[𝓝 (x, t)] u0 j :=
      Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩) fun p hp ↦
        (hu0_eq_uSeq j p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).symm
    exact ⟨(hconst_c21 j x hx t ht).1.congr_of_eventuallyEq hxj,
      (hconst_c21 j x hx t ht).2.congr_of_eventuallyEq hpj⟩
  · rw [hux_eq]
    exact (hu1_unif.tendsto_at hp_mem).congr fun j ↦ (huSeq_x_eq j).symm
  · rw [huxx_eq]
    exact (hu2_unif.tendsto_at hp_mem).congr fun j ↦ (huSeq_xx_eq j).symm
  · rw [hut_eq]
    exact (hut_unif.tendsto_at hp_mem).congr fun j ↦ (huSeq_t_eq j).symm

private theorem hasDerivAt_comp_curve {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {φ' t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (φ t, t)) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ f (φ s) s)
      (φ' * deriv (fun ζ ↦ f ζ t) (φ t) + deriv (fun s ↦ f (φ t) s) t) t := by
  have mk : ∀ {g h : ℝ → ℝ} {g' h' u : ℝ}, HasDerivAt g g' u → HasDerivAt h h' u →
      HasDerivAt (fun s ↦ (g s, h s)) (g', h') u := fun hg hh ↦ by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hg.hasFDerivAt.prodMk hh.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro c
    ext <;> simp
  have hL := hf.hasFDerivAt
  have h1 : HasDerivAt (fun ζ ↦ f ζ t) (fderiv ℝ (Function.uncurry f) (φ t, t) (1, 0)) (φ t) := by
    simpa [Function.comp_def] using
      hL.comp_hasDerivAt (φ t) (mk (hasDerivAt_id (φ t)) (hasDerivAt_const (φ t) t))
  have h2 : HasDerivAt (fun s ↦ f (φ t) s) (fderiv ℝ (Function.uncurry f) (φ t, t) (0, 1)) t := by
    simpa [Function.comp_def] using
      hL.comp_hasDerivAt t (mk (hasDerivAt_const t (φ t)) (hasDerivAt_id t))
  have hlin : fderiv ℝ (Function.uncurry f) (φ t, t) (φ', 1) =
      φ' * deriv (fun ζ ↦ f ζ t) (φ t) + deriv (fun s ↦ f (φ t) s) t := by
    rw [show (φ', (1 : ℝ)) = φ' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, h1.deriv, h2.deriv]
  have hcomp : HasDerivAt (Function.uncurry f ∘ fun s ↦ (φ s, s))
      (fderiv ℝ (Function.uncurry f) (φ t, t) (φ', 1)) t :=
    hL.comp_hasDerivAt (f := fun s ↦ (φ s, s)) t (mk hφ (hasDerivAt_id t))
  simpa [Function.comp_def, hlin] using hcomp

private theorem pullback_derivs {L₀ k γ : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    {w : ℝ → ℝ → ℝ} {ξ t : ℝ} (ht : 0 < t)
    (hw_c2 : ContDiffAt ℝ 2 (fun z ↦ w z t) (ξ / movingBoundary L₀ k γ t))
    (hw_diff : DifferentiableAt ℝ (Function.uncurry w) (ξ / movingBoundary L₀ k γ t, t)) :
    let l := movingBoundary L₀ k γ
    let Y : ℝ → ℝ → ℝ := fun ζ s ↦ w (ζ / l s) s
    let x := ξ / l t
    ContDiffAt ℝ 2 (fun ζ ↦ Y ζ t) ξ ∧
    DifferentiableAt ℝ (fun s ↦ Y ξ s) t ∧
    deriv (fun ζ ↦ Y ζ t) ξ = (l t)⁻¹ * deriv (fun z ↦ w z t) x ∧
    deriv (fun ζ ↦ deriv (fun ζ' ↦ Y ζ' t) ζ) ξ =
      (l t)⁻¹ ^ 2 * deriv (fun z ↦ deriv (fun z' ↦ w z' t) z) x ∧
    deriv (fun s ↦ Y ξ s) t =
      -(ξ * deriv l t / l t ^ 2) * deriv (fun z ↦ w z t) x + deriv (fun s ↦ w x s) t := by
  intro l Y x
  have hl : 0 < l t := movingBoundary_pos hL₀ hk ht.le
  have hY_c2 : ContDiffAt ℝ 2 (fun ζ ↦ Y ζ t) ξ :=
    hw_c2.comp ξ ((contDiff_id.div_const (l t)).contDiffAt)
  have hlin : ∀ ζ : ℝ, HasDerivAt (fun ζ' : ℝ ↦ ζ' / l t) (l t)⁻¹ ζ := fun ζ ↦ by
    simpa [one_div] using (hasDerivAt_id ζ).div_const (l t)
  have hY1_at : ∀ {ζ : ℝ}, DifferentiableAt ℝ (fun z ↦ w z t) (ζ / l t) →
      deriv (fun ζ' ↦ Y ζ' t) ζ = (l t)⁻¹ * deriv (fun z ↦ w z t) (ζ / l t) := fun {ζ} hd ↦ by
    have hcomp := hd.hasDerivAt.comp ζ (hlin ζ)
    rw [show (fun ζ' ↦ Y ζ' t) = (fun z ↦ w z t) ∘ fun ζ' ↦ ζ' / l t from rfl, hcomp.deriv,
      mul_comm]
  have hY1 : deriv (fun ζ ↦ Y ζ t) ξ = (l t)⁻¹ * deriv (fun z ↦ w z t) x :=
    hY1_at (hw_c2.differentiableAt (by norm_num))
  have hY2 : deriv (fun ζ ↦ deriv (fun ζ' ↦ Y ζ' t) ζ) ξ =
      (l t)⁻¹ ^ 2 * deriv (fun z ↦ deriv (fun z' ↦ w z' t) z) x := by
    have hev_c2 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 (fun z' ↦ w z' t) z :=
      hw_c2.eventually (by decide)
    have hcont_div : ContinuousAt (fun ζ : ℝ ↦ ζ / l t) ξ := (hlin ξ).continuousAt
    have hev_d : (fun ζ ↦ deriv (fun ζ' ↦ Y ζ' t) ζ) =ᶠ[𝓝 ξ]
        fun ζ ↦ (l t)⁻¹ * deriv (fun z ↦ w z t) (ζ / l t) := by
      filter_upwards [hcont_div.eventually hev_c2] with ζ hζ
      exact hY1_at (hζ.differentiableAt (by norm_num))
    have hd1 : ContDiffAt ℝ 1 (fun z ↦ deriv (fun z' ↦ w z' t) z) x :=
      hw_c2.derivWithin (m := 1) (by norm_num)
    have hcomp := ((hd1.differentiableAt (by norm_num)).hasDerivAt.comp ξ (hlin ξ)).const_mul
      (l t)⁻¹
    dsimp only [Function.comp_def] at hcomp
    rw [hev_d.deriv_eq, hcomp.deriv]
    ring
  have hφ : HasDerivAt (fun s ↦ ξ / l s) (-(ξ * deriv l t / l t ^ 2)) t := by
    have hl' := (differentiableAt_movingBoundary (L₀ := L₀) (γ := γ) hk ht.le).hasDerivAt
    convert ((hl'.inv hl.ne').const_mul ξ) using 1
    · ext s; simp [l, div_eq_mul_inv]
    · ring
  have hYt := hasDerivAt_comp_curve (f := w) hw_diff hφ
  exact ⟨hY_c2, hYt.differentiableAt, hY1, hY2, hYt.deriv⟩

/-! ### Part 5: Unconditional Global Existence and Eigenmode-Dominating Corollary -/

/-- Unconditional global existence of a solution `IsSystemSolution α L₀ k γ y₀ y` for the
compatible limiting initial profile `limitInit α L₀ k γ M₀`, valid for all `0 ≤ α < 1`,
`0 < L₀`, `0 < k`, `0 < γ`, and `0 < M₀`, proved under standard Lean axioms. -/
theorem exists_systemSolution_limitInit {α L₀ k γ M₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hM₀ : 0 < M₀) :
    ∃ (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) (y : ℝ → ℝ → ℝ),
      (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] limitInit α L₀ k γ M₀ ∧
      IsSystemSolution α L₀ k γ y₀ y := by
  obtain ⟨σ, hσ, hP⟩ := exists_diagonal_subseq_regSol hα0 hα1 hL₀ hk hγ hM₀
  let l := movingBoundary L₀ k γ
  let ε : ℕ → ℝ := fun j ↦ epsSeq (σ j)
  have hε_mem : ∀ j, ε j ∈ Ioc (0 : ℝ) 1 := fun j ↦ epsSeq_mem (σ j)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_epsSeq.comp hσ.tendsto_atTop
  let uSeq : ℕ → ℝ → ℝ → ℝ := fun j ↦ regCylSol hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀
  let ySeq : ℕ → ℝ → ℝ → ℝ := fun j ↦ regSol hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀
  let u : ℝ → ℝ → ℝ := fun x t ↦ limUnder atTop fun j ↦ uSeq j x t
  let y : ℝ → ℝ → ℝ := fun ξ t ↦ u (ξ / l t) t
  have hu_box : ∀ m : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (globalBox m) ∧
      ∀ p ∈ globalBox m, Tendsto (fun j ↦ uSeq j p.1 p.2) atTop (𝓝 (u p.1 p.2)) := by
    intro m
    obtain ⟨U, hUc, hUu⟩ := (hP m).1
    have heq : ∀ p ∈ globalBox m, u p.1 p.2 = U p := fun p hp ↦
      (hUu.tendsto_at hp).limUnder_eq
    exact ⟨hUc.congr heq, fun p hp ↦ by rw [heq p hp]; exact hUu.tendsto_at hp⟩
  have hu_pt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      Tendsto (fun j ↦ uSeq j x t) atTop (𝓝 (u x t)) := by
    intro x hx t ht
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact (hu_box m).2 (x, t) ⟨hx, ht, by linarith⟩
  have hy_pt : ∀ t ≥ 0, ∀ ξ ∈ Icc (0 : ℝ) (l t),
      Tendsto (fun j ↦ ySeq j ξ t) atTop (𝓝 (y ξ t)) := by
    intro t ht ξ hξ
    have hl : 0 < l t := movingBoundary_pos hL₀ hk ht
    exact (hu_pt (ξ / l t) ⟨div_nonneg hξ.1 hl.le, (div_le_one hl).2 hξ.2⟩ t ht).congr
      fun j ↦ (regSol_apply hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀ ξ t).symm
  have hy_cont : ∀ T > 0, ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      (closedNonCylindricalDomain l T) := by
    intro T _
    obtain ⟨m, hm⟩ := exists_nat_gt T
    have hl_c : ContinuousOn l (Ici 0) :=
      fun _ ht ↦ (differentiableAt_movingBoundary hk ht).continuousAt.continuousWithinAt
    have hmap_c : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 / l p.2, p.2))
        (closedNonCylindricalDomain l T) :=
      (continuous_fst.continuousOn.div
        (hl_c.comp continuous_snd.continuousOn
          fun (_ : ℝ × ℝ) (hp : _ ∈ closedNonCylindricalDomain l T) ↦ hp.1.1)
        fun (_ : ℝ × ℝ) (hp : _ ∈ closedNonCylindricalDomain l T) ↦
          (movingBoundary_pos hL₀ hk hp.1.1).ne').prodMk continuous_snd.continuousOn
    have hmap_mem : MapsTo (fun p : ℝ × ℝ ↦ (p.1 / l p.2, p.2))
        (closedNonCylindricalDomain l T) (globalBox m) := fun p hp ↦ by
      have hl : 0 < l p.2 := movingBoundary_pos hL₀ hk hp.1.1
      exact ⟨⟨div_nonneg hp.2.1 hl.le, (div_le_one hl).2 hp.2.2⟩, hp.1.1, by linarith [hp.1.2]⟩
    exact (hu_box m).1.comp hmap_c hmap_mem
  have hy_lat : ∀ t > 0, y 0 t = 0 ∧ y (l t) t = 0 := by
    intro t ht
    have hl : 0 < l t := movingBoundary_pos hL₀ hk ht.le
    refine ⟨?_, ?_⟩
    · have h1 := hy_pt t ht.le 0 ⟨le_rfl, hl.le⟩
      have h2 : Tendsto (fun j ↦ ySeq j 0 t) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun j ↦
          (regSol_zero_left hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀ ht.le).symm
      exact tendsto_nhds_unique h1 h2
    · have h1 := hy_pt t ht.le (l t) ⟨hl.le, le_rfl⟩
      have h2 : Tendsto (fun j ↦ ySeq j (l t) t) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun j ↦
          (regSol_right hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀ ht.le).symm
      exact tendsto_nhds_unique h1 h2
  have hy_init : ∀ ξ ∈ Icc (0 : ℝ) L₀, y ξ 0 = limitInit α L₀ k γ M₀ ξ := by
    intro ξ hξ
    have h1 := hy_pt 0 le_rfl ξ (by simpa [l, movingBoundary_zero] using hξ)
    have h2 : Tendsto (fun j ↦ ySeq j ξ 0) atTop (𝓝 (limitInit α L₀ k γ M₀ ξ)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨δ, hδ, hclose⟩ := regInit_tendsto_limitInit_uniform (M₀ := M₀) hα0 hα1 hL₀ hk hγ η hη
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε_lim) δ hδ
      refine ⟨N, fun j hj ↦ ?_⟩
      have hεj : ε j ∈ Ioo (0 : ℝ) δ := by
        have hlt := hN j hj
        rw [Real.dist_eq, sub_zero, abs_of_pos (hε_mem j).1] at hlt
        exact ⟨(hε_mem j).1, hlt⟩
      rw [Real.dist_eq]
      dsimp only [ySeq]
      rw [regSol_init hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀ hξ]
      exact hclose (ε j) hεj ξ hξ
    exact tendsto_nhds_unique h1 h2
  have hy_interior : ∀ p ∈ nonCylindricalRegion l,
      ContDiffAt ℝ 2 (fun ζ ↦ y ζ p.2) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ y p.1 s) p.2 ∧
      Tendsto (fun j ↦ deriv (fun ζ ↦ ySeq j ζ p.2) p.1) atTop
        (𝓝 (deriv (fun ζ ↦ y ζ p.2) p.1)) ∧
      Tendsto (fun j ↦ deriv (fun ζ ↦ deriv (fun ζ' ↦ ySeq j ζ' p.2) ζ) p.1) atTop
        (𝓝 (deriv (fun ζ ↦ deriv (fun ζ' ↦ y ζ' p.2) ζ) p.1)) ∧
      Tendsto (fun j ↦ deriv (fun s ↦ ySeq j p.1 s) p.2) atTop
        (𝓝 (deriv (fun s ↦ y p.1 s) p.2)) := by
    intro p hp
    have hl : 0 < l p.2 := movingBoundary_pos hL₀ hk hp.1.le
    set x := p.1 / l p.2
    have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hp.2.1 hl, (div_lt_one hl).mpr hp.2.2⟩
    obtain ⟨m, hxm, htm⟩ := exists_interiorBox_mem hx hp.1
    obtain ⟨V, hVc, hVu⟩ := (hP m).2
    have hu_in : ∀ q ∈ interiorBox m, Tendsto (fun j ↦ uSeq j q.1 q.2) atTop (𝓝 (u q.1 q.2)) :=
      fun q hq ↦ by
        obtain ⟨ha, _, hb, ht₁, _⟩ := interiorBox_params m
        exact (hu_box m).2 q ⟨⟨ha.le.trans hq.1.1, hq.1.2.trans hb.le⟩,
          ⟨ht₁.le.trans hq.2.1, hq.2.2⟩⟩
    obtain ⟨hu_c2, hu_diff, huSeq_reg, hux_lim, huxx_lim, hut_lim⟩ :=
      interior_c21_convergence hα0 hα1 hL₀ hk hγ hσ m hu_in hVc hVu x hxm p.2 htm
    obtain ⟨hy_c2, hy_dt, hy_dx, hy_dxx, hy_dt_eq⟩ :=
      pullback_derivs (L₀ := L₀) (k := k) (γ := γ) hL₀ hk hp.1 hu_c2 hu_diff
    have hySeq_pb : ∀ j,
        deriv (fun ζ ↦ ySeq j ζ p.2) p.1 = (l p.2)⁻¹ * deriv (fun z ↦ uSeq j z p.2) x ∧
        deriv (fun ζ ↦ deriv (fun ζ' ↦ ySeq j ζ' p.2) ζ) p.1 =
          (l p.2)⁻¹ ^ 2 * deriv (fun z ↦ deriv (fun z' ↦ uSeq j z' p.2) z) x ∧
        deriv (fun s ↦ ySeq j p.1 s) p.2 =
          -(p.1 * deriv l p.2 / l p.2 ^ 2) * deriv (fun z ↦ uSeq j z p.2) x +
            deriv (fun s ↦ uSeq j x s) p.2 := fun j ↦ by
      have hpb := pullback_derivs (L₀ := L₀) (k := k) (γ := γ) hL₀ hk hp.1
        (huSeq_reg j).1 (huSeq_reg j).2
      have hyeq : ∀ ζ s, ySeq j ζ s = uSeq j (ζ / l s) s :=
        fun ζ s ↦ regSol_apply hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀ ζ s
      exact ⟨by simpa only [hyeq] using hpb.2.2.1, by simpa only [hyeq] using hpb.2.2.2.1,
        by simpa only [hyeq] using hpb.2.2.2.2⟩
    refine ⟨hy_c2, hy_dt, ?_, ?_, ?_⟩
    · rw [hy_dx]
      exact (hux_lim.const_mul (l p.2)⁻¹).congr fun j ↦ (hySeq_pb j).1.symm
    · rw [hy_dxx]
      exact (huxx_lim.const_mul ((l p.2)⁻¹ ^ 2)).congr fun j ↦ (hySeq_pb j).2.1.symm
    · rw [hy_dt_eq]
      exact ((hux_lim.const_mul (-(p.1 * deriv l p.2 / l p.2 ^ 2))).add hut_lim).congr
        fun j ↦ (hySeq_pb j).2.2.symm
  have hregDiff_lim : ∀ {ξ : ℝ}, 0 < ξ →
      Tendsto (fun j ↦ regDiff α (ε j) ξ) atTop (𝓝 (ξ ^ α)) ∧
      Tendsto (fun j ↦ deriv (regDiff α (ε j)) ξ) atTop (𝓝 (α * ξ ^ (α - 1))) := by
    intro ξ hξ
    have hsq : Tendsto (fun j ↦ ξ ^ 2 + (ε j) ^ 2) atTop (𝓝 (ξ ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε_lim.pow 2)
    have hpow1 : (ξ ^ 2) ^ (α / 2) = ξ ^ α := by
      rw [show ξ ^ (2 : ℕ) = ξ ^ (2 : ℝ) by norm_cast, ← rpow_mul hξ.le]
      ring_nf
    have hpow2 : ξ * (ξ ^ 2) ^ (α / 2 - 1) = ξ ^ (α - 1) := by
      have h1 : (ξ ^ 2) ^ (α / 2 - 1) = ξ ^ (α - 2) := by
        rw [show ξ ^ (2 : ℕ) = ξ ^ (2 : ℝ) by norm_cast, ← rpow_mul hξ.le]
        ring_nf
      calc
        ξ * (ξ ^ 2) ^ (α / 2 - 1) = ξ ^ (1 : ℝ) * ξ ^ (α - 2) := by rw [rpow_one, h1]
        _ = ξ ^ (1 + (α - 2)) := (rpow_add hξ 1 (α - 2)).symm
        _ = ξ ^ (α - 1) := by ring_nf
    refine ⟨?_, ?_⟩
    · have h1 := (continuousAt_rpow_const (ξ ^ 2) (α / 2)
        (Or.inl (sq_pos_of_pos hξ).ne')).tendsto.comp hsq
      rw [hpow1] at h1
      exact h1.congr fun j ↦ by simp [regDiff_apply]
    · have h1 := ((continuousAt_rpow_const (ξ ^ 2) (α / 2 - 1)
        (Or.inl (sq_pos_of_pos hξ).ne')).tendsto.comp hsq).const_mul (α * ξ)
      have h2 : α * ξ * (ξ ^ 2) ^ (α / 2 - 1) = α * ξ ^ (α - 1) := by
        rw [mul_assoc, hpow2]
      rw [h2] at h1
      exact h1.congr fun j ↦ (deriv_regDiff (hε_mem j).1 ξ).symm
  have hy_pde : ∀ p ∈ nonCylindricalRegion l,
      ContDiffAt ℝ 2 (fun ξ ↦ y ξ p.2) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ y p.1 s) p.2 ∧
      DifferentiableAt ℝ (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ p.2) ξ) p.1 ∧
      deriv (fun s ↦ y p.1 s) p.2 -
        deriv (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ p.2) ξ) p.1 = 0 := by
    intro p hp
    obtain ⟨hy_c2, hy_dt, hyx_lim, hyxx_lim, hyt_lim⟩ := hy_interior p hp
    have hξ : 0 < p.1 := hp.2.1
    have hpow_d : HasDerivAt (fun ξ : ℝ ↦ ξ ^ α) (α * p.1 ^ (α - 1)) p.1 := by
      simpa using (hasDerivAt_id p.1).rpow_const (p := α) (Or.inl hξ.ne')
    have hy'_d : DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ y ζ p.2) ξ) p.1 :=
      (hy_c2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hflux_d : HasDerivAt (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ p.2) ξ)
        (α * p.1 ^ (α - 1) * deriv (fun ζ ↦ y ζ p.2) p.1 +
          p.1 ^ α * deriv (fun ξ ↦ deriv (fun ζ ↦ y ζ p.2) ξ) p.1) p.1 :=
      hpow_d.mul hy'_d.hasDerivAt
    have hseq_eq : ∀ j,
        deriv (fun s ↦ ySeq j p.1 s) p.2 -
          (deriv (regDiff α (ε j)) p.1 * deriv (fun ζ ↦ ySeq j ζ p.2) p.1 +
            regDiff α (ε j) p.1 * deriv (fun ξ ↦ deriv (fun ζ ↦ ySeq j ζ p.2) ξ) p.1) = 0 := by
      intro j
      have hpj := regSol_pde hα0 hα1 hL₀ hk hγ (hε_mem j).1 M₀ hp
      have hyj'_d : DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ ySeq j ζ p.2) ξ) p.1 :=
        (hpj.1.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hprod := (hasDerivAt_regDiff (α := α) (hε_mem j).1 p.1).mul hyj'_d.hasDerivAt
      rw [← deriv_regDiff (α := α) (hε_mem j).1 p.1] at hprod
      rw [← hprod.deriv]
      exact hpj.2.2.2
    obtain ⟨ha_lim, ha'_lim⟩ := hregDiff_lim hξ
    have hlhs_lim : Tendsto
        (fun j ↦ deriv (fun s ↦ ySeq j p.1 s) p.2 -
          (deriv (regDiff α (ε j)) p.1 * deriv (fun ζ ↦ ySeq j ζ p.2) p.1 +
            regDiff α (ε j) p.1 * deriv (fun ξ ↦ deriv (fun ζ ↦ ySeq j ζ p.2) ξ) p.1))
        atTop
        (𝓝 (deriv (fun s ↦ y p.1 s) p.2 -
          (α * p.1 ^ (α - 1) * deriv (fun ζ ↦ y ζ p.2) p.1 +
            p.1 ^ α * deriv (fun ξ ↦ deriv (fun ζ ↦ y ζ p.2) ξ) p.1))) :=
      hyt_lim.sub ((ha'_lim.mul hyx_lim).add (ha_lim.mul hyxx_lim))
    have hzero_lim : Tendsto
        (fun j ↦ deriv (fun s ↦ ySeq j p.1 s) p.2 -
          (deriv (regDiff α (ε j)) p.1 * deriv (fun ζ ↦ ySeq j ζ p.2) p.1 +
            regDiff α (ε j) p.1 * deriv (fun ξ ↦ deriv (fun ζ ↦ ySeq j ζ p.2) ξ) p.1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun j ↦ (hseq_eq j).symm
    refine ⟨hy_c2, hy_dt, hflux_d.differentiableAt, ?_⟩
    rw [hflux_d.deriv]
    exact tendsto_nhds_unique hlhs_lim hzero_lim
  have hy_bounds : ∀ T > 0, ∃ B K F : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ F ∧
      ∀ t ∈ Ioo 0 T, ∀ ξ ∈ Ioo 0 (l t),
        |y ξ t| ≤ B ∧ |y ξ t| ≤ B * (l t - ξ) ∧
        |deriv (fun s ↦ y ξ s) t| ≤ K ∧ |ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ| ≤ F := by
    intro T hT
    obtain ⟨B, hB, hbdB⟩ := regSol_bounds_and_right_barrier hα0 hα1 hL₀ hk hγ hM₀
    obtain ⟨K, hK, hbdK⟩ := regSol_timeDeriv_bound hα0 hα1 hL₀ hk hγ hM₀ hT
    obtain ⟨F, hF, hbdF⟩ := regSol_flux_bound hα0 hα1 hL₀ hk hγ hM₀ hT
    refine ⟨B, K, F, hB.le, hK.le, hF.le, fun t ht ξ hξ ↦ ?_⟩
    obtain ⟨_, _, hyx_lim, _, hyt_lim⟩ := hy_interior (ξ, t) ⟨ht.1, hξ⟩
    have hy_lim := hy_pt t ht.1.le ξ (Ioo_subset_Icc_self hξ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_of_tendsto hy_lim.abs (Eventually.of_forall fun j ↦ by
        have h1 := hbdB (ε j) (hε_mem j) t ht.1.le ξ (Ioo_subset_Icc_self hξ)
        rw [abs_of_nonneg h1.1]; exact h1.2.1)
    · exact le_of_tendsto hy_lim.abs (Eventually.of_forall fun j ↦ by
        have h1 := hbdB (ε j) (hε_mem j) t ht.1.le ξ (Ioo_subset_Icc_self hξ)
        rw [abs_of_nonneg h1.1]; exact h1.2.2)
    · exact le_of_tendsto hyt_lim.abs (Eventually.of_forall fun j ↦
        hbdK (ε j) (hε_mem j) t ht ξ hξ)
    · exact le_of_tendsto ((hregDiff_lim hξ.1).1.mul hyx_lim).abs (Eventually.of_forall fun j ↦
        hbdF (ε j) (hε_mem j) t ⟨ht.1, ht.2.le⟩ ξ (Ioo_subset_Icc_self hξ))
  have hmemLp : MemLp (limitInit α L₀ k γ M₀) 2 (volume.restrict (Ioo 0 L₀)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 L₀)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (limitInit_continuousOn (k := k) (γ := γ) (M₀ := M₀) hα1 hL₀)
    exact MemLp.of_bound
      (((limitInit_continuousOn hα1 hL₀).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo)
      C ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun ξ hξ ↦ hC ξ (Ioo_subset_Icc_self hξ)))
  refine ⟨hmemLp.toLp (limitInit α L₀ k γ M₀), y, hmemLp.coeFn_toLp, ?_⟩
  exact isSystemSolution_of_classical_bounds hα1 hL₀ hk hγ
    (limitInit_continuousOn hα1 hL₀) (limitInit_zero hα1) (limitInit_L₀ hα1 hL₀)
    hmemLp.coeFn_toLp hy_cont hy_lat hy_init hy_pde hy_bounds

/-- For every critical Sturm–Liouville eigenmode `φ` on `[0, 1]`, there exists a compatible
continuous initial profile `g` dominating `|φ(· / L₀)|` on `[0, L₀]` together with a global
solution `IsSystemSolution α L₀ k γ y₀ y`, proved under standard Lean axioms. -/
theorem exists_systemSolution_ge_abs_eigenmode {α L₀ k γ lam : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 < γ) (hlam : 0 < lam)
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hφ_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 φ x ∧
      DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x ∧
      L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
        (k / (2 - α)) * x * deriv φ x + lam * φ x = 0) :
    ∃ (g : ℝ → ℝ) (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) (y : ℝ → ℝ → ℝ),
      ContinuousOn g (Icc 0 L₀) ∧ g 0 = 0 ∧ g L₀ = 0 ∧
      (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] g ∧
      (∀ ξ ∈ Icc (0 : ℝ) L₀, |φ (ξ / L₀)| ≤ g ξ) ∧
      IsSystemSolution α L₀ k γ y₀ y := by
  obtain ⟨M₀, hM₀, hdom⟩ := exists_scale_limitInit_ge_abs_eigenmode
    hα0 hα1 hL₀ hk hγ hlam hφ_cont hφ0 hφ1 hφ_ode
  obtain ⟨y₀, y, hy₀_ae, hsol⟩ := exists_systemSolution_limitInit hα0 hα1 hL₀ hk hγ hM₀
  exact ⟨limitInit α L₀ k γ M₀, y₀, y, limitInit_continuousOn hα1 hL₀, limitInit_zero hα1,
    limitInit_L₀ hα1 hL₀, hy₀_ae, hdom, hsol⟩

end Papers.arxiv_2511_05783
