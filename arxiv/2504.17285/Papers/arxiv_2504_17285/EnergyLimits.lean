module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_17285.EnergyIdentity
public import Papers.arxiv_2504_17285.IntegralEstimatesJ5
public import Papers.arxiv_2504_17285.PoincareSobolev

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Integrability, Annular Decay, and Stage-1 Absorption Bounds

In Lean with standard axioms, this module provides the shared analytical limit theorems and
Stage-1 radial absorption bounds for Dong–Zhang (`arXiv:2504.17285v1`):

1. **`memLp_and_tendsto_annulus_of_energyBall_bdd`**: uniform boundedness of
   `energyBall (R j) (R j)` along `R j → +∞` implies `u, v ∈ L^6(ℝ³)` and
   `∇u, ∇v, ∇θ ∈ L^2(ℝ³)`, hence vanishing of all five annular norms on `B(0, 2r) \ B(0, r)`
   as `r → +∞` (`\eqref{ine3.8}`).
2. **`eq_zero_and_const_of_tendsto_energyBall_zero`**: convergence `energyBall (R j) (R j) → 0`
   along `R j → +∞` forces `u = 0`, `v = 0`, and `θ` constant on `ℝ³`.
3. **Asymptotic and Stage-1 radial absorption bounds**: power-law decay and exponent helpers
   (`rpow_three_mul`, `rpow_four_mul`), weighted annular norm identities, and Stage-1 bounds for
   `J₃`, `J₄`, `J₅` across `(A1)`–`(A9)`.

## Main declarations

* `Papers.«arxiv-2504.17285».memLp_and_tendsto_annulus_of_energyBall_bdd`
* `Papers.«arxiv-2504.17285».eq_zero_and_const_of_tendsto_energyBall_zero`

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Section 3 (`\eqref{ine3.8}` and
  Proof of Theorem 1.1, lines 624–694).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## 1. Global $L^6$/$L^2$ Integrability and Annular Decay from Bounded Ball Energy -/

section EnergyLimits

private lemma memLp_ball_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) (q : ℝ≥0∞) (r : ℝ) :
    MemLp f q (volume.restrict (Metric.ball 0 r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc3) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Euc3) |r|).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable.restrict (max C 0) ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hmem : x ∈ Metric.closedBall (0 : Euc3) |r| := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.le.trans (le_abs_self r)
  exact (hC x hmem).trans (le_max_left C 0)

private lemma memLp_of_continuous_of_lpNorm_ball_sq_le {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤)
    {B : ℝ} (_hB : 0 ≤ B) {R : ℕ → ℝ} (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hbd : ∀ j, MeasureTheory.lpNorm f q (volume.restrict (Metric.ball 0 (R j))) ^ 2 ≤ B) :
    MemLp f q volume := by
  set p : ℝ := q.toReal
  have hp : 0 < p := ENNReal.toReal_pos hq0 hq_top
  set C : ℝ := Real.sqrt B
  have hball_lint (j : ℕ) :
      ∫⁻ x in Metric.ball 0 (R j), ‖f x‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    have hlp_le : MeasureTheory.lpNorm f q (volume.restrict (Metric.ball 0 (R j))) ≤ C :=
      Real.le_sqrt_of_sq_le (hbd j)
    have hmem : MemLp f q (volume.restrict (Metric.ball 0 (R j))) :=
      memLp_ball_of_continuous hf q (R j)
    have help_le : eLpNorm f q (volume.restrict (Metric.ball 0 (R j))) ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hlp_le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.aestronglyMeasurable.restrict]
      at help_le
    have hp_pow := ENNReal.rpow_le_rpow help_le hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hp_pow
    exact hp_pow
  let U : ℕ → Set Euc3 := fun k ↦ ⋃ j ∈ Finset.range (k + 1), Metric.ball 0 (R j)
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k ↦
    Finset.measurableSet_biUnion _ fun j _ ↦ Metric.isOpen_ball.measurableSet
  have hU_mono : Monotone U := by
    intro a b hab x hx
    simp only [U, Set.mem_iUnion] at hx ⊢
    obtain ⟨j, hj, hxj⟩ := hx
    exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), hxj⟩
  have hU_union : ⋃ k : ℕ, U k = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := (Filter.tendsto_atTop_atTop.mp hR_top) (‖x‖ + 1)
    refine ⟨j, ?_⟩
    simp only [U, Set.mem_iUnion, exists_prop]
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have := hj j le_rfl
    linarith [norm_nonneg x]
  have hU_lint (k : ℕ) : ∫⁻ x in U k, ‖f x‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.range (k + 1)) R hne
    have hsub : U k ⊆ Metric.ball 0 (R j₀) :=
      iUnion₂_subset fun j hj ↦ Metric.ball_subset_ball (hj₀_max j hj)
    exact (lintegral_mono_set hsub).trans (hball_lint j₀)
  let g : ℕ → Euc3 → ℝ≥0∞ := fun k x ↦ (U k).indicator (fun y ↦ ‖f y‖ₑ ^ p) x
  have hg_meas : ∀ k, AEMeasurable (g k) volume := fun k ↦
    (hf.aestronglyMeasurable.eNorm.pow_const p).indicator (hU_meas k)
  have hg_mono : Monotone g := fun a b hab x ↦
    Set.indicator_le_indicator_of_subset (hU_mono hab) (fun _ ↦ zero_le) x
  have hg_sup : (⨆ k : ℕ, g k) = fun x ↦ ‖f x‖ₑ ^ p := by
    ext x
    apply le_antisymm
    · rw [iSup_apply]
      exact iSup_le fun k ↦ Set.indicator_le_self (U k) _ x
    · have hx : x ∈ ⋃ k : ℕ, U k := by rw [hU_union]; exact Set.mem_univ x
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      calc ‖f x‖ₑ ^ p = g k x := by simp [g, hxk]
        _ ≤ ⨆ m : ℕ, g m x := le_iSup (fun m ↦ g m x) k
        _ = (⨆ m : ℕ, g m) x := (iSup_apply).symm
  have hlint_all : ∫⁻ x, ‖f x‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := by
    rw [← hg_sup, lintegral_congr fun x ↦ (iSup_apply : (⨆ k : ℕ, g k) x = ⨆ k : ℕ, g k x)]
    rw [MeasureTheory.lintegral_iSup' hg_meas (.of_forall fun x a b hab ↦ hg_mono hab x)]
    refine iSup_le fun k ↦ ?_
    have hk_eq : ∫⁻ x, g k x = ∫⁻ x in U k, ‖f x‖ₑ ^ p :=
      MeasureTheory.lintegral_indicator (hU_meas k) _
    rw [hk_eq]
    exact hU_lint k
  have hlint_lt_top : ∫⁻ x, ‖f x‖ₑ ^ p < ⊤ :=
    hlint_all.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_lt_top.ne

/-- Uniform boundedness of the local ball energy `energyBall (R j) (R j) u v θ ≤ M` along an
unbounded sequence `R j → +∞` implies global membership `u, v ∈ L^6(ℝ³)` and
`∇u, ∇v, ∇θ ∈ L^2(ℝ³)`, and hence vanishing of all five annular norms on `B(0, 2r) \ B(0, r)`
as `r → +∞` (`\eqref{ine3.8}`). -/
theorem memLp_and_tendsto_annulus_of_energyBall_bdd
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hθ : ContDiff ℝ 1 θ)
    {R : ℕ → ℝ} (_hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M : ℝ} (hM : ∀ j, energyBall (R j) (R j) u v θ ≤ M) :
    MeasureTheory.MemLp u 6 MeasureTheory.volume ∧
    MeasureTheory.MemLp v 6 MeasureTheory.volume ∧
    MeasureTheory.MemLp (fderiv ℝ u) 2 MeasureTheory.volume ∧
    MeasureTheory.MemLp (fderiv ℝ v) 2 MeasureTheory.volume ∧
    MeasureTheory.MemLp (gradient θ) 2 MeasureTheory.volume ∧
    Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm u 6 (MeasureTheory.volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm v 6 (MeasureTheory.volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun r : ℝ ↦
        MeasureTheory.lpNorm (fderiv ℝ u) 2 (MeasureTheory.volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun r : ℝ ↦
        MeasureTheory.lpNorm (fderiv ℝ v) 2 (MeasureTheory.volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun r : ℝ ↦
        MeasureTheory.lpNorm (gradient θ) 2 (MeasureTheory.volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) := by
  have hM_nonneg : 0 ≤ M := (energyBall_nonneg (R 0) (R 0) u v θ).trans (hM 0)
  have h6 : (ENNReal.ofReal 6 : ℝ≥0∞) = 6 := by norm_num
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hfu_cont : Continuous (fderiv ℝ u) := (contDiff_one_iff_fderiv.mp hu).2
  have hfv_cont : Continuous (fderiv ℝ v) := (contDiff_one_iff_fderiv.mp hv).2
  have hgθ_cont : Continuous (gradient θ) :=
    (InnerProductSpace.toDual ℝ Euc3).symm.continuous.comp (contDiff_one_iff_fderiv.mp hθ).2
  have hu_mem : MemLp u 6 volume := by
    refine memLp_of_continuous_of_lpNorm_ball_sq_le hu.continuous (by norm_num) (by norm_num)
      hM_nonneg hR_top fun j ↦ ?_
    have hj := hM j
    rw [energyBall_def] at hj
    linarith [sq_nonneg (lpNorm v 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 (R j))))]
  have hv_mem : MemLp v 6 volume := by
    refine memLp_of_continuous_of_lpNorm_ball_sq_le hv.continuous (by norm_num) (by norm_num)
      hM_nonneg hR_top fun j ↦ ?_
    have hj := hM j
    rw [energyBall_def] at hj
    linarith [sq_nonneg (lpNorm u 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 (R j))))]
  have hfu_mem : MemLp (fderiv ℝ u) 2 volume := by
    refine memLp_of_continuous_of_lpNorm_ball_sq_le hfu_cont (by norm_num) (by norm_num)
      hM_nonneg hR_top fun j ↦ ?_
    have hj := hM j
    rw [energyBall_def] at hj
    linarith [sq_nonneg (lpNorm u 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm v 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 (R j))))]
  have hfv_mem : MemLp (fderiv ℝ v) 2 volume := by
    refine memLp_of_continuous_of_lpNorm_ball_sq_le hfv_cont (by norm_num) (by norm_num)
      hM_nonneg hR_top fun j ↦ ?_
    have hj := hM j
    rw [energyBall_def] at hj
    linarith [sq_nonneg (lpNorm u 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm v 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 (R j))))]
  have hgθ_mem : MemLp (gradient θ) 2 volume := by
    refine memLp_of_continuous_of_lpNorm_ball_sq_le hgθ_cont (by norm_num) (by norm_num)
      hM_nonneg hR_top fun j ↦ ?_
    have hj := hM j
    rw [energyBall_def] at hj
    linarith [sq_nonneg (lpNorm u 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm v 6 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
        (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 (R j)))),
      sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 (R j))))]
  have hu_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm u 6 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) := by
    simpa [h6] using tendsto_lpNorm_annulusSet_atTop (by norm_num : (1 : ℝ) ≤ 6)
      (by simpa [h6] using hu_mem)
  have hv_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) := by
    simpa [h6] using tendsto_lpNorm_annulusSet_atTop (by norm_num : (1 : ℝ) ≤ 6)
      (by simpa [h6] using hv_mem)
  have hfu_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm (fderiv ℝ u) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) := by
    simpa [h2] using tendsto_lpNorm_annulusSet_atTop (by norm_num : (1 : ℝ) ≤ 2)
      (by simpa [h2] using hfu_mem)
  have hfv_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm (fderiv ℝ v) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) := by
    simpa [h2] using tendsto_lpNorm_annulusSet_atTop (by norm_num : (1 : ℝ) ≤ 2)
      (by simpa [h2] using hfv_mem)
  have hgθ_lim : Filter.Tendsto
      (fun r : ℝ ↦ MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (annulusSet r (2 * r))))
      Filter.atTop (nhds 0) := by
    simpa [h2] using tendsto_lpNorm_annulusSet_atTop (by norm_num : (1 : ℝ) ≤ 2)
      (by simpa [h2] using hgθ_mem)
  exact ⟨hu_mem, hv_mem, hfu_mem, hfv_mem, hgθ_mem, hu_lim, hv_lim, hfu_lim, hfv_lim, hgθ_lim⟩

private lemma eq_zero_of_continuous_of_lpNorm_ball_eq_zero {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hball : ∀ r : ℝ, 0 < r → MeasureTheory.lpNorm f p (volume.restrict (Metric.ball 0 r)) = 0) :
    f = 0 := by
  ext x
  let r : ℝ := ‖x‖ + 1
  have hr : 0 < r := by positivity
  have hmem : MemLp f p (volume.restrict (Metric.ball 0 r)) := memLp_ball_of_continuous hf p r
  have hlp0 := hball r hr
  rw [MeasureTheory.lpNorm] at hlp0
  have help0 : eLpNorm f p (volume.restrict (Metric.ball 0 r)) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hlp0).resolve_right hmem.eLpNorm_ne_top
  have hae : f =ᵐ[volume.restrict (Metric.ball 0 r)] 0 :=
    (MeasureTheory.eLpNorm_eq_zero_iff hp0).mp help0
  have heq : Set.EqOn f 0 (Metric.ball 0 r) :=
    Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hf.continuousOn continuous_zero.continuousOn
  have hx : x ∈ Metric.ball (0 : Euc3) r := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r]
    linarith
  exact heq hx

private lemma lpNorm_ball_eq_zero_of_tendsto_zero {F : Type*} [NormedAddCommGroup F]
    {f : Euc3 → F} (hf : Continuous f) {p : ℝ≥0∞}
    {R : ℕ → ℝ} (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {g : ℕ → ℝ} (hlim : Filter.Tendsto g Filter.atTop (nhds 0))
    (hle : ∀ j, MeasureTheory.lpNorm f p (volume.restrict (Metric.ball 0 (R j))) ^ 2 ≤ g j) :
    ∀ r : ℝ, 0 < r → MeasureTheory.lpNorm f p (volume.restrict (Metric.ball 0 r)) = 0 := by
  intro r _hr
  have hev : ∀ᶠ j in Filter.atTop,
      MeasureTheory.lpNorm f p (volume.restrict (Metric.ball 0 r)) ^ 2 ≤ g j := by
    filter_upwards [hR_top.eventually (Filter.eventually_ge_atTop r)] with j hj
    have hmem : MemLp f p (volume.restrict (Metric.ball 0 (R j))) :=
      memLp_ball_of_continuous hf p (R j)
    have hrest : volume.restrict (Metric.ball (0 : Euc3) r) ≤
        volume.restrict (Metric.ball (0 : Euc3) (R j)) :=
      Measure.restrict_mono (Metric.ball_subset_ball hj) le_rfl
    have hmono : MeasureTheory.lpNorm f p (volume.restrict (Metric.ball 0 r)) ≤
        MeasureTheory.lpNorm f p (volume.restrict (Metric.ball 0 (R j))) :=
      ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hrest)
    exact (pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hmono 2).trans (hle j)
  have hsq0 : MeasureTheory.lpNorm f p (volume.restrict (Metric.ball 0 r)) ^ 2 ≤ 0 :=
    ge_of_tendsto hlim hev
  exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))

/-- If `energyBall (R j) (R j) u v θ → 0` along an unbounded sequence `R j → +∞`, then `u = 0`,
`v = 0`, and `θ` is constant on `ℝ³`. -/
theorem eq_zero_and_const_of_tendsto_energyBall_zero
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hθ : ContDiff ℝ 1 θ)
    {R : ℕ → ℝ} (_hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun j ↦ energyBall (R j) (R j) u v θ) Filter.atTop (nhds 0)) :
    u = 0 ∧ v = 0 ∧ ∃ c : ℝ, θ = fun _ ↦ c := by
  have hgθ_cont : Continuous (gradient θ) :=
    (InnerProductSpace.toDual ℝ Euc3).symm.continuous.comp (contDiff_one_iff_fderiv.mp hθ).2
  have hu0 : u = 0 :=
    eq_zero_of_continuous_of_lpNorm_ball_eq_zero hu.continuous (p := 6) (by norm_num)
      (lpNorm_ball_eq_zero_of_tendsto_zero hu.continuous hR_top hlim fun j ↦ by
        rw [energyBall_def]
        linarith [sq_nonneg (lpNorm v 6 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 (R j))))])
  have hv0 : v = 0 :=
    eq_zero_of_continuous_of_lpNorm_ball_eq_zero hv.continuous (p := 6) (by norm_num)
      (lpNorm_ball_eq_zero_of_tendsto_zero hv.continuous hR_top hlim fun j ↦ by
        rw [energyBall_def]
        linarith [sq_nonneg (lpNorm u 6 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (gradient θ) 2 (volume.restrict (Metric.ball 0 (R j))))])
  have hgθ0 : gradient θ = 0 :=
    eq_zero_of_continuous_of_lpNorm_ball_eq_zero hgθ_cont (p := 2) (by norm_num)
      (lpNorm_ball_eq_zero_of_tendsto_zero hgθ_cont hR_top hlim fun j ↦ by
        rw [energyBall_def]
        linarith [sq_nonneg (lpNorm u 6 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm v 6 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fderiv ℝ u) 2 (volume.restrict (Metric.ball 0 (R j)))),
          sq_nonneg (lpNorm (fderiv ℝ v) 2 (volume.restrict (Metric.ball 0 (R j))))])
  have hfθ0 : ∀ x : Euc3, fderiv ℝ θ x = 0 := fun x ↦ by
    have hx : gradient θ x = 0 := congrFun hgθ0 x
    rw [gradient] at hx
    simpa using (InnerProductSpace.toDual ℝ Euc3).symm_apply_eq.mp hx
  have hθ_const : ∃ c : ℝ, θ = fun _ ↦ c :=
    ⟨θ 0, funext fun x ↦ is_const_of_fderiv_eq_zero (hθ.differentiable one_ne_zero) hfθ0 x 0⟩
  exact ⟨hu0, hv0, hθ_const⟩

end EnergyLimits

/-! ## 2. Sequence Boundedness, Power-Law Decay, and Weighted Annular Norm Helpers -/

section AsymptoticHelpers

lemma exists_nonneg_bound_of_tendsto {a : ℕ → ℝ} {L : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, a j ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
  let S : Finset ℝ := insert (|L| + 1) ((Finset.range N).image a)
  have hS_ne : S.Nonempty := ⟨|L| + 1, Finset.mem_insert_self _ _⟩
  refine ⟨max 0 (S.max' hS_ne), le_max_left _ _, fun j ↦ ?_⟩
  by_cases hj : j < N
  · exact (Finset.le_max' S (a j) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem a (Finset.mem_range.mpr hj)))).trans (le_max_right _ _)
  · have hdist := hN j (Nat.not_lt.mp hj)
    rw [Real.dist_eq] at hdist
    have hle : a j ≤ |L| + 1 := by
      linarith [(abs_sub_le_iff.mp hdist.le).1, le_abs_self L]
    exact hle.trans ((Finset.le_max' S (|L| + 1) (Finset.mem_insert_self _ _)).trans
      (le_max_right _ _))

lemma exists_rpow_le_const_of_nonpos {R : ℕ → ℝ}
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop) {e : ℝ} (he : e ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, R j ^ e ≤ C := by
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hR_top) 1
  let S : Finset ℝ := insert 1 ((Finset.range N).image fun j ↦ R j ^ e)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hmax_pos : 0 < S.max' hS_ne :=
    lt_of_lt_of_le zero_lt_one (Finset.le_max' S 1 (Finset.mem_insert_self _ _))
  refine ⟨S.max' hS_ne, hmax_pos, fun j ↦ ?_⟩
  by_cases hj : j < N
  · exact Finset.le_max' S (R j ^ e) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
  · have h1 : 1 ≤ R j := hN j (Nat.not_lt.mp hj)
    exact (Real.rpow_le_one_of_one_le_of_nonpos h1 he).trans
      (Finset.le_max' S 1 (Finset.mem_insert_self _ _))

lemma tendsto_rpow_neg_atTop {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop) {e : ℝ} (he : e < 0) :
    Filter.Tendsto (fun j ↦ R j ^ e) Filter.atTop (nhds 0) := by
  have hpos : 0 < -e := neg_pos.mpr he
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (x ^ (-e))⁻¹) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atTop hpos).inv_tendsto_atTop
  refine (hinv.comp hR_top).congr fun j ↦ ?_
  dsimp [Function.comp_def]
  rw [← Real.rpow_neg (hR_pos j).le, neg_neg]

lemma mul_four_le_of_nonneg {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ := by
  have hb₁ : 0 ≤ b₁ := ha₁.trans h₁
  have hb₂ : 0 ≤ b₂ := ha₂.trans h₂
  have hb₃ : 0 ≤ b₃ := ha₃.trans h₃
  exact mul_le_mul
    (mul_le_mul (mul_le_mul h₁ h₂ ha₂ hb₁) h₃ ha₃ (mul_nonneg hb₁ hb₂))
    h₄ ha₄ (mul_nonneg (mul_nonneg hb₁ hb₂) hb₃)

lemma rpow_three_mul {x a b c : ℝ} (hx : 0 < x) :
    x ^ a * x ^ b * x ^ c = x ^ (a + b + c) := by
  rw [← Real.rpow_add hx, ← Real.rpow_add hx]

lemma rpow_four_mul {x a b c d : ℝ} (hx : 0 < x) :
    x ^ a * x ^ b * x ^ c * x ^ d = x ^ (a + b + c + d) := by
  rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]

lemma div_half_eq_two_mul_rpow_neg_one {C R : ℝ} (hR : 0 < R) :
    C / (R / 2) = (2 * C) * R ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one]
  field_simp

lemma lpNorm_u_eq_rpow_annularX {α p R : ℝ} (hR : 0 < R)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) =
      R ^ α * annularX α p R u := by
  rw [annularX_def, ← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]

lemma lpNorm_v_eq_rpow_annularY {β q R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) =
      R ^ β * annularY β q R v := by
  rw [annularY_def, ← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]

lemma lpNorm_theta_sub_eq_rpow_annularZBar {γ r R : ℝ} (hR : 0 < R)
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))) =
      R ^ γ * annularZBar γ r R θ := by
  rw [annularZBar_def, ← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]

lemma lpNorm_u_rpow_eq {α p R a : ℝ} (hR : 0 < R)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ a =
      R ^ (α * a) * annularX α p R u ^ a := by
  rw [lpNorm_u_eq_rpow_annularX (α := α) hR,
    Real.mul_rpow (Real.rpow_nonneg hR.le _) (annularX_nonneg hR.le u), ← Real.rpow_mul hR.le]

lemma lpNorm_v_rpow_eq {β q R a : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ a =
      R ^ (β * a) * annularY β q R v ^ a := by
  rw [lpNorm_v_eq_rpow_annularY (β := β) hR,
    Real.mul_rpow (Real.rpow_nonneg hR.le _) (annularY_nonneg hR.le v), ← Real.rpow_mul hR.le]

lemma lpNorm_theta_sub_rpow_eq {γ r R a : ℝ} (hR : 0 < R)
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))) ^ a =
      R ^ (γ * a) * annularZBar γ r R θ ^ a := by
  rw [lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hR,
    Real.mul_rpow (Real.rpow_nonneg hR.le _) (annularZBar_nonneg hR.le θ), ← Real.rpow_mul hR.le]

lemma lpNorm_u_sq_eq {α p R : ℝ} (hR : 0 < R)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R))) ^ 2 =
      R ^ (α * 2) * annularX α p R u ^ 2 := by
  simpa [Real.rpow_two] using lpNorm_u_rpow_eq (α := α) (a := 2) hR u

lemma lpNorm_v_sq_eq {β q R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R))) ^ 2 =
      R ^ (β * 2) * annularY β q R v ^ 2 := by
  simpa [Real.rpow_two] using lpNorm_v_rpow_eq (β := β) (a := 2) hR v

lemma lpNorm_theta_sub_sq_eq {γ r R : ℝ} (hR : 0 < R)
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))) ^ 2 =
      R ^ (γ * 2) * annularZBar γ r R θ ^ 2 := by
  simpa [Real.rpow_two] using lpNorm_theta_sub_rpow_eq (γ := γ) (a := 2) hR θ

lemma two_le_two_mul_conjExp {p : ℝ} (hp1 : 1 < p) :
    2 ≤ 2 * conjExp p := by
  rw [conjExp_def]
  have h1 : 1 ≤ p / (p - 1) := (one_le_div (sub_pos.mpr hp1)).mpr (by linarith)
  linarith

lemma two_mul_conjExp_le_three {p : ℝ} (hp : 3 ≤ p) :
    2 * conjExp p ≤ 3 := by
  rw [conjExp_def]
  have h1 : p / (p - 1) ≤ 3 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

lemma lpNorm_sub_thetaMean_annulusSet_le {R : ℝ} {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR : 0 < R) (hθ : ContDiff ℝ 1 θ) :
    MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) 6
        (volume.restrict (annulusSet R (2 * R))) ≤
      poincareSobolevShell3Const 2 *
        MeasureTheory.lpNorm (gradient θ) 2 (volume.restrict (annulusSet R (2 * R))) := by
  simpa [annulusSet_def, thetaMean_def] using
    lpNorm_sub_setAverage_le_poincareSobolevShell3Const_two hR hθ

lemma lpNorm_sq_annulusSet_le_ball {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin 3) → F} (hf : Continuous f) (q : ℝ≥0∞) {R t : ℝ} (_hRt : R ≤ t) :
    MeasureTheory.lpNorm f q (volume.restrict (annulusSet R t)) ^ 2 ≤
      MeasureTheory.lpNorm f q (volume.restrict (Metric.ball 0 t)) ^ 2 := by
  have hmem : MemLp f q (volume.restrict (Metric.ball 0 t)) := memLp_ball_of_continuous hf q t
  have hsub : annulusSet R t ⊆ Metric.ball 0 t := by
    rw [annulusSet_def]
    exact Set.sdiff_subset
  have hmono : MeasureTheory.lpNorm f q (volume.restrict (annulusSet R t)) ≤
      MeasureTheory.lpNorm f q (volume.restrict (Metric.ball 0 t)) :=
    ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl))
  exact pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hmono 2

end AsymptoticHelpers

/-! ## 3. Stage 1 Uniform Energy Bound Across Regimes `(A1)`–`(A9)` -/

section Stage1Bounds

lemma stage1_J3_step
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : Continuous u) (hv : Continuous v)
    {p q α β C_bog δ : ℝ}
    (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2)) (hq : q ∈ Set.Icc (1 : ℝ) 6)
    (hCbog : 0 < C_bog) (hδ : 0 < δ)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X M_Y : ℝ} (hMX_nn : 0 ≤ M_X) (_hMY_nn : 0 ≤ M_Y)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hq_branch :
      (q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β ≤ 3 / p + 6 / q - 2)) :
    ∃ (e₃ M₃ : ℝ), 0 ≤ e₃ ∧ 0 ≤ M₃ ∧
      ∃ A₃ : ℕ → ℝ, (∀ j, 0 ≤ A₃ j) ∧ (∀ j, A₃ j * 2 ^ e₃ * R j ^ (-e₃) ≤ M₃) ∧
        ∀ (j : ℕ) {s t : ℝ} {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
          3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j → ContDiff ℝ 1 w →
          MeasureTheory.lpNorm (fderiv ℝ w) (ENNReal.ofReal p)
              (volume.restrict (annulusSet (2 * t / 3) t)) ≤
            (C_bog / (t - s)) *
              MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet s t)) →
          termJ3 s t u v w ≤
            δ * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
            A₃ j / (t - s) ^ e₃ := by
  have hp1 : 3 / 2 < p := by linarith [hp.1]
  have hp2 : p ≤ 9 / 2 := hp.2
  have hp_pos : 0 < p := by linarith [hp.1]
  have hp1_pos : 0 < p - 1 := by linarith [hp.1]
  have h2p3_pos : 0 < 2 * p - 3 := by linarith [hp.1]
  have hq_pos : 0 < q := by linarith [hq.1]
  rcases hq_branch with ⟨hq_lt, hcond⟩ | ⟨hq_ge, hcond⟩
  · have hq_lt3 : q < 3 := lt_of_lt_of_le hq_lt (two_mul_conjExp_le_three hp.1)
    have h6q_pos : 0 < 6 - q := by linarith
    obtain ⟨C_δ, hC_δ, hJ3⟩ := exists_termJ3_le_young hp1 hp2 hq.1 hq_lt hCbog hδ
    let a : ℝ := (6 - q) * conjExp p / ((3 - conjExp p) * q)
    have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have ha_pos : 0 < a := by
      dsimp [a]
      have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
      positivity
    have ha_val : a = (6 - q) * p / ((2 * p - 3) * q) := by
      dsimp [a]; rw [h3p'_eq, conjExp_def]; field_simp
    have h2a : 2 / a = (4 * p - 6) * q / ((6 - q) * p) := by
      rw [ha_val]
      field_simp
      ring
    have hexp_eq : -a + a * α + 2 * β =
        a * (-1 + α + ((4 * p - 6) * q / ((6 - q) * p)) * β) := by
      rw [← h2a]
      field_simp [ha_pos.ne']
    have hexp_le : -a + a * α + 2 * β ≤ 0 := by
      rw [hexp_eq]
      exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le (by linarith)
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₃ : ℕ → ℝ := fun j ↦
      C_δ * MeasureTheory.lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ a *
      MeasureTheory.lpNorm v (ENNReal.ofReal q)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2
    refine ⟨a, C_δ * 2 ^ a * C_R * M_X ^ a * M_Y ^ 2, ha_pos.le, by positivity, A₃,
      fun j ↦ by
        dsimp [A₃]
        exact mul_nonneg (mul_nonneg hC_δ.le (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
          (sq_nonneg _),
      fun j ↦ ?_, fun j {s t w} hs hst ht hw_cd hw_bd ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₃ j * 2 ^ a * R j ^ (-a) =
          (C_δ * 2 ^ a) * R j ^ (-a + a * α + 2 * β) *
            annularX α p (R j) u ^ a * annularY β q (R j) v ^ 2 := by
        dsimp [A₃]
        rw [lpNorm_u_rpow_eq (α := α) hRj, lpNorm_v_sq_eq (β := β) hRj]
        calc C_δ * (R j ^ (α * a) * annularX α p (R j) u ^ a) *
              (R j ^ (β * 2) * annularY β q (R j) v ^ 2) * 2 ^ a * R j ^ (-a)
            = (C_δ * 2 ^ a) * (R j ^ (-a) * R j ^ (α * a) * R j ^ (β * 2)) *
                annularX α p (R j) u ^ a * annularY β q (R j) v ^ 2 := by ring
          _ = (C_δ * 2 ^ a) * R j ^ (-a + a * α + 2 * β) *
                annularX α p (R j) u ^ a * annularY β q (R j) v ^ 2 := by
              rw [rpow_three_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (Real.rpow_nonneg (annularX_nonneg hRj.le u) _) (sq_nonneg _) le_rfl (hCR j)
        (Real.rpow_le_rpow (annularX_nonneg hRj.le u) (hX_bdd j) ha_pos.le)
        (pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2)
    · have hbase := hJ3 (hR_pos j) hs hst ht hu hv hw_cd hw_bd
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₃, a]
      linarith
  · obtain ⟨C_ge, hC_ge, hJ3⟩ := exists_termJ3_le_of_ge_two_conjExp hp1 hp2 hq_ge hCbog
    have hexp_le : 2 - 3 / p - 6 / q + α + 2 * β ≤ 0 := by linarith
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₃ : ℕ → ℝ := fun j ↦
      C_ge * R j ^ (3 - 3 / p - 6 / q) *
        MeasureTheory.lpNorm v (ENNReal.ofReal q)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        MeasureTheory.lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (R j) (2 * R j)))
    refine ⟨1, C_ge * 2 * C_R * M_X * M_Y ^ 2, zero_le_one, by positivity, A₃,
      fun j ↦ by
        dsimp [A₃]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC_ge.le (Real.rpow_nonneg (hR_pos j).le _))
          (sq_nonneg _)) MeasureTheory.lpNorm_nonneg,
      fun j ↦ ?_, fun j {s t w} hs hst ht hw_cd hw_bd ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₃ j * (2 : ℝ) ^ (1 : ℝ) * R j ^ (-(1 : ℝ)) =
          (C_ge * 2) * R j ^ (2 - 3 / p - 6 / q + α + 2 * β) *
            annularX α p (R j) u * annularY β q (R j) v ^ 2 := by
        dsimp [A₃]
        rw [lpNorm_u_eq_rpow_annularX (α := α) hRj u, lpNorm_v_sq_eq (β := β) hRj, Real.rpow_one]
        calc C_ge * R j ^ (3 - 3 / p - 6 / q) * (R j ^ (β * 2) * annularY β q (R j) v ^ 2) *
              (R j ^ α * annularX α p (R j) u) * 2 * R j ^ (-(1 : ℝ))
            = (C_ge * 2) *
                (R j ^ (3 - 3 / p - 6 / q) * R j ^ (β * 2) * R j ^ α * R j ^ (-(1 : ℝ))) *
                annularX α p (R j) u * annularY β q (R j) v ^ 2 := by ring
          _ = (C_ge * 2) * R j ^ (2 - 3 / p - 6 / q + α + 2 * β) *
                annularX α p (R j) u * annularY β q (R j) v ^ 2 := by
              rw [rpow_four_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (annularX_nonneg hRj.le u) (sq_nonneg _) le_rfl (hCR j) (hX_bdd j)
        (pow_le_pow_left₀ (annularY_nonneg hRj.le v) (hY_bdd j) 2)
    · have hbase := hJ3 (hR_pos j) hs hst ht hu hv hw_cd hw_bd
      rw [Real.rpow_one]
      have hnonneg : 0 ≤ δ * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 :=
        by positivity
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₃]
      linarith

lemma stage1_J4_step
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : Continuous u) (hθ : Continuous θ)
    {p r α γ δ : ℝ}
    (hp : p ∈ Set.Icc (3 : ℝ) (9 / 2)) (hr : r ∈ Set.Icc (1 : ℝ) 6) (hδ : 0 < δ)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_X M_Z : ℝ} (hMX_nn : 0 ≤ M_X) (_hMZ_nn : 0 ≤ M_Z)
    (hX_bdd : ∀ j, annularX α p (R j) u ≤ M_X)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hr_branch :
      (r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ ≤ 3 / p + 6 / r - 2)) :
    ∃ (e₄ M₄ : ℝ), 0 ≤ e₄ ∧ 0 ≤ M₄ ∧
      ∃ A₄ : ℕ → ℝ, (∀ j, 0 ≤ A₄ j) ∧ (∀ j, A₄ j * 2 ^ e₄ * R j ^ (-e₄) ≤ M₄) ∧
        ∀ (j : ℕ) {s t : ℝ},
          3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
          termJ4 (R j) s t u θ ≤
            δ * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
              (volume.restrict (annulusSet (R j) t)) ^ 2 +
            A₄ j / (t - s) ^ e₄ := by
  have hp1 : 3 / 2 < p := by linarith [hp.1]
  have hp2 : p ≤ 9 / 2 := hp.2
  have hp_pos : 0 < p := by linarith [hp.1]
  have hp1_pos : 0 < p - 1 := by linarith [hp.1]
  have h2p3_pos : 0 < 2 * p - 3 := by linarith [hp.1]
  have hr_pos : 0 < r := by linarith [hr.1]
  rcases hr_branch with ⟨hr_lt, hcond⟩ | ⟨hr_ge, hcond⟩
  · have hr_lt3 : r < 3 := lt_of_lt_of_le hr_lt (two_mul_conjExp_le_three hp.1)
    have h6r_pos : 0 < 6 - r := by linarith
    obtain ⟨C_δ, hC_δ, hJ4⟩ := exists_termJ4_le_young hp1 hp2 hr.1 hr_lt hδ
    let b : ℝ := (6 - r) * conjExp p / ((3 - conjExp p) * r)
    have h3p'_eq : 3 - conjExp p = (2 * p - 3) / (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    have h3p' : 0 < 3 - conjExp p := by rw [h3p'_eq]; positivity
    have hb_pos : 0 < b := by
      dsimp [b]
      have hp'0 : 0 < conjExp p := by rw [conjExp_def]; positivity
      positivity
    have hb_val : b = (6 - r) * p / ((2 * p - 3) * r) := by
      dsimp [b]; rw [h3p'_eq, conjExp_def]; field_simp
    have h2b : 2 / b = (4 * p - 6) * r / ((6 - r) * p) := by
      rw [hb_val]
      field_simp
      ring
    have hexp_eq : -b + b * α + 2 * γ =
        b * (-1 + α + ((4 * p - 6) * r / ((6 - r) * p)) * γ) := by
      rw [← h2b]
      field_simp [hb_pos.ne']
    have hexp_le : -b + b * α + 2 * γ ≤ 0 := by
      rw [hexp_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hb_pos.le (by linarith)
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₄ : ℕ → ℝ := fun j ↦
      C_δ * MeasureTheory.lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ b *
      MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2
    refine ⟨b, C_δ * 2 ^ b * C_R * M_X ^ b * M_Z ^ 2, hb_pos.le, by positivity, A₄,
      fun j ↦ by
        dsimp [A₄]
        exact mul_nonneg (mul_nonneg hC_δ.le (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
          (sq_nonneg _),
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₄ j * 2 ^ b * R j ^ (-b) =
          (C_δ * 2 ^ b) * R j ^ (-b + b * α + 2 * γ) *
            annularX α p (R j) u ^ b * annularZBar γ r (R j) θ ^ 2 := by
        dsimp [A₄]
        rw [lpNorm_u_rpow_eq (α := α) hRj, lpNorm_theta_sub_sq_eq (γ := γ) hRj]
        calc C_δ * (R j ^ (α * b) * annularX α p (R j) u ^ b) *
              (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) * 2 ^ b * R j ^ (-b)
            = (C_δ * 2 ^ b) * (R j ^ (-b) * R j ^ (α * b) * R j ^ (γ * 2)) *
                annularX α p (R j) u ^ b * annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C_δ * 2 ^ b) * R j ^ (-b + b * α + 2 * γ) *
                annularX α p (R j) u ^ b * annularZBar γ r (R j) θ ^ 2 := by
              rw [rpow_three_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (Real.rpow_nonneg (annularX_nonneg hRj.le u) _) (sq_nonneg _) le_rfl (hCR j)
        (Real.rpow_le_rpow (annularX_nonneg hRj.le u) (hX_bdd j) hb_pos.le)
        (pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2)
    · have hbase := hJ4 (hR_pos j) hs hst ht hu hθ
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₄, b]
      linarith
  · obtain ⟨C_ge, hC_ge, hJ4⟩ := exists_termJ4_le_of_ge_two_conjExp hp1 hp2 hr_ge
    have hexp_le : 2 - 3 / p - 6 / r + α + 2 * γ ≤ 0 := by linarith
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₄ : ℕ → ℝ := fun j ↦
      C_ge * R j ^ (3 - 3 / p - 6 / r) *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ 2 *
        MeasureTheory.lpNorm u (ENNReal.ofReal p)
          (volume.restrict (annulusSet (R j) (2 * R j)))
    refine ⟨1, C_ge * 2 * C_R * M_X * M_Z ^ 2, zero_le_one, by positivity, A₄,
      fun j ↦ by
        dsimp [A₄]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC_ge.le (Real.rpow_nonneg (hR_pos j).le _))
          (sq_nonneg _)) MeasureTheory.lpNorm_nonneg,
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₄ j * (2 : ℝ) ^ (1 : ℝ) * R j ^ (-(1 : ℝ)) =
          (C_ge * 2) * R j ^ (2 - 3 / p - 6 / r + α + 2 * γ) *
            annularX α p (R j) u * annularZBar γ r (R j) θ ^ 2 := by
        dsimp [A₄]
        rw [lpNorm_u_eq_rpow_annularX (α := α) hRj u, lpNorm_theta_sub_sq_eq (γ := γ) hRj,
          Real.rpow_one]
        calc C_ge * R j ^ (3 - 3 / p - 6 / r) *
              (R j ^ (γ * 2) * annularZBar γ r (R j) θ ^ 2) *
              (R j ^ α * annularX α p (R j) u) * 2 * R j ^ (-(1 : ℝ))
            = (C_ge * 2) *
                (R j ^ (3 - 3 / p - 6 / r) * R j ^ (γ * 2) * R j ^ α * R j ^ (-(1 : ℝ))) *
                annularX α p (R j) u * annularZBar γ r (R j) θ ^ 2 := by ring
          _ = (C_ge * 2) * R j ^ (2 - 3 / p - 6 / r + α + 2 * γ) *
                annularX α p (R j) u * annularZBar γ r (R j) θ ^ 2 := by
              rw [rpow_four_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (annularX_nonneg hRj.le u) (sq_nonneg _) le_rfl (hCR j) (hX_bdd j)
        (pow_le_pow_left₀ (annularZBar_nonneg hRj.le θ) (hZ_bdd j) 2)
    · have hbase := hJ4 (hR_pos j) hs hst ht hu hθ
      rw [Real.rpow_one]
      have hnonneg : 0 ≤ δ * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t)) ^ 2 := by positivity
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₄]
      linarith

lemma stage1_J5_step
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : Continuous v) (hθ : Continuous θ)
    {q r β γ δ : ℝ}
    (hq : q ∈ Set.Icc (1 : ℝ) 6) (hr : r ∈ Set.Icc (1 : ℝ) 6) (hδ : 0 < δ)
    {R : ℕ → ℝ} (hR_pos : ∀ j, 0 < R j)
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    {M_Y M_Z : ℝ} (hMY_nn : 0 ≤ M_Y) (hMZ_nn : 0 ≤ M_Z)
    (hY_bdd : ∀ j, annularY β q (R j) v ≤ M_Y)
    (hZ_bdd : ∀ j, annularZBar γ r (R j) θ ≤ M_Z)
    (hqr_branch :
      (q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ ≤ 3 / q + 3 / r - 2)) :
    ∃ (e₅ M₅ : ℝ), 0 ≤ e₅ ∧ 0 ≤ M₅ ∧
      ∃ A₅ : ℕ → ℝ, (∀ j, 0 ≤ A₅ j) ∧ (∀ j, A₅ j * 2 ^ e₅ * R j ^ (-e₅) ≤ M₅) ∧
        ∀ (j : ℕ) {s t : ℝ},
          3 * R j / 2 ≤ s → s < t → t ≤ 2 * R j →
          termJ5 (R j) s t v θ ≤
            δ * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
            δ * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
              (volume.restrict (annulusSet (R j) t)) ^ 2 +
            A₅ j / (t - s) ^ e₅ := by
  have hq_pos : 0 < q := by linarith [hq.1]
  have hr_pos : 0 < r := by linarith [hr.1]
  rcases hqr_branch with ⟨hq2, hr2, hcond⟩ | ⟨hq2, hr2, hcond⟩ |
      ⟨hq2, hr2, hcond⟩ | ⟨hq2, hr2, hcond⟩
  · have h6q_pos : 0 < 6 - q := by linarith
    have h6r_pos : 0 < 6 - r := by linarith
    obtain ⟨C_ds, hC_ds, hJ5⟩ := exists_termJ5_le_young_lt_two hq.1 hq2 hr.1 hr2 hδ hδ
    let D : ℝ := q * (6 - r) + r * (6 - q)
    have hD : 0 < D := by dsimp [D]; positivity
    let e₅ : ℝ := (6 - q) * (6 - r) / D
    let py : ℝ := 2 * q * (6 - r) / D
    let pz : ℝ := 2 * r * (6 - q) / D
    have he₅ : 0 < e₅ := by dsimp [e₅]; positivity
    have hpy : 0 < py := by dsimp [py]; positivity
    have hpz : 0 < pz := by dsimp [pz]; positivity
    have hexp_eq : -e₅ + py * β + pz * γ =
        e₅ * (-1 + (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ) := by
      dsimp [e₅, py, pz, D]
      field_simp
    have hexp_le : -e₅ + py * β + pz * γ ≤ 0 := by
      rw [hexp_eq]
      exact mul_nonpos_of_nonneg_of_nonpos he₅.le (by linarith)
    obtain ⟨C_R, hCR_pos, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₅ : ℕ → ℝ := fun j ↦
      C_ds * MeasureTheory.lpNorm v (ENNReal.ofReal q)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ py *
      MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
        (volume.restrict (annulusSet (R j) (2 * R j))) ^ pz
    refine ⟨e₅, C_ds * 2 ^ e₅ * C_R * M_Y ^ py * M_Z ^ pz, he₅.le, by positivity, A₅,
      fun j ↦ by
        dsimp [A₅]
        exact mul_nonneg (mul_nonneg hC_ds.le (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
          (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₅ j * 2 ^ e₅ * R j ^ (-e₅) =
          (C_ds * 2 ^ e₅) * R j ^ (-e₅ + py * β + pz * γ) *
            annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by
        dsimp [A₅]
        rw [lpNorm_v_rpow_eq (β := β) hRj, lpNorm_theta_sub_rpow_eq (γ := γ) hRj]
        calc C_ds * (R j ^ (β * py) * annularY β q (R j) v ^ py) *
              (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) * 2 ^ e₅ * R j ^ (-e₅)
            = (C_ds * 2 ^ e₅) * (R j ^ (-e₅) * R j ^ (β * py) * R j ^ (γ * pz)) *
                annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by ring
          _ = (C_ds * 2 ^ e₅) * R j ^ (-e₅ + py * β + pz * γ) *
                annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by
              rw [rpow_three_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (Real.rpow_nonneg (annularY_nonneg hRj.le v) _)
        (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _) le_rfl (hCR j)
        (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hpy.le)
        (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hpz.le)
    · have hbase := hJ5 (hR_pos j) hs hst ht hv hθ
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₅, e₅, py, pz, D]
      linarith
  · have h6q_pos : 0 < 6 - q := by linarith
    obtain ⟨C_δ, hC_δ, hJ5⟩ := exists_termJ5_le_young_left hq.1 hq2 hr2 hr.2 hδ
    let e₅ : ℝ := 2 * (6 - q) / (6 + q)
    let py : ℝ := 4 * q / (6 + q)
    let pz : ℝ := 2 * (6 - q) / (6 + q)
    have h6pq : 0 < 6 + q := by linarith
    have he₅ : 0 < e₅ := by dsimp [e₅]; positivity
    have hpy : 0 < py := by dsimp [py]; positivity
    have hpz : 0 < pz := by dsimp [pz]; positivity
    have hexp_eq : -e₅ + 3 * (r - 2) * (6 - q) / (r * (6 + q)) + py * β + pz * γ =
        (2 * (6 - q) / (6 + q)) * ((2 * q / (6 - q)) * β + γ - (6 - r) / (2 * r)) := by
      dsimp [e₅, py, pz]
      field_simp
      ring
    have hexp_le : -e₅ + 3 * (r - 2) * (6 - q) / (r * (6 + q)) + py * β + pz * γ ≤ 0 := by
      rw [hexp_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₅ : ℕ → ℝ := fun j ↦
      C_δ * R j ^ (3 * (r - 2) * (6 - q) / (r * (6 + q))) *
        MeasureTheory.lpNorm v (ENNReal.ofReal q)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ py *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ pz
    refine ⟨e₅, C_δ * 2 ^ e₅ * C_R * M_Y ^ py * M_Z ^ pz, he₅.le, by positivity, A₅,
      fun j ↦ by
        dsimp [A₅]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC_δ.le (Real.rpow_nonneg (hR_pos j).le _))
          (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
          (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₅ j * 2 ^ e₅ * R j ^ (-e₅) =
          (C_δ * 2 ^ e₅) *
            R j ^ (-e₅ + 3 * (r - 2) * (6 - q) / (r * (6 + q)) + py * β + pz * γ) *
            annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by
        dsimp [A₅]
        rw [lpNorm_v_rpow_eq (β := β) hRj, lpNorm_theta_sub_rpow_eq (γ := γ) hRj]
        calc C_δ * R j ^ (3 * (r - 2) * (6 - q) / (r * (6 + q))) *
              (R j ^ (β * py) * annularY β q (R j) v ^ py) *
              (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) * 2 ^ e₅ * R j ^ (-e₅)
            = (C_δ * 2 ^ e₅) *
                (R j ^ (3 * (r - 2) * (6 - q) / (r * (6 + q))) *
                  R j ^ (β * py) * R j ^ (γ * pz) * R j ^ (-e₅)) *
                annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by ring
          _ = (C_δ * 2 ^ e₅) *
                R j ^ (-e₅ + 3 * (r - 2) * (6 - q) / (r * (6 + q)) + py * β + pz * γ) *
                annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by
              rw [rpow_four_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (Real.rpow_nonneg (annularY_nonneg hRj.le v) _)
        (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _) le_rfl (hCR j)
        (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hpy.le)
        (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hpz.le)
    · have hbase := hJ5 (hR_pos j) hs hst ht hv hθ
      have hnonneg : 0 ≤ δ * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
          (volume.restrict (annulusSet (R j) t)) ^ 2 := by positivity
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₅, e₅, py, pz]
      linarith
  · have h6r_pos : 0 < 6 - r := by linarith
    obtain ⟨C_δ, hC_δ, hJ5⟩ := exists_termJ5_le_young_right hq2 hq.2 hr.1 hr2 hδ
    let e₅ : ℝ := 2 * (6 - r) / (6 + r)
    let py : ℝ := 2 * (6 - r) / (6 + r)
    let pz : ℝ := 4 * r / (6 + r)
    have h6pr : 0 < 6 + r := by linarith
    have he₅ : 0 < e₅ := by dsimp [e₅]; positivity
    have hpy : 0 < py := by dsimp [py]; positivity
    have hpz : 0 < pz := by dsimp [pz]; positivity
    have hexp_eq : -e₅ + 3 * (q - 2) * (6 - r) / (q * (6 + r)) + py * β + pz * γ =
        (2 * (6 - r) / (6 + r)) * (β + (2 * r / (6 - r)) * γ - (6 - q) / (2 * q)) := by
      dsimp [e₅, py, pz]
      field_simp
      ring
    have hexp_le : -e₅ + 3 * (q - 2) * (6 - r) / (q * (6 + r)) + py * β + pz * γ ≤ 0 := by
      rw [hexp_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₅ : ℕ → ℝ := fun j ↦
      C_δ * R j ^ (3 * (q - 2) * (6 - r) / (q * (6 + r))) *
        MeasureTheory.lpNorm v (ENNReal.ofReal q)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ py *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j))) ^ pz
    refine ⟨e₅, C_δ * 2 ^ e₅ * C_R * M_Y ^ py * M_Z ^ pz, he₅.le, by positivity, A₅,
      fun j ↦ by
        dsimp [A₅]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC_δ.le (Real.rpow_nonneg (hR_pos j).le _))
          (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _))
          (Real.rpow_nonneg MeasureTheory.lpNorm_nonneg _),
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₅ j * 2 ^ e₅ * R j ^ (-e₅) =
          (C_δ * 2 ^ e₅) *
            R j ^ (-e₅ + 3 * (q - 2) * (6 - r) / (q * (6 + r)) + py * β + pz * γ) *
            annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by
        dsimp [A₅]
        rw [lpNorm_v_rpow_eq (β := β) hRj, lpNorm_theta_sub_rpow_eq (γ := γ) hRj]
        calc C_δ * R j ^ (3 * (q - 2) * (6 - r) / (q * (6 + r))) *
              (R j ^ (β * py) * annularY β q (R j) v ^ py) *
              (R j ^ (γ * pz) * annularZBar γ r (R j) θ ^ pz) * 2 ^ e₅ * R j ^ (-e₅)
            = (C_δ * 2 ^ e₅) *
                (R j ^ (3 * (q - 2) * (6 - r) / (q * (6 + r))) *
                  R j ^ (β * py) * R j ^ (γ * pz) * R j ^ (-e₅)) *
                annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by ring
          _ = (C_δ * 2 ^ e₅) *
                R j ^ (-e₅ + 3 * (q - 2) * (6 - r) / (q * (6 + r)) + py * β + pz * γ) *
                annularY β q (R j) v ^ py * annularZBar γ r (R j) θ ^ pz := by
              rw [rpow_four_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (Real.rpow_nonneg (annularY_nonneg hRj.le v) _)
        (Real.rpow_nonneg (annularZBar_nonneg hRj.le θ) _) le_rfl (hCR j)
        (Real.rpow_le_rpow (annularY_nonneg hRj.le v) (hY_bdd j) hpy.le)
        (Real.rpow_le_rpow (annularZBar_nonneg hRj.le θ) (hZ_bdd j) hpz.le)
    · have hbase := hJ5 (hR_pos j) hs hst ht hv hθ
      have hnonneg : 0 ≤ δ * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 :=
        by positivity
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₅, e₅, py, pz]
      linarith
  · obtain ⟨C_ge, hC_ge, hJ5⟩ := exists_termJ5_le_of_ge_two hq2 hq.2 hr2 hr.2
    have hexp_id : -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) = -(3 / q + 3 / r - 2) := by ring
    have hexp_le : -(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) + β + γ ≤ 0 := by linarith [hcond, hexp_id]
    obtain ⟨C_R, _, hCR⟩ := exists_rpow_le_const_of_nonpos hR_top hexp_le
    let A₅ : ℕ → ℝ := fun j ↦
      C_ge * R j ^ (3 * (1 - 1 / q - 1 / r)) *
        MeasureTheory.lpNorm v (ENNReal.ofReal q)
          (volume.restrict (annulusSet (R j) (2 * R j))) *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet (R j) (2 * R j)))
    refine ⟨1, C_ge * 2 * C_R * M_Y * M_Z, zero_le_one, by positivity, A₅,
      fun j ↦ by
        dsimp [A₅]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC_ge.le (Real.rpow_nonneg (hR_pos j).le _))
          MeasureTheory.lpNorm_nonneg) MeasureTheory.lpNorm_nonneg,
      fun j ↦ ?_, fun j {s t} hs hst ht ↦ ?_⟩
    · have hRj := hR_pos j
      have hrew : A₅ j * (2 : ℝ) ^ (1 : ℝ) * R j ^ (-(1 : ℝ)) =
          (C_ge * 2) * R j ^ (-(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) + β + γ) *
            annularY β q (R j) v * annularZBar γ r (R j) θ := by
        dsimp [A₅]
        rw [lpNorm_v_eq_rpow_annularY (β := β) hRj,
          lpNorm_theta_sub_eq_rpow_annularZBar (γ := γ) hRj, Real.rpow_one]
        calc C_ge * R j ^ (3 * (1 - 1 / q - 1 / r)) * (R j ^ β * annularY β q (R j) v) *
              (R j ^ γ * annularZBar γ r (R j) θ) * 2 * R j ^ (-(1 : ℝ))
            = (C_ge * 2) *
                (R j ^ (3 * (1 - 1 / q - 1 / r)) * R j ^ β * R j ^ γ * R j ^ (-(1 : ℝ))) *
                annularY β q (R j) v * annularZBar γ r (R j) θ := by ring
          _ = (C_ge * 2) * R j ^ (-(1 : ℝ) + 3 * (1 - 1 / q - 1 / r) + β + γ) *
                annularY β q (R j) v * annularZBar γ r (R j) θ := by
              rw [rpow_four_mul hRj]
              congr 4; ring
      rw [hrew]
      exact mul_four_le_of_nonneg (by positivity) (Real.rpow_nonneg hRj.le _)
        (annularY_nonneg hRj.le v) (annularZBar_nonneg hRj.le θ) le_rfl (hCR j) (hY_bdd j)
        (hZ_bdd j)
    · have hbase := hJ5 (hR_pos j) hs hst ht hv hθ
      rw [Real.rpow_one]
      have hnonneg : 0 ≤ δ * MeasureTheory.lpNorm v 6 (volume.restrict (annulusSet (R j) t)) ^ 2 +
          δ * MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean (R j) θ) 6
            (volume.restrict (annulusSet (R j) t)) ^ 2 := by positivity
      simp only [div_mul_eq_mul_div] at hbase
      dsimp [A₅]
      linarith

lemma regimeA1To9_branches {p q r α β γ : ℝ} (hA : IsRegimeA1To9 p q r α β γ) :
    ((q < 2 * conjExp p ∧ α + ((4 * p - 6) * q / ((6 - q) * p)) * β ≤ 1) ∨
      (2 * conjExp p ≤ q ∧ α + 2 * β ≤ 3 / p + 6 / q - 2)) ∧
    ((r < 2 * conjExp p ∧ α + ((4 * p - 6) * r / ((6 - r) * p)) * γ ≤ 1) ∨
      (2 * conjExp p ≤ r ∧ α + 2 * γ ≤ 3 / p + 6 / r - 2)) ∧
    ((q < 2 ∧ r < 2 ∧ (2 * q / (6 - q)) * β + (2 * r / (6 - r)) * γ ≤ 1) ∨
      (q < 2 ∧ 2 ≤ r ∧ (2 * q / (6 - q)) * β + γ ≤ (6 - r) / (2 * r)) ∨
      (2 ≤ q ∧ r < 2 ∧ β + (2 * r / (6 - r)) * γ ≤ (6 - q) / (2 * q)) ∨
      (2 ≤ q ∧ 2 ≤ r ∧ β + γ ≤ 3 / q + 3 / r - 2)) := by
  have h2p'_of : 3 ≤ p → 2 < 2 * conjExp p := fun hp3 ↦ by
    have hp1 : 0 < p - 1 := by linarith
    have : 1 < conjExp p := by rw [conjExp_def]; exact (one_lt_div hp1).mpr (by linarith)
    linarith
  rcases hA with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact ⟨Or.inl ⟨h1.2.1.2.trans (h2p'_of h1.1.1), h1.2.2.2.1⟩,
      Or.inl ⟨h1.2.2.1.2.trans (h2p'_of h1.1.1), h1.2.2.2.2.1⟩,
      Or.inl ⟨h1.2.1.2, h1.2.2.1.2, h1.2.2.2.2.2⟩⟩
  · exact ⟨Or.inl ⟨h2.2.1.2.trans (h2p'_of h2.1.1), h2.2.2.2.1⟩,
      Or.inl ⟨h2.2.2.1.2, h2.2.2.2.2.1⟩,
      Or.inr (Or.inl ⟨h2.2.1.2, h2.2.2.1.1, h2.2.2.2.2.2⟩)⟩
  · exact ⟨Or.inl ⟨h3.2.1.2.trans (h2p'_of h3.1.1), h3.2.2.2.1⟩,
      Or.inr ⟨h3.2.2.1.1, h3.2.2.2.2.1⟩,
      Or.inr (Or.inl ⟨h3.2.1.2, (two_le_two_mul_conjExp (by linarith [h3.1.1])).trans h3.2.2.1.1,
        h3.2.2.2.2.2⟩)⟩
  · exact ⟨Or.inl ⟨h4.2.1.2, h4.2.2.2.1⟩,
      Or.inl ⟨h4.2.2.1.2.trans (h2p'_of h4.1.1), h4.2.2.2.2.1⟩,
      Or.inr (Or.inr (Or.inl ⟨h4.2.1.1, h4.2.2.1.2, h4.2.2.2.2.2⟩))⟩
  · exact ⟨Or.inl ⟨h5.2.1.2, h5.2.2.2.1⟩,
      Or.inl ⟨h5.2.2.1.2, h5.2.2.2.2.1⟩,
      Or.inr (Or.inr (Or.inr ⟨h5.2.1.1, h5.2.2.1.1, h5.2.2.2.2.2.le⟩))⟩
  · exact ⟨Or.inl ⟨h6.2.1.2, h6.2.2.2.1⟩,
      Or.inr ⟨h6.2.2.1.1, h6.2.2.2.2.1⟩,
      Or.inr (Or.inr (Or.inr ⟨h6.2.1.1,
        (two_le_two_mul_conjExp (by linarith [h6.1.1])).trans h6.2.2.1.1, h6.2.2.2.2.2.le⟩))⟩
  · exact ⟨Or.inr ⟨h7.2.1.1, h7.2.2.2.1⟩,
      Or.inl ⟨h7.2.2.1.2.trans (h2p'_of h7.1.1), h7.2.2.2.2.1⟩,
      Or.inr (Or.inr (Or.inl ⟨(two_le_two_mul_conjExp (by linarith [h7.1.1])).trans h7.2.1.1,
        h7.2.2.1.2, h7.2.2.2.2.2⟩))⟩
  · exact ⟨Or.inr ⟨h8.2.1.1, h8.2.2.2.1⟩,
      Or.inl ⟨h8.2.2.1.2, h8.2.2.2.2.1⟩,
      Or.inr (Or.inr (Or.inr ⟨(two_le_two_mul_conjExp (by linarith [h8.1.1])).trans h8.2.1.1,
        h8.2.2.1.1, h8.2.2.2.2.2.le⟩))⟩
  · exact ⟨Or.inr ⟨h9.2.1.1, h9.2.2.2.1⟩,
      Or.inr ⟨h9.2.2.1.1, h9.2.2.2.2.1⟩,
      Or.inr (Or.inr (Or.inr ⟨(two_le_two_mul_conjExp (by linarith [h9.1.1])).trans h9.2.1.1,
        (two_le_two_mul_conjExp (by linarith [h9.1.1])).trans h9.2.2.1.1, h9.2.2.2.2.2.le⟩))⟩

end Stage1Bounds

end Papers.arxiv_2504_17285

end
end
