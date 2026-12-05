module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2509_19177.GeneratorDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Taylor-Factor, Rate-Exponent, and Local-Boundedness Errata for arXiv:2509.19177v1

This module formalizes general Lyapunov negation and Dirac-measure helpers (including
`integral_smul_dirac`) together with
counterexamples demonstrating mathematical discrepancies in Yana Mokanu, *On ergodic property
of some Lévy-type processes in $\mathbb{R}^d$* (`arXiv:2509.19177v1`):

1. **Second-order Taylor factor (`erratum_taylor_factor_counterexample`)**: the factor $p/4$ in
   the small-ball remainder estimate should be $p/2$ because
   $\int_0^1 (1 - \theta)\,\mathrm{d}\theta = 1/2$ is already included in Taylor's integral
   remainder.
2. **Upper exponent constraint $\gamma \le p$ (`erratum_rate_exponent_counterexample`,
   `erratum_ball_rate_exponent_counterexample`)**: when $\gamma > p$, $u \mapsto K u^{\gamma/p}$
   has exponent $> 1$ and is strictly convex rather than concave, violating `IsLyapunovRateFun`
   and `IsGeneratorLyapunov`.
3. **Local closed-ball upper boundedness (`erratum_local_boundedness_counterexample`)**:
   pointwise finiteness of $LV(x)$ combined with `(A1')`, `(A1'')`, and the asymptotic cobounded
   estimates does not automatically imply $\sup_{x \in \overline{B}(0, R)} LV(x) < \infty$ when
   uncompensated large-jump tails vary singular-in-amplitude near the origin.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_19177

/-! ### 1. General Lyapunov Negation and Measure Helpers -/

section Helpers

private lemma cobounded_neBot_dim {d : ℕ} (hd : 0 < d) :
    (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := by
  rw [Filter.hasBasis_cobounded_norm.neBot_iff]
  intro R _
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  refine ⟨(max R 0) • e, ?_⟩
  rw [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (le_max_right R 0),
    show ‖e‖ = 1 by simp [e], mul_one]
  exact le_max_left R 0

private lemma eventually_norm_gt_cobounded {d : ℕ} (R : ℝ) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)), R < ‖x‖ :=
  tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)

/-- Directional cosine `angleCos x (c • x)` equals `-1` when `x ≠ 0` and `c < 0`. -/
lemma angleCos_smul_self_of_neg {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) {c : ℝ} (hc : c < 0) :
    angleCos x (c • x) = -1 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hunit : unitVec (c • x) = -unitVec x := by
    rw [unitVec_apply, unitVec_apply, norm_smul, Real.norm_eq_abs, abs_of_neg hc, smul_smul,
      ← neg_smul]
    congr 1; field_simp [hc.ne, hx0.ne']
  rw [angleCos_apply, hunit, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_unitVec_of_ne_zero hx, one_pow]

/-- If `L V x → +∞` as `‖x‖ → ∞` in positive dimension, then `IsGeneratorLyapunov L V f K_set C`
fails for every rate function `f`, compact set `K_set`, and constant `C`. -/
lemma not_isGeneratorLyapunov_of_tendsto_atTop {d : ℕ} (hd : 0 < d)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : Tendsto (L V) (cobounded (EuclideanSpace ℝ (Fin d))) atTop) :
    ∀ (f : ℝ → ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      ¬ IsGeneratorLyapunov L V f K_set C := by
  intro f _ C h
  obtain ⟨_, hV1, _, _, _, _, hf, _, hLV, _⟩ := h
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  obtain ⟨x, hx⟩ := (hL.eventually (eventually_gt_atTop C)).exists
  linarith [hf.pos (hV1 x), hLV x]

/-- If `V x → +∞` and `L V x → 0` as `‖x‖ → ∞` in positive dimension, then
`IsGeneratorLyapunov L V f K_set C` fails for every rate function `f`, compact set `K_set`,
and constant `C`. -/
lemma not_isGeneratorLyapunov_of_tendsto_zero {d : ℕ} (hd : 0 < d)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_top : Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    (hL : Tendsto (L V) (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0)) :
    ∀ (f : ℝ → ℝ) (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      ¬ IsGeneratorLyapunov L V f K_set C := by
  intro f K_set C h
  have hM1 : 1 ≤ 1 + sInf (V '' K_setᶜ) := by linarith [h.one_le_sInf]
  obtain ⟨_, hV1, _, _, _, _, hf, hC, hLV, h2C⟩ := h
  have hL_lt : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), L V x < -C :=
    (hV_top.eventually (eventually_ge_atTop (1 + sInf (V '' K_setᶜ)))).mono fun x hx ↦ by
      linarith [hf.monotoneOn hM1 (hV1 x) hx, hLV x]
  have hL_gt : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), -C < L V x :=
    hL.eventually (isOpen_Ioi.mem_nhds (by linarith : -C < 0))
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  obtain ⟨x, hx1, hx2⟩ := (hL_lt.and hL_gt).exists
  linarith

/-- If `V x → +∞` and eventually `m * V x ^ θ ≤ L V x` with `θ > 0` and `-K < m`, then
`IsGeneratorLyapunov L V (fun u ↦ K * u ^ θ) K_set C` fails for every `K_set` and `C`. -/
lemma not_isGeneratorLyapunov_of_eventually_mul_le {d : ℕ} (hd : 0 < d)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_top : Tendsto V (cobounded (EuclideanSpace ℝ (Fin d))) atTop)
    {K θ m : ℝ} (hθ : 0 < θ) (hm : -K < m)
    (hle : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), m * V x ^ θ ≤ L V x) :
    ∀ (K_set : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      ¬ IsGeneratorLyapunov L V (fun u : ℝ ↦ K * u ^ θ) K_set C := by
  intro _ C h
  obtain ⟨_, _, _, _, _, _, _, _, hLV, _⟩ := h
  have htop : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (K + m) * V x ^ θ)
      (cobounded (EuclideanSpace ℝ (Fin d))) atTop :=
    ((tendsto_rpow_atTop hθ).comp hV_top).const_mul_atTop (by linarith)
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  obtain ⟨x, hx_le, hx_gt⟩ := (hle.and (htop.eventually (eventually_gt_atTop C))).exists
  linarith [hLV x]

/-- A weighted Dirac measure `ENNReal.ofReal w • Measure.dirac a` is a Lévy measure whenever
`w = 0` or `a ≠ 0`. -/
lemma isLevyMeasure_smul_dirac {d : ℕ} {w : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (ha : w = 0 ∨ a ≠ 0) :
    IsLevyMeasure (ENNReal.ofReal w • Measure.dirac a) := by
  rcases ha with rfl | ha0
  · rw [ENNReal.ofReal_zero, zero_smul]
    exact isLevyMeasure_zero
  · refine ⟨?_, ?_⟩
    · simp [Measure.dirac_apply' a isClosed_singleton.measurableSet,
        Set.indicator_of_notMem (fun h ↦ ha0 (Set.mem_singleton_iff.mp h))]
    · rw [lintegral_smul_measure, lintegral_dirac]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- A symmetric weighted two-point Dirac measure `ENNReal.ofReal w • (δ_a + δ_{-a})` is a Lévy
measure whenever `a ≠ 0`. -/
lemma isLevyMeasure_symm_dirac {d : ℕ} (w : ℝ) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ≠ 0) :
    IsLevyMeasure (ENNReal.ofReal w • (Measure.dirac a + Measure.dirac (-a))) := by
  refine ⟨?_, ?_⟩
  · simp [Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      Set.indicator_of_notMem (fun h ↦ ha (Set.mem_singleton_iff.mp h)),
      Set.indicator_of_notMem (fun h ↦ neg_ne_zero.mpr ha (Set.mem_singleton_iff.mp h))]
  · rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

/-- Set integral against `ENNReal.ofReal w • Measure.dirac a` when `a ∈ s`. -/
lemma setIntegral_smul_dirac_of_mem {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : ℝ} (hw : 0 ≤ w) {a : EuclideanSpace ℝ (Fin d)}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (ha : a ∈ s)
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ u in s, g u ∂(ENNReal.ofReal w • Measure.dirac a) = w • g a := by
  rw [← integral_indicator hs, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw,
    Set.indicator_of_mem ha]

/-- Set integral against `ENNReal.ofReal w • Measure.dirac a` when `a ∉ s`. -/
lemma setIntegral_smul_dirac_of_notMem {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : ℝ} (hw : 0 ≤ w) {a : EuclideanSpace ℝ (Fin d)}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (ha : a ∉ s)
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ u in s, g u ∂(ENNReal.ofReal w • Measure.dirac a) = 0 := by
  rw [← integral_indicator hs, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw,
    Set.indicator_of_notMem ha, smul_zero]

/-- Full-space integral against `ENNReal.ofReal w • Measure.dirac a` for `0 ≤ w`. -/
lemma integral_smul_dirac {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : ℝ} (hw : 0 ≤ w) (a : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ u, g u ∂(ENNReal.ofReal w • Measure.dirac a) = w • g a := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw]

/-- Set integral against `ENNReal.ofReal w • (δ_a + δ_{-a})` when both `a ∈ s` and `-a ∈ s`. -/
lemma setIntegral_symm_dirac_of_mem {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : ℝ} (hw : 0 ≤ w) {a : EuclideanSpace ℝ (Fin d)}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (ha1 : a ∈ s) (ha2 : -a ∈ s)
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ u in s, g u ∂(ENNReal.ofReal w • (Measure.dirac a + Measure.dirac (-a))) =
      w • (g a + g (-a)) := by
  rw [← integral_indicator hs, integral_smul_measure, ENNReal.toReal_ofReal hw,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, Set.indicator_of_mem ha1, Set.indicator_of_mem ha2]

/-- Set integral against `ENNReal.ofReal w • (δ_a + δ_{-a})` when `a ∉ s` and `-a ∉ s`. -/
lemma setIntegral_symm_dirac_of_notMem {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : ℝ} (hw : 0 ≤ w) {a : EuclideanSpace ℝ (Fin d)}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (ha1 : a ∉ s) (ha2 : -a ∉ s)
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ u in s, g u ∂(ENNReal.ofReal w • (Measure.dirac a + Measure.dirac (-a))) = 0 := by
  rw [← integral_indicator hs, integral_smul_measure, ENNReal.toReal_ofReal hw,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, Set.indicator_of_notMem ha1, Set.indicator_of_notMem ha2,
    add_zero, smul_zero]

/-- If `num x = 0` eventually along `cobounded`, then the `ENNReal` ratio `limsup` is `0`. -/
lemma limsup_ofReal_div_eq_zero_of_eventually_zero {d : ℕ} (hd : 0 < d)
    (num den : EuclideanSpace ℝ (Fin d) → ℝ)
    (h0 : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)), num x = 0) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x))
      (cobounded (EuclideanSpace ℝ (Fin d))) = 0 := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  have hev : (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x)) =ᶠ[
      cobounded (EuclideanSpace ℝ (Fin d))] fun _ ↦ (0 : ℝ≥0∞) :=
    h0.mono fun x hx ↦ by simp [hx]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- If `ENNReal.ofReal (num x) / ENNReal.ofReal (den x) = ENNReal.ofReal c` eventually along
`cobounded`, then its `limsup` equals `ENNReal.ofReal c`. -/
lemma limsup_ofReal_div_eq_of_eventually_eq {d : ℕ} (hd : 0 < d)
    (num den : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (hc : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (num x) / ENNReal.ofReal (den x) = ENNReal.ofReal c) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x))
      (cobounded (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal c := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  rw [Filter.limsup_congr hc, Filter.limsup_const]

/-- If `ENNReal.ofReal (num x) / ENNReal.ofReal (den x) ≤ ENNReal.ofReal (bound x)` eventually
and `bound x → 0` along `cobounded`, then the `limsup` is `0`. -/
lemma limsup_ofReal_div_eq_zero_of_tendsto {d : ℕ} (hd : 0 < d)
    (num den bound : EuclideanSpace ℝ (Fin d) → ℝ)
    (hle : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (num x) / ENNReal.ofReal (den x) ≤ ENNReal.ofReal (bound x))
    (htend : Tendsto bound (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0)) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (num x) / ENNReal.ofReal (den x))
      (cobounded (EuclideanSpace ℝ (Fin d))) = 0 := by
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim hd
  have htend_enn : Tendsto (fun x ↦ ENNReal.ofReal (bound x))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp htend
    rwa [ENNReal.ofReal_zero] at h
  exact le_zero_iff.mp ((Filter.limsup_le_limsup hle).trans_eq htend_enn.limsup_eq)

/-- Symmetric two-point jump measure $w (\delta_{r e_0} + \delta_{-r e_0})$ on $\mathbb{R}^1$. -/
@[expose] def symmDirac1D (w r : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal w •
    (Measure.dirac (EuclideanSpace.single 0 r) + Measure.dirac (-EuclideanSpace.single 0 r))

/-- Definitional unfolding of `symmDirac1D`. -/
theorem symmDirac1D_def (w r : ℝ) :
    symmDirac1D w r = ENNReal.ofReal w •
      (Measure.dirac (EuclideanSpace.single 0 r) + Measure.dirac (-EuclideanSpace.single 0 r)) :=
  rfl

/-- Pointwise evaluation of `symmDirac1D`. -/
@[simp, grind =]
theorem symmDirac1D_apply (w r : ℝ) :
    symmDirac1D w r = ENNReal.ofReal w •
      (Measure.dirac (EuclideanSpace.single 0 r) + Measure.dirac (-EuclideanSpace.single 0 r)) :=
  rfl

/-- For `0 < r`, `symmDirac1D w r` is a Lévy measure on $\mathbb{R}^1$. -/
lemma isLevyMeasure_symmDirac1D (w : ℝ) {r : ℝ} (hr : 0 < r) :
    IsLevyMeasure (symmDirac1D w r) :=
  isLevyMeasure_symm_dirac w (by rw [← norm_ne_zero_iff]; simp [hr.ne'])

/-- The canonical $1/2$-power radial Lyapunov function belongs to `levyTypeDomain` for any
1D symmetric two-point kernel `x ↦ symmDirac1D (w x) r` (`0 < r`). -/
lemma mem_levyTypeDomain_symmDirac1D {w : EuclideanSpace ℝ (Fin 1) → ℝ}
    {r : ℝ} (hr : 0 < r) :
    radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 1 (1 / 2)) ∈
      levyTypeDomain (fun x ↦ symmDirac1D (w x) r) := by
  rw [mem_levyTypeDomain_radialPowerLyapunov_iff (by norm_num)
    (fun x ↦ isLevyMeasure_symmDirac1D (w x) hr)
    (isRadialCutoff_canonicalRadialCutoff (by norm_num))]
  intro x
  exact ((integrable_dirac eNorm_lt_top).add_measure
    (integrable_dirac eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top |>.integrableOn

/-- Exact evaluation of `phiBig`, `phiLarge`, `phiBallPos`, `phiBallNeg`, and `phiDrift`
for `x ↦ symmDirac1D (w x) r` when `0 < r ≤ 1` and `1 < ‖x‖`. -/
lemma symmDirac1D_growth_of_ge {w : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hw : ∀ x, 0 ≤ w x) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    phiBig (fun y ↦ symmDirac1D (w y) r) (1 / 2) (1 / 2) x = 0 ∧
    phiLarge (fun y ↦ symmDirac1D (w y) r) (1 / 2) x = 0 ∧
    phiBallPos (fun y ↦ symmDirac1D (w y) r) (1 / 2) (1 / 2) x =
      2 * w x * r ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) ∧
    phiBallNeg (fun y ↦ symmDirac1D (w y) r) (1 / 2) (1 / 2) x =
      2 * w x * r ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) ∧
    (r = 1 → phiDrift 0 (fun y ↦ symmDirac1D (w y) r) (1 / 2) x =
      2 * w x * ‖x‖ ^ (-(1 / 2 : ℝ))) ∧
    (r < 1 → phiDrift 0 (fun y ↦ symmDirac1D (w y) r) (1 / 2) x = 0) := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have he_norm : ‖e‖ = r := by simp [e, abs_of_pos hr0]
  have he0 : e ≠ 0 := by rw [← norm_ne_zero_iff, he_norm]; exact hr0.ne'
  have h1 : (1 : ℝ) < ‖x‖ ^ (1 / 2 : ℝ) := Real.one_lt_rpow hx (by norm_num)
  have hcos1 : angleCos x e ^ 2 = 1 := angleCos_sq_eq_one_of_dim_one hx0 he0
  have hcos2 : angleCos x (-e) ^ 2 = 1 := by rw [angleCos_neg_right, neg_sq, hcos1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [phiBig_apply, symmDirac1D_apply, setIntegral_symm_dirac_of_notMem (hw x)
      (measurableSet_annulus0 _ _) (fun h ↦ by rw [mem_annulus0_iff, he_norm] at h; linarith)
      (fun h ↦ by rw [mem_annulus0_iff, norm_neg, he_norm] at h; linarith), mul_zero]
  · rw [phiLarge_apply, symmDirac1D_apply, setIntegral_symm_dirac_of_notMem (hw x)
      (measurableSet_complBall0 _) (fun h ↦ by rw [mem_complBall0_iff, he_norm] at h; linarith)
      (fun h ↦ by rw [mem_complBall0_iff, norm_neg, he_norm] at h; linarith)]
  · rw [phiBallPos_apply, symmDirac1D_apply, setIntegral_symm_dirac_of_mem (hw x)
      (measurableSet_openBall0 _) (by rw [mem_openBall0_iff, he_norm]; linarith)
      (by rw [mem_openBall0_iff, norm_neg, he_norm]; linarith), norm_neg, he_norm, smul_eq_mul]
    norm_num; ring
  · rw [phiBallNeg_apply, symmDirac1D_apply, setIntegral_symm_dirac_of_mem (hw x)
      (measurableSet_openBall0 _) (by rw [mem_openBall0_iff, he_norm]; linarith)
      (by rw [mem_openBall0_iff, norm_neg, he_norm]; linarith),
      norm_neg, he_norm, hcos1, hcos2, smul_eq_mul]
    norm_num; ring
  · rintro rfl
    rw [phiDrift_apply, symmDirac1D_apply, setIntegral_symm_dirac_of_mem (hw x)
      (measurableSet_annulus0 1 ‖x‖) (by rw [mem_annulus0_iff, he_norm]; exact ⟨le_rfl, hx⟩)
      (by rw [mem_annulus0_iff, norm_neg, he_norm]; exact ⟨le_rfl, hx⟩),
      norm_neg, he_norm, Pi.zero_apply, norm_zero]
    simp only [smul_eq_mul]; rw [max_eq_right (mul_nonneg (hw x) (by norm_num))]; norm_num; ring
  · intro hr_lt
    rw [phiDrift_apply, symmDirac1D_apply, setIntegral_symm_dirac_of_notMem (hw x)
      (measurableSet_annulus0 1 ‖x‖) (fun h ↦ by rw [mem_annulus0_iff, he_norm] at h; linarith)
      (fun h ↦ by rw [mem_annulus0_iff, norm_neg, he_norm] at h; linarith)]
    simp

end Helpers

/-! ### 2. Counterexample 1: Second-Order Taylor Factor ($p/4$ vs $p/2$) -/

section TaylorFactorCounterexample

private def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-(x 1), x 0]
  invFun x := WithLp.toLp 2 ![x 1, -(x 0)]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]; ring

private lemma inner_self_rot90 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rot90 x⟫ = 0 := by
  rw [PiLp.inner_apply]; simp [rot90, Fin.sum_univ_two]; ring

private def chi1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max (0 : ℝ) (min 1 (‖x‖ - 16))
private lemma chi1_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ chi1 x := le_max_left _ _
private lemma chi1_le_one (x : EuclideanSpace ℝ (Fin 2)) : chi1 x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
private lemma chi1_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 16) : chi1 x = 0 := by
  simp only [chi1, min_eq_right (by linarith : ‖x‖ - 16 ≤ 1), max_eq_left_iff]; linarith
private lemma chi1_eq_one {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) : chi1 x = 1 := by
  simp only [chi1, min_eq_left (by linarith : 1 ≤ ‖x‖ - 16)]; norm_num
private lemma continuous_chi1 : Continuous chi1 := by unfold chi1; fun_prop

/-- Drift vector field for the 2D Taylor-factor counterexample. -/
def drift1 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(chi1 x * (max 1 ‖x‖) ^ (-(1 / 4 : ℝ))) • x

private def jumpVec1 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) * chi1 x * (max 1 ‖x‖)⁻¹) • rot90 x

private def jumpWt1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 12 * chi1 x * ‖x‖ ^ (7 / 4 : ℝ)

/-- Jump kernel for the 2D Taylor-factor counterexample. -/
def kernel1 (x : EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (jumpWt1 x) • Measure.dirac (jumpVec1 x)

private lemma continuous_drift1 : Continuous drift1 := by
  unfold drift1
  exact (continuous_chi1.mul ((continuous_const.max continuous_norm).rpow_const fun x ↦
    Or.inl (by linarith [le_max_left (1 : ℝ) ‖x‖]))).neg.smul continuous_id

private lemma continuous_jumpVec1 : Continuous jumpVec1 := by
  unfold jumpVec1
  exact ((continuous_const.mul continuous_chi1).mul ((continuous_const.max continuous_norm).inv₀
    fun x ↦ by linarith [le_max_left (1 : ℝ) ‖x‖])).smul rot90.continuous

private lemma continuous_jumpWt1 : Continuous jumpWt1 := by
  unfold jumpWt1
  exact (continuous_const.mul continuous_chi1).mul
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num))

private lemma jumpWt1_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ jumpWt1 x :=
  mul_nonneg (mul_nonneg (by norm_num) (chi1_nonneg x)) (Real.rpow_nonneg (norm_nonneg x) _)

private lemma jumpWt1_le (x : EuclideanSpace ℝ (Fin 2)) : jumpWt1 x ≤ 12 * ‖x‖ ^ (7 / 4 : ℝ) := by
  rw [jumpWt1]
  have h1 : 12 * chi1 x ≤ 12 * 1 := mul_le_mul_of_nonneg_left (chi1_le_one x) (by norm_num)
  nlinarith [Real.rpow_nonneg (norm_nonneg x) (7 / 4 : ℝ)]

private lemma norm_drift1_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖drift1 x‖ ≤ (max 1 ‖x‖) ^ (3 / 4 : ℝ) := by
  set M : ℝ := max 1 ‖x‖
  have hM0 : 0 < M := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  rw [drift1, norm_smul, norm_neg, Real.norm_of_nonneg
    (mul_nonneg (chi1_nonneg x) (Real.rpow_nonneg hM0.le _))]
  have hpow : M ^ (-(1 / 4 : ℝ)) * M = M ^ (3 / 4 : ℝ) := by
    nth_rw 2 [← Real.rpow_one M]; rw [← Real.rpow_add hM0]; norm_num
  calc chi1 x * M ^ (-(1 / 4 : ℝ)) * ‖x‖ ≤ 1 * M ^ (-(1 / 4 : ℝ)) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_right (chi1_le_one x) (Real.rpow_nonneg hM0.le _))
        (le_max_right 1 ‖x‖) (norm_nonneg x) (by positivity)
    _ = M ^ (3 / 4 : ℝ) := by linarith

private lemma norm_jumpVec1_le_half (x : EuclideanSpace ℝ (Fin 2)) : ‖jumpVec1 x‖ ≤ 1 / 2 := by
  set M : ℝ := max 1 ‖x‖
  have hM0 : 0 < M := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  rw [jumpVec1, norm_smul, rot90.norm_map, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (chi1_nonneg x)) (inv_nonneg.mpr hM0.le))]
  have h1 : chi1 x * (M⁻¹ * ‖x‖) ≤ 1 * 1 :=
    mul_le_mul (chi1_le_one x) ((inv_mul_le_one₀ hM0).mpr (le_max_right 1 ‖x‖))
      (mul_nonneg (inv_nonneg.mpr hM0.le) (norm_nonneg x)) zero_le_one
  linarith

private lemma norm_jumpVec1_lt_one (x : EuclideanSpace ℝ (Fin 2)) : ‖jumpVec1 x‖ < 1 :=
  (norm_jumpVec1_le_half x).trans_lt (by norm_num)

private lemma norm_jumpVec1_of_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) :
    ‖jumpVec1 x‖ = 1 / 2 := by
  have hx0 : 0 < ‖x‖ := by linarith
  rw [jumpVec1, norm_smul, rot90.norm_map, max_eq_right (by linarith : 1 ≤ ‖x‖),
    chi1_eq_one hx, mul_one,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hx0.le)),
    mul_assoc, inv_mul_cancel₀ hx0.ne', mul_one]

private lemma inner_self_jumpVec1 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, jumpVec1 x⟫ = 0 := by
  rw [jumpVec1, inner_smul_right, inner_self_rot90, mul_zero]

private lemma isLevyMeasure_kernel1 (x : EuclideanSpace ℝ (Fin 2)) :
    IsLevyMeasure (kernel1 x) := by
  refine isLevyMeasure_smul_dirac ?_
  by_cases h : ‖x‖ ≤ 16
  · left; simp [jumpWt1, chi1_eq_zero h]
  · right
    have hx : 16 < ‖x‖ := not_le.mp h
    have hM0 : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
    have hchi : 0 < chi1 x := by
      simp only [chi1, lt_max_iff, lt_min_iff]; right; constructor <;> linarith
    rw [← norm_ne_zero_iff, jumpVec1, norm_smul, rot90.norm_map, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (chi1_nonneg x)) (inv_nonneg.mpr hM0.le))]
    exact (mul_pos (mul_pos (mul_pos (by norm_num) hchi) (inv_pos.mpr hM0)) (by linarith)).ne'

private lemma mem_levyTypeDomain_kernel1 :
    radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 2 (1 / 2)) ∈ levyTypeDomain kernel1 := by
  rw [mem_levyTypeDomain_radialPowerLyapunov_iff (by norm_num) isLevyMeasure_kernel1
    (isRadialCutoff_canonicalRadialCutoff (by norm_num))]
  intro x
  exact (integrable_dirac (f := fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ (1 / 2 : ℝ))
    (a := jumpVec1 x) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top |>.integrableOn

private lemma levyTypeSymbol_kernel1_eq (x ξ : EuclideanSpace ℝ (Fin 2)) :
    levyTypeSymbol drift1 kernel1 x ξ =
      -((⟪drift1 x, ξ⟫ : ℂ) * Complex.I) +
        (jumpWt1 x : ℂ) * (1 - Complex.exp ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) +
          (⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) := by
  rw [levyTypeSymbol_apply, kernel1, integral_smul_dirac (jumpWt1_nonneg x),
    levyTypeSymbolIntegrand_apply]
  split_ifs with h
  · rw [Complex.real_smul]
  · exact absurd (norm_jumpVec1_lt_one x) h

private lemma hasBoundedContSymbol_kernel1 :
    HasBoundedContSymbol (levyTypeSymbol drift1 kernel1) := by
  refine ⟨fun R ↦ ⟨(max 1 (max R 0)) ^ (3 / 4 : ℝ) * max R 0 +
      (2 + 3 * (max R 0) ^ 2) * (12 * (max R 0) ^ (7 / 4 : ℝ)), fun x hx ξ hξ ↦ ?_⟩,
    fun ξ ↦ ?_, fun x ↦ levyTypeSymbol_zero drift1 kernel1 x⟩
  · have hxm : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
    have hξm : ‖ξ‖ ≤ max R 0 := hξ.trans (le_max_left R 0)
    have hint : ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(kernel1 x) ≤ 12 * (max R 0) ^ (7 / 4 : ℝ) := by
      rw [kernel1, integral_smul_dirac (jumpWt1_nonneg x), smul_eq_mul]
      calc jumpWt1 x * min (1 : ℝ) (‖jumpVec1 x‖ ^ 2) ≤ jumpWt1 x * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (jumpWt1_nonneg x)
        _ ≤ 12 * ‖x‖ ^ (7 / 4 : ℝ) := by rw [mul_one]; exact jumpWt1_le x
        _ ≤ 12 * (max R 0) ^ (7 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x) hxm (by norm_num))
            (by norm_num)
    have hdrift : ‖drift1 x‖ ≤ (max 1 (max R 0)) ^ (3 / 4 : ℝ) :=
      (norm_drift1_le x).trans (Real.rpow_le_rpow (by positivity)
        (max_le (le_max_left 1 _) (hxm.trans (le_max_right 1 _))) (by norm_num))
    refine (norm_levyTypeSymbol_le drift1 (isLevyMeasure_kernel1 x) ξ).trans ?_; gcongr
  · simp_rw [levyTypeSymbol_kernel1_eq]
    have hinner : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_jumpVec1)).mul
        continuous_const
    exact ((Complex.continuous_ofReal.comp (continuous_drift1.inner continuous_const)).mul
      continuous_const).neg.add ((Complex.continuous_ofReal.comp continuous_jumpWt1).mul
      ((continuous_const.sub (Complex.continuous_exp.comp hinner)).add hinner))

private lemma hasVanishingLargeScaleSymbol_kernel1 :
    HasVanishingLargeScaleSymbol (levyTypeSymbol drift1 kernel1) := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (by simpa only [mul_zero] using
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 13) ε hε
  refine ⟨max 1 R₁, lt_of_lt_of_le zero_lt_one (le_max_left 1 R₁), fun R hR x hx ξ hξ ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left 1 R₁).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  rw [levyTypeSymbol_kernel1_eq]
  have h1 : ‖-((⟪drift1 x, ξ⟫ : ℂ) * Complex.I)‖ ≤ R ^ (-(1 / 4 : ℝ)) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc |⟪drift1 x, ξ⟫| ≤ ‖drift1 x‖ * ‖ξ‖ := abs_real_inner_le_norm (drift1 x) ξ
      _ ≤ (max 1 ‖x‖) ^ (3 / 4 : ℝ) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (norm_drift1_le x) (norm_nonneg ξ)
      _ ≤ R ^ (3 / 4 : ℝ) * R⁻¹ :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) (max_le hR1 hx) (by norm_num)) hξ
            (norm_nonneg ξ) (Real.rpow_nonneg hR_pos.le _)
      _ = R ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; norm_num
  have h2 : ‖(jumpWt1 x : ℂ) * (1 - Complex.exp ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) +
      (⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I)‖ ≤ 12 * R ^ (-(1 / 4 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jumpWt1_nonneg x)]
    have hθ_abs : |⟪ξ, jumpVec1 x⟫| ≤ R⁻¹ :=
      (abs_real_inner_le_norm ξ (jumpVec1 x)).trans
        ((mul_le_mul hξ (norm_jumpVec1_lt_one x).le
          (norm_nonneg _) (inv_nonneg.mpr hR_pos.le)).trans_eq (mul_one _))
    have hnorm : ‖(⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I‖ ≤ 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hθ_abs.trans (inv_le_one_of_one_le₀ hR1)
    have hsub : ‖1 - Complex.exp ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) +
        (⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I‖ ≤ (R⁻¹) ^ 2 := by
      have hneg : 1 - Complex.exp ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) +
          (⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I =
          -(Complex.exp ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) - 1 -
            (⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) := by ring
      rw [hneg, norm_neg]
      have hsub2 : ‖Complex.exp ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) - 1 -
          (⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I‖ ≤ ⟪ξ, jumpVec1 x⟫ ^ 2 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using Complex.norm_exp_sub_one_sub_id_le hnorm
      exact hsub2.trans (sq_abs ⟪ξ, jumpVec1 x⟫ ▸
        sq_le_sq' (by linarith [abs_nonneg ⟪ξ, jumpVec1 x⟫]) hθ_abs)
    have hwt : jumpWt1 x ≤ 12 * R ^ (7 / 4 : ℝ) :=
      (jumpWt1_le x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg x) hx (by norm_num)) (by norm_num))
    calc jumpWt1 x * ‖1 - Complex.exp ((⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I) +
          (⟪ξ, jumpVec1 x⟫ : ℂ) * Complex.I‖
        ≤ (12 * R ^ (7 / 4 : ℝ)) * (R⁻¹) ^ 2 :=
          mul_le_mul hwt hsub (norm_nonneg _) (by positivity)
      _ = 12 * (R ^ (7 / 4 : ℝ) * (R⁻¹ * R⁻¹)) := by ring
      _ = 12 * R ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; norm_num
  have hdist := (hR₁ R ((le_max_right 1 R₁).trans hR)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact ((norm_add_le _ _).trans (by linarith)).trans hdist

private lemma phiDrift_kernel1_of_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) :
    phiDrift drift1 kernel1 (1 / 2) x = ‖x‖ ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < ‖x‖ := by linarith
  rw [phiDrift_apply, kernel1, setIntegral_smul_dirac_of_notMem (jumpWt1_nonneg x)
    (measurableSet_annulus0 1 ‖x‖) (by rw [mem_annulus0_iff, norm_jumpVec1_of_ge hx]; norm_num),
    max_eq_left (norm_nonneg _), drift1, max_eq_right (by linarith : 1 ≤ ‖x‖), chi1_eq_one hx,
    one_mul, norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  nth_rw 3 [← Real.rpow_one ‖x‖]; rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num

private lemma driftGen_kernel1_of_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) :
    driftGen drift1 kernel1 (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 2 (1 / 2))) x =
      -(1 / 2 : ℝ) * 1 * phiDrift drift1 kernel1 (1 / 2) x := by
  have hx_pos : 0 < ‖x‖ := by linarith
  rw [driftGen_radialPowerLyapunov_eq drift1 (1 / 2)
    (isRadialCutoff_canonicalRadialCutoff (by norm_num)) (isLevyMeasure_kernel1 x) (by linarith),
    kernel1, setIntegral_smul_dirac_of_notMem (jumpWt1_nonneg x)
    (measurableSet_annulus0 1 ‖x‖) (by rw [mem_annulus0_iff, norm_jumpVec1_of_ge hx]; norm_num),
    add_zero, phiDrift_kernel1_of_ge hx, drift1, max_eq_right (by linarith : 1 ≤ ‖x‖),
    chi1_eq_one hx, one_mul, angleCos_smul_self_of_neg (norm_ne_zero_iff.mp hx_pos.ne')
    (neg_lt_zero.mpr (Real.rpow_pos_of_pos hx_pos _)), norm_smul, norm_neg,
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  have hmul : ‖x‖ ^ ((1 / 2 : ℝ) - 1) * (‖x‖ ^ (-(1 / 4 : ℝ)) * ‖x‖) =
      ‖x‖ ^ (1 / 4 : ℝ) := by
    nth_rw 3 [← Real.rpow_one ‖x‖]
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
  linarith

private lemma phiBallPos_kernel1_of_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) :
    phiBallPos kernel1 (1 / 2) (1 / 2) x = 3 * ‖x‖ ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < ‖x‖ := by linarith
  have hmem : jumpVec1 x ∈ openBall0 (‖x‖ ^ (1 / 2 : ℝ)) := by
    rw [mem_openBall0_iff, norm_jumpVec1_of_ge hx]
    linarith [Real.one_lt_rpow (by linarith : 1 < ‖x‖) (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [phiBallPos_apply, kernel1, setIntegral_smul_dirac_of_mem (jumpWt1_nonneg x)
    (measurableSet_openBall0 _) hmem, smul_eq_mul, norm_jumpVec1_of_ge hx, jumpWt1,
    chi1_eq_one hx, mul_one]
  have hpow : ‖x‖ ^ ((1 / 2 : ℝ) - 2) * ‖x‖ ^ (7 / 4 : ℝ) = ‖x‖ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; norm_num
  linarith [show ‖x‖ ^ ((1 / 2 : ℝ) - 2) * (12 * ‖x‖ ^ (7 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2) =
    3 * (‖x‖ ^ ((1 / 2 : ℝ) - 2) * ‖x‖ ^ (7 / 4 : ℝ)) by ring]

private lemma phiBallNeg_kernel1_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    phiBallNeg kernel1 (1 / 2) (1 / 2) x = 0 := by
  have hcos : angleCos x (jumpVec1 x) = 0 := by
    rw [angleCos_apply, unitVec_apply, unitVec_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_self_jumpVec1, mul_zero, mul_zero]
  rw [phiBallNeg_apply, kernel1]
  by_cases hmem : jumpVec1 x ∈ openBall0 (‖x‖ ^ (1 / 2 : ℝ))
  · rw [setIntegral_smul_dirac_of_mem (jumpWt1_nonneg x) (measurableSet_openBall0 _) hmem,
      smul_eq_mul, hcos]; norm_num
  · rw [setIntegral_smul_dirac_of_notMem (jumpWt1_nonneg x) (measurableSet_openBall0 _) hmem,
      mul_zero]

private lemma phiBig_kernel1_of_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) :
    phiBig kernel1 (1 / 2) (1 / 2) x = 0 := by
  have hnot : jumpVec1 x ∉ annulus0 (‖x‖ ^ (1 / 2 : ℝ)) ‖x‖ := by
    rw [mem_annulus0_iff, norm_jumpVec1_of_ge hx]
    have h1 := Real.one_lt_rpow (by linarith : 1 < ‖x‖) (by norm_num : (0 : ℝ) < 1 / 2)
    intro ⟨hle, _⟩; linarith
  rw [phiBig_apply, kernel1, setIntegral_smul_dirac_of_notMem (jumpWt1_nonneg x)
    (measurableSet_annulus0 _ _) hnot, mul_zero]

private lemma phiLarge_kernel1_of_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) :
    phiLarge kernel1 (1 / 2) x = 0 := by
  rw [phiLarge_apply, kernel1, setIntegral_smul_dirac_of_notMem (jumpWt1_nonneg x)
    (measurableSet_complBall0 _) (by rw [mem_complBall0_iff, norm_jumpVec1_of_ge hx]; linarith)]

private lemma fourth_root_sub_lower {R : ℝ} (hR : 17 ≤ R) :
    (1 / 20 : ℝ) * R ^ (-(3 / 2 : ℝ)) < (R ^ 2 + 1 / 4) ^ (1 / 4 : ℝ) - R ^ (1 / 2 : ℝ) := by
  have hR_pos : 0 < R := by linarith
  set b : ℝ := R ^ (1 / 2 : ℝ)
  set a : ℝ := (R ^ 2 + 1 / 4) ^ (1 / 4 : ℝ)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hR_pos _
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb4 : b ^ 4 = R ^ 2 := by
    rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hR_pos.le]; norm_num
  have ha4 : a ^ 4 = R ^ 2 + 1 / 4 := by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul (by positivity)]; norm_num
  have ha_ub : a < (11 / 10 : ℝ) * b := by
    rw [← pow_lt_pow_iff_left₀ ha_pos.le (by positivity) (by norm_num : 4 ≠ 0)]
    have hR2 : 289 ≤ R ^ 2 := by nlinarith
    linarith [show ((11 / 10 : ℝ) * b) ^ 4 = (14641 / 10000 : ℝ) * R ^ 2 by
      calc ((11 / 10 : ℝ) * b) ^ 4 = (14641 / 10000 : ℝ) * b ^ 4 := by ring
      _ = (14641 / 10000 : ℝ) * R ^ 2 := by rw [hb4]]
  have hsum_pos : 0 < a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
  have hsum_lt : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 < 5 * b ^ 3 := by
    have h3 : a ^ 3 < ((11 / 10 : ℝ) * b) ^ 3 := pow_lt_pow_left₀ ha_ub ha_pos.le (by norm_num)
    have h2 : a ^ 2 < ((11 / 10 : ℝ) * b) ^ 2 := pow_lt_pow_left₀ ha_ub ha_pos.le (by norm_num)
    nlinarith [sq_nonneg b]
  have hdiff : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = 1 / 4 := by
    linarith [show (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = a ^ 4 - b ^ 4 by ring]
  have hlow_b : (1 / 20 : ℝ) * b⁻¹ ^ 3 < a - b := by
    rw [← mul_lt_mul_iff_left₀ hsum_pos]
    have h1 := mul_lt_mul_of_pos_right hsum_lt (by positivity : 0 < (1 / 20 : ℝ) * b⁻¹ ^ 3)
    have h2 : (5 * b ^ 3) * ((1 / 20 : ℝ) * b⁻¹ ^ 3) = 1 / 4 := by
      field_simp [hb_pos.ne']; norm_num
    linarith
  rwa [show b⁻¹ ^ 3 = R ^ (-(3 / 2 : ℝ)) by
    rw [← Real.rpow_neg hR_pos.le, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hR_pos.le]; norm_num]
    at hlow_b

private lemma levyTypeOp_kernel1_lower_of_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 17 ≤ ‖x‖) :
    (1 / 10 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) <
      levyTypeOp drift1 kernel1
        (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 2 (1 / 2))) x := by
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := canonicalRadialCutoff 2 (1 / 2)
  set V : EuclideanSpace ℝ (Fin 2) → ℝ := radialPowerLyapunov (1 / 2) φ
  have hφ : IsRadialCutoff (1 / 2) φ := isRadialCutoff_canonicalRadialCutoff (by norm_num)
  have hx_pos : 0 < ‖x‖ := by linarith
  have hgrad : eucGrad V x = ((1 / 2 : ℝ) * ‖x‖ ^ ((1 / 2 : ℝ) - 2)) • x :=
    eucGrad_radialPowerLyapunov (by linarith) hφ.2.2.1
  have hdrift_inner : ⟪drift1 x, eucGrad V x⟫ = -(1 / 2 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) := by
    rw [drift1, max_eq_right (by linarith : 1 ≤ ‖x‖), chi1_eq_one hx, one_mul, hgrad,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hpow : ‖x‖ ^ (-(1 / 4 : ℝ)) * (‖x‖ ^ ((1 / 2 : ℝ) - 2) * ‖x‖ ^ 2) =
        ‖x‖ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    linarith
  have hnorm_xu_sq : ‖x + jumpVec1 x‖ ^ 2 = ‖x‖ ^ 2 + 1 / 4 := by
    rw [norm_add_sq_real, inner_self_jumpVec1, norm_jumpVec1_of_ge hx]; ring
  have hnorm_xu_gt : 1 < ‖x + jumpVec1 x‖ := by
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), one_pow, hnorm_xu_sq]; nlinarith
  have hV_xu : V (x + jumpVec1 x) = 1 + (‖x‖ ^ 2 + 1 / 4) ^ (1 / 4 : ℝ) := by
    rw [show V (x + jumpVec1 x) = radialPowerLyapunov (1 / 2) φ (x + jumpVec1 x) from rfl,
      radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 hnorm_xu_gt,
      show ‖x + jumpVec1 x‖ ^ (1 / 2 : ℝ) = (‖x‖ ^ 2 + 1 / 4) ^ (1 / 4 : ℝ) by
        rw [← hnorm_xu_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num]
  have hV_x : V x = 1 + ‖x‖ ^ (1 / 2 : ℝ) :=
    radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 (by linarith)
  have hint_eq : levyTypeIntegrand V x (jumpVec1 x) =
      (‖x‖ ^ 2 + 1 / 4) ^ (1 / 4 : ℝ) - ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [levyTypeIntegrand_apply]
    split_ifs with h
    · rw [hgrad, inner_smul_left, RCLike.conj_to_real, inner_self_jumpVec1, mul_zero, sub_zero,
        hV_xu, hV_x]; ring
    · exact absurd (norm_jumpVec1_lt_one x) h
  have hjump_low : (3 / 5 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) <
      jumpWt1 x * levyTypeIntegrand V x (jumpVec1 x) := by
    rw [hint_eq, jumpWt1, chi1_eq_one hx, mul_one]
    have hmul := mul_lt_mul_of_pos_left (fourth_root_sub_lower hx)
      (by positivity : 0 < 12 * ‖x‖ ^ (7 / 4 : ℝ))
    have hrp : ‖x‖ ^ (7 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) = ‖x‖ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    linarith
  rw [levyTypeOp_apply, kernel1, integral_smul_dirac (jumpWt1_nonneg x), smul_eq_mul,
    hdrift_inner]
  linarith

/-- **Second-order Taylor factor counterexample (`p/4` vs `p/2`)**:
On $\mathbb{R}^2$ with $p = 1/2$ and $\lambda = 1/2$, the drift-jump pair `(drift1, kernel1)`
satisfies `IsLevyMeasure`, `V ∈ levyTypeDomain kernel1`, `HasBoundedContSymbol`,
`HasVanishingLargeScaleSymbol`, the drift inequality with $\zeta = 1$,
`HasDriftLowerBound drift1 kernel1 (1/2) 1 (1/4)`, $\tilde{C}^{\mathrm{drift}}_+ = 3$,
$\tilde{C}^{\mathrm{drift}}_- = C^{\mathrm{big}} = C^{\mathrm{large}} = 0$, and the strict
$-p\zeta + \frac{p}{4}(\tilde{C}^{\mathrm{drift}}_+ + (p - 2)\tilde{C}^{\mathrm{drift}}_-) +
C^{\mathrm{big}} + C^{\mathrm{large}} = -1/8 < 0$, yet $LV(x) \to +\infty$ as $\|x\| \to \infty$
and `IsGeneratorLyapunov` fails for every rate function $f$, compact set $K$, and constant $C$. -/
theorem erratum_taylor_factor_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff 2 p)
    (∀ x, IsLevyMeasure (kernel1 x)) ∧
    V ∈ levyTypeDomain kernel1 ∧
    HasBoundedContSymbol (levyTypeSymbol drift1 kernel1) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol drift1 kernel1) ∧
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin 2)),
      driftGen drift1 kernel1 V x ≤ -p * 1 * phiDrift drift1 kernel1 p x) ∧
    HasDriftLowerBound drift1 kernel1 p 1 (1 / 4) ∧
    cTildeDriftPos drift1 kernel1 p lam = 3 ∧
    cTildeDriftNeg drift1 kernel1 p lam = 0 ∧
    cBig drift1 kernel1 p lam = 0 ∧
    cLarge drift1 kernel1 p = 0 ∧
    -(1 / 2 : ℝ) * 1 + ((1 / 2 : ℝ) / 4) * (3 + (1 / 2 - 2) * 0) + 0 + 0 = -(1 / 8 : ℝ) ∧
    Tendsto (levyTypeOp drift1 kernel1 V) (cobounded (EuclideanSpace ℝ (Fin 2))) atTop ∧
    ∀ (f : ℝ → ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 2))) (C : ℝ),
      ¬ IsGeneratorLyapunov (levyTypeOp drift1 kernel1) V f K_set C := by
  intro p lam V
  have h17 : ∀ᶠ x : EuclideanSpace ℝ (Fin 2) in cobounded (EuclideanSpace ℝ (Fin 2)), 17 ≤ ‖x‖ :=
    (eventually_norm_gt_cobounded (17 : ℝ)).mono fun _ hx ↦ hx.le
  have hcPos : cTildeDriftPos drift1 kernel1 p lam = 3 := by
    rw [cTildeDriftPos_def, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
    refine limsup_ofReal_div_eq_of_eventually_eq (by norm_num) _ _ 3 (h17.mono fun x hx ↦ ?_)
    have hx_pos : 0 < ‖x‖ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [phiBallPos_kernel1_of_ge hx, phiDrift_kernel1_of_ge hx, ENNReal.ofReal_mul (by norm_num),
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hx_pos).ne' ENNReal.ofReal_ne_top]
  have hcNeg : cTildeDriftNeg drift1 kernel1 p lam = 0 := by
    have : (cobounded (EuclideanSpace ℝ (Fin 2))).NeBot := cobounded_neBot_dim (by norm_num)
    rw [cTildeDriftNeg_def]
    have hev : (fun x ↦ ENNReal.ofReal (phiBallNeg kernel1 p lam x) /
        ENNReal.ofReal (phiDrift drift1 kernel1 p x)) =ᶠ[
        cobounded (EuclideanSpace ℝ (Fin 2))] fun _ ↦ (0 : ℝ≥0∞) :=
      Eventually.of_forall fun x ↦ by
        dsimp only; rw [phiBallNeg_kernel1_eq_zero x, ENNReal.ofReal_zero, ENNReal.zero_div]
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  have htend :
      Tendsto (levyTypeOp drift1 kernel1 V) (cobounded (EuclideanSpace ℝ (Fin 2))) atTop :=
    tendsto_atTop_mono' _ (h17.mono fun x hx ↦ (levyTypeOp_kernel1_lower_of_ge hx).le)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_norm_cobounded_atTop).const_mul_atTop (by norm_num))
  refine ⟨isLevyMeasure_kernel1, mem_levyTypeDomain_kernel1, hasBoundedContSymbol_kernel1,
    hasVanishingLargeScaleSymbol_kernel1, h17.mono fun x hx ↦ (driftGen_kernel1_of_ge hx).le,
    ⟨zero_lt_one, by norm_num, h17.mono fun x hx ↦ by rw [one_mul, phiDrift_kernel1_of_ge hx]⟩,
    hcPos, hcNeg,
    limsup_ofReal_div_eq_zero_of_eventually_zero (by norm_num) _ _
      (h17.mono fun x hx ↦ phiBig_kernel1_of_ge hx),
    limsup_ofReal_div_eq_zero_of_eventually_zero (by norm_num) _ _
      (h17.mono fun x hx ↦ phiLarge_kernel1_of_ge hx),
    by norm_num, htend, not_isGeneratorLyapunov_of_tendsto_atTop (by norm_num) _ htend⟩

end TaylorFactorCounterexample

/-! ### 3. Missing Upper Exponent Constraint ($\gamma \le p$) -/

section RateExponentCounterexample

/-- A power-law function $u \mapsto K u^\theta$ with $K > 0$ and $\theta > 1$ is strictly
convex rather than concave on $[0, \infty)$ and hence fails `IsLyapunovRateFun`. -/
theorem not_isLyapunovRateFun_const_mul_rpow_of_one_lt {K θ : ℝ} (hK : 0 < K) (hθ : 1 < θ) :
    ¬ IsLyapunovRateFun (fun u : ℝ ↦ K * u ^ θ) := by
  intro hf
  have hle := hf.le_mul_self (by norm_num : (1 : ℝ) ≤ 2)
  simp only [Real.one_rpow, mul_one] at hle
  have hpow_lt : (2 : ℝ) < (2 : ℝ) ^ θ := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hθ
  nlinarith

/-- Superlinear inward drift $\ell_2(x) = -\|x\| x$ on $\mathbb{R}^1$ for the drift-regime
rate-exponent counterexample. -/
@[expose] def drift2 (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := -‖x‖ • x

/-- Definitional unfolding of `drift2`. -/
theorem drift2_def : drift2 = fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖ • x := rfl

/-- Pointwise evaluation of `drift2`. -/
@[simp, grind =]
theorem drift2_apply (x : EuclideanSpace ℝ (Fin 1)) : drift2 x = -‖x‖ • x := rfl

/-- Zero jump kernel on $\mathbb{R}^1$ for the drift-regime rate-exponent counterexample. -/
@[expose] def kernel2 (_ : EuclideanSpace ℝ (Fin 1)) : Measure (EuclideanSpace ℝ (Fin 1)) := 0

/-- Definitional unfolding of `kernel2`. -/
theorem kernel2_def :
    kernel2 = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : Measure (EuclideanSpace ℝ (Fin 1))) := rfl

/-- Pointwise evaluation of `kernel2`. -/
@[simp, grind =]
theorem kernel2_apply (x : EuclideanSpace ℝ (Fin 1)) : kernel2 x = 0 := rfl

private lemma isLevyMeasure_kernel2 (x : EuclideanSpace ℝ (Fin 1)) : IsLevyMeasure (kernel2 x) :=
  isLevyMeasure_zero

private lemma mem_levyTypeDomain_kernel2 :
    radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 1 (1 / 2)) ∈ levyTypeDomain kernel2 := by
  rw [mem_levyTypeDomain_radialPowerLyapunov_iff (by norm_num) isLevyMeasure_kernel2
    (isRadialCutoff_canonicalRadialCutoff (by norm_num))]
  intro x; rw [kernel2]; exact integrable_zero_measure.integrableOn

private lemma hasBoundedContSymbol_kernel2 :
    HasBoundedContSymbol (levyTypeSymbol drift2 kernel2) := by
  refine ⟨fun R ↦ ⟨(max R 0) ^ 3, fun x hx ξ hξ ↦ ?_⟩, fun ξ ↦ ?_,
    fun x ↦ levyTypeSymbol_zero drift2 kernel2 x⟩
  · have hxm : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
    have hξm : ‖ξ‖ ≤ max R 0 := hξ.trans (le_max_left R 0)
    rw [levyTypeSymbol_apply, kernel2, integral_zero_measure, add_zero, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hd : ‖drift2 x‖ = ‖x‖ ^ 2 := by
      rw [drift2, norm_smul, norm_neg, Real.norm_of_nonneg (norm_nonneg x), sq]
    calc |⟪drift2 x, ξ⟫| ≤ ‖drift2 x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ ^ 2 * ‖ξ‖ := by rw [hd]
      _ ≤ (max R 0) ^ 2 * (max R 0) :=
          mul_le_mul (sq_le_sq' (by linarith [norm_nonneg x]) hxm) hξm
            (norm_nonneg _) (sq_nonneg _)
      _ = (max R 0) ^ 3 := by ring
  · have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ levyTypeSymbol drift2 kernel2 x ξ) =
        fun x ↦ -((⟪drift2 x, ξ⟫ : ℂ) * Complex.I) := by
      ext x; simp [levyTypeSymbol_apply, kernel2]
    rw [heq]
    exact ((Complex.continuous_ofReal.comp
      (((continuous_norm.neg).smul continuous_id).inner continuous_const)).mul
      continuous_const).neg

private lemma phiDrift_kernel2_eq {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    phiDrift drift2 kernel2 (1 / 2) x = ‖x‖ ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiDrift_apply, kernel2, Measure.restrict_zero, integral_zero_measure,
    max_eq_left (norm_nonneg _), drift2, norm_smul, norm_neg, Real.norm_of_nonneg hx_pos.le]
  nth_rw 2 [← Real.rpow_one ‖x‖]; nth_rw 3 [← Real.rpow_one ‖x‖]
  rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num

private lemma driftGen_kernel2_eq {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    driftGen drift2 kernel2 (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 1 (1 / 2))) x =
      -(1 / 2 : ℝ) * 1 * phiDrift drift2 kernel2 (1 / 2) x := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [driftGen_radialPowerLyapunov_eq drift2 (1 / 2)
    (isRadialCutoff_canonicalRadialCutoff (by norm_num)) (isLevyMeasure_kernel2 x) hx,
    kernel2, Measure.restrict_zero, integral_zero_measure, add_zero, phiDrift_kernel2_eq hx,
    drift2, angleCos_smul_self_of_neg (norm_ne_zero_iff.mp hx_pos.ne') (neg_lt_zero.mpr hx_pos),
    norm_smul, norm_neg, Real.norm_of_nonneg hx_pos.le]
  have hpow : ‖x‖ ^ ((1 / 2 : ℝ) - 1) * (‖x‖ * ‖x‖) = ‖x‖ ^ (3 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one ‖x‖]; nth_rw 3 [← Real.rpow_one ‖x‖]
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
  linarith

/-- **Superlinear inward drift rate-exponent counterexample**:
On $\mathbb{R}^1$ with $p = 1/2$, $\lambda = 1/2$, drift $\ell_2(x) = -\|x\| x$, and zero jump
kernel, all standing and asymptotic drift hypotheses hold with $\zeta = 1$ and
`HasDriftLowerBound drift2 kernel2 (1/2) 1 (3/2)` ($\gamma_{\mathrm{drift}} = 3/2 > 1/2 = p$),
yet `IsGeneratorLyapunov` fails for every rate function
$u \mapsto K u^{(3/2)/(1/2)}$ ($K > 0$). -/
theorem erratum_rate_exponent_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff 1 p)
    (∀ x, IsLevyMeasure (kernel2 x)) ∧
    V ∈ levyTypeDomain kernel2 ∧
    HasBoundedContSymbol (levyTypeSymbol drift2 kernel2) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ →
      driftGen drift2 kernel2 V x ≤ -p * 1 * phiDrift drift2 kernel2 p x) ∧
    HasDriftLowerBound drift2 kernel2 p 1 (3 / 2) ∧
    p < (3 / 2 : ℝ) ∧
    cTildeDriftPos drift2 kernel2 p lam = 0 ∧
    cTildeDriftNeg drift2 kernel2 p lam = 0 ∧
    cBig drift2 kernel2 p lam = 0 ∧
    cLarge drift2 kernel2 p = 0 ∧
    -p * 1 + (p / 2) * (0 + (p - 2) * 0) + 0 + 0 < 0 ∧
    ∀ (K : ℝ), 0 < K → ∀ (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      ¬ IsGeneratorLyapunov (levyTypeOp drift2 kernel2) V
        (fun u ↦ K * u ^ ((3 / 2 : ℝ) / p)) K_set C := by
  intro p lam V
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in cobounded (EuclideanSpace ℝ (Fin 1)), 1 < ‖x‖ :=
    eventually_norm_gt_cobounded 1
  have hcNeg : cTildeDriftNeg drift2 kernel2 p lam = 0 := by
    have : (cobounded (EuclideanSpace ℝ (Fin 1))).NeBot := cobounded_neBot_dim zero_lt_one
    rw [cTildeDriftNeg_def]
    have hev : (fun x ↦ ENNReal.ofReal (phiBallNeg kernel2 p lam x) /
        ENNReal.ofReal (phiDrift drift2 kernel2 p x)) =ᶠ[
        cobounded (EuclideanSpace ℝ (Fin 1))] fun _ ↦ (0 : ℝ≥0∞) :=
      Eventually.of_forall fun x ↦ by dsimp only; rw [phiBallNeg_apply]; simp [kernel2]
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  refine ⟨isLevyMeasure_kernel2, mem_levyTypeDomain_kernel2, hasBoundedContSymbol_kernel2,
    fun x hx ↦ (driftGen_kernel2_eq hx).le,
    ⟨zero_lt_one, by norm_num, h1.mono fun x hx ↦ by rw [one_mul, phiDrift_kernel2_eq hx]⟩,
    by norm_num,
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _
      (Eventually.of_forall fun x ↦ by rw [phiBallPos_apply]; simp [kernel2]),
    hcNeg,
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _
      (Eventually.of_forall fun x ↦ by rw [phiBig_apply]; simp [kernel2]),
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _
      (Eventually.of_forall fun x ↦ by rw [phiLarge_apply]; simp [kernel2]),
    by norm_num, fun K hK _ _ h ↦
      not_isLyapunovRateFun_const_mul_rpow_of_one_lt hK (by norm_num) h.2.2.2.2.2.2.1⟩

/-- Symmetric jump kernel on $\mathbb{R}^1$ with growing intensity $\|x\|^{5/2}$ at $\pm 1$. -/
@[expose] def kernel2b (x : EuclideanSpace ℝ (Fin 1)) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  symmDirac1D (‖x‖ ^ (5 / 2 : ℝ)) 1

/-- Definitional unfolding of `kernel2b`. -/
theorem kernel2b_def :
    kernel2b = fun x : EuclideanSpace ℝ (Fin 1) ↦ symmDirac1D (‖x‖ ^ (5 / 2 : ℝ)) 1 := rfl

/-- Pointwise evaluation of `kernel2b`. -/
@[simp, grind =]
theorem kernel2b_apply (x : EuclideanSpace ℝ (Fin 1)) :
    kernel2b x = symmDirac1D (‖x‖ ^ (5 / 2 : ℝ)) 1 := rfl

private lemma hasBoundedContSymbol_kernel2b :
    HasBoundedContSymbol (levyTypeSymbol 0 kernel2b) := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine ⟨fun R ↦ ⟨(2 + 3 * (max R 0) ^ 2) * (2 * (max R 0) ^ (5 / 2 : ℝ)),
      fun x hx ξ hξ ↦ ?_⟩,
    fun ξ ↦ ?_, fun x ↦ levyTypeSymbol_zero 0 kernel2b x⟩
  · have hxm : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
    have hξm : ‖ξ‖ ≤ max R 0 := hξ.trans (le_max_left R 0)
    have hint : ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(kernel2b x) = 2 * ‖x‖ ^ (5 / 2 : ℝ) := by
      rw [kernel2b, symmDirac1D, integral_smul_measure,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) _),
        integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
        integral_dirac, integral_dirac, norm_neg, he_norm]
      norm_num; ring
    refine (norm_levyTypeSymbol_le 0 (isLevyMeasure_symmDirac1D _ zero_lt_one) ξ).trans ?_
    rw [Pi.zero_apply, norm_zero, zero_mul, zero_add, hint]; gcongr
  · have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ levyTypeSymbol 0 kernel2b x ξ) =
        fun x ↦ ((‖x‖ ^ (5 / 2 : ℝ) : ℝ) : ℂ) *
          (levyTypeSymbolIntegrand ξ e + levyTypeSymbolIntegrand ξ (-e)) := by
      ext x
      rw [levyTypeSymbol_apply, Pi.zero_apply, inner_zero_left, Complex.ofReal_zero, zero_mul,
        neg_zero, zero_add, kernel2b, symmDirac1D, integral_smul_measure,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) _),
        integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
        integral_dirac, integral_dirac, Complex.real_smul]
    rw [heq]
    exact (Complex.continuous_ofReal.comp
      (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num))).mul continuous_const

/-- **Small-ball dominated rate-exponent counterexample**:
On $\mathbb{R}^1$ with $p = 1/2$, $\lambda = 1/2$, zero drift, and symmetric jump measure
`kernel2b`, all standing and asymptotic small-ball hypotheses hold with
`HasBallNegLowerBound kernel2b (1/2) (1/2) 2 1` ($\gamma_{\mathrm{ball}} = 1 > 1/2 = p$),
$C^{\mathrm{ball}} = 1$, and $C^{\mathrm{tail}} = 0$, yet `IsGeneratorLyapunov` fails for
every rate function $u \mapsto K u^{1/(1/2)}$ ($K > 0$). -/
theorem erratum_ball_rate_exponent_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff 1 p)
    (∀ x, IsLevyMeasure (kernel2b x)) ∧
    V ∈ levyTypeDomain kernel2b ∧
    HasBoundedContSymbol (levyTypeSymbol 0 kernel2b) ∧
    HasBallNegLowerBound kernel2b p lam 2 1 ∧
    p < (1 : ℝ) ∧
    cBall kernel2b p lam = 1 ∧
    cTail kernel2b p lam = 0 ∧
    (p / 2) * (1 + p - 2) + 0 < 0 ∧
    ∀ (K : ℝ), 0 < K → ∀ (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      ¬ IsGeneratorLyapunov (levyTypeOp 0 kernel2b) V
        (fun u ↦ K * u ^ ((1 : ℝ) / p)) K_set C := by
  intro p lam V
  have hw : ∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ ‖x‖ ^ (5 / 2 : ℝ) :=
    fun x ↦ Real.rpow_nonneg (norm_nonneg x) _
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in cobounded (EuclideanSpace ℝ (Fin 1)), 1 < ‖x‖ :=
    eventually_norm_gt_cobounded 1
  have hball_eq : ∀ {x : EuclideanSpace ℝ (Fin 1)}, 1 < ‖x‖ →
      phiBallPos kernel2b p lam x = 2 * ‖x‖ ∧ phiBallNeg kernel2b p lam x = 2 * ‖x‖ := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
    obtain ⟨_, _, hpos, hneg, _⟩ := symmDirac1D_growth_of_ge hw zero_lt_one le_rfl hx
    have hpow : 2 * ‖x‖ ^ (5 / 2 : ℝ) * 1 ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) = 2 * ‖x‖ := by
      rw [one_pow, mul_one, mul_assoc, ← Real.rpow_add hx_pos]; norm_num
    exact ⟨hpos.trans hpow, hneg.trans hpow⟩
  have hcBall : cBall kernel2b p lam = 1 := by
    rw [cBall_def]
    simpa only [ENNReal.ofReal_one] using
      limsup_ofReal_div_eq_of_eventually_eq zero_lt_one _ _ 1 (h1.mono fun x hx ↦ by
        obtain ⟨hpos, hneg⟩ := hball_eq hx
        rw [hpos, hneg, ENNReal.div_self
          (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_one])
  refine ⟨fun x ↦ isLevyMeasure_symmDirac1D _ zero_lt_one,
    mem_levyTypeDomain_symmDirac1D zero_lt_one, hasBoundedContSymbol_kernel2b,
    ⟨by norm_num, zero_lt_one, h1.mono fun x hx ↦ by rw [Real.rpow_one, (hball_eq hx).2]⟩,
    by norm_num, hcBall,
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _ (h1.mono fun x hx ↦ by
      obtain ⟨hbig, hlg, _⟩ := symmDirac1D_growth_of_ge hw zero_lt_one le_rfl hx
      unfold kernel2b; rw [hbig, hlg, max_self]),
    by norm_num, fun K hK _ _ h ↦
      not_isLyapunovRateFun_const_mul_rpow_of_one_lt hK (by norm_num) h.2.2.2.2.2.2.1⟩

end RateExponentCounterexample

/-! ### 4. Local Closed-Ball Upper Boundedness of $LV$ -/

section LocalBoundednessCounterexample

/-- Sublinear inward drift $\ell_{\mathrm{loc}}(x) = -(\max(1, \|x\|))^{-1/4} x$ on $\mathbb{R}^1$
for the local-boundedness counterexample. -/
@[expose] def driftLoc (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  -((max 1 ‖x‖) ^ (-(1 / 4 : ℝ))) • x

/-- Definitional unfolding of `driftLoc`. -/
theorem driftLoc_def :
    driftLoc = fun x : EuclideanSpace ℝ (Fin 1) ↦ -((max 1 ‖x‖) ^ (-(1 / 4 : ℝ))) • x := rfl

/-- Pointwise evaluation of `driftLoc`. -/
@[simp, grind =]
theorem driftLoc_apply (x : EuclideanSpace ℝ (Fin 1)) :
    driftLoc x = -((max 1 ‖x‖) ^ (-(1 / 4 : ℝ))) • x := rfl

private def jumpWtLoc (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x‖ * max 0 ((1 / 2 : ℝ) - ‖x‖)

private def jumpVecLoc (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (max 2 (‖x‖ ^ (-4 : ℝ))) • EuclideanSpace.single 0 (1 : ℝ)

/-- Compactly supported jump kernel on $\mathbb{R}^1$ whose jump amplitude grows like $\|x\|^{-4}$
as $x \to 0$ while its total mass $\|x\| \max(0, 1/2 - \|x\|)$ vanishes continuously at $0$. -/
def kernelLoc (x : EuclideanSpace ℝ (Fin 1)) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (jumpWtLoc x) • Measure.dirac (jumpVecLoc x)

/-- Pointwise evaluation of `kernelLoc`. -/
@[simp, grind =]
theorem kernelLoc_apply (x : EuclideanSpace ℝ (Fin 1)) :
    kernelLoc x = ENNReal.ofReal (‖x‖ * max 0 ((1 / 2 : ℝ) - ‖x‖)) •
      Measure.dirac ((max 2 (‖x‖ ^ (-4 : ℝ))) • EuclideanSpace.single 0 (1 : ℝ)) := by
  rfl

private lemma jumpWtLoc_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ jumpWtLoc x :=
  mul_nonneg (norm_nonneg x) (le_max_left _ _)

private lemma jumpWtLoc_le_one (x : EuclideanSpace ℝ (Fin 1)) : jumpWtLoc x ≤ 1 := by
  rw [jumpWtLoc]
  rcases le_or_gt ‖x‖ (1 / 2 : ℝ) with hx | hx
  · have hmax : max 0 ((1 / 2 : ℝ) - ‖x‖) = (1 / 2 : ℝ) - ‖x‖ := max_eq_right (by linarith)
    rw [hmax]
    nlinarith [norm_nonneg x]
  · rw [max_eq_left (by linarith), mul_zero]
    exact zero_le_one

private lemma kernelLoc_eq_zero_of_half_le {x : EuclideanSpace ℝ (Fin 1)}
    (hx : (1 / 2 : ℝ) ≤ ‖x‖) : kernelLoc x = 0 := by
  have hw0 : jumpWtLoc x = 0 := by
    rw [jumpWtLoc, max_eq_left (by linarith), mul_zero]
  rw [kernelLoc, hw0, ENNReal.ofReal_zero, zero_smul]

private lemma norm_jumpVecLoc_ge_two (x : EuclideanSpace ℝ (Fin 1)) : 2 ≤ ‖jumpVecLoc x‖ := by
  have hmax_pos : 0 ≤ max (2 : ℝ) (‖x‖ ^ (-4 : ℝ)) := by
    linarith [le_max_left (2 : ℝ) (‖x‖ ^ (-4 : ℝ))]
  rw [jumpVecLoc, norm_smul, Real.norm_of_nonneg hmax_pos,
    show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp, mul_one]
  exact le_max_left _ _

private lemma jumpVecLoc_ne_zero (x : EuclideanSpace ℝ (Fin 1)) : jumpVecLoc x ≠ 0 := by
  rw [← norm_ne_zero_iff]
  linarith [norm_jumpVecLoc_ge_two x]

private lemma isLevyMeasure_kernelLoc (x : EuclideanSpace ℝ (Fin 1)) :
    IsLevyMeasure (kernelLoc x) :=
  isLevyMeasure_smul_dirac (Or.inr (jumpVecLoc_ne_zero x))

private lemma mem_levyTypeDomain_kernelLoc :
    radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 1 (1 / 2)) ∈ levyTypeDomain kernelLoc := by
  rw [mem_levyTypeDomain_radialPowerLyapunov_iff (by norm_num) isLevyMeasure_kernelLoc
    (isRadialCutoff_canonicalRadialCutoff (by norm_num))]
  intro x
  rw [kernelLoc]
  exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).integrableOn

private lemma norm_driftLoc_le (x : EuclideanSpace ℝ (Fin 1)) :
    ‖driftLoc x‖ ≤ (max 1 ‖x‖) ^ (3 / 4 : ℝ) := by
  set M : ℝ := max 1 ‖x‖
  have hM0 : 0 < M := zero_lt_one.trans_le (le_max_left 1 ‖x‖)
  rw [driftLoc, norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _)]
  have hpow : M ^ (-(1 / 4 : ℝ)) * M = M ^ (3 / 4 : ℝ) := by
    nth_rw 2 [← Real.rpow_one M]; rw [← Real.rpow_add hM0]; norm_num
  calc
    M ^ (-(1 / 4 : ℝ)) * ‖x‖ ≤ M ^ (-(1 / 4 : ℝ)) * M :=
      mul_le_mul_of_nonneg_left (le_max_right 1 ‖x‖) (Real.rpow_nonneg hM0.le _)
    _ = M ^ (3 / 4 : ℝ) := hpow

private lemma hasBoundedContSymbol_kernelLoc :
    HasBoundedContSymbol (levyTypeSymbol driftLoc kernelLoc) := by
  refine ⟨fun R ↦ ?_, fun ξ ↦ ?_, fun x ↦ levyTypeSymbol_zero driftLoc kernelLoc x⟩
  · set R₀ : ℝ := max R 1
    refine ⟨R₀ ^ (3 / 4 : ℝ) * R₀ + (2 + 3 * R₀ ^ 2), fun x hx ξ hξ ↦ ?_⟩
    have hxR : max 1 ‖x‖ ≤ R₀ :=
      max_le (le_max_right R 1) (hx.trans (le_max_left R 1))
    have hξR : ‖ξ‖ ≤ R₀ := hξ.trans (le_max_left R 1)
    have hdr : ‖driftLoc x‖ ≤ R₀ ^ (3 / 4 : ℝ) :=
      (norm_driftLoc_le x).trans
        (Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 ‖x‖)) hxR (by norm_num))
    have hint : ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(kernelLoc x) ≤ 1 := by
      rw [kernelLoc, integral_smul_dirac (E := ℝ) (jumpWtLoc_nonneg x), smul_eq_mul]
      have hmin : min (1 : ℝ) (‖jumpVecLoc x‖ ^ 2) = 1 :=
        min_eq_left (by nlinarith [norm_jumpVecLoc_ge_two x])
      rw [hmin, mul_one]
      exact jumpWtLoc_le_one x
    refine (norm_levyTypeSymbol_le driftLoc (isLevyMeasure_kernelLoc x) ξ).trans ?_
    have hR₀_nn : 0 ≤ R₀ := zero_le_one.trans (le_max_right R 1)
    have h1 : ‖driftLoc x‖ * ‖ξ‖ ≤ R₀ ^ (3 / 4 : ℝ) * R₀ :=
      mul_le_mul hdr hξR (norm_nonneg ξ) (Real.rpow_nonneg hR₀_nn _)
    have h2 : (2 + 3 * ‖ξ‖ ^ 2) * ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(kernelLoc x) ≤
        2 + 3 * R₀ ^ 2 := by
      have hξ2 : ‖ξ‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξR 2
      have hnn : 0 ≤ ∫ u, min (1 : ℝ) (‖u‖ ^ 2) ∂(kernelLoc x) :=
        integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)
      nlinarith
    linarith
  · have hdr_cont : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
        -((⟪driftLoc x, ξ⟫ : ℂ) * Complex.I) := by
      have hc : Continuous driftLoc := by
        unfold driftLoc
        exact (((continuous_const.max continuous_norm).rpow_const fun x ↦
          Or.inl (by linarith [le_max_left (1 : ℝ) ‖x‖])).neg).smul continuous_id
      exact ((Complex.continuous_ofReal.comp (hc.inner continuous_const)).mul
        continuous_const).neg
    have hjump_cont : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
        ∫ u, levyTypeSymbolIntegrand ξ u ∂(kernelLoc x) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      have heq_fn : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ∫ u, levyTypeSymbolIntegrand ξ u ∂(kernelLoc x)) =
          fun x ↦ (jumpWtLoc x) • levyTypeSymbolIntegrand ξ (jumpVecLoc x) := by
        ext x
        rw [kernelLoc, integral_smul_dirac (E := ℂ) (jumpWtLoc_nonneg x)]
      rw [heq_fn]
      by_cases hx₀ : x₀ = 0
      · subst hx₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun x hx ↦ ?_⟩
        rw [dist_zero_right] at hx
        have h0 : jumpWtLoc (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by simp [jumpWtLoc]
        have hsym_le : ‖levyTypeSymbolIntegrand ξ (jumpVecLoc x)‖ ≤ 2 := by
          have hnot : ¬ ‖jumpVecLoc x‖ < 1 := not_lt.mpr (by linarith [norm_jumpVecLoc_ge_two x])
          rw [levyTypeSymbolIntegrand_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero]
          have hexp : ‖Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)‖ = 1 := by
            simp [Complex.norm_exp_ofReal_mul_I]
          calc
            ‖1 - Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)‖
                ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)‖ :=
                  norm_sub_le _ _
            _ = 2 := by rw [norm_one, hexp]; ring
        have hwt_le : jumpWtLoc x ≤ (1 / 2 : ℝ) * ‖x‖ := by
          rw [jumpWtLoc]
          have hmax : max 0 ((1 / 2 : ℝ) - ‖x‖) ≤ 1 / 2 :=
            max_le (by norm_num) (by linarith [norm_nonneg x])
          nlinarith [norm_nonneg x]
        rw [h0, zero_smul, dist_zero_right, norm_smul, Real.norm_of_nonneg (jumpWtLoc_nonneg x)]
        nlinarith [jumpWtLoc_nonneg x, norm_nonneg (levyTypeSymbolIntegrand ξ (jumpVecLoc x))]
      · have hw_cont : Continuous jumpWtLoc := by unfold jumpWtLoc; fun_prop
        have hv_cont : ContinuousAt jumpVecLoc x₀ := by
          unfold jumpVecLoc
          exact (continuousAt_const.max
            (continuous_norm.continuousAt.rpow_const
              (Or.inl (norm_ne_zero_iff.mpr hx₀)))).smul continuousAt_const
        have hsym_cont : ContinuousAt
            (fun x : EuclideanSpace ℝ (Fin 1) ↦
              1 - Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)) x₀ :=
          continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp
            (((Complex.continuous_ofReal.continuousAt.comp
              (continuousAt_const.inner hv_cont)).mul continuousAt_const)))
        have hcongr : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            (jumpWtLoc x) • levyTypeSymbolIntegrand ξ (jumpVecLoc x)) =ᶠ[𝓝 x₀]
            fun x ↦ (jumpWtLoc x) •
              (1 - Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)) := by
          refine Eventually.of_forall fun x ↦ ?_
          have hnot : ¬ ‖jumpVecLoc x‖ < 1 := not_lt.mpr (by linarith [norm_jumpVecLoc_ge_two x])
          simp [levyTypeSymbolIntegrand_apply, hnot]
        exact (hw_cont.continuousAt.smul hsym_cont).congr hcongr.symm
    exact hdr_cont.add hjump_cont

private lemma hasVanishingLargeScaleSymbol_kernelLoc :
    HasVanishingLargeScaleSymbol (levyTypeSymbol driftLoc kernelLoc) := by
  rw [hasVanishingLargeScaleSymbol_iff]
  have htend1 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have htend2 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have htend : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 4 : ℝ)) + R ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using htend1.add htend2
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (32 : ℝ)).and (htend.eventually (eventually_le_nhds hε)))
  refine ⟨max R₁ 32, lt_of_lt_of_le (by norm_num) (le_max_right R₁ 32), fun R hR x hx ξ hξ ↦ ?_⟩
  have hR32 : 32 ≤ R := (le_max_right R₁ 32).trans hR
  have hR_pos : 0 < R := by linarith
  have hR_eps : R ^ (-(1 / 4 : ℝ)) + R ^ (-(1 / 5 : ℝ)) ≤ ε :=
    (hR₁ R ((le_max_left R₁ 32).trans hR)).2
  have hdr_le : ‖-((⟪driftLoc x, ξ⟫ : ℂ) * Complex.I)‖ ≤ R ^ (-(1 / 4 : ℝ)) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hM_le : max 1 ‖x‖ ≤ R := max_le (by linarith) hx
    have hdr : ‖driftLoc x‖ ≤ R ^ (3 / 4 : ℝ) :=
      (norm_driftLoc_le x).trans
        (Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 ‖x‖)) hM_le (by norm_num))
    have hpow : R ^ (3 / 4 : ℝ) * R⁻¹ = R ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_add hR_pos]; norm_num
    calc
      |⟪driftLoc x, ξ⟫| ≤ ‖driftLoc x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ R ^ (3 / 4 : ℝ) * R⁻¹ :=
          mul_le_mul hdr hξ (norm_nonneg ξ) (Real.rpow_nonneg hR_pos.le _)
      _ = R ^ (-(1 / 4 : ℝ)) := hpow
  have hjump_le : ‖∫ u, levyTypeSymbolIntegrand ξ u ∂(kernelLoc x)‖ ≤ R ^ (-(1 / 5 : ℝ)) := by
    by_cases hx_half : (1 / 2 : ℝ) ≤ ‖x‖
    · rw [kernelLoc_eq_zero_of_half_le hx_half, integral_zero_measure, norm_zero]
      exact Real.rpow_nonneg hR_pos.le _
    · have hx_lt_half : ‖x‖ < 1 / 2 := not_le.mp hx_half
      rw [kernelLoc, integral_smul_dirac (E := ℂ) (jumpWtLoc_nonneg x), norm_smul,
        Real.norm_of_nonneg (jumpWtLoc_nonneg x)]
      have hnot : ¬ ‖jumpVecLoc x‖ < 1 := not_lt.mpr (by linarith [norm_jumpVecLoc_ge_two x])
      rw [levyTypeSymbolIntegrand_apply, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero]
      have hwt_le_norm : jumpWtLoc x ≤ (1 / 2 : ℝ) * ‖x‖ := by
        rw [jumpWtLoc]
        have hmax : max 0 ((1 / 2 : ℝ) - ‖x‖) ≤ 1 / 2 :=
          max_le (by norm_num) (by linarith [norm_nonneg x])
        nlinarith [norm_nonneg x]
      by_cases hx_r : R ^ (-(1 / 5 : ℝ)) ≤ ‖x‖
      · have hx4 : ‖x‖ ^ (-4 : ℝ) ≤ R ^ (4 / 5 : ℝ) := by
          have hrp := Real.rpow_le_rpow_of_nonpos
            (Real.rpow_pos_of_pos hR_pos _) hx_r (by norm_num : (-4 : ℝ) ≤ 0)
          have hid : (R ^ (-(1 / 5 : ℝ))) ^ (-4 : ℝ) = R ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_mul hR_pos.le]; norm_num
          rwa [hid] at hrp
        have h2_le : (2 : ℝ) ≤ R ^ (4 / 5 : ℝ) := by
          have h32 : (32 : ℝ) ^ (4 / 5 : ℝ) = 16 := by
            have h32_eq : (32 : ℝ) = 2 ^ (5 : ℝ) := by norm_num
            rw [h32_eq, ← Real.rpow_mul zero_le_two]; norm_num
          linarith [Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 32) hR32
            (by norm_num : (0 : ℝ) ≤ 4 / 5)]
        have hv_le : ‖jumpVecLoc x‖ ≤ R ^ (4 / 5 : ℝ) := by
          have hmax_nn : 0 ≤ max (2 : ℝ) (‖x‖ ^ (-4 : ℝ)) := by
            linarith [le_max_left (2 : ℝ) (‖x‖ ^ (-4 : ℝ))]
          rw [jumpVecLoc, norm_smul, Real.norm_of_nonneg hmax_nn,
            show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp,
            mul_one]
          exact max_le h2_le hx4
        have hpow_prod : R⁻¹ * R ^ (4 / 5 : ℝ) = R ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_neg_one R, ← Real.rpow_add hR_pos]; norm_num
        have htheta_le : |⟪ξ, jumpVecLoc x⟫| ≤ R ^ (-(1 / 5 : ℝ)) := by
          calc
            |⟪ξ, jumpVecLoc x⟫| ≤ ‖ξ‖ * ‖jumpVecLoc x‖ := abs_real_inner_le_norm _ _
            _ ≤ R⁻¹ * R ^ (4 / 5 : ℝ) :=
                mul_le_mul hξ hv_le (norm_nonneg _) (inv_nonneg.mpr hR_pos.le)
            _ = R ^ (-(1 / 5 : ℝ)) := hpow_prod
        have hr5_le1 : R ^ (-(1 / 5 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        have hnorm_z : ‖(⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I‖ = |⟪ξ, jumpVecLoc x⟫| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
        have hcexp : ‖1 - Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)‖ ≤
            2 * R ^ (-(1 / 5 : ℝ)) := by
          rw [norm_sub_rev]
          have h1 := Complex.norm_exp_sub_one_le (hnorm_z ▸ htheta_le.trans hr5_le1)
          rw [hnorm_z] at h1
          linarith
        have hwt_half : jumpWtLoc x ≤ 1 / 2 := by linarith
        nlinarith [jumpWtLoc_nonneg x,
          norm_nonneg (1 - Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I))]
      · have hx_lt : ‖x‖ < R ^ (-(1 / 5 : ℝ)) := not_le.mp hx_r
        have hexp : ‖Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)‖ = 1 := by
          simp [Complex.norm_exp_ofReal_mul_I]
        have hcexp : ‖1 - Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I)‖ ≤ 2 :=
          (norm_sub_le _ _).trans_eq (by rw [norm_one, hexp]; ring)
        nlinarith [jumpWtLoc_nonneg x,
          norm_nonneg (1 - Complex.exp ((⟪ξ, jumpVecLoc x⟫ : ℂ) * Complex.I))]
  rw [levyTypeSymbol_apply]
  exact (norm_add_le _ _).trans ((add_le_add hdr_le hjump_le).trans hR_eps)

private lemma phiDrift_kernelLoc_eq {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    phiDrift driftLoc kernelLoc (1 / 2) x = ‖x‖ ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiDrift_apply, kernelLoc_eq_zero_of_half_le (by linarith), Measure.restrict_zero,
    integral_zero_measure, max_eq_left (norm_nonneg _), driftLoc, max_eq_right hx.le,
    norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  nth_rw 3 [← Real.rpow_one ‖x‖]
  rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num

private lemma driftGen_kernelLoc_eq {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 < ‖x‖) :
    driftGen driftLoc kernelLoc
      (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 1 (1 / 2))) x =
      -(1 / 2 : ℝ) * 1 * phiDrift driftLoc kernelLoc (1 / 2) x := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [driftGen_radialPowerLyapunov_eq driftLoc (1 / 2)
      (isRadialCutoff_canonicalRadialCutoff (by norm_num)) (isLevyMeasure_kernelLoc x) hx,
    kernelLoc_eq_zero_of_half_le (by linarith), Measure.restrict_zero, integral_zero_measure,
    add_zero, phiDrift_kernelLoc_eq hx, driftLoc, max_eq_right hx.le,
    angleCos_smul_self_of_neg (norm_ne_zero_iff.mp hx_pos.ne')
      (neg_lt_zero.mpr (Real.rpow_pos_of_pos hx_pos _)),
    norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  have hmul : ‖x‖ ^ ((1 / 2 : ℝ) - 1) * (‖x‖ ^ (-(1 / 4 : ℝ)) * ‖x‖) =
      ‖x‖ ^ (1 / 4 : ℝ) := by
    nth_rw 3 [← Real.rpow_one ‖x‖]
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
  linarith

/-- **Local closed-ball upper boundedness counterexample**:
On $\mathbb{R}^1$ with $p = 1/2$, $\lambda = 1/2$, sublinear inward drift `driftLoc`, and
compactly supported jump kernel `kernelLoc`, all standing conditions (`IsLevyMeasure`,
`V ∈ levyTypeDomain kernelLoc`, `HasBoundedContSymbol`, `HasVanishingLargeScaleSymbol`) and all
asymptotic drift hypotheses hold with $\zeta = 1$, `HasDriftLowerBound driftLoc kernelLoc p 1 (1/4)`
($1/4 \le p$), and $\tilde{C}^{\mathrm{drift}}_+ = \tilde{C}^{\mathrm{drift}}_- =
C^{\mathrm{big}} = C^{\mathrm{large}} = 0$, yet $\sup_{x \in \overline{B}(0, 1)} LV(x) = +\infty$
and `IsGeneratorLyapunov` fails for every rate function $f$, compact set $K$, and constant $C$. -/
theorem erratum_local_boundedness_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff 1 p)
    (∀ x, IsLevyMeasure (kernelLoc x)) ∧
    V ∈ levyTypeDomain kernelLoc ∧
    HasBoundedContSymbol (levyTypeSymbol driftLoc kernelLoc) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol driftLoc kernelLoc) ∧
    (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin 1)),
      driftGen driftLoc kernelLoc V x ≤ -p * 1 * phiDrift driftLoc kernelLoc p x) ∧
    HasDriftLowerBound driftLoc kernelLoc p 1 (1 / 4) ∧
    (1 / 4 : ℝ) ≤ p ∧
    cTildeDriftPos driftLoc kernelLoc p lam = 0 ∧
    cTildeDriftNeg driftLoc kernelLoc p lam = 0 ∧
    cBig driftLoc kernelLoc p lam = 0 ∧
    cLarge driftLoc kernelLoc p = 0 ∧
    -p * 1 + (p / 2) * (0 + (p - 2) * 0) + 0 + 0 < 0 ∧
    ¬ BddAbove ((levyTypeOp driftLoc kernelLoc V) '' Metric.closedBall 0 1) ∧
    ∀ (f : ℝ → ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      ¬ IsGeneratorLyapunov (levyTypeOp driftLoc kernelLoc) V f K_set C := by
  intro p lam V
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in cobounded (EuclideanSpace ℝ (Fin 1)), 1 < ‖x‖ :=
    eventually_norm_gt_cobounded 1
  have hφ : IsRadialCutoff p (canonicalRadialCutoff 1 p) :=
    isRadialCutoff_canonicalRadialCutoff (by norm_num)
  have hcNeg : cTildeDriftNeg driftLoc kernelLoc p lam = 0 := by
    have : (cobounded (EuclideanSpace ℝ (Fin 1))).NeBot := cobounded_neBot_dim zero_lt_one
    rw [cTildeDriftNeg_def]
    have hev : (fun x ↦ ENNReal.ofReal (phiBallNeg kernelLoc p lam x) /
        ENNReal.ofReal (phiDrift driftLoc kernelLoc p x)) =ᶠ[
        cobounded (EuclideanSpace ℝ (Fin 1))] fun _ ↦ (0 : ℝ≥0∞) :=
      h1.mono fun x hx ↦ by
        dsimp only
        rw [phiBallNeg_apply, kernelLoc_eq_zero_of_half_le (by linarith)]; simp
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  have hunbdd : ∀ M : ℝ, ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      M < levyTypeOp driftLoc kernelLoc V x := by
    intro M
    obtain ⟨n, hn⟩ := exists_nat_gt (8 * max M 0)
    set t : ℝ := (n : ℝ) + 4
    have ht_pos : 0 < t := by positivity
    have ht_ge4 : 4 ≤ t := by dsimp only [t]; linarith
    set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    set x : EuclideanSpace ℝ (Fin 1) := t⁻¹ • e
    have hx_norm : ‖x‖ = t⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), he_norm, mul_one]
    have hx_le_quarter : ‖x‖ ≤ 1 / 4 := by
      rw [hx_norm, one_div]; exact inv_anti₀ (by norm_num) ht_ge4
    have hx_mem : x ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hV_const : V =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have ho : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
      filter_upwards [ho] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hst : Real.smoothTransition (2 * ‖y‖ - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      change 1 + (canonicalRadialCutoff 1 (1 / 2) y) ^ (1 / 2 : ℝ) = 1
      rw [canonicalRadialCutoff_apply, hst, Real.zero_rpow (by norm_num), zero_mul,
        Real.zero_rpow (by norm_num), add_zero]
    have hgrad0 : eucGrad V x = 0 := by
      have hfderiv : fderiv ℝ V x = 0 := by
        rw [hV_const.fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) x).fderiv
      apply ext_inner_right ℝ; intro v
      rw [inner_eucGrad, hfderiv, zero_apply, inner_zero_left]
    have hVx : V x = 1 := hV_const.eq_of_nhds
    have hx4_eq : ‖x‖ ^ (-4 : ℝ) = t ^ 4 := by
      rw [hx_norm, ← Real.rpow_neg_one t, ← Real.rpow_mul ht_pos.le]
      norm_num
    have ht4_ge : 256 ≤ t ^ 4 := by
      have h256 : (4 : ℝ) ^ 4 = 256 := by norm_num
      exact h256 ▸ pow_le_pow_left₀ (by norm_num) ht_ge4 4
    have hjv : jumpVecLoc x = (t ^ 4) • e := by
      rw [jumpVecLoc, hx4_eq, max_eq_right (by linarith)]
    have hxu_norm : ‖x + jumpVecLoc x‖ = t⁻¹ + t ^ 4 := by
      have hsum : x + jumpVecLoc x = (t⁻¹ + t ^ 4) • e := by rw [hjv, ← add_smul]
      rw [hsum, norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
    have hxu_gt1 : 1 < ‖x + jumpVecLoc x‖ := by
      rw [hxu_norm]; linarith [inv_nonneg.mpr ht_pos.le]
    have hVxu : V (x + jumpVecLoc x) = 1 + (t⁻¹ + t ^ 4) ^ (1 / 2 : ℝ) := by
      change radialPowerLyapunov p _ _ = _
      rw [radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 hxu_gt1, hxu_norm]
    have hrpow_ge : t ^ 2 ≤ (t⁻¹ + t ^ 4) ^ (1 / 2 : ℝ) := by
      have ht2 : (t ^ 4) ^ (1 / 2 : ℝ) = t ^ 2 := by
        rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht_pos.le]; norm_num
      exact ht2 ▸ Real.rpow_le_rpow (by positivity)
        (by linarith [inv_nonneg.mpr ht_pos.le] : t ^ 4 ≤ t⁻¹ + t ^ 4) (by norm_num)
    have hwt_ge : (1 / 4 : ℝ) * t⁻¹ ≤ jumpWtLoc x := by
      rw [jumpWtLoc, hx_norm, max_eq_right (by linarith [hx_norm ▸ hx_le_quarter])]
      have hquarter : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) - t⁻¹ := by linarith [hx_norm ▸ hx_le_quarter]
      exact mul_le_mul_of_nonneg_left hquarter (inv_nonneg.mpr ht_pos.le) |>.trans_eq' (by ring)
    have hnot : ¬ ‖jumpVecLoc x‖ < 1 := not_lt.mpr (by linarith [norm_jumpVecLoc_ge_two x])
    have hop_eq : levyTypeOp driftLoc kernelLoc V x =
        jumpWtLoc x * (t⁻¹ + t ^ 4) ^ (1 / 2 : ℝ) := by
      rw [levyTypeOp_apply, hgrad0, inner_zero_right, zero_add, kernelLoc,
        integral_smul_dirac (E := ℝ) (jumpWtLoc_nonneg x), smul_eq_mul, levyTypeIntegrand_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hVxu, hVx]
      ring
    have hop_ge : (1 / 4 : ℝ) * t ≤ levyTypeOp driftLoc kernelLoc V x := by
      rw [hop_eq]
      have hprod : ((1 / 4 : ℝ) * t⁻¹) * t ^ 2 = (1 / 4 : ℝ) * t := by
        field_simp [ht_pos.ne']
      exact hprod ▸ mul_le_mul hwt_ge hrpow_ge (sq_nonneg t) (jumpWtLoc_nonneg x)
    refine ⟨x, hx_mem, ?_⟩
    have hM_le : M ≤ max M 0 := le_max_left M 0
    have hM_nn : 0 ≤ max M 0 := le_max_right M 0
    have hn_lt : 8 * max M 0 < t := by dsimp only [t]; linarith
    linarith
  refine ⟨isLevyMeasure_kernelLoc, mem_levyTypeDomain_kernelLoc, hasBoundedContSymbol_kernelLoc,
    hasVanishingLargeScaleSymbol_kernelLoc, h1.mono fun x hx ↦ (driftGen_kernelLoc_eq hx).le,
    ⟨zero_lt_one, by norm_num, h1.mono fun x hx ↦ by rw [one_mul, phiDrift_kernelLoc_eq hx]⟩,
    by norm_num,
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _
      (h1.mono fun x hx ↦ by
        rw [phiBallPos_apply, kernelLoc_eq_zero_of_half_le (by linarith)]; simp),
    hcNeg,
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _
      (h1.mono fun x hx ↦ by
        rw [phiBig_apply, kernelLoc_eq_zero_of_half_le (by linarith)]; simp),
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _
      (h1.mono fun x hx ↦ by
        rw [phiLarge_apply, kernelLoc_eq_zero_of_half_le (by linarith)]; simp),
    by norm_num, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨x, hx_mem, hx_gt⟩ := hunbdd M
    linarith [hM ⟨x, hx_mem, rfl⟩]
  · intro f K_set C hL
    obtain ⟨_, hV1, _, _, _, _, hf, _, hLV, _⟩ := hL
    obtain ⟨x, _, hx_gt⟩ := hunbdd C
    linarith [hf.pos (hV1 x), hLV x]

end LocalBoundednessCounterexample

end Papers.arxiv_2509_19177
