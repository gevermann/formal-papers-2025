module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.HeteroclinicKernel
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Path Derivative and Contraction Bound along Linear Perturbation Paths

Path-derivative formula and uniform $0.98 + 200000(p_1 + R)$ contraction bound for the
log-centroid operator along linear paths in $C_b(\mathbb{R})$ (`arXiv:2510.22428`).

## Main declarations
- `abs_pathVal_sub_le`: uniform Lipschitz contraction bound along linear perturbation paths
  $u_t = (1 - t) u_1 + t u_2$ solving the centroid root equation.

## Source correspondence
- Supports the Banach fixed-point construction in `HeteroclinicCounterexample.lean`, which
  refutes Theorem 4.1 (`thm:GSP`), Remark 4.3 (`rem:weaker`), and Lemma 4.6 (`lem:wm-var`,
  Eqs. (4.8)–(4.9)) of `arXiv:2510.22428`.

## Formalization notes
- Uses one-dimensional implicit path differentiation along the convex segment $(1 - t) u_1 + t u_2$
  in `BoundedContinuousFunction`, avoiding Fréchet differentiation on Banach spaces.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open Metric (closedBall ball)
open Real (log exp sqrt)
open intervalIntegral (integral_of_le integral_add_adjacent_intervals
  integral_mono_on_of_le_Ioo abs_integral_le_integral_abs mul_integral_comp_mul_left)
open scoped Topology BoundedContinuousFunction

private noncomputable def uPath (u₁ u₂ : ℝ →ᵇ ℝ) (t : ℝ) : ℝ →ᵇ ℝ := (1 - t) • u₁ + t • u₂
private lemma uPath_apply (u₁ u₂ : ℝ →ᵇ ℝ) (t τ : ℝ) :
    uPath u₁ u₂ t τ = (1 - t) * u₁ τ + t * u₂ τ := by simp [uPath]
private noncomputable def δu (u₁ u₂ : ℝ →ᵇ ℝ) (y : ℝ) : ℝ := u₂ (log y) - u₁ (log y)
private lemma abs_δu_le {u₁ u₂ : ℝ →ᵇ ℝ} (y : ℝ) : |δu u₁ u₂ y| ≤ ‖u₂ - u₁‖ := by
  simpa [δu] using (u₂ - u₁).norm_coe_le_norm (log y)
private noncomputable def pathVal (p₁ p₂ lam x : ℝ) (u₁ u₂ : ℝ →ᵇ ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / wFn x) * log (fnG (fPert p₁ p₂ (uPath u₁ u₂ t)) (a t) /
    (2 * lam * fnF (fPert p₁ p₂ (uPath u₁ u₂ t)) (a t) * fBase p₁ p₂ x))
private lemma mem_Icc_of_mem_uIcc {c d y lo hi : ℝ} (hc : c ∈ Icc lo hi) (hd : d ∈ Icc lo hi)
    (hy : y ∈ uIcc c d) : y ∈ Icc lo hi := (mem_uIcc.mp hy).elim
  (fun h ↦ ⟨hc.1.trans h.1, h.2.trans hd.2⟩) fun h ↦ ⟨hd.1.trans h.1, h.2.trans hc.2⟩
private lemma uPath_abs_le_of_mem {u₁ u₂ : ℝ →ᵇ ℝ} {R t : ℝ} (hu1 : u₁ ∈ closedBall 0 R)
    (hu2 : u₂ ∈ closedBall 0 R) (ht : t ∈ Icc (0 : ℝ) 1) (τ : ℝ) : |uPath u₁ u₂ t τ| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu1 hu2
  have h1 : |u₁ τ| ≤ R := (u₁.norm_coe_le_norm τ).trans hu1
  have h2 : |u₂ τ| ≤ R := (u₂.norm_coe_le_norm τ).trans hu2
  rw [uPath_apply]; have ha := abs_add_le ((1 - t) * u₁ τ) (t * u₂ τ)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at ha
  exact ha.trans ((by gcongr <;> [exact sub_nonneg.mpr ht.2; exact ht.1] :
    (1 - t) * |u₁ τ| + t * |u₂ τ| ≤ (1 - t) * R + t * R).trans_eq (by ring))
private lemma fPert_uPath_exp_le {R : ℝ} {u₁ u₂ : ℝ →ᵇ ℝ} (hu1 : u₁ ∈ closedBall 0 R)
    (hu2 : u₂ ∈ closedBall 0 R) {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : 0 < y) :
    exp (-R / 2) ≤ exp (wFn y * uPath u₁ u₂ t (log y)) ∧
      exp (wFn y * uPath u₁ u₂ t (log y)) ≤ exp (R / 2) := by
  have habs : |wFn y * uPath u₁ u₂ t (log y)| ≤ R / 2 := by
    rw [abs_mul, abs_of_pos (wFn_pos hy)]
    exact (mul_le_mul (wFn_le_half hy.le) (uPath_abs_le_of_mem hu1 hu2 ht _) (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1]),
    Real.exp_le_exp.mpr (abs_le.mp habs).2⟩
private lemma tendsto_of_mem_uIcc {α η : ℝ → ℝ} {t₀ b₀ : ℝ} (hα : Tendsto α (𝓝[≠] t₀) (𝓝 b₀))
    (hmem : ∀ᶠ t in 𝓝[≠] t₀, η t ∈ uIcc b₀ (α t)) : Tendsto η (𝓝[≠] t₀) (𝓝 b₀) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [min_self] using (tendsto_const_nhds (x := b₀)).min hα)
    (by simpa [max_self] using (tendsto_const_nhds (x := b₀)).max hα)
    (hmem.mono fun _ ht ↦ (mem_uIcc.mp ht).elim
      (fun h ↦ (min_le_left _ _).trans h.1) fun h ↦ (min_le_right _ _).trans h.1)
    (hmem.mono fun _ ht ↦ (mem_uIcc.mp ht).elim
      (fun h ↦ h.2.trans (le_max_right _ _)) fun h ↦ h.2.trans (le_max_left _ _))
private lemma exists_mvt_uIcc {Φ Φ' : ℝ → ℝ} {c d : ℝ}
    (hd : ∀ y ∈ uIcc c d, HasDerivAt Φ (Φ' y) y) :
    ∃ ξ ∈ uIcc c d, Φ d - Φ c = Φ' ξ * (d - c) := by
  rcases lt_trichotomy c d with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope Φ Φ' hlt (fun y hy ↦ (hd y (mem_uIcc.mpr
      (Or.inl hy))).continuousAt.continuousWithinAt) fun y hy ↦ hd y (mem_uIcc.mpr (Or.inl
        (Ioo_subset_Icc_self hy)))
    exact ⟨ξ, mem_uIcc.mpr (Or.inl ⟨hξ.1.le, hξ.2.le⟩),
      by rw [hs]; field_simp [sub_ne_zero.mpr hlt.ne']⟩
  · exact ⟨c, mem_uIcc.mpr (Or.inl ⟨le_rfl, le_rfl⟩), by simp⟩
  · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope Φ Φ' hgt (fun y hy ↦ (hd y (mem_uIcc.mpr
      (Or.inr hy))).continuousAt.continuousWithinAt) fun y hy ↦ hd y (mem_uIcc.mpr (Or.inr
        (Ioo_subset_Icc_self hy)))
    exact ⟨ξ, mem_uIcc.mpr (Or.inr ⟨hξ.1.le, hξ.2.le⟩),
      by rw [hs]; field_simp [sub_ne_zero.mpr hgt.ne']; ring⟩
private lemma hasDerivAt_fPert_uPath {p₁ p₂ : ℝ} (u₁ u₂ : ℝ →ᵇ ℝ) (t : ℝ) {y : ℝ} :
    HasDerivAt (fun s ↦ fPert p₁ p₂ (uPath u₁ u₂ s) y)
      (wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t) y) t := by
  have h_lin : HasDerivAt (fun s ↦ (1 - s) * u₁ (log y) + s * u₂ (log y)) (δu u₁ u₂ y) t :=
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const _).add
      ((hasDerivAt_id t).mul_const _)).congr_deriv (by dsimp [δu]; ring)
  rw [show (fun s ↦ fPert p₁ p₂ (uPath u₁ u₂ s) y) = fun s ↦ fBase p₁ p₂ y * exp (wFn y *
    ((1 - s) * u₁ (log y) + s * u₂ (log y))) from funext fun s ↦ by rw [fPert_def, uPath_apply]]
  exact ((h_lin.const_mul (wFn y)).exp.const_mul (fBase p₁ p₂ y)).congr_deriv
    (by rw [fPert_def, uPath_apply]; ring)
private lemma continuousOn_fPert_uPath {p₁ p₂ : ℝ} (u₁ u₂ : ℝ →ᵇ ℝ) (t : ℝ) :
    ContinuousOn (fPert p₁ p₂ (uPath u₁ u₂ t)) (Ioi 0) :=
  continuousOn_fPert (uPath u₁ u₂ t).continuous
private lemma tendsto_fPert_uPath {p₁ p₂ R : ℝ} (hp1 : 0 < p₁) {u₁ u₂ : ℝ →ᵇ ℝ}
    (hu1 : u₁ ∈ closedBall 0 R) (hu2 : u₂ ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Tendsto (fPert p₁ p₂ (uPath u₁ u₂ t)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_fPert_zero hp1 (uPath_abs_le_of_mem hu1 hu2 ht)
private lemma continuousOn_wFn_diff_u (u₁ u₂ : ℝ →ᵇ ℝ) :
    ContinuousOn (fun y ↦ wFn y * δu u₁ u₂ y) (Ioi 0) := fun y hy ↦ by
  have hw : ContinuousAt wFn y := Real.continuous_sqrt.continuousAt.div
    ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id) (by linarith [show 0 < y from hy])
  have hlog := Real.continuousAt_log (ne_of_gt hy)
  exact (hw.mul ((u₂.continuous.continuousAt.comp hlog).sub
    (u₁.continuous.continuousAt.comp hlog))).continuousWithinAt
private lemma intervalIntegrable_weight_wFn_diff_fPert {p₁ p₂ R b : ℝ} (hp1 : 0 < p₁)
    (hb : 0 ≤ b) (u₁ u₂ : ℝ →ᵇ ℝ) {u : ℝ → ℝ} (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {w : ℝ → ℝ} (hw : Continuous w) : IntervalIntegrable
      (fun y ↦ w y * wFn y * δu u₁ u₂ y * fPert p₁ p₂ u y) volume 0 b := by
  have hc : ContinuousOn (fun y ↦ w y * (wFn y * δu u₁ u₂ y) * fPert p₁ p₂ u y) (Ioi 0) :=
    fun y hy ↦ (hw.continuousAt.continuousWithinAt.mul (continuousOn_wFn_diff_u u₁ u₂ y hy)).mul
      (continuousOn_fPert hu_cont y hy)
  obtain ⟨W, hW⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc 0 (b + 1)))
  have hW0 : 0 ≤ W := (norm_nonneg (w 0)).trans (hW 0 ⟨le_rfl, by linarith⟩)
  have h0 : Tendsto (fun y ↦ w y * (wFn y * δu u₁ u₂ y) * fPert p₁ p₂ u y)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ <| by simpa only [mul_zero] using
      (tendsto_fPert_zero (p₂ := p₂) hp1 hu).const_mul (W * ((1 / 2) * ‖u₂ - u₁‖))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds
      (by linarith : (0 : ℝ) < b + 1))] with y (hy0 : 0 < y) (hyb : y < b + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (wFn_pos hy0),
      abs_of_pos (fPert_pos hy0)]
    have hWy : |w y| ≤ W := (Real.norm_eq_abs (w y)) ▸ hW y ⟨hy0.le, hyb.le⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul hWy (mul_le_mul (wFn_le_half hy0.le)
      (abs_δu_le _) (abs_nonneg _) (by norm_num)) (mul_nonneg (wFn_pos hy0).le (abs_nonneg _))
      hW0) (fPert_pos hy0).le
  exact (intervalIntegrable_of_continuousOn_Ioi hc h0 hb).congr fun _ _ ↦ by ring
private lemma hasDerivAt_integral_mul_fPert_pow {p₁ p₂ b : ℝ} (hb : 0 ≤ b) (u₁ u₂ : ℝ →ᵇ ℝ)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ioi 0)) {W : ℝ} (hW : ∀ y ∈ Ioc 0 b, |w y| ≤ W)
    (k : ℕ) (hi_base : IntervalIntegrable (fun y ↦ fBase p₁ p₂ y ^ k) volume 0 b) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..b, w y * fPert p₁ p₂ (uPath u₁ u₂ t) y ^ k)
      (∫ y in (0 : ℝ)..b, (k : ℝ) * w y * wFn y * δu u₁ u₂ y *
        fPert p₁ p₂ (uPath u₁ u₂ t₀) y ^ k) t₀ := by
  let F (t y : ℝ) := w y * fPert p₁ p₂ (uPath u₁ u₂ t) y ^ k
  let F' (t y : ℝ) := (k : ℝ) * w y * wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t) y ^ k
  set M : ℝ := (|t₀| + 2) * ‖u₁‖ + (|t₀| + 1) * ‖u₂‖; set E₀ : ℝ := exp (M / 2) ^ k
  set C : ℝ := (k : ℝ) * |W| * (1 / 2) * ‖u₂ - u₁‖ * E₀; let μ := volume.restrict (Ioc 0 b)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := Eventually.of_forall fun t ↦
    ((hw_cont.mul ((continuousOn_fPert_uPath u₁ u₂ t).pow k)).mono
      Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hi_k := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hi_base
  have hexp_le : ∀ {t y : ℝ}, t ∈ ball t₀ 1 → 0 < y →
      exp (wFn y * uPath u₁ u₂ t (log y)) ^ k ≤ E₀ := fun {t y} ht hy0 ↦ by
    have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
    have h_u : |uPath u₁ u₂ t (log y)| ≤ M := by
      have ht_bd : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
      have h1t_bd : |1 - t| ≤ |t₀| + 2 := (abs_sub _ _).trans (by norm_num; linarith)
      rw [uPath_apply]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      dsimp [M]; gcongr <;> [exact u₁.norm_coe_le_norm _; exact u₂.norm_coe_le_norm _]
    dsimp [E₀]; gcongr; refine (le_abs_self _).trans ?_; rw [abs_mul, abs_of_pos (wFn_pos hy0)]
    exact (mul_le_mul (wFn_le_half hy0.le) h_u (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hF_int : Integrable (F t₀) μ := (hi_k.const_mul (|W| * E₀)).mono' hF_meas.self_of_nhds <|
    by
      rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (fPert_pos hy.1) k), fPert_def, mul_pow]
      have hbp := (fBase_pos (p₁ := p₁) (p₂ := p₂) hy.1).le
      linarith [mul_le_mul ((hW y hy).trans (le_abs_self _)) (mul_le_mul_of_nonneg_left
        (hexp_le (Metric.mem_ball_self zero_lt_one) hy.1) (pow_nonneg hbp k))
        (mul_nonneg (pow_nonneg hbp k) (pow_nonneg (Real.exp_pos _).le k)) (abs_nonneg _)]
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := ((show ContinuousOn (fun y ↦ (k : ℝ) * w y *
    (wFn y * δu u₁ u₂ y) * fPert p₁ p₂ (uPath u₁ u₂ t₀) y ^ k) (Ioc 0 b) from fun y hy ↦
    (((continuousWithinAt_const.mul (hw_cont y hy.1)).mul (continuousOn_wFn_diff_u u₁ u₂ y
      hy.1)).mul (((continuousOn_fPert_uPath u₁ u₂ t₀).pow k) y hy.1)).mono
      Ioc_subset_Ioi_self).congr fun _ _ ↦ by dsimp [F']; ring).aestronglyMeasurable
    measurableSet_Ioc
  have h_bound : ∀ᵐ y ∂μ, ∀ t ∈ ball t₀ 1, ‖F' t y‖ ≤ C * fBase p₁ p₂ y ^ k := by
    rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun y hy t ht ↦ ?_
    dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast,
      abs_of_pos (wFn_pos hy.1), abs_of_pos (pow_pos (fPert_pos hy.1) k), fPert_def, mul_pow]
    have hbp := (fBase_pos (p₁ := p₁) (p₂ := p₂) hy.1).le
    have h1 := (hW y hy).trans (le_abs_self _); have h2 := wFn_le_half hy.1.le
    have h3 := abs_δu_le (u₁ := u₁) (u₂ := u₂) y; have h4 := hexp_le ht hy.1
    have h5 := (wFn_pos hy.1).le; dsimp [C]
    exact (show _ = _ by ring).trans_le (by gcongr : (k : ℝ) * |w y| * wFn y * |δu u₁ u₂ y| *
      exp (wFn y * uPath u₁ u₂ t (log y)) ^ k * fBase p₁ p₂ y ^ k ≤ _)
  have h_diff : ∀ᵐ y ∂μ, ∀ t ∈ ball t₀ 1, HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun y hy t _ ↦
      (((hasDerivAt_fPert_uPath u₁ u₂ t).pow k).const_mul (w y)).congr_deriv ?_
    rcases k with _ | k <;> [simp [F'];
      (simp only [F', Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, pow_succ]; ring)]
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀
    zero_lt_one) hF_meas hF_int hF'_meas h_bound (hi_k.const_mul C) h_diff).2
  dsimp only [μ] at key; simp_rw [← integral_of_le hb] at key; exact key
private lemma integrable_fBase {p₁ p₂ b : ℝ} (hp1 : 0 < p₁) (hb : 0 ≤ b) :
    IntervalIntegrable (fBase p₁ p₂) volume 0 b :=
  intervalIntegrable_of_continuousOn_Ioi (continuousOn_fBase p₁ p₂) (tendsto_fBase_zero hp1) hb
private lemma hasDerivAt_fnF_uPath {p₁ p₂ b : ℝ} (hp1 : 0 < p₁) (hb : 0 ≤ b) (u₁ u₂ : ℝ →ᵇ ℝ)
    (t₀ : ℝ) : HasDerivAt (fun t ↦ fnF (fPert p₁ p₂ (uPath u₁ u₂ t)) b)
      (∫ y in (0 : ℝ)..b, wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t₀) y) t₀ := by
  simpa only [fnF_def, pow_one, Nat.cast_one, one_mul] using hasDerivAt_integral_mul_fPert_pow hb
    u₁ u₂ (fun _ ↦ 1) continuousOn_const (W := 1) (fun _ _ ↦ by norm_num) 1
    ((integrable_fBase hp1 hb).congr fun _ _ ↦ (pow_one _).symm) t₀
private lemma hasDerivAt_fnG_uPath {p₁ p₂ b : ℝ} (hp1 : 0 < p₁) (hb : 0 ≤ b) (u₁ u₂ : ℝ →ᵇ ℝ)
    (t₀ : ℝ) : HasDerivAt (fun t ↦ fnG (fPert p₁ p₂ (uPath u₁ u₂ t)) b)
      (∫ y in (0 : ℝ)..b, 2 * wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t₀) y ^ 2) t₀ := by
  simpa only [fnG_def, one_mul, Nat.cast_ofNat, mul_one] using
    hasDerivAt_integral_mul_fPert_pow hb u₁ u₂ (fun _ ↦ 1) continuousOn_const (W := 1)
      (fun _ _ ↦ by norm_num) 2 (intervalIntegrable_sq_of_continuousOn_Ioi
        (continuousOn_fBase p₁ p₂) (tendsto_fBase_zero hp1) hb) t₀
private lemma hasDerivAt_phi_t {p₁ p₂ R x b : ℝ} (hp1 : 0 < p₁) (hb : 0 ≤ b) {u₁ u₂ : ℝ →ᵇ ℝ}
    (hu1 : u₁ ∈ closedBall 0 R) (hu2 : u₂ ∈ closedBall 0 R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ fnH (fPert p₁ p₂ (uPath u₁ u₂ s)) b -
      x * fnF (fPert p₁ p₂ (uPath u₁ u₂ s)) b) (∫ y in (0 : ℝ)..b,
        (y - x) * wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t) y) t := by
  have hH : HasDerivAt (fun s ↦ fnH (fPert p₁ p₂ (uPath u₁ u₂ s)) b) (∫ y in (0 : ℝ)..b,
      y * wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t) y) t := by
    simpa only [fnH_def, id_eq, pow_one, Nat.cast_one, one_mul] using
      hasDerivAt_integral_mul_fPert_pow hb u₁ u₂ id continuousOn_id (W := b)
        (fun y hy ↦ by dsimp; rw [abs_of_pos hy.1]; exact hy.2) 1
        ((integrable_fBase hp1 hb).congr fun _ _ ↦ (pow_one _).symm) t
  have hiH := intervalIntegrable_weight_wFn_diff_fPert (p₂ := p₂) hp1 hb u₁ u₂
    (uPath u₁ u₂ t).continuous (uPath_abs_le_of_mem hu1 hu2 ht) continuous_id
  have hiF := intervalIntegrable_weight_wFn_diff_fPert (p₂ := p₂) hp1 hb u₁ u₂
    (uPath u₁ u₂ t).continuous (uPath_abs_le_of_mem hu1 hu2 ht) (w := fun _ ↦ 1) continuous_const
  simp only [id_eq, one_mul] at hiH hiF
  refine (hH.sub ((hasDerivAt_fnF_uPath (p₂ := p₂) hp1 hb u₁ u₂ t).const_mul x)).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hiH
    (hiF.const_mul x)]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma phi_y_mvt {p₁ p₂ R x : ℝ} (hp1 : 0 < p₁) {u₁ u₂ : ℝ →ᵇ ℝ}
    (hu1 : u₁ ∈ closedBall 0 R) (hu2 : u₂ ∈ closedBall 0 R) {t c d : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc ((4 / 3) * x) (4 * x))
    (hd : d ∈ Icc ((4 / 3) * x) (4 * x)) (hx : 0 < x) :
    ∃ ξ ∈ uIcc c d, (ξ - x) * fPert p₁ p₂ (uPath u₁ u₂ t) ξ * (d - c) =
      (fnH (fPert p₁ p₂ (uPath u₁ u₂ t)) d - x * fnF (fPert p₁ p₂ (uPath u₁ u₂ t)) d) -
      (fnH (fPert p₁ p₂ (uPath u₁ u₂ t)) c - x * fnF (fPert p₁ p₂ (uPath u₁ u₂ t)) c) := by
  let f := fPert p₁ p₂ (uPath u₁ u₂ t)
  obtain ⟨ξ, hξ, hm⟩ := exists_mvt_uIcc (c := c) (d := d) (Φ := fun y ↦ fnH f y - x * fnF f y)
    (Φ' := fun y ↦ (y - x) * f y) fun y hy ↦ ((hasDerivAt_fnH (continuousOn_fPert_uPath u₁ u₂ t)
      (tendsto_fPert_uPath hp1 hu1 hu2 ht) (by linarith [(mem_Icc_of_mem_uIcc hc hd hy).1])).sub
      ((hasDerivAt_fnF (continuousOn_fPert_uPath u₁ u₂ t) (tendsto_fPert_uPath hp1 hu1 hu2 ht)
        (by linarith [(mem_Icc_of_mem_uIcc hc hd hy).1])).const_mul x)).congr_deriv (by ring)
  exact ⟨ξ, hξ, hm.symm⟩
private lemma continuousAt_fPert_uPath_prod {p₁ p₂ : ℝ} (u₁ u₂ : ℝ →ᵇ ℝ) {t₀ b₀ : ℝ}
    (hb₀ : 0 < b₀) : ContinuousAt (fun p : ℝ × ℝ ↦ fPert p₁ p₂ (uPath u₁ u₂ p.1) p.2)
      (t₀, b₀) := by
  have hc_w : ContinuousAt wFn b₀ := Real.continuous_sqrt.continuousAt.div
    ((continuousAt_const (y := (1 : ℝ))).add continuousAt_id) (by linarith)
  have hc_log := (Real.continuousAt_log hb₀.ne').comp (continuousAt_snd (p := (t₀, b₀)))
  have hc_u : ContinuousAt (fun p : ℝ × ℝ ↦ uPath u₁ u₂ p.1 (log p.2)) (t₀, b₀) := by
    rw [show (fun p : ℝ × ℝ ↦ uPath u₁ u₂ p.1 (log p.2)) = fun p ↦ (1 - p.1) * u₁ (log p.2) +
      p.1 * u₂ (log p.2) from funext fun p ↦ by rw [uPath_apply]]
    exact ((continuousAt_const.sub continuousAt_fst).mul (u₁.continuous.continuousAt.comp
      hc_log)).add (continuousAt_fst.mul (u₂.continuous.continuousAt.comp hc_log))
  simpa only [fPert_def, Function.comp_def, Pi.mul_def] using
    (((continuousOn_fBase p₁ p₂).continuousAt (isOpen_Ioi.mem_nhds hb₀)).comp
      (continuousAt_snd (p := (t₀, b₀)))).mul (Real.continuous_exp.continuousAt.comp
      ((hc_w.comp (continuousAt_snd (p := (t₀, b₀)))).mul hc_u))
private lemma fBase_le_of_le {p₁ p₂ a b : ℝ} (hp1 : 0 < p₁) (hp2 : p₁ ≤ p₂)
    (ha : 0 < a) (hab : a ≤ b) : fBase p₁ p₂ a ≤ fBase p₁ p₂ b := by
  rw [fBase_def, fBase_def]; exact mul_le_mul (Real.rpow_le_rpow ha.le hab hp1.le)
    (Real.rpow_le_rpow (by linarith) (by linarith) (sub_nonneg.mpr hp2))
    (Real.rpow_pos_of_pos (by linarith) _).le (Real.rpow_pos_of_pos (by linarith) _).le

private lemma phi_lipschitz_t {p₁ p₂ R x : ℝ} (hp1 : 0 < p₁) (hx : 0 < x) (u₁ u₂ : ℝ →ᵇ ℝ)
    (hu1 : u₁ ∈ closedBall 0 R) (hu2 : u₂ ∈ closedBall 0 R) :
    ∃ K₀ : ℝ, ∀ b ∈ Icc ((4 / 3) * x) (4 * x), ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      |(fnH (fPert p₁ p₂ (uPath u₁ u₂ t₁)) b - x * fnF (fPert p₁ p₂ (uPath u₁ u₂ t₁)) b) -
        (fnH (fPert p₁ p₂ (uPath u₁ u₂ t₂)) b - x * fnF (fPert p₁ p₂ (uPath u₁ u₂ t₂)) b)| ≤
        K₀ * |t₁ - t₂| := by
  set M : ℝ := 2 * x * exp (R / 2) * ‖u₂ - u₁‖
  have hi4 := integrable_fBase (p₁ := p₁) (p₂ := p₂) hp1 (b := 4 * x) (by linarith)
  refine ⟨M * fnF (fBase p₁ p₂) (4 * x), fun b hb t₁ ht1 t₂ ht2 ↦ ?_⟩
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hi_b := hi4.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hb0, hb.2⟩)))
  have hF_le : fnF (fBase p₁ p₂) b ≤ fnF (fBase p₁ p₂) (4 * x) := by
    rw [fnF_def, fnF_def]
    have h_nn : 0 ≤ ∫ y in b..(4 * x), fBase p₁ p₂ y := intervalIntegral.integral_nonneg hb.2
      fun y hy ↦ (fBase_pos (by linarith [hb.1, hy.1])).le
    linarith [integral_add_adjacent_intervals hi_b (hi4.mono_set
      (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hb0, hb.2⟩)))), h_nn]
  obtain ⟨ξ, hξ, h_mvt⟩ := exists_mvt_uIcc (c := t₂) (d := t₁) (Φ := fun t ↦ fnH (fPert p₁ p₂
      (uPath u₁ u₂ t)) b - x * fnF (fPert p₁ p₂ (uPath u₁ u₂ t)) b) (Φ' := fun t ↦ ∫ y in
      (0 : ℝ)..b, (y - x) * wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t) y) fun t ht ↦
    hasDerivAt_phi_t (p₂ := p₂) hp1 hb0 hu1 hu2 (mem_Icc_of_mem_uIcc ht2 ht1 ht)
  have hξc := mem_Icc_of_mem_uIcc ht2 ht1 hξ
  have hiξ := intervalIntegrable_weight_wFn_diff_fPert (p₂ := p₂) hp1 hb0 u₁ u₂
    (uPath u₁ u₂ ξ).continuous (uPath_abs_le_of_mem hu1 hu2 hξc)
    (by fun_prop : Continuous (fun y : ℝ ↦ y - x))
  have hm := integral_mono_on_of_le_Ioo hb0 hiξ.abs (hi_b.const_mul M) fun y hy ↦ by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (wFn_pos hy.1), abs_of_pos (fPert_pos hy.1)]
    have hyx : |y - x| ≤ 4 * x := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hb.2]
    have hf : fPert p₁ p₂ (uPath u₁ u₂ ξ) y ≤ fBase p₁ p₂ y * exp (R / 2) := by
      rw [fPert_def]; exact mul_le_mul_of_nonneg_left
        (fPert_uPath_exp_le hu1 hu2 hξc hy.1).2 (fBase_pos hy.1).le
    have h1 : |y - x| * wFn y * |δu u₁ u₂ y| ≤ 2 * x * ‖u₂ - u₁‖ := by
      have h1' := wFn_le_half hy.1.le; have h2' := abs_δu_le (u₁ := u₁) (u₂ := u₂) y
      have h3' := (wFn_pos hy.1).le
      exact (by gcongr : |y - x| * wFn y * |δu u₁ u₂ y| ≤ 4 * x * (1 / 2) * ‖u₂ - u₁‖).trans_eq
        (by ring)
    exact (show _ = _ by ring).trans_le ((mul_le_mul h1 hf (fPert_pos hy.1).le
      (by positivity)).trans_eq (by dsimp [M]; ring))
  rw [intervalIntegral.integral_const_mul, ← fnF_def] at hm; rw [h_mvt, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_integral_le_integral_abs hb0).trans
    (hm.trans (mul_le_mul_of_nonneg_left hF_le (by dsimp [M]; positivity)))) (abs_nonneg _)

private lemma continuousOn_along_a {P ψ : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {x M : ℝ}
    (ha_cont : ContinuousOn a (Icc 0 1))
    (ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc ((4 / 3) * x) (4 * x))
    (hd_y : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc ((4 / 3) * x) (4 * x), HasDerivAt (P t) (ψ t y) y)
    (hψ_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc ((4 / 3) * x) (4 * x), |ψ t y| ≤ M)
    (hPt_cont : ∀ t₀ ∈ Icc (0 : ℝ) 1, ContinuousAt (fun t ↦ P t (a t₀)) t₀) :
    ContinuousOn (fun t ↦ P t (a t)) (Icc 0 1) := fun t₀ ht₀ ↦ by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖P t (a t) - P t₀ (a t₀)‖ ≤ M * |a t - a t₀| +
      |P t (a t₀) - P t₀ (a t₀)| := fun t ht ↦ by
    obtain ⟨ξ, hξ, h_mvt⟩ := exists_mvt_uIcc (c := a t₀) (d := a t) (Φ := P t) (Φ' := ψ t)
      fun y hy ↦ hd_y t ht y (mem_Icc_of_mem_uIcc (ha_mem t₀ ht₀) (ha_mem t ht) hy)
    rw [Real.norm_eq_abs]; refine (abs_sub_le (P t (a t)) (P t (a t₀)) (P t₀ (a t₀))).trans
      (add_le_add ?_ le_rfl); rw [h_mvt, abs_mul]; exact mul_le_mul_of_nonneg_right
      (hψ_bd t ht ξ (mem_Icc_of_mem_uIcc (ha_mem t₀ ht₀) (ha_mem t ht) hξ)) (abs_nonneg _)
  have ha_s : Tendsto (fun t ↦ |a t - a t₀|) (𝓝[Icc 0 1] t₀) (𝓝 0) := by simpa [sub_self] using
    ((ha_cont t₀ ht₀).sub (continuousWithinAt_const (b := a t₀))).abs.tendsto
  have hP_s : Tendsto (fun t ↦ |P t (a t₀) - P t₀ (a t₀)|) (𝓝[Icc 0 1] t₀) (𝓝 0) := by
    simpa [sub_self] using (((hPt_cont t₀ ht₀).continuousWithinAt).sub
      (continuousWithinAt_const (b := P t₀ (a t₀)))).abs.tendsto
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (eventually_nhdsWithin_of_forall
    fun _ _ ↦ norm_nonneg _) (eventually_nhdsWithin_of_forall h1)
    (by simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul ha_s).add hP_s)
private lemma hasDerivAt_along_a {P ψ : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {x t₀ a' Pt : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc ((4 / 3) * x) (4 * x))
    (ha_deriv : HasDerivAt a a' t₀) (hPt : HasDerivAt (fun t ↦ P t (a t₀)) Pt t₀)
    (hcont_ψ : ContinuousAt (Function.uncurry ψ) (t₀, a t₀)) (hd_y : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ Icc ((4 / 3) * x) (4 * x), HasDerivAt (P t) (ψ t y) y) :
    HasDerivAt (fun t ↦ P t (a t)) (ψ t₀ (a t₀) * a' + Pt) t₀ := by
  have ht₀_cc := Ioo_subset_Icc_self ht₀; have h_mvt : ∀ t : ℝ, ∃ η : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      η ∈ uIcc (a t₀) (a t) ∧ P t (a t) - P t (a t₀) = ψ t η * (a t - a t₀) := fun t ↦ by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨η, hη, h_eq⟩ := exists_mvt_uIcc (c := a t₀) (d := a t) (Φ := P t) (Φ' := ψ t)
        fun y hy ↦ hd_y t ht y (mem_Icc_of_mem_uIcc (ha_mem t₀ ht₀_cc) (ha_mem t
          (Ioo_subset_Icc_self ht)) hy); exact ⟨η, fun _ ↦ ⟨hη, h_eq⟩⟩
    · exact ⟨a t₀, fun h ↦ absurd h ht⟩
  choose η hη using h_mvt; have hη_tend := tendsto_of_mem_uIcc
    (ha_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀)] with t ht; exact (hη t ht).1)
  have hψ_tend : Tendsto (fun t ↦ ψ t (η t)) (𝓝[≠] t₀) (𝓝 (ψ t₀ (a t₀))) := by
    have hc := hcont_ψ.tendsto; rw [nhds_prod_eq] at hc; simpa [Function.comp_def] using
      hc.comp ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).prodMk hη_tend)
  refine hasDerivAt_iff_tendsto_slope.mpr (((hψ_tend.mul (hasDerivAt_iff_tendsto_slope.mp
    ha_deriv)).add (hasDerivAt_iff_tendsto_slope.mp hPt)).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀),
    self_mem_nhdsWithin] with t ht (ht_ne : t ≠ t₀)
  have hm := (hη t ht).2; rw [slope_def_field, slope_def_field, slope_def_field]
  field_simp [sub_ne_zero.mpr ht_ne]; linarith
private lemma integral_rescaled_mul_comp {a₀ c : ℝ} (g h : ℝ → ℝ)
    (heq : ∀ s, a₀ * g (a₀ * s) = c * h s) :
    (∫ y in (0 : ℝ)..a₀, g y) = c * ∫ s in (0 : ℝ)..1, h s := by
  have h1 := mul_integral_comp_mul_left (f := g) (a := 0) (b := 1) a₀
  rw [mul_zero, mul_one] at h1; rw [← h1, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ ↦ heq s
private lemma log_ratio_deriv_alg {a₀ fa₀ A B C th E a' I_A I_B I_C : ℝ} (ha₀ : a₀ ≠ 0)
    (hfa₀ : fa₀ ≠ 0) (hA : A ≠ 0) (hC : C ≠ 0) (hth : th ≠ 0) (h1th : 1 - th ≠ 0)
    (hB : B = th * A) (hE : E = (th / (1 - th)) * (A / C - 1))
    (ha' : a' = a₀ * (th * I_A - I_B) / (1 - th)) : (fa₀ ^ 2 * a' + 2 * a₀ * fa₀ ^ 2 * I_C) /
      (a₀ * fa₀ ^ 2 * C) - (fa₀ * a' + a₀ * fa₀ * I_A) / (a₀ * fa₀ * A) =
      (2 / C) * I_C - ((1 - E) / A) * I_A - (E / B) * I_B := by
  subst hB hE ha'; rw [show (th / (1 - th)) * (A / C - 1) / (th * A) = (A - C) / ((1 - th) * A *
    C) by field_simp [hA, hC, hth, h1th]]; field_simp [ha₀, hfa₀, hA, hC, h1th]; ring
private lemma fnFG_fPert_pos {p₁ p₂ R x : ℝ} (hp1 : 0 < p₁) {u₁ u₂ : ℝ →ᵇ ℝ}
    (hu1 : u₁ ∈ closedBall 0 R) (hu2 : u₂ ∈ closedBall 0 R) {a : ℝ → ℝ}
    (ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc ((4 / 3) * x) (4 * x)) (hx : 0 < x) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < fnF (fPert p₁ p₂ (uPath u₁ u₂ t)) (a t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < fnG (fPert p₁ p₂ (uPath u₁ u₂ t)) (a t)) :=
  ⟨fun t ht ↦ fnF_pos (continuousOn_fPert_uPath u₁ u₂ t) (tendsto_fPert_uPath hp1 hu1 hu2 ht)
    (fun _ hy ↦ fPert_pos hy) (by linarith [(ha_mem t ht).1]), fun t ht ↦ fnG_pos
    (continuousOn_fPert_uPath u₁ u₂ t) (tendsto_fPert_uPath hp1 hu1 hu2 ht) (fun _ hy ↦
    fPert_pos hy) (by linarith [(ha_mem t ht).1])⟩
private lemma intervalIntegrable_linKernel_parts {p₁ p₂ R a₀ : ℝ} (hp1 : 0 < p₁)
    {u₁ u₂ : ℝ →ᵇ ℝ} (hu1 : u₁ ∈ closedBall 0 R) (hu2 : u₂ ∈ closedBall 0 R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha₀ : 0 < a₀) : let f := fPert p₁ p₂ (uPath u₁ u₂ t)
    let δw : ℝ → ℝ := fun s ↦ wFn (a₀ * s) * δu u₁ u₂ (a₀ * s)
    IntervalIntegrable (fun s ↦ rescaledShape f a₀ s * δw s) volume 0 1 ∧
    IntervalIntegrable (fun s ↦ s * rescaledShape f a₀ s * δw s) volume 0 1 ∧
    IntervalIntegrable (fun s ↦ rescaledShape f a₀ s ^ 2 * δw s) volume 0 1 ∧
    IntervalIntegrable (fun s ↦ linKernel f a₀ s) volume 0 1 ∧
    ContinuousOn (fun s ↦ wFn (a₀ * s)) (uIcc 0 1) ∧
    IntervalIntegrable (fun s ↦ linKernel f a₀ s * wFn (a₀ * s) * δu u₁ u₂ (a₀ * s))
      volume 0 1 := by
  intro f δw
  have hcont_w : ContinuousOn (fun s ↦ wFn (a₀ * s)) (uIcc 0 1) := uIcc_of_le (zero_le_one :
    (0 : ℝ) ≤ 1) ▸ ((Real.continuous_sqrt.continuousOn.comp (continuousOn_const.mul
    continuousOn_id) (fun _ _ ↦ mem_univ _)).div (continuousOn_const.add (continuousOn_const.mul
    continuousOn_id)) fun s hs ↦ by change 1 + a₀ * s ≠ 0; nlinarith [hs.1]).congr fun _ _ ↦ rfl
  have hδw : ContinuousOn δw (uIcc 0 1) := fun s hs ↦ by
    rcases eq_or_lt_of_le (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs).1 with rfl | hs0
    · rw [ContinuousWithinAt, show δw 0 = 0 by simp [δw, wFn_def]]
      refine squeeze_zero_norm' ?_ <| by simpa [wFn_def] using
        ((hcont_w 0 hs).mul_const ‖u₂ - u₁‖).tendsto
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hq).1
      have hw : 0 ≤ wFn (a₀ * q) := by
        rw [wFn_def]; exact div_nonneg (Real.sqrt_nonneg _) (by nlinarith)
      rw [Real.norm_eq_abs]; dsimp [δw]; rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (abs_δu_le _) hw
    · have hlog : ContinuousAt (fun q ↦ log (a₀ * q)) s := (Real.continuousAt_log
        (mul_pos ha₀ hs0).ne').comp (continuousAt_id.const_mul a₀)
      exact (hcont_w s hs).mul (((u₂.continuous.continuousAt.comp hlog).sub
        (u₁.continuous.continuousAt.comp hlog)).continuousWithinAt)
  have hi_g := integrable_rescaledShape_fPert p₂ hp1 (uPath u₁ u₂ t).continuous
    (uPath_abs_le_of_mem hu1 hu2 ht) ha₀; have hiA := hi_g.mul_continuousOn hδw
  have hi_g2 := integrable_rescaledShape_sq_fPert p₂ hp1 (uPath u₁ u₂ t).continuous
    (uPath_abs_le_of_mem hu1 hu2 ht) ha₀
  have hi_K : IntervalIntegrable (fun s ↦ linKernel f a₀ s) volume 0 1 :=
    (((hi_g2.const_mul (2 / normMomentC f a₀)).sub (hi_g.const_mul ((1 - tildeE f a₀) /
      normMomentA f a₀))).sub (((hi_g.mul_continuousOn continuous_id.continuousOn).congr
      fun _ _ ↦ mul_comm _ _).const_mul (tildeE f a₀ / normMomentB f a₀))).congr fun s _ ↦ by
      dsimp [f]; rw [linKernel_def]; ring
  exact ⟨hiA, (hiA.mul_continuousOn continuous_id.continuousOn).congr fun _ _ ↦ by dsimp; ring,
    hi_g2.mul_continuousOn hδw, hi_K, hcont_w,
    (hi_K.mul_continuousOn hδw).congr fun _ _ ↦ (mul_assoc _ _ _).symm⟩

section PathContext
variable {p₁ p₂ R x : ℝ} (hp1 : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hR0 : 0 ≤ R)
  (hr : p₁ + R ≤ 1 / 5000) (hx : 0 < x) (u₁ u₂ : ℝ →ᵇ ℝ) (hu1 : u₁ ∈ closedBall 0 R)
  (hu2 : u₂ ∈ closedBall 0 R) {a : ℝ → ℝ} (ha_eq : ∀ t ∈ Icc (0 : ℝ) 1, (4 / 3) * x ≤ a t ∧
    a t ≤ 4 * x ∧ fnH (fPert p₁ p₂ ((1 - t) • u₁ + t • u₂)) (a t) =
      x * fnF (fPert p₁ p₂ ((1 - t) • u₁ + t • u₂)) (a t))
include hp1 hp2_low hR0 hr hx hu1 hu2 ha_eq

private lemma continuousOn_a : ContinuousOn a (Icc 0 1) := by
  set c₀ := (x / 3) * (fBase p₁ p₂ ((4 / 3) * x) * exp (-R / 2))
  have hc0 : 0 < c₀ := by
    have := fBase_pos (p₁ := p₁) (p₂ := p₂) (by positivity : (0 : ℝ) < (4 / 3) * x)
    dsimp [c₀]; positivity
  obtain ⟨K₀, h_lip⟩ := phi_lipschitz_t (p₂ := p₂) hp1 hx u₁ u₂ hu1 hu2
  let f (t : ℝ) := fPert p₁ p₂ (uPath u₁ u₂ t); let φ (t b : ℝ) := fnH (f t) b - x * fnF (f t) b
  refine (LipschitzOnWith.of_dist_le' (K := K₀ / c₀) fun t₁ ht1 t₂ ht2 ↦ ?_).continuousOn
  have h1 := ha_eq t₁ ht1; have h2 := ha_eq t₂ ht2
  obtain ⟨ξ, hξ, h_mvt⟩ := phi_y_mvt hp1 hu1 hu2 ht2 ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hx
  have hξm := mem_Icc_of_mem_uIcc ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hξ
  have hm_ge : c₀ ≤ (ξ - x) * f t₂ ξ := mul_le_mul (by linarith [hξm.1]) (by
    dsimp [f]; rw [fPert_def]; exact mul_le_mul (fBase_le_of_le hp1 (by linarith) (by linarith)
      hξm.1) (fPert_uPath_exp_le hu1 hu2 ht2 (by linarith [hξm.1])).1 (Real.exp_pos _).le
      (fBase_pos (by linarith [hξm.1])).le) (mul_pos (fBase_pos (by linarith))
    (Real.exp_pos _)).le (by linarith [hξm.1])
  have h_eq : (ξ - x) * f t₂ ξ * (a t₂ - a t₁) = φ t₁ (a t₁) - φ t₂ (a t₁) := by
    dsimp [φ, f]; rw [h_mvt]; congr 1
    exact (sub_eq_zero.mpr h2.2.2).trans (sub_eq_zero.mpr h1.2.2).symm
  have h_lhs := mul_le_mul_of_nonneg_right hm_ge (abs_nonneg (a t₂ - a t₁))
  rw [← abs_of_pos (hc0.trans_le hm_ge), ← abs_mul, h_eq] at h_lhs
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (a t₁), div_mul_eq_mul_div, le_div_iff₀ hc0]
  exact (mul_comm _ c₀).trans_le (h_lhs.trans (h_lip (a t₁) ⟨h1.1, h1.2.1⟩ t₁ ht1 t₂ ht2))
private lemma a_hasDerivAt {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) : HasDerivAt a
    ((∫ y in (0 : ℝ)..(a t₀), (x - y) * wFn y * δu u₁ u₂ y * fPert p₁ p₂ (uPath u₁ u₂ t₀) y) /
      ((a t₀ - x) * fPert p₁ p₂ (uPath u₁ u₂ t₀) (a t₀))) t₀ := by
  have ht₀_cc := Ioo_subset_Icc_self ht₀; have h_t0 := ha_eq t₀ ht₀_cc; set b₀ : ℝ := a t₀
  have hb₀ : 0 < b₀ := by linarith [h_t0.1]
  let f (t : ℝ) := fPert p₁ p₂ (uPath u₁ u₂ t); let φ (t b : ℝ) := fnH (f t) b - x * fnF (f t) b
  have ha_tend : Tendsto a (𝓝[≠] t₀) (𝓝 b₀) := ((continuousOn_a hp1 hp2_low hR0 hr hx u₁ u₂ hu1
    hu2 ha_eq).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).tendsto.mono_left nhdsWithin_le_nhds
  have h_mvt_all : ∀ t : ℝ, ∃ ξ : ℝ, t ∈ Ioo (0 : ℝ) 1 → ξ ∈ uIcc b₀ (a t) ∧
      ((ξ - x) * f t ξ) * (a t - b₀) = φ t₀ b₀ - φ t b₀ := fun t ↦ by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have ht_b := ha_eq t (Ioo_subset_Icc_self ht)
      obtain ⟨ξ, hξ, hm⟩ := phi_y_mvt hp1 hu1 hu2 (Ioo_subset_Icc_self ht) ⟨h_t0.1, h_t0.2.1⟩
        ⟨ht_b.1, ht_b.2.1⟩ hx; refine ⟨ξ, fun _ ↦ ⟨hξ, ?_⟩⟩
      dsimp [φ, f]; rw [hm]; congr 1
      exact (sub_eq_zero.mpr ht_b.2.2).trans (sub_eq_zero.mpr h_t0.2.2).symm
    · exact ⟨b₀, fun h ↦ absurd h ht⟩
  choose ξ hξ using h_mvt_all; let g (s : ℝ) := -φ s b₀; let D : ℝ := (b₀ - x) * f t₀ b₀
  have hD_pos : 0 < D := mul_pos (by linarith [h_t0.1]) (fPert_pos hb₀)
  have hg_deriv : HasDerivAt g
      (∫ y in (0 : ℝ)..b₀, (x - y) * wFn y * δu u₁ u₂ y * f t₀ y) t₀ := by
    refine (hasDerivAt_phi_t (p₂ := p₂) hp1 hb₀.le hu1 hu2 ht₀_cc).neg.congr_deriv ?_
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hξ_tend : Tendsto ξ (𝓝[≠] t₀) (𝓝 b₀) := tendsto_of_mem_uIcc ha_tend (by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀)] with t ht; exact (hξ t ht).1)
  let m (t : ℝ) := (ξ t - x) * f t (ξ t); have hm_tend : Tendsto m (𝓝[≠] t₀) (𝓝 D) := by
    have hc := (((continuousAt_snd (p := (t₀, b₀))).sub (continuousAt_const (y := x))).mul
      (continuousAt_fPert_uPath_prod (p₁ := p₁) (p₂ := p₂) u₁ u₂ hb₀)).tendsto
    rw [nhds_prod_eq] at hc; simpa [m, D, f, Function.comp_def] using
      hc.comp ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).prodMk hξ_tend)
  refine hasDerivAt_iff_tendsto_slope.mpr (((hasDerivAt_iff_tendsto_slope.mp hg_deriv).div hm_tend
    hD_pos.ne').congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₀),
    self_mem_nhdsWithin] with t ht (ht_ne : t ≠ t₀)
  have hξ_m := mem_Icc_of_mem_uIcc ⟨h_t0.1, h_t0.2.1⟩
    ⟨(ha_eq t (Ioo_subset_Icc_self ht)).1, (ha_eq t (Ioo_subset_Icc_self ht)).2.1⟩ (hξ t ht).1
  have hm_pos : 0 < m t := mul_pos (by linarith [hξ_m.1]) (fPert_pos (by linarith [hξ_m.1]))
  have hm_eq : m t * (a t - a t₀) = g t - g t₀ := by dsimp [m, g]; linarith [(hξ t ht).2]
  dsimp only [Pi.div_apply]; rw [slope_def_field, slope_def_field]
  field_simp [sub_ne_zero.mpr ht_ne, hm_pos.ne']; linarith
private lemma pathVal_continuousOn {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (pathVal p₁ p₂ lam x u₁ u₂ a) (Icc 0 1) := by
  let f (t : ℝ) := fPert p₁ p₂ (uPath u₁ u₂ t)
  have ha_cont := continuousOn_a hp1 hp2_low hR0 hr hx u₁ u₂ hu1 hu2 ha_eq
  have ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc ((4 / 3) * x) (4 * x) :=
    fun t ht ↦ ⟨(ha_eq t ht).1, (ha_eq t ht).2.1⟩
  have hf_ub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc ((4 / 3) * x) (4 * x),
      f t y ≤ fBase p₁ p₂ (4 * x) * exp (R / 2) := fun t ht y hy ↦ by
    dsimp [f]; rw [fPert_def]; exact mul_le_mul (fBase_le_of_le hp1 (by linarith)
      (by linarith [hy.1]) hy.2) (fPert_uPath_exp_le hu1 hu2 ht (by linarith [hy.1])).2
      (Real.exp_pos _).le (fBase_pos (by linarith [hy.1])).le
  have hf_c (t : ℝ) := continuousOn_fPert_uPath (p₁ := p₁) (p₂ := p₂) u₁ u₂ t
  have hf_0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) := tendsto_fPert_uPath (p₂ := p₂) hp1 hu1 hu2 ht
  have hF_cont := continuousOn_along_a ha_cont ha_mem
    (fun t ht y hy ↦ hasDerivAt_fnF (hf_c t) (hf_0 ht) (by linarith [hy.1]))
    (fun t ht y hy ↦ by rw [abs_of_pos (fPert_pos (by linarith [hy.1]))]; exact hf_ub t ht y hy)
    fun t₀ h ↦ (hasDerivAt_fnF_uPath hp1 (by linarith [(ha_mem t₀ h).1]) u₁ u₂ t₀).continuousAt
  have hG_cont := continuousOn_along_a ha_cont ha_mem
    (fun t ht y hy ↦ hasDerivAt_fnG (hf_c t) (hf_0 ht) (by linarith [hy.1]))
    (fun t ht y hy ↦ show |f t y ^ 2| ≤ (fBase p₁ p₂ (4 * x) * exp (R / 2)) ^ 2 by
      have hp : 0 < f t y := fPert_pos (by linarith [hy.1])
      rw [abs_of_pos (sq_pos_of_pos hp)]
      exact sq_le_sq' (by linarith [hf_ub t ht y hy]) (hf_ub t ht y hy))
    fun t₀ h ↦ (hasDerivAt_fnG_uPath hp1 (by linarith [(ha_mem t₀ h).1]) u₁ u₂ t₀).continuousAt
  obtain ⟨hF_pos, hG_pos⟩ := fnFG_fPert_pos (p₁ := p₁) (p₂ := p₂) hp1 hu1 hu2 ha_mem hx
  have hden (t) (ht : t ∈ Icc (0 : ℝ) 1) :=
    mul_pos (mul_pos (mul_pos two_pos hlam) (hF_pos t ht)) (fBase_pos (p₁ := p₁) (p₂ := p₂) hx)
  exact continuousOn_const.mul ((hG_cont.div ((continuousOn_const.mul hF_cont).mul
    continuousOn_const) fun t ht ↦ (hden t ht).ne').log fun t ht ↦
    (div_pos (hG_pos t ht) (hden t ht)).ne')
private lemma pathVal_hasDerivAt {lam : ℝ} (hlam : 0 < lam) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (pathVal p₁ p₂ lam x u₁ u₂ a) ((1 / wFn x) * ∫ s in (0 : ℝ)..1,
      linKernel (fPert p₁ p₂ (uPath u₁ u₂ t₀)) (a t₀) s * wFn (a t₀ * s) *
        δu u₁ u₂ (a t₀ * s)) t₀ := by
  have ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc ((4 / 3) * x) (4 * x) :=
    fun t ht ↦ ⟨(ha_eq t ht).1, (ha_eq t ht).2.1⟩
  obtain ⟨hF_pos, hG_pos⟩ := fnFG_fPert_pos (p₁ := p₁) (p₂ := p₂) hp1 hu1 hu2 ha_mem hx
  have ht₀_cc := Ioo_subset_Icc_self ht₀; set a₀ : ℝ := a t₀
  have ha₀ : 0 < a₀ := by linarith [(ha_mem t₀ ht₀_cc).1]
  let f (t : ℝ) := fPert p₁ p₂ (uPath u₁ u₂ t); let f₀ := f t₀
  set a' := (∫ y in (0 : ℝ)..a₀, (x - y) * wFn y * δu u₁ u₂ y * f₀ y) / ((a₀ - x) * f₀ a₀)
  have hf_c (t : ℝ) := continuousOn_fPert_uPath (p₁ := p₁) (p₂ := p₂) u₁ u₂ t
  have hf_0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) := tendsto_fPert_uPath (p₂ := p₂) hp1 hu1 hu2 ht
  have ha_d := a_hasDerivAt hp1 hp2_low hR0 hr hx u₁ u₂ hu1 hu2 ha_eq ht₀
  have hcont_F := continuousAt_fPert_uPath_prod (p₁ := p₁) (p₂ := p₂) u₁ u₂ (t₀ := t₀) ha₀
  have hF_d := hasDerivAt_along_a (P := fun t b ↦ fnF (f t) b) (ψ := f) (a' := a')
    (Pt := ∫ y in (0 : ℝ)..a₀, wFn y * δu u₁ u₂ y * f₀ y) ht₀ ha_mem ha_d
    (hasDerivAt_fnF_uPath hp1 ha₀.le u₁ u₂ t₀) hcont_F fun t ht y hy ↦
    hasDerivAt_fnF (hf_c t) (hf_0 (Ioo_subset_Icc_self ht)) (by linarith [hy.1])
  have hG_d := hasDerivAt_along_a (P := fun t b ↦ fnG (f t) b) (ψ := fun t y ↦ f t y ^ 2)
    (a' := a') (Pt := ∫ y in (0 : ℝ)..a₀, 2 * wFn y * δu u₁ u₂ y * f₀ y ^ 2) ht₀ ha_mem ha_d
    (hasDerivAt_fnG_uPath hp1 ha₀.le u₁ u₂ t₀) ((hcont_F.pow 2).congr (Eventually.of_forall
      fun ⟨_, _⟩ ↦ rfl)) fun t ht y hy ↦ hasDerivAt_fnG (hf_c t) (hf_0 (Ioo_subset_Icc_self ht))
    (by linarith [hy.1])
  set c_den : ℝ := 2 * lam * fBase p₁ p₂ x
  have hc_den : 0 < c_den := mul_pos (mul_pos two_pos hlam) (fBase_pos hx)
  have h_ev : (fun t ↦ log (fnG (f t) (a t) / (2 * lam * fnF (f t) (a t) * fBase p₁ p₂ x)))
      =ᶠ[𝓝 t₀] fun t ↦ log (fnG (f t) (a t)) - log (fnF (f t) (a t)) - log c_den := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht; have hcc := Ioo_subset_Icc_self ht
    rw [show 2 * lam * fnF (f t) (a t) * fBase p₁ p₂ x = c_den * fnF (f t) (a t) by
        dsimp [c_den]; ring, Real.log_div (hG_pos t hcc).ne'
        (mul_pos hc_den (hF_pos t hcc)).ne', Real.log_mul hc_den.ne' (hF_pos t hcc).ne']; ring
  refine ((((hG_d.log (hG_pos t₀ ht₀_cc).ne').sub (hF_d.log (hF_pos t₀ ht₀_cc).ne')).sub_const
    (log c_den)).congr_of_eventuallyEq h_ev |>.const_mul (1 / wFn x)).congr_deriv ?_; congr 1
  obtain ⟨hiA, hiB, hiC, _, _, _⟩ := intervalIntegrable_linKernel_parts (p₂ := p₂) hp1 hu1 hu2
    ht₀_cc ha₀; let δw (s : ℝ) := wFn (a₀ * s) * δu u₁ u₂ (a₀ * s)
  let g₀ := rescaledShape f₀ a₀; set I_A := ∫ s in (0 : ℝ)..1, g₀ s * δw s
  set I_B := ∫ s in (0 : ℝ)..1, s * g₀ s * δw s; set I_C := ∫ s in (0 : ℝ)..1, g₀ s ^ 2 * δw s
  set A := normMomentA f₀ a₀; set B := normMomentB f₀ a₀; set C := normMomentC f₀ a₀
  set th := theta f₀ a₀; set E := tildeE f₀ a₀; have hfa0 : 0 < f₀ a₀ := fPert_pos ha₀
  have h_th : a₀ * th = x := by rw [mul_theta_eq_xBar ha₀.ne' hfa0.ne', xBar_def, show fnH f₀ a₀
    = x * fnF f₀ a₀ from (ha_eq t₀ ht₀_cc).2.2, mul_div_cancel_right₀ _ (hF_pos t₀ ht₀_cc).ne']
  have hA_pos := normMomentA_pos (hf_c t₀) (hf_0 ht₀_cc) (fun _ hy ↦ fPert_pos hy) ha₀
  have hC_pos := normMomentC_pos (hf_c t₀) (hf_0 ht₀_cc) (fun _ hy ↦ fPert_pos hy) ha₀
  have hth_pos := theta_pos (hf_c t₀) (hf_0 ht₀_cc) (fun _ hy ↦ fPert_pos hy) ha₀
  have h1th : 1 - th ≠ 0 :=
    (sub_pos.mpr (theta_lt_one (hf_c t₀) (hf_0 ht₀_cc) (fun _ hy ↦ fPert_pos hy) ha₀)).ne'
  have h_intF := integral_rescaled_mul_comp (a₀ := a₀) (c := a₀ * f₀ a₀)
    (fun y ↦ wFn y * δu u₁ u₂ y * f₀ y) (fun s ↦ g₀ s * δw s) fun s ↦ by
    dsimp [g₀, δw]; rw [rescaledShape_def]; field_simp [hfa0.ne']
  have h_intG := integral_rescaled_mul_comp (a₀ := a₀) (c := 2 * a₀ * f₀ a₀ ^ 2)
    (fun y ↦ 2 * wFn y * δu u₁ u₂ y * f₀ y ^ 2) (fun s ↦ g₀ s ^ 2 * δw s) fun s ↦ by
    dsimp [g₀, δw]; rw [rescaledShape_def]; field_simp [hfa0.ne']
  have h_int_a : (∫ y in (0 : ℝ)..a₀, (x - y) * wFn y * δu u₁ u₂ y * f₀ y) =
      a₀ ^ 2 * f₀ a₀ * (th * I_A - I_B) := by
    rw [integral_rescaled_mul_comp (c := a₀ ^ 2 * f₀ a₀) _ (fun s ↦ th * (g₀ s * δw s) -
        s * g₀ s * δw s) (fun s ↦ by dsimp [g₀, δw]; rw [rescaledShape_def,
          show x - a₀ * s = a₀ * (th - s) by rw [← h_th]; ring]; field_simp [hfa0.ne']),
      intervalIntegral.integral_sub (hiA.const_mul th) hiB, intervalIntegral.integral_const_mul]
  have h_rhs : (∫ s in (0 : ℝ)..1, linKernel f₀ a₀ s * δw s) =
      (2 / C) * I_C - ((1 - E) / A) * I_A - (E / B) * I_B := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ (2 / C) * (g₀ s ^ 2 * δw s) - ((1 - E) /
      A) * (g₀ s * δw s) - (E / B) * (s * g₀ s * δw s)) (fun s _ ↦ by
        { rw [linKernel_def]; dsimp [g₀, δw, A, B, C, E]; ring }),
      intervalIntegral.integral_sub ((hiC.const_mul _).sub (hiA.const_mul _)) (hiB.const_mul _),
      intervalIntegral.integral_sub (hiC.const_mul _) (hiA.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]; rfl
  rw [show (fun s ↦ linKernel f₀ a₀ s * wFn (a₀ * s) * δu u₁ u₂ (a₀ * s)) = fun s ↦
      linKernel f₀ a₀ s * δw s from funext fun s ↦ mul_assoc _ _ _, h_rhs, h_intG, h_intF,
    show fnF f₀ a₀ = a₀ * f₀ a₀ * A by
      dsimp [A]; rw [normMomentA_eq_div ha₀.ne']; field_simp [ha₀.ne', hfa0.ne'],
    show fnG f₀ a₀ = a₀ * f₀ a₀ ^ 2 * C by
      dsimp [C]; rw [normMomentC_eq_div ha₀.ne']; field_simp [ha₀.ne', hfa0.ne'],
    show f t₀ (a t₀) = f₀ a₀ from rfl]
  exact log_ratio_deriv_alg (th := th) ha₀.ne' hfa0.ne' hA_pos.ne' hC_pos.ne' hth_pos.ne' h1th
    (by dsimp [A, B, th]; rw [theta_def, div_mul_cancel₀ _ hA_pos.ne']) (tildeE_def f₀ a₀)
    (by dsimp [a']; rw [h_int_a, show a₀ - x = a₀ * (1 - th) by rw [← h_th]; ring]
        field_simp [ha₀.ne', hfa0.ne', h1th]; dsimp [I_A])
end PathContext

/-- Uniform Lipschitz bound on the log-centroid evaluation along any root path
$a(t) \in [\frac{4}{3} x, 4x]$ solving $H(f_{u_t}, a(t)) = x F(f_{u_t}, a(t))$. -/
theorem abs_pathVal_sub_le {p₁ p₂ R lam : ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hlam : 0 < lam) {u₁ u₂ : ℝ →ᵇ ℝ}
    (hu1 : u₁ ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R) (hu2 : u₂ ∈ Metric.closedBall (0 : ℝ →ᵇ ℝ) R)
    {x : ℝ} (hx : 0 < x) {a : ℝ → ℝ}
    (ha_eq : ∀ t ∈ Icc (0 : ℝ) 1, (4 / 3) * x ≤ a t ∧ a t ≤ 4 * x ∧
      fnH (fPert p₁ p₂ ((1 - t) • u₁ + t • u₂)) (a t) =
        x * fnF (fPert p₁ p₂ ((1 - t) • u₁ + t • u₂)) (a t)) :
    |(1 / wFn x) * Real.log (fnG (fPert p₁ p₂ u₂) (a 1) /
        (2 * lam * fnF (fPert p₁ p₂ u₂) (a 1) * fBase p₁ p₂ x)) -
      (1 / wFn x) * Real.log (fnG (fPert p₁ p₂ u₁) (a 0) /
        (2 * lam * fnF (fPert p₁ p₂ u₁) (a 0) * fBase p₁ p₂ x))| ≤
      (98 / 100 + 200000 * (p₁ + R)) * ‖u₂ - u₁‖ := by
  let dVal (t : ℝ) := (1 / wFn x) * ∫ s in (0 : ℝ)..1,
    linKernel (fPert p₁ p₂ (uPath u₁ u₂ t)) (a t) s * wFn (a t * s) * δu u₁ u₂ (a t * s)
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (pathVal p₁ p₂ lam x u₁ u₂ a) dVal
    zero_lt_one (pathVal_continuousOn hp1_pos hp2_low hR0 hr hx u₁ u₂ hu1 hu2 ha_eq hlam)
    fun _ ht₀ ↦ pathVal_hasDerivAt hp1_pos hp2_low hR0 hr hx u₁ u₂ hu1 hu2 ha_eq hlam ht₀
  have ht_cc := Ioo_subset_Icc_self ht; have hat_pos : 0 < a t := by linarith [(ha_eq t ht_cc).1]
  have hF_pos := (fnFG_fPert_pos (p₁ := p₁) (p₂ := p₂) hp1_pos hu1 hu2
    (fun t ht ↦ ⟨(ha_eq t ht).1, (ha_eq t ht).2.1⟩) hx).1 t ht_cc
  have hK_bd := weightedKernelNorm_fPert_le (p₁ := p₁) (p₂ := p₂) (R := R) hp1_pos hp2_low hp2_lt
    hR0 hr (uPath u₁ u₂ t).continuous (uPath_abs_le_of_mem hu1 hu2 ht_cc) hat_pos
  rw [xBar_def, show fnH (fPert p₁ p₂ (uPath u₁ u₂ t)) (a t) = x * fnF (fPert p₁ p₂
    (uPath u₁ u₂ t)) (a t) from (ha_eq t ht_cc).2.2, mul_div_cancel_right₀ _ hF_pos.ne'] at hK_bd
  obtain ⟨_, _, _, hi_K, hcont_w, hi_Kwdu⟩ :=
    intervalIntegrable_linKernel_parts (p₂ := p₂) hp1_pos hu1 hu2 ht_cc hat_pos
  rw [sub_zero, div_one] at hslope
  suffices h : |dVal t| ≤ (98 / 100 + 200000 * (p₁ + R)) * ‖u₂ - u₁‖ by
    rw [hslope] at h; simpa [pathVal, uPath] using h
  dsimp [dVal]; rw [abs_mul, abs_of_pos (one_div_pos.mpr (wFn_pos hx))]
  have h_mono := integral_mono_on_of_le_Ioo zero_le_one hi_Kwdu.abs
    ((hi_K.abs.mul_continuousOn hcont_w).mul_const ‖u₂ - u₁‖) fun s hs ↦ by
      have hw := (wFn_pos (mul_pos hat_pos hs.1)).le; rw [abs_mul, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (abs_δu_le _) (mul_nonneg (abs_nonneg _) hw)
  rw [intervalIntegral.integral_mul_const] at h_mono
  exact (mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs zero_le_one).trans h_mono)
    (one_div_pos.mpr (wFn_pos hx)).le).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)))

end Papers.arxiv_2510_22428
