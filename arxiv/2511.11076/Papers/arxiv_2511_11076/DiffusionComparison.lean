module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.SeriesCriteria

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Waiting-Time Scaling Invariance and Diffusion Scale/Speed Comparison

Formalization of the Section 3 waiting-time scaling remark and the Section 3.1 diffusion scale
and speed measure equivalence from Pilipenko and Tkachenko (`arXiv:2511.11076`):

1. **Laplace scaling invariance** (Section 3, lines 202–204): invariance of
   `ExplosionSeriesConv` and `ImplosionSeriesConv` under replacing waiting times $\tau_i$ by
   $\lambda \tau_i$ ($\lambda > 0$).
2. **Diffusion comparison** (Section 3.1, lines 206–223): equivalence of the discrete scale
   $S(n)$ and speed measure $M(n)$ criteria (`diffusionScale`, `diffusionSpeed`) with
   `ExplosionSeriesConv` and `ImplosionSeriesConv`.

## Main declarations

* `waitingLawsValid_scaleMul`, `explosionSeriesConv_scaleWait_iff`,
  `implosionSeriesConv_scaleWait_iff`.
* `diffusionScale`, `diffusionSpeed`, `explosionSeriesConv_iff_diffusion`,
  `implosionSeriesConv_iff_diffusion`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Section 3 Remark (lines 202–204).
* Section 3.1 (`\label{eqn: explosion diffusion}`, `\label{eqn: implosion diffusion}`,
  lines 206–223).

-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Section 3 Remark: Scaling Waiting Times by `λ > 0` -/

private lemma ae_pos_of_measure_Ioi_zero_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) : ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = (Ioi (0 : ℝ))ᶜ by ext x; simp,
    prob_compl_eq_one_sub₀ measurableSet_Ioi.nullMeasurableSet, hpos]
  norm_num

private lemma integrable_exp_neg_of_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) : Integrable (fun x : ℝ ↦ Real.exp (-x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' continuous_neg.rexp.aestronglyMeasurable ?_
  filter_upwards [ae_pos_of_measure_Ioi_zero_eq_one hpos] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith

/-- Rescaling waiting-time laws supported on `(0, ∞)` by `λ > 0` preserves `WaitingLawsValid`. -/
lemma waitingLawsValid_scaleMul {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {lam : ℝ} (hlam : 0 < lam) :
    WaitingLawsValid (fun i ↦ (μPlus i).map (lam * ·))
      (fun i ↦ (μMinus i).map (lam * ·)) := by
  have hm : Measurable (fun x : ℝ ↦ lam * x) := measurable_const_mul lam
  have hprobPlus : ∀ i : ℕ, IsProbabilityMeasure ((μPlus i).map (lam * ·)) := fun i ↦
    have := hμ.1 i
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprobMinus : ∀ i : ℕ, IsProbabilityMeasure ((μMinus i).map (lam * ·)) := fun i ↦
    have := hμ.2.1 i
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨hprobPlus, hprobMinus, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Measure.map_apply hm measurableSet_Ioi,
      show (fun x : ℝ ↦ lam * x) ⁻¹' Ioi 0 = Ioi 0 by
        ext x; simp [mul_pos_iff_of_pos_left hlam], hμ.2.2.1 i]
  · rw [Measure.map_apply hm measurableSet_Ioi,
      show (fun x : ℝ ↦ lam * x) ⁻¹' Ioi 0 = Ioi 0 by
        ext x; simp [mul_pos_iff_of_pos_left hlam], hμ.2.2.2 i]

private lemma one_sub_exp_neg_mul_bounds_ge_one {x lam : ℝ} (hx : 0 < x) (hlam : 1 ≤ lam) :
    1 - Real.exp (-x) ≤ 1 - Real.exp (-(lam * x)) ∧
      1 - Real.exp (-(lam * x)) ≤ lam * (1 - Real.exp (-x)) := by
  refine ⟨sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1, ?_⟩
  let g : ℝ → ℝ := fun y ↦ lam * (1 - Real.exp (-y)) - (1 - Real.exp (-(lam * y)))
  have hcont : ContinuousOn g (Ici 0) :=
    ((continuous_const.mul (continuous_const.sub continuous_neg.rexp)).sub
      (continuous_const.sub (continuous_const.mul continuous_id).neg.rexp)).continuousOn
  have hderiv : ∀ y : ℝ,
      HasDerivAt g (lam * Real.exp (-y) - lam * Real.exp (-(lam * y))) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ lam * (1 - Real.exp (-z))) (lam * Real.exp (-y)) y := by
      have h0 : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) * z) (-1) y := by
        simpa using (hasDerivAt_id y).const_mul (-1 : ℝ)
      have hneg : HasDerivAt (fun z : ℝ ↦ -z) (-1) y :=
        h0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)
      convert (hneg.exp.const_sub 1).const_mul lam using 1; ring
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (-(lam * z)))
        (lam * Real.exp (-(lam * y))) y := by
      have h0 : HasDerivAt (fun z : ℝ ↦ (-lam) * z) (-lam) y := by
        simpa using (hasDerivAt_id y).const_mul (-lam)
      have hmul : HasDerivAt (fun z : ℝ ↦ -(lam * z)) (-lam) y :=
        h0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)
      convert (hmul.exp.const_sub 1) using 1; ring
    exact h1.sub h2
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv]
    have hle : Real.exp (-(lam * y)) ≤ Real.exp (-y) :=
      Real.exp_le_exp.mpr (by nlinarith [hy.le])
    nlinarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgx := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx.le hx.le
  rw [hg0] at hgx
  dsimp only [g] at hgx; linarith

private lemma one_sub_exp_neg_mul_bounds {x lam : ℝ} (hx : 0 < x) (hlam : 0 < lam) :
    min 1 lam * (1 - Real.exp (-x)) ≤ 1 - Real.exp (-(lam * x)) ∧
      1 - Real.exp (-(lam * x)) ≤ max 1 lam * (1 - Real.exp (-x)) := by
  rcases le_total 1 lam with hge | hle
  · obtain ⟨h1, h2⟩ := one_sub_exp_neg_mul_bounds_ge_one hx hge
    rw [min_eq_left hge, max_eq_right hge, one_mul]
    exact ⟨h1, h2⟩
  · have hinv : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam).mpr hle
    obtain ⟨h1, h2⟩ := one_sub_exp_neg_mul_bounds_ge_one (mul_pos hlam hx) hinv
    have heq : lam⁻¹ * (lam * x) = x := by field_simp [hlam.ne']
    rw [heq] at h1 h2
    rw [min_eq_right hle, max_eq_left hle, one_mul]
    refine ⟨?_, h1⟩
    have := mul_le_mul_of_nonneg_left h2 hlam.le
    rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this

private lemma jumpLaplaceDefect_scaleMul_bounds {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    min 1 lam * jumpLaplaceDefect p μPlus μMinus i ≤
        jumpLaplaceDefect p (fun j ↦ (μPlus j).map (lam * ·))
          (fun j ↦ (μMinus j).map (lam * ·)) i ∧
      jumpLaplaceDefect p (fun j ↦ (μPlus j).map (lam * ·))
          (fun j ↦ (μMinus j).map (lam * ·)) i ≤
        max 1 lam * jumpLaplaceDefect p μPlus μMinus i := by
  have hm : Measurable (fun x : ℝ ↦ lam * x) := measurable_const_mul lam
  have hsingle : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], μ (Ioi 0) = 1 →
      min 1 lam * (1 - ∫ x, Real.exp (-x) ∂μ) ≤
          1 - ∫ x, Real.exp (-x) ∂(μ.map (lam * ·)) ∧
        1 - ∫ x, Real.exp (-x) ∂(μ.map (lam * ·)) ≤
          max 1 lam * (1 - ∫ x, Real.exp (-x) ∂μ) := fun {μ} _ hpos ↦ by
    have hint1 : Integrable (fun x : ℝ ↦ 1 - Real.exp (-x)) μ :=
      (integrable_const 1).sub (integrable_exp_neg_of_Ioi hpos)
    have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-(lam * x))) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (continuous_const.mul continuous_id).neg.rexp.aestronglyMeasurable ?_
      filter_upwards [ae_pos_of_measure_Ioi_zero_eq_one hpos] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
    have hint2 : Integrable (fun x : ℝ ↦ 1 - Real.exp (-(lam * x))) μ :=
      (integrable_const (1 : ℝ)).sub hint_exp
    have hmap_int : ∫ y, Real.exp (-y) ∂(μ.map (lam * ·)) =
        ∫ x, Real.exp (-(lam * x)) ∂μ :=
      integral_map hm.aemeasurable continuous_neg.rexp.aestronglyMeasurable
    have heq1 : 1 - ∫ x, Real.exp (-x) ∂μ = ∫ x, (1 - Real.exp (-x)) ∂μ := by
      rw [integral_sub (integrable_const 1) (integrable_exp_neg_of_Ioi hpos),
        integral_const, probReal_univ, one_smul]
    have heq2 : 1 - ∫ y, Real.exp (-y) ∂(μ.map (lam * ·)) =
        ∫ x, (1 - Real.exp (-(lam * x))) ∂μ := by
      rw [hmap_int, integral_sub (integrable_const 1) hint_exp,
        integral_const, probReal_univ, one_smul]
    rw [heq1, heq2, ← integral_const_mul, ← integral_const_mul]
    refine ⟨integral_mono_ae (hint1.const_mul _) hint2 ?_,
      integral_mono_ae hint2 (hint1.const_mul _) ?_⟩
    · filter_upwards [ae_pos_of_measure_Ioi_zero_eq_one hpos] with x hx
      exact (one_sub_exp_neg_mul_bounds hx hlam).1
    · filter_upwards [ae_pos_of_measure_Ioi_zero_eq_one hpos] with x hx
      exact (one_sub_exp_neg_mul_bounds hx hlam).2
  have := hμ.1 i; have := hμ.2.1 i
  obtain ⟨hlP, huP⟩ := hsingle (hμ.2.2.1 i)
  obtain ⟨hlM, huM⟩ := hsingle (hμ.2.2.2 i)
  have hp_nn : 0 ≤ p i := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hp.1]; exact zero_le_one
    · exact (hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)).1.le
  have hq_nn : 0 ≤ 1 - p i := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hp.1]; simp
    · exact (sub_pos.mpr (hp.2 i (Nat.one_le_iff_ne_zero.mpr hi)).2).le
  rw [jumpLaplaceDefect_eq_convex, jumpLaplaceDefect_eq_convex]
  refine ⟨?_, ?_⟩
  · calc min 1 lam * (p i * (1 - ∫ x, Real.exp (-x) ∂(μPlus i)) +
          (1 - p i) * (1 - ∫ x, Real.exp (-x) ∂(μMinus i)))
        = p i * (min 1 lam * (1 - ∫ x, Real.exp (-x) ∂(μPlus i))) +
          (1 - p i) * (min 1 lam * (1 - ∫ x, Real.exp (-x) ∂(μMinus i))) := by ring
      _ ≤ p i * (1 - ∫ x, Real.exp (-x) ∂((μPlus i).map (lam * ·))) +
          (1 - p i) * (1 - ∫ x, Real.exp (-x) ∂((μMinus i).map (lam * ·))) :=
            add_le_add (mul_le_mul_of_nonneg_left hlP hp_nn)
              (mul_le_mul_of_nonneg_left hlM hq_nn)
  · calc p i * (1 - ∫ x, Real.exp (-x) ∂((μPlus i).map (lam * ·))) +
          (1 - p i) * (1 - ∫ x, Real.exp (-x) ∂((μMinus i).map (lam * ·)))
        ≤ p i * (max 1 lam * (1 - ∫ x, Real.exp (-x) ∂(μPlus i))) +
          (1 - p i) * (max 1 lam * (1 - ∫ x, Real.exp (-x) ∂(μMinus i))) :=
            add_le_add (mul_le_mul_of_nonneg_left huP hp_nn)
              (mul_le_mul_of_nonneg_left huM hq_nn)
      _ = max 1 lam * (p i * (1 - ∫ x, Real.exp (-x) ∂(μPlus i)) +
          (1 - p i) * (1 - ∫ x, Real.exp (-x) ∂(μMinus i))) := by ring

/-- Section 3 Remark (lines 202–204): scaling all waiting times by `λ > 0` (replacing
$\mathsf{E}\mathrm{e}^{-\tau_i}$ by $\mathsf{E}\mathrm{e}^{-\lambda \tau_i}$) preserves the
explosion series condition. -/
theorem explosionSeriesConv_scaleWait_iff {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {lam : ℝ} (hlam : 0 < lam) :
    ExplosionSeriesConv p (fun i ↦ (μPlus i).map (lam * ·))
        (fun i ↦ (μMinus i).map (lam * ·)) ↔
      ExplosionSeriesConv p μPlus μMinus := by
  have hc1 : 0 < min 1 lam := lt_min zero_lt_one hlam
  rw [explosionSeries_iff_of_defect_bounds hp (waitingLawsValid_scaleMul hμ hlam)
      (fun i ↦ (jumpLaplaceDefect_pos hp hμ i).le) hc1
      (Eventually.of_forall fun i ↦ jumpLaplaceDefect_scaleMul_bounds hp hμ hlam i),
    (explosionSeries_eq_tsum_defect hp hμ).1]

/-- Section 3 Remark (lines 202–204): scaling all waiting times by `λ > 0` (replacing
$\mathsf{E}\mathrm{e}^{-\tau_i}$ by $\mathsf{E}\mathrm{e}^{-\lambda \tau_i}$) preserves the
implosion series condition. -/
theorem implosionSeriesConv_scaleWait_iff {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {lam : ℝ} (hlam : 0 < lam) :
    ImplosionSeriesConv p (fun i ↦ (μPlus i).map (lam * ·))
        (fun i ↦ (μMinus i).map (lam * ·)) ↔
      ImplosionSeriesConv p μPlus μMinus := by
  have hc1 : 0 < min 1 lam := lt_min zero_lt_one hlam
  rw [implosionSeries_iff_of_defect_bounds hp (waitingLawsValid_scaleMul hμ hlam)
      (fun i ↦ (jumpLaplaceDefect_pos hp hμ i).le) hc1
      (Eventually.of_forall fun i ↦ jumpLaplaceDefect_scaleMul_bounds hp hμ hlam i),
    (implosionSeries_eq_tsum_defect hp hμ).1]

/-! ### 2. Section 3.1: Comparison with Diffusion Scale and Speed Measure -/

/-- Discrete diffusion scale function `S(n) = 1 + ∑_{k=1}^{n-1} δ_k` from Section 3.1. -/
noncomputable def diffusionScale (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.Ico 1 n, scaleStep p k

/-- Definitional expansion of `diffusionScale`. -/
lemma diffusionScale_def (p : ℕ → ℝ) (n : ℕ) :
    diffusionScale p n = 1 + ∑ k ∈ Finset.Ico 1 n, scaleStep p k := (rfl)

/-- Discrete diffusion speed measure cumulative function `M(n) = ∑_{i=1}^n ν_i` from
Section 3.1. -/
noncomputable def diffusionSpeed (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, speedMeasure p μPlus μMinus i

/-- Definitional expansion of `diffusionSpeed`. -/
lemma diffusionSpeed_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (n : ℕ) :
    diffusionSpeed p μPlus μMinus n = ∑ i ∈ Finset.Icc 1 n, speedMeasure p μPlus μMinus i := (rfl)

@[simp]
lemma diffusionScale_succ_sub {p : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    diffusionScale p (n + 1) - diffusionScale p n = scaleStep p n := by
  rw [diffusionScale_def, diffusionScale_def, Finset.sum_Ico_succ_top hn]; ring

lemma diffusionScale_eq_birthDeathScale {p : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    diffusionScale p n = birthDeathScale p n := by
  rw [diffusionScale_def, birthDeathScale_def]
  have hIco : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_insert (by simp)]
  simp only [← scaleStep_def, scaleStep_zero]

lemma diffusionSpeed_sub {p : ℕ → ℝ} {μPlus μMinus : ℕ → Measure ℝ} {x₀ k : ℕ}
    (hx₀ : 1 ≤ x₀) (hk : x₀ ≤ k) :
    diffusionSpeed p μPlus μMinus k - diffusionSpeed p μPlus μMinus x₀ =
      ∑ i ∈ Finset.Icc (x₀ + 1) k, speedMeasure p μPlus μMinus i := by
  rw [diffusionSpeed_def, diffusionSpeed_def]
  have hdisj : Disjoint (Finset.Icc 1 x₀) (Finset.Icc (x₀ + 1) k) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_Icc] at hi1 hi2; omega
  have hunion : Finset.Icc 1 k = Finset.Icc 1 x₀ ∪ Finset.Icc (x₀ + 1) k := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]; ring

/-- Section 3.1 diffusion explosion criterion: for every base point `x₀ ≥ 1`,
`∑_{k ≥ x₀} M[x₀, k] dS(k) < ∞` (i.e. `∑_{k ≥ x₀} (M(k) - M(x₀)) (S(k+1) - S(k)) < ∞`) is
equivalent to `\eqref{eqn: explosion condition}`. -/
theorem explosionSeriesConv_iff_diffusion
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ} (hμ : WaitingLawsValid μPlus μMinus)
    {x₀ : ℕ} (hx₀ : 1 ≤ x₀) :
    ExplosionSeriesConv p μPlus μMinus ↔
      Summable (fun k : ℕ ↦
        (diffusionSpeed p μPlus μMinus (k + x₀) - diffusionSpeed p μPlus μMinus x₀) *
          (diffusionScale p (k + x₀ + 1) - diffusionScale p (k + x₀))) := by
  let a (k : ℕ) : ℝ :=
    (∑ i ∈ Finset.range (k + 1), speedMeasure p μPlus μMinus i) * scaleStep p k
  let b (k : ℕ) : ℝ :=
    (diffusionSpeed p μPlus μMinus (k + x₀) - diffusionSpeed p μPlus μMinus x₀) *
      (diffusionScale p (k + x₀ + 1) - diffusionScale p (k + x₀))
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by
    dsimp only [b]
    rw [diffusionSpeed_sub hx₀ (Nat.le_add_left x₀ k), diffusionScale_succ_sub (by omega)]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ speedMeasure_nonneg hp hμ i)
      (scaleStep_pos hp _).le
  have hb_le_a : ∀ k : ℕ, b k ≤ a (k + x₀) := fun k ↦ by
    dsimp only [a, b]
    rw [diffusionSpeed_sub hx₀ (Nat.le_add_left x₀ k), diffusionScale_succ_sub (by omega)]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun i _ _ ↦ speedMeasure_nonneg hp hμ i) (scaleStep_pos hp _).le
    intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
  rw [explosionSeriesConv_iff]
  refine ⟨fun hexp ↦ Summable.of_nonneg_of_le hb_nn hb_le_a
      ((summable_nat_add_iff x₀).mpr hexp), fun hdiff ↦ ?_⟩
  have hscale_tail : Summable (fun k : ℕ ↦ scaleStep p (k + (x₀ + 1))) := by
    have hν : 0 < speedMeasure p μPlus μMinus (x₀ + 1) := speedMeasure_pos hp hμ (x₀ + 1)
    have hdiff1 : Summable (fun k : ℕ ↦ b (k + 1)) := (summable_nat_add_iff 1).mpr hdiff
    refine (summable_mul_left_iff hν.ne').mp (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg hν.le (scaleStep_pos hp _).le) (fun k ↦ ?_) hdiff1)
    dsimp only [b]
    rw [show k + 1 + x₀ = k + (x₀ + 1) by omega, diffusionSpeed_sub hx₀ (by omega),
      diffusionScale_succ_sub (by omega)]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun i _ ↦ speedMeasure_nonneg hp hμ i) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (scaleStep_pos hp _).le
  have hscale : Summable (scaleStep p) := (summable_nat_add_iff (x₀ + 1)).mp hscale_tail
  have hM0 : Summable (fun k : ℕ ↦
      diffusionSpeed p μPlus μMinus x₀ * scaleStep p (k + x₀) +
        speedMeasure p μPlus μMinus 0 * scaleStep p (k + x₀)) :=
    (((summable_nat_add_iff x₀).mpr hscale).mul_left _).add
      (((summable_nat_add_iff x₀).mpr hscale).mul_left _)
  have hsum_add : Summable (fun k : ℕ ↦ a (k + x₀)) := by
    have heq : (fun k : ℕ ↦ a (k + x₀)) = fun k : ℕ ↦
        b k + (diffusionSpeed p μPlus μMinus x₀ * scaleStep p (k + x₀) +
          speedMeasure p μPlus μMinus 0 * scaleStep p (k + x₀)) := by
      ext k; dsimp only [a, b]
      rw [diffusionSpeed_def, diffusionScale_succ_sub (by omega)]
      have hsub := diffusionSpeed_sub (p := p) (μPlus := μPlus) (μMinus := μMinus)
        hx₀ (Nat.le_add_left x₀ k)
      rw [diffusionSpeed_def, diffusionSpeed_def] at hsub
      have hsplit : Finset.range (k + x₀ + 1) = insert 0 (Finset.Icc 1 (k + x₀)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]; linarith [hsub]
    rw [heq]; exact hdiff.add hM0
  exact (summable_nat_add_iff x₀).mp hsum_add

/-- Section 3.1 diffusion implosion criterion: for every base point `x₀ ≥ 1`,
`∑_{k ≥ x₀} M[k, ∞] dS(k) < ∞` and `S(∞) = ∞` is equivalent to
`\eqref{eqn: implosion condition}`. -/
theorem implosionSeriesConv_iff_diffusion
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p)
    {μPlus μMinus : ℕ → Measure ℝ}
    {x₀ : ℕ} (hx₀ : 1 ≤ x₀) :
    ImplosionSeriesConv p μPlus μMinus ↔
      Summable (speedMeasure p μPlus μMinus) ∧
        Summable (fun k : ℕ ↦
          (∑' i : ℕ, speedMeasure p μPlus μMinus (k + x₀ + 1 + i)) *
            (diffusionScale p (k + x₀ + 1) - diffusionScale p (k + x₀))) ∧
        Tendsto (diffusionScale p) atTop atTop := by
  have hscale_tend : ¬ Summable (scaleStep p) ↔ Tendsto (diffusionScale p) atTop atTop := by
    have htend : ¬ Summable (scaleStep p) ↔ Tendsto (birthDeathScale p) atTop atTop := by
      rw [show birthDeathScale p = fun n : ℕ ↦ ∑ k ∈ Finset.range n, scaleStep p k from
        funext fun n ↦ (birthDeathScale_def p n).trans
          (Finset.sum_congr rfl fun k _ ↦ (scaleStep_def p k).symm)]
      refine ⟨fun hns ↦ ?_, fun ht hs ↦ ?_⟩
      · exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
          (fun k ↦ (scaleStep_pos hp k).le)).mp hns
      · exact not_tendsto_atTop_of_tendsto_nhds hs.tendsto_sum_tsum_nat ht
    refine htend.trans (tendsto_congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (diffusionScale_eq_birthDeathScale hn).symm
  rw [implosionSeriesConv_iff, hscale_tend]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have heq : (fun k : ℕ ↦
      (∑' i : ℕ, speedMeasure p μPlus μMinus (k + x₀ + 1 + i)) *
        (diffusionScale p (k + x₀ + 1) - diffusionScale p (k + x₀))) =
      fun k : ℕ ↦
        (∑' i : ℕ, speedMeasure p μPlus μMinus ((k + x₀) + 1 + i)) * scaleStep p (k + x₀) := by
    ext k; rw [diffusionScale_succ_sub (by omega)]
  rw [heq, ← summable_nat_add_iff x₀
    (f := fun k : ℕ ↦ (∑' i : ℕ, speedMeasure p μPlus μMinus (k + 1 + i)) * scaleStep p k)]

end Papers.arxiv_2511_11076
