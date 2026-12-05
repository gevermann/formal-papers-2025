module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.Compactness
public import Papers.arxiv_2511_21447.FrechetCalculus
public import Papers.arxiv_2511_21447.NehariManifold
public import Papers.arxiv_2511_21447.NemytskiiCalculus
public import Papers.arxiv_2511_21447.SobolevFramework

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities

/-!
# Fibering-Map Nonemptiness and Quantitative Non-Degeneracy of Nehari Branches

This module establishes the nonemptiness and quantitative non-degeneracy of the positive and
negative Nehari branches $M^+_{\lambda,\mu}$ and $M^-_{\lambda,\mu}$ in Sections 2–3 of
Kazemipoor and Ebrahimi (`arXiv:2511.21447v1`):

* **Fibering-map nonemptiness**: under the sign-changing weight hypotheses
  $f^\pm, g^\pm, h^\pm \not\equiv 0$, both $M^+_{\lambda,\mu}$ and $M^-_{\lambda,\mu}$ are
  nonempty for $0 < |\lambda| < \lambda_0$, $0 < |\mu| < \mu_0$.
* **Negative energy bound & quantitative non-degeneracy**: $\alpha^+_{\lambda,\mu} < 0$, and
  for $0 < |\lambda| < \lambda_0$, $0 < |\mu| < \mu_0$, every $(u, v) \in M_{\lambda,\mu}$
  satisfies $\eta(\|\nabla u\|_p^p + \|\nabla v\|_p^p) \le
  |\langle \psi'_{\lambda,\mu}(u, v), (u, v)\rangle|$.

## Main declarations

* `Papers.arxiv_2511_21447.exists_mem_nehariPlus_of_signChanging`
* `Papers.arxiv_2511_21447.exists_mem_nehariMinus_of_signChanging`
* `Papers.arxiv_2511_21447.alphaPlus_lt_zero`
* `Papers.arxiv_2511_21447.exists_threshold_abs_nehariDerivSelf_ge`

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 2 (fibering maps, lines
  295–318) and Section 3 (lines 343–365):
  `Papers.arxiv_2511_21447.exists_mem_nehariPlus_of_signChanging`,
  `Papers.arxiv_2511_21447.exists_mem_nehariMinus_of_signChanging`,
  `Papers.arxiv_2511_21447.alphaPlus_lt_zero`,
  `Papers.arxiv_2511_21447.exists_threshold_abs_nehariDerivSelf_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section FiberingNonemptiness

variable {N : ℕ}

/-- Construct a nontrivial `W^{1,p}_0(Ω, m)` bump function supported inside a ball around `x₀ ∈ Ω`
on which a continuous weight `w` stays at least `w x₀ / 2 > 0`, giving `0 < ∫_Ω w |u|^l dm`. -/
private lemma exists_w1p0_weighted_rpow_pos
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hwx₀ : 0 < w x₀)
    {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hl : 1 < l) :
    ∃ u : W1p0 m Ω (ENNReal.ofReal p), u ≠ 0 ∧
      0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        w x * |W1p.value (mu := m) u.1 x| ^ l ∂m := by
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hcont_at : ContinuousAt w x₀ :=
    (hw.mono subset_closure).continuousAt (Ω.isOpen.mem_nhds hx₀)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  obtain ⟨r₂, hr₂_pos, hr₂_bd⟩ := Metric.continuousAt_iff.mp hcont_at (w x₀ / 2) (half_pos hwx₀)
  set R : ℝ := min (r₁ / 2) (r₂ / 2)
  have hR_pos : 0 < R := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  have hball_sub : Metric.closedBall x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    intro y hy
    apply hr₁_sub
    rw [Metric.mem_ball]
    calc dist y x₀ ≤ R := Metric.mem_closedBall.mp hy
      _ ≤ r₁ / 2 := min_le_left _ _
      _ < r₁ := half_lt_self hr₁_pos
  have hweight_ge : ∀ y ∈ Metric.closedBall x₀ R, w x₀ / 2 ≤ w y := by
    intro y hy
    have hdist : dist y x₀ < r₂ := by
      calc dist y x₀ ≤ R := Metric.mem_closedBall.mp hy
        _ ≤ r₂ / 2 := min_le_right _ _
        _ < r₂ := half_lt_self hr₂_pos
    have hdiff := Real.dist_eq (w y) (w x₀) ▸ hr₂_bd hdist
    linarith [(abs_lt.mp hdiff).1]
  let b : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, by
    rw [b.tsupport_eq]; exact hball_sub⟩
  let u : W1p0 m Ω (ENNReal.ofReal p) :=
    ⟨W1p.ofTestFunctionₗ m Ω (ENNReal.ofReal p) φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hae_val : (fun x ↦ W1p.value (mu := m) u.1 x) =ᵐ[m.restrict Ω] (b : _ → ℝ) :=
    W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := ENNReal.ofReal p) φ
  have hnonneg_pt : ∀ x, 0 ≤ w x * |b x| ^ l := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ R
    · exact mul_nonneg ((half_pos hwx₀).le.trans (hweight_ge x hx))
        (Real.rpow_nonneg (abs_nonneg _) _)
    · have hb0 : b x = 0 := image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])
      simp [hb0, Real.zero_rpow hl0.ne']
  have hinner_sub : Metric.ball x₀ (R / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall
      (half_lt_self hR_pos).le).trans hball_sub)
  have hinner_meas : MeasurableSet (Metric.ball x₀ (R / 2)) := Metric.isOpen_ball.measurableSet
  have hinner_pos : 0 < (m (Metric.ball x₀ (R / 2))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos m x₀ (half_pos hR_pos)).ne'
      (measure_ball_lt_top (μ := m) (x := x₀) (r := R / 2)).ne
  have hint_b : Integrable (fun x ↦ w x * |b x| ^ l) (m.restrict Ω) := by
    have hsupp : HasCompactSupport (fun x ↦ w x * |b x| ^ l) := by
      refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact
        fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnot
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot, Real.zero_rpow hl0.ne'])
    have hcont_prod : Continuous (fun x ↦ w x * |b x| ^ l) := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      by_cases hx : x ∈ Metric.closedBall x₀ R
      · have hcont_w : ContinuousAt w x :=
          (hw.mono subset_closure).continuousAt (Ω.isOpen.mem_nhds (hball_sub hx))
        exact hcont_w.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr hl0.le).continuousAt.comp
          b.continuous.continuousAt)
      · have hnot_mem : x ∉ tsupport b := by
          rw [b.tsupport_eq]; exact hx
        have hev : (fun y ↦ w y * |b y| ^ l) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot_mem] with y hy
          simp [hy, Real.zero_rpow hl0.ne']
        exact continuousAt_const.congr hev.symm
    exact (hcont_prod.integrable_of_hasCompactSupport hsupp).restrict
  have hint_pos : 0 < ∫ x in Ω, w x * |b x| ^ l ∂m := by
    have h1 : (w x₀ / 2) * (m (Metric.ball x₀ (R / 2))).toReal ≤
        ∫ x in Metric.ball x₀ (R / 2), w x * |b x| ^ l ∂m := by
      have hconst : ∫ _ in Metric.ball x₀ (R / 2), (w x₀ / 2) ∂m =
          (w x₀ / 2) * (m (Metric.ball x₀ (R / 2))).toReal := by
        simp [Measure.real, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := (measure_ball_lt_top (μ := m)).ne))
        (hint_b.mono_measure (Measure.restrict_mono hinner_sub le_rfl)) hinner_meas fun y hy ↦ ?_
      have hb1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have hyR : y ∈ Metric.closedBall x₀ R :=
        Metric.closedBall_subset_closedBall (half_lt_self hR_pos).le
          (Metric.ball_subset_closedBall hy)
      simpa [hb1] using hweight_ge y hyR
    have h2 : ∫ x in Metric.ball x₀ (R / 2), w x * |b x| ^ l ∂m ≤
        ∫ x in Ω, w x * |b x| ^ l ∂m :=
      setIntegral_mono_set hint_b (Eventually.of_forall hnonneg_pt) hinner_sub.eventuallySubset
    exact (mul_pos (half_pos hwx₀) hinner_pos).trans_le (h1.trans h2)
  have hint_u : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      w x * |W1p.value (mu := m) u.1 x| ^ l ∂m = ∫ x in Ω, w x * |b x| ^ l ∂m :=
    integral_congr_ae (hae_val.mono fun x hx ↦ by
      change w x * |(fun y ↦ W1p.value (mu := m) u.1 y) x| ^ l = w x * |b x| ^ l
      rw [hx])
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hv0 : W1p.value (mu := m) u.1 = 0 := by
      rw [congrArg Subtype.val hu0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        w x * |W1p.value (mu := m) u.1 x| ^ l ∂m = 0 := by
      have hae0 : (fun x ↦ w x * |W1p.value (mu := m) u.1 x| ^ l) =ᵐ[m.restrict Ω]
          fun _ ↦ (0 : ℝ) := by
        rw [hv0]
        exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
          (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hl0.ne', mul_zero]
      rw [integral_congr_ae hae0, integral_zero]
    linarith [hint_u ▸ hint_pos]
  exact ⟨u, hu_ne, hint_u ▸ hint_pos⟩

private lemma integral_weighted_rpow_zero_w1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (w : EuclideanSpace ℝ (Fin N) → ℝ) {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hl0 : l ≠ 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      w x * |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ l ∂m = 0 := by
  have hv0 : W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hae0 : (fun x ↦ w x * |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ l) =ᵐ[
      m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ (0 : ℝ) := by
    rw [hv0]
    exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
      (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hl0, mul_zero]
  rw [integral_congr_ae hae0, integral_zero]

private lemma integral_coupled_zero_snd_w1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (h : EuclideanSpace ℝ (Fin N) → ℝ) {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hs0 : s ≠ 0)
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      h x * |W1p.value (mu := m) u.1 x| ^ r *
        |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ s ∂m = 0 := by
  have hv0 : W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hae0 : (fun x ↦ h x * |W1p.value (mu := m) u.1 x| ^ r *
      |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ s) =ᵐ[
      m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun _ ↦ (0 : ℝ) := by
    rw [hv0]
    exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
      (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hs0, mul_zero]
  rw [integral_congr_ae hae0, integral_zero]

variable [NeZero N]

/-- **Fibering-map nonemptiness of `M^+_{λ,μ}` (`Kazemipoor,Ebrahimi.tex`, Section 2).**
When `f` changes sign on `Ω` (`f^+ ≢ 0` and `f^- ≢ 0`), for every `λ ≠ 0` and `μ ∈ ℝ` the local
minimum branch `M^+_{λ,μ}` is nonempty. -/
theorem exists_mem_nehariPlus_of_signChanging
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < f x)
    (hf_neg : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), f x < 0)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hs : 1 < s) (hprs : p < r + s)
    {lam mu : ℝ} (hlam : lam ≠ 0) :
    (nehariPlus m Ω f g h p q r s lam mu).Nonempty := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hrs0 : 0 < r + s := hp0.trans hprs
  obtain ⟨x₀, hx₀, hlamf⟩ : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < lam * f x := by
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · obtain ⟨x, hx, hfx⟩ := hf_neg
      exact ⟨x, hx, mul_pos_of_neg_of_neg hneg hfx⟩
    · obtain ⟨x, hx, hfx⟩ := hf_pos
      exact ⟨x, hx, mul_pos hpos hfx⟩
  obtain ⟨u₀, hu₀_ne, hpos_int⟩ :=
    exists_w1p0_weighted_rpow_pos (m := m) (p := p) (hf.const_mul lam) hx₀ hlamf hq
  let w₀ : SystemSobolevSpace m Ω p := (u₀, 0)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hu₀_ne (congrArg Prod.fst h0)
  have hG_pos : 0 < pGradNormPow p w₀ := pGradNormPow_pos_of_ne_zero hΩ hp hw₀_ne
  have hA_pos : 0 < singlePowerTerm f g p q lam mu w₀ := by
    rw [singlePowerTerm_def]
    dsimp only [w₀]
    rw [integral_weighted_rpow_zero_w1p0 g hq0.ne', mul_zero, add_zero, ← integral_const_mul]
    simpa only [mul_assoc] using hpos_int
  have hB_zero : coupledPowerTerm h p r s w₀ = 0 := by
    rw [coupledPowerTerm_def]
    exact integral_coupled_zero_snd_w1p0 h hs0.ne' u₀
  set t : ℝ := (singlePowerTerm f g p q lam mu w₀ / pGradNormPow p w₀) ^ (1 / (p - q))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hA_pos hG_pos) _
  let uv : SystemSobolevSpace m Ω p := t • w₀
  have huv_ne : uv ≠ 0 := smul_ne_zero ht_pos.ne' hw₀_ne
  have hval_u : ∀ᵐ x ∂m.restrict Ω,
      W1p.value (mu := m) uv.1.1 x = t * W1p.value (mu := m) u₀.1 x := by
    have hsm : W1p.value (mu := m) uv.1.1 = t • W1p.value (mu := m) u₀.1 := by
      simp only [uv, w₀, Prod.smul_fst, Submodule.coe_smul, ← W1p.valueL_apply, map_smul]
    rw [hsm]
    exact (Lp.coeFn_smul t (W1p.value (mu := m) u₀.1)).mono fun x hx ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hA_uv : singlePowerTerm f g p q lam mu uv = t ^ q * singlePowerTerm f g p q lam mu w₀ := by
    rw [singlePowerTerm_def, singlePowerTerm_def]
    have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) =
        t ^ q * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hval_u.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, abs_mul, abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg _)]
      ring
    have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m) =
        t ^ q * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          g x * |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ q ∂m := by
      have h0 : uv.2 = 0 := by simp [uv, w₀]
      rw [h0, integral_weighted_rpow_zero_w1p0 g hq0.ne', mul_zero]
    rw [h1, h2]; ring
  have hB_uv : coupledPowerTerm h p r s uv = 0 := by
    rw [coupledPowerTerm_def]
    have h0 : uv.2 = 0 := by simp [uv, w₀]
    rw [h0]
    exact integral_coupled_zero_snd_w1p0 h hs0.ne' uv.1
  have hG_uv : pGradNormPow p uv = t ^ p * pGradNormPow p w₀ := by
    rw [pGradNormPow_smul, abs_of_pos ht_pos]
  have htp_eq : t ^ p * pGradNormPow p w₀ = t ^ q * singlePowerTerm f g p q lam mu w₀ := by
    have hpow : t ^ (p - q) = singlePowerTerm f g p q lam mu w₀ / pGradNormPow p w₀ := by
      dsimp only [t]
      rw [← Real.rpow_mul (div_nonneg hA_pos.le hG_pos.le),
        one_div_mul_cancel (sub_pos.mpr hqp).ne', Real.rpow_one]
    have hsplit : t ^ p = t ^ q * t ^ (p - q) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [hsplit, hpow, mul_assoc, div_mul_cancel₀ _ hG_pos.ne']
  have hmem : uv ∈ nehariManifold m Ω f g h p q r s lam mu := by
    refine mem_nehariManifold_iff.mpr ⟨huv_ne, ?_⟩
    rw [nehariPsi_def, hG_uv, hA_uv, hB_uv, htp_eq, sub_self, sub_zero]
  refine ⟨uv, mem_nehariPlus_iff.mpr ⟨hmem, ?_⟩⟩
  rw [nehariDerivSelf_eq_of_mem_nehariManifold hmem, hB_uv, mul_zero, add_zero, hA_uv]
  exact mul_pos (sub_pos.mpr hqp) (mul_pos (Real.rpow_pos_of_pos ht_pos q) hA_pos)

omit [NeZero N] in
private lemma abs_integral_mul_rpow_le
    {m : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → ℝ} (ha_meas : AEStronglyMeasurable a (m.restrict Ω))
    {Ma : ℝ} (hMa : ∀ᵐ x ∂m.restrict Ω, |a x| ≤ Ma)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {l : ℝ}
    (hInt : Integrable (fun x ↦ |u x| ^ l) (m.restrict Ω)) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), a x * |u x| ^ l ∂m| ≤
      Ma * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |u x| ^ l ∂m := by
  have hint_abs : Integrable (fun x ↦ |a x * |u x| ^ l|) (m.restrict Ω) := by
    refine (hInt.const_mul Ma).mono' (ha_meas.mul hInt.aestronglyMeasurable).norm ?_
    filter_upwards [hMa] with x hx
    have hnn : 0 ≤ |u x| ^ l := Real.rpow_nonneg (abs_nonneg _) l
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hx hnn
  have hmono : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |a x * |u x| ^ l| ∂m ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), Ma * |u x| ^ l ∂m := by
    refine integral_mono_ae hint_abs (hInt.const_mul Ma) ?_
    filter_upwards [hMa] with x hx
    have hnn : 0 ≤ |u x| ^ l := Real.rpow_nonneg (abs_nonneg _) l
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hx hnn
  exact abs_integral_le_integral_abs.trans (hmono.trans_eq (integral_const_mul _ _))

/-- **Fibering-map nonemptiness of `M^-_{λ,μ}` (`Kazemipoor,Ebrahimi.tex`, Section 2).**
When `h^+ = max {h, 0} ≢ 0` on `Ω`, there exists `δ₁ > 0` such that for `|λ| + |μ| < δ₁` the
mountain-pass Nehari branch `M^-_{λ,μ}` is nonempty. -/
theorem exists_mem_nehariMinus_of_signChanging
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh_pos : ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 < h x)
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hprs : p < r + s) (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    ∃ delta₁ > 0, ∀ lam mu : ℝ, |lam| + |mu| < delta₁ →
      (nehariMinus m Ω f g h p q r s lam mu).Nonempty := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  have hsub_q := IsSubcriticalExponent.mono (by linarith only [hqp, hprs] : q ≤ r + s) hsub_rs
  obtain ⟨x₀, hx₀, hhx₀⟩ := hh_pos
  obtain ⟨u₀, hu₀_ne, hB_u0⟩ :=
    exists_w1p0_weighted_rpow_pos (m := m) (p := p) hh hx₀ hhx₀
      (by linarith only [hp, hprs] : 1 < r + s)
  let w₀ : SystemSobolevSpace m Ω p := (u₀, u₀)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hu₀_ne (congrArg Prod.fst h0)
  obtain ⟨G, hG_eq⟩ : ∃ G : ℝ, G = pGradNormPow p w₀ := ⟨_, rfl⟩
  have hG_pos : 0 < G := hG_eq ▸ pGradNormPow_pos_of_ne_zero hΩ hp hw₀_ne
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = coupledPowerTerm h p r s w₀ := ⟨_, rfl⟩
  have hB_pos : 0 < B := by
    rw [hB_eq, coupledPowerTerm_def]
    dsimp only [w₀]
    have hpt : (fun x ↦ h x * |W1p.value (mu := m) u₀.1 x| ^ r *
        |W1p.value (mu := m) u₀.1 x| ^ s) =
        fun x ↦ h x * |W1p.value (mu := m) u₀.1 x| ^ (r + s) := by
      ext x; rw [mul_assoc, ← Real.rpow_add' (abs_nonneg _) hrs0.ne']
    rw [hpt]; exact hB_u0
  obtain ⟨hf_meas, Mf, hMf_nn, hMf⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  obtain ⟨hg_meas, Mg, hMg_nn, hMg⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  obtain ⟨Iq, hIq_eq⟩ : ∃ Iq : ℝ,
      Iq = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), |W1p.value (mu := m) u₀.1 x| ^ q ∂m :=
    ⟨_, rfl⟩
  have hIq_int : Integrable (fun x ↦ |W1p.value (mu := m) u₀.1 x| ^ q) (m.restrict Ω) := by
    have hsub' : (ENNReal.ofReal p)⁻¹ <
        (ENNReal.ofReal q)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ := by
      rw [isSubcriticalExponent_def] at hsub_q
      simpa only [finrank_euclideanSpace_fin] using hsub_q
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      (W1p0.memLp_value_of_subcritical (mu := m) (Omega := Ω)
        (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top hsub' hΩ u₀).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hIq_nn : 0 ≤ Iq := hIq_eq ▸ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨tmax, htmax_eq⟩ : ∃ tmax : ℝ,
      tmax = ((p - q) * G / ((r + s - q) * B)) ^ (1 / (r + s - p)) := ⟨_, rfl⟩
  have htmax_pos : 0 < tmax := by
    have h1 : 0 < p - q := sub_pos.mpr hqp
    have h2 : 0 < r + s - q := by linarith only [hqp, hprs]
    rw [htmax_eq]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos h1 hG_pos) (mul_pos h2 hB_pos)) _
  have htmax_pow : tmax ^ (r + s - p) = (p - q) * G / ((r + s - q) * B) := by
    have h1 : 0 < p - q := sub_pos.mpr hqp
    have h2 : 0 < r + s - q := by linarith only [hqp, hprs]
    rw [htmax_eq, ← Real.rpow_mul (div_nonneg (mul_pos h1 hG_pos).le (mul_pos h2 hB_pos).le),
      one_div_mul_cancel (sub_pos.mpr hprs).ne', Real.rpow_one]
  obtain ⟨Mmax, hMmax_def⟩ : ∃ Mmax : ℝ,
      Mmax = tmax ^ (p - q) * G - tmax ^ (r + s - q) * B := ⟨_, rfl⟩
  have hMmax_eq : Mmax = ((r + s - p) / (r + s - q)) * tmax ^ (p - q) * G := by
    have h2 : 0 < r + s - q := by linarith only [hqp, hprs]
    have hsplit : tmax ^ (r + s - q) = tmax ^ (p - q) * tmax ^ (r + s - p) := by
      rw [← Real.rpow_add htmax_pos]; congr 1; ring
    rw [hMmax_def, hsplit, htmax_pow]
    field_simp [h2.ne', hB_pos.ne']; ring
  have hMmax_pos : 0 < Mmax := by
    rw [hMmax_eq]
    have h1 : 0 < r + s - p := sub_pos.mpr hprs
    have h2 : 0 < r + s - q := by linarith only [hqp, hprs]
    exact mul_pos (mul_pos (div_pos h1 h2) (Real.rpow_pos_of_pos htmax_pos _)) hG_pos
  obtain ⟨delta₁, hdelta₁_eq⟩ : ∃ delta₁ : ℝ, delta₁ = Mmax / (2 * ((Mf + Mg) * Iq + 1)) :=
    ⟨_, rfl⟩
  have hdelta₁_pos : 0 < delta₁ := by rw [hdelta₁_eq]; positivity
  refine ⟨delta₁, hdelta₁_pos, fun lam mu hlam_mu ↦ ?_⟩
  obtain ⟨A, hA_eq⟩ : ∃ A : ℝ, A = singlePowerTerm f g p q lam mu w₀ := ⟨_, rfl⟩
  have hA_abs : |A| ≤ (|lam| + |mu|) * (Mf + Mg) * Iq := by
    have h1 := (abs_integral_mul_rpow_le hf_meas hMf hIq_int).trans_eq (by rw [← hIq_eq])
    have h2 := (abs_integral_mul_rpow_le hg_meas hMg hIq_int).trans_eq (by rw [← hIq_eq])
    rw [hA_eq, singlePowerTerm_def]
    dsimp only [w₀]
    have htri : |lam * (∫ x in Ω, f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m) +
        mu * (∫ x in Ω, g x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m)| ≤
        |lam| * |∫ x in Ω, f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m| +
        |mu| * |∫ x in Ω, g x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m| := by
      simpa only [abs_mul] using abs_add_le
        (lam * ∫ x in Ω, f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m)
        (mu * ∫ x in Ω, g x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m)
    have hbound : |lam| * |∫ x in Ω, f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m| +
        |mu| * |∫ x in Ω, g x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m| ≤
        |lam| * (Mf * Iq) + |mu| * (Mg * Iq) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have hextra : 0 ≤ |lam| * Mg * Iq + |mu| * Mf * Iq := by positivity
    calc |lam * (∫ x in Ω, f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m) +
            mu * (∫ x in Ω, g x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m)|
        ≤ |lam| * (Mf * Iq) + |mu| * (Mg * Iq) := htri.trans hbound
      _ ≤ (|lam| * (Mf * Iq) + |mu| * (Mg * Iq)) + (|lam| * Mg * Iq + |mu| * Mf * Iq) :=
          le_add_of_nonneg_right hextra
      _ = (|lam| + |mu|) * (Mf + Mg) * Iq := by ring
  have hA_le : A ≤ Mmax / 2 := by
    have h1 : (|lam| + |mu|) * ((Mf + Mg) * Iq + 1) ≤ Mmax / 2 := by
      have hm := mul_le_mul_of_nonneg_right hlam_mu.le (by positivity : 0 ≤ (Mf + Mg) * Iq + 1)
      have heq : delta₁ * ((Mf + Mg) * Iq + 1) = Mmax / 2 := by
        rw [hdelta₁_eq]; field_simp [show (Mf + Mg) * Iq + 1 ≠ 0 by positivity]
      linarith only [hm, heq]
    have h2 : (|lam| + |mu|) * (Mf + Mg) * Iq ≤ (|lam| + |mu|) * ((Mf + Mg) * Iq + 1) := by
      have hlm : 0 ≤ |lam| + |mu| := by positivity
      calc (|lam| + |mu|) * (Mf + Mg) * Iq
          = (|lam| + |mu|) * ((Mf + Mg) * Iq) := by ring
        _ ≤ (|lam| + |mu|) * ((Mf + Mg) * Iq + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hlm
    exact (le_abs_self A).trans (hA_abs.trans (h2.trans h1))
  let mray : ℝ → ℝ := fun t ↦ t ^ (p - q) * G - A - t ^ (r + s - q) * B
  have hmray_cont : Continuous mray :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hqp).le).mul continuous_const).sub
      continuous_const |>.sub
      ((continuous_id.rpow_const fun _ ↦
        Or.inr (by linarith only [hqp, hprs] : 0 ≤ r + s - q)).mul continuous_const)
  have hmray_tmax : 0 < mray tmax := by
    dsimp only [mray]
    have hmray_eq : tmax ^ (p - q) * G - A - tmax ^ (r + s - q) * B = Mmax - A := by
      rw [hMmax_def]; ring
    linarith only [hmray_eq, hA_le, hMmax_pos]
  obtain ⟨Kbig, hKbig_eq⟩ : ∃ Kbig : ℝ, Kbig = (G + |A| + 1) / B := ⟨_, rfl⟩
  have hKbig_pos : 0 < Kbig := by rw [hKbig_eq]; positivity
  obtain ⟨T, hT_eq⟩ : ∃ T : ℝ, T = max (tmax + 1) (max 1 (Kbig ^ (1 / (r + s - p)))) :=
    ⟨_, rfl⟩
  have hT_gt_tmax : tmax < T := by
    rw [hT_eq]; exact lt_of_lt_of_le (lt_add_one tmax) (le_max_left _ _)
  have hT_ge1 : 1 ≤ T := by rw [hT_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hmray_T : mray T < 0 := by
    have hK_le : Kbig ≤ T ^ (r + s - p) := by
      have h1 : Kbig ^ (1 / (r + s - p)) ≤ T := by
        rw [hT_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hKbig_pos.le _) h1 (sub_pos.mpr hprs).le
      rwa [← Real.rpow_mul hKbig_pos.le, one_div_mul_cancel (sub_pos.mpr hprs).ne',
        Real.rpow_one] at h2
    have hB_T : G + |A| + 1 ≤ T ^ (r + s - p) * B := by
      rw [hKbig_eq, div_le_iff₀ hB_pos] at hK_le; exact hK_le
    have hTp_ge1 : 1 ≤ T ^ (p - q) := Real.one_le_rpow hT_ge1 (sub_pos.mpr hqp).le
    have hsplit : T ^ (r + s - q) * B = T ^ (p - q) * (T ^ (r + s - p) * B) := by
      have : T ^ (r + s - q) = T ^ (p - q) * T ^ (r + s - p) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      rw [this]; ring
    have hmul : T ^ (p - q) * (G + |A| + 1) ≤ T ^ (r + s - q) * B := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hB_T (Real.rpow_nonneg hT_pos.le _)
    have hTpA : -A + 1 ≤ T ^ (p - q) * (|A| + 1) := by
      have h1 : |A| + 1 ≤ T ^ (p - q) * (|A| + 1) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hTp_ge1 (by positivity : 0 ≤ |A| + 1)
      have hA1 : -A + 1 ≤ |A| + 1 := by linarith only [neg_le_abs A]
      exact hA1.trans h1
    have hmul_eq : T ^ (p - q) * (G + |A| + 1) =
        T ^ (p - q) * G + T ^ (p - q) * (|A| + 1) := by ring
    dsimp only [mray]
    linarith only [hTpA, hmul, hmul_eq]
  have hmem_Icc : (0 : ℝ) ∈ Set.Icc (mray T) (mray tmax) := ⟨hmray_T.le, hmray_tmax.le⟩
  obtain ⟨t_, ht_Icc, ht_root⟩ :=
    intermediate_value_Icc' hT_gt_tmax.le hmray_cont.continuousOn hmem_Icc
  have ht_gt_tmax : tmax < t_ := by
    refine lt_of_le_of_ne ht_Icc.1 fun h_eq ↦ ?_
    rw [h_eq, ht_root] at hmray_tmax
    exact lt_irrefl 0 hmray_tmax
  have ht_pos : 0 < t_ := htmax_pos.trans ht_gt_tmax
  let uv : SystemSobolevSpace m Ω p := t_ • w₀
  have huv_ne : uv ≠ 0 := smul_ne_zero ht_pos.ne' hw₀_ne
  have hval_u : ∀ᵐ x ∂m.restrict Ω,
      W1p.value (mu := m) uv.1.1 x = t_ * W1p.value (mu := m) u₀.1 x := by
    have hsm : W1p.value (mu := m) uv.1.1 = t_ • W1p.value (mu := m) u₀.1 := by
      simp only [uv, w₀, Prod.smul_fst, Submodule.coe_smul, ← W1p.valueL_apply, map_smul]
    rw [hsm]
    exact (Lp.coeFn_smul t_ (W1p.value (mu := m) u₀.1)).mono fun x hx ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hval_v : ∀ᵐ x ∂m.restrict Ω,
      W1p.value (mu := m) uv.2.1 x = t_ * W1p.value (mu := m) u₀.1 x := by
    have hsm : W1p.value (mu := m) uv.2.1 = t_ • W1p.value (mu := m) u₀.1 := by
      simp only [uv, w₀, Prod.smul_snd, Submodule.coe_smul, ← W1p.valueL_apply, map_smul]
    rw [hsm]
    exact (Lp.coeFn_smul t_ (W1p.value (mu := m) u₀.1)).mono fun x hx ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hG_uv : pGradNormPow p uv = t_ ^ p * G := by
    rw [pGradNormPow_smul, abs_of_pos ht_pos, hG_eq]
  have hA_uv : singlePowerTerm f g p q lam mu uv = t_ ^ q * A := by
    rw [singlePowerTerm_def]
    have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) =
        t_ ^ q * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m := by
      calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m)
          = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              t_ ^ q * (f x * |W1p.value (mu := m) u₀.1 x| ^ q) ∂m := by
            refine integral_congr_ae (hval_u.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx, abs_mul, abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg _)]
            ring
        _ = t_ ^ q * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              f x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m := integral_const_mul _ _
    have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m) =
        t_ ^ q * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          g x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m := by
      calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m)
          = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              t_ ^ q * (g x * |W1p.value (mu := m) u₀.1 x| ^ q) ∂m := by
            refine integral_congr_ae (hval_v.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx, abs_mul, abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg _)]
            ring
        _ = t_ ^ q * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              g x * |W1p.value (mu := m) u₀.1 x| ^ q ∂m := integral_const_mul _ _
    rw [h1, h2, hA_eq, singlePowerTerm_def]
    dsimp only [w₀]; ring
  have hB_uv : coupledPowerTerm h p r s uv = t_ ^ (r + s) * B := by
    rw [coupledPowerTerm_def]
    have hcongr : (fun x ↦ h x * |W1p.value (mu := m) uv.1.1 x| ^ r *
          |W1p.value (mu := m) uv.2.1 x| ^ s) =ᵐ[m.restrict Ω]
        fun x ↦ t_ ^ (r + s) * (h x * |W1p.value (mu := m) u₀.1 x| ^ r *
          |W1p.value (mu := m) u₀.1 x| ^ s) := by
      filter_upwards [hval_u, hval_v] with x hxu hxv
      rw [hxu, hxv, abs_mul, abs_of_pos ht_pos,
        Real.mul_rpow ht_pos.le (abs_nonneg _), Real.mul_rpow ht_pos.le (abs_nonneg _),
        Real.rpow_add ht_pos]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul, hB_eq, coupledPowerTerm_def]
  have hpsi_eq : nehariPsi f g h p q r s lam mu uv = t_ ^ q * mray t_ := by
    rw [nehariPsi_def, hG_uv, hA_uv, hB_uv]
    dsimp only [mray]
    have hp_sp : t_ ^ p = t_ ^ q * t_ ^ (p - q) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hrs_sp : t_ ^ (r + s) = t_ ^ q * t_ ^ (r + s - q) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [hp_sp, hrs_sp]; ring
  have hmem : uv ∈ nehariManifold m Ω f g h p q r s lam mu :=
    mem_nehariManifold_iff.mpr ⟨huv_ne, by rw [hpsi_eq, ht_root, mul_zero]⟩
  refine ⟨uv, mem_nehariMinus_iff.mpr ⟨hmem, ?_⟩⟩
  rw [nehariDerivSelf_eq_sub_coupled hmem, hG_uv, hB_uv]
  have hpow_gt : (p - q) * G < t_ ^ (r + s - p) * ((r + s - q) * B) := by
    have h2 : 0 < r + s - q := by linarith only [hqp, hprs]
    have hpow_lt := Real.rpow_lt_rpow htmax_pos.le ht_gt_tmax (sub_pos.mpr hprs)
    rw [htmax_pow, div_lt_iff₀ (mul_pos h2 hB_pos)] at hpow_lt
    exact hpow_lt
  have htp_pos : 0 < t_ ^ p := Real.rpow_pos_of_pos ht_pos p
  have hmul_p := mul_lt_mul_of_pos_left hpow_gt htp_pos
  have htrsp : t_ ^ (r + s) = t_ ^ p * t_ ^ (r + s - p) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  rw [htrsp]
  linarith only [hmul_p]

end FiberingNonemptiness

/-! ### Negative energy bound, uniform non-degeneracy, and Lemma 2.5 -/

section EkelandPalaisSmale

variable {N : ℕ} [NeZero N]

/-- Strict negativity `α^+_{λ,μ} < 0` on the local-minimum Nehari branch (`Kazemipoor,Ebrahimi.tex`,
lines 343–349). -/
theorem alphaPlus_lt_zero
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hprs : p < r + s) (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu : ℝ}
    (hne_plus : (nehariPlus m Ω f g h p q r s lam mu).Nonempty) :
    alphaPlus m Ω f g h p q r s lam mu < 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  obtain ⟨uv₀, huv₀⟩ := hne_plus
  obtain ⟨huv₀_mem, hderiv₀⟩ := mem_nehariPlus_iff.mp huv₀
  have hbdd : BddBelow (energyJ f g h p q r s lam mu '' nehariPlus m Ω f g h p q r s lam mu) :=
    (bddBelow_energyJ_on_nehariManifold hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu).mono
      (image_mono fun _ h ↦ (mem_nehariPlus_iff.mp h).1)
  have hle : alphaPlus m Ω f g h p q r s lam mu ≤ energyJ f g h p q r s lam mu uv₀ := by
    rw [alphaPlus_def]
    exact csInf_le hbdd ⟨uv₀, huv₀, rfl⟩
  have hgrad_pos : 0 < pGradNormPow p uv₀ :=
    pGradNormPow_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp huv₀_mem).1
  have hderiv : 0 < (p - q) * pGradNormPow p uv₀ -
      (r + s - q) * coupledPowerTerm h p r s uv₀ := by
    rwa [nehariDerivSelf_eq_sub_coupled huv₀_mem] at hderiv₀
  have h1 : 0 < (p - q) * (r + s - p) / (p * q * (r + s)) * pGradNormPow p uv₀ := by
    have : 0 < p - q := sub_pos.mpr hqp
    have : 0 < r + s - p := sub_pos.mpr hprs
    positivity
  have h2 : energyJ f g h p q r s lam mu uv₀ <
      -((p - q) * (r + s - p) / (p * q * (r + s))) * pGradNormPow p uv₀ := by
    rw [energyJ_eq_add_coupled_of_mem_nehariManifold huv₀_mem]
    have hcoeff : 0 < 1 / q - 1 / (r + s) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt hq0 (by linarith))
    have hhrs_q : 0 < r + s - q := by linarith
    have hcoup_lt : coupledPowerTerm h p r s uv₀ <
        (p - q) / (r + s - q) * pGradNormPow p uv₀ := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hhrs_q]; linarith
    have hmul := mul_lt_mul_of_pos_left hcoup_lt hcoeff
    have halg : (1 / p - 1 / q) * pGradNormPow p uv₀ +
        (1 / q - 1 / (r + s)) * ((p - q) / (r + s - q) * pGradNormPow p uv₀) =
        -((p - q) * (r + s - p) / (p * q * (r + s))) * pGradNormPow p uv₀ := by
      field_simp [hp0.ne', hq0.ne', hrs0.ne', hhrs_q.ne']; ring
    linarith
  linarith

theorem coupledPowerTerm_le_bestSobolevConst
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (hprs : p < r + s) (hsub_rs : IsSubcriticalExponent N p (r + s))
    {Mh : ℝ} (hMh : ∀ᵐ x ∂m.restrict Ω, |h x| ≤ Mh)
    (uv : SystemSobolevSpace m Ω p) :
    coupledPowerTerm h p r s uv ≤
      (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
        (pGradNorm p uv) ^ (r + s) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrs0 : 0 < r + s := hp0.trans hprs
  have hsub' : (ENNReal.ofReal p)⁻¹ <
      (ENNReal.ofReal (r + s))⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ := by
    rw [isSubcriticalExponent_def] at hsub_rs
    simpa only [finrank_euclideanSpace_fin] using hsub_rs
  have hint_u := ((W1p0.memLp_value_of_subcritical (mu := m) (Omega := Ω)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal (r + s)) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hsub' hΩ uv.1).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hrs0) ENNReal.ofReal_ne_top)
  have hint_v := ((W1p0.memLp_value_of_subcritical (mu := m) (Omega := Ω)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal (r + s)) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hsub' hΩ uv.2).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hrs0) ENNReal.ofReal_ne_top)
  simp_rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hrs0.le] at hint_u hint_v
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
      |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s ≤
        |W1p.value (mu := m) uv.1.1 x| ^ (r + s) +
        |W1p.value (mu := m) uv.2.1 x| ^ (r + s) := by
    intro x
    set a : ℝ := |W1p.value (mu := m) uv.1.1 x| ^ (r + s)
    set b : ℝ := |W1p.value (mu := m) uv.2.1 x| ^ (r + s)
    have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
    have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
    have har : a ^ (r / (r + s)) = |W1p.value (mu := m) uv.1.1 x| ^ r := by
      dsimp only [a]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrs0.ne']
    have hbs : b ^ (s / (r + s)) = |W1p.value (mu := m) uv.2.1 x| ^ s := by
      dsimp only [b]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrs0.ne']
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ r / (r + s))
      (by positivity : 0 ≤ s / (r + s)) ha hb (by field_simp)
    rw [har, hbs] at hgm
    have hw1 : r / (r + s) ≤ 1 := (div_le_one hrs0).mpr (by linarith)
    have hw2 : s / (r + s) ≤ 1 := (div_le_one hrs0).mpr (by linarith)
    have ha_le : (r / (r + s)) * a ≤ a := mul_le_of_le_one_left ha hw1
    have hb_le : (s / (r + s)) * b ≤ b := mul_le_of_le_one_left hb hw2
    dsimp only [a, b] at ha_le hb_le
    linarith
  have hprod_int : Integrable
      (fun x ↦ |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s)
      (m.restrict Ω) := by
    refine (hint_u.add hint_v).mono'
      (((continuous_abs.rpow_const fun _ ↦
          Or.inr (zero_lt_one.trans hr).le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.value uv.1.1))).mul
        ((continuous_abs.rpow_const fun _ ↦
          Or.inr (zero_lt_one.trans hs).le).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.value uv.2.1))))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt x
  have hint_lhs : Integrable
      (fun x ↦ h x * |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s)
      (m.restrict Ω) := by
    refine (hprod_int.const_mul (Mh + 1)).mono'
      ((((hh.mono subset_closure).aestronglyMeasurable (μ := m) Ω.isOpen.measurableSet).mul
        hprod_int.aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ by rw [Pi.mul_apply, ← mul_assoc])) ?_
    filter_upwards [hMh] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s)]
    have hnn : 0 ≤ |W1p.value (mu := m) uv.1.1 x| ^ r *
        |W1p.value (mu := m) uv.2.1 x| ^ s := by positivity
    calc |h x| * |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s
        = |h x| * (|W1p.value (mu := m) uv.1.1 x| ^ r *
            |W1p.value (mu := m) uv.2.1 x| ^ s) := by ring
      _ ≤ (Mh + 1) * (|W1p.value (mu := m) uv.1.1 x| ^ r *
            |W1p.value (mu := m) uv.2.1 x| ^ s) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
  have hMh1_nn : 0 ≤ Mh + 1 := by
    by_contra! hneg
    have hfalse : ∀ᵐ x ∂m.restrict Ω, False :=
      hMh.mono fun x hx ↦ by linarith [abs_nonneg (h x)]
    have hmu0 : m Ω = 0 := by simpa using hfalse
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
    have hpos := measure_ball_pos m x₀ hδ_pos
    exact hpos.ne' (le_antisymm ((measure_mono hball).trans hmu0.le) bot_le)
  have habs : coupledPowerTerm h p r s uv ≤
      (Mh + 1) * ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ r *
        |W1p.value (mu := m) uv.2.1 x| ^ s ∂m := by
    rw [coupledPowerTerm_def, ← integral_const_mul]
    refine integral_mono_ae hint_lhs (hprod_int.const_mul (Mh + 1)) ?_
    filter_upwards [hMh] with x hx
    have hnn : 0 ≤ |W1p.value (mu := m) uv.1.1 x| ^ r *
        |W1p.value (mu := m) uv.2.1 x| ^ s := by positivity
    calc h x * |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s
        ≤ |h x| * |W1p.value (mu := m) uv.1.1 x| ^ r * |W1p.value (mu := m) uv.2.1 x| ^ s := by
          gcongr; exact le_abs_self _
      _ = |h x| * (|W1p.value (mu := m) uv.1.1 x| ^ r *
          |W1p.value (mu := m) uv.2.1 x| ^ s) := by ring
      _ ≤ (Mh + 1) * (|W1p.value (mu := m) uv.1.1 x| ^ r *
          |W1p.value (mu := m) uv.2.1 x| ^ s) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self (h x)]) hnn
  have hsob := coupled_abs_integral_le_bestSobolevConst hne hΩ hp hr hs hsub_rs uv
  have hpow_p : pGradNormPow p uv = (pGradNorm p uv) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p uv), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hpow_rs : (pGradNormPow p uv) ^ ((r + s) / p) = (pGradNorm p uv) ^ (r + s) := by
    rw [hpow_p, ← Real.rpow_mul (pGradNorm_nonneg p uv), mul_div_cancel₀ (r + s) hp0.ne']
  rw [hpow_rs] at hsob
  calc coupledPowerTerm h p r s uv
      ≤ (Mh + 1) * ((bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
          (pGradNorm p uv) ^ (r + s)) :=
        habs.trans (mul_le_mul_of_nonneg_left hsob hMh1_nn)
    _ = (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
          (pGradNorm p uv) ^ (r + s) := by ring

private lemma singlePowerTerm_le_bestSobolevConst_bound
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q)
    (hsub_q : IsSubcriticalExponent N p q)
    {Mf Mg : ℝ} (hMf_nn : 0 ≤ Mf) (hMf : ∀ᵐ x ∂m.restrict Ω, |f x| ≤ Mf)
    (hMg_nn : 0 ≤ Mg) (hMg : ∀ᵐ x ∂m.restrict Ω, |g x| ≤ Mg)
    {lam mu δ₀ : ℝ} (hlam : |lam| < δ₀) (hmu : |mu| < δ₀) (hδ₀ : 0 < δ₀)
    (uv : SystemSobolevSpace m Ω p) :
    singlePowerTerm f g p q lam mu uv ≤
      (Mf + Mg + 1) * δ₀ * (bestSobolevConst m Ω p q) ^ (-q / p) * (pGradNorm p uv) ^ q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsub' : (ENNReal.ofReal p)⁻¹ <
      (ENNReal.ofReal q)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ := by
    rw [isSubcriticalExponent_def] at hsub_q
    simpa only [finrank_euclideanSpace_fin] using hsub_q
  have hint_u := ((W1p0.memLp_value_of_subcritical (mu := m) (Omega := Ω)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hsub' hΩ uv.1).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top)
  have hint_v := ((W1p0.memLp_value_of_subcritical (mu := m) (Omega := Ω)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hsub' hΩ uv.2).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top)
  simp_rw [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] at hint_u hint_v
  have hf_m : AEStronglyMeasurable f (m.restrict Ω) :=
    (hf.mono subset_closure).aestronglyMeasurable (μ := m) Ω.isOpen.measurableSet
  have hg_m : AEStronglyMeasurable g (m.restrict Ω) :=
    (hg.mono subset_closure).aestronglyMeasurable (μ := m) Ω.isOpen.measurableSet
  have hi1 : 0 ≤ ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hi2 : 0 ≤ ∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have ha1 := abs_integral_mul_rpow_le hf_m hMf hint_u
  have ha2 := abs_integral_mul_rpow_le hg_m hMg hint_v
  have habs1 : lam * ∫ x in Ω, f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m ≤
      (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m := by
    calc lam * ∫ x in Ω, f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m
        ≤ |lam| * |∫ x in Ω, f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ δ₀ * (Mf * ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) :=
          mul_le_mul hlam.le ha1 (abs_nonneg _) hδ₀.le
      _ ≤ (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m := by
          have h1_le : Mf ≤ Mf + Mg + 1 := by linarith
          calc δ₀ * (Mf * ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m)
              ≤ δ₀ * ((Mf + Mg + 1) * ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hi1) hδ₀.le
            _ = (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m := by ring
  have habs2 : mu * ∫ x in Ω, g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m ≤
      (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m := by
    calc mu * ∫ x in Ω, g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m
        ≤ |mu| * |∫ x in Ω, g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ δ₀ * (Mg * ∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m) :=
          mul_le_mul hmu.le ha2 (abs_nonneg _) hδ₀.le
      _ ≤ (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m := by
          have h2_le : Mg ≤ Mf + Mg + 1 := by linarith
          calc δ₀ * (Mg * ∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m)
              ≤ δ₀ * ((Mf + Mg + 1) * ∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le hi2) hδ₀.le
            _ = (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m := by ring
  have hsob := integral_rpow_add_le_bestSobolevConst hne hΩ hp hq hsub_q uv
  have hpow_p : pGradNormPow p uv = (pGradNorm p uv) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p uv), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hpow_q : (pGradNormPow p uv) ^ (q / p) = (pGradNorm p uv) ^ q := by
    rw [hpow_p, ← Real.rpow_mul (pGradNorm_nonneg p uv), mul_div_cancel₀ q hp0.ne']
  rw [hpow_q] at hsob
  rw [singlePowerTerm_def]
  calc lam * (∫ x in Ω, f x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) +
        mu * (∫ x in Ω, g x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m)
      ≤ (Mf + Mg + 1) * δ₀ *
          ((∫ x in Ω, |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) +
           (∫ x in Ω, |W1p.value (mu := m) uv.2.1 x| ^ q ∂m)) := by linarith
    _ ≤ (Mf + Mg + 1) * δ₀ *
          ((bestSobolevConst m Ω p q) ^ (-q / p) * (pGradNorm p uv) ^ q) :=
        mul_le_mul_of_nonneg_left hsob (mul_nonneg (by positivity) hδ₀.le)
    _ = (Mf + Mg + 1) * δ₀ * (bestSobolevConst m Ω p q) ^ (-q / p) * (pGradNorm p uv) ^ q := by
        ring

/-- Quantitative non-degeneracy strengthening of Lemma 2.4: there exist
`λ₀ > 0`, `μ₀ > 0`, and `η > 0` such that for `0 < |λ| < λ₀` and `0 < |μ| < μ₀`, every
`uv ∈ M_{λ,μ}` satisfies `η * ‖uv‖^p ≤ |⟨ψ'_{λ,μ}(uv), uv⟩|` (in particular `M^0_{λ,μ} = ∅`). -/
theorem exists_threshold_abs_nehariDerivSelf_ge
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s)
    (hprs : p < r + s) (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    ∃ lam₀ > 0, ∃ mu₀ > 0, ∃ eta > 0, ∀ lam mu : ℝ,
      0 < |lam| → |lam| < lam₀ → 0 < |mu| → |mu| < mu₀ →
      ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
        eta * pGradNormPow p uv ≤ |nehariDerivSelf f g h p q r s lam mu uv| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  obtain ⟨_, Mf, hMf_nn, hMf⟩ := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  obtain ⟨_, Mg, hMg_nn, hMg⟩ := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  obtain ⟨_, Mh, _, hMh⟩ := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  obtain ⟨Sq, hSq_eq⟩ : ∃ Sq : ℝ, Sq = bestSobolevConst m Ω p q := ⟨_, rfl⟩
  have hSq_pos : 0 < Sq := hSq_eq ▸ bestSobolevConst_pos hne hΩ hp hq hsub_q
  obtain ⟨Srs, hSrs_eq⟩ : ∃ Srs : ℝ, Srs = bestSobolevConst m Ω p (r + s) := ⟨_, rfl⟩
  have hSrs_pos : 0 < Srs := hSrs_eq ▸ bestSobolevConst_pos hne hΩ hp (by linarith) hsub_rs
  obtain ⟨eta, heta_eq⟩ : ∃ eta : ℝ, eta = min ((p - q) / 2) ((r + s - p) / 2) := ⟨_, rfl⟩
  have heta_pos : 0 < eta := by
    rw [heta_eq]; exact lt_min (half_pos (sub_pos.mpr hqp)) (half_pos (sub_pos.mpr hprs))
  obtain ⟨C_low, hC_low_eq⟩ : ∃ C_low : ℝ,
      C_low = ((p - q) / 2) / ((r + s - q) * (Mh + 1) * Srs ^ (-(r + s) / p)) := ⟨_, rfl⟩
  have hC_low_pos : 0 < C_low := by
    have : 0 < p - q := sub_pos.mpr hqp
    have : 0 < r + s - q := by linarith
    rw [hC_low_eq]; positivity
  obtain ⟨C_up, hC_up_eq⟩ : ∃ C_up : ℝ,
      C_up = (r + s - q) / ((r + s - p) / 2) * Sq ^ (-q / p) * (Mf + Mg + 1) := ⟨_, rfl⟩
  have hC_up_pos : 0 < C_up := by
    have : 0 < r + s - q := by linarith
    have : 0 < r + s - p := sub_pos.mpr hprs
    rw [hC_up_eq]; positivity
  obtain ⟨δ₀, hδ₀_eq⟩ : ∃ δ₀ : ℝ, δ₀ = C_low ^ ((p - q) / (r + s - p)) / (2 * C_up) := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_eq]; positivity
  refine ⟨δ₀, hδ₀_pos, δ₀, hδ₀_pos, eta, heta_pos, fun lam mu _ hlam _ hmu uv huv_mem ↦ ?_⟩
  by_contra! hlt
  have hn_pos : 0 < pGradNorm p uv :=
    pGradNorm_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp huv_mem).1
  have hpow_p : pGradNormPow p uv = (pGradNorm p uv) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p uv), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hη1 : eta ≤ (p - q) / 2 := by rw [heta_eq]; exact min_le_left _ _
  have hη2 : eta ≤ (r + s - p) / 2 := by rw [heta_eq]; exact min_le_right _ _
  have hlow_bound : C_low ≤ (pGradNorm p uv) ^ (r + s - p) := by
    have hd2 := (abs_lt.mp hlt).2
    rw [nehariDerivSelf_eq_sub_coupled huv_mem, hpow_p] at hd2
    have hcoup_le := coupledPowerTerm_le_bestSobolevConst hne hΩ hh hp hr hs hprs hsub_rs hMh uv
    rw [← hSrs_eq] at hcoup_le
    have hhrs_q : 0 < r + s - q := by linarith
    have hp_pow_pos : 0 < (pGradNorm p uv) ^ p := Real.rpow_pos_of_pos hn_pos p
    have hm := mul_le_mul_of_nonneg_right hη1 hp_pow_pos.le
    have hc_mul := mul_le_mul_of_nonneg_left hcoup_le hhrs_q.le
    have hstep1 : (p - q) * (pGradNorm p uv) ^ p <
        ((p - q) / 2) * (pGradNorm p uv) ^ p + (r + s - q) * coupledPowerTerm h p r s uv :=
      (sub_lt_iff_lt_add.mp hd2).trans_le (add_le_add hm le_rfl)
    have h1' : ((p - q) / 2) * (pGradNorm p uv) ^ p ≤
        (r + s - q) * coupledPowerTerm h p r s uv := by
      have heq : (p - q) * (pGradNorm p uv) ^ p =
          ((p - q) / 2) * (pGradNorm p uv) ^ p + ((p - q) / 2) * (pGradNorm p uv) ^ p := by ring
      rw [heq] at hstep1
      exact ((add_lt_add_iff_left _).mp hstep1).le
    have h1 : ((p - q) / 2) * (pGradNorm p uv) ^ p ≤
        (r + s - q) * ((Mh + 1) * Srs ^ (-(r + s) / p) * (pGradNorm p uv) ^ (r + s)) :=
      h1'.trans hc_mul
    have hsplit : (pGradNorm p uv) ^ (r + s) =
        (pGradNorm p uv) ^ p * (pGradNorm p uv) ^ (r + s - p) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit] at h1
    have hden_pos : 0 < (r + s - q) * (Mh + 1) * Srs ^ (-(r + s) / p) := by positivity
    rw [hC_low_eq, div_le_iff₀ hden_pos]
    have h2 : ((p - q) / 2) * (pGradNorm p uv) ^ p ≤
        ((pGradNorm p uv) ^ (r + s - p) *
          ((r + s - q) * (Mh + 1) * Srs ^ (-(r + s) / p))) * (pGradNorm p uv) ^ p := by
      linarith
    exact le_of_mul_le_mul_right h2 hp_pow_pos
  have hup_bound : (pGradNorm p uv) ^ (p - q) ≤ C_up * δ₀ := by
    have hd1 := (abs_lt.mp hlt).1
    rw [nehariDerivSelf_eq_sub_singlePower huv_mem, hpow_p] at hd1
    have hsing_le := singlePowerTerm_le_bestSobolevConst_bound hne hΩ hf hg hp hq hsub_q
      hMf_nn hMf hMg_nn hMg hlam hmu hδ₀_pos uv
    rw [← hSq_eq] at hsing_le
    have hhrs_p : 0 < r + s - p := sub_pos.mpr hprs
    have hhrs_q : 0 < r + s - q := by linarith
    have hp_pow_pos : 0 < (pGradNorm p uv) ^ p := Real.rpow_pos_of_pos hn_pos p
    have hm := mul_le_mul_of_nonneg_right hη2 hp_pow_pos.le
    have hstep1 : (r + s - p) * (pGradNorm p uv) ^ p - eta * (pGradNorm p uv) ^ p <
        (r + s - q) * singlePowerTerm f g p q lam mu uv := by
      have heq : (p - r - s) * (pGradNorm p uv) ^ p =
          -((r + s - p) * (pGradNorm p uv) ^ p) := by ring
      linarith
    have hstep2 : ((r + s - p) / 2) * (pGradNorm p uv) ^ p ≤
        (r + s - p) * (pGradNorm p uv) ^ p - eta * (pGradNorm p uv) ^ p := by
      linarith
    have h1' := ((hstep2.trans_lt hstep1).le).trans
      (mul_le_mul_of_nonneg_left hsing_le hhrs_q.le)
    have hsplit : (pGradNorm p uv) ^ p =
        (pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit] at h1'
    have hq_pow_pos : 0 < (pGradNorm p uv) ^ q := Real.rpow_pos_of_pos hn_pos q
    have hC_eq : ((r + s - p) / 2) * (C_up * δ₀) =
        (r + s - q) * ((Mf + Mg + 1) * δ₀ * Sq ^ (-q / p)) := by
      rw [hC_up_eq]
      have hne0 : (r + s - p) / 2 ≠ 0 := (half_pos hhrs_p).ne'
      field_simp [hne0]
    have h2 : (((r + s - p) / 2) * (pGradNorm p uv) ^ (p - q)) * (pGradNorm p uv) ^ q ≤
        (((r + s - p) / 2) * (C_up * δ₀)) * (pGradNorm p uv) ^ q := by
      calc (((r + s - p) / 2) * (pGradNorm p uv) ^ (p - q)) * (pGradNorm p uv) ^ q
          = ((r + s - p) / 2) * ((pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q) := by ring
        _ ≤ (r + s - q) * ((Mf + Mg + 1) * δ₀ * Sq ^ (-q / p) * (pGradNorm p uv) ^ q) := h1'
        _ = ((r + s - q) * ((Mf + Mg + 1) * δ₀ * Sq ^ (-q / p))) * (pGradNorm p uv) ^ q := by
            ring
        _ = (((r + s - p) / 2) * (C_up * δ₀)) * (pGradNorm p uv) ^ q := by rw [← hC_eq]
    have h3 : ((r + s - p) / 2) * (pGradNorm p uv) ^ (p - q) ≤
        ((r + s - p) / 2) * (C_up * δ₀) :=
      le_of_mul_le_mul_right h2 hq_pow_pos
    exact le_of_mul_le_mul_left h3 (half_pos hhrs_p)
  have hcombine := Real.rpow_le_rpow hC_low_pos.le hlow_bound
    (div_nonneg (sub_pos.mpr hqp).le (sub_pos.mpr hprs).le)
  rw [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ (p - q) (sub_pos.mpr hprs).ne'] at hcombine
  have hcontra : C_low ^ ((p - q) / (r + s - p)) ≤ C_up * δ₀ := hcombine.trans hup_bound
  have hhalf : C_up * δ₀ = C_low ^ ((p - q) / (r + s - p)) / 2 := by
    rw [hδ₀_eq]; field_simp [hC_up_pos.ne']
  have hpow_pos : 0 < C_low ^ ((p - q) / (r + s - p)) := Real.rpow_pos_of_pos hC_low_pos _
  linarith

end EkelandPalaisSmale

end Papers.arxiv_2511_21447
