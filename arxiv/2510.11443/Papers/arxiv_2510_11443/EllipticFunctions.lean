module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.Preliminaries
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Three-Parameter Jacobi Elliptic Functions and Complete Elliptic Integrals

This module formalizes the definitions, algebraic identities, symmetries, periodicities,
amplitude relations, derivative formulas, and classical specializations of the generalized
$(p,q,r)$-Jacobi elliptic functions and complete $(p,q,r)$-elliptic integrals from Section 2
(`sec:preparation`) and the global $\mathbb{R}$-extensions in Section 3 (`sec:differential`) of
Sato, Suzuki, and Takeuchi (`arXiv:2510.11443`).

## Main declarations

* `Papers.arxiv_2510_11443.HPQR`: incomplete $(p,q,r)$-elliptic integral of the first kind
  $H_{p,q,r}(x, k) = \int_0^x (1 - t^q)^{-1/p}(1 - k^q t^q)^{-(1 - 1/r)}\,dt$.
* `Papers.arxiv_2510_11443.KPQR`, `Papers.arxiv_2510_11443.EPQR`: complete $(p,q,r)$-elliptic
  integrals of the first and second kinds $K_{p,q,r}(k)$ and $E_{p,q,r}(k)$, together with their
  two-parameter and one-parameter specializations `KPQ`, `EPQ`, `KP`, `EP`.
* `Papers.arxiv_2510_11443.snPQR`, `Papers.arxiv_2510_11443.cnPQR`,
  `Papers.arxiv_2510_11443.dnPQR`, `Papers.arxiv_2510_11443.amPQR`: generalized
  $(p,q,r)$-elliptic sine, cosine, delta, and amplitude extended to all of $\mathbb{R}$.
* `Papers.arxiv_2510_11443.snPQR_two_eq_jacobiSn`,
  `Papers.arxiv_2510_11443.cnPQR_two_eq_jacobiCn`,
  `Papers.arxiv_2510_11443.dnPQR_two_eq_jacobiDn`: compatibility bridges to
  `TauCeti.Real.jacobiSn`, `TauCeti.Real.jacobiCn`, and `TauCeti.Real.jacobiDn` at $p = q = r = 2$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:preparation}` and
  `\label{sec:differential}`, `arXiv:2510.11443`):
  - Incomplete and complete $(p,q,r)$-elliptic integrals:
    `HPQR`, `HPQR_eq_trig_integral`, `bijOn_HPQR`, `KPQR`, `EPQR`, `KPQR_eq_trig_integral`,
    `EPQR_eq_trig_integral`, `KPQR_zero_modulus`, `EPQR_zero_modulus`, `EPQR_one_modulus`,
    `KPQR_two`, `EPQR_two`.
  - Generalized $(p,q,r)$-elliptic functions (`\label{eq:cs}`, Remark 2.1, and Section 3
    $\mathbb{R}$-extensions):
    `snPQR`, `cnPQR`, `dnPQR`, `amPQR`, `abs_cnPQR_rpow_add_abs_snPQR_rpow`,
    `dnPQR_rpow_add_k_rpow_mul_abs_snPQR_rpow`, `amPQR_integral_eq`, `snPQR_eq_sinPQ_amPQR`,
    `cnPQR_eq_cosPQ_amPQR`, `dnPQR_eq_amPQR`, `hasDerivAt_snPQR`, `hasDerivAt_cnPQR_of_mem_Ioo`,
    `hasDerivAt_dnPQR`, `hasDerivAt_cnPQR_rpow_sub_one`, `hasDerivAt_signedPower_cnPQR`,
    `hasDerivAt_dnPQR_rpow_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Private Analysis Helpers -/

private lemma hasDerivAt_of_continuousAt_deriv {F g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hF : Continuous F) (hderiv : ∀ t, 0 < |t - x₀| → |t - x₀| < δ → HasDerivAt F (g t) t)
    (hg : ContinuousAt g x₀) : HasDerivAt F (g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη_pos, fun t ht hdist ↦ ?_⟩
  rw [mem_compl_singleton_iff] at ht; rw [Real.dist_eq] at hdist ⊢
  have hd : |t - x₀| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have he : |t - x₀| < η := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F g hlt hF.continuousOn (fun y hy ↦ hderiv y
      (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne)) (by
        rw [abs_of_neg (sub_neg.mpr hy.2), abs_of_neg (sub_neg.mpr hlt)] at *; linarith [hy.1]))
    rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, ← hs]
    refine hη ?_; rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    rw [abs_of_neg (sub_neg.mpr hlt)] at he; linarith [hc.1]
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope F g hgt hF.continuousOn (fun y hy ↦ hderiv y
      (abs_pos.mpr (sub_ne_zero.mpr hy.1.ne')) (by
        rw [abs_of_pos (sub_pos.mpr hy.1), abs_of_pos (sub_pos.mpr hgt)] at *; linarith [hy.2]))
    rw [slope_def_field, ← hs]
    refine hη ?_; rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    rw [abs_of_pos (sub_pos.mpr hgt)] at he; linarith [hc.2]

private lemma rpow_lt_one_of_mem_Ico {k q : ℝ} (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) : k ^ q < 1 := by
  rcases eq_or_lt_of_le hk.1 with rfl | hpos
  · simp [Real.zero_rpow hq.ne']
  · simpa using Real.rpow_lt_rpow hpos.le hk.2 hq

private lemma one_sub_mul_rpow_pos_of_Icc {k q t : ℝ} (hq : 0 < q) (hk : k ∈ Set.Ico 0 1)
    (ht : t ∈ Set.Icc 0 1) : 0 < 1 - k ^ q * t ^ q := by
  have htq : t ^ q ≤ 1 := by simpa using Real.rpow_le_rpow ht.1 ht.2 hq.le
  have hmul : k ^ q * t ^ q ≤ k ^ q := mul_le_of_le_one_right (Real.rpow_nonneg hk.1 q) htq
  linarith [rpow_lt_one_of_mem_Ico hq hk]

private lemma one_sub_rpow_pos_of_Ioo {q t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Ioo 0 1) :
    0 < 1 - t ^ q := by
  have htq : t ^ q < 1 := by simpa using Real.rpow_lt_rpow ht.1.le ht.2 hq
  linarith

private lemma intervalIntegrable_HPQR_integrand {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hk : k ∈ Set.Ico 0 1) :
    IntervalIntegrable
      (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r)))
      volume 0 1 := by
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p))) volume 0 1 := by
    convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq hb using 1; ext t; ring_nf
  have h2 : ContinuousOn (fun t : ℝ ↦ (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))).rpow_const
      fun t ht ↦ Or.inl (one_sub_mul_rpow_pos_of_Icc hq hk ht).ne'
  exact h1.mul_continuousOn h2

/-! ### 1. Incomplete and Complete $(p,q,r)$-Elliptic Integrals -/

/-- Incomplete $(p,q,r)$-elliptic integral of the first kind
$H_{p,q,r}(x, k) = \int_0^x (1 - t^q)^{-1/p} (1 - k^q t^q)^{-(1 - 1/r)}\,dt$. -/
def HPQR (p q r x k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r))

theorem HPQR_def (p q r x k : ℝ) :
    HPQR p q r x k =
      ∫ t in (0 : ℝ)..x, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r)) := rfl

@[simp, grind =]
theorem HPQR_zero (p q r k : ℝ) : HPQR p q r 0 k = 0 := by simp [HPQR_def]

theorem continuousOn_HPQR {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) :
    ContinuousOn (fun x ↦ HPQR p q r x k) (Set.Icc 0 1) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_HPQR_integrand hp hq (r := r) hk) left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hcont; simpa only [← HPQR_def] using hcont

/-- Derivative of `x ↦ HPQR p q r x k` on `(0, 1)` for `p > 1`, `q > 0`, and `k ∈ [0, 1)`. -/
theorem hasDerivAt_HPQR {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ HPQR p q r t k)
      ((1 - x ^ q) ^ (-(1 / p)) * (1 - k ^ q * x ^ q) ^ (-(1 - 1 / r))) x := by
  have hint := (intervalIntegrable_HPQR_integrand hp hq (r := r) hk).mono_set
    (Set.uIcc_subset_uIcc left_mem_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]; exact Set.Ioo_subset_Icc_self hx))
  have hcontOn : ContinuousOn
      (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r)))
      (Set.Ioo 0 1) :=
    ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le)).rpow_const
      fun t ht ↦ Or.inl (one_sub_rpow_pos_of_Ioo hq ht).ne').mul
    ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))).rpow_const
      fun t ht ↦ Or.inl (one_sub_mul_rpow_pos_of_Icc hq hk (Set.Ioo_subset_Icc_self ht)).ne')
  simpa only [← HPQR_def] using intervalIntegral.integral_hasDerivAt_right hint
    (hcontOn.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hcontOn.continuousAt (Ioo_mem_nhds hx.1 hx.2))

/-- Strict monotonicity of `x ↦ HPQR p q r x k` on `[0, 1]`. -/
theorem strictMonoOn_HPQR {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) :
    StrictMonoOn (fun x ↦ HPQR p q r x k) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_HPQR hp hq hk) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_HPQR hp hq hk hx).deriv]
  exact mul_pos (Real.rpow_pos_of_pos (one_sub_rpow_pos_of_Ioo hq hx) _)
    (Real.rpow_pos_of_pos (one_sub_mul_rpow_pos_of_Icc hq hk (Set.Ioo_subset_Icc_self hx)) _)

/-- Complete $(p,q,r)$-elliptic integral of the first kind
$K_{p,q,r}(k) = \int_0^1 (1 - t^q)^{-1/p} (1 - k^q t^q)^{-(1 - 1/r)}\,dt$. -/
def KPQR (p q r k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r))

theorem KPQR_def (p q r k : ℝ) :
    KPQR p q r k =
      ∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r)) := rfl

theorem HPQR_one (p q r k : ℝ) : HPQR p q r 1 k = KPQR p q r k := rfl

/-- Complete $(p,q,r)$-elliptic integral of the second kind
$E_{p,q,r}(k) = \int_0^1 (1 - k^q t^q)^{1/r} (1 - t^q)^{-1/p}\,dt$. -/
def EPQR (p q r k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - k ^ q * t ^ q) ^ (1 / r) * (1 - t ^ q) ^ (-(1 / p))

theorem EPQR_def (p q r k : ℝ) :
    EPQR p q r k =
      ∫ t in (0 : ℝ)..1, (1 - k ^ q * t ^ q) ^ (1 / r) * (1 - t ^ q) ^ (-(1 / p)) := rfl

/-- Complete two-parameter $(p,q)$-elliptic integral $K_{p,q}(k) = K_{p,q,q}(k)$. -/
def KPQ (p q k : ℝ) : ℝ := KPQR p q q k
theorem KPQ_def (p q k : ℝ) : KPQ p q k = KPQR p q q k := rfl
/-- Complete two-parameter $(p,q)$-elliptic integral $E_{p,q}(k) = E_{p,q,q}(k)$. -/
def EPQ (p q k : ℝ) : ℝ := EPQR p q q k
theorem EPQ_def (p q k : ℝ) : EPQ p q k = EPQR p q q k := rfl
/-- Complete one-parameter $p$-elliptic integral $K_p(k) = K_{p,p,p}(k)$. -/
def KP (p k : ℝ) : ℝ := KPQR p p p k
theorem KP_def (p k : ℝ) : KP p k = KPQR p p p k := rfl
/-- Complete one-parameter $p$-elliptic integral $E_p(k) = E_{p,p,p}(k)$. -/
def EP (p k : ℝ) : ℝ := EPQR p p p k
theorem EP_def (p k : ℝ) : EP p k = EPQR p p p k := rfl

/-- Bijectivity of `x ↦ HPQR p q r x k` from `[0, 1]` onto `[0, KPQR p q r k]`. -/
theorem bijOn_HPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ} (hk : k ∈ Set.Ico 0 1) :
    BijOn (fun x ↦ HPQR p q r x k) (Set.Icc 0 1) (Set.Icc 0 (KPQR p q r k)) := by
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, (strictMonoOn_HPQR hp hq hk).injOn, fun u hu ↦ ?_⟩
  · rw [← HPQR_zero p q r k]
    exact (strictMonoOn_HPQR hp hq hk).monotoneOn (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
  · rw [← HPQR_one p q r k]
    exact (strictMonoOn_HPQR hp hq hk).monotoneOn hx (Set.right_mem_Icc.mpr zero_le_one) hx.2
  · exact intermediate_value_Icc zero_le_one (continuousOn_HPQR hp hq hk)
      (by rwa [HPQR_zero p q r k, HPQR_one p q r k])

/-- Positivity $K_{p,q,r}(k) > 0$ for $p > 1$, $q > 0$, and $k \in [0, 1)$. -/
theorem KPQR_pos {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ} (hk : k ∈ Set.Ico 0 1) :
    0 < KPQR p q r k := by
  rw [← HPQR_zero p q r k, ← HPQR_one p q r k]
  exact strictMonoOn_HPQR hp hq hk
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one

private lemma integral_Icc_subst_sinPQ {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Icc 0 1) (w : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..x, (1 - t ^ q) ^ (-(1 / p)) * w t =
      ∫ θ in (0 : ℝ)..arcsinPQ p q x, w (sinPQ p q θ) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · set a := arcsinPQ p q x
    have ha0 : 0 < a := by
      rw [← arcsinPQ_zero p q]
      exact strictMonoOn_arcsinPQ hp hq ⟨by norm_num, zero_le_one⟩ ⟨by linarith, hx.2⟩ hx0
    have ha_le : a ≤ piPQ p q / 2 := by
      rw [← arcsinPQ_one p q]
      exact (strictMonoOn_arcsinPQ hp hq).monotoneOn ⟨by linarith, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
    have himg : sinPQ p q '' Set.Ioo 0 a = Set.Ioo 0 x := by
      ext t; simp only [mem_image, mem_Ioo]; constructor
      · rintro ⟨θ, ⟨hθ0, hθa⟩, rfl⟩
        refine ⟨sinPQ_pos_of_mem_Ioo hp hq ⟨hθ0, hθa.trans_le ha_le⟩, ?_⟩
        rw [← (strictMonoOn_arcsinPQ hp hq).lt_iff_lt (sinPQ_mem_Icc hp hq θ) ⟨by linarith, hx.2⟩,
          arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [ha0, hθ0], hθa.le.trans ha_le⟩]
        exact hθa
      · rintro ⟨ht0, htx⟩
        have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, htx.le.trans hx.2⟩
        refine ⟨arcsinPQ p q t, ⟨?_, ?_⟩, sinPQ_arcsinPQ hp hq ht_mem⟩
        · rw [← arcsinPQ_zero p q]
          exact strictMonoOn_arcsinPQ hp hq ⟨by norm_num, zero_le_one⟩ ht_mem ht0
        · exact strictMonoOn_arcsinPQ hp hq ht_mem ⟨by linarith, hx.2⟩ htx
    have hinj : Set.InjOn (sinPQ p q) (Set.Ioo 0 a) := fun θ₁ hθ₁ θ₂ hθ₂ h_eq ↦ by
      have h1 := arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [ha0, hθ₁.1], hθ₁.2.le.trans ha_le⟩
      have h2 := arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [ha0, hθ₂.1], hθ₂.2.le.trans ha_le⟩
      rw [← h1, ← h2, h_eq]
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ hθ ↦ (hasDerivAt_sinPQ hp hq ⟨hθ.1, hθ.2.trans_le ha_le⟩).hasDerivWithinAt) hinj
      (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p)) * w t)
    rw [himg] at hch
    rw [intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_of_le ha0.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hch]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hθ_mem : θ ∈ Set.Ioo 0 (piPQ p q / 2) := ⟨hθ.1, hθ.2.trans_le ha_le⟩
    have hsub_pos := one_sub_rpow_pos_of_Ioo hq
      ⟨sinPQ_pos_of_mem_Ioo hp hq hθ_mem, sinPQ_lt_one_of_mem_Ioo hp hq hθ_mem⟩
    simp only [smul_eq_mul, abs_of_pos (cosPQ_pos_of_mem_Ioo hp hq hθ_mem)]
    rw [cosPQ_eq_of_mem_Icc hp hq (Set.Ioo_subset_Icc_self hθ_mem), ← mul_assoc,
      ← Real.rpow_add hsub_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Trigonometric integral representation of $H_{p,q,r}(x, k)$ for $x \in [0, 1]$. -/
theorem HPQR_eq_trig_integral {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hx : x ∈ Set.Icc 0 1) :
    HPQR p q r x k =
      ∫ θ in (0 : ℝ)..arcsinPQ p q x, (1 - k ^ q * (sinPQ p q θ) ^ q) ^ (-(1 - 1 / r)) :=
  integral_Icc_subst_sinPQ hp hq hx _

/-- Trigonometric integral representation of $K_{p,q,r}(k)$ (Eq. `\eqref{eq:kpqr}`). -/
theorem KPQR_eq_trig_integral {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) :
    KPQR p q r k =
      ∫ θ in (0 : ℝ)..(piPQ p q / 2), (1 - k ^ q * (sinPQ p q θ) ^ q) ^ (-(1 - 1 / r)) := by
  rw [← HPQR_one, HPQR_eq_trig_integral hp hq (Set.right_mem_Icc.mpr zero_le_one), arcsinPQ_one]

/-- Trigonometric integral representation of $E_{p,q,r}(k)$ (Eq. `\eqref{eq:epqr}`). -/
theorem EPQR_eq_trig_integral {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) :
    EPQR p q r k =
      ∫ θ in (0 : ℝ)..(piPQ p q / 2), (1 - k ^ q * (sinPQ p q θ) ^ q) ^ (1 / r) := by
  rw [EPQR_def, ← arcsinPQ_one p q]
  simpa only [mul_comm] using integral_Icc_subst_sinPQ hp hq
    (Set.right_mem_Icc.mpr zero_le_one) (fun t : ℝ ↦ (1 - k ^ q * t ^ q) ^ (1 / r))

/-- Positivity $E_{p,q,r}(k) > 0$ for $p > 1$, $q > 0$, $r > 1$, and $k \in [0, 1)$. -/
theorem EPQR_pos {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) :
    0 < EPQR p q r k := by
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p))) volume 0 1 := by
    convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq hb using 1; ext t; ring_nf
  have h2 : ContinuousOn (fun t : ℝ ↦ (1 - k ^ q * t ^ q) ^ (1 / r)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))).rpow_const
      fun _ _ ↦ Or.inr (one_div_nonneg.mpr (zero_lt_one.trans hr).le)
  have hlow_int :
      ∫ t in (0 : ℝ)..1, (1 - k ^ q) ^ (1 / r) * (1 - t ^ q) ^ (-(1 / p)) ≤ EPQR p q r k := by
    refine intervalIntegral.integral_mono_on zero_le_one (h1.const_mul _) (h1.continuousOn_mul h2)
      fun t ht ↦ ?_
    have htq : t ^ q ≤ 1 := by simpa using Real.rpow_le_rpow ht.1 ht.2 hq.le
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr htq) _)
    exact Real.rpow_le_rpow (sub_nonneg.mpr (rpow_lt_one_of_mem_Ico hq hk).le)
      (by nlinarith [Real.rpow_nonneg hk.1 q]) (one_div_nonneg.mpr (zero_lt_one.trans hr).le)
  have hpos_low : 0 < ∫ t in (0 : ℝ)..1, (1 - k ^ q) ^ (1 / r) * (1 - t ^ q) ^ (-(1 / p)) := by
    rw [intervalIntegral.integral_const_mul, ← arcsinPQ_eq_integral_of_nonneg zero_le_one]
    have hpi := piPQ_pos hp hq; rw [piPQ_def] at hpi
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr (rpow_lt_one_of_mem_Ico hq hk)) _)
      (by linarith)
  exact hpos_low.trans_le hlow_int

/-- Zero-modulus value $K_{p,q,r}(0) = \pi_{p,q} / 2$. -/
theorem KPQR_zero_modulus {p q r : ℝ} (hp : 1 < p) (hq : 0 < q) : KPQR p q r 0 = piPQ p q / 2 := by
  rw [KPQR_eq_trig_integral hp hq]; simp [Real.zero_rpow hq.ne']

/-- Zero-modulus value $E_{p,q,r}(0) = \pi_{p,q} / 2$. -/
theorem EPQR_zero_modulus {p q r : ℝ} (hp : 1 < p) (hq : 0 < q) : EPQR p q r 0 = piPQ p q / 2 := by
  rw [EPQR_eq_trig_integral hp hq]; simp [Real.zero_rpow hq.ne']

/-- Unit-modulus value $E_{p,q,r}(1) = \frac{1}{q} B\left(\frac{1}{p^*} + \frac{1}{r},
\frac{1}{q}\right)$. -/
theorem EPQR_one_modulus {p q r : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) :
    EPQR p q r 1 = (1 / q) * ProbabilityTheory.beta (1 / conjExp p + 1 / r) (1 / q) := by
  have hb : 0 < 1 / conjExp p + 1 / r :=
    add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr (zero_lt_one.trans hr))
  have hint :
      ∫ t in (0 : ℝ)..1, (1 - 1 ^ q * t ^ q) ^ (1 / r) * (1 - t ^ q) ^ (-(1 / p)) =
        ∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (1 / conjExp p + 1 / r - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Real.one_rpow, one_mul, ← Real.rpow_add (one_sub_rpow_pos_of_Ioo hq ht)]
    congr 1; linarith [one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hp).ne']
  rw [EPQR_def, hint, TauCeti.integral_one_sub_rpow_rpow hq hb, ProbabilityTheory.beta_comm]
  simp only [one_div]; ring

/-- Classical specialization $K_{2,2,2}(k) = K(k)$. -/
theorem KPQR_two {k : ℝ} : KPQR 2 2 2 k = TauCeti.Real.legendreK k := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [KPQR_eq_trig_integral h2 two_pos, piPQ_self_eq_piP h2, Real.piP_two,
    TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [sinPQ_self_eq_sinP h2, Real.sinP_two]; norm_num

/-- Classical specialization $E_{2,2,2}(k) = E(k)$. -/
theorem EPQR_two {k : ℝ} : EPQR 2 2 2 k = TauCeti.Real.legendreEc k := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [EPQR_eq_trig_integral h2 two_pos, piPQ_self_eq_piP h2, Real.piP_two,
    TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [sinPQ_self_eq_sinP h2, Real.sinP_two]; norm_num

/-! ### 2. Generalized $(p,q,r)$-Elliptic Functions on $\mathbb{R}$ -/

/-- Generalized $(p,q,r)$-elliptic sine $\sn_{p,q,r}(x, k)$, defined on $[0, K_{p,q,r}(k)]$ as the
inverse of $H_{p,q,r}(\cdot, k)$ and extended to $\mathbb{R}$ as a $4K_{p,q,r}(k)$-periodic
odd function. -/
def snPQR (p q r x k : ℝ) : ℝ :=
  let u := periodFold (KPQR p q r k) x
  if u < 0 then -Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1) (-u)
  else Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1) u

/-- Generalized $(p,q,r)$-elliptic cosine $\cn_{p,q,r}(x, k)$, agreeing with
$(1 - \sn_{p,q,r}^q(x, k))^{1/p}$ on $[0, K_{p,q,r}(k)]$ and extended to $\mathbb{R}$ as a
$4K_{p,q,r}(k)$-periodic even function. -/
def cnPQR (p q r x k : ℝ) : ℝ :=
  (if Real.cos (π * x / (2 * KPQR p q r k)) < 0 then -1 else 1) *
    (1 - |snPQR p q r x k| ^ q) ^ (1 / p)

/-- Generalized $(p,q,r)$-elliptic delta $\dn_{p,q,r}(x, k)$, agreeing with
$(1 - k^q \sn_{p,q,r}^q(x, k))^{1/r^*}$ on $[0, K_{p,q,r}(k)]$ and extended to $\mathbb{R}$ as a
$2K_{p,q,r}(k)$-periodic even function. -/
def dnPQR (p q r x k : ℝ) : ℝ := (1 - k ^ q * |snPQR p q r x k| ^ q) ^ (1 / conjExp r)

/-- Generalized $(p,q,r)$-amplitude $\am_{p,q,r}(x, k) = F_{p,q}(\sn_{p,q,r}(x, k))$. -/
def amPQR (p q r x k : ℝ) : ℝ := arcsinPQ p q (snPQR p q r x k)

theorem snPQR_def (p q r x k : ℝ) :
    snPQR p q r x k =
      let u := periodFold (KPQR p q r k) x
      if u < 0 then -Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1) (-u)
      else Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1) u := rfl

theorem cnPQR_def (p q r x k : ℝ) :
    cnPQR p q r x k =
      (if Real.cos (π * x / (2 * KPQR p q r k)) < 0 then -1 else 1) *
        (1 - |snPQR p q r x k| ^ q) ^ (1 / p) := rfl

theorem dnPQR_def (p q r x k : ℝ) :
    dnPQR p q r x k = (1 - k ^ q * |snPQR p q r x k| ^ q) ^ (1 / conjExp r) := rfl

theorem amPQR_def (p q r x k : ℝ) : amPQR p q r x k = arcsinPQ p q (snPQR p q r x k) := rfl

theorem snPQR_eq_of_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    snPQR p q r x k = Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1) x := by
  have hfold := periodFold_of_mem_Icc (KPQR_pos hp hq r hk)
    (⟨by linarith [hx.1, KPQR_pos hp hq r hk], hx.2⟩ : x ∈ Set.Icc (-KPQR p q r k) (KPQR p q r k))
  rw [snPQR_def]; dsimp only
  rw [hfold, ite_eq_right_iff.mpr fun hlt ↦ absurd hx.1 (not_le.mpr hlt)]

theorem HPQR_snPQR_of_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    HPQR p q r (snPQR p q r x k) k = x := by
  rw [snPQR_eq_of_mem_Icc hp hq r hk hx]
  exact Function.invFunOn_eq ((bijOn_HPQR hp hq r hk).surjOn hx)

theorem snPQR_HPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {t k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (ht : t ∈ Set.Icc 0 1) : snPQR p q r (HPQR p q r t k) k = t := by
  have hmem := (bijOn_HPQR hp hq r hk).mapsTo ht
  rw [snPQR_eq_of_mem_Icc hp hq r hk hmem]
  exact (bijOn_HPQR hp hq r hk).injOn
    (Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn hmem)) ht
    (Function.invFunOn_eq ((bijOn_HPQR hp hq r hk).surjOn hmem))

theorem snPQR_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) : snPQR p q r x k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hu := periodFold_mem_Icc (KPQR_pos hp hq r hk) x
  rw [snPQR_def]; dsimp only; split_ifs with hlt
  · have hv := Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn
      (⟨by linarith, by linarith [hu.1]⟩ : -periodFold (KPQR p q r k) x ∈ Set.Icc 0 (KPQR p q r k)))
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  · have hv := Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn
      (⟨not_lt.mp hlt, hu.2⟩ : periodFold (KPQR p q r k) x ∈ Set.Icc 0 (KPQR p q r k)))
    exact ⟨by linarith [hv.1], hv.2⟩

theorem snPQR_nonneg_of_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) : 0 ≤ snPQR p q r x k := by
  rw [snPQR_eq_of_mem_Icc hp hq r hk hx]
  exact (Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn hx)).1

@[simp]
theorem snPQR_zero {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r k : ℝ) (hk : k ∈ Set.Ico 0 1) :
    snPQR p q r 0 k = 0 := by
  simpa using snPQR_HPQR hp hq r hk (Set.left_mem_Icc.mpr zero_le_one)

theorem snPQR_KPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r k : ℝ) (hk : k ∈ Set.Ico 0 1) :
    snPQR p q r (KPQR p q r k) k = 1 := by
  rw [← HPQR_one p q r k]; exact snPQR_HPQR hp hq r hk (Set.right_mem_Icc.mpr zero_le_one)

theorem snPQR_pos_of_mem_Ioo {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) : 0 < snPQR p q r x k := by
  refine (snPQR_nonneg_of_mem_Icc hp hq r hk (Set.Ioo_subset_Icc_self hx)).lt_of_ne' fun h0 ↦ ?_
  have h := HPQR_snPQR_of_mem_Icc hp hq r hk (Set.Ioo_subset_Icc_self hx)
  rw [h0, HPQR_zero] at h; linarith [hx.1]

theorem snPQR_lt_one_of_mem_Ioo {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) : snPQR p q r x k < 1 := by
  refine (snPQR_mem_Icc hp hq r hk x).2.lt_of_ne fun h1 ↦ ?_
  have h := HPQR_snPQR_of_mem_Icc hp hq r hk (Set.Ioo_subset_Icc_self hx)
  rw [h1, HPQR_one] at h; linarith [hx.2]

theorem cnPQR_eq_of_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    cnPQR p q r x k = (1 - (snPQR p q r x k) ^ q) ^ (1 / p) := by
  have hK : 0 < KPQR p q r k := KPQR_pos hp hq r hk
  rw [cnPQR_def, abs_of_nonneg (snPQR_nonneg_of_mem_Icc hp hq r hk hx)]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hcos : Real.cos (π * KPQR p q r k / (2 * KPQR p q r k)) = 0 := by
      rw [show π * KPQR p q r k / (2 * KPQR p q r k) = π / 2 by field_simp [hK.ne'],
        Real.cos_pi_div_two]
    split_ifs with hlt_cos <;> [linarith; exact one_mul _]
  · have hnonneg : 0 ≤ π * x / (2 * KPQR p q r k) := by positivity [hx.1]
    have hlt_arg : π * x / (2 * KPQR p q r k) < π / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
    have hcos : 0 < Real.cos (π * x / (2 * KPQR p q r k)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt_arg⟩
    split_ifs with hlt_cos <;> [linarith; exact one_mul _]

theorem dnPQR_eq_of_mem_Icc {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    dnPQR p q r x k = (1 - k ^ q * (snPQR p q r x k) ^ q) ^ (1 - 1 / r) := by
  rw [dnPQR_def, abs_of_nonneg (snPQR_nonneg_of_mem_Icc hp hq r hk hx),
    one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hr).ne']

@[simp]
theorem cnPQR_zero {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r k : ℝ) (hk : k ∈ Set.Ico 0 1) :
    cnPQR p q r 0 k = 1 := by
  rw [cnPQR_eq_of_mem_Icc hp hq r hk ⟨le_rfl, (KPQR_pos hp hq r hk).le⟩, snPQR_zero hp hq r k hk]
  simp [Real.zero_rpow hq.ne']

theorem cnPQR_KPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r k : ℝ) (hk : k ∈ Set.Ico 0 1) :
    cnPQR p q r (KPQR p q r k) k = 0 := by
  rw [cnPQR_eq_of_mem_Icc hp hq r hk ⟨(KPQR_pos hp hq r hk).le, le_rfl⟩, snPQR_KPQR hp hq r k hk]
  simp only [Real.one_rpow, sub_self, one_div]
  exact Real.zero_rpow (inv_ne_zero (zero_lt_one.trans hp).ne')

@[simp]
theorem dnPQR_zero {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) :
    dnPQR p q r 0 k = 1 := by
  rw [dnPQR_eq_of_mem_Icc hp hq hr hk ⟨le_rfl, (KPQR_pos hp hq r hk).le⟩, snPQR_zero hp hq r k hk]
  simp [Real.zero_rpow hq.ne']

theorem dnPQR_KPQR {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) :
    dnPQR p q r (KPQR p q r k) k = (1 - k ^ q) ^ (1 - 1 / r) := by
  rw [dnPQR_eq_of_mem_Icc hp hq hr hk ⟨(KPQR_pos hp hq r hk).le, le_rfl⟩,
    snPQR_KPQR hp hq r k hk, Real.one_rpow, mul_one]

theorem cnPQR_nonneg_of_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) : 0 ≤ cnPQR p q r x k := by
  rw [cnPQR_eq_of_mem_Icc hp hq r hk hx]
  refine Real.rpow_nonneg (sub_nonneg.mpr ?_) _
  simpa using Real.rpow_le_rpow (snPQR_nonneg_of_mem_Icc hp hq r hk hx)
    (snPQR_mem_Icc hp hq r hk x).2 hq.le

theorem cnPQR_pos_of_mem_Ioo {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) : 0 < cnPQR p q r x k := by
  rw [cnPQR_eq_of_mem_Icc hp hq r hk (Set.Ioo_subset_Icc_self hx)]
  exact Real.rpow_pos_of_pos (one_sub_rpow_pos_of_Ioo hq
    ⟨snPQR_pos_of_mem_Ioo hp hq r hk hx, snPQR_lt_one_of_mem_Ioo hp hq r hk hx⟩) _

theorem dnPQR_pos {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ} (hk : k ∈ Set.Ico 0 1)
    (x : ℝ) : 0 < dnPQR p q r x k := by
  rw [dnPQR_def]
  exact Real.rpow_pos_of_pos (one_sub_mul_rpow_pos_of_Icc hq hk
    ⟨abs_nonneg _, abs_le.mpr (snPQR_mem_Icc hp hq r hk x)⟩) _

/-! ### 3. Symmetries and Periodicities on $\mathbb{R}$ -/

private lemma snPQR_of_periodFold_neg {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) {x y : ℝ}
    (hfold : periodFold (KPQR p q r k) y = -periodFold (KPQR p q r k) x) :
    snPQR p q r y k = -snPQR p q r x k := by
  have h0 : Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1) 0 = 0 := by
    rw [← snPQR_eq_of_mem_Icc hp hq r hk ⟨le_rfl, (KPQR_pos hp hq r hk).le⟩,
      snPQR_zero hp hq r k hk]
  rw [snPQR_def, snPQR_def]; dsimp only; rw [hfold]
  split_ifs with h1 h2
  · linarith
  · rw [neg_neg]
  · rw [neg_neg]
  · have heq : periodFold (KPQR p q r k) x = 0 := by linarith
    simp [heq, h0]

/-- Odd symmetry $\sn_{p,q,r}(-x, k) = -\sn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem snPQR_neg {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ} (hk : k ∈ Set.Ico 0 1)
    (x : ℝ) : snPQR p q r (-x) k = -snPQR p q r x k :=
  snPQR_of_periodFold_neg hp hq r hk (periodFold_neg _ x)

/-- Half-period antiperiodicity $\sn_{p,q,r}(x + 2 K_{p,q,r}(k), k) = -\sn_{p,q,r}(x, k)$ on
$\mathbb{R}$. -/
theorem snPQR_add_two_mul_KPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    snPQR p q r (x + 2 * KPQR p q r k) k = -snPQR p q r x k :=
  snPQR_of_periodFold_neg hp hq r hk (periodFold_add_two_mul (KPQR_pos hp hq r hk) x)

/-- Full-periodicity $\sn_{p,q,r}(x + 4 K_{p,q,r}(k), k) = \sn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem snPQR_add_four_mul_KPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    snPQR p q r (x + 4 * KPQR p q r k) k = snPQR p q r x k := by
  rw [show x + 4 * KPQR p q r k = (x + 2 * KPQR p q r k) + 2 * KPQR p q r k by ring,
    snPQR_add_two_mul_KPQR hp hq r hk, snPQR_add_two_mul_KPQR hp hq r hk, neg_neg]

/-- Even symmetry $\cn_{p,q,r}(-x, k) = \cn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem cnPQR_neg {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ} (hk : k ∈ Set.Ico 0 1)
    (x : ℝ) : cnPQR p q r (-x) k = cnPQR p q r x k := by
  rw [cnPQR_def, cnPQR_def, snPQR_neg hp hq r hk, abs_neg,
    show π * (-x) / (2 * KPQR p q r k) = -(π * x / (2 * KPQR p q r k)) by ring, Real.cos_neg]

/-- Half-period antiperiodicity $\cn_{p,q,r}(x + 2 K_{p,q,r}(k), k) = -\cn_{p,q,r}(x, k)$ on
$\mathbb{R}$. -/
theorem cnPQR_add_two_mul_KPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    cnPQR p q r (x + 2 * KPQR p q r k) k = -cnPQR p q r x k := by
  have hK : 0 < KPQR p q r k := KPQR_pos hp hq r hk
  rw [cnPQR_def, cnPQR_def, snPQR_add_two_mul_KPQR hp hq r hk, abs_neg,
    show π * (x + 2 * KPQR p q r k) / (2 * KPQR p q r k) =
      π * x / (2 * KPQR p q r k) + π by field_simp [hK.ne'], Real.cos_add_pi]
  rcases lt_trichotomy (Real.cos (π * x / (2 * KPQR p q r k))) 0 with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (neg_pos.mpr hlt) (not_lt.mpr h.le),
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; ring
  · obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp heq
    have hx : x = (2 * (m : ℝ) + 1) * KPQR p q r k := by
      have h1 : π * x = (2 * (m : ℝ) + 1) * π * KPQR p q r k := by
        calc π * x = (π * x / (2 * KPQR p q r k)) * (2 * KPQR p q r k) := by field_simp [hK.ne']
          _ = ((2 * (m : ℝ) + 1) * π / 2) * (2 * KPQR p q r k) := by rw [hm]
          _ = (2 * (m : ℝ) + 1) * π * KPQR p q r k := by ring
      exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have habs_fold : |periodFold (KPQR p q r k) x| = KPQR p q r k := by
      rw [hx]
      have hnat : ∀ n : ℕ,
          |periodFold (KPQR p q r k) ((2 * (n : ℝ) + 1) * KPQR p q r k)| = KPQR p q r k := by
        intro n; induction n with
        | zero => simp [periodFold_of_mem_Icc hK ⟨by linarith, le_rfl⟩, abs_of_pos hK]
        | succ n ih =>
          rw [show (2 * ((n + 1 : ℕ) : ℝ) + 1) * KPQR p q r k =
              (2 * (n : ℝ) + 1) * KPQR p q r k + 2 * KPQR p q r k by push_cast; ring,
            periodFold_add_two_mul hK, abs_neg, ih]
      rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
      · exact hnat n
      · cases n with
        | zero => simp [periodFold_of_mem_Icc hK ⟨by linarith, le_rfl⟩, abs_of_pos hK]
        | succ n =>
          rw [show (2 * ((-(n + 1 : ℕ) : ℤ) : ℝ) + 1) * KPQR p q r k =
              -((2 * (n : ℝ) + 1) * KPQR p q r k) by push_cast; ring,
            periodFold_neg, abs_neg]
          exact hnat n
    have habs_sn : |snPQR p q r x k| = 1 := by
      rw [snPQR_def]; dsimp only; split_ifs with hlt
      · rw [abs_neg, abs_of_nonneg (Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn
          ⟨by linarith, by linarith [(periodFold_mem_Icc hK x).1]⟩)).1]
        have hneg : -periodFold (KPQR p q r k) x = KPQR p q r k := by
          rwa [abs_of_neg hlt] at habs_fold
        rw [hneg, ← snPQR_eq_of_mem_Icc hp hq r hk ⟨hK.le, le_rfl⟩, snPQR_KPQR hp hq r k hk]
      · rw [abs_of_nonneg (Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn
          ⟨not_lt.mp hlt, (periodFold_mem_Icc hK x).2⟩)).1]
        have hpos : periodFold (KPQR p q r k) x = KPQR p q r k := by
          rwa [abs_of_nonneg (not_lt.mp hlt)] at habs_fold
        rw [hpos, ← snPQR_eq_of_mem_Icc hp hq r hk ⟨hK.le, le_rfl⟩, snPQR_KPQR hp hq r k hk]
    simp only [habs_sn, Real.one_rpow, sub_self,
      Real.zero_rpow (one_div_pos.mpr (zero_lt_one.trans hp)).ne', mul_zero, neg_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (neg_lt_zero.mpr hgt) h,
      ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h.le)]; ring

/-- Full-periodicity $\cn_{p,q,r}(x + 4 K_{p,q,r}(k), k) = \cn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem cnPQR_add_four_mul_KPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    cnPQR p q r (x + 4 * KPQR p q r k) k = cnPQR p q r x k := by
  rw [show x + 4 * KPQR p q r k = (x + 2 * KPQR p q r k) + 2 * KPQR p q r k by ring,
    cnPQR_add_two_mul_KPQR hp hq r hk, cnPQR_add_two_mul_KPQR hp hq r hk, neg_neg]

/-- Even symmetry $\dn_{p,q,r}(-x, k) = \dn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem dnPQR_neg {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ} (hk : k ∈ Set.Ico 0 1)
    (x : ℝ) : dnPQR p q r (-x) k = dnPQR p q r x k := by
  rw [dnPQR_def, dnPQR_def, snPQR_neg hp hq r hk, abs_neg]

/-- Periodicity $\dn_{p,q,r}(x + 2 K_{p,q,r}(k), k) = \dn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem dnPQR_add_two_mul_KPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    dnPQR p q r (x + 2 * KPQR p q r k) k = dnPQR p q r x k := by
  rw [dnPQR_def, dnPQR_def, snPQR_add_two_mul_KPQR hp hq r hk, abs_neg]

/-! ### 4. Zero-Modulus Specializations, Pythagorean Identities, and Amplitude -/

theorem snPQR_zero_modulus {p q r : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    snPQR p q r x 0 = sinPQ p q x := by
  have hk0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hK : KPQR p q r 0 = piPQ p q / 2 := KPQR_zero_modulus hp hq
  have hH_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, HPQR p q r t 0 = arcsinPQ p q t := fun t ht ↦ by
    rw [HPQR_def, arcsinPQ_eq_integral_of_nonneg ht.1]; simp [Real.zero_rpow hq.ne']
  have hu_mem := periodFold_mem_Icc (half_pos (piPQ_pos hp hq)) x
  have h1 : arcsinPQ p q (sinPQ p q x) = periodFold (piPQ p q / 2) x :=
    Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn hu_mem)
  have h2 : arcsinPQ p q (snPQR p q r x 0) = periodFold (piPQ p q / 2) x := by
    rw [snPQR_def]; dsimp only; rw [hK]; split_ifs with hlt
    · have hmem : -periodFold (piPQ p q / 2) x ∈ Set.Icc 0 (KPQR p q r 0) := by
        rw [hK]; exact ⟨by linarith, by linarith [hu_mem.1]⟩
      have hv := Function.invFunOn_mem ((bijOn_HPQR hp hq r hk0).surjOn hmem)
      rw [arcsinPQ_neg, ← hH_eq _ hv,
        Function.invFunOn_eq ((bijOn_HPQR hp hq r hk0).surjOn hmem), neg_neg]
    · have hmem : periodFold (piPQ p q / 2) x ∈ Set.Icc 0 (KPQR p q r 0) := by
        rw [hK]; exact ⟨not_lt.mp hlt, hu_mem.2⟩
      have hv := Function.invFunOn_mem ((bijOn_HPQR hp hq r hk0).surjOn hmem)
      rw [← hH_eq _ hv, Function.invFunOn_eq ((bijOn_HPQR hp hq r hk0).surjOn hmem)]
  exact (strictMonoOn_arcsinPQ hp hq).injOn
    (snPQR_mem_Icc hp hq r hk0 x) (sinPQ_mem_Icc hp hq x) (h2.trans h1.symm)

theorem cnPQR_zero_modulus {p q r : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    cnPQR p q r x 0 = cosPQ p q x := by
  change (if Real.cos (π * x / (2 * KPQR p q r 0)) < 0 then -1 else 1) *
      (1 - |snPQR p q r x 0| ^ q) ^ (1 / p) =
    (if Real.cos (π * x / piPQ p q) < 0 then -1 else 1) * (1 - |sinPQ p q x| ^ q) ^ (1 / p)
  rw [KPQR_zero_modulus hp hq, snPQR_zero_modulus hp hq x,
    show 2 * (piPQ p q / 2) = piPQ p q by ring]

theorem dnPQR_zero_modulus {q : ℝ} (hq : 0 < q) (p r x : ℝ) : dnPQR p q r x 0 = 1 := by
  rw [dnPQR_def]; simp [Real.zero_rpow hq.ne']

/-- Global generalized Pythagorean identity $|\cn_{p,q,r}(x, k)|^p + |\sn_{p,q,r}(x, k)|^q = 1$ on
$\mathbb{R}$. -/
theorem abs_cnPQR_rpow_add_abs_snPQR_rpow {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) : |cnPQR p q r x k| ^ p + |snPQR p q r x k| ^ q = 1 := by
  have hle : |snPQR p q r x k| ^ q ≤ 1 := by
    simpa using Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr (snPQR_mem_Icc hp hq r hk x)) hq.le
  have hsub : 0 ≤ 1 - |snPQR p q r x k| ^ q := sub_nonneg.mpr hle
  rw [cnPQR_def, abs_mul, abs_ite, abs_neg, abs_one, ite_self, one_mul,
    abs_of_nonneg (Real.rpow_nonneg hsub _), ← Real.rpow_mul hsub,
    one_div_mul_cancel (zero_lt_one.trans hp).ne', Real.rpow_one]
  ring

/-- Principal-interval Pythagorean identity $\cn_{p,q,r}^p(x, k) + \sn_{p,q,r}^q(x, k) = 1$ on
$[0, K_{p,q,r}(k)]$ (Eq. `\eqref{eq:cs}`). -/
theorem cnPQR_rpow_add_snPQR_rpow {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    (cnPQR p q r x k) ^ p + (snPQR p q r x k) ^ q = 1 := by
  have h := abs_cnPQR_rpow_add_abs_snPQR_rpow hp hq r hk x
  rwa [abs_of_nonneg (cnPQR_nonneg_of_mem_Icc hp hq r hk hx),
    abs_of_nonneg (snPQR_nonneg_of_mem_Icc hp hq r hk hx)] at h

/-- Global generalized delta-sine identity $\dn_{p,q,r}^{r^*}(x, k) + k^q |\sn_{p,q,r}(x, k)|^q = 1$
on $\mathbb{R}$. -/
theorem dnPQR_rpow_add_k_rpow_mul_abs_snPQR_rpow {p q r : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hr : 1 < r) {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    (dnPQR p q r x k) ^ conjExp r + k ^ q * |snPQR p q r x k| ^ q = 1 := by
  have hsub := (one_sub_mul_rpow_pos_of_Icc hq hk
    ⟨abs_nonneg _, abs_le.mpr (snPQR_mem_Icc hp hq r hk x)⟩).le
  rw [dnPQR_def, ← Real.rpow_mul hsub, one_div_mul_cancel (conjExp_pos hr).ne', Real.rpow_one]
  ring

/-- Principal-interval delta-sine identity $\dn_{p,q,r}^{r^*}(x, k) + k^q \sn_{p,q,r}^q(x, k) = 1$
on $[0, K_{p,q,r}(k)]$ (Eq. `\eqref{eq:ds}`). -/
theorem dnPQR_rpow_add_k_rpow_mul_snPQR_rpow {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hr : 1 < r) (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    (dnPQR p q r x k) ^ conjExp r + k ^ q * (snPQR p q r x k) ^ q = 1 := by
  have h := dnPQR_rpow_add_k_rpow_mul_abs_snPQR_rpow hp hq hr hk x
  rwa [abs_of_nonneg (snPQR_nonneg_of_mem_Icc hp hq r hk hx)] at h

/-- Remark 2.1 integral defining property of $\am_{p,q,r}(x, k)$ on $[0, K_{p,q,r}(k)]$. -/
theorem amPQR_integral_eq {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    ∫ θ in (0 : ℝ)..amPQR p q r x k, (1 - k ^ q * (sinPQ p q θ) ^ q) ^ (-(1 - 1 / r)) = x := by
  have hy : snPQR p q r x k ∈ Set.Icc 0 1 :=
    ⟨snPQR_nonneg_of_mem_Icc hp hq r hk hx, (snPQR_mem_Icc hp hq r hk x).2⟩
  rw [amPQR_def, ← HPQR_eq_trig_integral hp hq hy, HPQR_snPQR_of_mem_Icc hp hq r hk hx]

/-- Remark 2.1: $\sn_{p,q,r}(x, k) = \sin_{p,q}(\am_{p,q,r}(x, k))$ on $\mathbb{R}$. -/
theorem snPQR_eq_sinPQ_amPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (x : ℝ) : snPQR p q r x k = sinPQ p q (amPQR p q r x k) := by
  rw [amPQR_def, sinPQ_arcsinPQ hp hq (snPQR_mem_Icc hp hq r hk x)]

/-- Remark 2.1: $\cn_{p,q,r}(x, k) = \cos_{p,q}(\am_{p,q,r}(x, k))$ on $[0, K_{p,q,r}(k)]$. -/
theorem cnPQR_eq_cosPQ_amPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {x k : ℝ}
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    cnPQR p q r x k = cosPQ p q (amPQR p q r x k) := by
  have hy0 := snPQR_nonneg_of_mem_Icc hp hq r hk hx
  have hy1 := (snPQR_mem_Icc hp hq r hk x).2
  have ham : amPQR p q r x k ∈ Set.Icc 0 (piPQ p q / 2) := by
    rw [amPQR_def]; refine ⟨?_, ?_⟩
    · rw [← arcsinPQ_zero p q]
      exact (strictMonoOn_arcsinPQ hp hq).monotoneOn ⟨by norm_num, zero_le_one⟩
        ⟨by linarith, hy1⟩ hy0
    · rw [← arcsinPQ_one p q]
      exact (strictMonoOn_arcsinPQ hp hq).monotoneOn ⟨by linarith, hy1⟩ ⟨by norm_num, le_rfl⟩ hy1
  rw [cosPQ_eq_of_mem_Icc hp hq ham, ← snPQR_eq_sinPQ_amPQR hp hq r hk x,
    cnPQR_eq_of_mem_Icc hp hq r hk hx]

/-- Remark 2.1: $\dn_{p,q,r}(x, k) = (1 - k^q \sin_{p,q}^q(\am_{p,q,r}(x, k)))^{1/r^*}$ on
$[0, K_{p,q,r}(k)]$. -/
theorem dnPQR_eq_amPQR {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc 0 (KPQR p q r k)) :
    dnPQR p q r x k = (1 - k ^ q * (sinPQ p q (amPQR p q r x k)) ^ q) ^ (1 / conjExp r) := by
  rw [dnPQR_eq_of_mem_Icc hp hq hr hk hx, ← snPQR_eq_sinPQ_amPQR hp hq r hk x,
    one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hr).ne']

/-! ### 5. Continuity and Derivative Identities -/

private def HPQROrderIso {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) : Set.Icc (0 : ℝ) 1 ≃o Set.Icc 0 (KPQR p q r k) where
  toFun t := ⟨HPQR p q r t.1 k, (bijOn_HPQR hp hq r hk).mapsTo t.2⟩
  invFun u := ⟨Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1) u.1,
    Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn u.2)⟩
  left_inv t := Subtype.ext <| (bijOn_HPQR hp hq r hk).injOn
    (Function.invFunOn_mem ((bijOn_HPQR hp hq r hk).surjOn
      ((bijOn_HPQR hp hq r hk).mapsTo t.2)))
    t.2 (Function.invFunOn_eq ((bijOn_HPQR hp hq r hk).surjOn
      ((bijOn_HPQR hp hq r hk).mapsTo t.2)))
  right_inv u := Subtype.ext <| Function.invFunOn_eq ((bijOn_HPQR hp hq r hk).surjOn u.2)
  map_rel_iff' {t₁ t₂} := (strictMonoOn_HPQR hp hq hk).le_iff_le t₁.2 t₂.2

theorem continuous_snPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) : Continuous (fun x ↦ snPQR p q r x k) := by
  have hK : 0 < KPQR p q r k := KPQR_pos hp hq r hk
  have hinv_cont : ContinuousOn (Function.invFunOn (fun t ↦ HPQR p q r t k) (Set.Icc 0 1))
      (Set.Icc 0 (KPQR p q r k)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (HPQROrderIso hp hq r hk).toHomeomorph.symm.continuous
  have hpos_cont : ContinuousOn (fun x ↦ snPQR p q r x k) (Set.Icc 0 (KPQR p q r k)) :=
    hinv_cont.congr fun x hx ↦ snPQR_eq_of_mem_Icc hp hq r hk hx
  have hneg_cont : ContinuousOn (fun x ↦ snPQR p q r x k) (Set.Icc (-(KPQR p q r k)) 0) :=
    ((hpos_cont.comp continuous_neg.continuousOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).neg).congr
      fun x _ ↦ by simp [snPQR_neg hp hq r hk]
  have hIcc_cont : ContinuousOn (fun x ↦ snPQR p q r x k)
      (Set.Icc (-(KPQR p q r k)) (KPQR p q r k)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by linarith) hK.le]
    exact hneg_cont.union_of_isClosed hpos_cont isClosed_Icc isClosed_Icc
  have hfold : Continuous (periodFold (KPQR p q r k)) := by
    change Continuous (fun x ↦
      (KPQR p q r k / (π / 2)) * Real.arcsin (Real.sin ((π / 2) * x / KPQR p q r k)))
    fun_prop
  refine (hIcc_cont.comp_continuous hfold (periodFold_mem_Icc hK)).congr fun x ↦ ?_
  dsimp only [Function.comp_apply]; have hu := periodFold_mem_Icc hK x
  rw [snPQR_def, snPQR_def]; dsimp only; rw [periodFold_of_mem_Icc hK hu]

theorem continuous_dnPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) : Continuous (fun x ↦ dnPQR p q r x k) :=
  (continuous_const.sub (continuous_const.mul
    ((continuous_snPQR hp hq r hk).abs.rpow_const fun _ ↦ Or.inr hq.le))).rpow_const
    fun x ↦ Or.inl (one_sub_mul_rpow_pos_of_Icc hq hk
      ⟨abs_nonneg _, abs_le.mpr (snPQR_mem_Icc hp hq r hk x)⟩).ne'

private lemma periodic_int_of_periodic {f : ℝ → ℝ} {T : ℝ} (hper : ∀ y, f (y + T) = f y)
    (n : ℤ) (y : ℝ) : f (y + (n : ℝ) * T) = f y := by
  have hnat : ∀ (m : ℕ) (z : ℝ), f (z + (m : ℝ) * T) = f z := fun m ↦ by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [show z + ((m + 1 : ℕ) : ℝ) * T = (z + (m : ℝ) * T) + T by push_cast; ring, hper, ih]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m y
  · push_cast; have h := hnat m (y + -(m : ℝ) * T)
    rw [show y + -(m : ℝ) * T + (m : ℝ) * T = y by ring] at h; exact h.symm

private lemma continuous_of_periodic {f : ℝ → ℝ} {a T : ℝ} (hT : 0 < T)
    (hper : ∀ y, f (y + T) = f y) (hcont : ContinuousOn f (Set.Icc a (a + T))) : Continuous f := by
  have hsubT : Continuous (fun y : ℝ ↦ y - T) := by fun_prop
  have hcont2 : ContinuousOn f (Set.Icc (a + T) (a + 2 * T)) :=
    (hcont.comp hsubT.continuousOn fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩).congr
      fun y _ ↦ by
        dsimp only [Function.comp_apply]; have h := hper (y - T); rwa [sub_add_cancel] at h
  have hcont_all : ContinuousOn f (Set.Icc a (a + 2 * T)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by linarith : a ≤ a + T) (by linarith : a + T ≤ a + 2 * T)]
    exact hcont.union_of_isClosed hcont2 isClosed_Icc isClosed_Icc
  rw [continuous_iff_continuousAt]; intro x
  set m : ℤ := ⌊(x - a) / T⌋
  have hm_lo : a ≤ x - (m : ℝ) * T := by
    have h := Int.floor_le ((x - a) / T); rw [le_div_iff₀ hT] at h; linarith
  have hm_hi : x - (m : ℝ) * T < a + T := by
    have h := Int.lt_floor_add_one ((x - a) / T); rw [div_lt_iff₀ hT] at h; linarith
  set j : ℤ := if x - (m : ℝ) * T = a then m - 1 else m
  have hj_mem : x - (j : ℝ) * T ∈ Set.Ioo a (a + 2 * T) := by
    dsimp [j]; split_ifs with heq
    · push_cast; exact ⟨by linarith, by linarith⟩
    · exact ⟨lt_of_le_of_ne hm_lo (Ne.symm heq), by linarith⟩
  refine (ContinuousAt.comp (g := f) (f := fun y : ℝ ↦ y - (j : ℝ) * T)
    (hcont_all.continuousAt (Icc_mem_nhds hj_mem.1 hj_mem.2)) (by fun_prop)).congr
    (Eventually.of_forall fun y ↦ ?_)
  have h := periodic_int_of_periodic hper j (y - (j : ℝ) * T)
  rw [sub_add_cancel] at h; exact h.symm

theorem continuous_cnPQR {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (r : ℝ) {k : ℝ}
    (hk : k ∈ Set.Ico 0 1) : Continuous (fun x ↦ cnPQR p q r x k) := by
  have hK : 0 < KPQR p q r k := KPQR_pos hp hq r hk
  have hpos_cont : ContinuousOn (fun x ↦ cnPQR p q r x k) (Set.Icc 0 (KPQR p q r k)) :=
    ((continuousOn_const.sub ((continuous_snPQR hp hq r hk).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hq.le)).rpow_const
      fun _ _ ↦ Or.inr (one_div_nonneg.mpr (zero_lt_one.trans hp).le)).congr
      fun x hx ↦ cnPQR_eq_of_mem_Icc hp hq r hk hx
  have hneg_cont : ContinuousOn (fun x ↦ cnPQR p q r x k) (Set.Icc (-(KPQR p q r k)) 0) :=
    (hpos_cont.comp continuous_neg.continuousOn
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).congr
      fun x _ ↦ (cnPQR_neg hp hq r hk x).symm
  have h2K : ContinuousOn (fun x ↦ cnPQR p q r x k)
      (Set.Icc (-(KPQR p q r k)) (KPQR p q r k)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (by linarith) hK.le]
    exact hneg_cont.union_of_isClosed hpos_cont isClosed_Icc isClosed_Icc
  have h4K : ContinuousOn (fun x ↦ cnPQR p q r x k)
      (Set.Icc (-(KPQR p q r k)) (-(KPQR p q r k) + 4 * KPQR p q r k)) := by
    have hsub2K : Continuous (fun x : ℝ ↦ x - 2 * KPQR p q r k) := by fun_prop
    have hshift : ContinuousOn (fun x ↦ cnPQR p q r x k)
        (Set.Icc (KPQR p q r k) (3 * KPQR p q r k)) :=
      ((h2K.comp hsub2K.continuousOn fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩).neg).congr
        fun x _ ↦ by
          dsimp only [Function.comp_apply, Pi.neg_apply]
          have h := cnPQR_add_two_mul_KPQR hp hq r hk (x - 2 * KPQR p q r k)
          rw [sub_add_cancel] at h; linarith
    have h3K : ContinuousOn (fun x ↦ cnPQR p q r x k)
        (Set.Icc (-(KPQR p q r k)) (3 * KPQR p q r k)) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by linarith : -(KPQR p q r k) ≤ KPQR p q r k)
        (by linarith : KPQR p q r k ≤ 3 * KPQR p q r k)]
      exact h2K.union_of_isClosed hshift isClosed_Icc isClosed_Icc
    convert h3K using 2; ring
  exact continuous_of_periodic (by positivity : 0 < 4 * KPQR p q r k)
    (cnPQR_add_four_mul_KPQR hp hq r hk) h4K

/-- Derivative $(\sn_{p,q,r}(x, k))' = \cn_{p,q,r}(x, k) \dn_{p,q,r}(x, k)$ on
$(0, K_{p,q,r}(k))$ (Eq. `\eqref{eq:sn'}`). -/
theorem hasDerivAt_snPQR_of_mem_Ioo {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ snPQR p q r t k) (cnPQR p q r x k * dnPQR p q r x k) x := by
  set y := snPQR p q r x k
  have hy0 := snPQR_pos_of_mem_Ioo hp hq r hk hx
  have hy1 := snPQR_lt_one_of_mem_Ioo hp hq r hk hx
  have hsub1 := one_sub_rpow_pos_of_Ioo hq ⟨hy0, hy1⟩
  have hsub2 := one_sub_mul_rpow_pos_of_Icc hq hk ⟨hy0.le, hy1.le⟩
  have hd_ne : ((1 - y ^ q) ^ (-(1 / p)) * (1 - k ^ q * y ^ q) ^ (-(1 - 1 / r))) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hsub1 _).ne' (Real.rpow_pos_of_pos hsub2 _).ne'
  have hfg : ∀ᶠ z in 𝓝 x, HPQR p q r (snPQR p q r z k) k = z := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
    exact HPQR_snPQR_of_mem_Icc hp hq r hk hz
  refine ((hasDerivAt_HPQR hp hq hk ⟨hy0, hy1⟩).of_local_left_inverse
    (continuous_snPQR hp hq r hk).continuousAt hd_ne hfg).congr_deriv ?_
  rw [cnPQR_eq_of_mem_Icc hp hq r hk (Set.Ioo_subset_Icc_self hx),
    dnPQR_eq_of_mem_Icc hp hq hr hk (Set.Ioo_subset_Icc_self hx),
    mul_inv, Real.rpow_neg hsub1.le, inv_inv, Real.rpow_neg hsub2.le, inv_inv]

private lemma hasDerivAt_one_sub_mul_snPQR_rpow {p q r c α x k : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hr : 1 < r) (hk : k ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) (hsub_pos : 0 < 1 - c * (snPQR p q r x k) ^ q)
    (hα : 0 < α) :
    HasDerivAt (fun t ↦ (1 - c * (snPQR p q r t k) ^ q) ^ (1 / α))
      (-(q / α) * c * (snPQR p q r x k) ^ (q - 1) * cnPQR p q r x k * dnPQR p q r x k *
        ((1 - c * (snPQR p q r x k) ^ q) ^ (1 / α)) ^ (1 - α)) x := by
  refine (((((hasDerivAt_snPQR_of_mem_Ioo hp hq hr hk hx).rpow_const (p := q)
    (Or.inl (snPQR_pos_of_mem_Ioo hp hq r hk hx).ne')).const_mul c).const_sub 1).rpow_const
    (p := 1 / α) (Or.inl hsub_pos.ne')).congr_deriv ?_
  set b := 1 - c * (snPQR p q r x k) ^ q
  rw [show b ^ (1 / α - 1) = (b ^ (1 / α)) ^ (1 - α) by
    rw [← Real.rpow_mul hsub_pos.le]; congr 1; field_simp [hα.ne']]
  ring

/-- Derivative $(\cn_{p,q,r}(x, k))' = -\frac{q}{p} \sn_{p,q,r}^{q-1}(x, k)
\cn_{p,q,r}^{2-p}(x, k) \dn_{p,q,r}(x, k)$ on $(0, K_{p,q,r}(k))$. -/
theorem hasDerivAt_cnPQR_of_mem_Ioo {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ cnPQR p q r t k)
      (-(q / p) * (snPQR p q r x k) ^ (q - 1) *
        (cnPQR p q r x k) ^ (2 - p) * dnPQR p q r x k) x := by
  have hsub := one_sub_rpow_pos_of_Ioo hq
    ⟨snPQR_pos_of_mem_Ioo hp hq r hk hx, snPQR_lt_one_of_mem_Ioo hp hq r hk hx⟩
  have hev : (fun t ↦ cnPQR p q r t k) =ᶠ[𝓝 x]
      fun t ↦ (1 - 1 * (snPQR p q r t k) ^ q) ^ (1 / p) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    simpa only [one_mul] using cnPQR_eq_of_mem_Icc hp hq r hk ht
  refine ((hasDerivAt_one_sub_mul_snPQR_rpow hp hq hr hk hx (by simpa using hsub)
    (zero_lt_one.trans hp)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hcos_eq : (1 - 1 * (snPQR p q r x k) ^ q) ^ (1 / p) = cnPQR p q r x k := by
    simpa only [one_mul] using (cnPQR_eq_of_mem_Icc hp hq r hk (Set.Ioo_subset_Icc_self hx)).symm
  have hpow : (cnPQR p q r x k) ^ (1 - p) * cnPQR p q r x k = (cnPQR p q r x k) ^ (2 - p) := by
    rw [← Real.rpow_add_one (cnPQR_pos_of_mem_Ioo hp hq r hk hx).ne']; ring_nf
  rw [hcos_eq, ← hpow]; ring

/-- Derivative $(\dn_{p,q,r}(x, k))' = -\frac{q}{r^*} k^q \sn_{p,q,r}^{q-1}(x, k)
\cn_{p,q,r}(x, k) \dn_{p,q,r}^{2-r^*}(x, k)$ on $(0, K_{p,q,r}(k))$. -/
theorem hasDerivAt_dnPQR_of_mem_Ioo {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ dnPQR p q r t k)
      (-(q / conjExp r) * k ^ q * (snPQR p q r x k) ^ (q - 1) *
        cnPQR p q r x k * (dnPQR p q r x k) ^ (2 - conjExp r)) x := by
  have hsub := one_sub_mul_rpow_pos_of_Icc hq hk
    ⟨(snPQR_pos_of_mem_Ioo hp hq r hk hx).le, (snPQR_lt_one_of_mem_Ioo hp hq r hk hx).le⟩
  have hev : (fun t ↦ dnPQR p q r t k) =ᶠ[𝓝 x]
      fun t ↦ (1 - k ^ q * (snPQR p q r t k) ^ q) ^ (1 / conjExp r) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    rw [dnPQR_eq_of_mem_Icc hp hq hr hk ht,
      one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hr).ne']
  refine ((hasDerivAt_one_sub_mul_snPQR_rpow hp hq hr hk hx hsub
    (conjExp_pos hr)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hdn_eq : (1 - k ^ q * (snPQR p q r x k) ^ q) ^ (1 / conjExp r) = dnPQR p q r x k := by
    rw [dnPQR_eq_of_mem_Icc hp hq hr hk (Set.Ioo_subset_Icc_self hx),
      one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hr).ne']
  have hpow : (dnPQR p q r x k) ^ (1 - conjExp r) * dnPQR p q r x k =
      (dnPQR p q r x k) ^ (2 - conjExp r) := by
    rw [← Real.rpow_add_one (dnPQR_pos hp hq r hk x).ne']; ring_nf
  rw [hdn_eq, ← hpow]; ring

/-- Equation `\eqref{eq:cnp'}`: $(\cn_{p,q,r}^{p-1}(x, k))' = -\frac{q}{p^*}
\sn_{p,q,r}^{q-1}(x, k) \dn_{p,q,r}(x, k)$ on $(0, K_{p,q,r}(k))$. -/
theorem hasDerivAt_cnPQR_rpow_sub_one {p q r x k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) (hx : x ∈ Set.Ioo 0 (KPQR p q r k)) :
    HasDerivAt (fun t ↦ (cnPQR p q r t k) ^ (p - 1))
      (-(q / conjExp p) * (snPQR p q r x k) ^ (q - 1) * dnPQR p q r x k) x := by
  have hcos_pos := cnPQR_pos_of_mem_Ioo hp hq r hk hx
  refine ((hasDerivAt_cnPQR_of_mem_Ioo hp hq hr hk hx).rpow_const (p := p - 1)
    (Or.inl hcos_pos.ne')).congr_deriv ?_
  have hpow : (cnPQR p q r x k) ^ (p - 1 - 1) * (cnPQR p q r x k) ^ (2 - p) = 1 := by
    rw [← Real.rpow_add hcos_pos, show p - 1 - 1 + (2 - p) = 0 by ring, Real.rpow_zero]
  have hcoeff : (p - 1) * (q / p) = q / conjExp p := by
    rw [conjExp_def]; field_simp [(zero_lt_one.trans hp).ne', sub_ne_zero.mpr hp.ne']
  calc -(q / p) * (snPQR p q r x k) ^ (q - 1) * (cnPQR p q r x k) ^ (2 - p) *
        dnPQR p q r x k * (p - 1) * (cnPQR p q r x k) ^ (p - 1 - 1)
      = -((p - 1) * (q / p)) * (snPQR p q r x k) ^ (q - 1) *
          ((cnPQR p q r x k) ^ (p - 1 - 1) * (cnPQR p q r x k) ^ (2 - p)) *
          dnPQR p q r x k := by ring
    _ = -(q / conjExp p) * (snPQR p q r x k) ^ (q - 1) * dnPQR p q r x k := by
        rw [hcoeff, hpow, mul_one]

private lemma continuous_signedPower {α : ℝ} (hα : 1 < α) : Continuous (signedPower α) := by
  rw [continuous_iff_continuousAt]; intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact ((continuousAt_id.neg.rpow_const (Or.inl (neg_pos.mpr hy).ne')).neg).congr
      (by filter_upwards [gt_mem_nhds hy] with t ht; exact (signedPower_of_neg α ht).symm)
  · rw [ContinuousAt, signedPower_zero, tendsto_zero_iff_norm_tendsto_zero]
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hα.ne')] using
        ((continuousAt_id (x := (0 : ℝ))).abs.rpow_const (Or.inr (sub_pos.mpr hα).le)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · rw [signedPower_of_neg α ht0, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr ht0) _),
        abs_of_neg ht0]
    · simp [Real.zero_rpow (sub_ne_zero.mpr hα.ne')]
    · rw [signedPower_pos α ht0, abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos ht0]
  · exact (continuousAt_id.rpow_const (Or.inl hy.ne')).congr
      (by filter_upwards [lt_mem_nhds hy] with t ht; exact (signedPower_pos α ht).symm)

private lemma hasDerivAt_global_of_symm {K σ₁ σ₂ : ℝ} (hK : 0 < K)
    {F g : ℝ → ℝ} (hF_cont : Continuous F) (hg_cont : Continuous g)
    (hIoo : ∀ x ∈ Set.Ioo 0 K, HasDerivAt F (g x) x)
    (hnegF : ∀ x, F (-x) = σ₁ * F x) (hnegg : ∀ x, g (-x) = -σ₁ * g x)
    (hshiftF : ∀ x, F (x + 2 * K) = σ₂ * F x) (hshiftg : ∀ x, g (x + 2 * K) = σ₂ * g x)
    (hσ₁ : σ₁ * σ₁ = 1) (hσ₂ : σ₂ * σ₂ = 1) (x : ℝ) : HasDerivAt F (g x) x := by
  have h1 : ∀ y ∈ Set.Ioo (-K) 0, HasDerivAt F (g y) y := fun y hy ↦ by
    have hd := ((hIoo (-y) ⟨neg_pos.mpr hy.2, neg_lt.mp hy.1⟩).comp y
      (hasDerivAt_neg y)).const_mul σ₁
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]; rw [hnegF, ← mul_assoc, hσ₁, one_mul])).congr_deriv ?_
    rw [hnegg y]; calc σ₁ * (-σ₁ * g y * -1) = (σ₁ * σ₁) * g y := by ring
      _ = g y := by rw [hσ₁, one_mul]
  have h2 : ∀ y ∈ Set.Ioo (-K) K \ {0}, HasDerivAt F (g y) y := by
    rintro y ⟨hy, hy0⟩; rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · exact h1 y ⟨hy.1, hlt⟩
    · exact hIoo y ⟨hgt, hy.2⟩
  have h3 : ∀ y ∈ Set.Ioo K (3 * K) \ {2 * K}, HasDerivAt F (g y) y := by
    rintro y ⟨hy, hy2⟩
    have hd := ((h2 (y - 2 * K) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
      sub_ne_zero.mpr hy2⟩).comp y ((hasDerivAt_id y).sub_const (2 * K))).const_mul σ₂
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply, id_eq]
      have hs := hshiftF (t - 2 * K); rw [sub_add_cancel] at hs; rw [hs])).congr_deriv ?_
    have hsg := hshiftg (y - 2 * K); rw [sub_add_cancel] at hsg; rw [hsg]; ring
  have h4K_F : ∀ y, F (y + 4 * K) = F y := fun y ↦ by
    rw [show y + 4 * K = (y + 2 * K) + 2 * K by ring, hshiftF, hshiftF, ← mul_assoc, hσ₂, one_mul]
  have h4K_g : ∀ y, g (y + 4 * K) = g y := fun y ↦ by
    rw [show y + 4 * K = (y + 2 * K) + 2 * K by ring, hshiftg, hshiftg, ← mul_assoc, hσ₂, one_mul]
  have hnonmult : ∀ z : ℝ, (∀ n : ℤ, z ≠ (n : ℝ) * K) → HasDerivAt F (g z) z := fun z hz ↦ by
    set m : ℤ := ⌊(z + K) / (4 * K)⌋
    have hu_lo : -K ≤ z - 4 * (m : ℝ) * K := by
      have h := Int.floor_le ((z + K) / (4 * K)); rw [le_div_iff₀ (by positivity)] at h; linarith
    have hu_hi : z - 4 * (m : ℝ) * K < 3 * K := by
      have h := Int.lt_floor_add_one ((z + K) / (4 * K))
      rw [div_lt_iff₀ (by positivity)] at h; linarith
    set u := z - 4 * (m : ℝ) * K
    have hu_ne : ∀ j : ℤ, u ≠ (j : ℝ) * K := fun j hj ↦
      hz (4 * m + j) (by push_cast; dsimp [u] at hj; linarith)
    have hu_gt : -K < u := hu_lo.lt_of_ne' fun h ↦ by
      have h1 := hu_ne (-1); rw [Int.cast_neg, Int.cast_one, neg_one_mul] at h1; exact h1 h
    have hd_u : HasDerivAt F (g u) u := by
      rcases lt_trichotomy u K with hlt | heq | hgt
      · exact h2 u ⟨⟨hu_gt, hlt⟩, by simpa using hu_ne 0⟩
      · exact absurd heq (by simpa using hu_ne 1)
      · exact h3 u ⟨⟨hgt, hu_hi⟩, by simpa using hu_ne 2⟩
    refine ((hd_u.comp z ((hasDerivAt_id z).sub_const (4 * (m : ℝ) * K))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]
        have h := periodic_int_of_periodic h4K_F m (t - 4 * (m : ℝ) * K)
        have h' : t - 4 * (m : ℝ) * K + (m : ℝ) * (4 * K) = t := by ring
        rwa [h'] at h)).congr_deriv ?_
    have h := periodic_int_of_periodic h4K_g m (z - 4 * (m : ℝ) * K)
    have h' : z - 4 * (m : ℝ) * K + (m : ℝ) * (4 * K) = z := by ring
    rw [h'] at h; simpa only [sub_zero, mul_one] using h.symm
  by_cases hmult : ∃ n : ℤ, x = (n : ℝ) * K
  · obtain ⟨n, rfl⟩ := hmult
    refine hasDerivAt_of_continuousAt_deriv (half_pos hK) hF_cont (fun t ht0 htd ↦ hnonmult t ?_)
      hg_cont.continuousAt
    intro m hm; rw [hm, ← sub_mul, abs_mul, abs_of_pos hK] at ht0 htd
    have hne_int : m ≠ n := fun h ↦ by simp [h] at ht0
    have habs_ge : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      have hge1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hne_int); exact_mod_cast hge1
    nlinarith
  · push Not at hmult; exact hnonmult x hmult

/-- Global derivative $(\sn_{p,q,r}(x, k))' = \cn_{p,q,r}(x, k) \dn_{p,q,r}(x, k)$ on
$\mathbb{R}$. -/
theorem hasDerivAt_snPQR {p q r : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    HasDerivAt (fun t ↦ snPQR p q r t k) (cnPQR p q r x k * dnPQR p q r x k) x :=
  hasDerivAt_global_of_symm (σ₁ := -1) (σ₂ := -1)
    (g := fun t ↦ cnPQR p q r t k * dnPQR p q r t k) (KPQR_pos hp hq r hk)
    (continuous_snPQR hp hq r hk)
    ((continuous_cnPQR hp hq r hk).mul (continuous_dnPQR hp hq r hk))
    (fun _ hy ↦ hasDerivAt_snPQR_of_mem_Ioo hp hq hr hk hy)
    (fun _ ↦ by rw [snPQR_neg hp hq r hk]; ring)
    (fun _ ↦ by rw [cnPQR_neg hp hq r hk, dnPQR_neg hp hq r hk]; ring)
    (fun _ ↦ by rw [snPQR_add_two_mul_KPQR hp hq r hk]; ring)
    (fun _ ↦ by rw [cnPQR_add_two_mul_KPQR hp hq r hk, dnPQR_add_two_mul_KPQR hp hq r hk]; ring)
    (by norm_num) (by norm_num) x

/-- Global derivative $(\dn_{p,q,r}(x, k))' = -\frac{q}{r^*} k^q \phi_q(\sn_{p,q,r}(x, k))
\cn_{p,q,r}(x, k) \dn_{p,q,r}^{2-r^*}(x, k)$ on $\mathbb{R}$. -/
theorem hasDerivAt_dnPQR {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    HasDerivAt (fun t ↦ dnPQR p q r t k)
      (-(q / conjExp r) * k ^ q * signedPower q (snPQR p q r x k) *
        cnPQR p q r x k * (dnPQR p q r x k) ^ (2 - conjExp r)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine hasDerivAt_global_of_symm (σ₁ := 1) (σ₂ := 1)
    (g := fun t ↦ -(q / conjExp r) * k ^ q * signedPower q (snPQR p q r t k) *
      cnPQR p q r t k * (dnPQR p q r t k) ^ (2 - conjExp r))
    (KPQR_pos hp hq0 r hk) (continuous_dnPQR hp hq0 r hk)
    ((((continuous_const.mul ((continuous_signedPower hq).comp (continuous_snPQR hp hq0 r hk))).mul
      (continuous_cnPQR hp hq0 r hk)).mul
      ((continuous_dnPQR hp hq0 r hk).rpow_const fun t ↦ Or.inl (dnPQR_pos hp hq0 r hk t).ne')))
    (fun y hy ↦ by
      have hd := hasDerivAt_dnPQR_of_mem_Ioo hp hq0 hr hk hy
      rwa [← signedPower_pos q (snPQR_pos_of_mem_Ioo hp hq0 r hk hy)] at hd)
    (fun _ ↦ by rw [dnPQR_neg hp hq0 r hk]; ring)
    (fun _ ↦ by
      rw [snPQR_neg hp hq0 r hk, signedPower_neg, cnPQR_neg hp hq0 r hk,
        dnPQR_neg hp hq0 r hk]; ring)
    (fun _ ↦ by rw [dnPQR_add_two_mul_KPQR hp hq0 r hk]; ring)
    (fun _ ↦ by
      rw [snPQR_add_two_mul_KPQR hp hq0 r hk, signedPower_neg,
        cnPQR_add_two_mul_KPQR hp hq0 r hk, dnPQR_add_two_mul_KPQR hp hq0 r hk]; ring)
    (by norm_num) (by norm_num) x

/-- Section 3 global ODE relation $(\phi_p(\cn_{p,q,r}(x, k)))' = -\frac{q}{p^*}
\phi_q(\sn_{p,q,r}(x, k)) \dn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem hasDerivAt_signedPower_cnPQR {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    HasDerivAt (fun t ↦ signedPower p (cnPQR p q r t k))
      (-(q / conjExp p) * signedPower q (snPQR p q r x k) * dnPQR p q r x k) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine hasDerivAt_global_of_symm (σ₁ := 1) (σ₂ := -1)
    (g := fun t ↦ -(q / conjExp p) * signedPower q (snPQR p q r t k) * dnPQR p q r t k)
    (KPQR_pos hp hq0 r hk)
    ((continuous_signedPower hp).comp (continuous_cnPQR hp hq0 r hk))
    ((continuous_const.mul ((continuous_signedPower hq).comp (continuous_snPQR hp hq0 r hk))).mul
      (continuous_dnPQR hp hq0 r hk))
    (fun y hy ↦ ?_)
    (fun _ ↦ by dsimp only [Function.comp_apply]; rw [cnPQR_neg hp hq0 r hk]; ring)
    (fun _ ↦ by rw [snPQR_neg hp hq0 r hk, signedPower_neg, dnPQR_neg hp hq0 r hk]; ring)
    (fun _ ↦ by
      dsimp only [Function.comp_apply]
      rw [cnPQR_add_two_mul_KPQR hp hq0 r hk, signedPower_neg]; ring)
    (fun _ ↦ by
      rw [snPQR_add_two_mul_KPQR hp hq0 r hk, signedPower_neg,
        dnPQR_add_two_mul_KPQR hp hq0 r hk]; ring)
    (by norm_num) (by norm_num) x
  have hev : (fun t ↦ signedPower p (cnPQR p q r t k)) =ᶠ[𝓝 y]
      fun t ↦ (cnPQR p q r t k) ^ (p - 1) := by
    filter_upwards [Icc_mem_nhds hy.1 hy.2] with t ht
    exact signedPower_of_nonneg hp (cnPQR_nonneg_of_mem_Icc hp hq0 r hk ht)
  have hd := (hasDerivAt_cnPQR_rpow_sub_one hp hq0 hr hk hy).congr_of_eventuallyEq hev
  rwa [← signedPower_pos q (snPQR_pos_of_mem_Ioo hp hq0 r hk hy)] at hd

/-- Equation `\eqref{eq:dnp'}` on $\mathbb{R}$: $(\dn_{p,q,r}^{r^*-1}(x, k))' = -\frac{q}{r} k^q
\phi_q(\sn_{p,q,r}(x, k)) \cn_{p,q,r}(x, k)$ on $\mathbb{R}$. -/
theorem hasDerivAt_dnPQR_rpow_sub_one {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    HasDerivAt (fun t ↦ (dnPQR p q r t k) ^ (conjExp r - 1))
      (-(q / r) * k ^ q * signedPower q (snPQR p q r x k) * cnPQR p q r x k) x := by
  have hdn_pos := dnPQR_pos hp (zero_lt_one.trans hq) r hk x
  refine ((hasDerivAt_dnPQR hp hq hr hk x).rpow_const (p := conjExp r - 1)
    (Or.inl hdn_pos.ne')).congr_deriv ?_
  have hpow : (dnPQR p q r x k) ^ (conjExp r - 1 - 1) *
      (dnPQR p q r x k) ^ (2 - conjExp r) = 1 := by
    rw [← Real.rpow_add hdn_pos, show conjExp r - 1 - 1 + (2 - conjExp r) = 0 by ring,
      Real.rpow_zero]
  have hcoeff : (conjExp r - 1) * (q / conjExp r) = q / r := by
    rw [conjExp_def]; field_simp [(zero_lt_one.trans hr).ne', sub_ne_zero.mpr hr.ne']; ring
  calc -(q / conjExp r) * k ^ q * signedPower q (snPQR p q r x k) * cnPQR p q r x k *
        (dnPQR p q r x k) ^ (2 - conjExp r) * (conjExp r - 1) *
        (dnPQR p q r x k) ^ (conjExp r - 1 - 1)
      = -((conjExp r - 1) * (q / conjExp r)) * k ^ q * signedPower q (snPQR p q r x k) *
          cnPQR p q r x k *
          ((dnPQR p q r x k) ^ (conjExp r - 1 - 1) * (dnPQR p q r x k) ^ (2 - conjExp r)) := by
        ring
    _ = -(q / r) * k ^ q * signedPower q (snPQR p q r x k) * cnPQR p q r x k := by
        rw [hcoeff, hpow, mul_one]

/-! ### 6. Compatibility with Classical Jacobi Elliptic Functions at $p = q = r = 2$ -/

/-- Classical bridge $\sn_{2,2,2}(x, k) = \sn(x, k)$ for $k \in [0, 1)$ and $x \in \mathbb{R}$. -/
theorem snPQR_two_eq_jacobiSn {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    snPQR 2 2 2 x k = TauCeti.Real.jacobiSn k x := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hk2 : k ^ 2 < 1 := by
    have h := rpow_lt_one_of_mem_Ico two_pos hk; rwa [Real.rpow_two] at h
  have hK : KPQR 2 2 2 k = TauCeti.Real.legendreK k := KPQR_two
  have hKpos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos hk2
  have hIcc_pos : ∀ u ∈ Set.Icc 0 (TauCeti.Real.legendreK k),
      snPQR 2 2 2 u k = TauCeti.Real.jacobiSn k u := fun u hu ↦ by
    set φ := TauCeti.Real.jacobiAm k u
    have hφ_lo : 0 ≤ φ := by
      rw [← TauCeti.Real.jacobiAm_zero k]; exact (TauCeti.Real.strictMono_jacobiAm k).monotone hu.1
    have hφ_hi : φ ≤ π / 2 := by
      rw [← TauCeti.Real.jacobiAm_legendreK hk2]
      exact (TauCeti.Real.strictMono_jacobiAm k).monotone hu.2
    have hsin_mem : TauCeti.Real.jacobiSn k u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [TauCeti.Real.jacobiSn_def]
      exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hφ_lo (by linarith [Real.pi_pos]),
        Real.sin_le_one φ⟩
    have harc_eq : arcsinPQ 2 2 (TauCeti.Real.jacobiSn k u) = φ := by
      have h2_eq : ∀ y : ℝ, arcsinPQ 2 2 y = Real.arcsinP 2 y := fun y ↦ by
        rw [arcsinPQ_def, Real.arcsinP_def]
      rw [TauCeti.Real.jacobiSn_def, h2_eq, Real.arcsinP_two (Real.sin_mem_Icc φ),
        Real.arcsin_sin (by linarith [Real.pi_pos]) hφ_hi]
    have hH_val : HPQR 2 2 2 (TauCeti.Real.jacobiSn k u) k = u := by
      rw [HPQR_eq_trig_integral h2 two_pos hsin_mem, harc_eq,
        ← TauCeti.Real.legendreF_jacobiAm hk2 u, TauCeti.Real.legendreF_def]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [sinPQ_self_eq_sinP h2, Real.sinP_two]; norm_num
    conv_lhs => rw [← hH_val]
    exact snPQR_HPQR h2 two_pos 2 hk hsin_mem
  have hIcc : ∀ u ∈ Set.Icc (-(TauCeti.Real.legendreK k)) (TauCeti.Real.legendreK k),
      snPQR 2 2 2 u k = TauCeti.Real.jacobiSn k u := fun u hu ↦ by
    rcases le_or_gt 0 u with hge | hlt
    · exact hIcc_pos u ⟨hge, hu.2⟩
    · rw [← neg_neg u, snPQR_neg h2 two_pos 2 hk, TauCeti.Real.jacobiSn_neg,
        hIcc_pos (-u) ⟨by linarith, by linarith [hu.1]⟩]
  set m : ℤ := round (x / (4 * TauCeti.Real.legendreK k))
  have habs := abs_sub_round (x / (4 * TauCeti.Real.legendreK k))
  have hm_mem : x - 4 * (m : ℝ) * TauCeti.Real.legendreK k ∈
      Set.Icc (-(2 * TauCeti.Real.legendreK k)) (2 * TauCeti.Real.legendreK k) := by
    rw [abs_le] at habs
    have h4K_pos : 0 < 4 * TauCeti.Real.legendreK k := by positivity
    have hlo : (m : ℝ) - 1 / 2 ≤ x / (4 * TauCeti.Real.legendreK k) := by linarith [habs.1]
    have hhi : x / (4 * TauCeti.Real.legendreK k) ≤ (m : ℝ) + 1 / 2 := by linarith [habs.2]
    rw [le_div_iff₀ h4K_pos] at hlo; rw [div_le_iff₀ h4K_pos] at hhi
    exact ⟨by linarith, by linarith⟩
  have h2K_eq : ∀ u ∈ Set.Icc (-(2 * TauCeti.Real.legendreK k)) (2 * TauCeti.Real.legendreK k),
      snPQR 2 2 2 u k = TauCeti.Real.jacobiSn k u := fun u hu ↦ by
    rcases lt_or_ge u (-(TauCeti.Real.legendreK k)) with hlt | hge
    · have h1 := snPQR_add_two_mul_KPQR h2 two_pos 2 hk u; rw [hK] at h1
      have h2' := TauCeti.Real.jacobiSn_antiperiodic hk2 u
      have hmid := hIcc (u + 2 * TauCeti.Real.legendreK k) ⟨by linarith [hu.1], by linarith⟩
      linarith
    · rcases le_or_gt u (TauCeti.Real.legendreK k) with hle | hgt
      · exact hIcc u ⟨hge, hle⟩
      · have h1 := snPQR_add_two_mul_KPQR h2 two_pos 2 hk (u - 2 * TauCeti.Real.legendreK k)
        rw [hK, sub_add_cancel] at h1
        have h2' := TauCeti.Real.jacobiSn_antiperiodic hk2 (u - 2 * TauCeti.Real.legendreK k)
        rw [sub_add_cancel] at h2'
        have hmid := hIcc (u - 2 * TauCeti.Real.legendreK k) ⟨by linarith, by linarith [hu.2]⟩
        linarith
  have hper1 : ∀ u : ℝ,
      snPQR 2 2 2 (u + 4 * TauCeti.Real.legendreK k) k = snPQR 2 2 2 u k := fun u ↦ by
    rw [← hK]; exact snPQR_add_four_mul_KPQR h2 two_pos 2 hk u
  have hp1 := periodic_int_of_periodic (f := fun u ↦ snPQR 2 2 2 u k)
    (T := 4 * TauCeti.Real.legendreK k) hper1 m (x - 4 * (m : ℝ) * TauCeti.Real.legendreK k)
  have hp2 := periodic_int_of_periodic (TauCeti.Real.jacobiSn_periodic hk2)
    m (x - 4 * (m : ℝ) * TauCeti.Real.legendreK k)
  rw [show x - 4 * (m : ℝ) * TauCeti.Real.legendreK k +
    (m : ℝ) * (4 * TauCeti.Real.legendreK k) = x by ring] at hp1 hp2
  rw [hp1, hp2]; exact h2K_eq _ hm_mem

/-- Classical bridge $\dn_{2,2,2}(x, k) = \dn(x, k)$ for $k \in [0, 1)$ and $x \in \mathbb{R}$. -/
theorem dnPQR_two_eq_jacobiDn {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    dnPQR 2 2 2 x k = TauCeti.Real.jacobiDn k x := by
  rw [dnPQR_def, TauCeti.Real.jacobiDn_def, snPQR_two_eq_jacobiSn hk x, conjExp_two,
    Real.sqrt_eq_rpow]
  norm_num

/-- Classical bridge $\cn_{2,2,2}(x, k) = \cn(x, k)$ for $k \in [0, 1)$ and $x \in \mathbb{R}$. -/
theorem cnPQR_two_eq_jacobiCn {k : ℝ} (hk : k ∈ Set.Ico 0 1) (x : ℝ) :
    cnPQR 2 2 2 x k = TauCeti.Real.jacobiCn k x := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hk2 : k ^ 2 < 1 := by
    have h := rpow_lt_one_of_mem_Ico two_pos hk; rwa [Real.rpow_two] at h
  have hd1 : HasDerivAt (TauCeti.Real.jacobiSn k) (cnPQR 2 2 2 x k * dnPQR 2 2 2 x k) x :=
    (hasDerivAt_snPQR h2 two_pos h2 hk x).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (snPQR_two_eq_jacobiSn hk t).symm)
  have heq := hd1.unique (TauCeti.Real.hasDerivAt_jacobiSn hk2 x)
  rw [dnPQR_two_eq_jacobiDn hk x] at heq
  exact mul_right_cancel₀ (TauCeti.Real.jacobiDn_pos hk2 x).ne' heq

end Papers.arxiv_2510_11443
