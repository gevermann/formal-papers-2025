module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_26002.LinearizationBounds
public import Papers.arxiv_2510_26002.QuadraticBound

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lorentz-Tail Bounds for Linear Rényi–Tsallis Inequalities and Uncentered CKP Corollaries

Two-sided Lorentz-tail bounds on the optimal constant $K$ in
$|\int u\,d\nu| \le K \sqrt{T_\alpha(\nu \Vert \mu)}$ for $1 < \alpha \le 2$, unified bounds across
all $\alpha > 1$, centered and uncentered $L^{2\beta^* - 2}(\mu)$ corollaries, centered sharpening,
and the variance CKP bound at $\alpha = 2$.

## Source correspondence
* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Sections 2 (Theorem 2.3, Corollary 2.4), 10 (`(10.1)`–`(10.10)`), and 11 (Corollary 11.1,
  `(11.1)`–`(11.2)`, lines `1501`–`1542`).

## Formalization Notes
None.
-/

public section
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002
variable {E : Type*} [MeasurableSpace E]

/-! ### Sub-quadratic Lorentz-tail lower bound ($1 < \alpha \le 2$) -/

private lemma toReal_eLpNorm_two_sq {μ : Measure E} {v : E → ℝ} (hv : MemLp v 2 μ) :
    (eLpNorm v 2 μ).toReal ^ 2 = ∫ x, v x ^ 2 ∂μ := by
  have hr := eLpNorm_toReal_rpow_eq_integral_abs_rpow zero_lt_two (ENNReal.ofReal_ofNat 2 ▸ hv)
  rw [ENNReal.ofReal_ofNat 2] at hr; simpa [Real.rpow_two, sq_abs] using hr

private lemma ae_eq_zero_of_integral_sq_nonpos {μ : Measure E} {u : E → ℝ}
    (hu : MemLp u 2 μ) (hle : ∫ x, u x ^ 2 ∂μ ≤ 0) : u =ᵐ[μ] 0 :=
  (eLpNorm_eq_zero_iff two_ne_zero).mp (((ENNReal.toReal_eq_zero_iff _).mp (by
    nlinarith [toReal_eLpNorm_two_sq hu, ENNReal.toReal_nonneg (a := eLpNorm u 2 μ)])).resolve_right
    hu.eLpNorm_ne_top)

private lemma eLorentzTail_eq_zero_of_ae_zero {μ : Measure E} {p : ℝ} (hp : 2 ≤ p) {u : E → ℝ}
    (hu0 : u =ᵐ[μ] 0) : eLorentzTail p μ u = 0 := by
  have hp0 : 0 < p := by linarith
  have hpow0 : eLorentzTailPow p μ u = 0 := by
    rw [eLorentzTailPow_def]; refine le_antisymm (iSup₂_le fun r _ ↦ ?_) zero_le
    have hae : (fun x ↦ ENNReal.ofReal (|u x| ^ p)) =ᵐ[μ.restrict {x | r ≤ |u x|}] 0 :=
      (ae_restrict_of_ae hu0).mono fun _ hx ↦ by
        simp only [Pi.zero_apply] at hx ⊢; simp [hx, Real.zero_rpow hp0.ne']
    rw [lintegral_congr_ae hae, Pi.zero_def, lintegral_zero, mul_zero]
  rw [eLorentzTail_def, hpow0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr (by linarith))]

private lemma setLIntegral_rpow_le_of_forall_isTsallisLinearBound {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {v : E → ℝ}
    (hv_int : Integrable v μ) (hv_mean : ∫ x, v x ∂μ = 0) {K : ℝ} (hK : 0 < K)
    (hquad : ∀ lam : ℝ, IsTsallisLinearBound α μ (fun x ↦ (4 / K) * lam * v x - 4 * lam ^ 2))
    {r : ℝ} (hr : K ≤ r) : ENNReal.ofReal (r ^ (renyiConj α - 2)) *
      ∫⁻ x in {x | r ≤ v x}, ENNReal.ofReal (|v x| ^ renyiConj α) ∂μ ≤
        ENNReal.ofReal (2 * renyiConj α ^ renyiConj α * K ^ (2 * renyiConj α - 2)) := by
  set β := renyiConj α; have hβ0 : 0 < β := renyiConj_pos hα; have hr0 : 0 < r := hK.trans_le hr
  let g : E → ℝ := fun x ↦ (4 / K) * (r / (2 * K)) * v x - 4 * (r / (2 * K)) ^ 2
  have hg_int : Integrable g μ := (hv_int.const_mul _).sub (integrable_const _)
  have hg_mean : ∫ x, g x ∂μ = -(r ^ 2 / K ^ 2) := by
    rw [integral_sub (hv_int.const_mul _) (integrable_const _), integral_const_mul, hv_mean,
      mul_zero, zero_sub, integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp [hK.ne']; ring
  have hts := hquad (r / (2 * K))
  have hmom := integral_posPart_rpow_le_of_isTsallisLinearBound_of_le_two hα hα2 hg_int hts
  rw [hg_mean, sub_neg_eq_add] at hmom
  have h1_le := (one_le_div (sq_pos_of_pos hK)).mpr (pow_le_pow_left₀ hK.le hr 2)
  have hgβ_int : Integrable (fun x ↦ (K ^ (2 * β) / r ^ 2) * max (g x) 0 ^ β) μ := by
    refine Integrable.const_mul ?_ _; simpa [sub_zero] using integrable_posPart_sub_rpow hα
      hg_int.aemeasurable (memLp_posPart_of_isTsallisLinearBound hα hg_int.aemeasurable hts) 0
  have hvβ_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (|v x| ^ β)) μ :=
    ((continuous_abs.measurable.comp_aemeasurable hv_int.aemeasurable).pow_const β).ennreal_ofReal
  have hpt : ∀ x : E, r ≤ v x →
      r ^ (β - 2) * |v x| ^ β ≤ (K ^ (2 * β) / r ^ 2) * max (g x) 0 ^ β := fun x hvx ↦ by
    have hv_pos : 0 < v x := hr0.trans_le hvx
    have hid : g x = (r / K ^ 2) * v x + (r / K ^ 2) * (v x - r) := by
      dsimp only [g]; field_simp [hK.ne']; ring
    have hgx : (r / K ^ 2) * v x ≤ max (g x) 0 := (by
      linarith [mul_nonneg (by positivity : 0 ≤ r / K ^ 2) (sub_nonneg.mpr hvx)] :
        (r / K ^ 2) * v x ≤ g x).trans (le_max_left _ _)
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hgx hβ0.le) (by positivity))
    rw [abs_of_pos hv_pos, Real.mul_rpow (by positivity) hv_pos.le, Real.div_rpow hr0.le
      (sq_nonneg K), ← Real.rpow_natCast K 2, ← Real.rpow_mul hK.le, Nat.cast_ofNat,
      show r ^ β = r ^ (β - 2) * r ^ 2 by rw [← Real.rpow_two, ← Real.rpow_add hr0]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos hK (2 * β)).ne', hr0.ne']
  rw [← lintegral_const_mul'' _ hvβ_meas.restrict,
    ← lintegral_indicator₀ (nullMeasurableSet_le aemeasurable_const hv_int.aemeasurable)]
  refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal ((K ^ (2 * β) / r ^ 2) * max (g x) 0 ^ β))
    fun x ↦ ?_).trans ?_
  · by_cases hvx : x ∈ {y | r ≤ v y}
    · rw [Set.indicator_of_mem hvx, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt x hvx)
    · rw [Set.indicator_of_notMem hvx]; exact zero_le
  · rw [← ofReal_integral_eq_lintegral_ofReal hgβ_int (Eventually.of_forall fun _ ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) _)), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hmom.trans (by
      nlinarith [Real.rpow_pos_of_pos hβ0 β] :
        β ^ β * (1 + r ^ 2 / K ^ 2) ≤ 2 * β ^ β * (r ^ 2 / K ^ 2))) (by positivity)).trans_eq ?_)
    rw [show K ^ (2 * β) = K ^ (2 * β - 2) * K ^ 2 by
      rw [← Real.rpow_two, ← Real.rpow_add hK]; congr 1; ring]; field_simp [hK.ne', hr0.ne']

private lemma eLorentzTail_le_of_isRenyiLinearConst_of_le_two {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {u : E → ℝ}
    (hu_int : Integrable u μ) {K : ℝ} (hK : IsRenyiLinearConst α μ u K) :
    eLorentzTail (renyiConj α) μ u ≤ ENNReal.ofReal (4 * renyiConj α ^ renyiConj α * K) := by
  set β := renyiConj α; have hβ2 : 2 ≤ β := (two_le_renyiConj_iff hα).mpr hα2
  have hβ0 : 0 < β := (by linarith); have h2β : 0 < 2 * β - 2 := by linarith
  rcases eq_or_lt_of_le hK.nonneg with hK0 | hK_pos
  · have h2 := memLp_two_and_integral_sq_le_of_isRenyiLinearConst hα hu_int hK
    rw [eLorentzTail_eq_zero_of_ae_zero hβ2
      (ae_eq_zero_of_integral_sq_nonpos h2.1 (h2.2.trans (by simp [← hK0])))]; exact zero_le
  · have hu_mean := hK.integral_eq_zero hu_int
    have hquad_u := fun lam : ℝ ↦ (isTsallisLinearBound_def α μ _).mpr
      ((isRenyiLinearConst_iff_forall_isTsallisLinearBound hK_pos).mp hK lam)
    have hquad_neg : ∀ lam : ℝ,
        IsTsallisLinearBound α μ (fun x ↦ (4 / K) * lam * (-u x) - 4 * lam ^ 2) := fun lam ↦ by
      simpa [show (fun x ↦ (4 / K) * lam * (-u x) - 4 * lam ^ 2) =
        fun x ↦ (4 / K) * (-lam) * u x - 4 * (-lam) ^ 2 from funext fun _ ↦ by ring] using
        hquad_u (-lam)
    let f : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|u x| ^ β)
    have htail_ge : ∀ r : ℝ, K ≤ r → ENNReal.ofReal (r ^ (β - 2)) *
        ∫⁻ x in {x | r ≤ |u x|}, f x ∂μ ≤ ENNReal.ofReal (4 * β ^ β * K ^ (2 * β - 2)) :=
      fun r hr ↦ by
        have h_pos := setLIntegral_rpow_le_of_forall_isTsallisLinearBound hα hα2 hu_int hu_mean
          hK_pos hquad_u hr
        have h_neg := setLIntegral_rpow_le_of_forall_isTsallisLinearBound hα hα2 hu_int.neg
          (by rw [Pi.neg_def, integral_neg, hu_mean, neg_zero]) hK_pos hquad_neg hr
        simp only [Pi.neg_apply, abs_neg] at h_neg
        have hsub : {x | r ≤ |u x|} ⊆ {x | r ≤ u x} ∪ {x | r ≤ -u x} := fun _ hx ↦ by
          simpa only [Set.mem_union, Set.mem_ofPred_eq] using le_abs.mp hx
        refine (mul_le_mul_of_nonneg_left
          ((lintegral_mono_set (μ := μ) hsub).trans (lintegral_union_le f _ _)) zero_le).trans ?_
        rw [mul_add]; exact (add_le_add h_pos h_neg).trans_eq
          (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
    have hpow_le : eLorentzTailPow β μ u ≤ ENNReal.ofReal ((4 * β ^ β * K) ^ (2 * β - 2)) := by
      have h4_ge : 4 ≤ 4 * β ^ β := by linarith [Real.one_le_rpow (by linarith : 1 ≤ β) hβ0.le]
      have hrhs : (1 + 4 * β ^ β) * K ^ (2 * β - 2) ≤ (4 * β ^ β * K) ^ (2 * β - 2) := by
        rw [Real.mul_rpow (by positivity) hK_pos.le]
        exact mul_le_mul_of_nonneg_right ((by rw [Real.rpow_two]; nlinarith :
          1 + 4 * β ^ β ≤ (4 * β ^ β) ^ (2 : ℝ)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))) (by positivity)
      rw [eLorentzTailPow_def]; refine iSup₂_le fun r hr ↦ ?_
      rcases le_or_gt K r with hKr | hrK
      · exact (htail_ge r hKr).trans (ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hrhs))
      · have hsub : {x | r ≤ |u x|} ⊆ {x | |u x| < K} ∪ {x | K ≤ |u x|} := fun x _ ↦ by
          simpa only [Set.mem_union, Set.mem_ofPred_eq] using lt_or_ge |u x| K
        have h1 : ∫⁻ x in {x | |u x| < K}, f x ∂μ ≤ ENNReal.ofReal (K ^ β) :=
          ((setLIntegral_mono measurable_const fun x (hx : |u x| < K) ↦ ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (abs_nonneg _) hx.le hβ0.le)).trans
            (setLIntegral_le_lintegral _ _)).trans_eq
              (by rw [lintegral_const, measure_univ, mul_one])
        have hA : ENNReal.ofReal (K ^ (β - 2)) * ∫⁻ x in {x | |u x| < K}, f x ∂μ ≤
            ENNReal.ofReal (K ^ (2 * β - 2)) := (mul_le_mul_of_nonneg_left h1 zero_le).trans_eq
          (by rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hK_pos]; congr 2; ring)
        have hr_le := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hrK.le (sub_nonneg.mpr hβ2))
        refine ((mul_le_mul hr_le ((lintegral_mono_set (μ := μ) hsub).trans
          (lintegral_union_le f _ _)) zero_le zero_le).trans ?_).trans
            (ENNReal.ofReal_le_ofReal hrhs)
        rw [mul_add]; exact (add_le_add hA (htail_ge K le_rfl)).trans_eq
          (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
    rw [eLorentzTail_def]; exact (ENNReal.rpow_le_rpow hpow_le (by positivity)).trans_eq
      (by rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) h2β.le, ← ENNReal.rpow_mul,
        mul_one_div_cancel h2β.ne', ENNReal.rpow_one])

/-- Finiteness of $K_\beta(u)$ under `IsRenyiLinearConst` when $1 < \alpha \le 2$. -/
theorem eLorentzTail_ne_top_of_isRenyiLinearConst_of_le_two {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {u : E → ℝ} (hu_int : Integrable u μ) {K : ℝ}
    (hK : IsRenyiLinearConst α μ u K) : eLorentzTail (renyiConj α) μ u ≠ ∞ :=
  ((eLorentzTail_le_of_isRenyiLinearConst_of_le_two hα hα2 hu_int hK).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- Sub-quadratic lower bound $\frac{1}{4}\beta^{-\beta} K_\beta(u) \le K$ ($1 < \alpha \le 2$). -/
theorem lorentzTail_le_of_isRenyiLinearConst_of_le_two {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {u : E → ℝ} (hu_int : Integrable u μ) {K : ℝ}
    (hK : IsRenyiLinearConst α μ u K) :
    (1 / 4 : ℝ) * renyiConj α ^ (-renyiConj α) * lorentzTail (renyiConj α) μ u ≤ K := by
  have hβ0 : 0 < renyiConj α := renyiConj_pos hα
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLorentzTail_le_of_isRenyiLinearConst_of_le_two hα hα2 hu_int hK)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hK.nonneg), ← lorentzTail_def] at hle
  refine (mul_le_mul_of_nonneg_left hle
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hβ0.le (-renyiConj α)))).trans_eq ?_
  rw [show (1 / 4 : ℝ) * renyiConj α ^ (-renyiConj α) * (4 * renyiConj α ^ renyiConj α * K) =
      (renyiConj α ^ (-renyiConj α) * renyiConj α ^ renyiConj α) * K by ring,
    ← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero, one_mul]

/-! ### Sub-quadratic Lorentz-tail upper bound and unified optimal-constant bounds -/

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hnn : ∀ s ∈ Icc a b, 0 ≤ f' s) : f a ≤ f b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hnn s (interior_subset hs))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private lemma posPart_one_add_rpow_le {β : ℝ} (hβ : 2 ≤ β) (t : ℝ) :
    max (1 + t) 0 ^ β ≤ 1 + β * t + (β * (β - 1) / 2) * t ^ 2 * (1 + |t|) ^ (β - 2) := by
  have hβ0 : 0 < β := (by linarith); have hβ2 : 0 ≤ β - 2 := sub_nonneg.mpr hβ
  rcases le_or_gt (1 + t) 0 with hle | hgt
  · rw [max_eq_right hle, Real.zero_rpow hβ0.ne']
    have hid : 2 * (β - 1) * (1 + β * t + (β * (β - 1) / 2) * t ^ 2) =
        β * ((β - 1) * t + 1) ^ 2 + (β - 2) := by ring
    have hq : 0 ≤ 1 + β * t + (β * (β - 1) / 2) * t ^ 2 :=
      nonneg_of_mul_nonneg_right (by rw [hid]; positivity) (by linarith)
    have hnn_quad : 0 ≤ (β * (β - 1) / 2) * t ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hβ0.le (by linarith)) zero_le_two) (sq_nonneg t)
    linarith [le_mul_of_one_le_right hnn_quad
      (Real.one_le_rpow (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|) hβ2)]
  · rw [max_eq_left hgt.le]; let M : ℝ := (1 + |t|) ^ (β - 2)
    let ψ : ℝ → ℝ := fun s ↦ 1 + β * s + (β * (β - 1) / 2) * M * s ^ 2 - (1 + s) ^ β
    let ψ' : ℝ → ℝ := fun s ↦ β + β * (β - 1) * M * s - β * (1 + s) ^ (β - 1)
    let ψ'' : ℝ → ℝ := fun s ↦ β * (β - 1) * (M - (1 + s) ^ (β - 2))
    have hr : ∀ s : ℝ, 0 < 1 + s → ∀ p : ℝ,
        HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (p * (1 + s) ^ (p - 1)) s := fun s hs p ↦ by
      simpa [mul_comm] using ((hasDerivAt_id s).const_add 1).rpow_const (Or.inl hs.ne')
    have hd1 : ∀ s : ℝ, 0 < 1 + s → HasDerivAt ψ (ψ' s) s := fun s hs ↦
      ((((hasDerivAt_id s).const_mul β).const_add 1).add
        ((hasDerivAt_pow 2 s).const_mul ((β * (β - 1) / 2) * M)) |>.sub
        (hr s hs β)).congr_deriv (by dsimp only [ψ', id]; push_cast; ring)
    have hd2 : ∀ s : ℝ, 0 < 1 + s → HasDerivAt ψ' (ψ'' s) s := fun s hs ↦
      ((((hasDerivAt_id s).const_mul (β * (β - 1) * M)).const_add β).sub
        ((hr s hs (β - 1)).const_mul β)).congr_deriv
        (by dsimp only [ψ'', id]; rw [show β - 1 - 1 = β - 2 by ring]; ring)
    have hψ''_nn : ∀ s : ℝ, 0 < 1 + s → 1 + s ≤ 1 + |t| → 0 ≤ ψ'' s := fun s hs hle ↦
      mul_nonneg (by nlinarith) (sub_nonneg.mpr (Real.rpow_le_rpow hs.le hle hβ2))
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ'0 : ψ' 0 = 0 := by simp [ψ']
    have hψ_nn : 0 ≤ ψ t := by
      rcases le_or_gt t 0 with ht0 | ht0
      · have hψ'_np : ∀ s ∈ Icc t 0, ψ' s ≤ 0 := fun s hs ↦ hψ'0 ▸
          le_of_hasDerivAt_nonneg hs.2 (fun u hu ↦ hd2 u (by linarith [hs.1, hu.1]))
            (fun u hu ↦ hψ''_nn u (by linarith [hs.1, hu.1]) (by linarith [hu.2, abs_nonneg t]))
        linarith [hψ0, le_of_hasDerivAt_nonneg (f := fun s ↦ -ψ s) ht0
          (fun s hs ↦ (hd1 s (by linarith [hs.1])).neg) (fun s hs ↦ neg_nonneg.mpr (hψ'_np s hs))]
      · simpa [hψ0] using le_of_hasDerivAt_nonneg ht0.le (fun s hs ↦ hd1 s (by linarith [hs.1]))
          (fun s hs ↦ hψ'0 ▸ le_of_hasDerivAt_nonneg hs.1 (fun u hu ↦ hd2 u (by linarith [hu.1]))
            (fun u hu ↦ hψ''_nn u (by linarith [hu.1]) (by linarith [hs.2, hu.2, le_abs_self t])))
    dsimp only [ψ, M] at hψ_nn; linarith

/-- Sub-quadratic upper bound: $K = 2\beta^\beta K_\beta(u)$ satisfies `IsRenyiLinearConst α μ u K`
for $1 < \alpha \le 2$ and centered $u \in L^1(\mu)$ with $K_\beta(u) < \infty$. -/
theorem isRenyiLinearConst_two_mul_rpow_lorentzTail_of_le_two {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {u : E → ℝ}
    (hu_int : Integrable u μ) (hu_mean : ∫ x, u x ∂μ = 0)
    (hfin : eLorentzTail (renyiConj α) μ u ≠ ∞) :
    IsRenyiLinearConst α μ u (2 * renyiConj α ^ renyiConj α * lorentzTail (renyiConj α) μ u) := by
  set β := renyiConj α; set L := lorentzTail β μ u
  have hβ2 : 2 ≤ β := (two_le_renyiConj_iff hα).mpr hα2
  have hβ0 : 0 < β := (by linarith); have h2β : 0 < 2 * β - 2 := by linarith
  have hL_nn : 0 ≤ L := by change 0 ≤ lorentzTail β μ u; rw [lorentzTail_def]; positivity
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0, mul_zero]; have hu0 := ae_eq_zero_of_integral_sq_nonpos
      (memLp_two_of_eLorentzTail_ne_top hβ2 hu_int.aemeasurable hfin)
      ((integral_sq_le_two_mul_lorentzTail hβ2 hu_int.aemeasurable hfin).trans
        (by simp [show lorentzTail β μ u = 0 from hL0.symm]))
    rw [isRenyiLinearConst_def]; refine ⟨le_rfl, fun ν _ hνμ _ ↦ ?_⟩
    rw [erealIntegral_congr_ae (hνμ.ae_eq hu0), erealIntegral_of_integrable (integrable_zero _ _ _)]
    simp
  · set K := 2 * β ^ β * L; have hK_pos : 0 < K := by dsimp only [K]; positivity
    let ε : ℝ := 4 / (K * β); have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hεL_eq : ε * L = 2 / (β * β ^ β) := by
      dsimp only [ε, K]; field_simp [hβ0.ne', (Real.rpow_pos_of_pos hβ0 β).ne', hL_pos.ne']; ring
    have hεβL : ε * β * L ≤ 1 := by
      have h2_le : 2 ≤ β ^ β := (by norm_num : (2 : ℝ) ≤ 2 ^ (2 : ℝ)).trans
        ((Real.rpow_le_rpow zero_le_two hβ2 zero_le_two).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ2))
      rw [show ε * β * L = β * (ε * L) by ring, hεL_eq, ← mul_div_assoc,
        div_le_one (by positivity)]; exact mul_le_mul_of_nonneg_left h2_le hβ0.le
    have hεL_le1 : ε * L ≤ 1 := by nlinarith [mul_pos hε_pos hL_pos]
    have hu_lp_β := memLp_of_eLorentzTail_ne_top hβ2 hu_int.aemeasurable hfin
    rw [isRenyiLinearConst_iff_forall_isTsallisLinearBound hK_pos]; intro lam
    rw [← isTsallisLinearBound_def]; let g : E → ℝ := fun x ↦ (4 / K) * lam * u x - 4 * lam ^ 2
    have hg_lp : MemLp g (ENNReal.ofReal β) μ :=
      (hu_lp_β.const_mul ((4 / K) * lam)).sub (memLp_const (4 * lam ^ 2))
    have hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal β) μ :=
      hg_lp.mono (hg_lp.aemeasurable.max aemeasurable_const).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le (le_abs_self _) (abs_nonneg _))
    have hscale : ∀ s : ℝ, (fun x ↦ max (g x - (-β - s)) 0 ^ β) =
        fun x ↦ β ^ β * max (1 + ε * lam * u x + (s - 4 * lam ^ 2) / β) 0 ^ β := fun s ↦
      funext fun x ↦ by
        rw [show g x - (-β - s) = β * (1 + ε * lam * u x + (s - 4 * lam ^ 2) / β) by
            dsimp only [g, ε]; field_simp [hK_pos.ne', hβ0.ne']; ring,
          ← mul_zero β, ← mul_max_of_nonneg _ 0 hβ0.le, Real.mul_rpow hβ0.le (le_max_right _ _),
          mul_zero]
    have hthresh : ∀ s : ℝ, ∫ x, max (1 + ε * lam * u x + (s - 4 * lam ^ 2) / β) 0 ^ β ∂μ ≤ 1 + s →
        IsTsallisLinearBound α μ g := fun s hs ↦ by
      refine isTsallisLinearBound_of_exists_threshold hα hg_lp.aemeasurable hg_pos (c₁ := -β - s) ?_
      rw [hscale s, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hβ0.le β)
      have hrhs_eq :
          -(renyiConj α ^ renyiConj α * (-β - s + renyiConj α - 1)) = β ^ β * (1 + s) := by
        dsimp only [β]; ring
      exact hmul.trans_eq hrhs_eq.symm
    have hlhs_int_s : ∀ s : ℝ,
        Integrable (fun x ↦ max (1 + ε * lam * u x + (s - 4 * lam ^ 2) / β) 0 ^ β) μ := fun s ↦ by
      have hi := integrable_posPart_sub_rpow hα hg_lp.aemeasurable hg_pos (-β - s)
      rw [hscale s] at hi
      simpa [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hβ0 β).ne'] using hi.const_mul ((β ^ β)⁻¹)
    rcases le_or_gt |lam| (Real.sqrt β) with hlam | hlam
    · refine hthresh (4 * lam ^ 2) ?_; have hlhs_int := hlhs_int_s (4 * lam ^ 2)
      simp only [sub_self, zero_div, add_zero] at hlhs_int ⊢
      have hint_u2 : Integrable (fun x ↦ u x ^ 2) μ := by
        simpa [Real.rpow_two, sq_abs] using integrable_abs_rpow_of_memLp zero_lt_two
          (ENNReal.ofReal_ofNat 2 ▸ memLp_two_of_eLorentzTail_ne_top hβ2 hu_int.aemeasurable hfin)
      have hint_uβ := integrable_abs_rpow_of_memLp hβ0 hu_lp_β
      let C : ℝ := (1 / 2 : ℝ) * β ^ (2 * β - 2)
      have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
      have hlam_β : |lam| ≤ β := hlam.trans (Real.sqrt_le_iff.mpr ⟨hβ0.le, by nlinarith⟩)
      have hpt : ∀ x : E, max (1 + ε * lam * u x) 0 ^ β ≤ (1 + (β * ε * lam) * u x) +
          C * lam ^ 2 * (ε ^ 2 * u x ^ 2 + ε ^ β * |u x| ^ β) := fun x ↦ by
        let m := max 1 (ε * |u x|); have h1m : 1 ≤ m := le_max_left _ _
        have h1 : 1 + |ε * lam * u x| ≤ β ^ 2 * m := by
          rw [abs_mul, abs_mul, abs_of_pos hε_pos]
          have hly : ε * |lam| * |u x| ≤ β * m :=
            (show ε * |lam| * |u x| = |lam| * (ε * |u x|) by ring) ▸
              mul_le_mul hlam_β (le_max_right _ _) (by positivity) hβ0.le
          linarith [one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ β) h1m,
            mul_le_mul_of_nonneg_right hβ2 (by positivity : 0 ≤ β * m),
            show β * (β * m) = β ^ 2 * m by ring]
        have hm_pow : m ^ (β - 2) ≤ 1 + (ε * |u x|) ^ (β - 2) := by
          rcases max_choice 1 (ε * |u x|) with hm | hm
          · rw [show m = 1 from hm, Real.one_rpow]
            linarith [Real.rpow_nonneg (mul_nonneg hε_pos.le (abs_nonneg (u x))) (β - 2)]
          · rw [show m = ε * |u x| from hm]; linarith
        have hpow : (β * (β - 1) / 2) * (1 + |ε * lam * u x|) ^ (β - 2) ≤
            C * (1 + (ε * |u x|) ^ (β - 2)) := by
          have h1p : (1 + |ε * lam * u x|) ^ (β - 2) ≤
              β ^ (2 * (β - 2)) * (1 + (ε * |u x|) ^ (β - 2)) := by
            calc (1 + |ε * lam * u x|) ^ (β - 2)
                ≤ (β ^ 2 * m) ^ (β - 2) :=
                  Real.rpow_le_rpow (by positivity) h1 (sub_nonneg.mpr hβ2)
              _ = (β ^ (2 : ℝ)) ^ (β - 2) * m ^ (β - 2) := by
                  rw [Real.rpow_two, Real.mul_rpow (by positivity) (zero_le_one.trans h1m)]
              _ = β ^ (2 * (β - 2)) * m ^ (β - 2) := by rw [← Real.rpow_mul hβ0.le]
              _ ≤ β ^ (2 * (β - 2)) * (1 + (ε * |u x|) ^ (β - 2)) :=
                  mul_le_mul_of_nonneg_left hm_pow (Real.rpow_nonneg hβ0.le _)
          have hcoeff : β * (β - 1) / 2 * β ^ (2 * (β - 2)) ≤ C := by
            dsimp only [C]
            have hβ_pow_eq : β ^ 2 * β ^ (2 * (β - 2)) = β ^ (2 * β - 2) := by
              rw [← Real.rpow_two β, ← Real.rpow_add hβ0]; congr 1; ring
            nlinarith [Real.rpow_pos_of_pos hβ0 (2 * (β - 2))]
          have hhalf_nn : 0 ≤ β * (β - 1) / 2 :=
            div_nonneg (mul_nonneg hβ0.le (by linarith)) zero_le_two
          calc (β * (β - 1) / 2) * (1 + |ε * lam * u x|) ^ (β - 2)
              ≤ (β * (β - 1) / 2) * (β ^ (2 * (β - 2)) * (1 + (ε * |u x|) ^ (β - 2))) :=
                mul_le_mul_of_nonneg_left h1p hhalf_nn
            _ = (β * (β - 1) / 2 * β ^ (2 * (β - 2))) * (1 + (ε * |u x|) ^ (β - 2)) := by ring
            _ ≤ C * (1 + (ε * |u x|) ^ (β - 2)) :=
                mul_le_mul_of_nonneg_right hcoeff
                  (add_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
        have hux_β : (ε * u x) ^ 2 * (ε * |u x|) ^ (β - 2) = ε ^ β * |u x| ^ β := by
          rcases eq_or_lt_of_le (abs_nonneg (u x)) with h0 | hpos
          · simp [abs_eq_zero.mp h0.symm, Real.zero_rpow hβ0.ne']
          · rw [show (ε * u x) ^ 2 = (ε * |u x|) ^ (2 : ℝ) by
                rw [Real.rpow_two, mul_pow, mul_pow, sq_abs],
              ← Real.rpow_add (mul_pos hε_pos hpos), show 2 + (β - 2) = β by ring,
              Real.mul_rpow hε_pos.le hpos.le]
        linarith [posPart_one_add_rpow_le hβ2 (ε * lam * u x),
          mul_le_mul_of_nonneg_right hpow (sq_nonneg (ε * lam * u x)),
          show C * (1 + (ε * |u x|) ^ (β - 2)) * (ε * lam * u x) ^ 2 =
            C * lam ^ 2 * (ε ^ 2 * u x ^ 2 + ε ^ β * |u x| ^ β) by
              linear_combination C * lam ^ 2 * hux_β]
      have hint_le : ∫ x, max (1 + ε * lam * u x) 0 ^ β ∂μ ≤
          1 + C * lam ^ 2 * (ε ^ 2 * ∫ x, u x ^ 2 ∂μ + ε ^ β * ∫ x, |u x| ^ β ∂μ) := by
        refine (integral_mono hlhs_int (((integrable_const 1).add (hu_int.const_mul _)).add
          (((hint_u2.const_mul _).add (hint_uβ.const_mul _)).const_mul _)) hpt).trans_eq ?_
        have hr1 := integral_add ((integrable_const (1 : ℝ)).add (hu_int.const_mul (β * ε * lam)))
          (((hint_u2.const_mul (ε ^ 2)).add (hint_uβ.const_mul (ε ^ β))).const_mul (C * lam ^ 2))
        have hr2 := integral_add (integrable_const (1 : ℝ)) (hu_int.const_mul (β * ε * lam))
        have hr3 := integral_add (hint_u2.const_mul (ε ^ 2)) (hint_uβ.const_mul (ε ^ β))
        dsimp only [Pi.add_apply] at hr1 hr2 hr3 ⊢
        rw [hr1, hr2, integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
          hu_mean, mul_zero, add_zero, integral_const_mul, hr3, integral_const_mul,
          integral_const_mul]
      have hmoms : ε ^ 2 * ∫ x, u x ^ 2 ∂μ + ε ^ β * ∫ x, |u x| ^ β ∂μ ≤ 4 * (ε * L) ^ 2 := by
        have h1 : ∫ x, u x ^ 2 ∂μ ≤ 2 * L ^ 2 :=
          integral_sq_le_two_mul_lorentzTail hβ2 hu_int.aemeasurable hfin
        have h2 : ∫ x, |u x| ^ β ∂μ ≤ 2 * L ^ β :=
          integral_rpow_le_two_mul_lorentzTail hβ2 hu_int.aemeasurable hfin
        have h3 : (ε * L) ^ β ≤ (ε * L) ^ 2 :=
          (Real.rpow_le_rpow_of_exponent_ge (mul_pos hε_pos hL_pos) hεL_le1 hβ2).trans_eq
            (Real.rpow_two (ε * L))
        calc ε ^ 2 * ∫ x, u x ^ 2 ∂μ + ε ^ β * ∫ x, |u x| ^ β ∂μ
            ≤ ε ^ 2 * (2 * L ^ 2) + ε ^ β * (2 * L ^ β) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg ε))
                (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hε_pos.le β))
          _ = 2 * (ε * L) ^ 2 + 2 * (ε * L) ^ β := by
              rw [Real.mul_rpow hε_pos.le hL_pos.le]; ring
          _ ≤ 2 * (ε * L) ^ 2 + 2 * (ε * L) ^ 2 := by gcongr
          _ = 4 * (ε * L) ^ 2 := by ring
      have hC_bound : C * (4 * (ε * L) ^ 2) ≤ 4 := by
        have hprod_le : β ^ (β - 1) * (ε * L) ≤ 1 := by
          rw [hεL_eq, show β * β ^ β = β ^ 2 * β ^ (β - 1) by
            rw [← Real.rpow_two β, ← Real.rpow_add hβ0, ← Real.rpow_one_add' hβ0.le (by linarith)]
            congr 1; ring]
          rw [show β ^ (β - 1) * (2 / (β ^ 2 * β ^ (β - 1))) = 2 / β ^ 2 by
            field_simp [(Real.rpow_pos_of_pos hβ0 (β - 1)).ne', hβ0.ne'],
            div_le_one (by positivity)]; nlinarith
        have hC_eq : C * (4 * (ε * L) ^ 2) = 2 * (β ^ (β - 1) * (ε * L)) ^ 2 := by
          dsimp only [C]; rw [show β ^ (2 * β - 2) = (β ^ (β - 1)) ^ 2 by
            rw [← Real.rpow_two (β ^ (β - 1)), ← Real.rpow_mul hβ0.le]; congr 1; ring]; ring
        nlinarith [mul_pos (Real.rpow_pos_of_pos hβ0 (β - 1)) (mul_pos hε_pos hL_pos)]
      exact hint_le.trans (by linarith [mul_le_mul_of_nonneg_left hmoms (mul_nonneg hC_nn
        (sq_nonneg lam)), mul_le_mul_of_nonneg_left hC_bound (sq_nonneg lam)])
    · refine hthresh (2 * lam ^ 2) ?_; have hlhs_int := hlhs_int_s (2 * lam ^ 2)
      simp only [show (2 * lam ^ 2 - 4 * lam ^ 2) / β = -(2 * lam ^ 2 / β) by ring,
        ← sub_eq_add_neg] at hlhs_int ⊢
      have hlam_pos : 0 < |lam| := (Real.sqrt_pos.mpr hβ0).trans hlam
      have hβ_le_sq : β ≤ lam ^ 2 := by
        simpa [Real.sq_sqrt hβ0.le, sq_abs] using pow_le_pow_left₀ (Real.sqrt_nonneg β) hlam.le 2
      let r : ℝ := |lam| / (ε * β); have hr_pos : 0 < r := by dsimp only [r]; positivity
      let S : Set E := {x | r ≤ |u x|}
      have hS_null : NullMeasurableSet S μ := nullMeasurableSet_le aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable hu_int.aemeasurable)
      have hpow_eq : eLorentzTailPow β μ u = ENNReal.ofReal (L ^ (2 * β - 2)) := by
        rw [show eLorentzTailPow β μ u = (eLorentzTail β μ u) ^ (2 * β - 2) by
            rw [eLorentzTail_def, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h2β.ne',
              ENNReal.rpow_one],
          ← ENNReal.ofReal_toReal hfin, ← lorentzTail_def,
          ENNReal.ofReal_rpow_of_nonneg hL_pos.le h2β.le]
      have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (|u x| ^ β)) μ :=
        ((continuous_abs.measurable.comp_aemeasurable hu_int.aemeasurable).pow_const
          β).ennreal_ofReal
      have hlint_le : ∫⁻ x, ENNReal.ofReal (max (1 + ε * lam * u x - 2 * lam ^ 2 / β) 0 ^ β) ∂μ ≤
          ENNReal.ofReal ((ε * |lam|) ^ β) * ∫⁻ x in S, ENNReal.ofReal (|u x| ^ β) ∂μ := by
        rw [← lintegral_const_mul'' _ hf_meas.restrict, ← lintegral_indicator₀ hS_null]
        refine lintegral_mono fun x ↦ ?_
        have hprod_le : ε * lam * u x ≤ ε * |lam| * |u x| := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_mul lam (u x) ▸ le_abs_self _) hε_pos.le
        have h1_sub : 1 - 2 * lam ^ 2 / β ≤ -(lam ^ 2 / β) := by
          rw [mul_div_assoc]; linarith [(one_le_div hβ0).mpr hβ_le_sq]
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
            ← Real.mul_rpow (by positivity) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
            (max_le (by linarith [div_nonneg (sq_nonneg lam) hβ0.le]) (by positivity)) hβ0.le)
        · rw [Set.indicator_of_notMem hx]
          have hmul : ε * |lam| * |u x| < lam ^ 2 / β :=
            (mul_lt_mul_of_pos_left (not_le.mp hx) (mul_pos hε_pos hlam_pos)).trans_eq
              (by dsimp only [r]; rw [← sq_abs lam]; field_simp [hε_pos.ne', hβ0.ne'])
          rw [max_eq_right (by linarith), Real.zero_rpow hβ0.ne', ENNReal.ofReal_zero]
      have h_lin : ε * |lam| * L ^ 2 ≤ r := by
        have hid : (ε * β * L) * (ε * L) * r = ε * |lam| * L ^ 2 := by
          dsimp only [r]; field_simp [hε_pos.ne', hβ0.ne']
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul hεβL hεL_le1 (by positivity) zero_le_one) hr_pos.le]
      have h_sq : (ε * |lam| * L) ^ 2 ≤ lam ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (by
          nlinarith [mul_le_mul_of_nonneg_right hεL_le1 hlam_pos.le] : ε * |lam| * L ≤ |lam|)
          2).trans_eq (sq_abs lam)
      have hscalar : (ε * |lam|) ^ β * L ^ (2 * β - 2) ≤ r ^ (β - 2) * lam ^ 2 := by
        refine (le_of_eq ?_).trans (mul_le_mul
          (Real.rpow_le_rpow (by positivity) h_lin (sub_nonneg.mpr hβ2)) h_sq
          (by positivity) (by positivity))
        rw [Real.mul_rpow (x := ε * |lam|) (y := L ^ 2) (by positivity) (by positivity),
          ← Real.rpow_two L, ← Real.rpow_mul hL_pos.le,
          show (ε * |lam| * L) ^ 2 = (ε * |lam|) ^ (2 : ℝ) * L ^ (2 : ℝ) by
            rw [Real.rpow_two, Real.rpow_two, mul_pow],
          show (ε * |lam|) ^ β * L ^ (2 * β - 2) =
            ((ε * |lam|) ^ (β - 2) * (ε * |lam|) ^ (2 : ℝ)) * (L ^ (2 * (β - 2)) * L ^ (2 : ℝ)) by
            rw [← Real.rpow_add (mul_pos hε_pos hlam_pos), ← Real.rpow_add hL_pos]
            congr 2 <;> ring]; ring
      have hlint_bound :
          ∫⁻ x, ENNReal.ofReal (max (1 + ε * lam * u x - 2 * lam ^ 2 / β) 0 ^ β) ∂μ ≤
            ENNReal.ofReal (lam ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left
          ((setLIntegral_rpow_le_eLorentzTailPow β μ u hr_pos).trans_eq hpow_eq)
          (zero_le (a := ENNReal.ofReal ((ε * |lam|) ^ β * (r ^ (β - 2))⁻¹)))
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hr_pos _).ne', mul_one,
          ← ENNReal.ofReal_mul (by positivity)] at hm
        refine (hlint_le.trans hm).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc, mul_comm (r ^ (β - 2))⁻¹, ← div_eq_mul_inv, ← mul_div_assoc,
          div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]; linarith [hscalar]
      rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)] at hlint_bound
      linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_bound, sq_nonneg lam]

/-- Qualitative characterization in the sub-quadratic regime $1 < \alpha \le 2$. -/
theorem exists_isRenyiLinearConst_iff_eLorentzTail_ne_top_of_le_two {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {u : E → ℝ}
    (hu_int : Integrable u μ) (hu_mean : ∫ x, u x ∂μ = 0) :
    (∃ K : ℝ, IsRenyiLinearConst α μ u K) ↔ eLorentzTail (renyiConj α) μ u ≠ ∞ :=
  ⟨fun ⟨_, hK⟩ ↦ eLorentzTail_ne_top_of_isRenyiLinearConst_of_le_two hα hα2 hu_int hK,
   fun hfin ↦ ⟨_, isRenyiLinearConst_two_mul_rpow_lorentzTail_of_le_two hα hα2 hu_int hu_mean hfin⟩⟩

/-- Two-sided optimal-constant bounds in the sub-quadratic regime $1 < \alpha \le 2$. -/
theorem sInf_isRenyiLinearConst_bounds_of_le_two {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {u : E → ℝ} (hu_int : Integrable u μ)
    (hu_mean : ∫ x, u x ∂μ = 0) (hfin : eLorentzTail (renyiConj α) μ u ≠ ∞) :
    {K : ℝ | IsRenyiLinearConst α μ u K}.Nonempty ∧ BddBelow {K : ℝ | IsRenyiLinearConst α μ u K} ∧
      (1 / 4 : ℝ) * renyiConj α ^ (-renyiConj α) * lorentzTail (renyiConj α) μ u ≤
        sInf {K : ℝ | IsRenyiLinearConst α μ u K} ∧
      sInf {K : ℝ | IsRenyiLinearConst α μ u K} ≤
        2 * renyiConj α ^ renyiConj α * lorentzTail (renyiConj α) μ u := by
  have hmem := isRenyiLinearConst_two_mul_rpow_lorentzTail_of_le_two hα hα2 hu_int hu_mean hfin
  have hlow : ∀ K ∈ {K : ℝ | IsRenyiLinearConst α μ u K},
      (1 / 4 : ℝ) * renyiConj α ^ (-renyiConj α) * lorentzTail (renyiConj α) μ u ≤ K :=
    fun _ hK ↦ lorentzTail_le_of_isRenyiLinearConst_of_le_two hα hα2 hu_int hK
  exact ⟨⟨_, hmem⟩, ⟨_, hlow⟩, le_csInf ⟨_, hmem⟩ hlow, csInf_le ⟨_, hlow⟩ hmem⟩

/-- Unified characterization and two-sided optimal-constant bounds for all $\alpha > 1$. -/
theorem sInf_isRenyiLinearConst_bounds {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {u : E → ℝ} (hu_int : Integrable u μ) (hu_mean : ∫ x, u x ∂μ = 0) :
    (α ≤ 2 → ((∃ K : ℝ, IsRenyiLinearConst α μ u K) ↔ eLorentzTail (renyiConj α) μ u ≠ ∞) ∧
      (eLorentzTail (renyiConj α) μ u ≠ ∞ → {K : ℝ | IsRenyiLinearConst α μ u K}.Nonempty ∧
        BddBelow {K : ℝ | IsRenyiLinearConst α μ u K} ∧
        (1 / 4 : ℝ) * renyiConj α ^ (-renyiConj α) * lorentzTail (renyiConj α) μ u ≤
          sInf {K : ℝ | IsRenyiLinearConst α μ u K} ∧
        sInf {K : ℝ | IsRenyiLinearConst α μ u K} ≤
          2 * renyiConj α ^ renyiConj α * lorentzTail (renyiConj α) μ u)) ∧
    (2 ≤ α → ((∃ K : ℝ, IsRenyiLinearConst α μ u K) ↔ MemLp u 2 μ) ∧
      (MemLp u 2 μ → {K : ℝ | IsRenyiLinearConst α μ u K}.Nonempty ∧
        BddBelow {K : ℝ | IsRenyiLinearConst α μ u K} ∧
        Real.sqrt (2 / α) * (eLpNorm u 2 μ).toReal ≤ sInf {K : ℝ | IsRenyiLinearConst α μ u K} ∧
        sInf {K : ℝ | IsRenyiLinearConst α μ u K} ≤ (eLpNorm u 2 μ).toReal)) :=
  ⟨fun hα2 ↦ ⟨exists_isRenyiLinearConst_iff_eLorentzTail_ne_top_of_le_two hα hα2 hu_int hu_mean,
    sInf_isRenyiLinearConst_bounds_of_le_two hα hα2 hu_int hu_mean⟩,
   fun hα2 ↦ ⟨exists_isRenyiLinearConst_iff_memLp_two_of_two_le hα2 hu_int hu_mean,
    sInf_isRenyiLinearConst_bounds_of_two_le hα2 hu_int hu_mean⟩⟩

/-! ### Lebesgue $L^{2\beta^* - 2}(\mu)$ bounds for centered functions -/

/-- Universal constant $C_\beta$ in the centered $L^{2\beta^* - 2}(\mu)$ Rényi–Tsallis bound. -/
noncomputable def renyiLinearLpConst (α : ℝ) : ℝ :=
  if 2 ≤ α then 1 else 2 * renyiConj α ^ renyiConj α
/-- Definitional unfolding of `renyiLinearLpConst`. -/
theorem renyiLinearLpConst_def (α : ℝ) :
    renyiLinearLpConst α = if 2 ≤ α then 1 else 2 * renyiConj α ^ renyiConj α := by rfl
/-- Evaluation of `renyiLinearLpConst` in the regime $\alpha \ge 2$. -/
theorem renyiLinearLpConst_of_two_le {α : ℝ} (hα : 2 ≤ α) : renyiLinearLpConst α = 1 := by
  rw [renyiLinearLpConst_def, ite_eq_left hα]
/-- Evaluation of `renyiLinearLpConst` in the regime $\alpha < 2$. -/
theorem renyiLinearLpConst_of_lt_two {α : ℝ} (hα : α < 2) :
    renyiLinearLpConst α = 2 * renyiConj α ^ renyiConj α := by
  rw [renyiLinearLpConst_def, ite_eq_right hα.not_ge]
private lemma renyiLinearLpConst_nonneg {α : ℝ} (hα : 1 < α) : 0 ≤ renyiLinearLpConst α := by
  rw [renyiLinearLpConst_def]; split_ifs
  · exact zero_le_one
  · exact mul_nonneg zero_le_two (Real.rpow_nonneg (renyiConj_pos hα).le _)

/-- Admissibility of $C_\beta \|u\|_{2\beta^* - 2}$ in `IsRenyiLinearConst` for $\alpha > 1$. -/
theorem isRenyiLinearConst_renyiLinearLpConst_mul_eLpNorm {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {u : E → ℝ} (hu_mean : ∫ x, u x ∂μ = 0)
    (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ) :
    IsRenyiLinearConst α μ u
      (renyiLinearLpConst α * (eLpNorm u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal) := by
  have hu_int := hu_lp.integrable
    (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [two_le_renyiConjStar hα]))
  rcases le_or_gt 2 α with hα2 | hα2
  · rw [renyiConjStar_of_two_le hα2, show (2 * (2 : ℝ) - 2) = 2 by norm_num,
      ENNReal.ofReal_ofNat 2] at hu_lp ⊢; rw [renyiLinearLpConst_of_two_le hα2, one_mul]
    exact isRenyiLinearConst_toReal_eLpNorm_two hα2 hu_int hu_mean hu_lp
  · rw [renyiConjStar_of_le_two hα hα2.le] at hu_lp ⊢; rw [renyiLinearLpConst_of_lt_two hα2]
    have hβ2 : 2 ≤ renyiConj α := (two_le_renyiConj_iff hα).mpr hα2.le
    exact (isRenyiLinearConst_two_mul_rpow_lorentzTail_of_le_two hα hα2.le hu_int hu_mean
      (((eLorentzTail_le_eLpNorm hβ2 hu_lp.aemeasurable).trans_lt hu_lp.eLpNorm_lt_top).ne)).mono
      (mul_le_mul_of_nonneg_left (lorentzTail_le_toReal_eLpNorm hβ2 hu_lp)
        (mul_nonneg zero_le_two (Real.rpow_nonneg (renyiConj_pos hα).le _)))

/-- Upper bound $K_{\mathrm{opt}} \le C_\beta \|u\|_{2\beta^* - 2}$ for centered $u$. -/
theorem sInf_isRenyiLinearConst_le_eLpNorm {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {u : E → ℝ} (hu_mean : ∫ x, u x ∂μ = 0)
    (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ) :
    {K : ℝ | IsRenyiLinearConst α μ u K}.Nonempty ∧ BddBelow {K : ℝ | IsRenyiLinearConst α μ u K} ∧
      sInf {K : ℝ | IsRenyiLinearConst α μ u K} ≤
        renyiLinearLpConst α * (eLpNorm u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal :=
  let hmem := isRenyiLinearConst_renyiLinearLpConst_mul_eLpNorm hα hu_mean hu_lp
  let hbdd : BddBelow {K : ℝ | IsRenyiLinearConst α μ u K} := ⟨0, fun _ hK ↦ hK.nonneg⟩
  ⟨⟨_, hmem⟩, hbdd, csInf_le hbdd hmem⟩

/-! ### Uncentered linear CKP bounds, centered sharpening, and $\alpha = 2$ variance bound -/

/-- Universal constant in the uncentered $L^{2\beta^* - 2}(\mu)$ linear CKP inequality. -/
noncomputable def ckpLpConst (α : ℝ) : ℝ := if 2 ≤ α then 2 else 4 * renyiConj α ^ renyiConj α
/-- Definitional unfolding of `ckpLpConst`. -/
theorem ckpLpConst_def (α : ℝ) :
    ckpLpConst α = if 2 ≤ α then 2 else 4 * renyiConj α ^ renyiConj α := by rfl
/-- Evaluation of `ckpLpConst` in the regime $\alpha \ge 2$. -/
theorem ckpLpConst_of_two_le {α : ℝ} (hα : 2 ≤ α) : ckpLpConst α = 2 := by
  rw [ckpLpConst_def, ite_eq_left hα]
/-- Evaluation of `ckpLpConst` in the regime $\alpha < 2$. -/
theorem ckpLpConst_of_lt_two {α : ℝ} (hα : α < 2) :
    ckpLpConst α = 4 * renyiConj α ^ renyiConj α := by rw [ckpLpConst_def, ite_eq_right hα.not_ge]
/-- Doubling relation between `ckpLpConst` and `renyiLinearLpConst`. -/
theorem ckpLpConst_eq_two_mul_renyiLinearLpConst (α : ℝ) :
    ckpLpConst α = 2 * renyiLinearLpConst α := by
  dsimp only [ckpLpConst, renyiLinearLpConst]; split_ifs <;> ring

/-- Admissibility of $K \ge 0$ in the uncentered linear CKP inequality
$|\int u\,d\nu - \int u\,d\mu| \le K \sqrt{T_\alpha(\nu \Vert \mu)}$ across $\nu \ll \mu$. -/
def IsUncenteredRenyiLinearConst (α : ℝ) (μ : Measure E) (u : E → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral u ν →
    max (erealIntegral u ν - ((∫ x, u x ∂μ : ℝ) : EReal))
        (-(erealIntegral u ν - ((∫ x, u x ∂μ : ℝ) : EReal))) ≤
      ((ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal)
/-- Definitional unfolding of `IsUncenteredRenyiLinearConst`. -/
theorem isUncenteredRenyiLinearConst_def (α : ℝ) (μ : Measure E) (u : E → ℝ) (K : ℝ) :
    IsUncenteredRenyiLinearConst α μ u K ↔
      0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral u ν →
        max (erealIntegral u ν - ((∫ x, u x ∂μ : ℝ) : EReal))
            (-(erealIntegral u ν - ((∫ x, u x ∂μ : ℝ) : EReal))) ≤
          ((ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) := by rfl
/-- Simplification characterization of `IsUncenteredRenyiLinearConst`. -/
@[simp, grind =]
theorem isUncenteredRenyiLinearConst_iff {α : ℝ} {μ : Measure E} {u : E → ℝ} {K : ℝ} :
    IsUncenteredRenyiLinearConst α μ u K ↔
      0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral u ν →
        max (erealIntegral u ν - ((∫ x, u x ∂μ : ℝ) : EReal))
            (-(erealIntegral u ν - ((∫ x, u x ∂μ : ℝ) : EReal))) ≤
          ((ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) := by rfl
/-- Nonnegativity of any admissible constant in `IsUncenteredRenyiLinearConst`. -/
theorem IsUncenteredRenyiLinearConst.nonneg {α : ℝ} {μ : Measure E} {u : E → ℝ} {K : ℝ}
    (hK : IsUncenteredRenyiLinearConst α μ u K) : 0 ≤ K := hK.1

/-- Bridge from `IsUncenteredRenyiLinearConst` to `IsRenyiLinearConst` on $u - \int u\,d\mu$. -/
theorem isUncenteredRenyiLinearConst_iff_isRenyiLinearConst_sub (α : ℝ) (μ : Measure E)
    (u : E → ℝ) (K : ℝ) : IsUncenteredRenyiLinearConst α μ u K ↔
      IsRenyiLinearConst α μ (fun x ↦ u x - ∫ y, u y ∂μ) K := by
  set c := ∫ y, u y ∂μ
  have haff_fn : (fun x ↦ u x - c) = fun x ↦ 1 * u x + (-c) := funext fun _ ↦ by ring
  have hereal_sub : ∀ z : EReal, ((1 : ℝ) : EReal) * z + ((-c : ℝ) : EReal) = z - (c : EReal) := by
    intro z; induction z using EReal.rec with
    | bot => simp
    | coe x => rw [← EReal.coe_mul, one_mul, ← EReal.coe_add, ← EReal.coe_sub, sub_eq_add_neg]
    | top => simp
  rw [isUncenteredRenyiLinearConst_def, isRenyiLinearConst_def, haff_fn]
  refine and_congr_right fun _ ↦ forall_congr' fun ν ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ⟨fun h hu_aff ↦ ?_, fun h hu ↦ ?_⟩
  · have hu := (hasERealIntegral_affine_iff (ν := ν) one_ne_zero (-c)).mp hu_aff
    rw [erealIntegral_affine hu 1 (-c), hereal_sub]; exact h hu
  · have hle := h ((hasERealIntegral_affine_iff (ν := ν) one_ne_zero (-c)).mpr hu)
    rwa [erealIntegral_affine hu 1 (-c), hereal_sub] at hle

/-- Monotonicity of `IsUncenteredRenyiLinearConst` in the constant $K$. -/
theorem IsUncenteredRenyiLinearConst.mono {α : ℝ} {μ : Measure E} {u : E → ℝ} {K₁ K₂ : ℝ}
    (hK : IsUncenteredRenyiLinearConst α μ u K₁) (hK₁₂ : K₁ ≤ K₂) :
    IsUncenteredRenyiLinearConst α μ u K₂ :=
  (isUncenteredRenyiLinearConst_iff_isRenyiLinearConst_sub α μ u K₂).mpr
    (((isUncenteredRenyiLinearConst_iff_isRenyiLinearConst_sub α μ u K₁).mp hK).mono hK₁₂)

private lemma abs_integral_sub_le_of_memLp_of_isUncenteredRenyiLinearConst
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α K : ℝ} (hα : 1 < α)
    {u : E → ℝ} (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ)
    (hK : IsUncenteredRenyiLinearConst α μ u K) (hfin : tsallisDiv α ν μ ≠ ∞) :
    |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤ K * Real.sqrt (tsallisDiv α ν μ).toReal := by
  have hνμ := ac_of_tsallisDiv_ne_top hα hfin
  have hf_prob := isProbDensity_toReal_rnDeriv_of_ac hνμ
  have hfu_int := integrable_mul_of_memLp hα (memLp_toReal_rnDeriv_of_tsallisDiv_ne_top hα hfin)
    (hu_lp.mono_exponent (ENNReal.ofReal_le_ofReal (renyiConj_le_two_mul_renyiConjStar_sub_two hα)))
  have h_wd := withDensity_toReal_rnDeriv_eq hνμ
  have huν_er : HasERealIntegral u ν := by
    rw [← h_wd, hasERealIntegral_withDensity_iff hf_prob hu_lp.aemeasurable]
    exact hasERealIntegral_of_integrable hfu_int
  have h_eq : erealIntegral u ν = ((∫ x, (ν.rnDeriv μ x).toReal * u x ∂μ : ℝ) : EReal) := by
    conv_lhs => rw [← h_wd]
    rw [erealIntegral_withDensity hf_prob hu_lp.aemeasurable, erealIntegral_of_integrable hfu_int]
  have huν := integrable_of_hasERealIntegral_of_ne_bot_of_ne_top huν_er
    (h_eq ▸ EReal.coe_ne_bot _) (h_eq ▸ EReal.coe_ne_top _)
  have hineq := hK.2 ν inferInstance hνμ (hasERealIntegral_of_integrable huν)
  rw [erealIntegral_of_integrable huν, ← EReal.coe_sub, ← ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ← ENNReal.ofReal_mul hK.nonneg, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg hK.nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
    ← Real.sqrt_eq_rpow] at hineq
  exact abs_le.mpr ⟨by linarith [EReal.coe_le_coe_iff.mp ((le_max_right _ _).trans hineq)],
    EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hineq)⟩

/-- Centered sharpening of the uncentered linear CKP inequality for $\alpha > 1$. -/
theorem isUncenteredRenyiLinearConst_centered {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {u : E → ℝ}
    (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ) :
    IsUncenteredRenyiLinearConst α μ u (renyiLinearLpConst α *
      (eLpNorm (fun x ↦ u x - ∫ y, u y ∂μ)
        (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal) := by
  have hu_int := hu_lp.integrable
    (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [two_le_renyiConjStar hα]))
  set c := ∫ y, u y ∂μ
  have hu0_mean : ∫ x, (u x - c) ∂μ = 0 := by
    rw [integral_sub hu_int (integrable_const c), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  rw [isUncenteredRenyiLinearConst_iff_isRenyiLinearConst_sub]
  exact isRenyiLinearConst_renyiLinearLpConst_mul_eLpNorm hα hu0_mean (hu_lp.sub (memLp_const c))

/-- Real-valued finite-divergence form of the centered $L^{2\beta^* - 2}(\mu)$ sharpening. -/
theorem abs_integral_sub_le_centered_eLpNorm_mul_sqrt_tsallisDiv
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α)
    {u : E → ℝ} (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) : |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤ renyiLinearLpConst α *
      (eLpNorm (fun x ↦ u x - ∫ y, u y ∂μ) (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal *
        Real.sqrt (tsallisDiv α ν μ).toReal :=
  abs_integral_sub_le_of_memLp_of_isUncenteredRenyiLinearConst hα hu_lp
    (isUncenteredRenyiLinearConst_centered hα hu_lp) hfin

/-- Admissibility of `ckpLpConst α * \|u\|_{2\beta^* - 2}` in `IsUncenteredRenyiLinearConst`. -/
theorem isUncenteredRenyiLinearConst_ckpLpConst {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {u : E → ℝ}
    (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ) :
    IsUncenteredRenyiLinearConst α μ u
      (ckpLpConst α * (eLpNorm u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal) := by
  have hp2 : 2 ≤ 2 * renyiConjStar α - 2 := by linarith [two_le_renyiConjStar hα]
  let p := ENNReal.ofReal (2 * renyiConjStar α - 2); let c := ∫ y, u y ∂μ
  have hp1 : (1 : ℝ≥0∞) ≤ p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hu_int := hu_lp.integrable hp1
  have hc_le : eLpNorm (fun _ : E ↦ c) p μ ≤ eLpNorm u p μ := by
    rw [eLpNorm_const c (ENNReal.ofReal_pos.mpr (by linarith)).ne' (NeZero.ne μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
    have hl1 : ENNReal.ofReal (∫ y, |u y| ∂μ) = eLpNorm u 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hu_int.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hu_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm
    exact (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans
      (hl1.trans_le (eLpNorm_le_eLpNorm_of_exponent_le hp1))
  have h2 : eLpNorm (fun x ↦ u x - c) p μ ≤ 2 * eLpNorm u p μ := by
    rw [two_mul]; exact (eLpNorm_sub_le (f := u) (g := fun _ : E ↦ c) hp1).trans
      (add_le_add le_rfl hc_le)
  have hnorm_le :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hu_lp.eLpNorm_ne_top) h2).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat])
  refine (isUncenteredRenyiLinearConst_centered hα hu_lp).mono ?_
  change renyiLinearLpConst α * (eLpNorm (fun x ↦ u x - c) p μ).toReal ≤
    ckpLpConst α * (eLpNorm u p μ).toReal
  rw [ckpLpConst_eq_two_mul_renyiLinearLpConst, show 2 * renyiLinearLpConst α *
    (eLpNorm u p μ).toReal = renyiLinearLpConst α * (2 * (eLpNorm u p μ).toReal) by ring]
  exact mul_le_mul_of_nonneg_left hnorm_le (renyiLinearLpConst_nonneg hα)

/-- Upper bound on the infimum of admissible uncentered CKP constants for $\alpha > 1$. -/
theorem sInf_isUncenteredRenyiLinearConst_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {u : E → ℝ}
    (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ) :
    {K : ℝ | IsUncenteredRenyiLinearConst α μ u K}.Nonempty ∧
      BddBelow {K : ℝ | IsUncenteredRenyiLinearConst α μ u K} ∧
      sInf {K : ℝ | IsUncenteredRenyiLinearConst α μ u K} ≤
        ckpLpConst α * (eLpNorm u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal :=
  let hmem := isUncenteredRenyiLinearConst_ckpLpConst hα hu_lp
  let hbdd : BddBelow {K : ℝ | IsUncenteredRenyiLinearConst α μ u K} := ⟨0, fun _ hK ↦ hK.nonneg⟩
  ⟨⟨_, hmem⟩, hbdd, csInf_le hbdd hmem⟩

/-- Real-valued finite-divergence form of the uncentered $L^{2\beta^* - 2}(\mu)$ CKP inequality. -/
theorem abs_integral_sub_le_ckpLpConst_mul_sqrt_tsallisDiv
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α)
    {u : E → ℝ} (hu_lp : MemLp u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) : |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤ ckpLpConst α *
      (eLpNorm u (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal *
        Real.sqrt (tsallisDiv α ν μ).toReal :=
  abs_integral_sub_le_of_memLp_of_isUncenteredRenyiLinearConst hα hu_lp
    (isUncenteredRenyiLinearConst_ckpLpConst hα hu_lp) hfin

/-- Variance CKP inequality at order $\alpha = 2$. -/
theorem sq_integral_sub_le_variance_mul_tsallisDiv_two
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {u : E → ℝ} (hu : MemLp u 2 μ) (hfin : tsallisDiv 2 ν μ ≠ ∞) :
    (∫ x, u x ∂ν - ∫ x, u x ∂μ) ^ 2 ≤
      ProbabilityTheory.variance u μ * (tsallisDiv 2 ν μ).toReal := by
  have hp_eq : ENNReal.ofReal (2 * renyiConjStar 2 - 2) = 2 := by
    rw [renyiConjStar_of_two_le le_rfl, show (2 * (2 : ℝ) - 2) = 2 by norm_num,
      ENNReal.ofReal_ofNat 2]
  have habs := abs_integral_sub_le_centered_eLpNorm_mul_sqrt_tsallisDiv one_lt_two (hp_eq ▸ hu) hfin
  rw [renyiLinearLpConst_of_two_le le_rfl, one_mul, hp_eq] at habs
  have hvar : (eLpNorm (fun x ↦ u x - ∫ y, u y ∂μ) 2 μ).toReal ^ 2 =
      ProbabilityTheory.variance u μ := by
    rw [ProbabilityTheory.variance_eq_integral hu.aemeasurable,
      toReal_eLpNorm_two_sq
        (show MemLp (fun x ↦ u x - ∫ y, u y ∂μ) 2 μ from hu.sub (memLp_const _))]
  rw [← sq_abs (∫ x, u x ∂ν - ∫ x, u x ∂μ)]
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, hvar])

end Papers.arxiv_2510_26002
